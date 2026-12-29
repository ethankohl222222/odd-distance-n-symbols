#!/usr/bin/env python3
"""Sub-problem: the nonzero classes at a line-free place, without the partner class.

At a place of type B, label symbols so that sigma = {1..B}. A class of s strings has, at that place,
odd counts exactly on sigma (and an even number of zeros) or exactly on the complement {0, B+1..9}
(odd number of zeros); the first needs B <= s, the second 10 - B <= s. In XOR form:
  parity(count of c in the class) + side = [c in sigma].
Inside a class distances are odd, across classes even and nonzero; every string has an even number
of zeros among the 5 places.

usage: python3 classes.py s1,s2,... B1,...,B5 [--time T] [--n n]
"""
import sys
import time
import pycryptosat

N_DEFAULT = 10


def solve(sizes, types, T=600, want=False, n=10, cnf_path=None):
    L = 5
    cls = [a for a, s in enumerate(sizes) for _ in range(s)]
    K = len(cls)
    rows = {a: [i for i in range(K) if cls[i] == a] for a in range(len(sizes))}
    nv = [0]

    def new():
        nv[0] += 1
        return nv[0]
    X = [[[new() for s in range(n)] for p in range(L)] for i in range(K)]
    C, Xo = [], []
    for i in range(K):
        for p in range(L):
            C.append(list(X[i][p]))
            for a in range(n):
                for b in range(a + 1, n):
                    C.append([-X[i][p][a], -X[i][p][b]])
        Xo.append(([X[i][p][0] for p in range(L)], False))
    for i in range(K):
        for j in range(i + 1, K):
            es = []
            for p in range(L):
                e = new()
                es.append(e)
                for s in range(n):
                    C.append([-X[i][p][s], -X[j][p][s], e])
                    C.append([-e, -X[i][p][s], X[j][p][s]])
            same = cls[i] == cls[j]
            Xo.append((es, not same))
            if not same:
                C.append([-e for e in es])
    for a, s in enumerate(sizes):
        for p, B in enumerate(types):
            z = new()
            if B > s:
                C.append([z])
            if n - B > s:
                C.append([-z])
            for c in range(n):
                Xo.append(([X[i][p][c] for i in rows[a]] + [z], 1 <= c <= B))
    G = [[[None] + [new() for c in range(1, n)] for p in range(L)] for i in range(K)]
    for i in range(K):
        for p in range(L):
            for c in range(1, n):
                C.append([-G[i][p][c]] + [X[i][p][d] for d in range(c, n)])
                for d in range(c, n):
                    C.append([G[i][p][c], -X[i][p][d]])

    def lex(i, j):
        prev = None
        for p in range(L):
            for c in range(1, n):
                C.append(([-prev] if prev else []) + [-G[i][p][c], G[j][p][c]])
            eq = new()
            if prev:
                C.append([-eq, prev])
            for c in range(n):
                C.append([-eq, -X[i][p][c], X[j][p][c]])
                C.append(([-prev] if prev else []) + [eq, -X[i][p][c], -X[j][p][c]])
            prev = eq
        C.append([-prev])
    for a in rows:
        for i, j in zip(rows[a], rows[a][1:]):
            lex(i, j)
    for a in range(len(sizes) - 1):
        if sizes[a] == sizes[a + 1]:
            lex(rows[a][0], rows[a + 1][0])
    if cnf_path:
        write_cnf(cnf_path, nv[0], C, Xo)
        return None, None
    s_ = pycryptosat.Solver(time_limit=T, threads=1)
    for c in C:
        s_.add_clause(c)
    for vs, rhs in Xo:
        s_.add_xor_clause(vs, rhs)
    sat, sol = s_.solve()
    if sat and want:
        return sat, [tuple(next(c for c in range(n) if sol[X[i][p][c]]) for p in range(L)) for i in range(K)]
    return sat, None


def write_cnf(path, nv, clauses, xors):
    """Pure CNF: each parity constraint becomes a chain of 2-input XOR gates."""
    out = [list(c) for c in clauses]
    for vs, rhs in xors:
        vs = list(vs)
        if len(vs) == 1:
            out.append([vs[0] if rhs else -vs[0]])
            continue
        acc = vs[0]
        for x in vs[1:]:
            nv += 1
            y = nv
            out += [[-y, acc, x], [-y, -acc, -x], [y, -acc, x], [y, acc, -x]]
            acc = y
        out.append([acc if rhs else -acc])
    with open(path, "w") as f:
        f.write(f"p cnf {nv} {len(out)}\n")
        for c in out:
            f.write(" ".join(map(str, c)) + " 0\n")


if __name__ == "__main__":
    sizes = [int(x) for x in sys.argv[1].split(",")]
    types = [int(x) for x in sys.argv[2].split(",")]
    T = float(sys.argv[sys.argv.index("--time") + 1]) if "--time" in sys.argv else 600
    t0 = time.time()
    nn = int(sys.argv[sys.argv.index('--n') + 1]) if '--n' in sys.argv else 10
    sat, rows = solve(sizes, types, T, want=True, n=nn)
    print(f"sizes={sizes} types={types}: {'SAT' if sat else ('UNSAT' if sat is False else 'UNKNOWN')} "
          f"{time.time() - t0:.1f}s", flush=True)
