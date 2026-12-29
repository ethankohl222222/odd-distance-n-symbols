#!/usr/bin/env python3
"""The full model described in README.md, part 2: 6(n-2)+1 strings of length 6 over n symbols, place 0
line-free with the given symbol counts there (m0 zeros, then s_1 >= ... >= s_{n-1}), partner
normalised to 000000.

Only the five other places are unknown. Rows are grouped by their symbol at place 0 (their class).
Definitional constraints (always on):
  one-hot cells; within a class odd distance on places 1..5, across classes even and nonzero
  (nonzero because place 0 has no line).
Constraints from Theorem 5 (each can be switched off for testing with --off):
  W  every string has an even number of nonzero places                            (a)
  P0 pair rule between place 0 and the other places                                (b)
  C  a class with an odd count of a symbol uses it; it has at most s_a odd symbols
  F  frequency parity at places 1..5: 0 even, other symbols odd                    (a)
  M  mod-4 law at places 1..5                                                      (c)
  Z  every place uses 0 (only when length 6 < n)                                   (e)
  U  at every place, a zero count m forces every other symbol to occur
     at least min_class(m) times (cases.py; see README.md, part 1)
  PP pair rule between two of the places 1..5                                      (b)
  L  at most one class holds lines in each direction, and a line forces r = 1     (d), (c)
With --types B1,...,B5 (sorted): the place types of README.md, part 1, with the nonzero symbols at each
place renamed so that sigma = {1..B}.
Symmetry breaking S (lex-leader constraints for one row-major order, so they hold together):
  rows sorted inside each class, equal-size classes ordered by first row, value precedence of the
  symbols inside {1..B} and inside {B+1..n-1} at each place, places of equal type in lex order.

usage: python3 model.py n m0,s1,...,s_{n-1} [--types B1,...,B5] [--time T] [--off W,P0,...] [--cnf file]
  python3 model.py 10 22,3,3,3,3,3,3,3,3,3 --types 1,1,1,1,3     (no solution, a few minutes)
"""
import sys
import time
from itertools import combinations


class Model:
    def __init__(self, n, sizes, off=(), places=5, types=None):
        self.n, self.sizes, self.L = n, list(sizes), places
        self.off = set(off)
        self.types = list(types) if types else None   # B_v for each place, sorted
        self.K = sum(sizes)
        self.cls = [a for a, m in enumerate(sizes) for _ in range(m)]
        self.nv = 0
        self.clauses, self.xors = [], []
        self.build()

    def new(self):
        self.nv += 1
        return self.nv

    def build(self):
        n, L, K, cls = self.n, self.L, self.K, self.cls
        C, X_ = self.clauses, self.xors
        X = self.X = [[[self.new() for s in range(n)] for p in range(L)] for i in range(K)]
        for i in range(K):
            for p in range(L):
                v = X[i][p]
                C.append(list(v))
                for a in range(n):
                    for b in range(a + 1, n):
                        C.append([-v[a], -v[b]])
        # pairwise distances
        E = self.E = {}
        for i in range(K):
            for j in range(i + 1, K):
                es = []
                for p in range(L):
                    e = self.new()
                    es.append(e)
                    E[i, j, p] = e
                    for s in range(n):
                        C.append([-X[i][p][s], -X[j][p][s], e])
                        C.append([-e, -X[i][p][s], X[j][p][s]])
                diff = cls[i] != cls[j]
                # agreements on places 1..5: even inside a class (distance odd there), odd across
                X_.append((es, diff))
                if diff:
                    C.append([-e for e in es])
        on = lambda k: k not in self.off
        if on("W"):  # class-0 strings have an odd number of zeros among the 5 places, others even
            for i in range(K):
                X_.append(([X[i][p][0] for p in range(L)], cls[i] == 0))
        rows = {a: [i for i in range(K) if cls[i] == a] for a in range(n)}
        if on("P0") or on("C"):
            # Par[a, v, b] = parity of the number of class-a strings with b at place v
            Par = self.Par = {}
            for a in range(n):
                for v in range(L):
                    for b in range(n):
                        Par[a, v, b] = self.new()
                        X_.append(([X[i][v][b] for i in rows[a]] + [Par[a, v, b]], False))
        if on("P0"):
            for a in range(1, n):
                for v in range(L):
                    for b in range(1, n):
                        X_.append(([Par[0, v, 0], Par[0, v, b], Par[a, v, 0], Par[a, v, b]], True))
        if on("C"):
            for a in range(n):
                for v in range(L):
                    for b in range(n):
                        C.append([-Par[a, v, b]] + [X[i][v][b] for i in rows[a]])
                    if self.sizes[a] < n:
                        self.at_most([Par[a, v, b] for b in range(n)], self.sizes[a])
        if on("F"):
            for p in range(L):
                for s in range(n):
                    X_.append(([X[i][p][s] for i in range(K)], s != 0))
        self.beta = [self.new() for p in range(L)]  # r_p = 1 + 2 beta_p
        if on("M"):
            for p in range(L):
                for s in range(n):
                    self.mod4([X[i][p][s] for i in range(K)], 0 if s == 0 else 1, self.beta[p])
        if on("Z") and L + 1 < n:
            for p in range(L):
                C.append([X[i][p][0] for i in range(K)])
        if self.types:
            # relabel so that sigma_v = {1..B}: partner class has pi(b) = o for b <= B, 1 - o for b > B;
            # a nonzero class has odd counts exactly on {1..B} (even zeros) or on the complement (odd zeros)
            for v in range(L):
                B = self.types[v]
                for b in range(1, n):
                    X_.append(([Par[0, v, b], Par[0, v, 0]], b > B))
                for a in range(1, n):
                    for c in range(1, n):
                        X_.append(([Par[a, v, c], Par[a, v, 0]], c <= B))
        if on("U"):
            from cases import min_class
            lo = {m: min_class(m, n) for m in range(0, K + 1, 2)}
            self.Zc = []
            for p in range(L):
                Zc = self.counter([X[i][p][0] for i in range(K)], K)   # Zc[k] = [#zeros >= k]
                self.Zc.append(Zc)
                need = {}
                for m in range(0, K + 1, 2):
                    if lo[m] is None:     # this zero count is impossible
                        cl = ([-Zc[m]] if m > 0 else []) + ([Zc[m + 1]] if m + 1 <= K else [])
                        C.append(cl)
                    elif lo[m] > 1:
                        need[m] = lo[m]
                top = max(need.values(), default=1)
                if top > 1:
                    for s in range(1, n):
                        Cs = self.counter([X[i][p][s] for i in range(K)], top)
                        for m, t in need.items():
                            # zeros <= m  ->  count of s >= t
                            C.append(([Zc[m + 1]] if m + 1 <= K else []) + [Cs[t]])
        if on("PP"):
            for u, v in combinations(range(L), 2):
                P = {}
                for a in range(n):
                    for b in range(n):
                        ys = []
                        for i in range(K):
                            y = self.new()
                            ys.append(y)
                            C.append([-y, X[i][u][a]])
                            C.append([-y, X[i][v][b]])
                            C.append([y, -X[i][u][a], -X[i][v][b]])
                        P[a, b] = self.new()
                        X_.append((ys + [P[a, b]], False))
                for a in range(1, n):
                    for b in range(1, n):
                        X_.append(([P[0, 0], P[0, b], P[a, 0], P[a, b]], True))
        if on("L"):
            for v in range(L):
                H = {a: self.new() for a in range(n)}
                for a in range(n):
                    for i, j in combinations(rows[a], 2):
                        # i, j differ exactly at v (inside a class the agreements are even, so 4)
                        C.append([-E[i, j, p] for p in range(L) if p != v] + [H[a]])
                        C.append([-E[i, j, p] for p in range(L) if p != v] + [-self.beta[v]])
                for a, b in combinations(range(n), 2):
                    C.append([-H[a], -H[b]])
        if on("S"):
            self.symmetry(rows)

    def counter(self, lits, M):
        """R[k] <-> (number of true lits >= k), k = 1..M (two-way sequential counter). R[0] unused."""
        C = self.clauses
        prev = None
        for i, x in enumerate(lits):
            cur = [None] + [self.new() for k in range(1, M + 1)]
            for k in range(1, M + 1):
                p_k = prev[k] if prev else None           # count of earlier >= k
                p_k1 = (prev[k - 1] if k > 1 else True) if prev else (True if k == 1 else None)
                # cur[k] <-> p_k or (x and p_k1)
                if p_k:
                    C.append([-p_k, cur[k]])
                if p_k1 is True:
                    C.append([-x, cur[k]])
                    C.append([-cur[k], x] + ([p_k] if p_k else []))
                elif p_k1 is None:
                    C.append([-cur[k]] + ([p_k] if p_k else []))
                else:
                    C.append([-x, -p_k1, cur[k]])
                    C.append([-cur[k], x] + ([p_k] if p_k else []))
                    C.append([-cur[k], p_k1] + ([p_k] if p_k else []))
            prev = cur
        return prev

    def at_most(self, lits, k):
        R = self.counter(lits, k + 1)
        self.clauses.append([-R[k + 1]])

    def mod4(self, lits, want, sel):
        """count(lits) = want + 2*sel (mod 4), with a two-way counter."""
        C = self.clauses
        S = [[self.new() for r in range(4)] for i in range(len(lits) + 1)]
        C.append([S[0][0]])
        for r in (1, 2, 3):
            C.append([-S[0][r]])
        for i, x in enumerate(lits):
            for r in range(4):
                a, b, nx = S[i][r], S[i][(r - 1) % 4], S[i + 1][r]
                C += [[-a, x, nx], [-b, -x, nx], [-nx, x, a], [-nx, -x, b]]
        end = S[len(lits)]
        C.append([sel, end[want]])
        C.append([-sel, end[(want + 2) % 4]])

    def symmetry(self, rows):
        n, L, K, X, C = self.n, self.L, self.K, self.X, self.clauses
        G = [[[None] + [self.new() for c in range(1, n)] for p in range(L)] for i in range(K)]
        for i in range(K):
            for p in range(L):
                for c in range(1, n):
                    C.append([-G[i][p][c]] + [X[i][p][d] for d in range(c, n)])
                    for d in range(c, n):
                        C.append([G[i][p][c], -X[i][p][d]])

        def lex(a, b, strict):
            prev = None
            for (ia, pa), (ib, pb) in zip(a, b):
                for c in range(1, n):
                    C.append(([-prev] if prev else []) + [-G[ia][pa][c], G[ib][pb][c]])
                eq = self.new()
                if prev:
                    C.append([-eq, prev])
                for c in range(n):
                    C.append([-eq, -X[ia][pa][c], X[ib][pb][c]])
                    C.append(([-prev] if prev else []) + [eq, -X[ia][pa][c], -X[ib][pb][c]])
                prev = eq
            if strict:
                C.append([-prev])
        for a in range(n):
            for i, j in zip(rows[a], rows[a][1:]):
                lex([(i, p) for p in range(L)], [(j, p) for p in range(L)], True)
        for a in range(1, n - 1):
            if self.sizes[a] == self.sizes[a + 1]:
                i, j = rows[a][0], rows[a + 1][0]
                lex([(i, p) for p in range(L)], [(j, p) for p in range(L)], True)
        for p in range(L - 1):
            if self.types and self.types[p] != self.types[p + 1]:
                continue
            lex([(i, p) for i in range(K)], [(i, p + 1) for i in range(K)], False)
        for p in range(L):
            for c in range(1, n - 1):
                if self.types and c == self.types[p]:
                    continue          # c and c+1 lie in different groups {1..B}, {B+1..}
                seen = None
                for i in range(K):
                    s = self.new()
                    C.append([-s, X[i][p][c]] + ([seen] if seen else []))
                    C.append([s, -X[i][p][c]])
                    if seen:
                        C.append([s, -seen])
                    C.append([-X[i][p][c + 1]] + ([seen] if seen else []))
                    seen = s

    def decode(self, sol):
        return [(self.cls[i],) + tuple(next(s for s in range(self.n) if sol[self.X[i][p][s]])
                                      for p in range(self.L)) for i in range(self.K)]

    def write_cnf(self, path):
        """Pure CNF: each parity constraint becomes a chain of 2-input XOR gates."""
        nv = self.nv
        out = [list(c) for c in self.clauses]
        for vs, rhs in self.xors:
            vs = list(vs)
            if len(vs) == 1:
                out.append([vs[0] if rhs else -vs[0]])
                continue
            acc = vs[0]
            for x in vs[1:]:
                nv += 1
                y = nv  # y = acc xor x
                out += [[-y, acc, x], [-y, -acc, -x], [y, -acc, x], [y, acc, -x]]
                acc = y
            out.append([acc if rhs else -acc])
        with open(path, "w") as f:
            f.write(f"p cnf {nv} {len(out)}\n")
            for c in out:
                f.write(" ".join(map(str, c)) + " 0\n")
        return nv, len(out)


def check(S, n):
    """Independent check of a found collection."""
    from itertools import combinations as cb
    ok = len(set(S)) == len(S) and all(sum(a != b for a, b in zip(x, y)) % 2 == 1 for x, y in cb(S, 2))
    return ok and all(0 <= a < n for x in S for a in x)


def main():
    args = sys.argv[1:]
    n = int(args[0])
    sizes = list(map(int, args[1].split(",")))
    T = float(args[args.index("--time") + 1]) if "--time" in args else 600
    off = args[args.index("--off") + 1].split(",") if "--off" in args else []
    t0 = time.time()
    ty = [int(x) for x in args[args.index("--types") + 1].split(",")] if "--types" in args else None
    m = Model(n, sizes, off, types=ty)
    tb = time.time() - t0
    print(f"n={n} sizes={sizes} off={off}: {m.nv} vars, {len(m.clauses)} clauses, {len(m.xors)} xors "
          f"(built in {tb:.1f}s)", flush=True)
    if "--cnf" in args:
        print("cnf", m.write_cnf(args[args.index("--cnf") + 1]), flush=True)
        return
    import pycryptosat
    s = pycryptosat.Solver(time_limit=T, threads=1)
    for c in m.clauses:
        s.add_clause(c)
    for vs, rhs in m.xors:
        s.add_xor_clause(vs, rhs)
    t0 = time.time()
    sat, sol = s.solve()
    dt = time.time() - t0
    if sat is None:
        print(f"RESULT UNKNOWN {dt:.0f}s", flush=True)
    elif not sat:
        print(f"RESULT UNSAT {dt:.1f}s", flush=True)
    else:
        S = m.decode(sol)
        print(f"RESULT SAT {dt:.1f}s check={check(S, n)} size={len(S)}", flush=True)
        print(" ".join("".join(map(str, x)) for x in S), flush=True)


if __name__ == "__main__":
    main()
