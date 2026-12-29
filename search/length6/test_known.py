"""Soundness test: known largest collections must satisfy every constraint of the case model
(symmetry breaking off, since a known collection need not be in lex-least form)."""
import os
import sys
from itertools import combinations
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", ".."))
sys.path.insert(0, HERE)
from verify import plane_seed, SAT_66, all_odd_fast
from model import Model
import pycryptosat


def normal_forms(S, n):
    l = len(S[0])
    z = []
    for p in range(l):
        f = [sum(x[p] == a for x in S) for a in range(n)]
        ev = [a for a in range(n) if f[a] % 2 == 0]
        assert len(ev) == 1
        z.append(ev[0])
    S = [tuple(0 if a == z[p] else (z[p] if a == 0 else a) for p, a in enumerate(x)) for x in S]
    for p in range(l):
        if any(sum(a != b for a, b in zip(x, y)) == 1 and x[p] != y[p] for x, y in combinations(S, 2)):
            continue  # place p has a line
        T = [(x[p],) + tuple(x[q] for q in range(l) if q != p) for x in S]
        cnt = {a: sum(t[0] == a for t in T) for a in range(1, n)}
        order = sorted(range(1, n), key=lambda a: -cnt[a])
        relab = {0: 0, **{a: i + 1 for i, a in enumerate(order)}}
        T = sorted(((relab[t[0]],) + t[1:] for t in T), key=lambda t: t[0])
        sizes = [sum(t[0] == a for t in T) for a in range(n)]
        yield p, sizes, T


def test(S, n, name, extra_off=()):
    assert all_odd_fast(S, n) and len(S) == 6 * (n - 2) + 1
    for p, sizes, T in normal_forms(S, n):
        m = Model(n, sizes, off={"S", *extra_off})
        s = pycryptosat.Solver(threads=1)
        for c in m.clauses:
            s.add_clause(c)
        for vs, rhs in m.xors:
            s.add_xor_clause(vs, rhs)
        assum = [m.X[i][q][T[i][q + 1]] for i in range(len(T)) for q in range(5)]
        sat, _ = s.solve(assum)
        print(f"{name}: line-free place {p}, pattern {sizes}: {'consistent' if sat else 'REJECTED'}")


if __name__ == "__main__":
    n = 6
    T, _ = plane_seed(6)
    test(T, n, "plane")
    for k, s in enumerate(SAT_66):
        test([tuple(map(int, w)) for w in s.split()], n, f"SAT_66[{k}]")
    for f in sys.argv[1:]:
        for line in open(f):
            if line.startswith(("0", "1", "2", "3", "4", "5", "6", "7", "8", "9")) and " " in line:
                test([tuple(map(int, w)) for w in line.split()], n, f)
