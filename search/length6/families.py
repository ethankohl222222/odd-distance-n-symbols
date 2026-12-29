#!/usr/bin/env python3
"""Second check of Lemma 10 (PROOF.md, Section 11.3), with a SAT solver.  Needs: pip install pycryptosat

Tails are strings of length 5 over 10 symbols (Section 11.3 explains why 10 are enough for every n).  A class of s tails has odd
distances; different classes have even distances, never 0.  At place q the symbols with an odd count in a class are 0..b_q-1, or,
where a class is large enough, exactly the others (complementary sets, only possible for n = 10).

usage: python3 search/length6/families.py      (one to two minutes)
"""
import sys
import time
from itertools import combinations
import pycryptosat

N, L = 10, 5


class Family:
    def __init__(self, b, sizes, extra=0, order_from=0):
        """classes with the given sizes, then `extra` single tails at even distance from everything before them.
        Rows of a class are sorted; classes of equal size with index >= order_from are ordered by their first row; symbols
        inside 0..b-1 and inside b..9 appear in increasing order (all of this holds for the smallest arrangement)."""
        self.nv, self.C, self.Xo = 0, [], []
        cls = [a for a, s in enumerate(sizes) for _ in range(s)] + [len(sizes) + i for i in range(extra)]
        K = len(cls)
        self.rows = {a: [i for i in range(K) if cls[i] == a] for a in range(len(sizes) + extra)}
        X = self.X = [[[self.new() for _ in range(N)] for _ in range(L)] for _ in range(K)]
        for x in X:
            for cell in x:
                self.C.append(list(cell))
                self.C += [[-u, -v] for u, v in combinations(cell, 2)]
        for i, j in combinations(range(K), 2):
            es = []
            for q in range(L):
                e = self.new()
                es.append(e)
                for c in range(N):
                    self.C += [[-X[i][q][c], -X[j][q][c], e], [-e, -X[i][q][c], X[j][q][c]]]
            same = cls[i] == cls[j]
            self.Xo.append((es, not same))
            if not same:
                self.C.append([-e for e in es])
        for a, s in enumerate(sizes):
            for q in range(L):
                z = self.new()                      # z = 1: this class shows the complementary set at q
                if b[q] > s:
                    self.C.append([z])
                if N - b[q] > s:
                    self.C.append([-z])
                for c in range(N):
                    self.Xo.append(([X[i][q][c] for i in self.rows[a]] + [z], c < b[q]))
        self.G = [[[None] + [self.new() for _ in range(1, N)] for _ in range(L)] for _ in range(K)]
        for i in range(K):
            for q in range(L):
                for c in range(1, N):
                    self.C.append([-self.G[i][q][c]] + X[i][q][c:])
                    self.C += [[self.G[i][q][c], -v] for v in X[i][q][c:]]
        for a in range(len(sizes)):
            r = self.rows[a]
            for i, j in zip(r, r[1:]):
                self.less(i, j)
            if a >= order_from and a + 1 < len(sizes) and sizes[a] == sizes[a + 1]:
                self.less(r[0], self.rows[a + 1][0])
        for q in range(L):
            for group in (range(b[q]), range(b[q], N)):
                g = list(group)
                for c, d in zip(g, g[1:]):          # c appears before d
                    seen = None
                    for i in range(K):
                        self.C.append([-X[i][q][d]] + ([seen] if seen else []))
                        v = self.new()
                        self.C += [[-v, X[i][q][c]] + ([seen] if seen else []), [v, -X[i][q][c]]]
                        if seen:
                            self.C.append([v, -seen])
                        seen = v

    def new(self):
        self.nv += 1
        return self.nv

    def less(self, i, j):
        """row i comes before row j in dictionary order"""
        X, G, prev = self.X, self.G, None
        for q in range(L):
            p = [-prev] if prev else []
            self.C += [p + [-G[i][q][c], G[j][q][c]] for c in range(1, N)]
            eq = self.new()
            if prev:
                self.C.append([-eq, prev])
            for c in range(N):
                self.C += [[-eq, -X[i][q][c], X[j][q][c]], p + [eq, -X[i][q][c], -X[j][q][c]]]
            prev = eq
        self.C.append([-prev])

    def possible(self):
        s = pycryptosat.Solver(threads=1)
        for c in self.C:
            s.add_clause(c)
        for vs, rhs in self.Xo:
            s.add_xor_clause(vs, rhs)
        return s.solve()[0]


def main():
    ok = True

    def report(text, good):
        nonlocal ok
        ok &= good
        print(("PASS  " if good else "FAIL  ") + text, flush=True)
    t0 = time.time()
    fives = [(1,) * 5, (1, 1, 1, 3, 3), (1, 3, 3, 3, 3), (1, 1, 1, 1, 5), (1, 1, 3, 3, 5), (3, 3, 3, 3, 5), (1, 1, 1, 5, 5),
             (1, 3, 3, 5, 5), (1, 1, 5, 5, 5), (3, 3, 5, 5, 5), (1, 5, 5, 5, 5)]
    largest = []
    for b in fives:
        k = 0
        while Family(b, (5,) * (k + 1)).possible():
            k += 1
        largest.append(k)
    report(f"(a) at most three alike classes of five; largest families per pattern: {largest}", max(largest) == 3)
    threes = [(3, 1, 1, 1, 1), (3, 3, 3, 1, 1), (3, 3, 3, 3, 3)]
    report("(b) three classes of three and one of seven never fit together",
           not any(Family(b, (3, 3, 3, 7)).possible() for b in threes))
    report("(c) three places with |phi| = 3: at most three classes", Family(threes[1], (3,) * 3).possible()
           and not Family(threes[1], (3,) * 4).possible())
    report("(c) five places with |phi| = 3: at most five classes, and no further string next to five",
           Family(threes[2], (3,) * 5).possible() and not Family(threes[2], (3,) * 6).possible()
           and not Family(threes[2], (3,) * 5, extra=1).possible())
    # one place with |phi| = 3.  A class with odd distances shows 0,0,0 at 0, 1, 2 or 4 of the other places; only with exactly one
    # such place are the single 0s in three different strings.  So a counterexample has a class with an even number of such places, or
    # two classes that share a symbol.  Put the class(es) in question first and leave them out of the ordering.
    b, bad = threes[0], False
    F = Family(b, (3,) * 5, order_from=1)
    all0 = []
    for q in range(1, L):
        v = F.new()
        r = F.rows[0]
        F.C += [[-v, F.X[i][q][0]] for i in r] + [[v] + [-F.X[i][q][0] for i in r]]
        all0.append(v)
    F.Xo.append((all0, False))
    bad |= F.possible()
    for q in range(1, L):
        F = Family(b, (3,) * 5, order_from=2)
        shared = []
        for c in range(1, N):
            for i in F.rows[0]:
                for j in F.rows[1]:
                    v = F.new()
                    F.C += [[-v, F.X[i][q][c]], [-v, F.X[j][q][c]]]
                    shared.append(v)
        F.C.append(shared)
        bad |= F.possible()
    report("(c) one place with |phi| = 3: every family of five classes looks as described", not bad
           and Family(b, (3,) * 5).possible())
    print(f"{time.time() - t0:.0f} seconds")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
