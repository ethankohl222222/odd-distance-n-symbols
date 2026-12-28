#!/usr/bin/env python3
"""Checks the finite claims in PROOF.md. Standard library only.

    python3 verify.py            run all checks (takes a few seconds)
    python3 verify.py show 5 6   print the collection built for length 5 over 6 symbols
"""
import sys
from itertools import combinations, product
from math import comb


def d(x, y):
    return sum(a != b for a, b in zip(x, y))


def all_odd(S):
    return len(set(S)) == len(S) and all(d(x, y) % 2 == 1 for x, y in combinations(S, 2))


def eps(l):
    """The correction term: f(l, n) is compared with l(n-2) + eps(l)."""
    return {0: 1, 1: 2, 2: -1, 3: 0}[l % 4]


# ------------------------------------------------------------- the construction
def stars(rows, symbols):
    """Replace * by each of the given symbols."""
    return [tuple(a if c == "*" else int(c) for c in r) for r in rows for a in symbols]


def gadget(n):
    return [(0, 0, 0, 0)] + stars(["*101", "0*11", "10*1", "000*"], range(2, n))


PARTNER = (1, 1, 1, 1)
SIX = ["*01200", "2*0120", "12*222", "202*12", "1000*1", "20121*"]
SIX_EXTRA = ["021022", "210120", "022221", "122200", "002210"]


def base(l, n):
    if l == 0:
        return [()]
    if l == 1:
        return [(a,) for a in range(n)]
    if l == 3:
        return stars(["*01", "1*0", "01*"], range(2, n))
    if l == 6:
        return [tuple(map(int, r)) for r in SIX_EXTRA] + stars(SIX, range(3, n))


def build(l, n):
    if l in (0, 1, 3, 6):
        return base(l, n)
    S = build(l - 4, n)
    return [g + S[0] for g in gadget(n)] + [PARTNER + s for s in S[1:]]


# ------------------------------------------- exhaustive search for tiny cases
def exhaustive(l, n):
    """True maximum by complete search. The string 00...0 may be assumed to be present."""
    words = [w for w in product(range(n), repeat=l) if d(w, (0,) * l) % 2 == 1]
    nb = {w: {v for v in words if d(v, w) % 2 == 1} for w in words}
    best = 1

    def grow(cand, size):
        nonlocal best
        best = max(best, size)
        order, colour, rest, k = [], [], set(cand), 0      # greedy colouring gives an upper bound
        while rest:
            k += 1
            free = set(rest)
            while free:
                v = min(free)
                order.append(v); colour.append(k)
                free.discard(v); free -= nb[v]; rest.discard(v)
        cand = set(cand)
        for v, col in zip(reversed(order), reversed(colour)):
            if size + col <= best:
                return
            grow(cand & nb[v], size + 1)
            cand.discard(v)

    grow(words, 1)
    return best


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            h = v.bit_length()
            if h not in pivots:
                pivots[h] = v
                break
            v ^= pivots[h]
    return len(pivots)


def large_n_steps(l, n):
    """Section 4: the vectors z_i exist, are orthogonal to the strings and independent."""
    S = build(l, n)
    e = lambda i, a: 1 << (i * n + a)
    X = [sum(e(i, a) for i, a in enumerate(s)) for s in S]
    dot = lambda u, v: bin(u & v).count("1") % 2
    z = []
    for i in range(l):
        groups = {}
        for a in range(n):
            v = e(i, a)
            for s, x in zip(S, X):
                if s[i] == a:
                    v ^= x
            groups.setdefault(v, []).append(a)
        z.append(max(groups, key=lambda v: len(groups[v])))
    ones = [sum(e(j, a) for a in range(n)) for j in range(l)]
    Z = [z[0] ^ v for v in z[1:]] + [ones[0] ^ v for v in ones[1:]]
    return rank(X) == len(S) and all(dot(v, x) == 0 for v in Z for x in X) and rank(Z) == 2 * l - 2


# ------------------------------------------------------------------- checks
def main():
    ok = True

    def report(name, good):
        nonlocal ok
        ok &= bool(good)
        print(("PASS  " if good else "FAIL  ") + name)

    report("gadget: 4(n-2) + 1 strings, all distances odd, even distance to 1111 (n = 3..12)",
           all(len(G) == 4 * (n - 2) + 1 and all_odd(G) and all(d(g, PARTNER) % 2 == 0 for g in G)
               for n in range(3, 13) for G in [gadget(n)]))
    report("construction: l(n-2) + eps(l) strings, all distances odd (n = 4..12, l = 0..24, l != 2)",
           all(len(S) == l * (n - 2) + eps(l) and all_odd(S) and all(max(s, default=0) < n for s in S)
               for n in range(4, 13) for l in range(25) if l != 2 for S in [build(l, n)]))

    def through_strings(K):
        return sum(comb(K, t) * (-1) ** (t * (t + 1) // 2) for t in range(K + 1))
    report("signed counts for n = 4k agree exactly when l = 0, 1 (mod 4) (k <= 6, l <= 40)",
           all(((-4) ** (k * l) == 2 ** l * through_strings(l * (4 * k - 2))) == (l % 4 in (0, 1))
               for k in range(1, 7) for l in range(1, 41)))
    report("complete search: f(3, n) = 3n - 6 for n = 4..6, f(4, 4) = 9",
           all(exhaustive(3, n) == 3 * n - 6 for n in range(4, 7)) and exhaustive(4, 4) == 9)
    report("four symbols: 2l + (1, 2, 0, 0) matches OEIS A128037 (l = 1..7)",
           [2 * l + max(eps(l), 0) for l in range(1, 8)] == [4, 4, 6, 9, 12, 12, 14])
    report("large n: every step of Section 4 holds on the constructed collections",
           all(large_n_steps(l, n) for l, n in [(3, 9), (4, 9), (4, 10), (5, 9), (7, 10), (8, 9), (9, 10)]))
    print("\nall checks passed" if ok else "\nSOME CHECKS FAILED")
    return ok


if __name__ == "__main__":
    if len(sys.argv) == 4 and sys.argv[1] == "show":
        l, n = int(sys.argv[2]), int(sys.argv[3])
        if l == 2 or n < 4:
            sys.exit("needs n >= 4 and a length other than 2")
        S = build(l, n)
        print(f"length {l}, {n} symbols: {len(S)} strings, all distances odd: {all_odd(S)}")
        print("\n".join(" ".join(map(str, s)) for s in S))
    else:
        sys.exit(0 if main() else 1)
