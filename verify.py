#!/usr/bin/env python3
"""Checks the finite claims in PROOF.md. Standard library only.

    python3 verify.py            run all checks (one to two minutes)
    python3 verify.py show 5 6   print the collection built for length 5 over 6 symbols
"""
import os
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


# ------------------------------------------------- odd n: Section 7 of PROOF.md
def factor_prime_power(q):
    """(p, m) with q = p^m, or None."""
    for p in range(2, q + 1):
        if q % p == 0:
            m, r = 0, q
            while r % p == 0:
                r //= p
                m += 1
            return (p, m) if r == 1 else None
    return None


def is_prime(q):
    return q > 1 and all(q % k for k in range(2, int(q ** 0.5) + 1))


def field(q):
    """Addition and multiplication tables of the field with q elements (q = p or p^2 or p^3)."""
    p, m = factor_prime_power(q)
    if m == 1:
        return ([[(a + b) % p for b in range(p)] for a in range(p)],
                [[(a * b) % p for b in range(p)] for a in range(p)])
    def has_root(f):  # a polynomial of degree 2 or 3 is irreducible iff it has no root
        return any(sum(c * x ** i for i, c in enumerate(f)) % p == 0 for x in range(p))
    mod = next(list(t) + [1] for t in product(range(p), repeat=m) if not has_root(list(t) + [1]))
    digits = lambda x: [(x // p ** i) % p for i in range(m)]
    number = lambda ds: sum(c * p ** i for i, c in enumerate(ds))
    def mul(a, b):
        res = [0] * (2 * m - 1)
        for i, x in enumerate(digits(a)):
            for j, y in enumerate(digits(b)):
                res[i + j] = (res[i + j] + x * y) % p
        for k in range(len(res) - 1, m - 1, -1):
            c = res[k]
            for t in range(m + 1):
                res[k - m + t] = (res[k - m + t] - c * mod[t]) % p
        return number(res[:m])
    add = [[number([(u + v) % p for u, v in zip(digits(a), digits(b))]) for b in range(q)] for a in range(q)]
    return add, [[mul(a, b) for b in range(q)] for a in range(q)]


def simplex(q, k):
    """The q-ary simplex code of dimension k: q^k strings of length (q^k - 1)/(q - 1)."""
    add, mul = field(q)
    assert all(any(mul[a][b] == 1 for b in range(q)) for a in range(1, q))  # it is a field
    cols = [g for g in product(range(q), repeat=k) if any(g) and g[next(i for i in range(k) if g[i])] == 1]
    code = []
    for msg in product(range(q), repeat=k):
        word = []
        for g in cols:
            v = 0
            for a, b in zip(msg, g):
                v = add[v][mul[a][b]]
            word.append(v)
        code.append(tuple(word))
    return code


def stack(outer, inner):
    """Replace each symbol a of each outer string by the inner string number a."""
    return [tuple(x for a in w for x in inner[a]) for w in outer]


def all_odd_fast(S, n):
    """All distances odd, using bit masks: the number of agreements is a popcount."""
    l = len(S[0])
    masks = [sum(1 << (n * i + a) for i, a in enumerate(w)) for w in S]
    return len(set(S)) == len(S) and all((l - (masks[i] & masks[j]).bit_count()) % 2 == 1
                                         for i in range(len(S)) for j in range(i + 1, len(S)))


def smallest_c(n):
    """Smallest c = 1 (mod 4) with c(n-2) + 2 prime (Section 7.4)."""
    c = 5
    while not is_prime(c * (n - 2) + 2):
        c += 4
    return c


def glue(S, T, partner):
    """Section 9: keep S[0] in front of T, and put the partner behind the other strings of S."""
    return [s + partner for s in S[1:]] + [S[0] + t for t in T]


def plane_seed(n):
    """Section 9: for n = 2 (mod 4) with q = n - 1 a prime power, the plane over q symbols (symbol q
    unused) and its partner, the unused symbol in every place."""
    q = n - 1
    return simplex(q, 2), (q,) * (q + 1)


def blocks(S):
    """Section 8.1: for each place, the lines (blocks of two or more strings differing only there)."""
    found = {}
    for x, y in combinations(S, 2):
        diff = [p for p in range(len(x)) if x[p] != y[p]]
        if len(diff) == 1:
            found.setdefault(diff[0], []).append({x, y})
    lines = {}
    for p, pairs in found.items():
        merged = []
        for pair in pairs:
            hit = [m for m in merged if m & pair]
            new = set(pair).union(*hit) if hit else set(pair)
            merged = [m for m in merged if not (m & pair)] + [new]
        lines[p] = merged
    return lines


def shape(S, n):
    """Check the six parts of Theorem 5 (Section 10) on a collection of l(n-2)+1 strings, l and n even.
    Returns a dict part -> True/False."""
    l = len(S[0])
    res = {}
    freq = [[sum(1 for x in S if x[p] == a) for a in range(n)] for p in range(l)]
    evens = [[a for a in range(n) if freq[p][a] % 2 == 0] for p in range(l)]
    res["a"] = all(len(e) == 1 for e in evens)
    if not res["a"]:
        return res
    z = tuple(e[0] for e in evens)
    res["a"] &= all(d(x, z) % 2 == 0 for x in S)
    # relabel so that the partner is 0...0
    S = [tuple(0 if a == z[p] else (z[p] if a == 0 else a) for p, a in enumerate(x)) for x in S]
    res["b"] = all(sum(1 for x in S if x[u] in (0, a) and x[v] in (0, b)) % 2 == 1
                   for u in range(l) for v in range(l) if u != v
                   for a in range(1, n) for b in range(1, n))
    res["c"] = all(len({sum(1 for x in S if x[p] == a) % 4 for a in range(1, n)}) == 1 for p in range(l))
    lemma7 = True
    for u in range(l):
        par = {}
        for a in range(1, n):
            C = [x for x in S if x[u] == a]
            par[a] = [frozenset(c for c in range(n) if sum(1 for x in C if x[j] == c) % 2)
                      for j in range(l) if j != u]
        for a, b in combinations(range(1, n), 2):
            comp = 0
            for A, B in zip(par[a], par[b]):
                if A != B:
                    lemma7 &= A == frozenset(range(n)) - B
                    comp += 1
            lemma7 &= comp % 2 == 0
    res["lemma 7"] = lemma7
    lines = blocks(S)
    res["d"] = all(len(v) == 1 for v in lines.values())
    zero_free = [p for p in range(l) if all(x[p] != 0 for x in S)]
    res["e"] = not zero_free or l >= n
    res["f"] = l % 4 != 2 or len(lines) < l
    return res


SAT_66 = ["000011 000102 001113 002113 003113 004003 004121 004131 004141 004151 004212 004312 004412 "
          "004512 005113 010004 020004 030004 040004 050004 100005 200005 300005 400005 500005",
          "001111 010002 111223 112124 112215 211333 213134 213315 311443 314144 314415 411553 415154 "
          "415515 500113 501014 501105 512221 513331 514441 515551 521112 531112 541112 551112"]


def lemma4_steps(S, n):
    """Section 8.2: the vectors d_B for one block per direction lie in U, are orthogonal to every string,
    and have Gram matrix J - I. Returns the number of directions with lines, or None if a step fails."""
    l = len(S[0])
    e = lambda i, a: 1 << (i * n + a)
    ones = lambda i: sum(e(i, a) for a in range(n))
    X = [sum(e(i, a) for i, a in enumerate(s)) for s in S]
    dot = lambda u, w: bin(u & w).count("1") % 2
    blocks = {}
    for x, y in combinations(S, 2):
        diff = [i for i in range(l) if x[i] != y[i]]
        if len(diff) == 1 and diff[0] not in blocks:
            blocks[diff[0]] = x
    D = []
    for i, b in blocks.items():
        d = 0
        for j in range(l):
            if j != i: d ^= ones(j) ^ e(j, b[j])
        parities = {bin((d >> (j * n)) & ((1 << n) - 1)).count("1") % 2 for j in range(l)}
        if parities != {0} or any(dot(d, x) for x in X): return None
        D.append(d)
    k = len(D)
    if any(dot(D[a], D[b]) != (a != b) for a in range(k) for b in range(k)): return None
    if len(S) > l * (n - 1) + 1 - k + (k % 2): return None
    return k


TABLE = {15: 5, 21: 5, 33: 5, 35: 5, 39: 17, 45: 9, 51: 9, 55: 9, 57: 5, 63: 5, 65: 5, 69: 5, 75: 5,
         77: 9, 85: 33, 87: 17, 91: 21, 93: 5, 95: 5, 99: 5}


# ------------------------------------------------------------------- checks
# ------------------------------------------------------------- length 6 (Section 11)
# collections of 24 strings of length 6 over 6 symbols that cannot be extended (found by random search); in the first, two places have
# only symbols of odd frequency, in the other two four places do
MAX_24 = [
    "002354 003255 012104 103202 121150 121151 121153 131354 141354 151354 201002 202055 213455 215052 220224 223414 223434 223444 "
    "224224 323024 413252 425152 425305 523024",
    "052555 101250 102400 111052 121052 132441 132443 132444 133145 134145 135145 141052 151000 151155 151212 151222 151232 202102 "
    "230250 250040 250455 352555 452555 552555",
    "000550 101215 102222 103234 120415 121010 121155 130422 132020 132152 150434 153030 153154 200550 300051 300053 300100 300140 "
    "304450 305450 310250 340250 400550 500550"]
# a collection of 24 strings where symbol 0 occurs three times at place 4 and its class has the form of Lemma 12
BLOCK_24 = ("000150 101301 102344 103315 104322 115133 120444 122054 122540 130422 134052 134520 140401 141051 141500 150415 153055 "
            "153510 200150 300150 400150 500553 505450 510350", 4, 0)


def words(s):
    return [tuple(map(int, w)) for w in s.split()]


def kernel(rows, width):
    """basis of all v with v.r = 0 (mod 2) for the given rows (bit masks)"""
    piv = {}
    for r in rows:
        for b, pr in piv.items():
            if r >> b & 1:
                r ^= pr
        if r:
            b = r.bit_length() - 1
            for b2 in piv:
                if piv[b2] >> b & 1:
                    piv[b2] ^= r
            piv[b] = r
    basis = []
    for f in range(width):
        if f not in piv:
            basis.append(1 << f | sum(1 << b for b, pr in piv.items() if pr >> f & 1))
    return basis


def lemma8_steps(S, n):
    """Check Lemma 8 and the statements in its proof on an odd collection of l(n-2) strings, l and n = 2 (mod 4)."""
    l, K = len(S[0]), len(S)
    assert K == l * (n - 2) and l % 4 == 2 and n % 4 == 2
    block = [((1 << n) - 1) << (p * n) for p in range(l)]
    vec = [sum(1 << (p * n + a) for p, a in enumerate(x)) for x in S]
    dot = lambda u, v: bin(u & v).count("1") % 2
    Q = lambda v: bin(v).count("1") // 2 % 2
    H = kernel(vec + [block[0] ^ b for b in block[1:]], l * n)         # orthogonal to S, blocks of equal parity
    if len(H) != l + 1:
        return False
    g = 0
    for x in vec:
        g ^= x
    ge = g ^ block[0]
    odd = [v for v in H if dot(v, block[0]) == 1]                       # odd blocks
    if not odd:
        return False
    h = odd[0]
    k = h ^ ge                                                         # h' in the text
    good = Q(h) == Q(k) == Q(ge) == 1 and dot(h, k) == dot(h, ge) == dot(k, ge) == 1 and all(dot(ge, x) == 0 for x in vec)
    mu = [[sum(x[p] == a for x in S) for a in range(n)] for p in range(l)]
    label = [[(h >> (p * n + a) & 1, k >> (p * n + a) & 1) for a in range(n)] for p in range(l)]
    N = {}
    for p, q in combinations(range(l), 2):
        N[p, q] = [[0] * n for _ in range(n)]
        for x in S:
            N[p, q][x[p]][x[q]] += 1
    count = lambda p, a, q, c: N[p, q][a][c] if p < q else N[q, p][c][a]
    phi = lambda p, a, q: {c for c in range(n) if count(p, a, q, c) % 2}
    for p in range(l):
        ev = [a for a in range(n) if mu[p][a] % 2 == 0]
        rest = {mu[p][a] % 4 for a in range(n) if a not in ev}
        good &= len(ev) in (0, 2) and (not ev or (len(rest) == 1 and all((mu[p][a] + min(rest)) % 4 == 1 for a in ev)))   # (a)
        good &= sum(m == 0 for m in mu[p]) <= 1                                                                          # (c)
        for a, b in combinations(range(n), 2):
            m = mu[p][a] + mu[p][b]
            if label[p][a] == label[p][b]:                                                                               # (i)
                good &= mu[p][a] % 2 == 1 and (mu[p][a] - mu[p][b]) % 4 == 0
            else:                                                                                                        # (ii)
                good &= m % 4 in (0, 1)
            if mu[p][a] % 2 and (mu[p][a] - mu[p][b]) % 4 == 0:                                                          # (b)
                good &= label[p][a] == label[p][b] and all(len(phi(p, a, q) ^ phi(p, b, q)) in (0, n)
                                                           for q in range(l) if q != p)
    for p, q in combinations(range(l), 2):                              # the formula for |A n B| in the proof of (d)
        for a, b in combinations(range(n), 2):
            for c, e in combinations(range(n), 2):
                s = N[p, q][a][c] + N[p, q][a][e] + N[p, q][b][c] + N[p, q][b][e]
                good &= s % 2 == sum((label[p][a][i] ^ label[p][b][i]) & (label[q][c][i] ^ label[q][e][i]) for i in (0, 1)) % 2
    for x in S:                                                         # (d)
        pr = [p for p in range(l) if mu[p][x[p]] == 1]
        for p, q in combinations(pr, 2):
            good &= sum(N[p, q][a][c] % 2 for a in range(n) if a != x[p] for c in range(n) if c != x[q]) >= (n - 1) * (n - 3)
    return good


def families(n, b, sizes, comp=False):
    """All families of classes of tails with the given sizes, up to symmetry (each at least once).

    Tails are strings of length 5 over 0..n-1.  Distances are odd inside a class, even and not 0 between classes.  In every class
    the symbols with an odd count at place q are 0..b[q]-1 or (only if comp) exactly the others.  Among all arrangements that
    differ by renaming, look at the one that is smallest when read row by row.  In it the rows of a class increase, classes of
    equal size are ordered by their first row, places with equal b are ordered, and new symbols appear in increasing order."""
    total = n ** 5
    pw = [n ** (4 - q) for q in range(5)]
    show = []                                                           # show[q][c]: bit set of the tails with symbol c at place q
    for q in range(5):
        unit = sum(1 << (pw[q] * n * r) for r in range(n ** q))
        show.append([unit * (((1 << pw[q]) - 1) << (pw[q] * c)) for c in range(n)])
    upto = [[0] for _ in range(5)]
    for q in range(5):
        for c in range(n):
            upto[q].append(upto[q][-1] | show[q][c])
    rows, first = [], [0] * len(sizes)

    def allowed(used):
        s = (1 << total) - 1
        for q in range(5):
            lo, hi = min(used[q][0] + 1, b[q]), min(b[q] + used[q][1] + 1, n)
            s &= upto[q][lo] | (upto[q][hi] & ~upto[q][b[q]])
        return s

    def parity_possible(cnt, left, size):
        for q in range(5):
            bad = sum((cnt[q][c] % 2 == 1) != (c < b[q]) for c in range(n))
            if bad <= left and (left - bad) % 2 == 0:
                continue
            if comp and n - b[q] <= size and n - bad <= left and (left - n + bad) % 2 == 0:
                continue
            return False
        return True

    def go(k, pos, cnt, cand, later, used, low):
        if pos == sizes[k]:
            if k + 1 == len(sizes):
                yield [tuple(r) for r in rows]
            else:
                yield from go(k + 1, 0, [[0] * n for _ in range(5)], later, later, used, first[k] if sizes[k + 1] == sizes[k] else -1)
            return
        c = cand & allowed(used)
        c = (c >> (low + 1)) << (low + 1)
        while c:
            bit = c & -c
            c ^= bit
            i = bit.bit_length() - 1
            r = [i // pw[q] % n for q in range(5)]
            for q in range(5):
                cnt[q][r[q]] += 1
            rows.append(r)
            if parity_possible(cnt, sizes[k] - pos - 1, sizes[k]) and all(
                    b[q] != b[q + 1] or [x[q] for x in rows] <= [x[q + 1] for x in rows] for q in range(4)):
                if pos == 0:
                    first[k] = i
                agree = 0                                               # tails that agree with r at an odd number of places
                for q in range(5):
                    agree ^= show[q][r[q]]
                used2 = [[max(u[0], x + 1), u[1]] if x < bq else [u[0], max(u[1], x - bq + 1)] for u, x, bq in zip(used, r, b)]
                yield from go(k, pos + 1, cnt, cand & ~agree, later & agree & ~bit, used2, i)
            rows.pop()
            for q in range(5):
                cnt[q][r[q]] -= 1
    everything = (1 << total) - 1
    yield from go(0, 0, [[0] * n for _ in range(5)], everything, everything, [[0, 0] for _ in range(5)], -1)


def lemma10():
    """the exhaustive searches behind Lemma 10"""
    none = lambda *a: next(families(*a), None) is None
    fives = [c for c in product((1, 3, 5), repeat=5) if list(c) == sorted(c) and sum(c) % 4 == 1]
    threes = [c for c in product((1, 3), repeat=5) if list(c) == sorted(c, reverse=True) and sum(c) % 4 == 3]
    ok_a = len(fives) == 12 and all(none(10, c, (5,) * 4, True) for c in fives if c != (5,) * 5)
    ok_b = len(threes) == 3 and all(none(10, c, (3, 3, 3, 7), True) for c in threes)
    # the same search does find smaller families
    ok_a &= not any(none(10, c, (5,) * 3, True) for c in ((3, 3, 3, 3, 5), (3, 3, 5, 5, 5)))
    ok_b &= not any(none(10, c, (3, 3, 7), True) for c in threes[1:])
    ok_c = none(6, (3, 3, 3, 1, 1), (3,) * 4) and none(4, (3,) * 5, (3,) * 6)
    for F in families(4, (3,) * 5, (3,) * 5):                           # five classes, |phi_q| = 3 everywhere: no room for more
        ok_c &= not any(all(d(x, y) % 2 == 0 for x in F) for y in product(range(4), repeat=5))
    seen = 0
    for F in families(6, (3, 1, 1, 1, 1), (3,) * 5):                    # symbols: 0, 1, 2 at the first place, 0 elsewhere
        seen += 1
        cl = [F[i:i + 3] for i in range(0, 15, 3)]
        for q in range(1, 5):
            own = [{x[q] for x in C} - {0} for C in cl]
            ok_c &= sum(len(o) for o in own) == len(set().union(*own))  # no symbol c != 0 in two classes
        for C in cl:
            zeros = [[i for i in range(3) if C[i][q] == 0] for q in range(1, 5)]
            ok_c &= sorted(map(len, zeros)) == [1, 1, 1, 3] and len({z[0] for z in zeros if len(z) == 1}) == 3
    return ok_a, ok_b, ok_c and seen > 0


def lemma11(n):
    """smallest possible number of symbols that occur exactly three times, from the constraints used in the proof of Lemma 11"""
    total, best = 6 * (n - 2), None
    for ordinary, special, lams in ((n - 2, True, (0, n - 2)), (n, False, range(n + 1))):
        for lam in lams:                                                # lam symbols are 1 mod 4 (so occur at least 5 times)
            for M in range(min(3, lam) + 1):
                for N3 in range(ordinary - lam + 1):
                    rest = ordinary - lam - N3
                    low = 5 * M + 9 * (lam - M) + 3 * N3 + (11 if N3 >= 3 else 7) * rest
                    if special and lam == 0:
                        low += 4                                        # two symbols that are 2 mod 4
                    if low <= total and (best is None or N3 < best):
                        best = N3
    return best


def lemma12_forms():
    """All tails at even distance from the twelve tails of four classes as in Lemma 12, compared with the forms (A) to (D)."""
    T = [(1, 0, a, a, 0) for a in range(1, 5)] + [(2, a, 0, a, 0) for a in range(1, 5)] + [(3, a, a, 0, 0) for a in range(1, 5)]
    good, n_forms = True, 0
    for y in product((1, 2, 3, 9), (0, 1, 2, 3, 4, 9), (0, 1, 2, 3, 4, 9), (0, 1, 2, 3, 4, 9), (0, 9)):
        fits = all(d(x, y) % 2 == 0 and x != y for x in T)
        mid, old = y[1:4], [v in (1, 2, 3, 4) for v in y[1:4]]
        i = y[0]
        if i == 9:
            form = (0 not in mid and y[4] == 0 and (not any(old) or len(set(mid)) == 1)) or (mid == (0, 0, 0) and y[4] != 0)
        else:
            others = [v for j, v in enumerate(mid) if j != i - 1]
            form = not any(old) and ((mid[i - 1] == 0 and 0 not in others and y[4] == 0) or
                                     (mid[i - 1] != 0 and others == [0, 0] and y[4] != 0))
        good &= fits == form
        n_forms += form
    return good, n_forms


def copy_block(S, p, a, times):
    """Step 1 of Section 11.6: copy the block B_a = C_a + L_a.  Returns the new collection and the numbers of symbols."""
    l = len(S[0])
    size = [max(x[q] for x in S) + 1 for q in range(l)]
    C = [x for x in S if x[p] == a]
    shown = {q: [x[q] for x in C] for q in range(l) if q != p}
    P = [q for q in shown if len(set(shown[q])) == 3]
    Z = [q for q in shown if len(set(shown[q])) == 1]
    O = [q for q in shown if len(set(shown[q])) == 2]
    if (len(C), len(P), len(Z), len(O)) != (3, 1, 1, 3):
        return None
    c = {q: max(shown[q], key=shown[q].count) for q in O}
    L = [x for x in S if x[p] != a and all(x[q] == c[q] for q in O)]
    if len(L) != 1 or any(x[q] == c[q] for x in S if x[p] != a and x not in L for q in O):
        return None
    out = list(S)
    for _ in range(times):
        for x in C + L:
            out.append(tuple(size[q] if (q == p and v == a) or (q in O and v == c[q]) else v for q, v in enumerate(x)))
        for q in O + [p]:
            size[q] += 1
    return out, size


def extending_string(S, n):
    """Theorem 7 (Section 12.1): the string of the symbols with even frequency, or None if they are not unique."""
    w = []
    for p in range(len(S[0])):
        ev = [a for a in range(n) if sum(x[p] == a for x in S) % 2 == 0]
        if len(ev) != 1:
            return None
        w.append(ev[0])
    return tuple(w)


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

    cases = [(3, 2), (3, 3), (3, 4), (5, 2), (5, 3), (7, 2), (7, 3), (9, 2), (9, 3), (11, 2), (13, 2),
             (25, 2), (27, 2)]
    good = True
    for q, k in cases:
        S = simplex(q, k)
        l = (q ** k - 1) // (q - 1)
        good &= (len(S) == q ** k == l * (q - 1) + 1 and len(set(S)) == len(S) and len(S[0]) == l
                 and {d(x, y) for x, y in combinations(S, 2)} == {q ** (k - 1)})
    report("simplex codes: q^k strings of length (q^k-1)/(q-1), all distances q^(k-1), meeting l(q-1)+1 "
           "(q = 3, 5, 7, 9, 11, 13, 25, 27)", good)
    good = True
    for q, k in [(3, 3), (5, 2), (5, 3), (7, 2), (9, 2)]:
        S = simplex(q, k)
        for i, j in combinations(range(len(S[0])), 2):
            counts = {}
            for w in S:
                counts[w[i], w[j]] = counts.get((w[i], w[j]), 0) + 1
            good &= len(counts) == q * q and all(c % 2 == 1 for c in counts.values())
    report("simplex codes meet the bound, and every pair of places shows every pair of symbols an odd "
           "number of times (Section 12)", good)
    inner = build(5, 15)
    S = stack(simplex(67, 2), inner)
    report("stacking: 67 strings of length 5 into the 67-ary simplex code gives 4489 strings of length 340 "
           "over 15 symbols, all 10,073,316 distances odd (part (a) gives 4421)",
           len(inner) == 67 and all_odd(inner) and len(S) == 4489 and len(S[0]) == 340
           and max(max(w) for w in S) < 15 and all_odd_fast(S, 15) and 340 * 13 + eps(340) == 4421)
    report("length 4 (Section 8): complete search gives f(4, 5) = 13 = 4*5 - 7 and f(4, 6) = 17 = 4*6 - 7",
           exhaustive(4, 5) == 13 and exhaustive(4, 6) == 17)
    best55 = [tuple(map(int, w)) for w in "00000 10000 32344 24144 23144 32444 21144 32244 30104 32003 "
              "32002 32001 22040 20130 20120 20110 40000".split()]
    good = all_odd(best55) and len(best55) == 17 and lemma4_steps(best55, 5) == 5
    for n in (5, 7, 9):
        for l in range(3, 10):
            good &= lemma4_steps(build(l, n), n) == l
    report("Lemma 4 (Section 8.2): its vectors d_B behave as claimed on part (a) collections (n = 5, 7, 9, "
           "l = 3..9) and on a largest collection for l = n = 5", good)
    good = True
    for n in range(15, 100, 2):
        if factor_prime_power(n):
            continue
        c = smallest_c(n)
        Q = c * (n - 2) + 2
        inner = build(c, n)
        good &= TABLE.get(n) == c and len(inner) == Q and is_prime(Q)
        if n <= 35:
            good &= all_odd_fast(inner, n)
    good &= sorted(TABLE) == [n for n in range(15, 100, 2) if not factor_prime_power(n)]
    report("table of Section 7.4: smallest c, Q = c(n-2)+2 prime, and part (a) gives exactly Q strings "
           "of length c (all distances checked for n <= 35)", good)
    good = True
    for n in (6, 10, 14, 18, 26, 30):
        T, p = plane_seed(n)
        good &= (len(T) == n * (n - 2) + 1 and len(T[0]) == n and all_odd_fast(T, n)
                 and all(d(p, t) % 2 == 0 for t in T))
    report("seeds (Section 9): for n = 6, 10, 14, 18, 26, 30 the plane over n - 1 symbols has "
           "n(n-2) + 1 strings of length n, all distances odd, and a partner", good)
    good = True
    for n in (6, 10):
        T, p = plane_seed(n)
        for r in (0, 1, 4, 5):
            S = glue(build(r, n), T, p)
            l = r + n
            good &= len(S) == l * (n - 2) + (1 if l % 2 == 0 else 2) and all_odd_fast(S, n)
    report("gluing (Section 9): lengths n, n+1, n+4, n+5 for n = 6, 10 reach l(n-2) + 1 (even l) and "
           "l(n-2) + 2 (odd l), all distances odd", good)
    inner = build(5, 22)
    outer = simplex(101, 2)
    T = stack(outer, inner)
    p = tuple(x for _ in range(102) for x in inner[101])
    rnd = __import__("random").Random(1)
    pairs = [rnd.sample(range(len(T)), 2) for _ in range(20000)]
    report("22 symbols (Section 9): c = 5, q = 101 gives 10201 strings of length 510 = l(n-2) + 1; "
           "partner at even distance from all, 20000 random pairs at odd distance",
           len(inner) == 102 and all_odd(inner) and len(T) == 10201 == 510 * 20 + 1
           and len(T[0]) == 510 and all(d(p, t) % 2 == 0 for t in T)
           and all(d(T[i], T[j]) % 2 == 1 for i, j in pairs))
    examples = [(build(l, n), n) for l in (4, 8, 12) for n in (4, 6, 8, 10, 12, 14)]
    for n in (6, 10, 14):
        T, p = plane_seed(n)
        examples.append((T, n))
        if n <= 10:
            examples += [(glue(build(r, n), T, p), n) for r in (4, 8)]
    examples += [([tuple(map(int, w)) for w in s.split()], 6) for s in SAT_66]
    good = True
    for S, n in examples:
        l = len(S[0])
        good &= len(S) == l * (n - 2) + 1 and all_odd_fast(S, n) and all(shape(S, n).values())
    report(f"Theorem 5 (Section 10): parts (a)-(f) and Lemma 7 hold on {len(examples)} collections of "
           "l(n-2)+1 strings (l = 4..18, n = 4..14), including two of 25 strings of length 6 over 6 "
           "symbols found by a SAT solver", good)
    S = [tuple(map(int, w)) for w in SAT_66[1].split()]
    lines = blocks(S)
    report("the second of these has lines in one direction only, and its line-free directions 0, 2, 3, 4 "
           "use the partner symbol (so Theorem 5 (e) and (f) do not combine into a contradiction)",
           sorted(lines) == [1] and all(any(x[p] == 0 for x in S) for p in (0, 2, 3, 4)))
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "search", "length6"))
    from cases import cases as split_cases
    from placetypes import types as split_types
    expected = [(4,) + (5,) * 9, (6, 19) + (3,) * 8, (6, 15, 7) + (3,) * 7, (6, 11, 11) + (3,) * 7,
                (6, 11, 7, 7) + (3,) * 6, (6, 7, 7, 7, 7) + (3,) * 5, (8,) + (5,) * 8 + (1,),
                (10, 15) + (3,) * 8, (10, 11, 7) + (3,) * 7, (10, 7, 7, 7) + (3,) * 6, (14, 11) + (3,) * 8,
                (14, 7, 7) + (3,) * 7, (18, 7) + (3,) * 8, (22,) + (3,) * 9]
    cs = split_cases(10)
    counts = [len(split_types(c, 10)) for c in cs]
    report("search/length6: the case split for 49 strings of length 6 over 10 symbols gives 14 cases and 194 patterns",
           cs == expected and sum(counts) == 194 and counts[0] == 38 and counts[6] == 3
           and all(counts[k] == 11 for k in range(1, 6)) and all(counts[k] == 14 for k in range(7, 14)))
    good, seen = True, 0
    for S in [plane_seed(6)[0]] + [[tuple(map(int, w)) for w in s.split()] for s in SAT_66]:
        z = [next(a for a in range(6) if sum(x[p] == a for x in S) % 2 == 0) for p in range(6)]
        S = [tuple(0 if a == z[p] else (z[p] if a == 0 else a) for p, a in enumerate(x)) for x in S]
        lines = blocks(S)
        for u in range(6):
            if u in lines:
                continue
            seen += 1
            size = {a: sum(x[u] == a for x in S) for a in range(6)}
            case = (size[0],) + tuple(sorted((size[a] for a in range(1, 6)), reverse=True))
            ty = []
            for v in range(6):
                if v != u:
                    par = [sum(1 for x in S if x[u] == 0 and x[v] == b) % 2 for b in range(6)]
                    t = sum(par[1:])
                    ty.append(t if par[0] else 5 - t)
            good &= case in split_cases(6) and tuple(sorted(ty)) in split_types(case, 6)
    report(f"search/length6: the same case split for 6 symbols admits all {seen} line-free places of the known "
           "collections of 25 strings of length 6 (pattern and place types)", good and seen == 12)

    examples = [(words(s), 6) for s in MAX_24] + [(words(BLOCK_24[0]), 6)]
    good = all(all_odd(S) and len(S) == 24 for S, _ in examples)
    good &= not any(all(d(x, y) % 2 for y in S) for S, _ in examples[:3] for x in product(range(6), repeat=6))
    for n in (6, 10, 14):
        T, p = plane_seed(n)
        examples += [(T[1:], n), (T[:-1], n)]
        if n == 6:
            for r in (4, 8):
                U = glue(build(r, n), T, p)
                examples += [(U[1:], n), (U[:-1], n)] if (r + n) % 4 == 2 else []
    examples += [([w for j, w in enumerate(words(s)) if j != i], 6) for s in SAT_66 for i in (0, 7, 24)]
    report(f"Lemma 8 (Section 11.1): all parts, and the claims in its proof, hold on {len(examples)} collections of l(n-2) strings "
           "(n = 6, 10, 14), three of them of 24 strings of length 6 over 6 symbols that cannot be extended",
           good and all(lemma8_steps(S, n) for S, n in examples))
    a, b, c = lemma10()
    report("Lemma 10 (a): four symbols that occur five times each are impossible (exhaustive search, 11 patterns)", a)
    report("Lemma 10 (b): three symbols that occur three times and one that occurs seven times are impossible (3 patterns)", b)
    report("Lemma 10 (c): any five symbols that occur three times have classes of the form described", c)
    report("Lemma 11: the counting gives at least n/2 symbols that occur three times (n = 10, 14, ..., 102)",
           all(lemma11(n) == n // 2 for n in range(10, 103, 4)))
    report("Lemma 12: the strings that fit next to four such classes are exactly those of the forms (A) to (D)",
           lemma12_forms() == (True, 12))
    S, size = copy_block(words(BLOCK_24[0]), BLOCK_24[1], BLOCK_24[2], 4)
    report("Step 1 of Section 11.6: copying a block four times keeps all distances odd and adds 16 strings, 4 symbols at each of "
           "4 places", all_odd(S) and len(S) == 40 == sum(size) - 12 and sorted(size) == [6, 6, 10, 10, 10, 10])
    good, count = True, 0
    big = [(build(l, n), n) for l in (1, 5, 9) for n in (4, 6, 8, 10)]
    big += [(glue(build(1, n), *plane_seed(n)), n) for n in (6, 10)] + [(glue(build(5, 6), *plane_seed(6)), 6)]
    for S, n in big:
        l = len(S[0])
        good &= len(S) == l * (n - 2) + 2
        for i in range(0, len(S), max(1, len(S) // 12)):                # leave out one string, find it again
            R = S[:i] + S[i + 1:]
            count += 1
            good &= extending_string(R, n) == S[i]
    report(f"Theorem 7 (Section 12.1): in {count} collections of l(n-2) + 1 strings (l = 1, 5, 7, 9, 11, n = 4..10) exactly one "
           "symbol per place has an even frequency, and these symbols form a string that extends the collection", good)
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
