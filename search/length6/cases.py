"""Symbol counts possible at a line-free place of a collection with 6(n-2)+1 strings of length 6
over n symbols (n even), using only Theorem 5 of PROOF.md.

Normalise the partner to 000000. At the line-free place u, symbol 0 occurs m0 times (even) and the
other n-1 symbols occur s_a times (odd). Rules used:
  (c)  all s_a are congruent mod 4, to r = 1 or 3; then m0 = 0 or 2 mod 4 accordingly (total is fixed);
  (e)  m0 >= 2 (length 6 < n);
  (d') at most one s_a equals 1: two classes {y}, {y'} of one string each would make y, y' differ only
       at u (Lemma 7), a line in direction u;
  (b)  class sizes are at least min_class(m0): see below.

min_class: fix another place v. Let the partner class (strings with 0 at u) have the parity vector
pi(c) = #(0 at u, c at v) mod 2, o = pi(0), t = #{b != 0 : pi(b) = 1}; o + t = m0 mod 2, o + t <= m0.
By (b) a class C_a has, at v, either B odd symbols (if it has an even number of 0s at v) or n - B
(if odd), where B = t if o = 1 and B = (n-1) - t if o = 0. So |C_a| >= that number. Each string of
C_a has an even number of 0s among the 5 other places, so C_a has an odd number of 0s at an even
number of places; each partner-class string has an odd number of 0s there, so sum of o over the 5
places is even. min_class is the least possible max over v, over all such choices.
"""
from itertools import product


def place_options(m0, n):
    """(o, B) pairs possible at one place."""
    k = n - 1
    out = set()
    for o in (0, 1):
        for t in range(k + 1):
            if t + o <= m0 and (t + o - m0) % 2 == 0:
                out.add((o, t if o else k - t))
    return out


def min_class(m0, n, places=5):
    opts = place_options(m0, n)
    for T in range(1, n + 1):
        # per place: achievable (o mod 2, inO mod 2) with cost <= T
        reach = {(0, 0)}
        for _ in range(places):
            here = set()
            for o, B in opts:
                if B <= T:
                    here.add((o, 0))
                if n - B <= T:
                    here.add((o, 1))
            reach = {((a + c) % 2, (b + d) % 2) for a, b in reach for c, d in here}
        if (0, 0) in reach:
            return T
    return None


def parts(total, k, mx):
    if k == 0:
        if total == 0:
            yield ()
        return
    for f in range(min(total, mx), -1, -1):
        for rest in parts(total - f, k - 1, f):
            yield (f,) + rest


def cases(n, l=6):
    K = l * (n - 2) + 1
    k = n - 1
    out = []
    for m0 in range(0 if l >= n else 2, K + 1, 2):
        r = 1 if m0 % 4 == 0 else 3
        rest = K - m0 - k * r
        if rest < 0 or rest % 4:
            continue
        lo = min_class(m0, n)
        if lo is None:
            continue
        for p in parts(rest // 4, k, rest // 4):
            sizes = tuple(4 * x + r for x in p)
            if min(sizes) >= lo and sizes.count(1) <= 1:
                out.append((m0,) + sizes)
    return out


if __name__ == "__main__":
    import sys
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    print("min_class:", {m: min_class(m, n) for m in range(2, 6 * (n - 2) + 2, 2) if min_class(m, n)})
    cs = cases(n)
    print(len(cs), "cases for n =", n)
    for c in cs:
        print(" ", c)
