"""For each case, the possible 'types' of the five other places.

At a place v, let the partner class (strings with 0 at the line-free place) have o_v = parity of its
zeros at v and t_v = number of nonzero symbols it has an odd number of times at v. Put
B_v = t_v if o_v = 1, and n - 1 - t_v if o_v = 0. By the pair rule a nonzero class has, at
v, exactly B_v odd symbols if it has an even number of zeros there, and n - B_v if odd.
Constraints (see cases.py): o_v + t_v <= m0; sum of o_v even; each class has an odd number of zeros
at an even number of places; a class of s strings has at most s odd symbols at each place; a class
of 3 strings has 3 distinct symbols at an odd number of places (sum of its pairwise distances is odd).
"""
from itertools import product, combinations_with_replacement
from cases import cases

def class_ok(s, Bs, n=10):
    """Can a class of s strings live with place types Bs (list of 5 odd numbers)?"""
    for O in product((0, 1), repeat=5):
        if sum(O) % 2:
            continue
        q = [(n - B) if o else B for B, o in zip(Bs, O)]
        if max(q) > s:
            continue
        if s == 3 and sum(1 for x in q if x == 3) % 2 == 0:
            continue
        return True
    return False


def types(case, n=10):
    m0, sizes = case[0], case[1:]
    out = []
    for Bs in combinations_with_replacement(tuple(range(1, n, 2)), 5):
        # partner-class parities: o_v with o + t <= m0
        opts = []
        for B in Bs:
            o_ok = [o for o in (0, 1) if ((B if o else n - 1 - B) + o) <= m0]
            opts.append(o_ok)
        if not any(sum(os) % 2 == 0 for os in product(*opts)):
            continue
        if all(class_ok(s, list(Bs), n) for s in set(sizes)):
            out.append(Bs)
    return out


if __name__ == "__main__":
    import sys
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    total = 0
    for c in cases(n):
        t = types(c, n)
        total += len(t)
        print(c, len(t), "type sets")
    print(total, "pairs (case, types)")
