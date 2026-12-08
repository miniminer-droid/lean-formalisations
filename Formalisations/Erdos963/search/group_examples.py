#!/usr/bin/env python3
"""Erdos Problem 963: the examples quoted in the README for the "clock" variant.

Elements are tuples, added coordinate by coordinate modulo the tuple `mod` (a modulus 0 means
ordinary integers).  x and -x count as the same element.  `rank` is the size of a largest subset
with all subset sums different (a largest dissociated subset), found by brute force.

    python3 search/group_examples.py

Nothing here is checked in Lean.
"""


def add(u, v, mod):
    return tuple((a + b) % m if m else a + b for a, b, m in zip(u, v, mod))


def neg(u, mod):
    return tuple((-a) % m if m else -a for a, m in zip(u, mod))


def check_classes(S, mod):
    """The elements are nonzero and no two are equal or opposite."""
    zero = tuple(0 for _ in mod)
    seen = set()
    for s in S:
        assert s != zero and s not in seen and neg(s, mod) not in seen, s
        seen.add(s)


def rank(S, mod):
    check_classes(S, mod)
    zero = tuple(0 for _ in mod)
    best = 0

    def rec(start, sums, size):
        nonlocal best
        best = max(best, size)
        for i in range(start, len(S)):
            new = {add(s, S[i], mod) for s in sums}
            if not (new & sums):
                rec(i + 1, sums | new, size + 1)

    rec(0, {zero}, 0)
    return best


def report(name, S, mod):
    r = rank(S, mod)
    verdict = "within" if len(S) <= 2 ** r - 1 else "EXCEEDS"
    print(f"{name}: {len(S)} elements, largest independent subset {r}, "
          f"{verdict} the bound 2^{r} - 1 = {2 ** r - 1}")


if __name__ == "__main__":
    # clocks on which the bound is attained
    report("all residues mod 15", [(x,) for x in range(1, 8)], (15,))
    report("all residues mod 31", [(x,) for x in range(1, 16)], (31,))
    report("15 residues mod 40", [(x,) for x in (1, 3, 4, 5, 7, 8, 9, 11, 12, 13, 15, 16, 17, 19, 20)], (40,))
    # odd residues on a clock: more than 2^(r-1) of them, unlike what is expected for integers
    report("odd residues mod 20", [(x,) for x in (1, 3, 5, 7, 9)], (20,))
    # the integer sets used in this folder are almost complete lifts of small clocks
    report("integers 1..15 without 11, 14", [(x,) for x in range(1, 16) if x not in (11, 14)], (0,))
    report("integers 1..27 without 22, 23, 26", [(x,) for x in range(1, 28) if x not in (22, 23, 26)], (0,))
    # two groups which are not clocks, where the bound fails
    report("pairs mod 3", [(0, 1), (1, 0), (1, 1), (1, 2)], (3, 3))
    S = ([(0, 0, 1), (0, 0, 2)] + [(0, b, c) for b in (1, 2) for c in range(5)]
         + [(1, b, c) for b in range(4) for c in range(5)])
    report("32 triples mod 5", S, (5, 5, 5))
