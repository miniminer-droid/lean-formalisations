#!/usr/bin/env python3
"""Erdos Problem 963: tests of the "distinct supports" property (see the README).

Let A be a finite set of positive integers and B a dissociated subset of A of the largest possible
size k.  Every other element a of A is a signed sum of some elements of B; the set of elements used
is called a *support* of a (one number can have several).  The property tested here is

    (*)  for a suitable choice of B, the elements of A outside B can be given pairwise different
         supports.

If (*) holds for A, then A has at most 2^k - 1 elements (a support is a subset of B with at least
two elements), which is what Erdos Problem 963 asks for.  Nothing here is a proof: the script only
looks for counterexamples to (*), and has found none.

usage:
    distinct_supports.py exhaustive W     all subsets of {1..W} with at least 3 elements
    distinct_supports.py adversarial k W  B inside {1..W} of size k plus two numbers whose only
                                          support is the same set
    distinct_supports.py examples         the extremal sets quoted in the README
"""
import itertools
import sys


def distinct_sums(B):
    """True if all subset sums of B are different (B is dissociated)."""
    seen = {0}
    sums = [0]
    for b in B:
        new = [s + b for s in sums]
        if any(t in seen for t in new):
            return False
        seen.update(new)
        sums += new
    return True


def supports(B):
    """value -> set of supports (bit masks over B) of the signed sums of B"""
    res = {0: {0}}
    for i, b in enumerate(B):
        new = {}
        for v, masks in res.items():
            for e in (-1, 0, 1):
                m2 = {m | (1 << i) for m in masks} if e else masks
                new.setdefault(v + e * b, set()).update(m2)
        res = new
    return res


def largest_dissociated(A):
    A = sorted(A)
    for k in range(len(A), 0, -1):
        found = [c for c in itertools.combinations(A, k) if distinct_sums(c)]
        if found:
            return k, found
    return 0, [()]


def has_distinct_supports(A, B):
    """Is there a matching which gives every element of A outside B its own support?"""
    sp = supports(B)
    left = [a for a in A if a not in B]
    adj = {a: sorted(sp.get(a, ())) for a in left}
    match = {}

    def augment(u, seen):
        for v in adj[u]:
            if v in seen:
                continue
            seen.add(v)
            if v not in match or augment(match[v], seen):
                match[v] = u
                return True
        return False

    return all(augment(u, set()) for u in left)


def analyse(A):
    """(k, number of largest dissociated subsets, number of them for which (*) works)"""
    k, Bs = largest_dissociated(A)
    return k, len(Bs), sum(has_distinct_supports(A, B) for B in Bs)


def exhaustive(W):
    total = none_good = some_bad = 0
    for n in range(3, W + 1):
        for A in itertools.combinations(range(1, W + 1), n):
            k, nb, good = analyse(A)
            total += 1
            if good == 0:
                none_good += 1
                print("COUNTEREXAMPLE to (*):", A)
            elif good < nb:
                some_bad += 1
    print(f"subsets of 1..{W}: {total} sets; (*) fails for {none_good}; "
          f"{some_bad} sets have some B that does not work")


def adversarial(k, W):
    total = none_good = 0
    for B in itertools.combinations(range(1, W + 1), k):
        if not distinct_sums(B):
            continue
        by_support = {}
        for v, masks in supports(B).items():
            if v > 0 and v not in B and len(masks) == 1:
                by_support.setdefault(next(iter(masks)), []).append(v)
        for vals in by_support.values():
            for a, a2 in itertools.combinations(sorted(vals), 2):
                A = tuple(sorted(B + (a, a2)))
                kk, nb, good = analyse(A)
                if kk != k:
                    continue
                total += 1
                if good == 0:
                    none_good += 1
                    print("COUNTEREXAMPLE to (*):", A)
    print(f"k={k}, B inside 1..{W}: {total} sets in which B does not work; "
          f"(*) fails for {none_good} of them")


def examples():
    sets = {
        "{1..6}": range(1, 7),
        "{1..10,12,13,15}": list(range(1, 11)) + [12, 13, 15],
        "{1..21,24,25,27}": list(range(1, 22)) + [24, 25, 27],
        "{1,3,..,13}": range(1, 14, 2),
        "{1,3,..,23,27,29}": list(range(1, 24, 2)) + [27, 29],
    }
    for name, A in sets.items():
        A = list(A)
        k, nb, good = analyse(A)
        print(f"{name}: {len(A)} elements, k = {k}, {nb} largest dissociated subsets, "
              f"(*) works for {good} of them")


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "exhaustive":
        exhaustive(int(sys.argv[2]))
    elif mode == "adversarial":
        adversarial(int(sys.argv[2]), int(sys.argv[3]))
    else:
        examples()
