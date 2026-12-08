# Check the extremal examples: sets of positive integers with no dissociated subset of a given size.
import itertools, sys
def dissociated(v):
    sums = {0}
    for x in v:
        new = {s + x for s in sums}
        if new & sums: return False
        sums |= new
    return True
def max_dissociated(S):
    best = 0
    for k in range(1, len(S) + 1):
        if any(dissociated(c) for c in itertools.combinations(S, k)): best = k
        else: break
    return best
examples = {
    "{1,2,3}": [1, 2, 3],
    "{1..6}": list(range(1, 7)),
    "{1..10,12,13,15}": list(range(1, 11)) + [12, 13, 15],
    "{1..21,24,25,27}": list(range(1, 22)) + [24, 25, 27],
    "odd {1,3}": [1, 3],
    "odd {1,3,5,7}": [1, 3, 5, 7],
    "odd {1,3,...,13}": list(range(1, 14, 2)),
    "odd {1,3,...,23,27,29}": list(range(1, 24, 2)) + [27, 29],
}
for name, S in examples.items():
    print(name, "size", len(S), "largest dissociated subset:", max_dissociated(S))
