#!/usr/bin/env python3
"""Erdős 709 exploration: read scan_r{r}.json and look for products of one, two or three
configurations with fewer slice points (bounded by the product of the slice sizes) than lines.

usage: python3 combine.py r maxfactors cap
  cap: for three factors only profiles with at most `cap` points in total are tried
"""
import json, sys, itertools
r = int(sys.argv[1]); maxf = int(sys.argv[2]); cap = int(sys.argv[3])   # cap: only profiles with total <= cap for 3+ factors
d = json.load(open(f"scan_r{r}.json"))
prof = {}
for k, (g, res) in d.items():
    sz = tuple(map(int, k.split(",")))
    prof[sz] = max(prof.get(sz, 0), g); prof[sz[::-1]] = max(prof.get(sz[::-1], 0), g)
items = [(sz, g) for sz, g in prof.items() if g >= 2]
# non-dominated filter
def dominated(p):
    for q in items:
        if q is not p and all(a <= b for a, b in zip(q[0], p[0])) and q[1] >= p[1] and (q[0] != p[0] or q[1] > p[1]):
            return True
    return False
nd = [p for p in items if not dominated(p)]
print("profiles", len(items), "non-dominated", len(nd), file=sys.stderr)
best = []
def consider(combo):
    G = 1; S = [1] * r
    for sz, g in combo:
        G *= g
        S = [a * b for a, b in zip(S, sz)]
    P = sum(S)
    if P < G: best.append((P + 1, G, combo))
for p in nd: consider((p,))
for combo in itertools.combinations_with_replacement(nd, 2): consider(combo)
if maxf >= 3:
    small = [p for p in nd if sum(p[0]) <= cap]
    print("small", len(small), file=sys.stderr)
    for combo in itertools.combinations_with_replacement(small, 3): consider(combo)
best.sort(key=lambda x: (x[0], -x[1]))
for b in best[:8]:
    print("threshold n >=", b[0], " lines", b[1], " factors", b[2])
