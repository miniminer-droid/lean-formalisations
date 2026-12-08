#!/usr/bin/env python3
"""Erdős 709 exploration: print a configuration stored in scan_r{r}.json as a list of lines
(intercept, slope) with natural-number entries and times 1..r, ready to paste into Lean.

usage: python3 tolean.py r profile [profile ...]     e.g.  python3 tolean.py 3 6,4,6
  prefix a profile with rev: to reverse the order of the time steps
"""
import sys, json
def lines_from_slices(S):
    r = len(S)
    sets = [set(s) for s in S]
    found = {}
    for x0 in S[0]:
        for xl in S[-1]:
            if (xl - x0) % (r - 1): continue
            d = (xl - x0) // (r - 1)
            if all((x0 + t * d) in sets[t] for t in range(r)):
                found.setdefault(d, x0)
    L = [(x0 - d, d) for d, x0 in found.items()]       # position at time tau (1-based) = X + tau*E
    c1 = -min(E for _, E in L)
    L = [(X, E + c1) for X, E in L]
    c0 = -min(X for X, _ in L)
    L = sorted((X + c0, E) for X, E in L)
    return L
def slices_of(L, r):
    return [sorted({X + t * E for X, E in L}) for t in range(1, r + 1)]
def parse(res):
    parts = res.split("|")
    return int(parts[0]), [[int(x) for x in p.split()] for p in parts[1:]]
def lean(name, L):
    return f"def {name} : Finset (ℕ × ℕ) :=\n  {{" + ", ".join(f"({X}, {E})" for X, E in L) + "}"
if __name__ == "__main__":
    r = int(sys.argv[1]); d = json.load(open(f"scan_r{r}.json"))
    for key in sys.argv[2:]:
        rev = key.startswith("rev:")
        k = key[4:] if rev else key
        g, S = parse(d[k][1])
        if rev: S = S[::-1]
        L = lines_from_slices(S)
        assert len(L) == g and len({E for _, E in L}) == g, (len(L), g)
        print(k, "rev" if rev else "", "lines", g, "slice sizes", [len(s) for s in slices_of(L, r)])
        print("  slices:", slices_of(L, r))
        print("  " + lean("X", L))
