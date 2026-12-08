#!/usr/bin/env python3
# minrule.py -- exact finite check behind "min A is uniformly peelable whenever n < K*min A".
# For a = min A every relative r = b/gcd(a,b) is >= 3 (b > a forces r > a/gcd >= 2).  With k = floor(n/a), a is uniformly peelable
# at n if  S(k')(k+1) <= 2 k' S(k) for all k' > k,  S = counting function of integers free of R.  Relatives > k do not change S(k)
# and only lower S(k'), so the worst case is some R subset of {3,...,k}.  S is periodic mod L = lcm(R), so the check is finite:
#   k' in (k, k+L]  and the density condition  S(L)(k+1) <= 2 L S(k).
import itertools, sys
from math import gcd
KMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 13
for k in range(1, KMAX + 1):
    cand = list(range(3, k + 1)); bad = None; nsub = 0
    for mask in range(1 << len(cand)):
        R = [cand[i] for i in range(len(cand)) if mask >> i & 1]
        # skip non-primitive R (a multiple of another element is redundant)
        if any(r1 != r2 and r1 % r2 == 0 for r1 in R for r2 in R): continue
        nsub += 1
        L = 1
        for r in R: L = L // gcd(L, r) * r
        S = [0] * (k + L + 1)
        for j in range(1, k + L + 1): S[j] = S[j - 1] + (0 if any(j % r == 0 for r in R) else 1)
        fail = None
        if S[L] * (k + 1) > 2 * L * S[k]: fail = ("density", L)
        else:
            for kk in range(k + 1, k + L + 1):
                if S[kk] * (k + 1) > 2 * kk * S[k]: fail = ("k'", kk); break
        if fail and (bad is None or len(R) < len(bad[0])): bad = (R, fail, S[k], S[fail[1]] if fail[0] == "k'" else S[L])
    print(f"k={k:2d}: relative sets checked={nsub:5d}  ->", "NO failure possible" if bad is None else f"failure possible, e.g. R={bad[0]} at {bad[1]} (S(k)={bad[2]}, S there={bad[3]})")
