# For which (r1,r2,q,K) does the termwise peeling inequality fail?
#   s(K)*(q+1) <= 2*K*s(q),   s(k) = #{j<=k : r1 !| j and r2 !| j},  K >= q >= 1
from math import gcd
def s(k, R):
    return sum(1 for j in range(1, k+1) if all(j % r for r in R))
fails = {}
RMAX, QMAX, KMAX = 40, 60, 400
for r1 in range(2, RMAX+1):
    for r2 in range(r1+1, RMAX+1):
        if r2 % r1 == 0: continue
        R = (r1, r2)
        pref = [0]*(KMAX+1)
        for j in range(1, KMAX+1):
            pref[j] = pref[j-1] + (1 if (j % r1 and j % r2) else 0)
        for q in range(1, QMAX+1):
            for K in range(q, KMAX+1):
                if pref[K]*(q+1) > 2*K*pref[q]:
                    fails.setdefault((r1, r2), []).append((q, K))
for R, lst in sorted(fails.items()):
    qs = sorted(set(q for q, K in lst))
    print(R, "q in", qs, "K in", sorted(set(K for q, K in lst))[:12], "count", len(lst))
print("total failing R:", len(fails))
