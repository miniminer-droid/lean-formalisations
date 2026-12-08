# Numerical exploration only: exceptions to the three-modulus analogue of the two-modulus lemma.
# s(k) = #{j <= k : r1, r2, r3 all do not divide j};  exception: s(K)(q+1) > 2 K s(q), K > q >= 1.
import sys
from itertools import combinations
R = int(sys.argv[1]) if len(sys.argv) > 1 else 16
QMAX, KMAX = 80, 1200
exc = {}
for r in combinations(range(2, R + 1), 3):
    if any(b % a == 0 for a, b in combinations(r, 2)):
        continue  # a redundant modulus: this is a two-modulus (or one-modulus) count
    s = [0] * (KMAX + 1)
    for j in range(1, KMAX + 1):
        s[j] = s[j - 1] + (0 if any(j % x == 0 for x in r) else 1)
    for q in range(1, QMAX + 1):
        for K in range(q + 1, KMAX + 1):
            if s[K] * (q + 1) > 2 * K * s[q]:
                exc.setdefault(r, []).append((q, K))
print("moduli up to", R, ": triples with at least one exception:", len(exc))
tot = 0
for r in sorted(exc):
    l = exc[r]
    tot += len(l)
    qs = sorted(set(q for q, _ in l))
    print(r, "exceptions:", len(l), "q in", qs, "max K", max(K for _, K in l),
          "first few", l[:6])
print("total exceptions", tot)
