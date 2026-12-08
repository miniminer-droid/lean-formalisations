import random
from math import gcd
def priv(Ap, M, x):
    return sum(1 for c in range(M, x+1, M) if not any(c % a == 0 for a in Ap))
random.seed(1)
bad = 0; tests = 0
for it in range(200000):
    M = random.randint(1, 40)
    Ap = set(random.randint(1, 60) for _ in range(random.randint(0, 5)))
    Ap.discard(M)
    n = random.randint(M, 4*M-1)
    m = random.randint(n+1, 12*M+5)
    tests += 1
    if priv(Ap, M, m)*(n+1) > 2*m*priv(Ap, M, n):
        bad += 1
        if bad < 5: print("BAD", M, sorted(Ap), n, m)
print("tests", tests, "bad", bad)
