# Independent direct-count checks of the long-shot worker's headline claims (no periodicity tricks).
import sys
def sieve_counts(A, X):
    cnt = [0]*(X+1)
    for a in A:
        for x in range(a, X+1, a):
            cnt[x] += 1
    return cnt
def primes_upto(N):
    return [p for p in range(2, N+1) if all(p % d for d in range(2, int(p**0.5)+1))]

# 1. U-version: U(x) = #{c <= x with exactly one generator}; claim U(m)(n+1) > 2 m U(n)
A = primes_upto(107); n, m = 445, 19291
cnt = sieve_counts(A, m)
U = lambda x: sum(1 for c in range(1, x+1) if cnt[c] == 1)
f = lambda x: sum(1 for c in range(1, x+1) if cnt[c] >= 1)
print("U-version, primes<=107:", U(n), U(m), U(m)*(n+1), 2*m*U(n), "violated:", U(m)*(n+1) > 2*m*U(n))
print("  Erdos sharp there:", f(m)*(n+1), "<=", 2*m*f(n), f(m)*(n+1) <= 2*m*f(n))

# 2. sparse U counterexample by dilation
A2 = [2*p for p in A]; n2, m2 = 891, 38582
cnt2 = sieve_counts(A2, m2)
U2 = lambda x: sum(1 for c in range(1, x+1) if cnt2[c] == 1)
f2 = lambda x: sum(1 for c in range(1, x+1) if cnt2[c] >= 1)
print("U-version, 2*primes:", U2(m2)*(n2+1), 2*m2*U2(n2), "violated:", U2(m2)*(n2+1) > 2*m2*U2(n2), " 2f(n)=", 2*f2(n2), "n+1=", n2+1)

# 3. T10 sharpness example: A={6,8,9,15,21}, n=65, m=228: P_6 = 2 and 14
A3 = [6,8,9,15,21]; n3, m3 = 65, 228
def priv(A, a, x):
    O = [b for b in A if b != a]
    return sum(1 for c in range(a, x+1, a) if all(c % b for b in O))
print("T10 sharpness:", priv(A3,6,n3), priv(A3,6,m3), priv(A3,6,m3)*(n3+1), 2*m3*priv(A3,6,n3))

# 4. window conjecture equality at non-singletons: {3,4}, n=5 ; {5,6,7}, n=8
def wmax(A, n):
    from math import lcm
    L = 1
    for a in A: L = lcm(L, a)
    X = L + n + 5
    c = sieve_counts(A, X)
    pref = [0]*(X+1)
    for x in range(1, X+1): pref[x] = pref[x-1] + (1 if c[x] else 0)
    return max(pref[t+n+1]-pref[t] for t in range(0, L)), pref[n]
print("window {3,4} n=5:", wmax([3,4],5), " window {5,6,7} n=8:", wmax([5,6,7],8))

# 5. smallest-or-largest rule fails: A={6,8,9,11,14,15}, n=73 : for each of min,max find some m with failure
A5 = [6,8,9,11,14,15]; n5 = 73
for a in (6, 15):
    bad = [m for m in range(n5+1, 40000) if priv(A5,a,m)*(n5+1) > 2*m*priv(A5,a,n5)]
    print("  generator", a, "non-peelable for some m:", bool(bad), bad[:3])
