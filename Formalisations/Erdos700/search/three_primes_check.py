#!/usr/bin/env python3
"""Numerical sanity check for the three-prime lemma behind Erdős Problem 700 (b).

For primes p < q < r write a = q - p, c = r - q, b = r - p, n = p*q*r and
f(n) = min over 1 < k <= n/2 of gcd(n, C(n, k)).

Lemma (proved in Lean in ThreePrimes.lean / Main.lean):
    if a < c and 2*b^2 <= p then f(n) = p*q, so f(n) > sqrt(n).

This script does two independent things.

1. For every prime triple with p <= BOUND and 2*b^2 <= p it decides, with Lucas' theorem,
   whether some k makes two of the three primes miss C(n, k) (that is exactly when
   f(n) < sqrt(n)).  It reports how the outcome depends on whether a < c.
2. For the triples with p <= DIRECT it recomputes f(n) from scratch, running over every k and
   counting carries (Kummer's theorem), and compares with p*q.

Usage:  python3 three_primes_check.py [BOUND [DIRECT]]      (defaults 2000 and 110)

This is evidence, not proof; the proof is the Lean code.
"""
import sys


def primes_upto(n):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(n + 1) if sieve[i]]


def dominated(x, y, base):
    """Is every base-`base` digit of x at most the corresponding digit of y?"""
    while x:
        if x % base > y % base:
            return False
        x //= base
        y //= base
    return True


def some_k_kills_two(p, q, r):
    """Is there 0 < k < pqr such that two of p, q, r do not divide C(pqr, k)?"""
    for x, y, z in ((p, q, r), (p, r, q), (q, r, p)):
        for m in range(1, z):
            # k = x*y*m; x misses C(n, k) iff y*m is digit-dominated by y*z in base x
            if dominated(y * m, y * z, x) and dominated(x * m, x * z, y):
                return True
    return False


def carries(n, k, base):
    a, b, carry, total = k, n - k, 0, 0
    while a or b:
        s = a % base + b % base + carry
        carry = 1 if s >= base else 0
        total += carry
        a //= base
        b //= base
    return total


def f_direct(p, q, r):
    n = p * q * r
    best = n
    for k in range(2, n // 2 + 1):
        g = 1
        for x in (p, q, r):
            if carries(n, k, x) > 0:
                g *= x
        if g < best:
            best = g
    return best


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    direct = int(sys.argv[2]) if len(sys.argv) > 2 else 110
    ps = primes_upto(2 * bound + 10)
    good_inc = bad_inc = good_other = bad_other = 0
    checked_direct = 0
    for i, p in enumerate(ps):
        if p > bound:
            break
        for j in range(i + 1, len(ps)):
            q = ps[j]
            if 2 * (q - p) ** 2 > p:
                break
            for l in range(j + 1, len(ps)):
                r = ps[l]
                b = r - p
                if 2 * b * b > p:
                    break
                a, c = q - p, r - q
                bad = some_k_kills_two(p, q, r)
                if a < c:
                    if bad:
                        bad_inc += 1
                        print("COUNTEREXAMPLE to the lemma:", p, q, r)
                    else:
                        good_inc += 1
                    if p <= direct:
                        fd = f_direct(p, q, r)
                        checked_direct += 1
                        if fd != p * q:
                            print("DIRECT MISMATCH:", p, q, r, fd)
                else:
                    if bad:
                        bad_other += 1
                    else:
                        good_other += 1
    print(f"prime triples with p <= {bound} and 2*(r-p)^2 <= p:")
    print(f"  second gap larger  (a < c):  f > sqrt(n) for {good_inc}, fails for {bad_inc}")
    print(f"  second gap not larger:       f > sqrt(n) for {good_other}, fails for {bad_other}")
    print(f"direct recomputation of f(n) = p*q for {checked_direct} triples with p <= {direct}: done")


if __name__ == "__main__":
    main()
