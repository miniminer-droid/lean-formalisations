#!/usr/bin/env python3
"""Exceptions to the strong form of Erdős Problem 699 with i = 3, n = 3^m + 1 and j = n / 2.

`Erdos699.eq_three_pow_add_one_of_central` (SmallCases.lean) proves that for i = 3 and j = n / 2
the strong form can only fail when n = 3^m + 1.  Here n - 1 = 3^m, so the primes p > 3 dividing
C(n, 3) are the primes p >= 5 dividing n * (n - 2) = (3^m + 1) * (3^m - 1).  By Kummer's theorem
such a p divides C(2j, j) exactly when some base-p digit of j is at least p / 2.

For each m this script looks for a prime 5 <= p < BOUND (or one of the EXTRA_PRIMES below)
dividing 3^m - 1 or 3^m + 1 with such a digit.  If it finds one, (n, 3, n/2) is not an exception.
Otherwise it reports the exponent as "not excluded": that is not a proof of an exception, since
larger primes were not examined.  (The known exceptions m = 2, 3, 5, 7, 13 are reported this way;
for them the full factorisation confirms the exception.)

Usage: python3 three_pow_plus_one.py MAX_M [BOUND]      (default BOUND = 1000000)

With the defaults, MAX_M = 222 reports exactly m = 2, 3, 5, 7, 13; the first exponent that the
script cannot decide is m = 223.
"""
import sys


# Large primes found by factoring 3^m - 1 or 3^m + 1 with PARI, for exponents that no prime below
# 10^6 excludes.  Each is only used after checking that it really divides 3^m - 1 or 3^m + 1.
EXTRA_PRIMES = [8483499631]  # a prime factor of 3^163 + 1; needed for m = 163


def primes_below(bound):
    sieve = bytearray([1]) * bound
    sieve[0:2] = b"\x00\x00"
    for k in range(2, int(bound ** 0.5) + 1):
        if sieve[k]:
            sieve[k * k::k] = bytearray(len(sieve[k * k::k]))
    return [k for k in range(bound) if sieve[k]]


def has_large_digit(j, p):
    """True iff some base-p digit of j is >= p/2, i.e. p divides C(2j, j)."""
    while j:
        if 2 * (j % p) >= p:
            return True
        j //= p
    return False


def main(max_m, bound):
    primes = [p for p in primes_below(bound) if p >= 5] + EXTRA_PRIMES
    not_excluded = []
    for m in range(2, max_m + 1):
        j = (3 ** m + 1) // 2
        witness = None
        for p in primes:
            r = pow(3, m, p)
            if (r == 1 or r == p - 1) and has_large_digit(j, p):
                witness = p
                break
        if witness is None:
            not_excluded.append(m)
            print(m, "not excluded", flush=True)
    print("exponents m <= %d not excluded: %s" % (max_m, not_excluded))


if __name__ == "__main__":
    if len(sys.argv) < 2:
        print(__doc__)
    else:
        main(int(sys.argv[1]), int(sys.argv[2]) if len(sys.argv) > 2 else 1000000)
