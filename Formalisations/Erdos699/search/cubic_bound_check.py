#!/usr/bin/env python3
"""Sanity checks for Formalisations/Erdos699/Cubic.lean (the Lean proof does not depend on them).

Usage:  python3 cubic_bound_check.py [BOUND]        (default BOUND = 1500)

1. Numerical test of the abstract cubic bound `Erdos699.ten_mul_le_cube_of_forall`.
   For every n <= BOUND and every 2 < j < n/2 take the largest R0 | n, R1 | n-1, R2 | n-2
   (R2 odd) such that
     * every prime power dividing R0 divides j,
     * every prime power dividing R1 divides j or j-1,
     * every prime power dividing R2 divides j, j-1 or j-2,
   and check that 10 * R1 * R2 <= (n / R0)^3.

2. Count the n <= N that are NOT covered by `Erdos699.erdos_699_three_of_lt`, that is, the n
   with 27 * 8^a >= 5 (n-1)(n-2), where 2^a is the exact power of two dividing n.
"""
import sys


def vp(n, p):
    e = 0
    while n > 0 and n % p == 0:
        n //= p
        e += 1
    return e


def prime_factors(n):
    ps, d = [], 2
    while d * d <= n:
        if n % d == 0:
            ps.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        ps.append(n)
    return ps


def check_abstract_bound(bound):
    worst, worst_case = 0.0, None
    for n in range(7, bound + 1):
        p0, p1, p2 = prime_factors(n), prime_factors(n - 1), prime_factors(n - 2)
        for j in range(3, (n - 1) // 2 + 1):
            r0 = 1
            for p in p0:
                r0 *= p ** min(vp(n, p), vp(j, p))
            r1 = 1
            for p in p1:
                e = vp(n - 1, p)
                r1 *= p ** max(min(e, vp(j, p)), min(e, vp(j - 1, p)))
            r2 = 1
            for p in p2:
                if p == 2:
                    continue
                e = vp(n - 2, p)
                r2 *= p ** max(min(e, vp(j, p)), min(e, vp(j - 1, p)), min(e, vp(j - 2, p)))
            s = n // r0
            lhs, rhs = 10 * r1 * r2, s ** 3
            if lhs > rhs:
                print("VIOLATION", n, j, r0, r1, r2, s)
                return False
            if lhs / rhs > worst:
                worst, worst_case = lhs / rhs, (n, j, r0, r1, r2, s)
    print(f"abstract bound holds for all n <= {bound}; "
          f"largest ratio 10*R1*R2 / S^3 = {worst:.4f} at (n, j, R0, R1, R2, S) = {worst_case}")
    return True


def count_uncovered(limit):
    count, a = 0, 2
    while 2 ** a <= limit:
        m = 1
        while 2 ** a * m <= limit:
            n = 2 ** a * m
            if 27 * 8 ** a < 5 * (n - 1) * (n - 2):
                break  # larger m only makes the right-hand side bigger
            count += 1
            m += 2
        a += 1
    return count


if __name__ == "__main__":
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    ok = check_abstract_bound(bound)
    for limit in (10 ** 6, 10 ** 9, 10 ** 12):
        print(f"n <= {limit} not covered by erdos_699_three_of_lt: {count_uncovered(limit)}")
    sys.exit(0 if ok else 1)
