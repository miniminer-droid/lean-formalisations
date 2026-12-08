#!/usr/bin/env python3
"""Brute-force check of Erdős Problem 699 straight from the definition, for all n <= N.

For every 1 <= i < j <= n/2 it computes g = gcd(C(n, i), C(n, j)) exactly and looks at the
prime factors of g.  It prints
  * every triple with no prime p > i dividing g ("exception to the strong form"), and
  * every triple with no prime p >= i dividing g (a counterexample to the problem itself;
    none is known).

Usage: python3 brute_force.py N        (N = 600 takes about a minute)
"""
import sys
from math import comb, gcd


def largest_prime_factor(g):
    best, d = 1, 2
    while d * d <= g:
        while g % d == 0:
            best, g = d, g // d
        d += 1
    return max(best, g) if g > 1 else best


def main(limit):
    for n in range(2, limit + 1):
        row = [comb(n, k) for k in range(n // 2 + 1)]
        for i in range(1, n // 2):
            for j in range(i + 1, n // 2 + 1):
                p = largest_prime_factor(gcd(row[i], row[j]))
                if p < i:
                    print("COUNTEREXAMPLE", (n, i, j), flush=True)
                elif p == i:
                    print("exception to the strong form", (n, i, j), flush=True)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(__doc__)
    else:
        main(int(sys.argv[1]))
