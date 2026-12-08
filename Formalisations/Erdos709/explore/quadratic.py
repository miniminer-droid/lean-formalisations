#!/usr/bin/env python3
"""Erdős Problem 709: the quadratic configurations of ../Quadratic.lean, checked by computer.

The configuration is due to Green and Ruzsa (arithmetic Kakeya paper, Section 5).  For a
modulus Q, a multiplier lam, a centre c and r time steps it has N = lam*Q lines:

    line number E (0 <= E < N):  slope E,  intercept  c*(N-1-E) + ((E*E + c) % Q).

At time t the position of line E is congruent to E^2 + (t-c)*E modulo Q and lies in a block of
(|t-c|*lam + 1)*Q consecutive integers.  So the number of positions at time t is at most
(|t-c|*lam + 1) * rho, where rho bounds the number of values of x^2 + s*x modulo Q.

This script
  1. counts the positions exactly for some small cases and compares with the bound,
  2. turns two small cases into explicit integers and an explicit stretch with too few
     multiples (exact arithmetic, using realize.py),
  3. chooses moduli for a list of targets and prints the thresholds proved in
     ../QuadraticCases.lean.

Nothing here is needed for the Lean proofs.

Run:  python3 quadratic.py          (about a minute)
      python3 quadratic.py search   (also redo the search for the best moduli; a few minutes)
"""
import sys
from fractions import Fraction
from math import gcd, prod

from realize import realize


def quad_lines(Q, lam, c):
    N = lam * Q
    return [(c * (N - 1 - E) + ((E * E + c) % Q), E) for E in range(N)]


def exact_points(lines, r):
    return [len({X + t * E for (X, E) in lines}) for t in range(1, r + 1)]


def nvalues(q):
    """Largest number of values of x^2 + s*x modulo q, over all s."""
    return max(len({(x * x + s * x) % q for x in range(q)}) for s in range(q))


def rho(q):
    """The bound used in QuadraticCases.lean (`rhoFn`)."""
    return {4: 2, 9: 4, 25: 11, 49: 22}.get(q, (q + 1) // 2)


def weight(r, lam, c):
    return sum(abs(t - c) * lam + 1 for t in range(1, r + 1))


def primes_upto(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            for j in range(i * i, n + 1, i):
                s[j] = False
    return [i for i in range(n + 1) if s[i]]


PRIMES = primes_upto(400)

# (r, lam, moduli): the cases proved in ../QuadraticCases.lean (times 1..r centred at r/2)
CASES = [
    (6, 2, [4, 9, 5, 7]),
    (10, 2, [4, 9, 25, 7, 11]),
    (20, 2, [4, 9, 25, 7, 11, 13, 17]),
    (100, 1, [4, 9, 25, 7, 11, 13, 17, 19, 23, 29, 31, 37]),
    (1000, 1, [4, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71]),
    (10000, 1, [4, 9, 25, 49] + [p for p in PRIMES if 11 <= p <= 97]),
    (10 ** 6, 1, [4, 9, 25, 7] + [p for p in PRIMES if 11 <= p <= 167]),
]


def case_data(r, lam, mods):
    assert r % 2 == 0
    c = r // 2
    W = weight(r, lam, c)
    assert W == c * c * lam + 2 * c
    assert all(gcd(a, b) == 1 for i, a in enumerate(mods) for b in mods[:i])
    assert all(q == 4 or q % 2 == 1 for q in mods)
    R = prod(rho(q) for q in mods)
    Q = prod(mods)
    assert W * R < lam * Q
    return c, W, R, Q, W * R + 1


def search(T, options):
    """Smallest rho with Q/rho > T over products of the given moduli (one option per prime)."""
    best = [None]

    def rec(i, Q, R, mods):
        if Fraction(Q, R) > T:
            if best[0] is None or R < best[0][0]:
                best[0] = (R, Q, list(mods))
            return
        if i >= len(options) or (best[0] is not None and R >= best[0][0]):
            return
        for (q, rh) in options[i]:
            mods.append(q)
            rec(i + 1, Q * q, R * rh, mods)
            mods.pop()
        if len(mods) + 3 > i:          # allow a few primes to be skipped
            rec(i + 1, Q, R, mods)

    rec(0, 1, 1, [])
    return best[0]


def best_moduli(r, lams=(1, 2, 3, 4)):
    options = []
    for p in PRIMES:
        if p == 2:
            options.append([(4, 2)])
        elif p == 3:
            options.append([(3, 2), (9, 4)])
        elif p == 5:
            options.append([(5, 3), (25, 11)])
        elif p == 7:
            options.append([(7, 4), (49, 22)])
        else:
            options.append([(p, (p + 1) // 2)])
    c = r // 2
    out = None
    for lam in lams:
        W = weight(r, lam, c)
        res = search(Fraction(W, lam), options)
        if res is not None and (out is None or W * res[0] + 1 < out[0]):
            out = (W * res[0] + 1, lam, res[2])
    return out


if __name__ == "__main__":
    print("1. The bounds for the numbers of values used in the Lean file")
    for q in (4, 9, 25, 49, 3, 5, 7, 11, 13, 17):
        print(f"   modulus {q}: x^2 + s*x takes at most {nvalues(q)} values (bound used: {rho(q)})")
        assert nvalues(q) <= rho(q)

    print("2. Exact counts of positions for small cases (bound in brackets)")
    for (r, lam, c, mods) in [(3, 4, 2, [4, 3]), (4, 2, 2, [4, 9, 5]), (6, 2, 3, [4, 9, 5, 7]),
                              (10, 2, 5, [4, 9, 25, 7, 11])]:
        Q = prod(mods)
        L = quad_lines(Q, lam, c)
        pts = exact_points(L, r)
        R = prod(rho(q) for q in mods)
        bounds = [(abs(t - c) * lam + 1) * R for t in range(1, r + 1)]
        assert all(p <= b for p, b in zip(pts, bounds))
        print(f"   moduli {mods}, lam = {lam}, centre {c}: {len(L)} lines, {r} time steps,"
              f" positions {sum(pts)} (bound {sum(bounds)})")
        assert sum(pts) < len(L)

    print("3. Explicit integers and an explicit stretch (exact arithmetic)")
    print("   moduli [4, 3], lam = 4, centre 2, three time steps: 48 numbers, a stretch almost"
          " 4 times the largest")
    realize(quad_lines(12, 4, 2), 3, m_scale=10 ** 6, lam="primorial")
    print("   moduli [4, 9, 5], lam = 2, centre 2, four time steps: 360 numbers, a stretch"
          " almost 5 times the largest")
    realize(quad_lines(180, 2, 2), 4, m_scale=10 ** 8, lam="primorial")

    print("4. The cases proved in ../QuadraticCases.lean")
    for (r, lam, mods) in CASES:
        c, W, R, Q, n0 = case_data(r, lam, mods)
        print(f"   f(n) >= {r + 1} for n >= {n0} (about {n0:.2e}): moduli {mods}, lam = {lam}")

    if len(sys.argv) > 1 and sys.argv[1] == "search":
        print("5. Search for the best moduli (thresholds from the proved bound)")
        for r in (2, 4, 6, 8, 10, 12, 14, 20, 30, 50, 100, 200, 500, 1000):
            n0, lam, mods = best_moduli(r)
            print(f"   f(n) >= {r + 1} for n >= {n0} (about {n0:.2e}): moduli {mods}, lam = {lam}")
