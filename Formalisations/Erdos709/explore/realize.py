#!/usr/bin/env python3
"""Erdős Problem 709: turn a "line configuration" into an explicit set of integers and an
explicit stretch of consecutive integers with too few multiples, using exact integer arithmetic.

This is an independent check of the construction that is proved in Lean in ../Basic.lean.
Nothing here is needed for the Lean proofs.

A configuration is a list of lines (X, E) = (intercept, slope) with pairwise distinct slopes,
together with a number r of time steps.  The slice at time t = 1..r is the set {X + t*E}.
If the slices have fewer points in total than there are lines, we get

  * one integer per line:  m + Lam*E   (m = 1 mod Lam, Lam divisible by every prime up to the
    largest slope), pairwise coprime;
  * a number k with (m + Lam*E) | k + Lam*X for every line (Chinese remainder theorem);
  * the stretch of integers strictly between k + Lam*Xmax and k + (r+1)*m.

Every multiple of m + Lam*E in the stretch is k + t*m + Lam*(X + t*E) for some t = 1..r, so the
multiples of all the integers together are at most (number of slice points) numbers: fewer than
the number of integers.  So no choice of distinct multiples exists.

Run:  python3 realize.py
"""
from math import gcd, factorial
from fractions import Fraction


def crt(residues, moduli):
    """Smallest x >= 0 with x = residues[i] mod moduli[i] (moduli pairwise coprime)."""
    x, M = 0, 1
    for r_, m_ in zip(residues, moduli):
        assert gcd(M, m_) == 1
        x += M * (((r_ - x) * pow(M, -1, m_)) % m_)
        M *= m_
    return x


def slices(lines, r):
    return [sorted({X + t * E for (X, E) in lines}) for t in range(1, r + 1)]


def primorial(n):
    p = 1
    for q in range(2, n + 1):
        if all(q % d for d in range(2, int(q ** 0.5) + 1)):
            p *= q
    return p


def realize(lines, r, m_scale, lam="factorial", verbose=True, show=False):
    g = len(lines)
    slopes = [E for (_, E) in lines]
    assert len(set(slopes)) == g, "slopes must be distinct"
    assert all(X >= 0 and E >= 0 for X, E in lines)
    S = slices(lines, r)
    pts = sum(len(s) for s in S)
    B = max(slopes)
    Xmax = max(X for (X, _) in lines)
    Lam = factorial(B) if lam == "factorial" else primorial(B)
    m = 1 + Lam * m_scale
    gens = [m + Lam * E for (_, E) in lines]
    for i in range(g):
        for j in range(i):
            assert gcd(gens[i], gens[j]) == 1
    k = crt([(-Lam * X) % j for (X, _), j in zip(lines, gens)], gens)
    lo = k + Lam * Xmax + 1          # first integer of the stretch
    hi = k + (r + 1) * m - 1         # last integer of the stretch
    length = hi - lo + 1
    marked = set()
    for (X, E), j in zip(lines, gens):
        assert (k + Lam * X) % j == 0
        x = -((-lo) // j) * j        # first multiple of j that is >= lo
        while x <= hi:
            marked.add(x)
            x += j
    predicted = {k + t * m + Lam * v for t in range(1, r + 1) for v in S[t - 1]}
    assert marked <= predicted
    ratio = Fraction(length, max(gens))
    if verbose:
        print(f"  lines: {g}   time steps: {r}   slice sizes: {[len(s) for s in S]}"
              f"   slice points in total: {pts}")
        print(f"  integers in the stretch divisible by at least one of the {g} numbers: "
              f"{len(marked)}")
        print(f"  length of the stretch / largest of the numbers = {float(ratio):.6f}")
        assert len(marked) < g
        print(f"  => {g} numbers, only {len(marked)} possible multiples: no distinct choice")
    if show:
        print("  the numbers:", sorted(gens))
        print(f"  the stretch: from {lo} to {hi} ({length} integers)")
        print("  the multiples in it:", [x - lo for x in sorted(marked)], f"(offsets from {lo})")
    return len(marked), g, ratio


def tensor(L1, L2, beta):
    """Product of two configurations; beta must exceed every slope of L1."""
    assert all(E < beta for _, E in L1)
    return [(X + beta * X2, E + beta * E2) for (X, E) in L1 for (X2, E2) in L2]


def power(L, k):
    beta = max(E for _, E in L) + 1
    out = [(0, 0)]
    for _ in range(k):
        out = tensor(L, out, beta)
    return out


def parabola(s, r):
    D = 2 * s + r + 2
    return [(u * u + 2 * s * (D - u), 2 * (D - u)) for u in range(D)]


def tensor_list(Ls):
    """Product of several configurations, as `tensorList` in ../Tensor.lean."""
    out = [(0, 0)]
    for L in reversed(Ls):
        out = tensor(L, out, max(E for _, E in L) + 1)
    return out


SIX_LINES = [(8, 2), (6, 4), (2, 8), (10, 1), (8, 3), (4, 7)]          # r = 2
RUZSA_LINES = [(2, 4), (6, 2), (0, 6), (12, 0), (3, 5), (11, 1)]       # r = 3
# found by computer search (gadget.c), used in ../Small.lean
SEVENTEEN_LINES = [(0, 18), (1, 17), (9, 15), (12, 14), (13, 11), (13, 13), (16, 10), (16, 12),
                   (17, 9), (20, 8), (21, 7), (28, 6), (29, 5), (32, 4), (33, 1), (33, 3),
                   (36, 0)]                                              # r = 3
FOUR_STEP_A = [(0, 4), (3, 3), (4, 2), (7, 1), (8, 0)]                  # r = 4
FOUR_STEP_B = [(0, 13), (1, 12), (8, 11), (9, 10), (12, 7), (16, 9), (17, 8), (20, 5), (21, 4),
               (25, 6), (28, 3), (29, 2), (36, 1), (37, 0)]              # r = 4
FIVE_STEP_A = [(0, 9), (5, 8), (8, 5), (8, 7), (9, 6), (28, 3), (29, 2), (32, 1), (33, 0)]
FIVE_STEP_B = [(0, 12), (4, 8), (10, 10), (16, 4), (18, 6), (34, 2), (36, 0)]

if __name__ == "__main__":
    print("r = 2: six numbers, a stretch almost 3 times the largest (small example)")
    realize(SIX_LINES, 2, m_scale=1000, lam="primorial", show=True)
    print("r = 2: the same with a larger m")
    realize(SIX_LINES, 2, m_scale=10 ** 6)
    print("r = 3: the square of the six Ruzsa lines: 36 numbers, a stretch almost 4 times "
          "the largest")
    print("  slices of the six lines:", slices(RUZSA_LINES, 3))
    realize(power(RUZSA_LINES, 2), 3, m_scale=10 ** 6)
    print("r = 3: seventeen lines with 6 + 4 + 6 = 16 points")
    print("  slices:", slices(SEVENTEEN_LINES, 3))
    realize(SEVENTEEN_LINES, 3, m_scale=10 ** 6)
    print("r = 4: a product of 5 lines and 14 lines: 70 numbers, a stretch almost 5 times "
          "the largest")
    print("  slice sizes of the factors:", [len(x) for x in slices(FOUR_STEP_A, 4)],
          [len(x) for x in slices(FOUR_STEP_B, 4)])
    realize(tensor_list([FOUR_STEP_A, FOUR_STEP_B]), 4, m_scale=10 ** 7, lam="primorial")
    print("r = 5: a product of 9, 9 and 7 lines: 567 numbers, a stretch almost 6 times "
          "the largest")
    print("  slice sizes of the factors:", [len(x) for x in slices(FIVE_STEP_A, 5)],
          [len(x) for x in slices(FIVE_STEP_B, 5)])
    realize(tensor_list([FIVE_STEP_A, FIVE_STEP_A, FIVE_STEP_B]), 5, m_scale=10 ** 8,
            lam="primorial")
    print("r = 4: the cube of the parabola configuration with s = 5 (slice counts only; the")
    print("  numbers are too large to enumerate): 16 lines, slices of sizes",
          [len(s) for s in slices(parabola(5, 4), 4)])
    P3 = power(parabola(5, 4), 3)
    S = slices(P3, 4)
    print(f"  cube: {len(P3)} lines, distinct slopes: {len({E for _, E in P3}) == len(P3)},"
          f" slice sizes {[len(s) for s in S]}, total {sum(len(s) for s in S)}")
