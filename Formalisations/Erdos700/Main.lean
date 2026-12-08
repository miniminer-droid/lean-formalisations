/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Formalisations.Erdos700.ThreePrimes
import Formalisations.Erdos700.Triples
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Preorder.Finite

/-!
# Erdős Problem 700 (b): infinitely many composite `n` with `f n > √n`

Let `f n = min_{1 < k ≤ n / 2} gcd (n, C(n, k))`.  **Erdős Problem 700** (Erdős and Szekeres,
1978) has three parts; part (b) asks:

> Are there infinitely many composite `n` such that `f n > √n`?

This file proves that the answer is **yes** (`Erdos700.erdos_700_parts_ii`).  The statement is the
one in Google DeepMind's *formal-conjectures* (`Erdos700.erdos_700.parts.ii`), with the same
definition of `f`; `f n > √n` is written `(f n) ^ 2 > n`.

The witnesses are `n = p * q * r` for primes `p < q < r` that are close together and whose second
gap is larger than the first.  `ThreePrimes.lean` shows that every such `n` works, and
`Triples.lean` shows that there are such triples beyond any bound.

## What is and is not claimed

* The answer to part (b) was already known when this file was written: see the credits in
  `ThreePrimes.lean` and the README.  This file contributes a complete machine-checked proof,
  which we could not find elsewhere.
* Parts (a) and (c) of Problem 700 are not addressed.  The problem as a whole remains open.
-/

namespace Erdos700

/-- `f n = min_{1 < k ≤ n / 2} gcd (n, C(n, k))`.  (The infimum is `0` when the range of `k` is
empty, that is when `n < 4`.)  This is the definition used in *formal-conjectures*. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

/-- **Exact value.**  For a close prime triple `p < q < r` with increasing gaps,
`f (p * q * r) = p * q`. -/
theorem f_eq {p a c : ℕ} (hp : p.Prime) (hq : (p + a).Prime) (hr : (p + a + c).Prime)
    (ha : 0 < a) (hac : a < c) (hsize : 2 * (a + c) ^ 2 ≤ p) :
    f (p * (p + a) * (p + a + c)) = p * (p + a) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpq : 2 * 2 ≤ p * (p + a) := Nat.mul_le_mul hp2 (by omega)
  -- `k = r` lies in the range `1 < k ≤ n / 2`
  have hr1 : 1 < p + a + c := by omega
  have hr2 : p + a + c ≤ p * (p + a) * (p + a + c) / 2 := by
    have h1 : 2 * (p + a + c) ≤ p * (p + a) * (p + a + c) := Nat.mul_le_mul_right _ (by omega)
    omega
  apply le_antisymm
  · -- the value `p * q` is attained at `k = r`
    have h : f (p * (p + a) * (p + a + c)) ≤ Nat.gcd (p * (p + a) * (p + a + c))
        ((p * (p + a) * (p + a + c)).choose (p + a + c)) :=
      Nat.sInf_le ⟨p + a + c, hr1, hr2, rfl⟩
    rwa [gcd_choose_eq hp hq hr ha (by omega)] at h
  · -- and no `k` does better
    have hne : {m | ∃ k, 1 < k ∧ k ≤ p * (p + a) * (p + a + c) / 2 ∧
        m = Nat.gcd (p * (p + a) * (p + a + c))
          ((p * (p + a) * (p + a + c)).choose k)}.Nonempty :=
      ⟨_, p + a + c, hr1, hr2, rfl⟩
    obtain ⟨k, hk1, hk2, hk⟩ := Nat.sInf_mem hne
    rw [f, hk]
    exact mul_le_gcd hp hq hr ha hac hsize (by omega) (by omega)

/-- For a close prime triple with increasing gaps, `f (pqr) ^ 2 > pqr`. -/
theorem lt_f_sq {p a c : ℕ} (hp : p.Prime) (hq : (p + a).Prime) (hr : (p + a + c).Prime)
    (ha : 0 < a) (hac : a < c) (hsize : 2 * (a + c) ^ 2 ≤ p) :
    p * (p + a) * (p + a + c) < f (p * (p + a) * (p + a + c)) ^ 2 := by
  rw [f_eq hp hq hr ha hac hsize]
  exact lt_mul_sq hp ha hac hsize

/-- **Erdős Problem 700, part (b).**  There are infinitely many composite `n` with `f n > √n`,
where `f n = min_{1 < k ≤ n / 2} gcd (n, C(n, k))`. -/
theorem erdos_700_parts_ii : {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ (f n) ^ 2 > n}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, a, c, hpB, hp, hq, hr, ha, hac, hsize⟩ := exists_triple (max 9 B) (le_max_left _ _)
  have hp2 : 2 ≤ p := hp.two_le
  have hqr : 2 * 2 ≤ (p + a) * (p + a + c) := Nat.mul_le_mul hq.two_le hr.two_le
  -- `B < p ≤ n`
  have hBp : B < p := by
    have h1 : B < 4 ^ B := Nat.lt_pow_self (by norm_num)
    have h2 : 4 ^ B ≤ 4 ^ max 9 B := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    omega
  have hpn : p ≤ p * (p + a) * (p + a + c) := by
    have h1 : p * 1 ≤ p * ((p + a) * (p + a + c)) := Nat.mul_le_mul_left _ (by omega)
    rw [← mul_assoc] at h1
    omega
  refine ⟨p * (p + a) * (p + a + c), ⟨?_, by omega, lt_f_sq hp hq hr ha hac hsize⟩, by omega⟩
  -- `n` is not prime
  rw [mul_assoc]
  exact Nat.not_prime_mul (by omega) (by omega)

end Erdos700
