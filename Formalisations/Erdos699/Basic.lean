/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Erdős Problem 699: what a counterexample would have to look like

**Erdős Problem 699** (Erdős and Szekeres, 1978) asks: is it true that for all `1 ≤ i < j ≤ n / 2`
there is a prime `p ≥ i` dividing both binomial coefficients `C(n, i)` and `C(n, j)`?
Erdős and Szekeres also asked whether one can even take `p > i`, apart from a few exceptions.

The problem is **open**, and this file does **not** solve it. It proves, with no gaps, a list of
necessary conditions that any triple `(n, i, j)` without such a prime must satisfy.

We write

* `Erdos699.Good n i j` for "some prime `p ≥ i` divides `gcd (C(n, i), C(n, j))`", and
* `Erdos699.StrictGood n i j` for the same with `p > i`.

## Main results

* `Erdos699.sub_dvd_choose_mul_descFactorial`: the divisibility
  `(n - r) ∣ C(n, j) * j * (j - 1) * ⋯ * (j - r)`, which drives everything else.
* `Erdos699.exists_pow_dvd_sub_of_not_strictGood`: if `StrictGood n i j` fails, `p > i` is prime,
  `r < i` and `p ^ e ∣ n - r`, then `p ^ e` divides one of `j, j - 1, …, j - r`.
* `Erdos699.dvd_of_not_strictGood`: if `StrictGood n i j` fails, then every divisor of `n` built
  from primes `> i` divides `j`.
* `Erdos699.strictGood_of_lt_minFac`: the strong form holds whenever `n` has no prime factor `≤ i`.
* `Erdos699.four_mul_le_sq_of_not_strictGood`: if `StrictGood n i j` fails and `i ≥ 2`, then
  `4 * R' ≤ S ^ 2`, where `n = S * R`, `n - 1 = S' * R'` and `R`, `R'` are built from primes `> i`.
  So the part of `n - 1` made of large primes is small: `4 * (n - 1) ≤ S ^ 2 * S'`.
* `Erdos699.prime_le_of_central`: in the central case `n = 2 * j`, if `StrictGood n i j` fails
  then `n - 1, n - 3, n - 5, …` (down to `n - r` for odd `r < i`) only have prime factors `≤ i`.
-/

namespace Erdos699

open Nat

/-- The conclusion of Erdős Problem 699 for the triple `(n, i, j)`: some prime `p ≥ i` divides
both `C(n, i)` and `C(n, j)`. -/
def Good (n i j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- The conclusion of the Erdős–Szekeres strengthening for the triple `(n, i, j)`: some prime
`p > i` divides both `C(n, i)` and `C(n, j)`. -/
def StrictGood (n i j : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

theorem StrictGood.good {n i j : ℕ} (h : StrictGood n i j) : Good n i j := by
  obtain ⟨p, hp, hip, hd⟩ := h
  exact ⟨p, hp, hip.le, hd⟩

/-! ### The basic divisibility -/

/-- `C(n, j) * j (j - 1) ⋯ (j - r + 1) = n (n - 1) ⋯ (n - r + 1) * C(n - r, j - r)`. -/
theorem choose_mul_descFactorial {n j r : ℕ} (hrj : r ≤ j) :
    n.choose j * j.descFactorial r = n.descFactorial r * (n - r).choose (j - r) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul (n := n) hrj
  calc n.choose j * (r ! * j.choose r) = r ! * (n.choose j * j.choose r) := by ring
    _ = r ! * (n.choose r * (n - r).choose (j - r)) := by rw [h]
    _ = r ! * n.choose r * (n - r).choose (j - r) := by ring

/-- The key divisibility: `n - r` divides `C(n, j) * j (j - 1) ⋯ (j - r)`. -/
theorem sub_dvd_choose_mul_descFactorial {n j r : ℕ} (hrj : r < j) :
    (n - r) ∣ n.choose j * j.descFactorial (r + 1) := by
  rw [choose_mul_descFactorial hrj, Nat.descFactorial_succ]
  exact (dvd_mul_right _ _).mul_right _

/-- `n - r` divides `n (n - 1) ⋯ (n - i + 1)` when `r < i`. -/
theorem sub_dvd_descFactorial {n i r : ℕ} (hri : r < i) : (n - r) ∣ n.descFactorial i := by
  rw [Nat.descFactorial_eq_prod_range]
  exact Finset.dvd_prod_of_mem (fun k => n - k) (Finset.mem_range.2 hri)

/-- A prime `p > i` dividing one of `n, n - 1, …, n - i + 1` divides `C(n, i)`. -/
theorem prime_dvd_choose_of_dvd_sub {p n i r : ℕ} (hp : p.Prime) (hip : i < p) (hri : r < i)
    (h : p ∣ n - r) : p ∣ n.choose i := by
  have h1 : p ∣ n.descFactorial i := h.trans (sub_dvd_descFactorial hri)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
  · exact absurd ((Nat.Prime.dvd_factorial hp).1 h2) (by omega)
  · exact h2

/-- If a prime power `p ^ e` divides a product of `r + 1 ≤ p` consecutive numbers
`j, j - 1, …, j - r`, then it divides one of them. -/
theorem exists_pow_dvd_sub_of_dvd_prod {p e j r : ℕ} (hp : p.Prime) (hrp : r < p) (hrj : r ≤ j)
    (h : p ^ e ∣ ∏ s ∈ Finset.range (r + 1), (j - s)) : ∃ s ≤ r, p ^ e ∣ j - s := by
  by_cases hex : ∃ s₀ ∈ Finset.range (r + 1), p ∣ j - s₀
  · obtain ⟨s₀, hs₀, hps₀⟩ := hex
    have hs₀r : s₀ ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs₀)
    refine ⟨s₀, hs₀r, ?_⟩
    rw [← Finset.mul_prod_erase _ _ hs₀] at h
    refine Nat.Coprime.dvd_of_dvd_mul_right ?_ h
    refine Nat.Coprime.prod_right fun s hs => ?_
    refine Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 fun hps => ?_)
    rw [Finset.mem_erase, Finset.mem_range] at hs
    obtain ⟨hne, hsr⟩ := hs
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h3 : p ∣ (j - s) - (j - s₀) := Nat.dvd_sub hps hps₀
      have h4 : (j - s) - (j - s₀) = s₀ - s := by omega
      rw [h4] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
    · have h3 : p ∣ (j - s₀) - (j - s) := Nat.dvd_sub hps₀ hps
      have h4 : (j - s₀) - (j - s) = s - s₀ := by omega
      rw [h4] at h3
      have := Nat.le_of_dvd (by omega) h3
      omega
  · push Not at hex
    have hcop : Nat.Coprime (p ^ e) (∏ s ∈ Finset.range (r + 1), (j - s)) :=
      Nat.Coprime.prod_right fun s hs =>
        Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 (hex s hs))
    have h1 : p ^ e = 1 := Nat.Coprime.eq_one_of_dvd hcop h
    exact ⟨0, Nat.zero_le _, by rw [h1]; exact one_dvd _⟩

/-- If `p > r` is prime, `p ^ e ∣ n - r` and `p ∤ C(n, j)`, then `p ^ e` divides one of
`j, j - 1, …, j - r`. -/
theorem exists_pow_dvd_sub {p e n j r : ℕ} (hp : p.Prime) (hrp : r < p) (hrj : r < j)
    (hpe : p ^ e ∣ n - r) (hpc : ¬ p ∣ n.choose j) : ∃ s ≤ r, p ^ e ∣ j - s := by
  have h1 : p ^ e ∣ n.choose j * j.descFactorial (r + 1) :=
    hpe.trans (sub_dvd_choose_mul_descFactorial hrj)
  have hcop : Nat.Coprime (p ^ e) (n.choose j) :=
    Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpc)
  have h2 : p ^ e ∣ j.descFactorial (r + 1) := hcop.dvd_of_dvd_mul_left h1
  rw [Nat.descFactorial_eq_prod_range] at h2
  exact exists_pow_dvd_sub_of_dvd_prod hp hrp hrj.le h2

/-! ### Consequences for a triple where the strong form fails -/

/-- **Structure lemma.** Suppose no prime `p > i` divides both `C(n, i)` and `C(n, j)`. If `p > i`
is prime, `r < i`, and `p ^ e` divides `n - r`, then `p ^ e` divides one of `j, j - 1, …, j - r`. -/
theorem exists_pow_dvd_sub_of_not_strictGood {n i j : ℕ} (hij : i < j)
    (hbad : ¬ StrictGood n i j) {p e r : ℕ} (hp : p.Prime) (hip : i < p) (hri : r < i)
    (hpe : p ^ e ∣ n - r) : ∃ s ≤ r, p ^ e ∣ j - s := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact ⟨0, Nat.zero_le _, by simp⟩
  have hpn : p ∣ n - r := (dvd_pow_self p he.ne').trans hpe
  have hpi : p ∣ n.choose i := prime_dvd_choose_of_dvd_sub hp hip hri hpn
  have hpj : ¬ p ∣ n.choose j := fun h => hbad ⟨p, hp, hip, Nat.dvd_gcd hpi h⟩
  exact exists_pow_dvd_sub hp (by omega) (by omega) hpe hpj

/-- Suppose no prime `p > i` divides both `C(n, i)` and `C(n, j)`. Then every divisor `d` of `n`
all of whose prime factors exceed `i` divides `j`. -/
theorem dvd_of_not_strictGood {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j)
    (hbad : ¬ StrictGood n i j) {d : ℕ} (hd : d ∣ n) (hrough : ∀ p, p.Prime → p ∣ d → i < p) :
    d ∣ j := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hpk
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have hip : i < p := hrough p hp ((dvd_pow_self p hk.ne').trans hpk)
  obtain ⟨s, hs, hdvd⟩ := exists_pow_dvd_sub_of_not_strictGood hij hbad hp hip (r := 0)
    (by omega) (by simpa using hpk.trans hd)
  obtain rfl : s = 0 := by omega
  simpa using hdvd

/-- The strong form of the conjecture holds for `(n, i, j)` whenever `n` has no prime factor
`≤ i`. (For `i = 1` this is the classical fact that `gcd (n, C(n, j)) > 1`.) -/
theorem strictGood_of_lt_minFac {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j < n)
    (h : i < n.minFac) : StrictGood n i j := by
  by_contra hbad
  have hdvd : n ∣ j := dvd_of_not_strictGood hi hij hbad dvd_rfl fun p hp hpn =>
    lt_of_lt_of_le h (Nat.minFac_le_of_dvd hp.two_le hpn)
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Smooth-part inequality.** Suppose `i ≥ 2` and no prime `p > i` divides both `C(n, i)` and
`C(n, j)`, where `i < j ≤ n / 2`. Write `n = S * R` and `n - 1 = S' * R'` where all prime factors
of `R` and of `R'` exceed `i`. Then `4 * R' ≤ S ^ 2`. -/
theorem four_mul_le_sq_of_not_strictGood {n i j S R S' R' : ℕ} (hi : 2 ≤ i) (hij : i < j)
    (hjn : j ≤ n / 2) (hbad : ¬ StrictGood n i j)
    (hn : n = S * R) (hR : ∀ p, p.Prime → p ∣ R → i < p)
    (hn1 : n - 1 = S' * R') (hR' : ∀ p, p.Prime → p ∣ R' → i < p) :
    4 * R' ≤ S ^ 2 := by
  have hjn' : j ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hR0 : 0 < R := Nat.pos_of_ne_zero (by rintro rfl; simp at hn; omega)
  obtain ⟨t, rfl⟩ : R ∣ j :=
    dvd_of_not_strictGood (by omega) hij hbad (Dvd.intro_left S hn.symm) hR
  have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hij)
  have htS : 2 * t ≤ S := by
    have h1 : 2 * (R * t) ≤ S * R := by omega
    exact Nat.le_of_mul_le_mul_right (by linarith) hR0
  have key : R' ∣ t * (S - t) := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hpR' : p ∣ R' := (dvd_pow_self p hk.ne').trans hpk
    have hip : i < p := hR' p hp hpR'
    have hpn1 : p ^ k ∣ n - 1 := hpk.trans (Dvd.intro_left S' hn1.symm)
    have hpnotR : ¬ p ∣ R := by
      intro hpR
      have h1 : p ∣ n := hpR.trans (Dvd.intro_left S hn.symm)
      have h2 : p ∣ n - 1 := (dvd_pow_self p hk.ne').trans hpn1
      have h3 : p ∣ n - (n - 1) := Nat.dvd_sub h1 h2
      have h4 : n - (n - 1) = 1 := by omega
      rw [h4] at h3
      exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
    have hcop : Nat.Coprime (p ^ k) R :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpnotR)
    obtain ⟨s, hs, hdvd⟩ := exists_pow_dvd_sub_of_not_strictGood hij hbad hp hip (r := 1)
      (by omega) hpn1
    interval_cases s
    · have h5 : p ^ k ∣ R * t := by simpa using hdvd
      exact (hcop.dvd_of_dvd_mul_left h5).mul_right _
    · have h5 : p ^ k ∣ (n - 1) - (R * t - 1) := Nat.dvd_sub hpn1 hdvd
      have h6 : (n - 1) - (R * t - 1) = (S - t) * R := by
        have h7 : 1 ≤ R * t := Nat.mul_pos hR0 ht0
        have h8 : (S - t) * R = S * R - R * t := by rw [Nat.sub_mul, Nat.mul_comm t R]
        omega
      rw [h6] at h5
      exact (hcop.dvd_of_dvd_mul_right h5).mul_left _
  have hpos : 0 < t * (S - t) := Nat.mul_pos ht0 (by omega)
  have hle : R' ≤ t * (S - t) := Nat.le_of_dvd hpos key
  obtain ⟨d, rfl⟩ : ∃ d, S = 2 * t + d := ⟨S - 2 * t, by omega⟩
  have h9 : 2 * t + d - t = t + d := by omega
  rw [h9] at hle
  nlinarith [Nat.zero_le (d * d)]

/-- The same inequality in terms of `n`: `4 * (n - 1) ≤ S ^ 2 * S'`. -/
theorem four_mul_pred_le_of_not_strictGood {n i j S R S' R' : ℕ} (hi : 2 ≤ i) (hij : i < j)
    (hjn : j ≤ n / 2) (hbad : ¬ StrictGood n i j)
    (hn : n = S * R) (hR : ∀ p, p.Prime → p ∣ R → i < p)
    (hn1 : n - 1 = S' * R') (hR' : ∀ p, p.Prime → p ∣ R' → i < p) :
    4 * (n - 1) ≤ S ^ 2 * S' := by
  have h := four_mul_le_sq_of_not_strictGood hi hij hjn hbad hn hR hn1 hR'
  calc 4 * (n - 1) = 4 * R' * S' := by rw [hn1]; ring
    _ ≤ S ^ 2 * S' := Nat.mul_le_mul_right _ h

/-- **Central case.** Suppose `n = 2 * j` and no prime `p > i` divides both `C(n, i)` and
`C(n, j)`. Then for every odd `r < i`, all prime factors of `n - r` are at most `i`. -/
theorem prime_le_of_central {n i j : ℕ} (hij : i < j) (hn : n = 2 * j)
    (hbad : ¬ StrictGood n i j) {r : ℕ} (hr : Odd r) (hri : r < i) {p : ℕ} (hp : p.Prime)
    (hpd : p ∣ n - r) : p ≤ i := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs, hdvd⟩ := exists_pow_dvd_sub_of_not_strictGood hij hbad hp hlt hri
    (e := 1) (by simpa using hpd)
  rw [pow_one] at hdvd
  have h2 : p ∣ 2 * (j - s) := hdvd.mul_left 2
  obtain ⟨m, hm⟩ := hr
  rcases Nat.lt_or_ge (2 * s) r with h | h
  · have h3 : p ∣ 2 * (j - s) - (n - r) := Nat.dvd_sub h2 hpd
    have h4 : 2 * (j - s) - (n - r) = r - 2 * s := by omega
    rw [h4] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega
  · have h3 : p ∣ (n - r) - 2 * (j - s) := Nat.dvd_sub hpd h2
    have h4 : (n - r) - 2 * (j - s) = 2 * s - r := by omega
    rw [h4] at h3
    have := Nat.le_of_dvd (by omega) h3
    omega

end Erdos699
