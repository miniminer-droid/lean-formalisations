/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Formalisations.Erdos699.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.GCD

/-!
# Erdős Problem 699 for `i ≤ 3`

This file applies the structure lemmas of `Formalisations.Erdos699.Basic` to small `i`.

## Main results

* `Erdos699.exists_prime_dvd_gcd_choose`: two binomial coefficients `C(n, i)`, `C(n, j)` with
  `1 ≤ i < j < n` always share a prime factor (Erdős–Szekeres).
* `Erdos699.good_of_le_two`: Erdős Problem 699 holds for `i ≤ 2`.
* `Erdos699.four_mul_pred_le_four_pow`: if the strong form fails for `(n, 2, j)` and `n = 2 ^ a * m`
  with `m` odd, then `4 * (n - 1) ≤ 4 ^ a`: almost all of `n` is a power of two.
* `Erdos699.strictGood_two_of_not_sixteen_dvd`: for `i = 2` the strong form holds whenever `n` is
  not a multiple of `16`.
* `Erdos699.good_three_of_not_four_dvd`: Erdős Problem 699 holds for `i = 3` whenever `n` is not a
  multiple of `4`.
* `Erdos699.good_three_central`: Erdős Problem 699 holds for `i = 3` and `n = 2 * j`.
* `Erdos699.eq_three_pow_add_one_of_central`: if the strong form fails for `(2 * j, 3, j)` then
  `2 * j = 3 ^ d + 1`. This explains the known exceptions `(10, 3, 5)`, `(28, 3, 14)`,
  `(244, 3, 122)`, `(2188, 3, 1094)` and `(1594324, 3, 797162)`.
* `Erdos699.strictGood_four_central`: for `i = 4` and `n = 2 * j` even the strong form holds.
* `Erdos699.erdos_699_of_le_two`, `Erdos699.erdos_699_three_of_not_four_dvd`, …: the same results
  restated in exactly the form of the original problem.

So for `i = 3` the only case of the problem left open by this file is `4 ∣ n` and `j < n / 2`.
`Formalisations.Erdos699.Cubic` goes further: there a counterexample is shown to need a power of
two dividing `n` of size about `n ^ (2 / 3)`.
-/

namespace Erdos699

open Nat

/-! ### `i ≤ 2` -/

/-- Erdős–Szekeres: two binomial coefficients in the same row of Pascal's triangle (other than the
`1`s at the ends) share a prime factor. -/
theorem exists_prime_dvd_gcd_choose {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  apply Nat.exists_prime_and_dvd
  intro hcop
  have hcop' : Nat.Coprime (n.choose i) (n.choose j) := hcop
  have h := Nat.choose_mul (n := n) hij.le
  have hdvd : n.choose i ∣ j.choose i :=
    hcop'.dvd_of_dvd_mul_left (Dvd.intro _ h.symm)
  have hpos : 0 < j.choose i := Nat.choose_pos hij.le
  have hle : n.choose i ≤ j.choose i := Nat.le_of_dvd hpos hdvd
  have hlt : j.choose i < n.choose i := by
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have h0 : 0 < j.choose i' := Nat.choose_pos (by omega)
    calc j.choose (i' + 1) < j.choose i' + j.choose (i' + 1) := by omega
      _ = (j + 1).choose (i' + 1) := (Nat.choose_succ_succ' j i').symm
      _ ≤ n.choose (i' + 1) := Nat.choose_le_choose _ (by omega)
  omega

/-- For `i = 1` even the strong form holds. -/
theorem strictGood_one {n j : ℕ} (hj : 1 < j) (hjn : j < n) : StrictGood n 1 j := by
  obtain ⟨p, hp, hd⟩ := exists_prime_dvd_gcd_choose le_rfl hj hjn
  exact ⟨p, hp, hp.one_lt, hd⟩

/-- Erdős Problem 699 holds for `i ≤ 2`. -/
theorem good_of_le_two {n i j : ℕ} (hi : 1 ≤ i) (hi2 : i ≤ 2) (hij : i < j) (hjn : j ≤ n / 2) :
    Good n i j := by
  obtain ⟨p, hp, hd⟩ := exists_prime_dvd_gcd_choose (n := n) hi hij (by omega)
  exact ⟨p, hp, by have := hp.two_le; omega, hd⟩

/-- If the strong form fails for `(n, 2, j)`, where `n = 2 ^ a * m` with `m` odd and `a ≥ 1`, then
`4 * (n - 1) ≤ 4 ^ a`. In words: the power of two dividing `n` is at least `2 * √(n - 1)`. -/
theorem four_mul_pred_le_four_pow {n j a m : ℕ} (hn : n = 2 ^ a * m) (hm : Odd m) (ha : 1 ≤ a)
    (hj : 2 < j) (hjn : j ≤ n / 2) (hbad : ¬ StrictGood n 2 j) : 4 * (n - 1) ≤ 4 ^ a := by
  have h2n : 2 ∣ n := by rw [hn]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) m
  have h := four_mul_le_sq_of_not_strictGood (S := 2 ^ a) (R := m) (S' := 1) (R' := n - 1)
    le_rfl hj hjn hbad hn ?_ (by simp) ?_
  · calc 4 * (n - 1) ≤ (2 ^ a) ^ 2 := h
      _ = 4 ^ a := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  · intro p hp hpm
    have h2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 hpm)
    have := hp.two_le
    omega
  · intro p hp hpn
    have h2 : p ≠ 2 := by
      rintro rfl
      omega
    have := hp.two_le
    omega

/-- For `i = 2` the strong form holds whenever `n` is not a multiple of `16`. -/
theorem strictGood_two_of_not_sixteen_dvd {n j : ℕ} (hn : ¬ 16 ∣ n) (hj : 2 < j)
    (hjn : j ≤ n / 2) : StrictGood n 2 j := by
  by_contra hbad
  obtain ⟨a, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · -- `n` is odd, so it has no prime factor `≤ 2`
    rw [pow_zero, one_mul] at hnm
    subst hnm
    have h2 : ¬ 2 ∣ n := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
    have hmf : 2 < n.minFac := by
      have h1 := (Nat.minFac_prime (n := n) (by omega)).two_le
      have h3 : n.minFac ≠ 2 := fun h => h2 (h ▸ Nat.minFac_dvd n)
      omega
    exact hbad (strictGood_of_lt_minFac (by norm_num) hj (by omega) hmf)
  · have hbound := four_mul_pred_le_four_pow hnm hm ha hj hjn hbad
    have ha3 : a ≤ 3 := by
      by_contra h4
      push Not at h4
      exact hn (hnm ▸ Dvd.dvd.mul_right (pow_dvd_pow 2 h4 : 2 ^ 4 ∣ 2 ^ a) m)
    interval_cases a
    · omega
    · omega
    · -- `a = 3`: then `n = 8`
      have hn8 : n = 8 := by
        obtain ⟨k, rfl⟩ := hm
        omega
      subst hn8
      have hj34 : j = 3 ∨ j = 4 := by omega
      rcases hj34 with rfl | rfl
      · exact hbad ⟨7, by norm_num, by norm_num, by decide⟩
      · exact hbad ⟨7, by norm_num, by norm_num, by decide⟩

/-! ### `i = 3` -/

/-- If `9` divides one of `n`, `n - 1`, `n - 2` then `3` divides `C(n, 3)`. -/
theorem three_dvd_choose_three {n r : ℕ} (hr : r < 3) (h : 9 ∣ n - r) : 3 ∣ n.choose 3 := by
  have h1 : 9 ∣ n.descFactorial 3 := h.trans (sub_dvd_descFactorial hr)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : (3 : ℕ)! = 6 := rfl
  rw [h2] at h1
  omega

/-- In a counterexample `(n, 3, j)`: if `9 ∣ n - r` with `r < 3`, then every power of `3` dividing
`n - r` divides one of `j, …, j - r`. -/
theorem exists_three_pow_dvd_sub {n j r e : ℕ} (hj : 3 < j) (hbad : ¬ Good n 3 j) (hr : r < 3)
    (h9 : 9 ∣ n - r) (he : 3 ^ e ∣ n - r) : ∃ s ≤ r, 3 ^ e ∣ j - s := by
  have h3 : 3 ∣ n.choose 3 := three_dvd_choose_three hr h9
  have h3j : ¬ 3 ∣ n.choose j := fun h => hbad ⟨3, Nat.prime_three, le_rfl, Nat.dvd_gcd h3 h⟩
  exact exists_pow_dvd_sub Nat.prime_three hr (by omega) he h3j

/-- A prime factor of a number coprime to `6` exceeds `3`. -/
theorem three_lt_of_prime_dvd {R p : ℕ} (h2 : ¬ 2 ∣ R) (h3 : ¬ 3 ∣ R) (hp : p.Prime)
    (hpR : p ∣ R) : 3 < p := by
  have hp2 : p ≠ 2 := by rintro rfl; exact h2 hpR
  have hp3 : p ≠ 3 := by rintro rfl; exact h3 hpR
  have := hp.two_le
  omega

/-- If the strong form fails for the central triple `(2 * j, 3, j)`, then `2 * j = 3 ^ d + 1`. -/
theorem eq_three_pow_add_one_of_central {j : ℕ} (hj : 3 < j)
    (hbad : ¬ StrictGood (2 * j) 3 j) : ∃ d, 2 * j = 3 ^ d + 1 := by
  have hall : ∀ {q : ℕ}, q.Prime → q ∣ 2 * j - 1 → q = 3 := by
    intro q hq hqd
    have hle : q ≤ 3 := prime_le_of_central hj rfl hbad (r := 1) odd_one (by norm_num) hq hqd
    have h2 : q ≠ 2 := by
      rintro rfl
      omega
    have := hq.two_le
    omega
  refine ⟨(2 * j - 1).primeFactorsList.length, ?_⟩
  have := Nat.eq_prime_pow_of_unique_prime_dvd (n := 2 * j - 1) (p := 3) (by omega) hall
  omega

/-- Erdős Problem 699 holds for `i = 3` and the central coefficient `C(2 * j, j)`. -/
theorem good_three_central {j : ℕ} (hj : 3 < j) : Good (2 * j) 3 j := by
  by_contra hbad
  have hns : ¬ StrictGood (2 * j) 3 j := fun h => hbad h.good
  obtain ⟨d, hd⟩ := eq_three_pow_add_one_of_central hj hns
  have hd2 : 2 ≤ d := by
    by_contra hlt
    push Not at hlt
    interval_cases d <;> omega
  have hn1 : 2 * j - 1 = 3 ^ d := by omega
  have h9 : 9 ∣ 2 * j - 1 := by
    rw [hn1]
    exact (pow_dvd_pow 3 hd2 : 3 ^ 2 ∣ 3 ^ d)
  obtain ⟨s, hs, hdvd⟩ := exists_three_pow_dvd_sub hj hbad (r := 1) (by norm_num) h9
    (by rw [hn1])
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Erdős Problem 699 holds for `i = 3` and odd `n`. -/
theorem good_three_of_odd {n j : ℕ} (hn : Odd n) (hj : 3 < j) (hjn : j ≤ n / 2) :
    Good n 3 j := by
  by_contra hbad
  have hns : ¬ StrictGood n 3 j := fun h => hbad h.good
  have hn2 : ¬ 2 ∣ n := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  obtain ⟨b, R, h3R, hnR⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := n) (by omega) 3 (by norm_num)
  have h2R : ¬ 2 ∣ R := fun h => hn2 (hnR ▸ h.mul_left _)
  have hRj : R ∣ j := dvd_of_not_strictGood (by norm_num) hj hns (Dvd.intro_left _ hnR.symm)
    fun p hp hpR => three_lt_of_prime_dvd h2R h3R hp hpR
  -- the exponent of `3` must be `1`
  have hb : b = 1 := by
    by_contra hb1
    have h3bj : 3 ^ b ∣ j := by
      rcases Nat.lt_or_ge b 1 with hb0 | hb2
      · have hb0' : b = 0 := by omega
        subst hb0'
        simp
      · have hb2' : 2 ≤ b := by omega
        have h9 : 9 ∣ n - 0 := by
          rw [Nat.sub_zero, hnR]
          exact Dvd.dvd.mul_right (pow_dvd_pow 3 hb2' : 3 ^ 2 ∣ 3 ^ b) R
        obtain ⟨s, hs, hdvd⟩ := exists_three_pow_dvd_sub hj hbad (r := 0) (by norm_num) h9
          (by rw [Nat.sub_zero, hnR]; exact Dvd.intro _ rfl)
        obtain rfl : s = 0 := by omega
        simpa using hdvd
    have hcop : Nat.Coprime (3 ^ b) R :=
      Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3R)
    have hnj : n ∣ j := hnR ▸ hcop.mul_dvd_of_dvd_of_dvd h3bj hRj
    have := Nat.le_of_dvd (by omega) hnj
    omega
  subst hb
  rw [pow_one] at hnR
  -- so `n = 3 * R`, and `R ∣ j ≤ n / 2` forces `j = R`
  have hjR : j = R := by
    obtain ⟨t, ht⟩ := hRj
    have h2 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have h3 : t < 2 := by
      by_contra h
      push Not at h
      have h4 : 2 * (R * t) ≤ 3 * R := by omega
      have h5 : 0 < R := Nat.pos_of_ne_zero (by rintro rfl; omega)
      nlinarith
    have h6 : t = 1 := by omega
    rw [ht, h6, mul_one]
  subst hjR
  -- a prime factor `q` of `n - 2 = 3 * j - 2` exceeds `3` and so divides `j`, `j - 1` or `j - 2`
  have hq : (n - 2).minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : (n - 2).minFac ∣ n - 2 := Nat.minFac_dvd _
  generalize (n - 2).minFac = q at hq hqd
  have h3q : 3 < q := by
    refine three_lt_of_prime_dvd (R := n - 2) ?_ ?_ hq hqd <;> omega
  obtain ⟨s, hs, hdvd⟩ := exists_pow_dvd_sub_of_not_strictGood hj hns hq h3q (r := 2)
    (by norm_num) (e := 1) (by simpa using hqd)
  rw [pow_one] at hdvd
  have h3 : q ∣ 3 * (j - s) := hdvd.mul_left 3
  interval_cases s
  · have h5 := Nat.dvd_sub h3 hqd
    have h6 : 3 * (j - 0) - (n - 2) = 2 := by omega
    rw [h6] at h5
    have := Nat.le_of_dvd (by norm_num) h5
    omega
  · have h5 := Nat.dvd_sub hqd h3
    have h6 : n - 2 - 3 * (j - 1) = 1 := by omega
    rw [h6] at h5
    have := Nat.le_of_dvd (by norm_num) h5
    omega
  · have h5 := Nat.dvd_sub hqd h3
    have h6 : n - 2 - 3 * (j - 2) = 4 := by omega
    rw [h6] at h5
    have h7 := Nat.le_of_dvd (by norm_num) h5
    have h8 : q = 4 := by omega
    rw [h8] at hq
    exact absurd hq (by norm_num)

/-- Erdős Problem 699 holds for `i = 3` and `n ≡ 2 (mod 4)`. -/
theorem good_three_of_mod_four_eq_two {n j : ℕ} (hn : n % 4 = 2) (hj : 3 < j)
    (hjn : j ≤ n / 2) : Good n 3 j := by
  by_contra hbad
  have hns : ¬ StrictGood n 3 j := fun h => hbad h.good
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have hm2 : ¬ 2 ∣ m := by omega
  obtain ⟨b, R, h3R, hmR⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := m) (by omega) 3 (by norm_num)
  have h2R : ¬ 2 ∣ R := fun h => hm2 (hmR ▸ h.mul_left _)
  have hrough : ∀ p, p.Prime → p ∣ R → 3 < p := fun p hp hpR =>
    three_lt_of_prime_dvd h2R h3R hp hpR
  have hRn : R ∣ n := by
    rw [hm, hmR]
    exact Dvd.dvd.mul_left (Dvd.intro_left _ rfl) 2
  have hRj : R ∣ j := dvd_of_not_strictGood (by norm_num) hj hns hRn hrough
  -- the central case `j = m` is already settled, so `m` cannot divide `j`
  have hmj : ¬ m ∣ j := by
    rintro ⟨t, rfl⟩
    have h2 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; omega)
    have h3 : t < 2 := by
      by_contra h
      push Not at h
      have h4 : 2 * (m * t) ≤ 2 * m := by omega
      have h5 : 0 < m := by omega
      nlinarith
    have h6 : t = 1 := by omega
    subst h6
    rw [mul_one] at hbad hj
    exact hbad (hm ▸ good_three_central hj)
  rcases Nat.lt_trichotomy b 1 with hb0 | hb1 | hb2
  · -- `3 ∤ n`: then `m = R` divides `j`
    have hb0' : b = 0 := by omega
    subst hb0'
    rw [pow_zero, one_mul] at hmR
    exact hmj (hmR ▸ hRj)
  · -- `3 ∥ n`: then `n = 6 * R` and `n - 1` is coprime to `6`, so `4 * (n - 1) ≤ 36`
    subst hb1
    rw [pow_one] at hmR
    have hn6 : n = 6 * R := by rw [hm, hmR]; ring
    have hbound := four_mul_le_sq_of_not_strictGood (S := 6) (R := R) (S' := 1) (R' := n - 1)
      (by norm_num) hj hjn hns hn6 hrough (by simp) (fun p hp hpn => by
        refine three_lt_of_prime_dvd (R := n - 1) ?_ ?_ hp hpn <;> omega)
    omega
  · -- `9 ∣ n`: then `3 ^ b ∣ j`, so `m = 3 ^ b * R` divides `j`
    have hb2' : 2 ≤ b := by omega
    have h9 : 9 ∣ n - 0 := by
      rw [Nat.sub_zero, hm, hmR]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (pow_dvd_pow 3 hb2' : 3 ^ 2 ∣ 3 ^ b) R) 2
    obtain ⟨s, hs, hdvd⟩ := exists_three_pow_dvd_sub hj hbad (r := 0) (by norm_num) h9
      (by rw [Nat.sub_zero, hm, hmR]; exact Dvd.dvd.mul_left (Dvd.intro _ rfl) 2)
    obtain rfl : s = 0 := by omega
    have h3bj : 3 ^ b ∣ j := by simpa using hdvd
    have hcop : Nat.Coprime (3 ^ b) R :=
      Nat.Coprime.pow_left b ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3R)
    exact hmj (hmR ▸ hcop.mul_dvd_of_dvd_of_dvd h3bj hRj)

/-- **Erdős Problem 699 for `i = 3`, `4 ∤ n`.** If `n` is not a multiple of `4` then for every
`3 < j ≤ n / 2` some prime `p ≥ 3` divides both `C(n, 3)` and `C(n, j)`. -/
theorem good_three_of_not_four_dvd {n j : ℕ} (hn : ¬ 4 ∣ n) (hj : 3 < j) (hjn : j ≤ n / 2) :
    Good n 3 j := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨k, hk⟩ := he
    exact good_three_of_mod_four_eq_two (by omega) hj hjn
  · exact good_three_of_odd ho hj hjn

/-! ### `i = 4`, central case -/

/-- For `i = 4` the strong form holds for the central coefficient `C(2 * j, j)`: the numbers
`2 * j - 1` and `2 * j - 3` cannot both be powers of `3`. -/
theorem strictGood_four_central {j : ℕ} (hj : 4 < j) : StrictGood (2 * j) 4 j := by
  by_contra hbad
  have h3 : ∀ r, Odd r → r < 4 → 3 ∣ 2 * j - r := by
    intro r hr hr4
    have hq : (2 * j - r).minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : (2 * j - r).minFac ∣ 2 * j - r := Nat.minFac_dvd _
    generalize (2 * j - r).minFac = q at hq hqd
    have hle : q ≤ 4 := prime_le_of_central hj rfl hbad hr hr4 hq hqd
    have h2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨m, hm⟩ := hr
      omega
    have h4 : q ≠ 4 := by
      rintro rfl
      exact absurd hq (by norm_num)
    have := hq.two_le
    have hq3 : q = 3 := by omega
    exact hq3 ▸ hqd
  have h1 := h3 1 odd_one (by norm_num)
  have h2 := h3 3 ⟨1, rfl⟩ (by norm_num)
  omega

/-! ### The results in the form of the original statement

The statement of Erdős Problem 699 in `google-deepmind/formal-conjectures` is

`∀ n i j, 1 ≤ i → i < j → j ≤ n / 2 → ∃ p, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)`.

The following are the special cases of exactly this statement proved in this file. -/

/-- Erdős Problem 699 for `i ≤ 2` (Erdős–Szekeres). -/
theorem erdos_699_of_le_two (n i j : ℕ) (hi : 1 ≤ i) (hi2 : i ≤ 2) (hij : i < j)
    (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  good_of_le_two hi hi2 hij hj

/-- Erdős Problem 699 for `i = 3` and `n` not a multiple of `4`. -/
theorem erdos_699_three_of_not_four_dvd (n j : ℕ) (hn : ¬ 4 ∣ n) (hij : 3 < j)
    (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 3) (Nat.choose n j) :=
  good_three_of_not_four_dvd hn hij hj

/-- Erdős Problem 699 for `i = 3` and the central coefficient, `n = 2 * j`. -/
theorem erdos_699_three_central (j : ℕ) (hij : 3 < j) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (Nat.choose (2 * j) 3) (Nat.choose (2 * j) j) :=
  good_three_central hij

/-- Erdős Problem 699 for `i = 4` and the central coefficient, `n = 2 * j`. -/
theorem erdos_699_four_central (j : ℕ) (hij : 4 < j) :
    ∃ p : ℕ, p.Prime ∧ 4 ≤ p ∧ p ∣ Nat.gcd (Nat.choose (2 * j) 4) (Nat.choose (2 * j) j) :=
  (strictGood_four_central hij).good

/-- Erdős Problem 699, in its strong form `p > i`, whenever `n` has no prime factor `≤ i`. -/
theorem erdos_699_of_lt_minFac (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n / 2)
    (h : i < n.minFac) :
    ∃ p : ℕ, p.Prime ∧ i < p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  strictGood_of_lt_minFac hi hij (by omega) h

end Erdos699
