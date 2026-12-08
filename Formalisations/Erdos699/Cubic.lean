/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Formalisations.Erdos699.SmallCases
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Erdős Problem 699 for `i = 3`: a counterexample needs a huge power of two

This file sharpens the results of `Formalisations.Erdos699.SmallCases` for `i = 3`.
The problem is still **open** for `i = 3`; what is proved here is that a counterexample
`(n, 3, j)` can only exist when `n` is divisible by a very large power of two.

## Main results

* `Erdos699.ten_mul_le_cube_of_not_strictGood`: suppose the strong form fails for `(n, i, j)` with
  `i ≥ 3` and `j < n / 2`. Write `n = S * R₀` and let `R₁ ∣ n - 1`, `R₂ ∣ n - 2`, where `R₀`, `R₁`,
  `R₂` only have prime factors `> i`. Then `10 * (R₁ * R₂) ≤ S ^ 3`.
* `Erdos699.five_mul_le_of_not_good_three`: if `(n, 3, j)` is a counterexample to Erdős Problem
  699 and `n = 2 ^ a * m` with `m` odd, then `5 * (n - 1) * (n - 2) ≤ 27 * 8 ^ a`. In words: the
  power of two dividing `n` is at least about `0.57 * n ^ (2 / 3)`.
* `Erdos699.good_three_of_lt`: so Erdős Problem 699 holds for `(n, 3, j)` whenever
  `27 * 8 ^ a < 5 * (n - 1) * (n - 2)`.
* `Erdos699.good_three_of_not_sixteen_dvd`: in particular it holds for `i = 3` whenever `n` is not
  a multiple of `16`.

## Idea of the proof

Let `R₀` be the part of `n` made of usable primes. The structure lemma gives `R₀ ∣ j`, so
`j = R₀ * u` and `n - j = R₀ * v` with `u + v = S`. Each usable prime power dividing `n - 1`
divides `u` or `v`, and each one dividing `n - 2` divides `u`, `v` or `v - u`. Hence
`R₁ * R₂ ≤ u * v * (v - u)`, and `10 * u * v * (v - u) ≤ (u + v) ^ 3` for all `0 ≤ u ≤ v`.
-/

namespace Erdos699

open Nat

/-! ### An elementary inequality -/

/-- For `u, d ≥ 0`: `10 * u * (u + d) * d ≤ (2 * u + d) ^ 3`. With `v = u + d` this reads
`10 * u * v * (v - u) ≤ (u + v) ^ 3`. -/
theorem ten_mul_le_cube (u d : ℕ) : 10 * (u * (u + d) * d) ≤ (2 * u + d) ^ 3 := by
  have key : ∀ x y : ℤ, 0 ≤ x → 0 ≤ y → 10 * (x * (x + y) * y) ≤ (2 * x + y) ^ 3 := by
    intro x y hx hy
    rcases le_total y (4 * x) with h | h
    · nlinarith [mul_nonneg hy (sq_nonneg (y - 2 * x)),
        mul_nonneg (sq_nonneg x) (sub_nonneg.2 h)]
    · nlinarith [mul_nonneg (sq_nonneg y) (sub_nonneg.2 h), mul_nonneg (sq_nonneg x) hy,
        pow_nonneg hx 3]
  exact_mod_cast key u d (Int.natCast_nonneg u) (Int.natCast_nonneg d)

/-! ### The cubic bound in abstract form -/

/-- **Abstract cubic bound.** Let `2 < j < n / 2` and `n = S * R₀` with `R₀ ∣ j`. Let `R₁ ∣ n - 1`
and `R₂ ∣ n - 2` with `R₂` odd, such that every prime power dividing `R₁` divides `j` or `j - 1`,
and every prime power dividing `R₂` divides `j`, `j - 1` or `j - 2`.
Then `10 * (R₁ * R₂) ≤ S ^ 3`. -/
theorem ten_mul_le_cube_of_forall {n j S R₀ R₁ R₂ : ℕ} (hj : 2 < j) (hjn : 2 * j < n)
    (hn : n = S * R₀) (h1 : R₁ ∣ n - 1) (h2 : R₂ ∣ n - 2) (hodd : ¬ 2 ∣ R₂) (H₀ : R₀ ∣ j)
    (H₁ : ∀ p e, p.Prime → p ^ e ∣ R₁ → p ^ e ∣ j ∨ p ^ e ∣ j - 1)
    (H₂ : ∀ p e, p.Prime → p ^ e ∣ R₂ → p ^ e ∣ j ∨ p ^ e ∣ j - 1 ∨ p ^ e ∣ j - 2) :
    10 * (R₁ * R₂) ≤ S ^ 3 := by
  have hR₀ : 0 < R₀ := Nat.pos_of_ne_zero (by rintro rfl; simp at hn; omega)
  obtain ⟨u, rfl⟩ := H₀
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  have huS : 2 * u < S := by
    by_contra hle
    push Not at hle
    have h3 : S * R₀ ≤ 2 * u * R₀ := Nat.mul_le_mul_right _ hle
    have h4 : 2 * u * R₀ = 2 * (R₀ * u) := by ring
    omega
  obtain ⟨d, rfl⟩ : ∃ d, S = 2 * u + d := ⟨S - 2 * u, by omega⟩
  have hd0 : 0 < d := by omega
  have hj1 : 1 ≤ R₀ * u := Nat.mul_pos hR₀ hu0
  have e1 : n = R₀ * u + R₀ * (u + d) := by rw [hn]; ring
  have e2 : n = 2 * (R₀ * u) + R₀ * d := by rw [hn]; ring
  have hR₀n : R₀ ∣ n := Dvd.intro_left _ hn.symm
  -- every prime power dividing `R₁` divides `u` or `u + d`
  have key₁ : R₁ ∣ u * (u + d) * d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hpn1 : p ^ k ∣ n - 1 := hpk.trans h1
    have hpnotR : ¬ p ∣ R₀ := by
      intro hpR
      have h3 : p ∣ n := hpR.trans hR₀n
      have h4 : p ∣ n - 1 := (dvd_pow_self p hk.ne').trans hpn1
      have h5 : p ∣ n - (n - 1) := Nat.dvd_sub h3 h4
      have h6 : n - (n - 1) = 1 := by omega
      rw [h6] at h5
      exact hp.one_lt.ne' (Nat.dvd_one.1 h5)
    have hcop : Nat.Coprime (p ^ k) R₀ :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpnotR)
    rcases H₁ p k hp hpk with hd | hd
    · exact ((hcop.dvd_of_dvd_mul_left hd).mul_right _).mul_right _
    · have h5 : p ^ k ∣ (n - 1) - (R₀ * u - 1) := Nat.dvd_sub hpn1 hd
      have h6 : (n - 1) - (R₀ * u - 1) = R₀ * (u + d) := by omega
      rw [h6] at h5
      exact ((hcop.dvd_of_dvd_mul_left h5).mul_left _).mul_right _
  -- every prime power dividing `R₂` divides `u`, `u + d` or `d`
  have key₂ : R₂ ∣ u * (u + d) * d := by
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hpR₂ : p ∣ R₂ := (dvd_pow_self p hk.ne').trans hpk
    have hpn2 : p ^ k ∣ n - 2 := hpk.trans h2
    have hpnotR : ¬ p ∣ R₀ := by
      intro hpR
      have h3 : p ∣ n := hpR.trans hR₀n
      have h4 : p ∣ n - 2 := (dvd_pow_self p hk.ne').trans hpn2
      have h5 : p ∣ n - (n - 2) := Nat.dvd_sub h3 h4
      have h6 : n - (n - 2) = 2 := by omega
      rw [h6] at h5
      have h7 := Nat.le_of_dvd (by norm_num) h5
      have h8 := hp.two_le
      obtain rfl : p = 2 := by omega
      exact hodd hpR₂
    have hcop : Nat.Coprime (p ^ k) R₀ :=
      Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpnotR)
    rcases H₂ p k hp hpk with hd | hd | hd
    · exact ((hcop.dvd_of_dvd_mul_left hd).mul_right _).mul_right _
    · have h5 : p ^ k ∣ (n - 2) - 2 * (R₀ * u - 1) := Nat.dvd_sub hpn2 (hd.mul_left 2)
      have h6 : (n - 2) - 2 * (R₀ * u - 1) = R₀ * d := by omega
      rw [h6] at h5
      exact (hcop.dvd_of_dvd_mul_left h5).mul_left _
    · have h5 : p ^ k ∣ (n - 2) - (R₀ * u - 2) := Nat.dvd_sub hpn2 hd
      have h6 : (n - 2) - (R₀ * u - 2) = R₀ * (u + d) := by omega
      rw [h6] at h5
      exact ((hcop.dvd_of_dvd_mul_left h5).mul_left _).mul_right _
  have hcons : Nat.Coprime (n - 1) (n - 2) := by
    have h3 : Nat.gcd (n - 1) (n - 2) ∣ (n - 1) - (n - 2) :=
      Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h4 : (n - 1) - (n - 2) = 1 := by omega
    rw [h4] at h3
    exact Nat.dvd_one.1 h3
  have hcop12 : Nat.Coprime R₁ R₂ :=
    Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right h2 hcons)
  have hdvd : R₁ * R₂ ∣ u * (u + d) * d := hcop12.mul_dvd_of_dvd_of_dvd key₁ key₂
  have hpos : 0 < u * (u + d) * d := by positivity
  have hle : R₁ * R₂ ≤ u * (u + d) * d := Nat.le_of_dvd hpos hdvd
  calc 10 * (R₁ * R₂) ≤ 10 * (u * (u + d) * d) := Nat.mul_le_mul_left _ hle
    _ ≤ (2 * u + d) ^ 3 := ten_mul_le_cube u d

/-! ### The strong form, any `i ≥ 3` -/

/-- **Cubic smooth-part inequality.** Suppose `i ≥ 3` and no prime `p > i` divides both `C(n, i)`
and `C(n, j)`, where `i < j < n / 2`. Write `n = S * R₀` and let `R₁ ∣ n - 1`, `R₂ ∣ n - 2`, where
all prime factors of `R₀`, `R₁`, `R₂` exceed `i`. Then `10 * (R₁ * R₂) ≤ S ^ 3`. -/
theorem ten_mul_le_cube_of_not_strictGood {n i j S R₀ R₁ R₂ : ℕ} (hi : 3 ≤ i) (hij : i < j)
    (hjn : 2 * j < n) (hbad : ¬ StrictGood n i j) (hn : n = S * R₀)
    (hR₀ : ∀ p, p.Prime → p ∣ R₀ → i < p)
    (h1 : R₁ ∣ n - 1) (hR₁ : ∀ p, p.Prime → p ∣ R₁ → i < p)
    (h2 : R₂ ∣ n - 2) (hR₂ : ∀ p, p.Prime → p ∣ R₂ → i < p) :
    10 * (R₁ * R₂) ≤ S ^ 3 := by
  refine ten_mul_le_cube_of_forall (by omega) hjn hn h1 h2 ?_ ?_ ?_ ?_
  · intro h
    have := hR₂ 2 Nat.prime_two h
    omega
  · exact dvd_of_not_strictGood (by omega) hij hbad (Dvd.intro_left S hn.symm) hR₀
  · intro p e hp hpe
    rcases Nat.eq_zero_or_pos e with rfl | he
    · left; simp
    have hip : i < p := hR₁ p hp ((dvd_pow_self p he.ne').trans hpe)
    obtain ⟨s, hs, hdvd⟩ := exists_pow_dvd_sub_of_not_strictGood hij hbad hp hip (r := 1)
      (by omega) (hpe.trans h1)
    interval_cases s
    · left; simpa using hdvd
    · right; exact hdvd
  · intro p e hp hpe
    rcases Nat.eq_zero_or_pos e with rfl | he
    · left; simp
    have hip : i < p := hR₂ p hp ((dvd_pow_self p he.ne').trans hpe)
    obtain ⟨s, hs, hdvd⟩ := exists_pow_dvd_sub_of_not_strictGood hij hbad hp hip (r := 2)
      (by omega) (hpe.trans h2)
    interval_cases s
    · left; simpa using hdvd
    · right; left; exact hdvd
    · right; right; exact hdvd

/-- The same inequality in terms of `n`: if `n - 1 = S₁ * R₁` and `n - 2 = S₂ * R₂` then
`10 * (n - 1) * (n - 2) ≤ S ^ 3 * S₁ * S₂`. So `n`, `n - 1` and `n - 2` together are built
mostly from primes `≤ i`. -/
theorem ten_mul_pred_le_of_not_strictGood {n i j S R₀ S₁ R₁ S₂ R₂ : ℕ} (hi : 3 ≤ i) (hij : i < j)
    (hjn : 2 * j < n) (hbad : ¬ StrictGood n i j) (hn : n = S * R₀)
    (hR₀ : ∀ p, p.Prime → p ∣ R₀ → i < p)
    (hn1 : n - 1 = S₁ * R₁) (hR₁ : ∀ p, p.Prime → p ∣ R₁ → i < p)
    (hn2 : n - 2 = S₂ * R₂) (hR₂ : ∀ p, p.Prime → p ∣ R₂ → i < p) :
    10 * ((n - 1) * (n - 2)) ≤ S ^ 3 * (S₁ * S₂) := by
  have h := ten_mul_le_cube_of_not_strictGood hi hij hjn hbad hn hR₀
    (Dvd.intro_left S₁ hn1.symm) hR₁ (Dvd.intro_left S₂ hn2.symm) hR₂
  calc 10 * ((n - 1) * (n - 2)) = 10 * (R₁ * R₂) * (S₁ * S₂) := by rw [hn1, hn2]; ring
    _ ≤ S ^ 3 * (S₁ * S₂) := Nat.mul_le_mul_right _ h

/-! ### `i = 3`, where the prime `3` may also be used -/

/-- In a counterexample `(n, 3, j)`: let `R` be an odd divisor of `n - r` (`r < 3`) such that
`3 ∣ R` only if `9 ∣ n - r`. Then every prime power dividing `R` divides one of `j, …, j - r`. -/
theorem exists_pow_dvd_sub_of_not_good_three {n j r R : ℕ} (hj : 3 < j) (hbad : ¬ Good n 3 j)
    (hr : r < 3) (hR : R ∣ n - r) (h2 : ¬ 2 ∣ R) (h3 : 3 ∣ R → 9 ∣ n - r) {p e : ℕ}
    (hp : p.Prime) (hpe : p ^ e ∣ R) : ∃ s ≤ r, p ^ e ∣ j - s := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · exact ⟨0, Nat.zero_le _, by simp⟩
  have hpR : p ∣ R := (dvd_pow_self p he.ne').trans hpe
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact h2 hpR
  by_cases hp3 : p = 3
  · subst hp3
    exact exists_three_pow_dvd_sub hj hbad hr (h3 hpR) (hpe.trans hR)
  · have h3p : 3 < p := by
      have := hp.two_le
      omega
    exact exists_pow_dvd_sub_of_not_strictGood hj (fun h => hbad h.good) hp h3p hr
      (hpe.trans hR)

/-- **Cubic bound for a counterexample with `i = 3`.** Let `(n, 3, j)` be a counterexample to
Erdős Problem 699 with `j < n / 2`. Write `n = S * R₀` and let `R₁ ∣ n - 1`, `R₂ ∣ n - 2`, where
`R₀`, `R₁`, `R₂` are odd and each is divisible by `3` only if `9` divides the corresponding one of
`n`, `n - 1`, `n - 2`. Then `10 * (R₁ * R₂) ≤ S ^ 3`. -/
theorem ten_mul_le_cube_of_not_good_three {n j S R₀ R₁ R₂ : ℕ} (hj : 3 < j) (hjn : 2 * j < n)
    (hbad : ¬ Good n 3 j) (hn : n = S * R₀) (h1 : R₁ ∣ n - 1) (h2 : R₂ ∣ n - 2)
    (hR₀ : ¬ 2 ∣ R₀) (hR₁ : ¬ 2 ∣ R₁) (hR₂ : ¬ 2 ∣ R₂)
    (h₀ : 3 ∣ R₀ → 9 ∣ n) (h₁ : 3 ∣ R₁ → 9 ∣ n - 1) (h₂ : 3 ∣ R₂ → 9 ∣ n - 2) :
    10 * (R₁ * R₂) ≤ S ^ 3 := by
  refine ten_mul_le_cube_of_forall (by omega) hjn hn h1 h2 hR₂ ?_ ?_ ?_
  · rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p k hp hpk
    obtain ⟨s, hs, hdvd⟩ := exists_pow_dvd_sub_of_not_good_three hj hbad (r := 0) (by norm_num)
      (by simpa using Dvd.intro_left S hn.symm) hR₀ (by simpa using h₀) hp hpk
    obtain rfl : s = 0 := by omega
    simpa using hdvd
  · intro p e hp hpe
    obtain ⟨s, hs, hdvd⟩ := exists_pow_dvd_sub_of_not_good_three hj hbad (r := 1) (by norm_num)
      h1 hR₁ h₁ hp hpe
    interval_cases s
    · left; simpa using hdvd
    · right; exact hdvd
  · intro p e hp hpe
    obtain ⟨s, hs, hdvd⟩ := exists_pow_dvd_sub_of_not_good_three hj hbad (r := 2) (by norm_num)
      h2 hR₂ h₂ hp hpe
    interval_cases s
    · left; simpa using hdvd
    · right; left; exact hdvd
    · right; right; exact hdvd

/-- Remove a single factor `3` if there is exactly one: every `N` can be written as `c * R` with
`c = 1` or `c = 3`, such that `3 ∣ R` only if `9 ∣ N`. -/
theorem exists_strip_three (N : ℕ) : ∃ c R, N = c * R ∧ (c = 1 ∨ c = 3) ∧ (3 ∣ R → 9 ∣ N) := by
  by_cases h3 : 3 ∣ N
  · by_cases h9 : 9 ∣ N
    · exact ⟨1, N, by simp, Or.inl rfl, fun _ => h9⟩
    · obtain ⟨R, rfl⟩ := h3
      refine ⟨3, R, rfl, Or.inr rfl, fun hR => ?_⟩
      obtain ⟨k, rfl⟩ := hR
      exact ⟨k, by ring⟩
  · exact ⟨1, N, by simp, Or.inl rfl, fun h => absurd h h3⟩

/-- **A counterexample with `i = 3` needs a huge power of two.** If `(n, 3, j)` is a
counterexample to Erdős Problem 699 and `n = 2 ^ a * m` with `m` odd and `a ≥ 2`, then
`5 * (n - 1) * (n - 2) ≤ 27 * 8 ^ a`. -/
theorem five_mul_le_of_not_good_three {n j a m : ℕ} (hn : n = 2 ^ a * m) (hm : Odd m)
    (ha : 2 ≤ a) (hj : 3 < j) (hjn : j ≤ n / 2) (hbad : ¬ Good n 3 j) :
    5 * ((n - 1) * (n - 2)) ≤ 27 * 8 ^ a := by
  have h4n : 4 ∣ n := by
    rw [hn]
    exact Dvd.dvd.mul_right (pow_dvd_pow 2 ha : 2 ^ 2 ∣ 2 ^ a) m
  -- the central case `n = 2 * j` is already settled
  have hjn2 : 2 * j < n := by
    by_contra h
    have h2 : n = 2 * j := by omega
    exact hbad (h2 ▸ good_three_central hj)
  have hm2 : ¬ 2 ∣ m := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  obtain ⟨c₀, R₀, hm0, hc₀, h₀⟩ := exists_strip_three m
  obtain ⟨c₁, R₁, hn1, hc₁, h₁⟩ := exists_strip_three (n - 1)
  obtain ⟨k, hk⟩ : ∃ k, n - 2 = 2 * k := ⟨(n - 2) / 2, by omega⟩
  obtain ⟨c₂, R₂, hk2, hc₂, h₂⟩ := exists_strip_three k
  have hR₀2 : ¬ 2 ∣ R₀ := fun h => hm2 (hm0 ▸ h.mul_left _)
  have hR₁2 : ¬ 2 ∣ R₁ := fun h => by
    have h5 : 2 ∣ n - 1 := hn1 ▸ h.mul_left _
    omega
  have hk2' : ¬ 2 ∣ k := by omega
  have hR₂2 : ¬ 2 ∣ R₂ := fun h => hk2' (hk2 ▸ h.mul_left _)
  have hnS : n = (2 ^ a * c₀) * R₀ := by rw [hn, hm0]; ring
  have hmn : m ∣ n := Dvd.intro_left _ hn.symm
  have hR₂n : R₂ ∣ n - 2 := by
    rw [hk, hk2]
    exact Dvd.intro_left (2 * c₂) (by ring)
  have key := ten_mul_le_cube_of_not_good_three hj hjn2 hbad hnS (R₁ := R₁) (R₂ := R₂)
    (Dvd.intro_left _ hn1.symm) hR₂n hR₀2 hR₁2 hR₂2 (fun h => (h₀ h).trans hmn) h₁
    (fun h => by
      have h9 : 9 ∣ k := h₂ h
      rw [hk]
      exact h9.mul_left 2)
  have e1 : (n - 1) * (n - 2) = 2 * c₁ * c₂ * (R₁ * R₂) := by rw [hn1, hk, hk2]; ring
  have h8 : (2 ^ a * c₀) ^ 3 = c₀ ^ 3 * 8 ^ a := by
    rw [mul_pow, ← pow_mul, mul_comm a 3, pow_mul]
    norm_num
    ring
  -- at most one of `n`, `n - 1`, `n - 2` is divisible by `3`
  have hc : c₁ * c₂ * c₀ ^ 3 ≤ 27 := by
    have hc₀n : c₀ = 3 → 3 ∣ n := fun h => by
      have h3m : 3 ∣ m := by rw [hm0, h]; exact Dvd.intro _ rfl
      exact h3m.trans hmn
    have hc₁n : c₁ = 3 → 3 ∣ n - 1 := fun h => by rw [hn1, h]; exact Dvd.intro _ rfl
    have hc₂n : c₂ = 3 → 3 ∣ k := fun h => by rw [hk2, h]; exact Dvd.intro _ rfl
    rcases hc₀ with rfl | rfl <;> rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have := hc₀n rfl
      have := hc₂n rfl
      omega
    · have := hc₀n rfl
      have := hc₁n rfl
      omega
    · have := hc₀n rfl
      have := hc₁n rfl
      omega
  calc 5 * ((n - 1) * (n - 2)) = c₁ * c₂ * (10 * (R₁ * R₂)) := by rw [e1]; ring
    _ ≤ c₁ * c₂ * (2 ^ a * c₀) ^ 3 := Nat.mul_le_mul_left _ key
    _ = c₁ * c₂ * c₀ ^ 3 * 8 ^ a := by rw [h8]; ring
    _ ≤ 27 * 8 ^ a := Nat.mul_le_mul_right _ hc

/-- **Erdős Problem 699 for `i = 3`, unless a huge power of two divides `n`.** Write
`n = 2 ^ a * m` with `m` odd. If `27 * 8 ^ a < 5 * (n - 1) * (n - 2)`, then for every
`3 < j ≤ n / 2` some prime `p ≥ 3` divides both `C(n, 3)` and `C(n, j)`. -/
theorem good_three_of_lt {n j a m : ℕ} (hn : n = 2 ^ a * m) (hm : Odd m)
    (h : 27 * 8 ^ a < 5 * ((n - 1) * (n - 2))) (hj : 3 < j) (hjn : j ≤ n / 2) : Good n 3 j := by
  rcases Nat.lt_or_ge a 2 with ha | ha
  · refine good_three_of_not_four_dvd ?_ hj hjn
    obtain ⟨k, rfl⟩ := hm
    interval_cases a
    · rw [pow_zero, one_mul] at hn
      omega
    · rw [pow_one] at hn
      omega
  · by_contra hbad
    exact absurd (five_mul_le_of_not_good_three hn hm ha hj hjn hbad) (not_le.2 h)

/-! ### A concrete corollary: `16 ∤ n` -/

/-- If a prime `p > j` divides one of `n, n - 1, …, n - i + 1`, the strong form holds for
`(n, i, j)`. -/
theorem strictGood_of_prime_dvd_sub {n i j p r : ℕ} (hp : p.Prime) (hij : i < j) (hjp : j < p)
    (hri : r < i) (h : p ∣ n - r) : StrictGood n i j :=
  ⟨p, hp, by omega, Nat.dvd_gcd (prime_dvd_choose_of_dvd_sub hp (by omega) hri h)
    (prime_dvd_choose_of_dvd_sub hp hjp (by omega) h)⟩

/-- Lucas' theorem in the form used here: if the last base-`p` digit of `k` exceeds that of `n`,
then `p` divides `C(n, k)`. -/
theorem dvd_choose_of_mod_lt {p n k : ℕ} (hp : p.Prime) (h : n % p < k % p) : p ∣ n.choose k := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at h1
  exact (Nat.modEq_zero_iff_dvd).1 h1

/-- Erdős Problem 699 holds for `i = 3` whenever `n` is not a multiple of `16`. -/
theorem good_three_of_not_sixteen_dvd {n j : ℕ} (hn : ¬ 16 ∣ n) (hj : 3 < j) (hjn : j ≤ n / 2) :
    Good n 3 j := by
  obtain ⟨a, m, hm, hnm⟩ := Nat.exists_eq_two_pow_mul_odd (n := n) (by omega)
  have ha3 : a ≤ 3 := by
    by_contra h4
    push Not at h4
    exact hn (hnm ▸ Dvd.dvd.mul_right (pow_dvd_pow 2 h4 : 2 ^ 4 ∣ 2 ^ a) m)
  by_cases hbig : 27 * 8 ^ a < 5 * ((n - 1) * (n - 2))
  · exact good_three_of_lt hnm hm hbig hj hjn
  · push Not at hbig
    -- only finitely many small `n` remain
    have hn8 : 8 ≤ n := by omega
    have hsmall : n ≤ 54 := by
      by_contra hlt
      push Not at hlt
      have h1 : 8 ^ a ≤ 8 ^ 3 := Nat.pow_le_pow_right (by norm_num) ha3
      have h2 : 54 * 53 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨k, rfl⟩ := hm
    interval_cases a
    · -- `n` odd
      rw [pow_zero, one_mul] at hnm
      exact good_three_of_not_four_dvd (by omega) hj hjn
    · -- `n ≡ 2 (mod 4)`
      rw [pow_one] at hnm
      exact good_three_of_not_four_dvd (by omega) hj hjn
    · -- `n = 4 * (2 * k + 1) ≤ 20`, so `n = 12` or `n = 20`
      have hn4 : n = 8 * k + 4 := by rw [hnm]; ring
      have h2 : (n - 1) * (n - 2) ≤ 345 := by omega
      have hk2 : k ≤ 2 := by
        by_contra hlt
        push Not at hlt
        have h3 : 27 * 26 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul (by omega) (by omega)
        omega
      interval_cases k
      · omega
      · subst hn4
        exact (strictGood_of_prime_dvd_sub (p := 11) (r := 1) (by norm_num) hj (by omega)
          (by norm_num) (by norm_num)).good
      · subst hn4
        exact (strictGood_of_prime_dvd_sub (p := 19) (r := 1) (by norm_num) hj (by omega)
          (by norm_num) (by norm_num)).good
    · -- `n = 8 * (2 * k + 1) ≤ 54`, so `n = 8`, `24` or `40`
      have hn8' : n = 16 * k + 8 := by rw [hnm]; ring
      have hk2 : k ≤ 2 := by omega
      interval_cases k
      · subst hn8'
        have hj4 : j = 4 := by omega
        subst hj4
        exact good_three_central (j := 4) (by norm_num)
      · subst hn8'
        exact (strictGood_of_prime_dvd_sub (p := 23) (r := 1) (by norm_num) hj (by omega)
          (by norm_num) (by norm_num)).good
      · subst hn8'
        rcases Nat.lt_or_ge j 19 with hlt | hge
        · exact (strictGood_of_prime_dvd_sub (p := 19) (r := 2) (by norm_num) hj hlt
            (by norm_num) (by norm_num)).good
        · rcases Nat.eq_or_lt_of_le hge with h19 | h20
          · subst h19
            refine ⟨13, by norm_num, by norm_num, Nat.dvd_gcd ?_ ?_⟩
            · exact prime_dvd_choose_of_dvd_sub (r := 1) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num)
            · exact dvd_choose_of_mod_lt (by norm_num) (by norm_num)
          · have hj20 : j = 20 := by omega
            subst hj20
            exact good_three_central (j := 20) (by norm_num)

/-! ### The results in the form of the original statement -/

/-- Erdős Problem 699 for `i = 3`, whenever the power of two `2 ^ a` exactly dividing `n` satisfies
`27 * 8 ^ a < 5 * (n - 1) * (n - 2)`. -/
theorem erdos_699_three_of_lt (n j a m : ℕ) (hn : n = 2 ^ a * m) (hm : Odd m)
    (h : 27 * 8 ^ a < 5 * ((n - 1) * (n - 2))) (hij : 3 < j) (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 3) (Nat.choose n j) :=
  good_three_of_lt hn hm h hij hj

/-- Erdős Problem 699 for `i = 3` and `n` not a multiple of `16`. -/
theorem erdos_699_three_of_not_sixteen_dvd (n j : ℕ) (hn : ¬ 16 ∣ n) (hij : 3 < j)
    (hj : j ≤ n / 2) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 3) (Nat.choose n j) :=
  good_three_of_not_sixteen_dvd hn hij hj

end Erdos699
