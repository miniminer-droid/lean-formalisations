/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 700 (b): the three-prime lemma

For a natural number `n` put `f n = min_{1 < k ≤ n / 2} gcd (n, C(n, k))`.  Part (b) of
**Erdős Problem 700** (Erdős and Szekeres, 1978) asks whether there are infinitely many composite
`n` with `f n > √n`.

This file proves the local statement behind the positive answer:

> Let `p < q < r` be primes with `q - p < r - q` and `2 * (r - p) ^ 2 ≤ p`.  Then
> `gcd (pqr, C(pqr, k)) ≥ pq` for every `0 < k < pqr`, and in particular
> `gcd (pqr, C(pqr, k)) ^ 2 > pqr`.

It is stated here with `q = p + a` and `r = p + a + c`, so the hypotheses read `0 < a < c` and
`2 * (a + c) ^ 2 ≤ p` (`Erdos700.mul_le_gcd`, `Erdos700.lt_gcd_sq`).  The bound is attained at
`k = r` (`Erdos700.gcd_choose_eq`).

## Credit

The mathematics is **not** due to this project.  The three-prime lemma was published in 2026 by
others: a write-up by Patrick White (with Claude) on *Erdős Problem a Day* (July 2026), a result
reported as credited on erdosproblems.com to Liam Price (with GPT), and an elementary treatment by
Adam Tresmontant (November 2026) with the hypotheses used here.  The argument below was worked
out again in this project before those sources were found, and agrees with them.  What this
project adds is the machine-checked proof.  See the README in this folder for links.

## The argument

By Lucas' theorem, a prime `x` dividing `n` fails to divide `C(n, k)` only if every base-`x` digit
of `k` is at most the corresponding digit of `n`.  As `n = pqr` is squarefree and `r < pq`, the
inequality `gcd (n, C(n, k)) ^ 2 > n` fails only if two of the three primes fail to divide
`C(n, k)`.  If the primes `x` and `y` both fail then `k = x * y * m`, and the digit conditions say
that `y * m` is digit-wise below `y * z` in base `x` and `x * m` is digit-wise below `x * z` in
base `y`, where `z` is the third prime.  The first two digits of `y * z` and `x * z` are explicit
because the three primes are so close together, and in each of the three cases the resulting
inequalities contradict each other.
-/

namespace Erdos700

/-! ### Lucas' theorem, one digit at a time -/

/-- One step of Lucas' theorem: if the prime `x` does not divide `C(N, K)`, then the last base-`x`
digit of `K` is at most that of `N`, and `x` does not divide `C(N / x, K / x)`. -/
theorem lucas_step {x N K : ℕ} (hx : x.Prime) (h : ¬ x ∣ N.choose K) :
    K % x ≤ N % x ∧ ¬ x ∣ (N / x).choose (K / x) := by
  have := Fact.mk hx
  have hmod : N.choose K ≡ (N % x).choose (K % x) * (N / x).choose (K / x) [MOD x] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  constructor
  · by_contra hlt
    apply h
    rw [Nat.choose_eq_zero_of_lt (not_le.1 hlt), zero_mul] at hmod
    exact (Nat.modEq_zero_iff_dvd).1 hmod
  · intro hd
    apply h
    have h0 : (N % x).choose (K % x) * (N / x).choose (K / x) ≡ 0 [MOD x] :=
      (Nat.modEq_zero_iff_dvd).2 (Dvd.dvd.mul_left hd _)
    exact (Nat.modEq_zero_iff_dvd).1 (hmod.trans h0)

/-- The same step with the last digit `d` and the remaining part `N₁` of `N` made explicit. -/
theorem lucas_digit {x N K N₁ d : ℕ} (hx : x.Prime) (hN : N = x * N₁ + d) (hd : d < x)
    (h : ¬ x ∣ N.choose K) :
    ∃ K₁ e, K = x * K₁ + e ∧ e ≤ d ∧ e < x ∧ ¬ x ∣ N₁.choose K₁ := by
  obtain ⟨h1, h2⟩ := lucas_step hx h
  have hmod : N % x = d := by rw [hN, Nat.mul_add_mod, Nat.mod_eq_of_lt hd]
  have hdiv : N / x = N₁ := by
    rw [hN, Nat.mul_add_div hx.pos, Nat.div_eq_of_lt hd, add_zero]
  refine ⟨K / x, K % x, (Nat.div_add_mod K x).symm, ?_, Nat.mod_lt _ hx.pos, ?_⟩
  · rwa [hmod] at h1
  · rwa [hdiv] at h2

/-- If two distinct primes `x` and `y` both fail to divide `C(x * y * z, k)`, then
`k = x * y * m` with `0 < m < z`, and the two failures pass to `C(y * z, y * m)` and
`C(x * z, x * m)`. -/
theorem exists_of_not_dvd_of_not_dvd {x y z k : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y)
    (hk0 : 0 < k) (hk : k < x * y * z)
    (h1 : ¬ x ∣ (x * y * z).choose k) (h2 : ¬ y ∣ (x * y * z).choose k) :
    ∃ m, 0 < m ∧ m < z ∧ ¬ x ∣ (y * z).choose (y * m) ∧ ¬ y ∣ (x * z).choose (x * m) := by
  obtain ⟨K₁, e, hK, he, -, hK'⟩ :=
    lucas_digit hx (N := x * y * z) (N₁ := y * z) (d := 0) (by ring) hx.pos h1
  obtain ⟨J₁, e', hJ, he', -, hJ'⟩ :=
    lucas_digit hy (N := x * y * z) (N₁ := x * z) (d := 0) (by ring) hy.pos h2
  obtain rfl : e = 0 := Nat.le_zero.1 he
  obtain rfl : e' = 0 := Nat.le_zero.1 he'
  rw [add_zero] at hK hJ
  -- `x ∣ y * J₁`, hence `x ∣ J₁`
  have hxJ : x ∣ J₁ := by
    have hdvd : x ∣ y * J₁ := ⟨K₁, by rw [← hJ, hK]⟩
    rcases (Nat.Prime.dvd_mul hx).1 hdvd with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hx hy).1 h) hxy
    · exact h
  obtain ⟨m, rfl⟩ := hxJ
  have hK₁ : K₁ = y * m := by
    have : x * K₁ = x * (y * m) := by rw [← hK, hJ]; ring
    exact Nat.eq_of_mul_eq_mul_left hx.pos this
  subst hK₁
  refine ⟨m, ?_, ?_, hK', hJ'⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hK; omega
    · exact hm
  · have hlt : x * y * m < x * y * z := by
      calc x * y * m = k := by rw [hK]; ring
        _ < x * y * z := hk
    exact Nat.lt_of_mul_lt_mul_left hlt

/-! ### The arithmetic behind the three cases -/

/-- The arithmetic core shared by the cases "`p` and `r` fail" and "`q` and `r` fail".

Here `z < z + d` are two of the primes, `m` is the cofactor, `K₁, F` and `K₂, G` give the first two
base-`z` digits of `(z + d) * m`, and `M₁, E` give the last base-`(z + d)` digit of `z * m`. -/
theorem sandwich {z d D E₀ m₁ m K₁ K₂ F G M₁ E : ℕ}
    (hd : 0 < d) (hz : 2 * d ^ 2 ≤ z)
    (hsmall : d * D + E₀ < z + d)
    (hlarge : d * m₁ + E₀ ≤ d * (z + d))
    (hm0 : 0 < m) (hm : m < m₁)
    (h1 : (z + d) * m = z * K₁ + F) (hF : F < z)
    (h2 : K₁ = z * K₂ + G) (hG : G ≤ D)
    (h3 : z * m = (z + d) * M₁ + E) (hE : E ≤ E₀) : False := by
  -- `M₁ < m`
  have hM : M₁ < m := by
    by_contra hcon
    have h4 : (z + d) * m ≤ (z + d) * M₁ := Nat.mul_le_mul_left _ (not_lt.1 hcon)
    have h5 : d * 1 ≤ d * m := Nat.mul_le_mul_left _ hm0
    linarith
  obtain ⟨s, rfl⟩ : ∃ s, m = M₁ + s + 1 := ⟨m - M₁ - 1, by omega⟩
  have h3' : z * (s + 1) = d * M₁ + E := by linarith
  rcases Nat.eq_zero_or_pos K₂ with hK | hK
  · -- the second digit is small, so `m` is small
    subst hK
    have hK₁ : K₁ ≤ D := by omega
    have hmD : M₁ + s + 1 ≤ D := by
      by_contra hcon
      have h4 : (z + d) * (D + 1) ≤ (z + d) * (M₁ + s + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h5 : z * K₁ ≤ z * D := Nat.mul_le_mul_left _ hK₁
      have h6 : 0 ≤ d * D := Nat.zero_le _
      linarith
    have h6 : d * (M₁ + 1) ≤ d * D := Nat.mul_le_mul_left _ (by omega)
    have h7 : z * 1 ≤ z * (s + 1) := Nat.mul_le_mul_left _ (by omega)
    linarith
  · -- the second digit wraps around, so `m` is close to `z`
    have hK₁ : z * z ≤ z * K₁ := by
      apply Nat.mul_le_mul_left
      have : z * 1 ≤ z * K₂ := Nat.mul_le_mul_left _ hK
      omega
    have hmz : z + 1 ≤ M₁ + s + 1 + d := by
      by_contra hcon
      have hle : M₁ + s + 1 + d ≤ z := by omega
      have h4 : z * (M₁ + s + 1 + d) ≤ z * z := Nat.mul_le_mul_left _ hle
      have h5 : d * (M₁ + s + 1 + d) ≤ d * z := Nat.mul_le_mul_left _ hle
      have h6 : 0 < d * d := Nat.mul_pos hd hd
      linarith
    have hsw : (s + 1) * (z + d) = d * (M₁ + s + 1) + E := by linarith
    have hsd : s + 2 ≤ d := by
      have h4 : d * (M₁ + s + 1 + 1) ≤ d * m₁ := Nat.mul_le_mul_left _ (by omega)
      have h5 : (s + 1) * (z + d) < d * (z + d) := by linarith
      have := Nat.lt_of_mul_lt_mul_right h5
      omega
    have h8 : (s + 2) * (z + d) ≤ d * (z + d) := Nat.mul_le_mul_right _ hsd
    have h9 : d * (z + 1) ≤ d * (M₁ + s + 1 + d) := Nat.mul_le_mul_left _ hmz
    linarith

/-- The arithmetic core of the case "`p` and `q` fail".  Here `q = p + a`, `r = p + a + c` and
`c = a + 1 + u`; `K₁, e` and `K₂, g` give the first two base-`p` digits of `q * m`, and `J₁, e'`
and `J₂, g'` give the first two base-`q` digits of `p * m`. -/
theorem case_pq {p a c u m K₁ K₂ e g J₁ J₂ e' g' : ℕ}
    (ha : 0 < a) (hc : c = a + 1 + u) (hp : 2 * (a + c) ^ 2 ≤ p)
    (hm0 : 0 < m) (hm : m < p + a + c)
    (h1 : (p + a) * m = p * K₁ + e) (he : e < p)
    (h2 : K₁ = p * K₂ + g) (hg : g ≤ 2 * a + c)
    (h3 : p * m = (p + a) * J₁ + e') (he' : e' + a * c ≤ p + a)
    (h4 : J₁ = (p + a) * J₂ + g') (hg' : g' ≤ u) : False := by
  have hac : 0 < a * c := Nat.mul_pos ha (by omega)
  have haa : 0 < a * a := Nat.mul_pos ha ha
  have hcc : 0 ≤ c * c := Nat.zero_le _
  have hb : (a + c) * 1 ≤ (a + c) * (a + c) := Nat.mul_le_mul_left _ (by omega)
  -- `J₁ < m`
  have hJ : J₁ < m := by
    by_contra hcon
    have h5 : (p + a) * m ≤ (p + a) * J₁ := Nat.mul_le_mul_left _ (not_lt.1 hcon)
    have h6 : a * 1 ≤ a * m := Nat.mul_le_mul_left _ hm0
    linarith
  obtain ⟨s, rfl⟩ : ∃ s, m = J₁ + s + 1 := ⟨m - J₁ - 1, by omega⟩
  have h3' : p * (s + 1) = a * J₁ + e' := by linarith
  have hqs : (p + a) * (s + 1) = a * (J₁ + s + 1) + e' := by linarith
  rcases Nat.eq_zero_or_pos K₂ with hK | hK
  · -- the second base-`p` digit is small, so `m` is small
    subst hK
    have hK₁ : K₁ ≤ 2 * a + c := by omega
    have hmD : J₁ + s + 1 ≤ 2 * a + c := by
      by_contra hcon
      have h5 : (p + a) * (2 * a + c + 1) ≤ (p + a) * (J₁ + s + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have h6 : p * K₁ ≤ p * (2 * a + c) := Nat.mul_le_mul_left _ hK₁
      linarith
    -- then `s = 0`
    have hs : s = 0 := by
      by_contra hs
      have h5 : (p + a) * 2 ≤ (p + a) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
      have h6 : a * (J₁ + s + 1) ≤ a * (2 * a + c) := Nat.mul_le_mul_left _ hmD
      linarith
    subst hs
    -- so `J₁ + 1 ≥ c`
    have hmc : c ≤ J₁ + 1 := by
      by_contra hcon
      have h5 : a * (J₁ + 1 + 1) ≤ a * c := Nat.mul_le_mul_left _ (by omega)
      linarith
    -- but the second base-`q` digit forces `J₁ ≤ u`
    have hJ₂ : J₂ = 0 := by
      by_contra hJ₂
      have h5 : (p + a) * 1 ≤ (p + a) * J₂ := Nat.mul_le_mul_left _ (by omega)
      linarith
    subst hJ₂
    omega
  · -- the second base-`p` digit wraps around, so `m` is close to `p`
    have hK₁ : p * p ≤ p * K₁ := by
      apply Nat.mul_le_mul_left
      have : p * 1 ≤ p * K₂ := Nat.mul_le_mul_left _ hK
      omega
    have hmp : p + 1 ≤ J₁ + s + 1 + a := by
      by_contra hcon
      have hle : J₁ + s + 1 + a ≤ p := by omega
      have h5 : p * (J₁ + s + 1 + a) ≤ p * p := Nat.mul_le_mul_left _ hle
      have h6 : a * (J₁ + s + 1 + a) ≤ a * p := Nat.mul_le_mul_left _ hle
      linarith
    rcases Nat.lt_or_ge (p + a) (J₁ + s + 1) with hbig | hsmall
    · -- `m > q`
      obtain ⟨t, ht⟩ : ∃ t, J₁ + s + 1 = p + a + t + 1 := ⟨J₁ + s + 1 - (p + a) - 1, by omega⟩
      have htc : t + 2 ≤ c := by omega
      have h5 : a * (t + 2) ≤ a * c := Nat.mul_le_mul_left _ htc
      have h6 : (p + a) * (s + 1) = a * (p + a) + a * (t + 1) + e' := by
        rw [hqs, ht]; ring
      have hsa : a + 1 ≤ s + 1 := by
        by_contra hcon
        have h7 : (p + a) * (s + 1) ≤ (p + a) * a := Nat.mul_le_mul_left _ (by omega)
        have h8 : 0 ≤ a * t := Nat.zero_le _
        linarith
      have h8 : (p + a) * (a + 1) ≤ (p + a) * (s + 1) := Nat.mul_le_mul_left _ hsa
      linarith
    · -- `m ≤ q`
      obtain ⟨σ, hσ⟩ : ∃ σ, J₁ + s + 1 + σ = p + a := ⟨p + a - (J₁ + s + 1), by omega⟩
      have hσa : σ + 1 ≤ 2 * a := by omega
      have h5 : a * (σ + 1) ≤ a * (2 * a) := Nat.mul_le_mul_left _ hσa
      have h6 : (p + a) * (s + 1) + a * σ = a * (p + a) + e' := by
        have : a * (J₁ + s + 1 + σ) = a * (p + a) := by rw [hσ]
        linarith
      have hσ0 : 0 ≤ a * σ := Nat.zero_le _
      have hsa : s + 1 = a := by
        rcases Nat.lt_trichotomy (s + 1) a with h | h | h
        · exfalso
          have h7 : (p + a) * (s + 2) ≤ (p + a) * a := Nat.mul_le_mul_left _ (by omega)
          linarith
        · exact h
        · exfalso
          have h7 : (p + a) * (a + 1) ≤ (p + a) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
          linarith
      have hJ₂ : J₂ = 0 := by
        by_contra hJ₂
        have h7 : (p + a) * 1 ≤ (p + a) * J₂ := Nat.mul_le_mul_left _ (by omega)
        omega
      subst hJ₂
      linarith

/-! ### The three cases

From here on the three primes are `p`, `q = p + a` and `r = p + a + c`. -/

section ThreeCases

variable {p a c : ℕ}

/-- Size facts used throughout: everything built from the gaps is small compared with `p`. -/
theorem size_facts (ha : 0 < a) (hac : a < c) (hsize : 2 * (a + c) ^ 2 ≤ p) :
    2 * (a + c) ≤ p ∧ a * (a + c) < p ∧ (a + c) * c < p ∧ 2 * (c * c) ≤ p := by
  have h1 : (a + c) * 1 ≤ (a + c) * (a + c) := Nat.mul_le_mul_left _ (by omega)
  have h2 : a * (a + c) ≤ (a + c) * (a + c) := Nat.mul_le_mul_right _ (by omega)
  have h3 : (a + c) * c ≤ (a + c) * (a + c) := Nat.mul_le_mul_left _ (by omega)
  have h4 : c * c ≤ (a + c) * (a + c) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : 2 * ((a + c) * (a + c)) ≤ p := by rw [← sq]; exact hsize
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The primes `p` and `q = p + a` cannot both fail to divide `C(pqr, k)`. -/
theorem not_fail_pq {k : ℕ} (hp : p.Prime) (hq : (p + a).Prime) (ha : 0 < a) (hac : a < c)
    (hsize : 2 * (a + c) ^ 2 ≤ p) (hk0 : 0 < k) (hk : k < p * (p + a) * (p + a + c))
    (h1 : ¬ p ∣ (p * (p + a) * (p + a + c)).choose k)
    (h2 : ¬ (p + a) ∣ (p * (p + a) * (p + a + c)).choose k) : False := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := size_facts ha hac hsize
  obtain ⟨m, hm0, hm, h1', h2'⟩ :=
    exists_of_not_dvd_of_not_dvd hp hq (by omega) hk0 hk h1 h2
  obtain ⟨u, hu⟩ : ∃ u, c = a + 1 + u := ⟨c - a - 1, by omega⟩
  -- the first two base-`p` digits of `q * m`
  obtain ⟨K₁, e, hK, -, he, hK'⟩ := lucas_digit hp (N₁ := p + (2 * a + c)) (d := a * (a + c))
    (by ring) hs2 h1'
  obtain ⟨K₂, g, hK₂, hg, -, -⟩ := lucas_digit hp (N₁ := 1) (d := 2 * a + c)
    (by ring) (by omega) hK'
  -- the first two base-`q` digits of `p * m`
  have hacp : a * c ≤ p + a := by
    have : a * c ≤ (a + c) * c := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨w, hw⟩ : ∃ w, p + a = a * c + w := ⟨p + a - a * c, by omega⟩
  have hN : p * (p + a + c) = (p + a) * (p + a + u) + w := by
    subst hu
    linarith
  obtain ⟨J₁, e', hJ, he', -, hJ'⟩ := lucas_digit hq (N₁ := p + a + u) (d := w)
    hN (by have := Nat.mul_pos ha (show 0 < c by omega); omega) h2'
  obtain ⟨J₂, g', hJ₂, hg', -, -⟩ := lucas_digit hq (N₁ := 1) (d := u)
    (by ring) (by omega) hJ'
  exact case_pq ha hu hsize hm0 hm hK he hK₂ hg hJ (by omega) hJ₂ hg'

/-- The primes `p` and `r = p + a + c` cannot both fail to divide `C(pqr, k)`. -/
theorem not_fail_pr {k : ℕ} (hp : p.Prime) (hr : (p + a + c).Prime) (ha : 0 < a) (hac : a < c)
    (hsize : 2 * (a + c) ^ 2 ≤ p) (hk0 : 0 < k) (hk : k < p * (p + a) * (p + a + c))
    (h1 : ¬ p ∣ (p * (p + a) * (p + a + c)).choose k)
    (h2 : ¬ (p + a + c) ∣ (p * (p + a) * (p + a + c)).choose k) : False := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := size_facts ha hac hsize
  have hn : p * (p + a) * (p + a + c) = p * (p + a + c) * (p + a) := by ring
  rw [hn] at h1 h2 hk
  obtain ⟨m, hm0, hm, h1', h2'⟩ :=
    exists_of_not_dvd_of_not_dvd hp hr (by omega) hk0 hk h1 h2
  -- the first two base-`p` digits of `r * m`
  obtain ⟨K₁, F, hK, -, hF, hK'⟩ := lucas_digit hp (N₁ := p + (2 * a + c)) (d := a * (a + c))
    (by ring) hs2 h1'
  obtain ⟨K₂, G, hK₂, hG, -, -⟩ := lucas_digit hp (N₁ := 1) (d := 2 * a + c)
    (by ring) (by omega) hK'
  -- the last base-`r` digit of `p * m`
  obtain ⟨t, ht⟩ : ∃ t, p = c + t := ⟨p - c, by omega⟩
  have hN : p * (p + a) = (p + a + c) * t + (a + c) * c := by
    subst ht
    ring
  obtain ⟨M₁, E, hM, hE, -, -⟩ := lucas_digit hr (N₁ := t) (d := (a + c) * c) hN (by omega) h2'
  refine sandwich (z := p) (d := a + c) (D := 2 * a + c) (E₀ := (a + c) * c) (m₁ := p + a)
    (m := m) (K₁ := K₁) (M₁ := M₁) (E := E)
    (by omega) hsize ?_ (le_of_eq (by ring)) hm0 hm (by rw [← hK]; ring) hF hK₂ hG
    (by rw [hM]; ring) hE
  have : (a + c) * (2 * a + c) + (a + c) * c = 2 * (a + c) ^ 2 := by ring
  omega

/-- The primes `q = p + a` and `r = p + a + c` cannot both fail to divide `C(pqr, k)`. -/
theorem not_fail_qr {k : ℕ} (hq : (p + a).Prime) (hr : (p + a + c).Prime) (ha : 0 < a)
    (hac : a < c) (hsize : 2 * (a + c) ^ 2 ≤ p) (hk0 : 0 < k)
    (hk : k < p * (p + a) * (p + a + c))
    (h1 : ¬ (p + a) ∣ (p * (p + a) * (p + a + c)).choose k)
    (h2 : ¬ (p + a + c) ∣ (p * (p + a) * (p + a + c)).choose k) : False := by
  obtain ⟨hs1, hs2, hs3, hs4⟩ := size_facts ha hac hsize
  have hn : p * (p + a) * (p + a + c) = (p + a) * (p + a + c) * p := by ring
  rw [hn] at h1 h2 hk
  obtain ⟨m, hm0, hm, h1', h2'⟩ :=
    exists_of_not_dvd_of_not_dvd hq hr (by omega) hk0 hk h1 h2
  obtain ⟨u, hu⟩ : ∃ u, c = a + 1 + u := ⟨c - a - 1, by omega⟩
  -- the first two base-`q` digits of `r * m`
  have hacp : a * c ≤ p + a := by
    have : a * c ≤ (a + c) * c := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨w, hw⟩ : ∃ w, p + a = a * c + w := ⟨p + a - a * c, by omega⟩
  have hN : (p + a + c) * p = (p + a) * (p + a + u) + w := by
    subst hu
    linarith
  obtain ⟨K₁, F, hK, -, hF, hK'⟩ := lucas_digit hq (N₁ := p + a + u) (d := w)
    hN (by have := Nat.mul_pos ha (show 0 < c by omega); omega) h1'
  obtain ⟨K₂, G, hK₂, hG, -, -⟩ := lucas_digit hq (N₁ := 1) (d := u)
    (by ring) (by omega) hK'
  -- the last base-`r` digit of `q * m`
  obtain ⟨t, ht⟩ : ∃ t, p = c + t := ⟨p - c, by omega⟩
  have hN' : (p + a) * p = (p + a + c) * t + (a + c) * c := by
    subst ht
    ring
  obtain ⟨M₁, E, hM, hE, -, -⟩ := lucas_digit hr (N₁ := t) (d := (a + c) * c) hN' (by omega) h2'
  refine sandwich (z := p + a) (d := c) (D := u) (E₀ := (a + c) * c) (m₁ := p)
    (m := m) (K₁ := K₁) (M₁ := M₁) (E := E)
    (by omega) (by rw [sq]; omega) ?_ (le_of_eq (by ring)) hm0 hm (by rw [← hK]) hF hK₂ hG
    (by rw [hM]) hE
  have : c * u + (a + c) * c + c = 2 * (c * c) := by
    subst hu
    ring
  omega

end ThreeCases

/-! ### The three-prime lemma -/

/-- If two distinct primes `x`, `y` with `x * y ∣ n` both divide `C`, then
`x * y ≤ gcd (n, C)`. -/
theorem mul_le_gcd_of_dvd {x y n C : ℕ} (hx : x.Prime) (hy : y.Prime) (hxy : x ≠ y) (hn : 0 < n)
    (hxyn : x * y ∣ n) (hxC : x ∣ C) (hyC : y ∣ C) : x * y ≤ Nat.gcd n C := by
  have hcop : Nat.Coprime x y := (Nat.coprime_primes hx hy).2 hxy
  have hdvd : x * y ∣ Nat.gcd n C := Nat.dvd_gcd hxyn (hcop.mul_dvd_of_dvd_of_dvd hxC hyC)
  exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hn) hdvd

/-- **The three-prime lemma.**  Let `p < q < r` be primes, written `q = p + a` and
`r = p + a + c`, such that the second gap is larger than the first (`a < c`) and the primes are
close together (`2 * (r - p) ^ 2 ≤ p`).  Then for `n = p * q * r` and every `0 < k < n`, at least
two of the three primes divide `C(n, k)`, so `gcd (n, C(n, k)) ≥ p * q`. -/
theorem mul_le_gcd {p a c k : ℕ} (hp : p.Prime) (hq : (p + a).Prime) (hr : (p + a + c).Prime)
    (ha : 0 < a) (hac : a < c) (hsize : 2 * (a + c) ^ 2 ≤ p) (hk0 : 0 < k)
    (hk : k < p * (p + a) * (p + a + c)) :
    p * (p + a) ≤
      Nat.gcd (p * (p + a) * (p + a + c)) ((p * (p + a) * (p + a + c)).choose k) := by
  have hn0 : 0 < p * (p + a) * (p + a + c) := by
    have := hp.pos
    positivity
  by_cases h1 : p ∣ (p * (p + a) * (p + a + c)).choose k
  · by_cases h2 : (p + a) ∣ (p * (p + a) * (p + a + c)).choose k
    · -- `p` and `q` divide
      exact mul_le_gcd_of_dvd hp hq (by omega) hn0 (Dvd.intro _ rfl) h1 h2
    · by_cases h3 : (p + a + c) ∣ (p * (p + a) * (p + a + c)).choose k
      · -- `p` and `r` divide
        have h := mul_le_gcd_of_dvd hp hr (by omega) hn0 ⟨p + a, by ring⟩ h1 h3
        have : p * (p + a) ≤ p * (p + a + c) := Nat.mul_le_mul_left _ (by omega)
        omega
      · exact absurd (not_fail_qr hq hr ha hac hsize hk0 hk h2 h3) id
  · by_cases h2 : (p + a) ∣ (p * (p + a) * (p + a + c)).choose k
    · by_cases h3 : (p + a + c) ∣ (p * (p + a) * (p + a + c)).choose k
      · -- `q` and `r` divide
        have h := mul_le_gcd_of_dvd hq hr (by omega) hn0 ⟨p, by ring⟩ h2 h3
        have : p * (p + a) ≤ (p + a) * (p + a + c) := Nat.mul_le_mul (by omega) (by omega)
        omega
      · exact absurd (not_fail_pr hp hr ha hac hsize hk0 hk h1 h3) id
    · exact absurd (not_fail_pq hp hq ha hac hsize hk0 hk h1 h2) id

/-- For a close prime triple, `r < p * q`, so `p * q * r < (p * q) ^ 2`. -/
theorem lt_mul_sq {p a c : ℕ} (hp : p.Prime) (ha : 0 < a) (hac : a < c)
    (hsize : 2 * (a + c) ^ 2 ≤ p) : p * (p + a) * (p + a + c) < (p * (p + a)) ^ 2 := by
  obtain ⟨hs1, -, -, -⟩ := size_facts ha hac hsize
  have hp2 : 2 ≤ p := hp.two_le
  have hpq : p + a + c < p * (p + a) := by
    have : 2 * (p + a) ≤ p * (p + a) := Nat.mul_le_mul_right _ hp2
    omega
  rw [sq]
  exact Nat.mul_lt_mul_of_pos_left hpq (Nat.mul_pos (by omega) (by omega))

/-- **The three-prime lemma, square-root form.**  With the hypotheses of `mul_le_gcd`,
`gcd (n, C(n, k)) ^ 2 > n` for `n = p * q * r` and every `0 < k < n`. -/
theorem lt_gcd_sq {p a c k : ℕ} (hp : p.Prime) (hq : (p + a).Prime) (hr : (p + a + c).Prime)
    (ha : 0 < a) (hac : a < c) (hsize : 2 * (a + c) ^ 2 ≤ p) (hk0 : 0 < k)
    (hk : k < p * (p + a) * (p + a + c)) :
    p * (p + a) * (p + a + c) <
      Nat.gcd (p * (p + a) * (p + a + c)) ((p * (p + a) * (p + a + c)).choose k) ^ 2 :=
  lt_of_lt_of_le (lt_mul_sq hp ha hac hsize)
    (Nat.pow_le_pow_left (mul_le_gcd hp hq hr ha hac hsize hk0 hk) 2)

/-- For `k = r` the bound of `mul_le_gcd` is attained: `gcd (pqr, C(pqr, r)) = p * q`.  (This
needs no hypothesis on the gaps beyond `p < q < r`.) -/
theorem gcd_choose_eq {p a c : ℕ} (hp : p.Prime) (hq : (p + a).Prime) (hr : (p + a + c).Prime)
    (ha : 0 < a) (hc : 0 < c) :
    Nat.gcd (p * (p + a) * (p + a + c)) ((p * (p + a) * (p + a + c)).choose (p + a + c)) =
      p * (p + a) := by
  have hn0 : 0 < p * (p + a) * (p + a + c) := by
    have := hp.pos
    positivity
  -- `p` divides the binomial coefficient
  have h1 : p ∣ (p * (p + a) * (p + a + c)).choose (p + a + c) := by
    by_contra h
    obtain ⟨K₁, e, hK, he, -, -⟩ := lucas_digit hp (N₁ := (p + a) * (p + a + c)) (d := 0)
      (by ring) hp.pos h
    have hdvd : p ∣ p + a + c := ⟨K₁, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq hp hr).1 hdvd
    omega
  -- `q` divides the binomial coefficient
  have h2 : (p + a) ∣ (p * (p + a) * (p + a + c)).choose (p + a + c) := by
    by_contra h
    obtain ⟨K₁, e, hK, he, -, -⟩ := lucas_digit hq (N₁ := p * (p + a + c)) (d := 0)
      (by ring) hq.pos h
    have hdvd : p + a ∣ p + a + c := ⟨K₁, by omega⟩
    have := (Nat.prime_dvd_prime_iff_eq hq hr).1 hdvd
    omega
  -- `r` does not divide it
  have h3 : ¬ (p + a + c) ∣ (p * (p + a) * (p + a + c)).choose (p + a + c) := by
    intro h
    have := Fact.mk hr
    have hmod : (p * (p + a) * (p + a + c)).choose (p + a + c) ≡
        ((p * (p + a) * (p + a + c)) % (p + a + c)).choose ((p + a + c) % (p + a + c)) *
          ((p * (p + a) * (p + a + c)) / (p + a + c)).choose ((p + a + c) / (p + a + c))
        [MOD (p + a + c)] := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    rw [Nat.mul_mod_left, Nat.mod_self, Nat.choose_zero_right,
      Nat.mul_div_cancel _ hr.pos, Nat.div_self hr.pos, Nat.choose_one_right, one_mul] at hmod
    have h0 : (p * (p + a) * (p + a + c)).choose (p + a + c) ≡ 0 [MOD (p + a + c)] :=
      (Nat.modEq_zero_iff_dvd).2 h
    have hdvd : (p + a + c) ∣ p * (p + a) := (Nat.modEq_zero_iff_dvd).1 (hmod.symm.trans h0)
    rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
    · have := Nat.le_of_dvd hp.pos h
      omega
    · have := Nat.le_of_dvd hq.pos h
      omega
  -- hence the gcd is exactly `p * q`
  have hcop : Nat.Coprime p (p + a) := (Nat.coprime_primes hp hq).2 (by omega)
  have hdvd : p * (p + a) ∣
      Nat.gcd (p * (p + a) * (p + a + c)) ((p * (p + a) * (p + a + c)).choose (p + a + c)) :=
    Nat.dvd_gcd (Dvd.intro _ rfl) (hcop.mul_dvd_of_dvd_of_dvd h1 h2)
  obtain ⟨t, ht⟩ := hdvd
  have h4 := Nat.gcd_dvd_left (p * (p + a) * (p + a + c))
    ((p * (p + a) * (p + a + c)).choose (p + a + c))
  have h5 := Nat.gcd_dvd_right (p * (p + a) * (p + a + c))
    ((p * (p + a) * (p + a + c)).choose (p + a + c))
  rw [ht] at h4 h5
  have htr : t ∣ p + a + c := Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp.pos hq.pos) h4
  rcases (Nat.dvd_prime hr).1 htr with h | h
  · rw [ht, h, mul_one]
  · exfalso
    apply h3
    rw [h] at h5
    exact (Dvd.intro_left _ rfl).trans h5

end Erdos700
