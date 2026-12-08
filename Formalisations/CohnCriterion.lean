/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum.Prime

/-!
# Cohn's irreducibility criterion

Write a prime number `p` in base `b`, say with digits `aₙ … a₁ a₀`, and use the digits as the
coefficients of a polynomial `f = aₙ Xⁿ + ⋯ + a₁ X + a₀`. *Cohn's irreducibility criterion* says
that `f` is irreducible over the integers. For example `1997` is prime, so
`X³ + 9 X² + 9 X + 7` is irreducible.

A. Cohn proved this for base `10`; Brillhart, Filaseta and Odlyzko extended it to every base
`b ≥ 2`. Here we formalise the criterion for every base `b ≥ 3` (in particular for base `10`),
following the short proof of M. Ram Murty, *Prime numbers and irreducible polynomials*,
Amer. Math. Monthly 109 (2002). **The case `b = 2` is not covered**: it needs a finer estimate
on the location of the roots, see the discussion below.

## Main results

* `Cohn.norm_lt_of_isRoot`: a complex root `z` with `0 ≤ re z` of a nonzero integer polynomial
  whose coefficients lie in `[0, H]` satisfies `‖z‖ < max 2 H`.
* `Cohn.irreducible_of_prime_eval`: if `f : ℤ[X]` has all coefficients in `[0, b)`, `3 ≤ b`,
  and `f(b)` is prime, then `f` is irreducible.
* `Cohn.irreducible_ofDigits`: **Cohn's criterion** for `Nat.digits`: for a prime `p` and
  `3 ≤ b`, the polynomial whose coefficients are the base-`b` digits of `p` is irreducible.
* `Cohn.irreducible_ofDigits_ten`: the original base-`10` statement.

## Proof sketch

Let `z` be a complex root of `f`. If `re z ≤ 0` then `‖b - z‖ ≥ b > 1`. Otherwise, isolating the
top two terms of `f(z) = 0` and comparing absolute values with a geometric series shows
`‖z‖ < max 2 (b - 1) = b - 1`, so again `‖b - z‖ > 1`. Hence for any non-constant factor `g` of
`f`, writing `g(b)` as the leading coefficient times the product of `b - z` over the roots `z` of
`g` gives `|g(b)| > 1`. If `f = g * h` and `f(b)` is prime, one of `g(b)`, `h(b)` is `±1`, so
that factor is constant, equal to `±1`.

For `b = 2` the bound `‖z‖ < 2` only gives `‖2 - z‖ > 0`, which is why that case is harder.
-/

open Polynomial Finset

namespace Cohn

/-- A finite geometric series with ratio at least `2` is smaller than the next power. -/
private lemma geom_sum_lt_pow {r : ℝ} (hr : 2 ≤ r) (m : ℕ) : ∑ i ∈ range m, r ^ i < r ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 < r ^ m := by positivity
    nlinarith

/-- If `a ≥ 1`, `c ≥ 0` and `z` lies in the closed right half-plane then `‖z‖ ≤ ‖a z + c‖`. -/
private lemma norm_le_norm_mul_add {a c : ℤ} (ha : 1 ≤ a) (hc : 0 ≤ c) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖z‖ ≤ ‖(a : ℂ) * z + c‖ := by
  by_contra h
  push Not at h
  have h2 := mul_self_lt_mul_self (norm_nonneg _) h
  rw [← pow_two, ← pow_two, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply] at h2
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, Complex.add_im, Complex.mul_im, add_zero] at h2
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a) hc') hz, sq_nonneg z.re,
    sq_nonneg z.im, mul_nonneg (sq_nonneg z.re) (by nlinarith : (0 : ℝ) ≤ a * a - 1),
    mul_nonneg (sq_nonneg z.im) (by nlinarith : (0 : ℝ) ≤ a * a - 1), sq_nonneg (c : ℝ)]

/-- **Root location.** Let `f` be a nonzero integer polynomial whose coefficients all lie in
`[0, H]`. Then every complex root `z` of `f` in the closed right half-plane satisfies
`‖z‖ < max 2 H`. -/
theorem norm_lt_of_isRoot {f : ℤ[X]} (hf : f ≠ 0) {H : ℝ}
    (hcoef : ∀ i, 0 ≤ f.coeff i ∧ (f.coeff i : ℝ) ≤ H) {z : ℂ}
    (hz : (f.map (Int.castRingHom ℂ)).IsRoot z) (hre : 0 ≤ z.re) : ‖z‖ < max 2 H := by
  by_contra hcon
  rw [not_lt, max_le_iff] at hcon
  obtain ⟨h2, hH⟩ := hcon
  rw [IsRoot.def, eval_map, eval₂_eq_sum_range] at hz
  rcases Nat.eq_zero_or_pos f.natDegree with hn | hn
  · -- A nonzero constant has no roots.
    rw [hn] at hz
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, eq_intCast,
      Int.cast_eq_zero] at hz
    apply hf
    rw [eq_C_of_natDegree_eq_zero hn, hz, C_0]
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
    rw [hm, sum_range_succ, sum_range_succ] at hz
    simp only [eq_intCast] at hz
    set a := f.coeff (m + 1) with ha_def
    set c := f.coeff m with hc_def
    have ha : 1 ≤ a := by
      have h0 : a ≠ 0 := by
        rw [ha_def, ← hm]
        exact leadingCoeff_ne_zero.mpr hf
      have := (hcoef (m + 1)).1
      omega
    have hc : 0 ≤ c := (hcoef m).1
    -- Isolate the top two terms.
    have key : ((a : ℂ) * z + c) * z ^ m = -∑ i ∈ range m, (f.coeff i : ℂ) * z ^ i := by
      linear_combination hz
    have hnorm : ‖(a : ℂ) * z + c‖ * ‖z‖ ^ m = ‖∑ i ∈ range m, (f.coeff i : ℂ) * z ^ i‖ := by
      rw [← norm_pow, ← norm_mul, key, norm_neg]
    have hsum : ‖∑ i ∈ range m, (f.coeff i : ℂ) * z ^ i‖ ≤ H * ∑ i ∈ range m, ‖z‖ ^ i := by
      rw [mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      have h1 := (hcoef i).1
      have h3 := (hcoef i).2
      have h4 : |(f.coeff i : ℝ)| = f.coeff i := abs_of_nonneg (by exact_mod_cast h1)
      rw [h4]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have hgeom := geom_sum_lt_pow h2 m
    have hlow := norm_le_norm_mul_add ha hc hre
    have hS : 0 ≤ ∑ i ∈ range m, ‖z‖ ^ i := sum_nonneg fun i _ => by positivity
    have hpow : 0 < ‖z‖ ^ m := by positivity
    have hz0 : 0 < ‖z‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hlow hpow.le, mul_le_mul_of_nonneg_right hH hS,
      mul_lt_mul_of_pos_left hgeom hz0]

/-- Every complex root `z` of a digit polynomial in base `b ≥ 3` satisfies `‖b - z‖ > 1`. -/
theorem one_lt_norm_sub_of_isRoot {f : ℤ[X]} (hf : f ≠ 0) {b : ℤ} (hb : 3 ≤ b)
    (hcoef : ∀ i, 0 ≤ f.coeff i ∧ f.coeff i < b) {z : ℂ}
    (hz : (f.map (Int.castRingHom ℂ)).IsRoot z) : 1 < ‖(b : ℂ) - z‖ := by
  have hb' : (3 : ℝ) ≤ b := by exact_mod_cast hb
  rcases le_or_gt z.re 0 with hre | hre
  · have h1 : ((b : ℂ) - z).re ≤ ‖(b : ℂ) - z‖ := Complex.re_le_norm _
    simp only [Complex.sub_re, Complex.intCast_re] at h1
    linarith
  · have hcoef' : ∀ i, 0 ≤ f.coeff i ∧ (f.coeff i : ℝ) ≤ (b : ℝ) - 1 := by
      intro i
      refine ⟨(hcoef i).1, ?_⟩
      have h : f.coeff i ≤ b - 1 := by have := (hcoef i).2; omega
      exact_mod_cast h
    have h1 := norm_lt_of_isRoot hf hcoef' hz hre.le
    rw [max_eq_right (by linarith)] at h1
    have h2 : ‖(b : ℂ)‖ - ‖z‖ ≤ ‖(b : ℂ) - z‖ := norm_sub_norm_le _ _
    rw [Complex.norm_intCast, abs_of_nonneg (by linarith)] at h2
    linarith

/-- A product of complex numbers of norm greater than `1` has norm at least `1`, and greater than
`1` if the product is nonempty. -/
private lemma one_lt_norm_prod (s : Multiset ℂ) (h : ∀ w ∈ s, 1 < ‖w‖) :
    1 ≤ ‖s.prod‖ ∧ (s ≠ 0 → 1 < ‖s.prod‖) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons w s ih =>
    have hw := h w (Multiset.mem_cons_self w s)
    have hs := (ih fun x hx => h x (Multiset.mem_cons_of_mem hx)).1
    rw [Multiset.prod_cons, norm_mul]
    have : 1 < ‖w‖ * ‖s.prod‖ := by nlinarith
    exact ⟨this.le, fun _ => this⟩

/-- If every complex root `z` of a non-constant integer polynomial `g` satisfies `‖b - z‖ > 1`,
then `|g(b)| > 1`. -/
theorem one_lt_abs_eval {g : ℤ[X]} {b : ℤ} (hg : g.natDegree ≠ 0)
    (hroots : ∀ z : ℂ, (g.map (Int.castRingHom ℂ)).IsRoot z → 1 < ‖(b : ℂ) - z‖) :
    1 < |g.eval b| := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  set G := g.map (Int.castRingHom ℂ) with hG
  have hsplit : G.Splits := IsAlgClosed.splits G
  have hdeg : G.natDegree = g.natDegree := natDegree_map_eq_of_injective hinj g
  have hG0 : G ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdeg
    exact hg hdeg.symm
  have heval := hsplit.eval_eq_prod_roots (b : ℂ)
  rw [hG, eval_intCast_map, eq_intCast, ← hG] at heval
  have hlead : (1 : ℝ) ≤ ‖G.leadingCoeff‖ := by
    rw [hG, leadingCoeff_map_of_injective hinj, eq_intCast, Complex.norm_intCast]
    have h0 : g.leadingCoeff ≠ 0 := by
      rw [leadingCoeff_ne_zero]
      rintro rfl
      simp at hg
    exact_mod_cast Int.one_le_abs h0
  have hprod := one_lt_norm_prod (G.roots.map ((b : ℂ) - ·)) (by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
    exact hroots z (isRoot_of_mem_roots hz))
  have hne : G.roots.map ((b : ℂ) - ·) ≠ 0 := by
    intro h0
    have hcard := hsplit.natDegree_eq_card_roots
    rw [Multiset.map_eq_zero] at h0
    rw [h0, Multiset.card_zero, hdeg] at hcard
    exact hg hcard
  have h1 := hprod.2 hne
  have h2 : ‖((g.eval b : ℤ) : ℂ)‖ = ‖G.leadingCoeff‖ * ‖(G.roots.map ((b : ℂ) - ·)).prod‖ := by
    rw [← norm_mul, ← heval]
    simp
  rw [Complex.norm_intCast] at h2
  have h3 : (1 : ℝ) < |((g.eval b : ℤ) : ℝ)| := by
    rw [h2]
    nlinarith
  exact_mod_cast h3

/-- **Cohn's irreducibility criterion** (for bases `b ≥ 3`), polynomial form: if all coefficients
of `f : ℤ[X]` lie in `[0, b)` and `f(b)` is a prime number, then `f` is irreducible in `ℤ[X]`. -/
theorem irreducible_of_prime_eval {f : ℤ[X]} {b : ℤ} (hb : 3 ≤ b)
    (hcoef : ∀ i, 0 ≤ f.coeff i ∧ f.coeff i < b) (hp : Prime (f.eval b)) : Irreducible f := by
  have hf : f ≠ 0 := by
    rintro rfl
    simp at hp
  -- A factor of `f` taking a unit value at `b` is a unit.
  have hunit : ∀ g : ℤ[X], g ∣ f → IsUnit (g.eval b) → IsUnit g := by
    intro g hgf hgb
    by_cases hdeg : g.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hdeg] at hgb ⊢
      rw [eval_C] at hgb
      exact isUnit_C.mpr hgb
    · exfalso
      have h1 : 1 < |g.eval b| := by
        apply one_lt_abs_eval hdeg
        intro z hz
        apply one_lt_norm_sub_of_isRoot hf hb hcoef
        obtain ⟨h, rfl⟩ := hgf
        rw [IsRoot.def] at hz ⊢
        rw [Polynomial.map_mul, eval_mul, hz, zero_mul]
      rw [Int.isUnit_iff_abs_eq] at hgb
      omega
  rw [irreducible_iff]
  refine ⟨fun hu => hp.not_isUnit ?_, fun g h hgh => ?_⟩
  · exact (hu.map (evalRingHom b) : IsUnit (f.eval b))
  · have hmul : f.eval b = g.eval b * h.eval b := by rw [hgh, eval_mul]
    rcases hp.irreducible.isUnit_or_isUnit hmul with hg | hh
    · exact Or.inl (hunit g ⟨h, hgh⟩ hg)
    · exact Or.inr (hunit h ⟨g, by rw [hgh, mul_comm]⟩ hh)

/-- The coefficients of the polynomial built from a list of digits below `b` lie in `[0, b)`. -/
private lemma coeff_ofDigits {b : ℕ} (hb : 0 < b) (L : List ℕ) (hL : ∀ d ∈ L, d < b) (i : ℕ) :
    0 ≤ (Nat.ofDigits (X : ℤ[X]) L).coeff i ∧ (Nat.ofDigits (X : ℤ[X]) L).coeff i < b := by
  induction L generalizing i with
  | nil => simpa [Nat.ofDigits] using hb
  | cons d L ih =>
    have hd := hL d List.mem_cons_self
    have ih' := ih fun x hx => hL x (List.mem_cons_of_mem d hx)
    rw [show Nat.ofDigits (X : ℤ[X]) (d :: L) = (d : ℤ[X]) + X * Nat.ofDigits X L from rfl]
    cases i with
    | zero =>
      simp only [coeff_add, coeff_natCast_ite, ite_true, mul_coeff_zero, coeff_X_zero, zero_mul,
        add_zero]
      exact ⟨by positivity, by exact_mod_cast hd⟩
    | succ i =>
      simp only [coeff_add, coeff_natCast_ite, coeff_X_mul]
      simpa using ih' i

/-- Evaluating the digit polynomial at the base recovers the number. -/
private lemma eval_ofDigits (b : ℕ) (L : List ℕ) :
    (Nat.ofDigits (X : ℤ[X]) L).eval (b : ℤ) = (Nat.ofDigits b L : ℕ) := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih =>
    rw [show Nat.ofDigits (X : ℤ[X]) (d :: L) = (d : ℤ[X]) + X * Nat.ofDigits X L from rfl,
      Nat.ofDigits_cons, eval_add, eval_mul, eval_X, eval_natCast, ih]
    push_cast
    ring

/-- **Cohn's irreducibility criterion** (for bases `b ≥ 3`): if `p` is a prime number, then the
polynomial whose coefficients are the base-`b` digits of `p` is irreducible in `ℤ[X]`. -/
theorem irreducible_ofDigits {b p : ℕ} (hb : 3 ≤ b) (hp : p.Prime) :
    Irreducible (Nat.ofDigits (X : ℤ[X]) (Nat.digits b p)) := by
  apply irreducible_of_prime_eval (b := (b : ℤ)) (by exact_mod_cast hb)
  · intro i
    exact coeff_ofDigits (by omega) _ (fun d hd => Nat.digits_lt_base (by omega) hd) i
  · rw [eval_ofDigits, Nat.ofDigits_digits]
    exact Nat.prime_iff_prime_int.mp hp

/-- **Cohn's irreducibility criterion**, original form: the decimal digits of a prime number are
the coefficients of an irreducible polynomial. -/
theorem irreducible_ofDigits_ten {p : ℕ} (hp : p.Prime) :
    Irreducible (Nat.ofDigits (X : ℤ[X]) (Nat.digits 10 p)) :=
  irreducible_ofDigits (by norm_num) hp

/-- Example: `1997` is prime, so `X³ + 9 X² + 9 X + 7` is irreducible over `ℤ`. -/
example : Irreducible (X ^ 3 + 9 * X ^ 2 + 9 * X + 7 : ℤ[X]) := by
  have h := irreducible_ofDigits_ten (p := 1997) (by norm_num)
  have e : Nat.ofDigits (X : ℤ[X]) (Nat.digits 10 1997) = X ^ 3 + 9 * X ^ 2 + 9 * X + 7 := by
    norm_num [Nat.ofDigits]
    ring
  rwa [e] at h

end Cohn
