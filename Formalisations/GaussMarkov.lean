/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The Gauss–Markov theorem (matrix form)

In the linear regression model `y = X β + ε`, where the errors `ε` have mean zero, equal variance
`σ²` and are uncorrelated, a *linear estimator* of `β` is `C y` for some matrix `C`. It is
*unbiased* (correct on average, whatever `β` is) exactly when `C X = 1`, and its covariance
matrix is then `σ² • C Cᵀ`. The ordinary least squares (OLS) estimator is the choice
`C = (Xᵀ X)⁻¹ Xᵀ`.

The **Gauss–Markov theorem** says OLS is the *best linear unbiased estimator*: for every unbiased
`C`, the matrix `C Cᵀ - B Bᵀ` (with `B` the OLS matrix) is positive semidefinite. Equivalently,
for every vector `v`, the linear combination `v ⬝ᵥ β` is estimated with the least variance by OLS.

This file proves the matrix-algebra statement, which is the mathematical content of the theorem.
The probabilistic wrapper (that `C X = 1` means unbiased and `σ² • C Cᵀ` is the covariance) is
taken as the standard modelling and is not formalised here.

## Main definitions

* `GaussMarkov.ols X`: the OLS matrix `(Xᵀ X)⁻¹ Xᵀ`.

## Main results

* `GaussMarkov.ols_mul`: OLS is unbiased, `ols X * X = 1`.
* `GaussMarkov.ols_mul_transpose`: its covariance factor is `(Xᵀ X)⁻¹`.
* `GaussMarkov.mul_transpose_eq_add`: `C Cᵀ = B Bᵀ + (C - B) (C - B)ᵀ` for unbiased `C`.
* `GaussMarkov.gauss_markov`: **Gauss–Markov theorem**, `v ⬝ᵥ B Bᵀ v ≤ v ⬝ᵥ C Cᵀ v`.
* `GaussMarkov.eq_ols_of_forall_eq`: uniqueness: an unbiased `C` attaining equality for all `v`
  is the OLS matrix.
-/

open Matrix

namespace GaussMarkov

variable {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]

/-- The ordinary least squares matrix `(Xᵀ X)⁻¹ Xᵀ` of a design matrix `X`. -/
noncomputable def ols (X : Matrix n k ℝ) : Matrix k n ℝ := (Xᵀ * X)⁻¹ * Xᵀ

variable {X : Matrix n k ℝ}

/-- OLS is unbiased. -/
theorem ols_mul (hX : IsUnit (Xᵀ * X).det) : ols X * X = 1 := by
  rw [ols, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hX]

theorem ols_transpose (X : Matrix n k ℝ) : (ols X)ᵀ = X * (Xᵀ * X)⁻¹ := by
  rw [ols, transpose_mul, transpose_transpose, Matrix.transpose_nonsing_inv, transpose_mul,
    transpose_transpose]

/-- The covariance factor of OLS is `(Xᵀ X)⁻¹`. -/
theorem ols_mul_transpose (hX : IsUnit (Xᵀ * X).det) : ols X * (ols X)ᵀ = (Xᵀ * X)⁻¹ := by
  rw [ols_transpose, ols, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X, Matrix.mul_nonsing_inv _ hX,
    Matrix.mul_one]

/-- For an unbiased linear estimator `C`, the difference `C - ols X` is orthogonal to OLS. -/
theorem sub_ols_mul_transpose (hX : IsUnit (Xᵀ * X).det) {C : Matrix k n ℝ} (hC : C * X = 1) :
    (C - ols X) * (ols X)ᵀ = 0 := by
  rw [Matrix.sub_mul, ols_mul_transpose hX, ols_transpose, ← Matrix.mul_assoc, hC, Matrix.one_mul,
    sub_self]

/-- Decomposition of the covariance factor of an unbiased linear estimator. -/
theorem mul_transpose_eq_add (hX : IsUnit (Xᵀ * X).det) {C : Matrix k n ℝ} (hC : C * X = 1) :
    C * Cᵀ = ols X * (ols X)ᵀ + (C - ols X) * (C - ols X)ᵀ := by
  have h1 := sub_ols_mul_transpose hX hC
  have h2 : ols X * (C - ols X)ᵀ = 0 := by
    have := congrArg transpose h1
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  have hC' : C = ols X + (C - ols X) := by abel
  conv_lhs => rw [hC', transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h1, h2]
  abel

omit [DecidableEq k] in
/-- `v ⬝ᵥ D Dᵀ v` is a sum of squares. -/
private lemma dotProduct_mul_transpose_mulVec (D : Matrix k n ℝ) (v : k → ℝ) :
    v ⬝ᵥ ((D * Dᵀ) *ᵥ v) = (v ᵥ* D) ⬝ᵥ (v ᵥ* D) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

/-- **Gauss–Markov theorem**: among all unbiased linear estimators `C` (those with `C * X = 1`),
the ordinary least squares estimator has the smallest covariance, in the sense that
`C Cᵀ - B Bᵀ` is positive semidefinite, where `B = ols X`. -/
theorem gauss_markov (hX : IsUnit (Xᵀ * X).det) {C : Matrix k n ℝ} (hC : C * X = 1)
    (v : k → ℝ) : v ⬝ᵥ ((ols X * (ols X)ᵀ) *ᵥ v) ≤ v ⬝ᵥ ((C * Cᵀ) *ᵥ v) := by
  rw [mul_transpose_eq_add hX hC, Matrix.add_mulVec, dotProduct_add,
    dotProduct_mul_transpose_mulVec (C - ols X)]
  have : 0 ≤ (v ᵥ* (C - ols X)) ⬝ᵥ (v ᵥ* (C - ols X)) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

/-- Uniqueness in the Gauss–Markov theorem: an unbiased linear estimator whose covariance agrees
with that of OLS in every direction is the OLS estimator. -/
theorem eq_ols_of_forall_eq (hX : IsUnit (Xᵀ * X).det) {C : Matrix k n ℝ} (hC : C * X = 1)
    (h : ∀ v : k → ℝ, v ⬝ᵥ ((C * Cᵀ) *ᵥ v) = v ⬝ᵥ ((ols X * (ols X)ᵀ) *ᵥ v)) : C = ols X := by
  rw [← sub_eq_zero]
  ext i j
  have hi := h (Pi.single i 1)
  rw [mul_transpose_eq_add hX hC, Matrix.add_mulVec, dotProduct_add,
    dotProduct_mul_transpose_mulVec (C - ols X)] at hi
  have hzero : (Pi.single i 1 ᵥ* (C - ols X)) ⬝ᵥ (Pi.single i 1 ᵥ* (C - ols X)) = 0 := by
    linarith
  have hrow : ∀ j, (Pi.single i (1 : ℝ) ᵥ* (C - ols X)) j = (C - ols X) i j := by
    intro j
    simp [vecMul, dotProduct, Pi.single_apply]
  have hsum : ∑ j, (C - ols X) i j * (C - ols X) i j = 0 := by
    simpa [dotProduct, hrow] using hzero
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg ((C - ols X) i j)).mp hsum
    j (Finset.mem_univ j)
  simpa using mul_self_eq_zero.mp this

end GaussMarkov
