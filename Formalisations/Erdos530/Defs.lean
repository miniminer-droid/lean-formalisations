/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find

/-!
# Erdős Problem 530: definitions

*Reference:* [erdosproblems.com/530](https://www.erdosproblems.com/530)

A set of numbers is a *Sidon set* if all sums of two of its elements are different, apart from
`a + b = b + a`.  Let `ℓ(N)` be the largest `k` such that **every** set of `N` real numbers contains
a Sidon subset with `k` elements.

The definitions below are the ones used for this problem in the `formal-conjectures` library of
Google DeepMind (`FormalConjectures/ErdosProblems/530.lean`, and `IsSidon` from
`FormalConjecturesForMathlib/Combinatorics/Basic.lean`), restated here so that this folder only
depends on Mathlib.  (There `IsSidon` is written with the binder notation `∀ᵉ`, which unfolds to
the statement below.)
-/

namespace Erdos530

/-- A Sidon set is a set such that all pairwise sums of elements are distinct apart from
coincidences forced by the commutativity of addition. -/
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

theorem IsSidon.subset {α : Type*} [AddCommMonoid α] {A B : Set α} (hB : IsSidon B)
    (hAB : A ⊆ B) : IsSidon A :=
  fun i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ h => hB i₁ (hAB hi₁) j₁ (hAB hj₁) i₂ (hAB hi₂) j₂ (hAB hj₂) h

/-- `A` contains a Sidon subset of cardinality exactly `k`. -/
def HasSidonSubsetOfCard (A : Finset ℝ) (k : ℕ) : Prop :=
  ∃ S : Finset ℝ, S ⊆ A ∧ IsSidon (S : Set ℝ) ∧ S.card = k

/-- Every `N`-element finite set of reals contains a Sidon subset of cardinality `k`. -/
def UniformSidonSubsetSize (N k : ℕ) : Prop :=
  ∀ A : Finset ℝ, A.card = N → HasSidonSubsetOfCard A k

/-- The largest `k` such that every `N`-element finite set of reals contains a Sidon subset of
cardinality `k`. -/
noncomputable def ell (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (UniformSidonSubsetSize N) N

/-- `A` is an arithmetic progression with `N` terms: `A = {a, a + δ, …, a + (N - 1) δ}` for some
real numbers `a` and `δ`.  (This definition is not part of the statement of the problem; it is
used to say which sets are the worst ones.) -/
def IsAPOfLength (A : Finset ℝ) (N : ℕ) : Prop :=
  ∃ a δ : ℝ, A = (Finset.range N).image fun i : ℕ => a + i * δ

end Erdos530
