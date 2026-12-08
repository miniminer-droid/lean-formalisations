/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Set.Card
import Mathlib.Order.Monotone.Basic

/-!
# The Lambek–Moser theorem

The Lambek–Moser theorem (J. Lambek and L. Moser, 1954) describes every way of splitting the
natural numbers into two infinite sets. Given a non-decreasing unbounded function `f : ℕ → ℕ`,
define its *dual* `f*` by letting `f* j` be the number of `i` with `f i ≤ j`. Then every natural
number is of exactly one of the two forms `f i + i` and `f* j + j`. Conversely, every partition
of `ℕ` into two infinite sets arises in this way.

We index everything from `0`. The textbook statement, with sequences indexed from `1` taking
values in the positive integers, is obtained by shifting both indices and values by one; under
this shift the textbook definition `f*(n) = #{m | f(m) < n}` becomes ours.

This generalises Rayleigh's theorem on Beatty sequences (`Mathlib.NumberTheory.Rayleigh`).

## Main definitions

* `LambekMoser.dual f`: the dual `f*` of `f`, defined as the least `i` with `j < f i`.

## Main results

Throughout, `f` is monotone and unbounded.

* `LambekMoser.lt_dual_iff`: `i < f* j ↔ f i ≤ j`, a Galois-style characterisation of the dual.
* `LambekMoser.dual_eq_ncard`: `f* j` is the number of `i` with `f i ≤ j`.
* `LambekMoser.dual_dual`: taking the dual twice gives back `f`.
* `LambekMoser.add_ne_dual_add`: no number is both of the form `f i + i` and `f* j + j`.
* `LambekMoser.exists_add_eq_or_exists_dual_add_eq`: every number is of one of the two forms.
* `LambekMoser.isCompl_range`: **Lambek–Moser theorem**, the sets `{f i + i}` and `{f* j + j}`
  are complementary.
* `LambekMoser.exists_of_infinite`: **converse**, every set `s` with `s` and `sᶜ` infinite is
  `{f i + i}` for some monotone unbounded `f`, and then `sᶜ = {f* j + j}`.
-/

namespace LambekMoser

/-- The Lambek–Moser dual `f*` of a function `f : ℕ → ℕ`: `dual f j` is the least `i` such that
`j < f i` (and `0` if there is none). For monotone unbounded `f` this is the number of `i` with
`f i ≤ j`, see `LambekMoser.dual_eq_ncard`. -/
noncomputable def dual (f : ℕ → ℕ) (j : ℕ) : ℕ := sInf {i | j < f i}

variable {f : ℕ → ℕ}

/-- The defining property of the dual: `i < f* j ↔ f i ≤ j`. -/
theorem lt_dual_iff (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) {i j : ℕ} :
    i < dual f j ↔ f i ≤ j := by
  constructor
  · intro h
    exact not_lt.mp (Nat.notMem_of_lt_sInf h)
  · intro h
    by_contra hcon
    have hmem : dual f j ∈ {i | j < f i} := Nat.sInf_mem (hf' j)
    have : j < f i := lt_of_lt_of_le hmem (hf (not_lt.mp hcon))
    omega

/-- The defining property of the dual, contrapositive form: `f* j ≤ i ↔ j < f i`. -/
theorem dual_le_iff (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) {i j : ℕ} :
    dual f j ≤ i ↔ j < f i := by
  rw [← not_lt, lt_dual_iff hf hf', not_le]

/-- The dual of a monotone unbounded function is monotone. -/
theorem dual_monotone (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) : Monotone (dual f) := by
  intro j j' hjj'
  rw [dual_le_iff hf hf']
  have : dual f j' ≤ dual f j' := le_rfl
  rw [dual_le_iff hf hf'] at this
  omega

/-- The dual of a monotone unbounded function is unbounded. -/
theorem dual_unbounded (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) (i : ℕ) :
    ∃ j, i < dual f j :=
  ⟨f i, (lt_dual_iff hf hf').mpr le_rfl⟩

/-- Taking the dual twice gives back the original function. -/
theorem dual_dual (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) : dual (dual f) = f := by
  ext i
  apply le_antisymm
  · exact Nat.sInf_le ((lt_dual_iff hf hf').mpr le_rfl)
  · have hmem : dual (dual f) i ∈ {j | i < dual f j} := Nat.sInf_mem (dual_unbounded hf hf' i)
    exact (lt_dual_iff hf hf').mp hmem

/-- The dual counts: `f* j` is the number of `i` with `f i ≤ j`. -/
theorem dual_eq_ncard (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) (j : ℕ) :
    dual f j = {i | f i ≤ j}.ncard := by
  have : {i | f i ≤ j} = Set.Iio (dual f j) := by
    ext i
    simp [lt_dual_iff hf hf']
  rw [this, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]

/-- If `f` is monotone then `i ↦ f i + i` is strictly increasing. -/
theorem strictMono_add (hf : Monotone f) : StrictMono fun i => f i + i :=
  hf.add_strictMono strictMono_id

/-- No natural number is both of the form `f i + i` and of the form `f* j + j`. -/
theorem add_ne_dual_add (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) (i j : ℕ) :
    f i + i ≠ dual f j + j := by
  intro h
  rcases le_or_gt (f i) j with h1 | h1
  · have := (lt_dual_iff hf hf').mpr h1
    omega
  · have := (dual_le_iff hf hf').mpr h1
    omega

/-- Every natural number is of the form `f i + i` or of the form `f* j + j`. -/
theorem exists_add_eq_or_exists_dual_add_eq (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) (N : ℕ) :
    (∃ i, f i + i = N) ∨ ∃ j, dual f j + j = N := by
  by_contra! h
  obtain ⟨h₁, h₂⟩ := h
  -- Let `i` be the least index with `N < f i + i`.
  have hex : ∃ i, N < f i + i := ⟨N + 1, by omega⟩
  classical
  obtain ⟨i, hi, hmin⟩ : ∃ i, N < f i + i ∧ ∀ i' < i, f i' + i' ≤ N :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i' h' => not_lt.mp (Nat.find_min hex h')⟩
  have hiN : i ≤ N := by
    by_contra hc
    have := hmin N (by omega)
    have := h₁ N
    omega
  -- Then `f* (N - i) = i`, so `N = f* (N - i) + (N - i)`.
  apply h₂ (N - i)
  have hdual : dual f (N - i) = i := by
    apply le_antisymm
    · rw [dual_le_iff hf hf']
      omega
    · rcases Nat.eq_zero_or_pos i with h0 | h0
      · omega
      · have h3 := hmin (i - 1) (by omega)
        have h4 := h₁ (i - 1)
        have := (lt_dual_iff hf hf').mpr (show f (i - 1) ≤ N - i by omega)
        omega
  omega

/-- **Lambek–Moser theorem**: for a monotone unbounded `f : ℕ → ℕ` with dual `f*`, the sets
`{f i + i}` and `{f* j + j}` partition the natural numbers. -/
theorem isCompl_range (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) :
    IsCompl (Set.range fun i => f i + i) (Set.range fun j => dual f j + j) := by
  rw [isCompl_iff]
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    exact add_ne_dual_add hf hf' i j hj.symm
  · rw [codisjoint_iff_le_sup]
    intro N _
    rcases exists_add_eq_or_exists_dual_add_eq hf hf' N with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨i, hi⟩
    · exact Or.inr ⟨j, hj⟩

/-- **Lambek–Moser theorem**, complement form: the numbers of the form `f* j + j` are exactly
those that are not of the form `f i + i`. -/
theorem range_dual_add (hf : Monotone f) (hf' : ∀ j, ∃ i, j < f i) :
    (Set.range fun j => dual f j + j) = (Set.range fun i => f i + i)ᶜ :=
  (isCompl_range hf hf').compl_eq.symm

/-- **Converse of the Lambek–Moser theorem**: every partition of `ℕ` into two infinite sets `s`
and `sᶜ` arises from a monotone unbounded function `f` and its dual. -/
theorem exists_of_infinite {s : Set ℕ} (hs : s.Infinite) (hs' : sᶜ.Infinite) :
    ∃ f : ℕ → ℕ, Monotone f ∧ (∀ j, ∃ i, j < f i) ∧
      (Set.range fun i => f i + i) = s ∧ (Set.range fun j => dual f j + j) = sᶜ := by
  -- `F` enumerates `s` in increasing order, and `f i = F i - i`.
  set F : ℕ → ℕ := Nat.nth (· ∈ s) with hF
  have hsF : StrictMono F := Nat.nth_strictMono hs
  have hrange : Set.range F = s := Nat.range_nth_of_infinite hs
  have hle : ∀ i, i ≤ F i := fun i => hsF.le_apply
  have hmono : Monotone fun i => F i - i := by
    apply monotone_nat_of_le_succ
    intro i
    have := hsF (Nat.lt_succ_self i)
    have := hle i
    simp only [Nat.succ_eq_add_one] at *
    omega
  have hadd : (fun i => F i - i + i) = F := by
    ext i
    have := hle i
    omega
  have hunb : ∀ j, ∃ i, j < F i - i := by
    -- It suffices to show the values `F i - i` are unbounded, by induction on the bound.
    suffices h : ∀ j, ∃ i, j ≤ F i - i from fun j => (h (j + 1)).imp fun i hi => by omega
    intro j
    induction j with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨i, hi⟩ := ih
      -- Pick `N ∉ s` above `F i`, and the first `k` with `N < F k`: there `F` jumps a gap.
      obtain ⟨N, hN, hNi⟩ := hs'.exists_gt (F i)
      have hex : ∃ k, N < F k := ⟨N + 1, by have := hle (N + 1); omega⟩
      classical
      obtain ⟨k, hk, hkmin⟩ : ∃ k, N < F k ∧ ∀ k' < k, F k' ≤ N :=
        ⟨Nat.find hex, Nat.find_spec hex, fun k' h' => not_lt.mp (Nat.find_min hex h')⟩
      have hik : i < k := by
        by_contra hc
        have := hsF.monotone (not_lt.mp hc)
        omega
      refine ⟨k, ?_⟩
      have h1 : F (k - 1) ≤ N := hkmin (k - 1) (by omega)
      have h2 : F (k - 1) ≠ N := by
        intro heq
        exact hN (hrange ▸ ⟨k - 1, heq⟩)
      have h3 : F i - i ≤ F (k - 1) - (k - 1) := hmono (show i ≤ k - 1 by omega)
      have := hle (k - 1)
      have := hle i
      omega
  refine ⟨fun i => F i - i, hmono, hunb, ?_, ?_⟩
  · rw [hadd, hrange]
  · rw [range_dual_add hmono hunb, hadd, hrange]

/-! ### A sanity check

For `f = id` the two sets are the even and the odd numbers. -/

/-- The dual of the identity function is the successor function. -/
theorem dual_id (j : ℕ) : dual id j = j + 1 := by
  have hf : Monotone (id : ℕ → ℕ) := monotone_id
  have hf' : ∀ j : ℕ, ∃ i, j < id i := fun j => ⟨j + 1, Nat.lt_succ_self j⟩
  apply le_antisymm
  · exact (dual_le_iff hf hf').mpr (Nat.lt_succ_self j)
  · exact (lt_dual_iff hf hf').mpr le_rfl

/-- The even and the odd numbers partition `ℕ`, as an instance of the Lambek–Moser theorem. -/
example : IsCompl (Set.range fun i : ℕ => i + i) (Set.range fun j : ℕ => j + 1 + j) := by
  have h := isCompl_range (f := id) monotone_id fun j => ⟨j + 1, Nat.lt_succ_self j⟩
  simpa [dual_id] using h

end LambekMoser
