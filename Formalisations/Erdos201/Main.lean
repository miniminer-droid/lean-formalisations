/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.Lattice.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Formalisations.Erdos201.Trees.Assembly
import Formalisations.Erdos201.Upper

/-!
# Erdős Problem 201: the first values of Riddell's function (partial results)

*Reference:* [erdosproblems.com/201](https://www.erdosproblems.com/201)

Let `G₃(N)` be the largest `m` such that **every** set of `N` integers contains `m` elements with
no three in arithmetic progression, and let `R₃(N)` be the size of the largest subset of
`{1, …, N}` with no three in arithmetic progression (`rothNumberNat N` in Mathlib).  Clearly
`G₃(N) ≤ R₃(N)`.  Erdős asks to determine `G_k(N)`, to compare it with `R_k(N)`, and in particular
whether `R₃(N) / G₃(N) → 1`.  **The problem is open, and nothing in this file changes that.**

What is proved here is the exact value of `G₃(N)` for `N ≤ 13`:

| `N`     | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---------|---|---|---|---|---|---|---|---|---|----|----|----|----|----|----|----|
| `G₃(N)` | 1 | 2 | 2 | 3 | 3 | 4 | 4 | 4 | 5 | 5  | 5  | 6  | 6  | 6 or 7 | 6 or 7 | 6 or 7 |
| `R₃(N)` | 1 | 2 | 2 | 3 | 4 | 4 | 4 | 4 | 5 | 5  | 6  | 6  | 7  | 8  | 8  | 8  |

The values `G₃(5) = 3` and `G₃(14) ≤ 7` are due to Riddell (see Erdős, *Problems and results on
combinatorial number theory*, 1973, where the function is defined for sets of real numbers).  We
do not know of a source for the other values in the first row.

## Main statements

* `G`: the definition for sets of integers (as on erdosproblems.com), as the minimum of Mathlib's
  `addRothNumber A` over all sets `A` of `N` integers; `le_G_iff` restates it in words.
  `GReal` is the same for sets of real numbers (Riddell's original definition).
* `G_one`, …, `G_thirteen` (collected in `G_values`): the values in the table.
* `G_bounds_14_16`: `6 ≤ G N ≤ 7` for `14 ≤ N ≤ 16`.
* `G_le_rothNumberNat`, `G_eq_rothNumberNat`, `G_lt_rothNumberNat`: the comparison with `R₃`.
  Riddell's function is strictly smaller than `R₃` at `N = 5, 11, 13, 14, 15, 16` and equal to it
  for the other `N ≤ 12`.
* `GReal_values`, `GReal_bounds_14_16`, `GReal_eq_G`: the same values for sets of real numbers.

## How the proofs work

*Upper bounds* are explicit sets: for example every 6 elements of
`{0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18}` contain a three-term progression.  This is checked by a
verified exhaustive search (`Upper.lean`).

*Lower bounds* (`6 ≤ G 12` is the hard one) are proved by a case analysis over all possible
configurations `x₀ < x₁ < … < x_{N-1}` of real numbers: choose `k` of the indices; either no three
of the chosen points are in progression, or one of the triples is, which gives a linear equation
and a smaller family of configurations, where a new choice is made.  The case trees were found by
a computer search (`search/tree_search.cpp`) and are checked by a program run by the Lean kernel
(`Checker.lean`), which is proved correct in `Soundness.lean`.  The tree for `N = 12` has 6186
cases after using the symmetry which reverses the order of the points.
-/

namespace Erdos201

open Finset

/-! ### Riddell's function -/

/-- **Riddell's function** for subsets of `α`: the minimum, over all sets `A` of `N` elements of
`α`, of the size of the largest subset of `A` with no three-term arithmetic progression. -/
noncomputable def riddell (α : Type*) [DecidableEq α] [AddMonoid α] (N : ℕ) : ℕ :=
  sInf {m | ∃ A : Finset α, A.card = N ∧ addRothNumber A = m}

/-- **Riddell's function** `G₃(N)` for sets of integers, as on erdosproblems.com: the largest `k`
such that every set of `N` integers contains `k` elements with no three in arithmetic progression
(see `le_G_iff`). -/
noncomputable def G (N : ℕ) : ℕ := riddell ℤ N

/-- Riddell's function for sets of real numbers (Riddell's original definition): the largest `k`
such that every set of `N` real numbers contains `k` elements with no three in arithmetic
progression (see `le_GReal_iff`). -/
noncomputable def GReal (N : ℕ) : ℕ := riddell ℝ N

section Generic

variable {α : Type*} [DecidableEq α] [AddMonoid α]

theorem riddell_le_addRothNumber {N : ℕ} {A : Finset α} (hA : A.card = N) :
    riddell α N ≤ addRothNumber A :=
  Nat.sInf_le ⟨A, hA, rfl⟩

/-- The minimum in the definition of `riddell` is attained. -/
theorem exists_addRothNumber_eq_riddell {N : ℕ} (hex : ∃ A : Finset α, A.card = N) :
    ∃ A : Finset α, A.card = N ∧ addRothNumber A = riddell α N := by
  obtain ⟨A, hA⟩ := hex
  exact Nat.sInf_mem (s := {m | ∃ A : Finset α, A.card = N ∧ addRothNumber A = m})
    ⟨addRothNumber A, A, hA, rfl⟩

theorem le_riddell_iff_addRothNumber {N k : ℕ} (hex : ∃ A : Finset α, A.card = N) :
    k ≤ riddell α N ↔ ∀ A : Finset α, A.card = N → k ≤ addRothNumber A := by
  constructor
  · intro h A hA
    exact h.trans (riddell_le_addRothNumber hA)
  · intro h
    obtain ⟨A, hA, e⟩ := exists_addRothNumber_eq_riddell hex
    rw [← e]
    exact h A hA

/-- `k ≤ riddell α N` if and only if every set of `N` elements of `α` contains `k` elements with no
three in arithmetic progression. -/
theorem le_riddell_iff {N k : ℕ} (hex : ∃ A : Finset α, A.card = N) :
    k ≤ riddell α N ↔
      ∀ A : Finset α, A.card = N → ∃ B ⊆ A, B.card = k ∧ ThreeAPFree (B : Set α) := by
  rw [le_riddell_iff_addRothNumber hex]
  constructor
  · intro h A hA
    obtain ⟨t, htA, htcard, htfree⟩ := addRothNumber_spec A
    obtain ⟨B, hBt, hBk⟩ :=
      Finset.exists_subset_card_eq (by rw [htcard]; exact h A hA : k ≤ t.card)
    exact ⟨B, hBt.trans htA, hBk, ThreeAPFree.mono (Finset.coe_subset.mpr hBt) htfree⟩
  · intro h A hA
    obtain ⟨B, hBA, hBk, hfree⟩ := h A hA
    rw [← hBk]
    exact hfree.le_addRothNumber hBA

/-- Riddell's function is nondecreasing. -/
theorem riddell_mono (hex : ∀ N, ∃ A : Finset α, A.card = N) : Monotone (riddell α) := by
  refine monotone_nat_of_le_succ fun N => ?_
  rw [le_riddell_iff_addRothNumber (hex _)]
  intro A hA
  obtain ⟨A', hA'A, hA'⟩ := Finset.exists_subset_card_eq (by omega : N ≤ A.card)
  exact (riddell_le_addRothNumber hA').trans (addRothNumber.monotone hA'A)

omit [AddMonoid α] in
theorem exists_card_eq {c : ℕ → α} (hc : Function.Injective c) (N : ℕ) :
    ∃ A : Finset α, A.card = N :=
  ⟨((List.range N).map c).toFinset, by rw [card_map_toFinset hc List.nodup_range, List.length_range]⟩

/-- An upper bound for Riddell's function from the exhaustive search on an explicit set. -/
theorem riddell_le_of_maxFree (c : ℕ →+ α) (hc : Function.Injective c) {N m : ℕ} (l : List ℕ)
    (hl : l.Nodup) (hlen : l.length = N) (h : maxFree [] l ≤ m) : riddell α N ≤ m :=
  (riddell_le_addRothNumber (by rw [card_map_toFinset hc hl, hlen])).trans
    ((addRothNumber_le_maxFree c hc l).trans h)

end Generic

/-! ### Integers and real numbers -/

theorem exists_card_eq_int (N : ℕ) : ∃ A : Finset ℤ, A.card = N :=
  exists_card_eq (c := (Nat.cast : ℕ → ℤ)) Nat.cast_injective N

theorem exists_card_eq_real (N : ℕ) : ∃ A : Finset ℝ, A.card = N :=
  exists_card_eq (c := (Nat.cast : ℕ → ℝ)) Nat.cast_injective N

/-- `k ≤ G N` if and only if every set of `N` integers contains `k` elements with no three in
arithmetic progression. -/
theorem le_G_iff {N k : ℕ} :
    k ≤ G N ↔ ∀ A : Finset ℤ, A.card = N → ∃ B ⊆ A, B.card = k ∧ ThreeAPFree (B : Set ℤ) :=
  le_riddell_iff (exists_card_eq_int N)

/-- `k ≤ GReal N` if and only if every set of `N` real numbers contains `k` elements with no three
in arithmetic progression. -/
theorem le_GReal_iff {N k : ℕ} :
    k ≤ GReal N ↔ ∀ A : Finset ℝ, A.card = N → ∃ B ⊆ A, B.card = k ∧ ThreeAPFree (B : Set ℝ) :=
  le_riddell_iff (exists_card_eq_real N)

theorem G_le_addRothNumber {N : ℕ} {A : Finset ℤ} (hA : A.card = N) : G N ≤ addRothNumber A :=
  riddell_le_addRothNumber hA

/-- Riddell's function is nondecreasing. -/
theorem G_mono : Monotone G := riddell_mono exists_card_eq_int

theorem GReal_mono : Monotone GReal := riddell_mono exists_card_eq_real

theorem G_zero : G 0 = 0 :=
  Nat.le_zero.mp ((G_le_addRothNumber (A := ∅) rfl).trans addRothNumber_empty.le)

theorem GReal_zero : GReal 0 = 0 :=
  Nat.le_zero.mp ((riddell_le_addRothNumber (α := ℝ) (A := ∅) rfl).trans addRothNumber_empty.le)

/-- `G₃(N) ≤ R₃(N)`: the set `{0, …, N - 1}` is one of the sets of `N` integers. -/
theorem G_le_rothNumberNat (N : ℕ) : G N ≤ rothNumberNat N := by
  have h1 : G N ≤ addRothNumber (((List.range N).map (Nat.cast : ℕ → ℤ)).toFinset) :=
    G_le_addRothNumber
      (by rw [card_map_toFinset Nat.cast_injective List.nodup_range, List.length_range])
  refine h1.trans ?_
  obtain ⟨t, hts, hcard, hfree⟩ :=
    addRothNumber_spec (((List.range N).map (Nat.cast : ℕ → ℤ)).toFinset)
  rw [← hcard]
  have ht : t = ((Finset.range N).filter (fun n : ℕ => (n : ℤ) ∈ t)).map Nat.castEmbedding := by
    ext z
    simp only [mem_map, mem_filter, mem_range, Nat.castEmbedding_apply]
    constructor
    · intro hz
      have := hts hz
      rw [List.mem_toFinset, List.mem_map] at this
      obtain ⟨n, hn, rfl⟩ := this
      exact ⟨n, ⟨List.mem_range.mp hn, hz⟩, rfl⟩
    · rintro ⟨n, ⟨_, hn⟩, rfl⟩
      exact hn
  rw [ht, Finset.card_map]
  refine ThreeAPFree.le_rothNumberNat _ ?_ (fun x hx => mem_range.mp (mem_filter.mp hx).1) rfl
  intro a ha b hb c hc habc
  have ha' := (mem_filter.mp (mem_coe.mp ha)).2
  have hb' := (mem_filter.mp (mem_coe.mp hb)).2
  have hc' := (mem_filter.mp (mem_coe.mp hc)).2
  have := hfree (mem_coe.mpr ha') (mem_coe.mpr hb') (mem_coe.mpr hc') (by omega)
  omega

/-! ### Certificates -/

/-- A certificate for the lower bound `k ≤ G₃(N)`: a checked case tree for some `N' ≤ N`. -/
def Lower (N k : ℕ) : Prop := ∃ N' ≤ N, ValidAt N' k []

/-- A certificate for the upper bound `G₃(N) ≤ k`: an explicit set of `N` natural numbers on which
the exhaustive search finds no more than `k` elements without a three-term progression. -/
def Upper (N k : ℕ) : Prop := ∃ l : List ℕ, l.Nodup ∧ l.length = N ∧ maxFree [] l ≤ k

theorem Lower.le_G {N k : ℕ} (h : Lower N k) : k ≤ G N := by
  obtain ⟨N', hN', hv⟩ := h
  refine le_trans ?_ (G_mono hN')
  rw [le_G_iff]
  intro A hA
  exact exists_threeAPFree_of_validAt (fun z : ℤ => (z : ℝ)) Int.cast_strictMono
    (fun a b c habc => by
      have := congrArg (Int.cast : ℤ → ℝ) habc
      push_cast at this
      linarith) hv A hA

theorem Lower.le_GReal {N k : ℕ} (h : Lower N k) : k ≤ GReal N := by
  obtain ⟨N', hN', hv⟩ := h
  refine le_trans ?_ (GReal_mono hN')
  rw [le_GReal_iff]
  intro A hA
  exact exists_threeAPFree_of_validAt id strictMono_id
    (fun a b c habc => by simp only [id]; linarith) hv A hA

theorem Upper.G_le {N k : ℕ} (h : Upper N k) : G N ≤ k := by
  obtain ⟨l, hl, hlen, hm⟩ := h
  exact riddell_le_of_maxFree (Nat.castAddMonoidHom ℤ) Nat.cast_injective l hl hlen hm

theorem Upper.GReal_le {N k : ℕ} (h : Upper N k) : GReal N ≤ k := by
  obtain ⟨l, hl, hlen, hm⟩ := h
  exact riddell_le_of_maxFree (Nat.castAddMonoidHom ℝ) Nat.cast_injective l hl hlen hm

theorem rothNumberNat_le_of_maxFree {N m : ℕ} (h : maxFree [] (List.range N) ≤ m) :
    rothNumberNat N ≤ m := by
  rw [rothNumberNat_def, ← List.toFinset_range]
  exact (addRothNumber_toFinset_le_maxFree _).trans h

/-! The exhaustive searches, run by the Lean kernel. -/

theorem maxFree_range_1 : maxFree [] (List.range 1) ≤ 1 := by decide +kernel
theorem maxFree_range_2 : maxFree [] (List.range 2) ≤ 2 := by decide +kernel
theorem maxFree_range_3 : maxFree [] (List.range 3) ≤ 2 := by decide +kernel
theorem maxFree_range_4 : maxFree [] (List.range 4) ≤ 3 := by decide +kernel
theorem maxFree_range_6 : maxFree [] (List.range 6) ≤ 4 := by decide +kernel
theorem maxFree_range_7 : maxFree [] (List.range 7) ≤ 4 := by decide +kernel
theorem maxFree_range_8 : maxFree [] (List.range 8) ≤ 4 := by decide +kernel
theorem maxFree_range_9 : maxFree [] (List.range 9) ≤ 5 := by decide +kernel
theorem maxFree_range_10 : maxFree [] (List.range 10) ≤ 5 := by decide +kernel
theorem maxFree_range_12 : maxFree [] (List.range 12) ≤ 6 := by decide +kernel

/-- Every four elements of `{0, 1, 2, 3, 6}` contain a three-term progression. -/
theorem maxFree_example_5 : maxFree [] [0, 1, 2, 3, 6] ≤ 3 := by decide +kernel

/-- Every six elements of `{0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18}` contain a three-term
progression. -/
theorem maxFree_example_11 : maxFree [] [0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18] ≤ 5 := by
  decide +kernel

/-- Every seven elements of `{0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 18}` contain a three-term
progression. -/
theorem maxFree_example_13 :
    maxFree [] [0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 18] ≤ 6 := by
  decide +kernel

/-- Every eight elements of `{0, 1, …, 12, 15}` contain a three-term progression. -/
theorem maxFree_example_14 :
    maxFree [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15] ≤ 7 := by
  decide +kernel

/-- Every eight elements of `{0, 3, 5, 6, …, 16, 18}` contain a three-term progression. -/
theorem maxFree_example_15 :
    maxFree [] [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18] ≤ 7 := by
  decide +kernel

/-- Every eight elements of `{0, 3, 5, 6, …, 16, 18, 21}` contain a three-term progression. -/
theorem maxFree_example_16 :
    maxFree [] [0, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 21] ≤ 7 := by
  decide +kernel

/-- Riddell's own example for `N = 5`, as quoted by Erdős: every four elements of
`{1, 3, 4, 5, 7}` contain a three-term progression. -/
theorem maxFree_riddell_5 : maxFree [] [1, 3, 4, 5, 7] ≤ 3 := by decide +kernel

/-- Riddell's own example for `N = 14`, as quoted by Erdős: every eight elements of
`{0, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18}` contain a three-term progression. -/
theorem maxFree_riddell_14 :
    maxFree [] [0, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18] ≤ 7 := by
  decide +kernel

theorem upper_range {N k : ℕ} (h : maxFree [] (List.range N) ≤ k) : Upper N k :=
  ⟨List.range N, List.nodup_range, List.length_range, h⟩

theorem lower_1 : Lower 1 1 := ⟨1, le_rfl, validAt_1_1⟩
theorem lower_2 : Lower 2 2 := ⟨2, le_rfl, validAt_2_2⟩
theorem lower_3 : Lower 3 2 := ⟨2, by norm_num, validAt_2_2⟩
theorem lower_4 : Lower 4 3 := ⟨4, le_rfl, validAt_4_3⟩
theorem lower_5 : Lower 5 3 := ⟨4, by norm_num, validAt_4_3⟩
theorem lower_6 : Lower 6 4 := ⟨6, le_rfl, validAt_6_4⟩
theorem lower_7 : Lower 7 4 := ⟨6, by norm_num, validAt_6_4⟩
theorem lower_8 : Lower 8 4 := ⟨6, by norm_num, validAt_6_4⟩
theorem lower_9 : Lower 9 5 := ⟨9, le_rfl, validAt_9_5⟩
theorem lower_10 : Lower 10 5 := ⟨9, by norm_num, validAt_9_5⟩
theorem lower_11 : Lower 11 5 := ⟨9, by norm_num, validAt_9_5⟩
theorem lower_12 : Lower 12 6 := ⟨12, le_rfl, validAt_12_6⟩
theorem lower_13 : Lower 13 6 := ⟨12, by norm_num, validAt_12_6⟩

theorem upper_1 : Upper 1 1 := upper_range maxFree_range_1
theorem upper_2 : Upper 2 2 := upper_range maxFree_range_2
theorem upper_3 : Upper 3 2 := upper_range maxFree_range_3
theorem upper_4 : Upper 4 3 := upper_range maxFree_range_4
theorem upper_5 : Upper 5 3 := ⟨_, by decide, rfl, maxFree_example_5⟩
theorem upper_6 : Upper 6 4 := upper_range maxFree_range_6
theorem upper_7 : Upper 7 4 := upper_range maxFree_range_7
theorem upper_8 : Upper 8 4 := upper_range maxFree_range_8
theorem upper_9 : Upper 9 5 := upper_range maxFree_range_9
theorem upper_10 : Upper 10 5 := upper_range maxFree_range_10
theorem upper_11 : Upper 11 5 := ⟨_, by decide, rfl, maxFree_example_11⟩
theorem upper_12 : Upper 12 6 := upper_range maxFree_range_12
theorem upper_13 : Upper 13 6 := ⟨_, by decide, rfl, maxFree_example_13⟩
theorem upper_14 : Upper 14 7 := ⟨_, by decide, rfl, maxFree_example_14⟩
theorem upper_15 : Upper 15 7 := ⟨_, by decide, rfl, maxFree_example_15⟩
theorem upper_16 : Upper 16 7 := ⟨_, by decide, rfl, maxFree_example_16⟩

/-! ### The values of Riddell's function for `N ≤ 13` -/

theorem G_one : G 1 = 1 := le_antisymm upper_1.G_le lower_1.le_G
theorem G_two : G 2 = 2 := le_antisymm upper_2.G_le lower_2.le_G
theorem G_three : G 3 = 2 := le_antisymm upper_3.G_le lower_3.le_G
theorem G_four : G 4 = 3 := le_antisymm upper_4.G_le lower_4.le_G

/-- `G₃(5) = 3`, while `R₃(5) = 4` (Riddell). -/
theorem G_five : G 5 = 3 := le_antisymm upper_5.G_le lower_5.le_G

theorem G_six : G 6 = 4 := le_antisymm upper_6.G_le lower_6.le_G
theorem G_seven : G 7 = 4 := le_antisymm upper_7.G_le lower_7.le_G
theorem G_eight : G 8 = 4 := le_antisymm upper_8.G_le lower_8.le_G
theorem G_nine : G 9 = 5 := le_antisymm upper_9.G_le lower_9.le_G
theorem G_ten : G 10 = 5 := le_antisymm upper_10.G_le lower_10.le_G

/-- `G₃(11) = 5`, while `R₃(11) = 6`. -/
theorem G_eleven : G 11 = 5 := le_antisymm upper_11.G_le lower_11.le_G

/-- `G₃(12) = 6`: every set of 12 integers contains 6 with no three in arithmetic progression. -/
theorem G_twelve : G 12 = 6 := le_antisymm upper_12.G_le lower_12.le_G

/-- `G₃(13) = 6`, while `R₃(13) = 7`. -/
theorem G_thirteen : G 13 = 6 := le_antisymm upper_13.G_le lower_13.le_G

/-- **The values of Riddell's function `G₃(N)` for `N ≤ 13`.** -/
theorem G_values :
    G 1 = 1 ∧ G 2 = 2 ∧ G 3 = 2 ∧ G 4 = 3 ∧ G 5 = 3 ∧ G 6 = 4 ∧ G 7 = 4 ∧ G 8 = 4 ∧ G 9 = 5 ∧
      G 10 = 5 ∧ G 11 = 5 ∧ G 12 = 6 ∧ G 13 = 6 :=
  ⟨G_one, G_two, G_three, G_four, G_five, G_six, G_seven, G_eight, G_nine, G_ten, G_eleven,
    G_twelve, G_thirteen⟩

/-- For `14 ≤ N ≤ 16`, Riddell's function is `6` or `7`. -/
theorem G_bounds_14_16 {N : ℕ} (h14 : 14 ≤ N) (h16 : N ≤ 16) : 6 ≤ G N ∧ G N ≤ 7 :=
  ⟨Lower.le_G ⟨12, by omega, validAt_12_6⟩, (G_mono h16).trans upper_16.G_le⟩

/-- `G₃(14) ≤ 7` (Riddell); here the set `{0, 1, …, 12, 15}` is used. -/
theorem G_fourteen_le : G 14 ≤ 7 := upper_14.G_le

/-! ### Comparison with `R₃(N)` -/

/-- `G₃(N) = R₃(N)` for `N = 1, 2, 3, 4, 6, 7, 8, 9, 10, 12`. -/
theorem G_eq_rothNumberNat {N : ℕ} (hN : N ∈ [1, 2, 3, 4, 6, 7, 8, 9, 10, 12]) :
    G N = rothNumberNat N := by
  refine le_antisymm (G_le_rothNumberNat N) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [G_one]; exact rothNumberNat_le_of_maxFree maxFree_range_1
  · rw [G_two]; exact rothNumberNat_le_of_maxFree maxFree_range_2
  · rw [G_three]; exact rothNumberNat_le_of_maxFree maxFree_range_3
  · rw [G_four]; exact rothNumberNat_le_of_maxFree maxFree_range_4
  · rw [G_six]; exact rothNumberNat_le_of_maxFree maxFree_range_6
  · rw [G_seven]; exact rothNumberNat_le_of_maxFree maxFree_range_7
  · rw [G_eight]; exact rothNumberNat_le_of_maxFree maxFree_range_8
  · rw [G_nine]; exact rothNumberNat_le_of_maxFree maxFree_range_9
  · rw [G_ten]; exact rothNumberNat_le_of_maxFree maxFree_range_10
  · rw [G_twelve]; exact rothNumberNat_le_of_maxFree maxFree_range_12

theorem four_le_rothNumberNat_five : 4 ≤ rothNumberNat 5 :=
  ThreeAPFree.le_rothNumberNat {0, 1, 3, 4} (by decide) (by decide) (by decide)

theorem six_le_rothNumberNat_eleven : 6 ≤ rothNumberNat 11 :=
  ThreeAPFree.le_rothNumberNat {0, 1, 3, 4, 9, 10} (by decide) (by decide) (by decide)

theorem seven_le_rothNumberNat_thirteen : 7 ≤ rothNumberNat 13 :=
  ThreeAPFree.le_rothNumberNat {0, 1, 3, 4, 9, 10, 12} (by decide) (by decide) (by decide)

theorem eight_le_rothNumberNat_fourteen : 8 ≤ rothNumberNat 14 :=
  ThreeAPFree.le_rothNumberNat {0, 1, 3, 4, 9, 10, 12, 13} (by decide) (by decide) (by decide)

/-- `G₃(N) < R₃(N)` for `N = 5, 11, 13, 14, 15, 16`.  The cases `N = 5` and `N = 14` are due to
Riddell and are the ones quoted on erdosproblems.com. -/
theorem G_lt_rothNumberNat {N : ℕ} (hN : N ∈ [5, 11, 13, 14, 15, 16]) :
    G N < rothNumberNat N := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [G_five]; exact four_le_rothNumberNat_five
  · rw [G_eleven]; exact six_le_rothNumberNat_eleven
  · rw [G_thirteen]; exact seven_le_rothNumberNat_thirteen
  · exact lt_of_le_of_lt (G_bounds_14_16 le_rfl (by norm_num)).2 eight_le_rothNumberNat_fourteen
  · exact lt_of_le_of_lt (G_bounds_14_16 (by norm_num) (by norm_num)).2
      (eight_le_rothNumberNat_fourteen.trans (rothNumberNat.monotone (by norm_num)))
  · exact lt_of_le_of_lt (G_bounds_14_16 (by norm_num) le_rfl).2
      (eight_le_rothNumberNat_fourteen.trans (rothNumberNat.monotone (by norm_num)))

/-! ### Sets of real numbers -/

/-- **The values of Riddell's function for sets of real numbers**, for `N ≤ 13`. -/
theorem GReal_values :
    GReal 1 = 1 ∧ GReal 2 = 2 ∧ GReal 3 = 2 ∧ GReal 4 = 3 ∧ GReal 5 = 3 ∧ GReal 6 = 4 ∧
      GReal 7 = 4 ∧ GReal 8 = 4 ∧ GReal 9 = 5 ∧ GReal 10 = 5 ∧ GReal 11 = 5 ∧ GReal 12 = 6 ∧
      GReal 13 = 6 :=
  ⟨le_antisymm upper_1.GReal_le lower_1.le_GReal, le_antisymm upper_2.GReal_le lower_2.le_GReal,
    le_antisymm upper_3.GReal_le lower_3.le_GReal, le_antisymm upper_4.GReal_le lower_4.le_GReal,
    le_antisymm upper_5.GReal_le lower_5.le_GReal, le_antisymm upper_6.GReal_le lower_6.le_GReal,
    le_antisymm upper_7.GReal_le lower_7.le_GReal, le_antisymm upper_8.GReal_le lower_8.le_GReal,
    le_antisymm upper_9.GReal_le lower_9.le_GReal,
    le_antisymm upper_10.GReal_le lower_10.le_GReal,
    le_antisymm upper_11.GReal_le lower_11.le_GReal,
    le_antisymm upper_12.GReal_le lower_12.le_GReal,
    le_antisymm upper_13.GReal_le lower_13.le_GReal⟩

/-- For `14 ≤ N ≤ 16`, Riddell's function for sets of real numbers is `6` or `7`. -/
theorem GReal_bounds_14_16 {N : ℕ} (h14 : 14 ≤ N) (h16 : N ≤ 16) : 6 ≤ GReal N ∧ GReal N ≤ 7 :=
  ⟨Lower.le_GReal ⟨12, by omega, validAt_12_6⟩, (GReal_mono h16).trans upper_16.GReal_le⟩

/-- For `N ≤ 13` it makes no difference whether sets of integers or sets of real numbers are
considered. -/
theorem GReal_eq_G {N : ℕ} (hN : N ≤ 13) : GReal N = G N := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := G_values
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ := GReal_values
  interval_cases N
  · rw [G_zero, GReal_zero]
  all_goals simp only [*]

end Erdos201
