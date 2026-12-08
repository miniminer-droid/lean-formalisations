/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.IntervalCases
import Formalisations.Erdos530.Trees.Assembly
import Formalisations.Erdos530.Upper

/-!
# Erdős Problem 530: the first values of `ℓ(N)` (partial results)

*Reference:* [erdosproblems.com/530](https://www.erdosproblems.com/530)

A set of numbers is a *Sidon set* if all sums of two of its elements are different (apart from
`a + b = b + a`).  Let `ℓ(N)` be the largest `k` such that **every** set of `N` real numbers
contains a Sidon subset with `k` elements.  Komlós, Sulyok and Szemerédi proved that `ℓ(N)` is of
order `√N`; Erdős asks whether `ℓ(N) ~ √N`.  **The problem is open, and nothing in this file
changes that.**

What is proved here is the exact value of `ℓ(N)` for `N ≤ 17`:

| `N`    | 1 | 2, 3 | 4, 5, 6 | 7, …, 11 | 12, …, 17 | 18, …, 25 |
|--------|---|------|---------|----------|-----------|-----------|
| `ℓ(N)` | 1 | 2    | 3       | 4        | 5         | 5 or 6    |

For these `N` the value is the same as for the single set `{0, 1, …, N - 1}`: evenly spaced
numbers are a worst case.

## Main statements

* `ell` (in `Defs.lean`): the function `ℓ`, defined as in the `formal-conjectures` library.
  `le_ell_iff` restates it in words.
* `ell_one`, `ell_eq_two`, `ell_eq_three`, `ell_eq_four`, `ell_eq_five`, collected in
  `ell_values`: the values in the table.
* `ell_bounds_18_25`: `5 ≤ ℓ(N) ≤ 6` for `18 ≤ N ≤ 25`.
* `intervalSidon N`: the largest size of a Sidon subset of `{0, 1, …, N - 1}`;
  `ell_le_intervalSidon`: `ℓ(N) ≤ intervalSidon N` for every `N`;
  `ell_eq_intervalSidon`: equality for `N ≤ 17`.
* `hasSidon_four_iff`, `hasSidon_five_iff`: a set of `6` (of `11`) real numbers contains a Sidon
  set of `4` (of `5`) elements if and only if it is not an arithmetic progression.  So the
  arithmetic progressions are the only worst sets of `6` and of `11` numbers.

## How the proofs work

*Upper bounds*: the largest Sidon subsets of `{0, …, N - 1}` are found by a verified exhaustive
search (`Upper.lean`), run by the Lean kernel.

*Lower bounds* (`5 ≤ ℓ(12)` is the hard one) are proved by a case analysis over all possible
configurations `x₀ < x₁ < … < x_{N-1}` of real numbers: choose `k` of the indices; either the
chosen points form a Sidon set, or one of the equations `x_a + x_d = x_b + x_c` holds among them,
which gives a smaller family of configurations, where a new choice is made.  The case trees were
found by a computer search (`search/tree_search.cpp`) and are checked by a program run by the Lean
kernel (`Checker.lean`), which is proved correct in `Soundness.lean`.  The tree for `N = 12` has
1167 cases.  In the trees for the last two statements above, one branch ends with the conclusion
that the configuration is an arithmetic progression.
-/

namespace Erdos530

open Finset

/-! ### Basic properties of the definitions -/

theorem HasSidonSubsetOfCard.mono {A : Finset ℝ} {j k : ℕ} (h : HasSidonSubsetOfCard A k)
    (hj : j ≤ k) : HasSidonSubsetOfCard A j := by
  obtain ⟨S, hSA, hS, hcard⟩ := h
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (hcard ▸ hj : j ≤ S.card)
  exact ⟨T, hTS.trans hSA, hS.subset (Finset.coe_subset.mpr hTS), hT⟩

/-- A set with a Sidon subset of `k` elements has Sidon subsets of every smaller size. -/
theorem UniformSidonSubsetSize.mono_right {N j k : ℕ} (h : UniformSidonSubsetSize N k)
    (hj : j ≤ k) : UniformSidonSubsetSize N j :=
  fun A hA => (h A hA).mono hj

/-- If every set of `N` numbers has a Sidon subset of `k` elements, so has every larger set. -/
theorem UniformSidonSubsetSize.mono_left {N M k : ℕ} (h : UniformSidonSubsetSize N k)
    (hNM : N ≤ M) : UniformSidonSubsetSize M k := by
  intro A hA
  obtain ⟨A', hA'A, hA'⟩ := Finset.exists_subset_card_eq (hA ▸ hNM : N ≤ A.card)
  obtain ⟨S, hS, hSid, hcard⟩ := h A' hA'
  exact ⟨S, hS.trans hA'A, hSid, hcard⟩

theorem uniformSidonSubsetSize_zero (N : ℕ) : UniformSidonSubsetSize N 0 :=
  fun _ _ => ⟨∅, Finset.empty_subset _, by intro i hi; simp at hi, rfl⟩

theorem ell_le (N : ℕ) : ell N ≤ N := by
  classical
  unfold ell
  exact Nat.findGreatest_le N

/-- `ℓ(N)` in words: for `k ≤ N`, we have `k ≤ ℓ(N)` if and only if every set of `N` real numbers
contains a Sidon subset with `k` elements. -/
theorem le_ell_iff {N k : ℕ} (hk : k ≤ N) : k ≤ ell N ↔ UniformSidonSubsetSize N k := by
  classical
  unfold ell
  constructor
  · intro h
    exact (Nat.findGreatest_spec (P := UniformSidonSubsetSize N) (Nat.zero_le N)
      (uniformSidonSubsetSize_zero N)).mono_right h
  · intro h
    exact Nat.le_findGreatest hk h

/-- Every set of `N` real numbers contains a Sidon subset with `ℓ(N)` elements. -/
theorem uniformSidonSubsetSize_ell (N : ℕ) : UniformSidonSubsetSize N (ell N) :=
  (le_ell_iff (ell_le N)).mp le_rfl

theorem ell_eq_of {N k : ℕ} (hk : k ≤ N) (h1 : UniformSidonSubsetSize N k)
    (h2 : ¬ UniformSidonSubsetSize N (k + 1)) : ell N = k := by
  refine le_antisymm ?_ ((le_ell_iff hk).mpr h1)
  by_contra hlt
  have hle : k + 1 ≤ ell N := not_le.mp hlt
  exact h2 ((le_ell_iff (hle.trans (ell_le N))).mp hle)

/-- `ℓ` is nondecreasing. -/
theorem ell_mono : Monotone ell := by
  intro N M hNM
  exact (le_ell_iff ((ell_le N).trans hNM)).mpr ((uniformSidonSubsetSize_ell N).mono_left hNM)

theorem ell_zero : ell 0 = 0 := Nat.le_zero.mp (ell_le 0)

/-! ### Certificates -/

/-- A lower bound from a checked case tree. -/
theorem uniform_of_validAt {N₁ N k : ℕ} (hv : ValidAt false N₁ k []) (hN : N₁ ≤ N) :
    UniformSidonSubsetSize N k := by
  refine UniformSidonSubsetSize.mono_left ?_ hN
  intro A hA
  obtain ⟨B, hBA, hBk, hB⟩ :=
    exists_sidon_of_validAt id strictMono_id (fun a b c d h => h) hv A hA
  exact ⟨B, hBA, hB, hBk⟩

/-- The set `{0, 1, …, N - 1}` of real numbers. -/
noncomputable def interval (N : ℕ) : Finset ℝ :=
  ((List.range N).map (Nat.castAddMonoidHom ℝ)).toFinset

theorem card_interval (N : ℕ) : (interval N).card = N := by
  have h := card_map_toFinset (c := (Nat.castAddMonoidHom ℝ : ℕ → ℝ)) Nat.cast_injective
    (List.nodup_range (n := N))
  rw [List.length_range] at h
  exact h

/-- An upper bound from the search on `{0, 1, …, N - 1}`. -/
theorem not_uniform_of_canExt {N k : ℕ} (h : canExt N (k + 1) 0 0 = false) :
    ¬ UniformSidonSubsetSize N (k + 1) := by
  intro hU
  obtain ⟨S, hSA, hS, hcard⟩ := hU (interval N) (card_interval N)
  have := card_lt_of_canExt (Nat.castAddMonoidHom ℝ)
    (fun x y z w e => by rw [← map_add, ← map_add, e]) Nat.cast_injective h hSA hS
  omega

/-- The value of `ℓ(N)` from a case tree for `N₁ ≤ N` points and the search on
`{0, 1, …, N₂ - 1}` with `N ≤ N₂`. -/
theorem ell_eq_of_certificates {N₁ N N₂ k : ℕ} (hv : ValidAt false N₁ k []) (h1 : N₁ ≤ N)
    (h2 : N ≤ N₂) (hc : canExt N₂ (k + 1) 0 0 = false) (hk : k ≤ N) : ell N = k :=
  ell_eq_of hk (uniform_of_validAt hv h1) fun hU => not_uniform_of_canExt hc (hU.mono_left h2)

/-! The searches, run by the Lean kernel: `{0}` contains no Sidon set of two elements,
`{0, 1, 2}` none of three elements, `{0, …, 5}` none of four, `{0, …, 10}` none of five,
`{0, …, 16}` none of six and `{0, …, 24}` none of seven.  (These are the well-known lengths
`1, 3, 6, 11, 17, 25` of the shortest Golomb rulers.) -/

theorem canExt_1_2 : canExt 1 2 0 0 = false := by decide +kernel
theorem canExt_3_3 : canExt 3 3 0 0 = false := by decide +kernel
theorem canExt_6_4 : canExt 6 4 0 0 = false := by decide +kernel
theorem canExt_11_5 : canExt 11 5 0 0 = false := by decide +kernel
theorem canExt_17_6 : canExt 17 6 0 0 = false := by decide +kernel
theorem canExt_25_7 : canExt 25 7 0 0 = false := by decide +kernel

/-! ### The values of `ℓ(N)` for `N ≤ 17` -/

/-- `ℓ(1) = 1`. -/
theorem ell_one : ell 1 = 1 :=
  ell_eq_of_certificates validAt_1_1 le_rfl le_rfl canExt_1_2 le_rfl

/-- `ℓ(N) = 2` for `N = 2, 3`: among three evenly spaced numbers only two form a Sidon set. -/
theorem ell_eq_two {N : ℕ} (h2 : 2 ≤ N) (h3 : N ≤ 3) : ell N = 2 :=
  ell_eq_of_certificates validAt_2_2 h2 h3 canExt_3_3 h2

/-- `ℓ(N) = 3` for `4 ≤ N ≤ 6`: every set of four real numbers contains a Sidon set of three
elements, and `{0, 1, …, 5}` contains no Sidon set of four elements. -/
theorem ell_eq_three {N : ℕ} (h4 : 4 ≤ N) (h6 : N ≤ 6) : ell N = 3 :=
  ell_eq_of_certificates validAt_4_3 h4 h6 canExt_6_4 (by omega)

/-- `ℓ(N) = 4` for `7 ≤ N ≤ 11`: every set of seven real numbers contains a Sidon set of four
elements, and `{0, 1, …, 10}` contains no Sidon set of five elements. -/
theorem ell_eq_four {N : ℕ} (h7 : 7 ≤ N) (h11 : N ≤ 11) : ell N = 4 :=
  ell_eq_of_certificates validAt_7_4 h7 h11 canExt_11_5 (by omega)

/-- `ℓ(N) = 5` for `12 ≤ N ≤ 17`: every set of twelve real numbers contains a Sidon set of five
elements, and `{0, 1, …, 16}` contains no Sidon set of six elements. -/
theorem ell_eq_five {N : ℕ} (h12 : 12 ≤ N) (h17 : N ≤ 17) : ell N = 5 :=
  ell_eq_of_certificates validAt_12_5 h12 h17 canExt_17_6 (by omega)

/-- **The values of `ℓ(N)` for `N ≤ 17`.** -/
theorem ell_values :
    ell 1 = 1 ∧ ell 2 = 2 ∧ ell 3 = 2 ∧ ell 4 = 3 ∧ ell 5 = 3 ∧ ell 6 = 3 ∧ ell 7 = 4 ∧
      ell 8 = 4 ∧ ell 9 = 4 ∧ ell 10 = 4 ∧ ell 11 = 4 ∧ ell 12 = 5 ∧ ell 13 = 5 ∧ ell 14 = 5 ∧
      ell 15 = 5 ∧ ell 16 = 5 ∧ ell 17 = 5 :=
  ⟨ell_one, ell_eq_two le_rfl (by norm_num), ell_eq_two (by norm_num) le_rfl,
    ell_eq_three le_rfl (by norm_num), ell_eq_three (by norm_num) (by norm_num),
    ell_eq_three (by norm_num) le_rfl, ell_eq_four le_rfl (by norm_num),
    ell_eq_four (by norm_num) (by norm_num), ell_eq_four (by norm_num) (by norm_num),
    ell_eq_four (by norm_num) (by norm_num), ell_eq_four (by norm_num) le_rfl,
    ell_eq_five le_rfl (by norm_num), ell_eq_five (by norm_num) (by norm_num),
    ell_eq_five (by norm_num) (by norm_num), ell_eq_five (by norm_num) (by norm_num),
    ell_eq_five (by norm_num) (by norm_num), ell_eq_five (by norm_num) le_rfl⟩

/-- For `18 ≤ N ≤ 25`, `ℓ(N)` is `5` or `6`. -/
theorem ell_bounds_18_25 {N : ℕ} (h18 : 18 ≤ N) (h25 : N ≤ 25) : 5 ≤ ell N ∧ ell N ≤ 6 := by
  refine ⟨(le_ell_iff (by omega)).mpr (uniform_of_validAt validAt_12_5 (by omega)), ?_⟩
  by_contra hlt
  have hle : 7 ≤ ell N := not_le.mp hlt
  exact not_uniform_of_canExt canExt_25_7
    (((le_ell_iff (by omega)).mp hle).mono_left h25)

/-! ### Comparison with the set `{0, 1, …, N - 1}` -/

/-- `{0, 1, …, N - 1}` contains a Sidon set of `k` natural numbers. -/
def IntervalHasSidon (N k : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.range N ∧ IsSidon (S : Set ℕ) ∧ S.card = k

/-- The largest size of a Sidon subset of `{0, 1, …, N - 1}`. -/
noncomputable def intervalSidon (N : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (IntervalHasSidon N) N

theorem intervalHasSidon_zero (N : ℕ) : IntervalHasSidon N 0 :=
  ⟨∅, Finset.empty_subset _, by intro i hi; simp at hi, rfl⟩

theorem IntervalHasSidon.mono_left {N M k : ℕ} (h : IntervalHasSidon N k) (hNM : N ≤ M) :
    IntervalHasSidon M k := by
  obtain ⟨S, hS, hSid, hcard⟩ := h
  exact ⟨S, hS.trans (Finset.range_subset_range.mpr hNM), hSid, hcard⟩

theorem intervalSidon_le (N : ℕ) : intervalSidon N ≤ N := by
  classical
  unfold intervalSidon
  exact Nat.findGreatest_le N

/-- `{0, 1, …, N - 1}` contains a Sidon set with `intervalSidon N` elements. -/
theorem intervalHasSidon_intervalSidon (N : ℕ) : IntervalHasSidon N (intervalSidon N) := by
  classical
  unfold intervalSidon
  exact Nat.findGreatest_spec (P := IntervalHasSidon N) (Nat.zero_le N) (intervalHasSidon_zero N)

theorem le_intervalSidon {N k : ℕ} (hk : k ≤ N) (h : IntervalHasSidon N k) :
    k ≤ intervalSidon N := by
  classical
  unfold intervalSidon
  exact Nat.le_findGreatest hk h

theorem IntervalHasSidon.lt_of_canExt {N k m : ℕ} (h : IntervalHasSidon N k)
    (hc : canExt N m 0 0 = false) : k < m := by
  obtain ⟨S, hSN, hS, hcard⟩ := h
  have := card_lt_of_canExt id (fun _ _ _ _ e => e) Function.injective_id hc (t := S)
    (fun z hz => by simpa using hSN hz) hS
  omega

/-- The set `{0, 1, …, N - 1}` of real numbers contains no larger Sidon sets than the same set of
natural numbers: `{0, 1, …, N - 1}` contains a Sidon set of `ℓ(N)` natural numbers. -/
theorem intervalHasSidon_ell (N : ℕ) : IntervalHasSidon N (ell N) := by
  classical
  obtain ⟨S, hSA, hS, hcard⟩ := uniformSidonSubsetSize_ell N (interval N) (card_interval N)
  have himage : S = ((Finset.range N).filter (fun n : ℕ => (n : ℝ) ∈ S)).image
      (Nat.cast : ℕ → ℝ) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hz
      have hz' := hSA hz
      unfold interval at hz'
      rw [List.mem_toFinset, List.mem_map] at hz'
      obtain ⟨n, hn, rfl⟩ := hz'
      exact ⟨n, ⟨List.mem_range.mp hn, hz⟩, rfl⟩
    · rintro ⟨n, ⟨_, hn⟩, rfl⟩
      exact hn
  refine ⟨(Finset.range N).filter (fun n : ℕ => (n : ℝ) ∈ S), Finset.filter_subset _ _, ?_, ?_⟩
  · intro i₁ h₁ j₁ hj₁ i₂ h₂ j₂ hj₂ hsum
    have m₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
    have n₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
    have m₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
    have n₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)).2
    have e : (i₁ : ℝ) + i₂ = (j₁ : ℝ) + j₂ := by exact_mod_cast hsum
    rcases hS _ (Finset.mem_coe.mpr m₁) _ (Finset.mem_coe.mpr n₁) _ (Finset.mem_coe.mpr m₂) _
        (Finset.mem_coe.mpr n₂) e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨Nat.cast_injective e1, Nat.cast_injective e2⟩
    · exact Or.inr ⟨Nat.cast_injective e1, Nat.cast_injective e2⟩
  · rw [← hcard]
    conv_rhs => rw [himage]
    rw [Finset.card_image_of_injective _ Nat.cast_injective]

/-- `ℓ(N)` is at most the largest size of a Sidon subset of `{0, 1, …, N - 1}`: that set is one of
the sets of `N` real numbers. -/
theorem ell_le_intervalSidon (N : ℕ) : ell N ≤ intervalSidon N :=
  le_intervalSidon (ell_le N) (intervalHasSidon_ell N)

/-- The value of `intervalSidon N` from an explicit Sidon set and a failed search. -/
theorem intervalSidon_eq_of {N₁ N N₂ k : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.range N₁)
    (hSid : ∀ i₁ ∈ S, ∀ j₁ ∈ S, ∀ i₂ ∈ S, ∀ j₂ ∈ S,
      i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁))
    (hcard : S.card = k) (h1 : N₁ ≤ N) (h2 : N ≤ N₂) (hc : canExt N₂ (k + 1) 0 0 = false)
    (hk : k ≤ N) : intervalSidon N = k := by
  refine le_antisymm ?_
    (le_intervalSidon hk ⟨S, hS.trans (Finset.range_subset_range.mpr h1), hSid, hcard⟩)
  exact Nat.lt_succ_iff.mp (((intervalHasSidon_intervalSidon N).mono_left h2).lt_of_canExt hc)

theorem intervalSidon_zero : intervalSidon 0 = 0 := Nat.le_zero.mp (intervalSidon_le 0)

/-- **For `N ≤ 17`, evenly spaced numbers are a worst case**: `ℓ(N)` equals the largest size of a
Sidon subset of `{0, 1, …, N - 1}`. -/
theorem ell_eq_intervalSidon {N : ℕ} (hN : N ≤ 17) : ell N = intervalSidon N := by
  have h : N = 0 ∨ N = 1 ∨ (2 ≤ N ∧ N ≤ 3) ∨ (4 ≤ N ∧ N ≤ 6) ∨ (7 ≤ N ∧ N ≤ 11) ∨
      (12 ≤ N ∧ N ≤ 17) := by omega
  rcases h with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ell_zero, intervalSidon_zero]
  · rw [ell_one, intervalSidon_eq_of (k := 1) {0} (by decide) (by decide) (by decide) le_rfl
      le_rfl canExt_1_2 le_rfl]
  · rw [ell_eq_two h1 h2, intervalSidon_eq_of (k := 2) {0, 1} (by decide) (by decide)
      (by decide) h1 h2 canExt_3_3 h1]
  · rw [ell_eq_three h1 h2, intervalSidon_eq_of (k := 3) {0, 1, 3} (by decide) (by decide)
      (by decide) h1 h2 canExt_6_4 (by omega)]
  · rw [ell_eq_four h1 h2, intervalSidon_eq_of (k := 4) {0, 1, 4, 6} (by decide) (by decide)
      (by decide) h1 h2 canExt_11_5 (by omega)]
  · rw [ell_eq_five h1 h2, intervalSidon_eq_of (k := 5) {0, 1, 4, 9, 11} (by decide)
      (by decide) (by decide) h1 h2 canExt_17_6 (by omega)]

/-- `{0, 1, …, 17}` contains the Sidon set `{0, 1, 4, 10, 12, 17}` of six elements, so for
`18 ≤ N ≤ 25` the largest Sidon subset of `{0, 1, …, N - 1}` has six elements.  Whether `ℓ(N)` is
also `6` there is not decided here (`ell_bounds_18_25`). -/
theorem intervalSidon_eq_six {N : ℕ} (h18 : 18 ≤ N) (h25 : N ≤ 25) : intervalSidon N = 6 :=
  intervalSidon_eq_of (k := 6) {0, 1, 4, 10, 12, 17} (by decide) (by decide) (by decide) h18 h25
    canExt_25_7 (by omega)

/-! ### The worst sets of `3`, `6` and `11` numbers are the arithmetic progressions

`3`, `6` and `11` are the largest `N` with `ℓ(N) = 2`, `3` and `4`.  For these `N` the sets of `N`
real numbers which contain no Sidon set of `ℓ(N) + 1` elements are exactly the arithmetic
progressions `{a, a + δ, …, a + (N - 1) δ}`. -/

/-- An arithmetic progression of `N ≥ 2` real numbers contains no Sidon set of `m` elements if the
search finds none in `{0, 1, …, N - 1}`. -/
theorem not_hasSidon_of_isAPOfLength {N m : ℕ} (hN : 2 ≤ N) (hc : canExt N m 0 0 = false)
    {A : Finset ℝ} (hA : A.card = N) (hAP : IsAPOfLength A N) : ¬ HasSidonSubsetOfCard A m := by
  classical
  obtain ⟨a, δ, rfl⟩ := hAP
  have hδ : δ ≠ 0 := by
    rintro rfl
    have hsub : (Finset.range N).image (fun i : ℕ => a + (i : ℝ) * 0) ⊆ {a} := by
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      simp
    have := Finset.card_le_card hsub
    rw [hA, Finset.card_singleton] at this
    omega
  rintro ⟨S, hSA, hS, hcard⟩
  have hinj : Function.Injective (fun i : ℕ => a + (i : ℝ) * δ) := by
    intro i j hij
    have h0 : a + (i : ℝ) * δ = a + (j : ℝ) * δ := hij
    have h1 : (i : ℝ) * δ = (j : ℝ) * δ := by linarith
    exact Nat.cast_injective (mul_right_cancel₀ hδ h1)
  have hadd : ∀ x y z w : ℕ, x + y = z + w →
      (a + (x : ℝ) * δ) + (a + (y : ℝ) * δ) = (a + (z : ℝ) * δ) + (a + (w : ℝ) * δ) := by
    intro x y z w e
    have e' : (x : ℝ) + y = z + w := by exact_mod_cast e
    calc (a + (x : ℝ) * δ) + (a + (y : ℝ) * δ) = 2 * a + ((x : ℝ) + y) * δ := by ring
      _ = 2 * a + ((z : ℝ) + w) * δ := by rw [e']
      _ = (a + (z : ℝ) * δ) + (a + (w : ℝ) * δ) := by ring
  have hts : S ⊆ ((List.range N).map (fun i : ℕ => a + (i : ℝ) * δ)).toFinset := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (hSA hz)
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩
  have := card_lt_of_canExt (fun i : ℕ => a + (i : ℝ) * δ) hadd hinj hc hts hS
  omega

/-- Suppose a checked case tree shows that `N` real numbers contain a Sidon set of `m` elements
unless they form an arithmetic progression, and the search finds no Sidon set of `m` elements in
`{0, 1, …, N - 1}`.  Then a set of `N` real numbers contains a Sidon set of `m` elements if and
only if it is not an arithmetic progression. -/
theorem hasSidon_iff_not_isAPOfLength {N m : ℕ} (hN : 2 ≤ N) (hv : ValidAt true N m [])
    (hc : canExt N m 0 0 = false) {A : Finset ℝ} (hA : A.card = N) :
    HasSidonSubsetOfCard A m ↔ ¬ IsAPOfLength A N := by
  constructor
  · intro h hAP
    exact not_hasSidon_of_isAPOfLength hN hc hA hAP h
  · intro h
    rcases exists_sidon_or_isAPOfLength hv A hA with ⟨B, hBA, hBk, hB⟩ | hAP
    · exact ⟨B, hBA, hB, hBk⟩
    · exact absurd hAP h

/-- Three real numbers form a Sidon set if and only if they are not in arithmetic progression.
(This one is easy to see by hand.) -/
theorem hasSidon_three_iff {A : Finset ℝ} (hA : A.card = 3) :
    HasSidonSubsetOfCard A 3 ↔ ¬ IsAPOfLength A 3 :=
  hasSidon_iff_not_isAPOfLength (by norm_num) validAt_ap_3_3 canExt_3_3 hA

/-- **Six real numbers contain a Sidon set of four elements if and only if they are not in
arithmetic progression.**  (Every six real numbers contain a Sidon set of three elements, by
`ell_eq_three`.) -/
theorem hasSidon_four_iff {A : Finset ℝ} (hA : A.card = 6) :
    HasSidonSubsetOfCard A 4 ↔ ¬ IsAPOfLength A 6 :=
  hasSidon_iff_not_isAPOfLength (by norm_num) validAt_ap_6_4 canExt_6_4 hA

/-- **Eleven real numbers contain a Sidon set of five elements if and only if they are not in
arithmetic progression.**  (Every eleven real numbers contain a Sidon set of four elements, by
`ell_eq_four`.) -/
theorem hasSidon_five_iff {A : Finset ℝ} (hA : A.card = 11) :
    HasSidonSubsetOfCard A 5 ↔ ¬ IsAPOfLength A 11 :=
  hasSidon_iff_not_isAPOfLength (by norm_num) validAt_ap_11_5 canExt_11_5 hA

end Erdos530
