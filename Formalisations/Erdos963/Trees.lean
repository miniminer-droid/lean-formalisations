/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Formalisations.Erdos963.Rel
import Formalisations.Erdos963.Cert74
import Formalisations.Erdos963.Cert85

/-!
# Erdős Problem 963: the two finite case analyses

Using the kernel-checked certificates `cert74_check` and `cert85_check` we prove

* `good_seven_four`: among any 7 positive integers there are 4 with no signed relation;
* `goodOdd_eight_five`: among any 8 positive odd integers there are 5 with no signed relation.

Both numbers are best possible: `{1, 2, 3, 4, 5, 6}` has no 4 such elements and
`{1, 3, 5, 7, 9, 11, 13}` has no 5 such elements.
-/

namespace Erdos963

/-! ### Subsets as lists -/

theorem validSubset_four {m : ℕ} : ∀ {S : List ℕ}, validSubset m 4 S = true →
    ∃ i0 i1 i2 i3, S = [i0, i1, i2, i3] ∧ i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < m
  | [i0, i1, i2, i3], h => ⟨i0, i1, i2, i3, rfl, by simpa [validSubset, incBelow] using h⟩
  | [], h => by simp [validSubset] at h
  | [_], h => by simp [validSubset] at h
  | [_, _], h => by simp [validSubset] at h
  | [_, _, _], h => by simp [validSubset] at h
  | _ :: _ :: _ :: _ :: _ :: _, h => by simp [validSubset] at h

theorem validSubset_five {m : ℕ} : ∀ {S : List ℕ}, validSubset m 5 S = true →
    ∃ i0 i1 i2 i3 i4, S = [i0, i1, i2, i3, i4] ∧ i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ i4 < m
  | [i0, i1, i2, i3, i4], h => ⟨i0, i1, i2, i3, i4, rfl, by simpa [validSubset, incBelow] using h⟩
  | [], h => by simp [validSubset] at h
  | [_], h => by simp [validSubset] at h
  | [_, _], h => by simp [validSubset] at h
  | [_, _, _], h => by simp [validSubset] at h
  | [_, _, _, _], h => by simp [validSubset] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp [validSubset] at h

/-! ### The patterns list all relations -/

theorem pats74_complete (y : ℕ → ℤ) (i0 i1 i2 i3 : ℕ)
    (h : Rel4 (y i0) (y i1) (y i2) (y i3)) :
    ∃ p ∈ pats74, (p.inst [i0, i1, i2, i3]).eval y = 0 := by
  have key : ∀ p : Form, p ∈ pats74 → p.const + dot y p.coeffs [i0, i1, i2, i3] = 0 →
      ∃ p ∈ pats74, (p.inst [i0, i1, i2, i3]).eval y = 0 :=
    fun p hp h => ⟨p, hp, by rw [Form.eval_inst]; exact h⟩
  rcases h with h | h | h | h | h | h
  · exact key ⟨0, [-1, -1, -1, 1]⟩ (by simp [pats74]) (by simp only [dot]; linarith)
  · exact key ⟨0, [-1, -1, 0, 1]⟩ (by simp [pats74]) (by simp only [dot]; linarith)
  · exact key ⟨0, [-1, -1, 1, 0]⟩ (by simp [pats74]) (by simp only [dot]; linarith)
  · exact key ⟨0, [-1, 0, -1, 1]⟩ (by simp [pats74]) (by simp only [dot]; linarith)
  · exact key ⟨0, [0, -1, -1, 1]⟩ (by simp [pats74]) (by simp only [dot]; linarith)
  · exact key ⟨0, [1, -1, -1, 1]⟩ (by simp [pats74]) (by simp only [dot]; linarith)

theorem pats85_complete (y : ℕ → ℤ) (i0 i1 i2 i3 i4 : ℕ)
    (h : RelY5 (y i0) (y i1) (y i2) (y i3) (y i4)) :
    ∃ p ∈ pats85, (p.inst [i0, i1, i2, i3, i4]).eval y = 0 := by
  have key : ∀ p : Form, p ∈ pats85 → p.const + dot y p.coeffs [i0, i1, i2, i3, i4] = 0 →
      ∃ p ∈ pats85, (p.inst [i0, i1, i2, i3, i4]).eval y = 0 :=
    fun p hp h => ⟨p, hp, by rw [Form.eval_inst]; exact h⟩
  rcases h with h | h | h | h | h | h | h | h | h | h
  · exact key ⟨-1, [-1, -1, -1, 0, 1]⟩ (by simp [pats85]) (by simp only [dot]; linarith)
  · exact key ⟨-1, [-1, -1, -1, 1, 0]⟩ (by simp [pats85]) (by simp only [dot]; linarith)
  · exact key ⟨-1, [-1, -1, 0, -1, 1]⟩ (by simp [pats85]) (by simp only [dot]; linarith)
  · exact key ⟨-1, [-1, 0, -1, -1, 1]⟩ (by simp [pats85]) (by simp only [dot]; linarith)
  · exact key ⟨-1, [0, -1, -1, -1, 1]⟩ (by simp [pats85]) (by simp only [dot]; linarith)
  · exact key ⟨0, [0, 1, -1, -1, 1]⟩ (by simp [pats85]) (by simp only [dot]; linarith)
  · exact key ⟨0, [1, -1, -1, 0, 1]⟩ (by simp [pats85]) (by simp only [dot]; linarith)
  · exact key ⟨0, [1, -1, -1, 1, 0]⟩ (by simp [pats85]) (by simp only [dot]; linarith)
  · exact key ⟨0, [1, -1, 0, -1, 1]⟩ (by simp [pats85]) (by simp only [dot]; linarith)
  · exact key ⟨0, [1, 0, -1, -1, 1]⟩ (by simp [pats85]) (by simp only [dot]; linarith)

/-! ### The case analyses -/

/-- Among 7 positive integers `y 0 < ⋯ < y 6` there are 4 which satisfy none of the relations in
`Rel4`. -/
theorem tree74 (y : ℕ → ℤ) (h0 : 1 ≤ y 0) (hmono : ∀ i, i + 1 < 7 → y i < y (i + 1)) :
    ∃ i0 i1 i2 i3 : ℕ, i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < 7 ∧
      ¬ Rel4 (y i0) (y i1) (y i2) (y i3) := by
  by_contra hne
  refine Tree.check_sound problem74 y (orderForms_nonneg y 1 7 h0 hmono) ?_ _ [] cert74_check
    (by simp)
  intro S hS
  obtain ⟨i0, i1, i2, i3, rfl, h01, h12, h23, h3⟩ := validSubset_four hS
  apply pats74_complete
  by_contra hr
  exact hne ⟨i0, i1, i2, i3, h01, h12, h23, h3, hr⟩

/-- Among 8 positive odd integers `2 y 0 + 1 < ⋯ < 2 y 7 + 1` there are 5 which satisfy none of
the relations in `RelY5`. -/
theorem tree85 (y : ℕ → ℤ) (h0 : 0 ≤ y 0) (hmono : ∀ i, i + 1 < 8 → y i < y (i + 1)) :
    ∃ i0 i1 i2 i3 i4 : ℕ, i0 < i1 ∧ i1 < i2 ∧ i2 < i3 ∧ i3 < i4 ∧ i4 < 8 ∧
      ¬ RelY5 (y i0) (y i1) (y i2) (y i3) (y i4) := by
  by_contra hne
  refine Tree.check_sound problem85 y (orderForms_nonneg y 0 8 h0 hmono) ?_ _ [] cert85_check
    (by simp)
  intro S hS
  obtain ⟨i0, i1, i2, i3, i4, rfl, h01, h12, h23, h34, h4⟩ := validSubset_five hS
  apply pats85_complete
  by_contra hr
  exact hne ⟨i0, i1, i2, i3, i4, h01, h12, h23, h34, h4, hr⟩

/-! ### Consequences for sets of integers -/

/-- Among any 7 positive integers there are 4 with no signed relation. -/
theorem good_seven_four : Good 7 4 := by
  intro P hpos hcard
  obtain ⟨x, hx, hxP⟩ := exists_strictMono_of_card hcard
  let y : ℕ → ℤ := fun j => if h : j < 7 then x ⟨j, h⟩ else 0
  have hy : ∀ (j : ℕ) (h : j < 7), y j = x ⟨j, h⟩ := fun j h => dite_eq_left h
  have hmem : ∀ j, j < 7 → y j ∈ P := fun j hj => by rw [hy j hj]; exact hxP _
  have hlt : ∀ i j, i < j → j < 7 → y i < y j := by
    intro i j hij hj
    rw [hy i (by omega), hy j hj]
    exact hx (by simpa using hij)
  have hpos' : ∀ j, j < 7 → 0 < y j := fun j hj => hpos _ (hmem j hj)
  obtain ⟨i0, i1, i2, i3, h01, h12, h23, h3, hrel⟩ :=
    tree74 y (hpos' 0 (by norm_num)) (fun i hi => hlt i (i + 1) (by omega) hi)
  refine ⟨![y i0, y i1, y i2, y i3], ?_, noRel_of_not_Rel4 (hpos' i0 (by omega))
    (hlt _ _ h01 (by omega)) (hlt _ _ h12 (by omega)) (hlt _ _ h23 h3) hrel⟩
  intro i
  fin_cases i
  · exact hmem i0 (by omega)
  · exact hmem i1 (by omega)
  · exact hmem i2 (by omega)
  · exact hmem i3 h3

/-- Among any 8 positive odd integers there are 5 with no signed relation. -/
theorem goodOdd_eight_five : GoodOdd 8 5 := by
  intro P hpos hodd hcard
  obtain ⟨x, hx, hxP⟩ := exists_strictMono_of_card hcard
  let y : ℕ → ℤ := fun j => if h : j < 8 then (x ⟨j, h⟩ - 1) / 2 else 0
  have hy : ∀ (j : ℕ) (h : j < 8), 2 * y j + 1 = x ⟨j, h⟩ := by
    intro j h
    have h1 := hodd _ (hxP ⟨j, h⟩)
    have h2 : y j = (x ⟨j, h⟩ - 1) / 2 := dite_eq_left h
    omega
  have hmem : ∀ j, j < 8 → 2 * y j + 1 ∈ P := fun j hj => by rw [hy j hj]; exact hxP _
  have hlt : ∀ i j, i < j → j < 8 → y i < y j := by
    intro i j hij hj
    have h1 := hy i (by omega)
    have h2 := hy j hj
    have h3 : x ⟨i, by omega⟩ < x ⟨j, hj⟩ := hx (by simpa using hij)
    omega
  have hnonneg : ∀ j, j < 8 → 0 ≤ y j := by
    intro j hj
    have h1 := hy j hj
    have h2 := hpos _ (hxP ⟨j, hj⟩)
    omega
  obtain ⟨i0, i1, i2, i3, i4, h01, h12, h23, h34, h4, hrel⟩ :=
    tree85 y (hnonneg 0 (by norm_num)) (fun i hi => hlt i (i + 1) (by omega) hi)
  refine ⟨![2 * y i0 + 1, 2 * y i1 + 1, 2 * y i2 + 1, 2 * y i3 + 1, 2 * y i4 + 1], ?_,
    noRel_of_not_RelY5 (hnonneg i0 (by omega)) (hlt _ _ h01 (by omega)) (hlt _ _ h12 (by omega))
      (hlt _ _ h23 (by omega)) (hlt _ _ h34 h4) hrel⟩
  intro i
  fin_cases i
  · exact hmem i0 (by omega)
  · exact hmem i1 (by omega)
  · exact hmem i2 (by omega)
  · exact hmem i3 (by omega)
  · exact hmem i4 h4

end Erdos963
