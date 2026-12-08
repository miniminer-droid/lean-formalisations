/-
Erdős Problem 709 (https://www.erdosproblems.com/709): explicit small cases.

The problem is OPEN.  This file does not solve it.

The configurations below were found by a computer search (simulated annealing over small sets
of positions, see `explore/gadget.c`).  Lean checks them from scratch: for each one, `decide`
computes the slices and counts the lines.  With the theorems of `Basic.lean` and `Tensor.lean`
they give, with no `sorry`:

* `four_le_f` : `f n ≥ 4` for every `n ≥ 17`  (17 lines, 16 points);
* `five_le_f` : `f n ≥ 5` for every `n ≥ 70`  (a product of 5 lines and 14 lines: 70 lines,
  at most 69 points);
* `six_le_f`  : `f n ≥ 6` for every `n ≥ 559` (a product of 9, 9 and 7 lines: 567 lines, at
  most 558 points).

Together with `three_le_f` (`f n ≥ 3` for `n ≥ 6`).  These thresholds are upper bounds for the
true thresholds: better configurations may exist, and so may examples of a different kind.
-/
import Formalisations.Erdos709.Tensor

namespace Erdos709

open Finset

/-- Seventeen lines whose slices at the times 1, 2, 3 have 6, 4 and 6 points. -/
def seventeenLines : Finset (ℕ × ℕ) :=
  {(0, 18), (1, 17), (9, 15), (12, 14), (13, 11), (13, 13), (16, 10), (16, 12), (17, 9),
    (20, 8), (21, 7), (28, 6), (29, 5), (32, 4), (33, 1), (33, 3), (36, 0)}

/-- **`f n ≥ 4` for every `n ≥ 17`.** -/
theorem four_le_f {n : ℕ} (hn : 17 ≤ n) : 4 ≤ f n := by
  have h16 : points seventeenLines 3 = 16 := by decide
  have h := le_f_of_lines seventeenLines 3 n (Finset.card_image_iff.mp (by decide))
    (by rw [h16]; decide) (by omega)
  norm_num at h ⊢
  exact h

/-- Five lines whose slices at the times 1, …, 4 have 3, 2, 3, 5 points. -/
def fourStepA : Finset (ℕ × ℕ) := {(0, 4), (3, 3), (4, 2), (7, 1), (8, 0)}

/-- Fourteen lines whose slices at the times 1, …, 4 have 5, 8, 6, 4 points. -/
def fourStepB : Finset (ℕ × ℕ) :=
  {(0, 13), (1, 12), (8, 11), (9, 10), (12, 7), (16, 9), (17, 8), (20, 5), (21, 4), (25, 6),
    (28, 3), (29, 2), (36, 1), (37, 0)}

/-- **`f n ≥ 5` for every `n ≥ 70`.** -/
theorem five_le_f {n : ℕ} (hn : 70 ≤ n) : 5 ≤ f n := by
  have h69 : ∑ t ∈ Finset.Icc 1 4,
      ([fourStepA, fourStepB].map (fun L => (slice L t).card)).prod = 69 := by decide
  have h := le_f_of_tensorList [fourStepA, fourStepB] 4 n
    (by
      intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl <;> exact Finset.card_image_iff.mp (by decide))
    (by rw [h69]; decide) (by omega)
  norm_num at h ⊢
  exact h

/-- Nine lines whose slices at the times 1, …, 5 have 5, 5, 6, 5, 5 points. -/
def fiveStepA : Finset (ℕ × ℕ) :=
  {(0, 9), (5, 8), (8, 5), (8, 7), (9, 6), (28, 3), (29, 2), (32, 1), (33, 0)}

/-- Seven lines whose slices at the times 1, …, 5 have 4, 5, 3, 5, 4 points. -/
def fiveStepB : Finset (ℕ × ℕ) :=
  {(0, 12), (4, 8), (10, 10), (16, 4), (18, 6), (34, 2), (36, 0)}

/-- **`f n ≥ 6` for every `n ≥ 559`.** -/
theorem six_le_f {n : ℕ} (hn : 559 ≤ n) : 6 ≤ f n := by
  have h558 : ∑ t ∈ Finset.Icc 1 5,
      ([fiveStepA, fiveStepA, fiveStepB].map (fun L => (slice L t).card)).prod = 558 := by
    decide
  have h := le_f_of_tensorList [fiveStepA, fiveStepA, fiveStepB] 5 n
    (by
      intro L hL
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl | rfl <;> exact Finset.card_image_iff.mp (by decide))
    (by rw [h558]; decide) (by omega)
  norm_num at h ⊢
  exact h

end Erdos709
