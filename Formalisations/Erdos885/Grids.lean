/-
Erdős Problem 885 (factor difference sets): what the known rectangles of squares give.

The problem is OPEN.  Nothing in this file solves it.  See the README in this folder.
-/
import Formalisations.Erdos885.Basic

/-!
# Erdős Problem 885: explicit examples

By `Erdos885.hasCommon_iff_squares`, `m` integers with `r` common factor differences are the
same thing as `m` integers `N` and `r` integers `d` with every `4 N + d²` a perfect square.

Salem Levinstein (Zenodo, 27 November 2026, doi:10.5281/zenodo.24581044) found by computer
search six squares `X²` and four numbers `b` (one of them `0`) with all 24 sums `X² + b`
perfect squares:

  `X = 2988, 4356, 5787, 11164, 17046, 23948`,  `b = 0, 16594560, 137675520, 1202947200`.

That note is about sums of squares and does not mention Erdős Problem 885.  Read in the
language of the problem, the same rectangle gives the two statements below.  The search in
this folder (`search/grid_search.c`) finds the same rectangle independently.

The open case `k = 5` of the problem is `Erdos885.HasCommon 5 5`.  It is NOT proved here.
-/

namespace Erdos885

/-- **Three integers with six common factor differences.**
The integers are `4148640`, `34418880`, `300736800` and the differences are
`2988`, `4356`, `5787`, `11164`, `17046`, `23948`.  (This is Levinstein's 6 by 4 rectangle of
squares, read with the rows as differences.) -/
theorem hasCommon_three_six : HasCommon 3 6 := by
  refine hasCommon_of_squares (Ns := {4148640, 34418880, 300736800})
    (Ds := {2988, 4356, 5787, 11164, 17046, 23948}) (by decide) (by decide) (by decide) ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro n (rfl | rfl | rfl) d (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨5052, by norm_num⟩
  · exact ⟨5964, by norm_num⟩
  · exact ⟨7077, by norm_num⟩
  · exact ⟨11884, by norm_num⟩
  · exact ⟨17526, by norm_num⟩
  · exact ⟨24292, by norm_num⟩
  · exact ⟨12108, by norm_num⟩
  · exact ⟨12516, by norm_num⟩
  · exact ⟨13083, by norm_num⟩
  · exact ⟨16196, by norm_num⟩
  · exact ⟨20694, by norm_num⟩
  · exact ⟨26668, by norm_num⟩
  · exact ⟨34812, by norm_num⟩
  · exact ⟨34956, by norm_num⟩
  · exact ⟨35163, by norm_num⟩
  · exact ⟨36436, by norm_num⟩
  · exact ⟨38646, by norm_num⟩
  · exact ⟨42148, by norm_num⟩

/-- **Five integers with four common factor differences.**
The integers are `10046592`, `24561225`, `115706752`, `281637972`, `564578560` and the
differences are `5976`, `10104`, `24216`, `69624`.  (The same rectangle, read the other way.)
This is one integer more than the case `k = 4` of the problem asks for, and one difference
fewer than the open case `k = 5` needs. -/
theorem hasCommon_five_four : HasCommon 5 4 := by
  refine hasCommon_of_squares (Ns := {10046592, 24561225, 115706752, 281637972, 564578560})
    (Ds := {5976, 10104, 24216, 69624}) (by decide) (by decide) (by decide) ?_
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro n (rfl | rfl | rfl | rfl | rfl) d (rfl | rfl | rfl | rfl)
  · exact ⟨8712, by norm_num⟩
  · exact ⟨11928, by norm_num⟩
  · exact ⟨25032, by norm_num⟩
  · exact ⟨69912, by norm_num⟩
  · exact ⟨11574, by norm_num⟩
  · exact ⟨14154, by norm_num⟩
  · exact ⟨26166, by norm_num⟩
  · exact ⟨70326, by norm_num⟩
  · exact ⟨22328, by norm_num⟩
  · exact ⟨23768, by norm_num⟩
  · exact ⟨32392, by norm_num⟩
  · exact ⟨72872, by norm_num⟩
  · exact ⟨34092, by norm_num⟩
  · exact ⟨35052, by norm_num⟩
  · exact ⟨41388, by norm_num⟩
  · exact ⟨77292, by norm_num⟩
  · exact ⟨47896, by norm_num⟩
  · exact ⟨48584, by norm_num⟩
  · exact ⟨53336, by norm_num⟩
  · exact ⟨84296, by norm_num⟩

/-- The case `k = 4` of Erdős Problem 885 (first proved by Bremner in 2019, with a different
example), as a consequence of `hasCommon_five_four`. -/
theorem erdos885For_four : Erdos885For 4 :=
  (erdos885For_iff_hasCommon 4).mpr (hasCommon_five_four.mono (by norm_num) (by norm_num) le_rfl)

/-- Three integers with three common factor differences (the case `k = 3`, first proved by
Jiménez-Urroz in 1999), as a consequence of `hasCommon_three_six`. -/
theorem erdos885For_three : Erdos885For 3 :=
  (erdos885For_iff_hasCommon 3).mpr (hasCommon_three_six.mono le_rfl (by norm_num) (by norm_num))

end Erdos885
