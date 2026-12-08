/-
Erdős Problem 885 (factor difference sets): the same problem as "sets with all sums square".

The problem is OPEN.  Nothing in this file solves it.  See the README in this folder.
-/
import Formalisations.Erdos885.Basic
import Formalisations.Erdos885.Grids
import Mathlib.Data.Finset.Max

/-!
# Erdős Problem 885 and pairs of sets with all sums square

A separate line of papers (Choudhry 2025, Levinstein 2026; see the README) asks for two sets of
integers `A` and `B` such that every sum `a + b` is a perfect square.  This file proves that it
is the same question as Erdős Problem 885:

  `HasCommon m r ↔ SquareSumsets r (m + 1)`   (for `m ≥ 1`),

that is, `m` integers with `r` common factor differences exist exactly when there are a set of
`r` numbers and a set of `m + 1` numbers with all sums square.

From `A` and `B` to factor differences: let `β` be the smallest element of `B`.  Every `a + β`
is a square `s_a²`, and the `m` integers `b - β` (`b ≠ β`) share the `r` factor differences
`2 s_a`, because `4 (b - β) + (2 s_a)² = 4 (a + b)`.

The sets here are sets of natural numbers.  Nothing is lost compared with sets of integers:
adding a constant to `A` and subtracting it from `B` does not change the sums, and when the
smallest element of `B` is moved to `0` the elements of `A` become squares.
-/

namespace Erdos885

/-- `SquareSumsets r t`: there are a set `A` of `r` natural numbers and a set `B` of `t`
natural numbers such that every sum `a + b` (`a ∈ A`, `b ∈ B`) is a perfect square. -/
def SquareSumsets (r t : ℕ) : Prop :=
  ∃ A B : Finset ℕ, A.card = r ∧ B.card = t ∧ ∀ a ∈ A, ∀ b ∈ B, ∃ y : ℕ, y ^ 2 = a + b

/-- The two sets can be swapped. -/
theorem SquareSumsets.symm {r t : ℕ} (h : SquareSumsets r t) : SquareSumsets t r := by
  obtain ⟨A, B, hA, hB, h⟩ := h
  refine ⟨B, A, hB, hA, fun b hb a ha => ?_⟩
  obtain ⟨y, hy⟩ := h a ha b hb
  exact ⟨y, by omega⟩

/-- **The dictionary.**  For `m ≥ 1`: there are `m` integers with `r` common factor differences
if and only if there are a set of `r` numbers and a set of `m + 1` numbers with all sums
square. -/
theorem hasCommon_iff_squareSumsets {m r : ℕ} (hm : 1 ≤ m) :
    HasCommon m r ↔ SquareSumsets r (m + 1) := by
  constructor
  · intro h
    obtain ⟨Ns, Ds, hpos, hNs, hDs, hsq⟩ := (hasCommon_iff_squares hm).mp h
    refine ⟨Ds.image fun d => d ^ 2, insert 0 (Ns.image fun n => 4 * n), ?_, ?_, ?_⟩
    · have hinj : Set.InjOn (fun d : ℕ => d ^ 2) (Ds : Set ℕ) := fun a _ b _ hab =>
        Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) hab
      rw [Finset.card_image_of_injOn hinj, hDs]
    · have hnot : (0 : ℕ) ∉ Ns.image fun n => 4 * n := by
        intro hmem
        obtain ⟨n, hn, hn0⟩ := Finset.mem_image.mp hmem
        have := hpos n hn
        omega
      have hinj : Set.InjOn (fun n : ℕ => 4 * n) (Ns : Set ℕ) := by
        intro a _ b _ hab
        have : 4 * a = 4 * b := hab
        omega
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, hNs]
    · intro a ha b hb
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ha
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨d, rfl⟩
      · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨s, hs⟩ := hsq n hn d hd
        exact ⟨s, by omega⟩
  · rintro ⟨A, B, hA, hB, h⟩
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    -- the smallest element of `B`
    set β := B.min' hBne with hβ
    have hβmem : β ∈ B := Finset.min'_mem B hBne
    have hβle : ∀ b ∈ B, β ≤ b := fun b hb => Finset.min'_le B b hb
    -- the square root of `a + β`
    choose! s hs using fun a (ha : a ∈ A) => h a ha β hβmem
    refine hasCommon_of_squares (Ns := (B.erase β).image fun b => b - β)
      (Ds := A.image fun a => 2 * s a) ?_ ?_ ?_ ?_ hm
    · -- the new integers are positive
      intro n hn
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
      have h1 := hβle b (Finset.mem_of_mem_erase hb)
      have h2 := Finset.ne_of_mem_erase hb
      omega
    · -- there are `m` of them
      have hinj : Set.InjOn (fun b => b - β) (B.erase β : Set ℕ) := by
        intro a ha b hb hab
        have h1 := hβle a (Finset.mem_of_mem_erase ha)
        have h2 := hβle b (Finset.mem_of_mem_erase hb)
        have : a - β = b - β := hab
        omega
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hβmem, hB]
      omega
    · -- there are `r` differences
      have hinj : Set.InjOn (fun a => 2 * s a) (A : Set ℕ) := by
        intro a ha b hb hab
        have h1 := hs a ha
        have h2 := hs b hb
        have h3 : s a = s b := by
          have : 2 * s a = 2 * s b := hab
          omega
        rw [h3] at h1
        omega
      rw [Finset.card_image_of_injOn hinj, hA]
    · -- every `4 N + d²` is a perfect square
      intro n hn d hd
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨y, hy⟩ := h a ha b (Finset.mem_of_mem_erase hb)
      have h1 := hs a ha
      have h2 := hβle b (Finset.mem_of_mem_erase hb)
      refine ⟨2 * y, ?_⟩
      have e1 : (2 * y) ^ 2 = 4 * y ^ 2 := by ring
      have e2 : (2 * s a) ^ 2 = 4 * s a ^ 2 := by ring
      omega

/-- The case `k ≥ 1` of Erdős Problem 885 is equivalent to: there are a set of `k` numbers and
a set of `k + 1` numbers with all sums square. -/
theorem erdos885For_iff_squareSumsets {k : ℕ} (hk : 1 ≤ k) :
    Erdos885For k ↔ SquareSumsets k (k + 1) := by
  rw [erdos885For_iff_hasCommon]
  exact hasCommon_iff_squareSumsets hk

/-- A set of six and a set of four numbers with all 24 sums square (S. Levinstein's example,
obtained here from `hasCommon_three_six`). -/
theorem squareSumsets_six_four : SquareSumsets 6 4 :=
  (hasCommon_iff_squareSumsets (by norm_num)).mp hasCommon_three_six

/-- A set of five and a set of four numbers with all 20 sums square.  This is the first
question at the end of Choudhry's paper; in the language of factor differences it is the case
`k = 4` of Erdős Problem 885, which Bremner settled in 2019. -/
theorem squareSumsets_five_four : SquareSumsets 5 4 :=
  ((hasCommon_iff_squareSumsets (by norm_num)).mp erdos885For_four).symm

/-- Choudhry's second question (two sets of five numbers with all 25 sums square, open) is
equivalent to: four integers with five common factor differences. -/
theorem squareSumsets_five_five_iff : SquareSumsets 5 5 ↔ HasCommon 4 5 :=
  (hasCommon_iff_squareSumsets (by norm_num)).symm

/-- The open case `k = 5` of Erdős Problem 885 is equivalent to: a set of five and a set of six
numbers with all 30 sums square. -/
theorem erdos885For_five_iff : Erdos885For 5 ↔ SquareSumsets 5 6 :=
  erdos885For_iff_squareSumsets (by norm_num)

/-- A solution of the open case `k = 5` would contain two sets of five numbers with all 25 sums
square.  So Choudhry's second question has to be answered (positively) on the way to `k = 5`. -/
theorem squareSumsets_five_five_of_erdos885For_five (h : Erdos885For 5) : SquareSumsets 5 5 :=
  squareSumsets_five_five_iff.mpr
    (((erdos885For_iff_hasCommon 5).mp h).mono (by norm_num) (by norm_num) (by norm_num))

end Erdos885
