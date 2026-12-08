/-
Erdős Problem 885 (factor difference sets): definitions and a reformulation.

The problem is OPEN.  Nothing in this file solves it.  See the README in this folder.
-/
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Set.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 885: factor difference sets

For an integer `n ≥ 1` the *factor difference set* is `D(n) = {|a - b| : n = a * b}`.
Erdős and Rosenfeld asked whether, for every `k`, there are integers `N₁ < ⋯ < N_k` with at
least `k` common factor differences.  This is known for `k = 2` (Erdős and Rosenfeld),
`k = 3` (Jiménez-Urroz) and `k = 4` (Bremner), and open for `k = 5`.

This file contains

* `Erdos885.factorDifferenceSet`: the definition, word for word as in
  google-deepmind/formal-conjectures (`FormalConjectures/ErdosProblems/885.lean`);
* `Erdos885.mem_factorDifferenceSet_iff`: `d ∈ D(n)` exactly when `4 n + d²` is a perfect square;
* `Erdos885.HasCommon m r`: "there are `m` integers with at least `r` common factor
  differences" (the problem asks for `HasCommon k k` for every `k`);
* `Erdos885.hasCommon_iff_squares`: `HasCommon m r` holds exactly when there are `m` integers
  `N` and `r` integers `d` such that all `m * r` numbers `4 N + d²` are perfect squares;
* `Erdos885.HasCommon.mono`: fewer integers or fewer differences is easier.
-/

namespace Erdos885

/-- The factor difference set `D(n) = {|a - b| : n = a * b}`. -/
def factorDifferenceSet (n : ℕ) : Set ℕ :=
  {d | ∃ a b : ℕ, n = a * b ∧ (d : ℤ) = |(a : ℤ) - b|}

/-- If `n = b * (b + d)` then `d` is a factor difference of `n`. -/
theorem mem_factorDifferenceSet_of_eq {n d b : ℕ} (h : n = b * (b + d)) :
    d ∈ factorDifferenceSet n := by
  refine ⟨b, b + d, h, ?_⟩
  have h1 : ((b : ℤ) - ((b + d : ℕ) : ℤ)) = -(d : ℤ) := by push_cast; ring
  rw [h1, abs_neg, abs_of_nonneg (Int.natCast_nonneg d)]

/-- A factor difference of `n ≥ 1` is at most `n`. -/
theorem le_of_mem_factorDifferenceSet {n d : ℕ} (hn : 1 ≤ n) (hd : d ∈ factorDifferenceSet n) :
    d ≤ n := by
  obtain ⟨a, b, rfl, hd⟩ := hd
  have ha : 1 ≤ a := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hb : 1 ≤ b := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have h1 : (a : ℤ) ≤ a * b := by exact_mod_cast Nat.le_mul_of_pos_right a hb
  have h2 : (b : ℤ) ≤ a * b := by exact_mod_cast Nat.le_mul_of_pos_left b ha
  have h3 : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have h4 : (0 : ℤ) ≤ b := Int.natCast_nonneg b
  have h5 : (d : ℤ) ≤ a * b := by
    rw [hd]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact_mod_cast h5

/-- The factor difference set of `n ≥ 1` is finite. -/
theorem factorDifferenceSet_finite {n : ℕ} (hn : 1 ≤ n) : (factorDifferenceSet n).Finite :=
  (Set.finite_le_nat n).subset fun _ hd => le_of_mem_factorDifferenceSet hn hd

/-- **The reformulation.** `d` is a factor difference of `n` exactly when `4 n + d²` is a
perfect square.  (If `n = a * b` then `4 n + (a - b)² = (a + b)²`.) -/
theorem mem_factorDifferenceSet_iff {n d : ℕ} :
    d ∈ factorDifferenceSet n ↔ ∃ s : ℕ, s ^ 2 = 4 * n + d ^ 2 := by
  constructor
  · rintro ⟨a, b, rfl, hd⟩
    refine ⟨a + b, ?_⟩
    have h1 : ((d : ℤ)) ^ 2 = ((a : ℤ) - b) ^ 2 := by rw [hd, sq_abs]
    have h2 : (((a + b) ^ 2 : ℕ) : ℤ) = ((4 * (a * b) + d ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [h1]
      ring
    exact_mod_cast h2
  · rintro ⟨s, hs⟩
    have hds : d ≤ s := by
      by_contra h
      have h' : s < d := Nat.lt_of_not_le h
      have h2 : s ^ 2 < d ^ 2 := Nat.pow_lt_pow_left h' (by norm_num)
      omega
    have hpar : s % 2 = d % 2 := by
      have h1 : s ^ 2 % 2 = d ^ 2 % 2 := by omega
      rw [Nat.pow_mod, Nat.pow_mod d] at h1
      rcases Nat.mod_two_eq_zero_or_one s with h | h <;>
        rcases Nat.mod_two_eq_zero_or_one d with h' | h' <;> simp [h, h'] at h1 ⊢
    obtain ⟨k, rfl⟩ : ∃ k, s = d + 2 * k := ⟨(s - d) / 2, by omega⟩
    apply mem_factorDifferenceSet_of_eq (b := k)
    have h3 : (d + 2 * k) ^ 2 = d ^ 2 + 4 * (k * (k + d)) := by ring
    omega

/-- If `X² + N = Y²` then `2 X` is a factor difference of `N`. -/
theorem two_mul_mem_factorDifferenceSet {N X Y : ℕ} (h : X ^ 2 + N = Y ^ 2) :
    2 * X ∈ factorDifferenceSet N := by
  rw [mem_factorDifferenceSet_iff]
  refine ⟨2 * Y, ?_⟩
  have h1 : (2 * Y) ^ 2 = 4 * Y ^ 2 := by ring
  have h2 : (2 * X) ^ 2 = 4 * X ^ 2 := by ring
  omega

/-- `HasCommon m r`: there are `m` integers `N ≥ 1` with at least `r` common factor
differences.  Erdős Problem 885 asks whether `HasCommon k k` holds for every `k ≥ 1`. -/
def HasCommon (m r : ℕ) : Prop :=
  ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = m ∧
    r ≤ (⋂ n ∈ Ns, factorDifferenceSet n).ncard

/-- The common factor differences of a non-empty set of positive integers form a finite set. -/
theorem iInter_finite {Ns : Finset ℕ} (hne : Ns.Nonempty) (hpos : ∀ n ∈ Ns, 1 ≤ n) :
    (⋂ n ∈ Ns, factorDifferenceSet n).Finite := by
  obtain ⟨m, hm⟩ := hne
  exact (factorDifferenceSet_finite (hpos m hm)).subset (Set.iInter₂_subset m hm)

/-- A rectangle of squares gives common factor differences. -/
theorem hasCommon_of_squares {Ns Ds : Finset ℕ} {m r : ℕ} (hpos : ∀ n ∈ Ns, 1 ≤ n)
    (hm : Ns.card = m) (hr : Ds.card = r)
    (h : ∀ n ∈ Ns, ∀ d ∈ Ds, ∃ s : ℕ, s ^ 2 = 4 * n + d ^ 2) (hm1 : 1 ≤ m := by norm_num) :
    HasCommon m r := by
  refine ⟨Ns, hpos, hm, ?_⟩
  have hne : Ns.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : (Ds : Set ℕ) ⊆ ⋂ n ∈ Ns, factorDifferenceSet n := by
    intro d hd
    simp only [Set.mem_iInter]
    exact fun n hn => mem_factorDifferenceSet_iff.mpr (h n hn d hd)
  calc r = (Ds : Set ℕ).ncard := by rw [Set.ncard_coe_finset, hr]
    _ ≤ _ := Set.ncard_le_ncard hsub (iInter_finite hne hpos)

/-- **Erdős Problem 885 as a statement about squares.**  There are `m ≥ 1` integers with at
least `r` common factor differences exactly when there are `m` integers `N ≥ 1` and `r`
integers `d ≥ 0` such that every one of the `m * r` numbers `4 N + d²` is a perfect square. -/
theorem hasCommon_iff_squares {m r : ℕ} (hm1 : 1 ≤ m) :
    HasCommon m r ↔ ∃ Ns Ds : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = m ∧ Ds.card = r ∧
      ∀ n ∈ Ns, ∀ d ∈ Ds, ∃ s : ℕ, s ^ 2 = 4 * n + d ^ 2 := by
  constructor
  · rintro ⟨Ns, hpos, hm, hr⟩
    have hne : Ns.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t, hts, htr⟩ := Set.exists_subset_card_eq hr
    have htfin : t.Finite := (iInter_finite hne hpos).subset hts
    refine ⟨Ns, htfin.toFinset, hpos, hm, ?_, ?_⟩
    · rw [← htr, Set.ncard_eq_toFinset_card t htfin]
    · intro n hn d hd
      have hdt : d ∈ t := htfin.mem_toFinset.mp hd
      have := hts hdt
      simp only [Set.mem_iInter] at this
      exact mem_factorDifferenceSet_iff.mp (this n hn)
  · rintro ⟨Ns, Ds, hpos, hm, hr, h⟩
    exact hasCommon_of_squares hpos hm hr h hm1

/-- Fewer integers, or fewer common differences, is easier. -/
theorem HasCommon.mono {m r m' r' : ℕ} (h : HasCommon m r) (hm : m' ≤ m) (hm' : 1 ≤ m')
    (hr : r' ≤ r) : HasCommon m' r' := by
  obtain ⟨Ns, hpos, hcard, hle⟩ := h
  obtain ⟨Ms, hMs, hMcard⟩ := Finset.exists_subset_card_eq (hcard ▸ hm)
  have hpos' : ∀ n ∈ Ms, 1 ≤ n := fun n hn => hpos n (hMs hn)
  have hne : Ms.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨Ms, hpos', hMcard, ?_⟩
  have hsub : (⋂ n ∈ Ns, factorDifferenceSet n) ⊆ ⋂ n ∈ Ms, factorDifferenceSet n := by
    intro d hd
    simp only [Set.mem_iInter] at hd ⊢
    exact fun n hn => hd n (hMs hn)
  exact (hr.trans hle).trans (Set.ncard_le_ncard hsub (iInter_finite hne hpos'))

/-- The statement of Erdős Problem 885 for one value of `k`, in the form used by
google-deepmind/formal-conjectures (`erdos_885` there is `∀ k ≥ 1, Erdos885For k`). -/
def Erdos885For (k : ℕ) : Prop :=
  ∃ Ns : Finset ℕ, (∀ n ∈ Ns, 1 ≤ n) ∧ Ns.card = k ∧
    (⋂ n ∈ Ns, factorDifferenceSet n).ncard ≥ k

theorem erdos885For_iff_hasCommon (k : ℕ) : Erdos885For k ↔ HasCommon k k := Iff.rfl

end Erdos885
