/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 201: a verified search for the largest progression-free subset

For an explicit list `l` of natural numbers, `maxFree [] l` is the size of the largest sublist of
`l` without a three-term arithmetic progression, found by trying all possibilities.  The theorem
`addRothNumber_le_maxFree` says that this number bounds Mathlib's `addRothNumber` of the
corresponding set of natural numbers or integers.  It is used for the upper bounds on Riddell's function, where the
Lean kernel evaluates `maxFree` on explicit sets.
-/

namespace Erdos201

/-- The numbers `a, x, y` contain a nontrivial three-term arithmetic progression. -/
def bad3 (a x y : ℕ) : Bool :=
  (Nat.beq (Nat.add x y) (Nat.mul 2 a) && !Nat.beq x a) ||
    ((Nat.beq (Nat.add x a) (Nat.mul 2 y) && !Nat.beq x y) ||
      (Nat.beq (Nat.add y a) (Nat.mul 2 x) && !Nat.beq y x))

/-- `a`, `x` and some entry of the list contain a nontrivial three-term progression. -/
def badWith (a x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: l => bad3 a x y || badWith a x l

/-- `a` forms no nontrivial three-term progression with two entries of the list. -/
def compat (a : ℕ) : List ℕ → Bool
  | [] => true
  | x :: l => !badWith a x l && compat a l

/-- `maxFree ch rest` is the largest number of entries of `rest` which can be added to the chosen
entries `ch` without creating a three-term progression (assuming `ch` has none). -/
def maxFree : List ℕ → List ℕ → ℕ
  | _, [] => 0
  | ch, a :: rest =>
    bif compat a ch then Nat.max (maxFree ch rest) (Nat.succ (maxFree (a :: ch) rest))
    else maxFree ch rest

/-- The entries of the list contain no nontrivial three-term arithmetic progression. -/
def APFreeL (l : List ℕ) : Prop := ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l, x + z = 2 * y → x = y

theorem APFreeL.mono {S T : List ℕ} (h : APFreeL S) (hsub : ∀ x ∈ T, x ∈ S) : APFreeL T :=
  fun x hx y hy z hz => h x (hsub x hx) y (hsub y hy) z (hsub z hz)

theorem bad3_false {S : List ℕ} (hS : APFreeL S) {a x y : ℕ} (ha : a ∈ S) (hx : x ∈ S)
    (hy : y ∈ S) : bad3 a x y = false := by
  rcases hb : bad3 a x y with _ | _
  · rfl
  · exfalso
    unfold bad3 at hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hb
    rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Nat.ne_of_beq_eq_false h2 (hS x hx a ha y hy (Nat.eq_of_beq_eq_true h1))
    · exact Nat.ne_of_beq_eq_false h2 (hS x hx y hy a ha (Nat.eq_of_beq_eq_true h1))
    · exact Nat.ne_of_beq_eq_false h2 (hS y hy x hx a ha (Nat.eq_of_beq_eq_true h1))

theorem badWith_false {S : List ℕ} (hS : APFreeL S) {a x : ℕ} (ha : a ∈ S) (hx : x ∈ S) :
    ∀ {l : List ℕ}, (∀ y ∈ l, y ∈ S) → badWith a x l = false
  | [], _ => rfl
  | y :: l, h => by
    show (bad3 a x y || badWith a x l) = false
    rw [bad3_false hS ha hx (h y List.mem_cons_self),
      badWith_false hS ha hx fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

theorem compat_true {S : List ℕ} (hS : APFreeL S) {a : ℕ} (ha : a ∈ S) :
    ∀ {l : List ℕ}, (∀ y ∈ l, y ∈ S) → compat a l = true
  | [], _ => rfl
  | x :: l, h => by
    show (!badWith a x l && compat a l) = true
    rw [badWith_false hS ha (h x List.mem_cons_self) fun z hz => h z (List.mem_cons_of_mem _ hz),
      compat_true hS ha fun z hz => h z (List.mem_cons_of_mem _ hz)]
    rfl

/-- `maxFree` bounds the length of every progression-free sublist. -/
theorem maxFree_sound : ∀ (rest ch B : List ℕ), B.Sublist rest → APFreeL (B ++ ch) →
    B.length ≤ maxFree ch rest
  | [], ch, B, hB, _ => by
    rw [List.sublist_nil.mp hB]
    exact Nat.zero_le _
  | a :: rest, ch, B, hB, hfree => by
    have e : maxFree ch (a :: rest) = bif compat a ch then
        Nat.max (maxFree ch rest) (Nat.succ (maxFree (a :: ch) rest)) else maxFree ch rest := rfl
    cases hB with
    | cons _ h =>
      have ih := maxFree_sound rest ch B h hfree
      rw [e]
      cases compat a ch
      · exact ih
      · exact ih.trans (Nat.le_max_left _ _)
    | @cons_cons B' _ _ h =>
      have hc : compat a ch = true :=
        compat_true hfree (by simp) fun y hy => by simp [hy]
      have hfree' : APFreeL (B' ++ a :: ch) := hfree.mono fun x hx => by
        simp only [List.mem_append, List.mem_cons] at hx ⊢
        tauto
      have ih := maxFree_sound rest (a :: ch) B' h hfree'
      rw [e, hc]
      exact (Nat.succ_le_succ ih).trans (Nat.le_max_right _ _)

/-- Let `c` be an injective additive map from `ℕ`, for example the inclusion of `ℕ` into `ℤ`.  The
size of the largest subset without three-term arithmetic progressions of the set of the `c n`, for
`n` in the list `l`, is at most `maxFree [] l`. -/
theorem addRothNumber_le_maxFree {α : Type*} [DecidableEq α] [AddMonoid α] (c : ℕ →+ α)
    (hc : Function.Injective c) (l : List ℕ) :
    addRothNumber ((l.map c).toFinset) ≤ maxFree [] l := by
  classical
  obtain ⟨t, hts, hcard, hfree⟩ := addRothNumber_spec ((l.map c).toFinset)
  rw [← hcard]
  obtain ⟨B, hBdef⟩ : ∃ B : List ℕ, B = l.filter (fun n : ℕ => decide (c n ∈ t)) := ⟨_, rfl⟩
  have hmem : ∀ n, n ∈ B ↔ n ∈ l ∧ c n ∈ t := by
    intro n
    rw [hBdef, List.mem_filter, decide_eq_true_eq]
  have hBfree : APFreeL (B ++ []) := by
    intro x hx y hy z hz hxyz
    rw [List.append_nil] at hx hy hz
    have h1 : c x + c z = c y + c y := by
      rw [← map_add, ← map_add, hxyz, two_mul]
    exact hc (hfree (Finset.mem_coe.mpr ((hmem x).mp hx).2) (Finset.mem_coe.mpr ((hmem y).mp hy).2)
      (Finset.mem_coe.mpr ((hmem z).mp hz).2) h1)
  have hsub : B.Sublist l := by rw [hBdef]; exact List.filter_sublist
  have h1 := maxFree_sound l [] B hsub hBfree
  have h2 : t ⊆ (B.map c).toFinset := by
    intro z hz
    have hz' := hts hz
    rw [List.mem_toFinset, List.mem_map] at hz'
    obtain ⟨n, hn, rfl⟩ := hz'
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨n, (hmem n).mpr ⟨hn, hz⟩, rfl⟩
  calc t.card ≤ ((B.map c).toFinset).card := Finset.card_le_card h2
    _ ≤ (B.map c).length := List.toFinset_card_le _
    _ = B.length := List.length_map _
    _ ≤ maxFree [] l := h1

/-- The version of `addRothNumber_le_maxFree` for sets of natural numbers. -/
theorem addRothNumber_toFinset_le_maxFree (l : List ℕ) :
    addRothNumber l.toFinset ≤ maxFree [] l := by
  have := addRothNumber_le_maxFree (AddMonoidHom.id ℕ) Function.injective_id l
  simpa using this

/-- The version of `addRothNumber_le_maxFree` for sets of integers. -/
theorem addRothNumber_cast_le_maxFree (l : List ℕ) :
    addRothNumber ((l.map (Nat.cast : ℕ → ℤ)).toFinset) ≤ maxFree [] l :=
  addRothNumber_le_maxFree (Nat.castAddMonoidHom ℤ) Nat.cast_injective l

theorem card_map_toFinset {α : Type*} [DecidableEq α] {c : ℕ → α} (hc : Function.Injective c)
    {l : List ℕ} (hl : l.Nodup) : ((l.map c).toFinset).card = l.length := by
  rw [List.toFinset_card_of_nodup (hl.map hc), List.length_map]

end Erdos201
