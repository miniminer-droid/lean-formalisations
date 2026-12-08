/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Finset.Sort
import Formalisations.Erdos201.Soundness

/-!
# Erdős Problem 201: from case trees to sets of numbers

`ValidAt N k []` says that every strictly increasing configuration of `N` real numbers contains `k`
points with no three in arithmetic progression.  This file

* provides the lemmas used to put the checked pieces of a case tree together
  (`holes_cons`, `validAt_of_children`, `ValidAt.mirror`);
* translates `ValidAt N k []` into a statement about finite sets
  (`exists_threeAPFree_of_validAt`): every `N`-element subset of an ordered additive structure which
  embeds into `ℝ` (for example `ℤ` or `ℝ`) has a `k`-element subset without three-term arithmetic
  progressions.
-/

namespace Erdos201

/-! ### Putting pieces together -/

theorem holes_nil {N k : ℕ} : ∀ p ∈ ([] : List (List Triple)), ValidAt N k p := by
  intro p hp
  simp at hp

theorem holes_cons {N k : ℕ} {q : List Triple} {l : List (List Triple)} (h : ValidAt N k q)
    (hl : ∀ p ∈ l, ValidAt N k p) : ∀ p ∈ q :: l, ValidAt N k p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact hl p hp

theorem all_nil {P : Triple → Prop} : ∀ σ ∈ ([] : List Triple), P σ := by
  intro σ hσ
  simp at hσ

theorem all_cons {P : Triple → Prop} {τ : Triple} {l : List Triple} (h : P τ)
    (hl : ∀ σ ∈ l, P σ) : ∀ σ ∈ τ :: l, P σ := by
  intro σ hσ
  rcases List.mem_cons.mp hσ with rfl | hσ
  · exact h
  · exact hl σ hσ

/-- A node of a case tree, as a statement: if the subset `S` is fine, and all the cases "the
triple `τ` of `S` is an arithmetic progression" are valid, then the node is valid. -/
theorem validAt_of_children {N k : ℕ} {path : List Triple} (S : List ℕ)
    (hS : validSubset N k S = true) (h : ∀ τ ∈ triplesOf S, ValidAt N k (τ :: path)) :
    ValidAt N k path := by
  intro x hx hstrict
  by_cases hall : ∀ τ ∈ triplesOf S, apF τ x ≠ 0
  · exact goodSet_of_list hS hall
  · simp only [ne_eq, not_forall, not_not] at hall
    obtain ⟨τ, hτ, h0⟩ := hall
    exact h τ hτ x (hx.cons h0) hstrict

/-- Reversing the order of a configuration turns the equation of the triple `(a, b, c)` into the
equation of `(N - 1 - c, N - 1 - b, N - 1 - a)`. -/
theorem ValidAt.mirror {N k a b c : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (h : ValidAt N k [(a, b, c)]) : ValidAt N k [(N - 1 - c, N - 1 - b, N - 1 - a)] := by
  intro x hx hstrict
  have hτ : x (N - 1 - c) + x (N - 1 - a) - 2 * x (N - 1 - b) = 0 :=
    hx.1.2.2 (N - 1 - c, N - 1 - b, N - 1 - a) List.mem_cons_self
  let x' : ℕ → ℝ := fun i => if i < N then x (N - 1) - x (N - 1 - i) else 0
  have hx'val : ∀ i, i < N → x' i = x (N - 1) - x (N - 1 - i) := fun i hi => ite_eq_left hi
  have hgap : ∀ t, t + 1 < N → x' (t + 1) - x' t = x (N - 1 - t) - x (N - 1 - (t + 1)) := by
    intro t ht
    rw [hx'val t (by omega), hx'val (t + 1) ht]
    ring
  have hstrict' : ∀ t, t + 1 < N → x' t < x' (t + 1) := by
    intro t ht
    have h1 := hgap t ht
    have h2 := hstrict (N - 1 - (t + 1)) (by omega)
    have h3 : N - 1 - (t + 1) + 1 = N - 1 - t := by omega
    rw [h3] at h2
    linarith
  have hx' : InC N [(a, b, c)] x' := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show (if 0 < N then x (N - 1) - x (N - 1 - 0) else 0) = 0
      split_ifs <;> simp
    · intro i hi
      show (if i < N then _ else 0) = 0
      rw [ite_eq_right (by omega)]
    · intro σ hσ
      rw [List.mem_singleton.mp hσ, apF_apply]
      show x' a + x' c - 2 * x' b = 0
      rw [hx'val a ha, hx'val b hb, hx'val c hc]
      linarith
    · intro t
      rw [gapF_apply]
      split_ifs with ht
      · linarith [hstrict' t ht]
      · exact le_rfl
  obtain ⟨S, hcard, hSN, hfree⟩ := h x' hx' hstrict'
  have hinj : Set.InjOn (fun i => N - 1 - i) (S : Set ℕ) := by
    intro i hi j hj hij
    have := hSN i hi
    have := hSN j hj
    simp only at hij
    omega
  refine ⟨S.image fun i => N - 1 - i, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hcard]
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    have := hSN j hj
    omega
  · intro a' ha' b' hb' c' hc' hab hbc heq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb'
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc'
    have hiN := hSN i hi
    have hjN := hSN j hj
    have hlN := hSN l hl
    refine hfree l hl j hj i hi (by omega) (by omega) ?_
    rw [hx'val i hiN, hx'val j hjN, hx'val l hlN]
    linarith

/-! ### Finite sets of numbers -/

/-- If `ValidAt N k []` holds then every `N`-element subset of `α` has a `k`-element subset without
three-term arithmetic progressions.  Here `α` is any ordered additive structure with a strictly
increasing map to `ℝ` which respects the equation `a + c = b + b`; for example `ℤ` or `ℝ`. -/
theorem exists_threeAPFree_of_validAt {α : Type*} [LinearOrder α] [AddMonoid α] (f : α → ℝ)
    (hf : StrictMono f) (hadd : ∀ a b c : α, a + c = b + b → f a + f c = 2 * f b) {N k : ℕ}
    (h : ValidAt N k []) (A : Finset α) (hA : A.card = N) :
    ∃ B ⊆ A, B.card = k ∧ ThreeAPFree (B : Set α) := by
  classical
  let e : Fin N ↪o α := A.orderEmbOfFin hA
  let y : ℕ → ℝ := fun i => if hi : i < N then f (e ⟨i, hi⟩) else 0
  have hy : ∀ i (hi : i < N), y i = f (e ⟨i, hi⟩) := fun i hi => dite_eq_left hi
  have hymono : ∀ i j, i ≤ j → j < N → y i ≤ y j := by
    intro i j hij hj
    rw [hy i (by omega), hy j hj]
    exact hf.monotone (e.monotone (Fin.mk_le_mk.mpr hij))
  let x : ℕ → ℝ := fun i => if i < N then y i - y 0 else 0
  have hx : ∀ i, i < N → x i = y i - y 0 := fun i hi => ite_eq_left hi
  have hstrict : ∀ t, t + 1 < N → x t < x (t + 1) := by
    intro t ht
    rw [hx t (by omega), hx (t + 1) ht, hy t (by omega), hy (t + 1) ht]
    have : e ⟨t, by omega⟩ < e ⟨t + 1, ht⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))
    linarith [hf this]
  have hInC : InC N [] x := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show (if 0 < N then y 0 - y 0 else 0) = 0
      split_ifs <;> simp
    · intro i hi
      show (if i < N then _ else 0) = 0
      rw [ite_eq_right (by omega)]
    · intro σ hσ
      simp at hσ
    · intro t
      rw [gapF_apply]
      split_ifs with ht
      · linarith [hstrict t ht]
      · exact le_rfl
  obtain ⟨S, hcard, hSN, hfree⟩ := h x hInC hstrict
  let g : {i // i ∈ S} ↪ α :=
    ⟨fun i => e ⟨i.1, hSN i.1 i.2⟩, fun i j hij => by
      have := e.injective hij
      exact Subtype.ext (Fin.mk.inj this)⟩
  refine ⟨S.attach.map g, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    exact A.orderEmbOfFin_mem hA _
  · rw [Finset.card_map, Finset.card_attach, hcard]
  · intro a ha b hb c hc habc
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ha)
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hb)
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hc)
    have hiN := hSN i.1 i.2
    have hjN := hSN j.1 j.2
    have hlN := hSN l.1 l.2
    have key : y i.1 + y l.1 = 2 * y j.1 := by
      rw [hy i.1 hiN, hy j.1 hjN, hy l.1 hlN]
      exact hadd _ _ _ habc
    have hfi : f (g i) = y i.1 := (hy i.1 hiN).symm
    have hfj : f (g j) = y j.1 := (hy j.1 hjN).symm
    apply hf.injective
    rw [hfi, hfj]
    have hcases : (i.1 < j.1 ∧ j.1 < l.1) ∨ (l.1 < j.1 ∧ j.1 < i.1) ∨
        (j.1 ≤ i.1 ∧ j.1 ≤ l.1) ∨ (i.1 ≤ j.1 ∧ l.1 ≤ j.1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exfalso
      refine hfree i.1 i.2 j.1 j.2 l.1 l.2 h1 h2 ?_
      rw [hx i.1 hiN, hx j.1 hjN, hx l.1 hlN]
      linarith
    · exfalso
      refine hfree l.1 l.2 j.1 j.2 i.1 i.2 h1 h2 ?_
      rw [hx i.1 hiN, hx j.1 hjN, hx l.1 hlN]
      linarith
    · have := hymono j.1 i.1 h1 hiN
      have := hymono j.1 l.1 h2 hlN
      linarith
    · have := hymono i.1 j.1 h1 hjN
      have := hymono l.1 j.1 h2 hjN
      linarith

end Erdos201
