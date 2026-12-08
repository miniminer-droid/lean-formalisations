/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Sort
import Formalisations.Erdos530.Defs
import Formalisations.Erdos530.Soundness

/-!
# Erdős Problem 530: from case trees to sets of numbers

`ValidAt false N k []` says that every strictly increasing configuration of `N` real numbers
contains `k` points forming a Sidon set; `ValidAt true N k []` says that this is so unless the
configuration is an arithmetic progression.  This file

* provides the lemmas used to put the checked pieces of a case tree together
  (`holes_cons`, `validAt_of_children`, `ValidAt.mirror`);
* translates these statements into statements about finite sets:
  `exists_sidon_of_validAt`: every `N`-element subset of an ordered additive structure which
  embeds into `ℝ` (for example `ℤ` or `ℝ`) has a `k`-element Sidon subset;
  `exists_sidon_or_isAPOfLength`: every set of `N` real numbers has a `k`-element Sidon subset or
  is an arithmetic progression.
-/

namespace Erdos530

/-! ### Putting pieces together -/

theorem holes_nil {ap : Bool} {N k : ℕ} : ∀ p ∈ ([] : List (List Quad)), ValidAt ap N k p := by
  intro p hp
  simp at hp

theorem holes_cons {ap : Bool} {N k : ℕ} {q : List Quad} {l : List (List Quad)}
    (h : ValidAt ap N k q) (hl : ∀ p ∈ l, ValidAt ap N k p) : ∀ p ∈ q :: l, ValidAt ap N k p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact h
  · exact hl p hp

theorem all_nil {P : Quad → Prop} : ∀ σ ∈ ([] : List Quad), P σ := by
  intro σ hσ
  simp at hσ

theorem all_cons {P : Quad → Prop} {τ : Quad} {l : List Quad} (h : P τ)
    (hl : ∀ σ ∈ l, P σ) : ∀ σ ∈ τ :: l, P σ := by
  intro σ hσ
  rcases List.mem_cons.mp hσ with rfl | hσ
  · exact h
  · exact hl σ hσ

/-- A node of a case tree, as a statement: if the subset `S` is fine, and all the cases "the
equation of the quad `τ` of `S` holds" are valid, then the node is valid. -/
theorem validAt_of_children {ap : Bool} {N k : ℕ} {path : List Quad} (S : List ℕ)
    (hS : validSubset N k S = true) (h : ∀ τ ∈ quadsOf S, ValidAt ap N k (τ :: path)) :
    ValidAt ap N k path := by
  intro x hx hstrict
  by_cases hall : ∀ τ ∈ quadsOf S, sF τ x ≠ 0
  · exact Or.inl (goodSet_of_list hS hall)
  · simp only [ne_eq, not_forall, not_not] at hall
    obtain ⟨τ, hτ, h0⟩ := hall
    exact h τ hτ x (hx.cons h0) hstrict

/-- Reversing the order of a configuration turns the equation of the quad `(a, b, c, d)` into the
equation of `(N - 1 - d, N - 1 - c, N - 1 - b, N - 1 - a)`. -/
theorem ValidAt.mirror {ap : Bool} {N k a b c d : ℕ} (ha : a < N) (hb : b < N) (hc : c < N)
    (hd : d < N) (h : ValidAt ap N k [(a, b, c, d)]) :
    ValidAt ap N k [(N - 1 - d, N - 1 - c, N - 1 - b, N - 1 - a)] := by
  intro x hx hstrict
  have hτ : x (N - 1 - d) + x (N - 1 - a) - x (N - 1 - c) - x (N - 1 - b) = 0 :=
    hx.1.2.2 (N - 1 - d, N - 1 - c, N - 1 - b, N - 1 - a) List.mem_cons_self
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
  have hx' : InC N [(a, b, c, d)] x' := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · show (if 0 < N then x (N - 1) - x (N - 1 - 0) else 0) = 0
      split_ifs <;> simp
    · intro i hi
      show (if i < N then _ else 0) = 0
      rw [ite_eq_right (by omega)]
    · intro σ hσ
      rw [List.mem_singleton.mp hσ, sF_apply]
      show x' a + x' d - x' b - x' c = 0
      rw [hx'val a ha, hx'val b hb, hx'val c hc, hx'val d hd]
      linarith
    · intro t
      rw [gapF_apply]
      split_ifs with ht
      · linarith [hstrict' t ht]
      · exact le_rfl
  rcases h x' hx' hstrict' with ⟨S, hcard, hSN, hfree⟩ | ⟨hap, δ, hδ⟩
  · have hinj : Set.InjOn (fun i => N - 1 - i) (S : Set ℕ) := by
      intro i hi j hj hij
      have := hSN i hi
      have := hSN j hj
      simp only at hij
      omega
    refine Or.inl ⟨S.image fun i => N - 1 - i, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn hinj, hcard]
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      have := hSN j hj
      omega
    · intro a' ha' b' hb' c' hc' d' hd' hab hbc hcd heq
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb'
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc'
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd'
      have hiN := hSN i hi
      have hjN := hSN j hj
      have hlN := hSN l hl
      have hmN := hSN m hm
      refine hfree m hm l hl j hj i hi (by omega) (by omega) (by omega) ?_
      rw [hx'val i hiN, hx'val j hjN, hx'val l hlN, hx'val m hmN]
      linarith
  · -- the mirror image of an arithmetic progression is an arithmetic progression
    refine Or.inr ⟨hap, δ, fun i hi => ?_⟩
    have h0 : x 0 = 0 := hx.1.1
    have h1 : x (N - 1) - x 0 = ((N - 1 : ℕ) : ℝ) * δ := by
      have e := hδ (N - 1) (by omega)
      rw [hx'val (N - 1) (by omega), Nat.sub_self] at e
      exact e
    have h2 : x (N - 1) - x i = ((N - 1 - i : ℕ) : ℝ) * δ := by
      have e := hδ (N - 1 - i) (by omega)
      rw [hx'val (N - 1 - i) (by omega), show N - 1 - (N - 1 - i) = i by omega] at e
      exact e
    have h3 : ((N - 1 : ℕ) : ℝ) = ((N - 1 - i : ℕ) : ℝ) + (i : ℝ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [h3] at h1
    linarith

/-! ### Finite sets of numbers -/

/-- In a strictly increasing configuration, a coincidence `y p + y r = y q + y s` between points
of a good subset, written with `p ≤ r` and `q ≤ s`, is trivial. -/
theorem eq_of_sum_eq_sorted {y : ℕ → ℝ} {N : ℕ} {S : Finset ℕ} (hSN : ∀ i ∈ S, i < N)
    (hy : ∀ i j, i < j → j < N → y i < y j)
    (hfree : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b ≤ c → c < d → y a + y d ≠ y b + y c)
    {p r q s : ℕ} (hp : p ∈ S) (hr : r ∈ S) (hq : q ∈ S) (hs : s ∈ S) (hpr : p ≤ r)
    (hqs : q ≤ s) (h : y p + y r = y q + y s) : p = q ∧ r = s := by
  rcases lt_trichotomy p q with hpq | hpq | hpq
  · exfalso
    have h1 := hy p q hpq (hSN q hq)
    have h2 : s < r := by
      by_contra hcon
      rcases (not_lt.mp hcon).eq_or_lt with e | e
      · subst e; linarith
      · have := hy r s e (hSN s hs); linarith
    exact hfree p hp q hq s hs r hr hpq hqs h2 h
  · subst hpq
    refine ⟨rfl, ?_⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with e | e
    · have := hy r s e (hSN s hs); linarith
    · have := hy s r e (hSN r hr); linarith
  · exfalso
    have h1 := hy q p hpq (hSN p hp)
    have h2 : r < s := by
      by_contra hcon
      rcases (not_lt.mp hcon).eq_or_lt with e | e
      · subst e; linarith
      · have := hy s r e (hSN r hr); linarith
    exact hfree q hq p hp r hr s hs hpq hpr h2 h.symm

/-- What a checked case tree says about finite sets.  Here `α` is any ordered additive structure
with a strictly increasing map `f` to `ℝ` which respects the equation `a + d = b + c`; for example
`ℤ` or `ℝ`.  Every `N`-element subset `A` of `α` has a `k`-element Sidon subset, or (if `ap = true`)
the elements of `A`, in increasing order, are mapped by `f` to an arithmetic progression. -/
theorem sidon_or_ap_of_validAt {α : Type*} [LinearOrder α] [AddCommMonoid α] (f : α → ℝ)
    (hf : StrictMono f) (hadd : ∀ a b c d : α, a + d = b + c → f a + f d = f b + f c)
    {ap : Bool} {N k : ℕ} (h : ValidAt ap N k []) (A : Finset α) (hA : A.card = N) :
    (∃ B ⊆ A, B.card = k ∧ IsSidon (B : Set α)) ∨
      (ap = true ∧ ∃ a δ : ℝ, ∀ i : Fin N, f (A.orderEmbOfFin hA i) = a + (i : ℕ) * δ) := by
  classical
  let e : Fin N ↪o α := A.orderEmbOfFin hA
  let y : ℕ → ℝ := fun i => if hi : i < N then f (e ⟨i, hi⟩) else 0
  have hy : ∀ i (hi : i < N), y i = f (e ⟨i, hi⟩) := fun i hi => dite_eq_left hi
  let x : ℕ → ℝ := fun i => if i < N then y i - y 0 else 0
  have hx : ∀ i, i < N → x i = y i - y 0 := fun i hi => ite_eq_left hi
  have hxlt : ∀ i j, i < j → j < N → x i < x j := by
    intro i j hij hj
    rw [hx i (by omega), hx j hj, hy i (by omega), hy j hj]
    have : e ⟨i, by omega⟩ < e ⟨j, hj⟩ := e.strictMono (Fin.mk_lt_mk.mpr hij)
    linarith [hf this]
  have hstrict : ∀ t, t + 1 < N → x t < x (t + 1) := fun t ht => hxlt t (t + 1) (by omega) ht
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
  rcases h x hInC hstrict with ⟨S, hcard, hSN, hfree⟩ | ⟨hap, δ, hδ⟩
  swap
  · refine Or.inr ⟨hap, y 0, δ, fun i => ?_⟩
    have h1 := hδ i i.2
    rw [hx i i.2, hy i i.2] at h1
    show f (e i) = y 0 + (i : ℕ) * δ
    have h2 : e ⟨i, i.2⟩ = e i := rfl
    rw [h2] at h1
    linarith
  left
  let g : {i // i ∈ S} ↪ α :=
    ⟨fun i => e ⟨i.1, hSN i.1 i.2⟩, fun i j hij => by
      have := e.injective hij
      exact Subtype.ext (Fin.mk.inj this)⟩
  refine ⟨S.attach.map g, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp ha
    exact A.orderEmbOfFin_mem hA _
  · rw [Finset.card_map, Finset.card_attach, hcard]
  · intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi₁)
    obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hj₁)
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hi₂)
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hj₂)
    have hpN := hSN p.1 p.2
    have hqN := hSN q.1 q.2
    have hrN := hSN r.1 r.2
    have hsN := hSN s.1 s.2
    have key : x p.1 + x r.1 = x q.1 + x s.1 := by
      have h1 : y p.1 + y r.1 = y q.1 + y s.1 := by
        rw [hy p.1 hpN, hy q.1 hqN, hy r.1 hrN, hy s.1 hsN]
        exact hadd _ _ _ _ hsum
      rw [hx p.1 hpN, hx q.1 hqN, hx r.1 hrN, hx s.1 hsN]
      linarith
    rcases le_total p.1 r.1 with hpr | hpr <;> rcases le_total q.1 s.1 with hqs | hqs
    · obtain ⟨h1, h2⟩ := eq_of_sum_eq_sorted hSN hxlt hfree p.2 r.2 q.2 s.2 hpr hqs key
      exact Or.inl ⟨congrArg g (Subtype.ext h1), congrArg g (Subtype.ext h2)⟩
    · obtain ⟨h1, h2⟩ := eq_of_sum_eq_sorted hSN hxlt hfree p.2 r.2 s.2 q.2 hpr hqs
        (by linarith)
      exact Or.inr ⟨congrArg g (Subtype.ext h1), congrArg g (Subtype.ext h2)⟩
    · obtain ⟨h1, h2⟩ := eq_of_sum_eq_sorted hSN hxlt hfree r.2 p.2 q.2 s.2 hpr hqs
        (by linarith)
      exact Or.inr ⟨congrArg g (Subtype.ext h2), congrArg g (Subtype.ext h1)⟩
    · obtain ⟨h1, h2⟩ := eq_of_sum_eq_sorted hSN hxlt hfree r.2 p.2 s.2 q.2 hpr hqs
        (by linarith)
      exact Or.inl ⟨congrArg g (Subtype.ext h2), congrArg g (Subtype.ext h1)⟩

/-- If `ValidAt false N k []` holds then every `N`-element subset of `α` has a `k`-element Sidon
subset.  Here `α` is any ordered additive structure with a strictly increasing map to `ℝ` which
respects the equation `a + d = b + c`; for example `ℤ` or `ℝ`. -/
theorem exists_sidon_of_validAt {α : Type*} [LinearOrder α] [AddCommMonoid α] (f : α → ℝ)
    (hf : StrictMono f) (hadd : ∀ a b c d : α, a + d = b + c → f a + f d = f b + f c) {N k : ℕ}
    (h : ValidAt false N k []) (A : Finset α) (hA : A.card = N) :
    ∃ B ⊆ A, B.card = k ∧ IsSidon (B : Set α) := by
  rcases sidon_or_ap_of_validAt f hf hadd h A hA with h | ⟨h, -⟩
  · exact h
  · exact absurd h (by decide)

/-- If `ValidAt true N k []` holds then every set of `N` real numbers has a `k`-element Sidon
subset or is an arithmetic progression. -/
theorem exists_sidon_or_isAPOfLength {N k : ℕ} (h : ValidAt true N k []) (A : Finset ℝ)
    (hA : A.card = N) : (∃ B ⊆ A, B.card = k ∧ IsSidon (B : Set ℝ)) ∨ IsAPOfLength A N := by
  classical
  rcases sidon_or_ap_of_validAt id strictMono_id (fun a b c d h => h) h A hA with h | ⟨-, a, δ, h⟩
  · exact Or.inl h
  · refine Or.inr ⟨a, δ, ?_⟩
    ext z
    rw [Finset.mem_image]
    constructor
    · intro hz
      have hz' : z ∈ Set.range (A.orderEmbOfFin hA) := by
        rw [Finset.range_orderEmbOfFin]
        exact hz
      obtain ⟨i, rfl⟩ := hz'
      exact ⟨i, Finset.mem_range.mpr i.2, (h i).symm⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' := Finset.mem_range.mp hi
      have := h ⟨i, hi'⟩
      simp only [id] at this
      rw [← this]
      exact A.orderEmbOfFin_mem hA _

end Erdos530
