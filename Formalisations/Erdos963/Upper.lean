/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Formalisations.Erdos963.Main

/-!
# Erdős Problem 963: upper bounds, and the exact value of `f n` for `n ≤ 49`

`Formalisations/Erdos963/Main.lean` proves lower bounds for `f n`, the largest `k` such that every
set of `n` real numbers contains a dissociated subset with `k` elements.  This file proves the
matching upper bounds by exhibiting sets without large dissociated subsets, namely the sets
`{±t : t ∈ T} ∪ {0}` (or subsets of them) for

* `T = {1}`, `T = {1, 2, 3}`, `T = {1, …, 6}`,
* `T = {1, …, 10, 12, 13, 15}` (a set found by a contributor to the discussion of the problem on
  erdosproblems.com), and
* `T = {1, …, 21, 24, 25, 27}`.

Together with the lower bounds this gives (`f_eq_zero`, …, `f_eq_five`)

| `n`   | 0, 1 | 2, 3 | 4 – 7 | 8 – 13 | 14 – 27 | 28 – 49 |
|-------|------|------|-------|--------|---------|---------|
| `f n` | 0    | 1    | 2     | 3      | 4       | 5       |

For `50 ≤ n ≤ 63` the set `{0, ±1, …, ±31}` gives `f n ≤ 6`, so that `f n` is `5` or `6`
(`f_le_six`, `f_eq_five_or_six`).

That a set `T` of positive integers has no `k + 1` elements with distinct subset sums is checked by
a small search program `noDiss`, which is evaluated by the Lean kernel and proved correct below
(`noDiss_sound`).  The search keeps the set of subset sums of the elements chosen so far as a bit
mask.
-/

namespace Erdos963

open Finset

/-! ### A search for sets of integers without dissociated subsets -/

/-- `noDiss need mask rest = true` if it is impossible to choose `need` further elements from the
list `rest` such that all subset sums of the chosen elements stay distinct.  Here bit `s` of `mask`
is set iff `s` is a subset sum of the elements chosen so far. -/
def noDiss : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => true
  | need + 1, mask, e :: rest =>
      if rest.length < need then true
      else
        (if mask &&& (mask <<< e) = 0 then noDiss need (mask ||| (mask <<< e)) rest else true) &&
          noDiss (need + 1) mask rest

/-- All subsets of `C` have different sums. -/
def SumDistinct (C : Finset ℕ) : Prop :=
  ∀ S ⊆ C, ∀ S' ⊆ C, ∑ x ∈ S, x = ∑ x ∈ S', x → S = S'

theorem SumDistinct.mono {C D : Finset ℕ} (h : SumDistinct D) (hCD : C ⊆ D) : SumDistinct C :=
  fun S hS S' hS' hsum => h S (hS.trans hCD) S' (hS'.trans hCD) hsum

/-- `mask` is the set of subset sums of `C`, written as a bit mask. -/
def MaskOf (mask : ℕ) (C : Finset ℕ) : Prop :=
  ∀ s, mask.testBit s = true ↔ ∃ S ⊆ C, ∑ x ∈ S, x = s

theorem maskOf_one : MaskOf 1 ∅ := by
  intro s
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro rfl
    exact ⟨∅, Finset.Subset.refl _, by simp⟩
  · rintro ⟨S, hS, rfl⟩
    rw [Finset.subset_empty.1 hS]
    simp

theorem maskOf_insert {mask e : ℕ} {C : Finset ℕ} (hm : MaskOf mask C) (he : e ∉ C) :
    MaskOf (mask ||| (mask <<< e)) (insert e C) := by
  intro s
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨hge, h⟩)
    · obtain ⟨S, hS, rfl⟩ := (hm s).1 h
      exact ⟨S, hS.trans (Finset.subset_insert _ _), rfl⟩
    · obtain ⟨S, hS, hsum⟩ := (hm (s - e)).1 h
      refine ⟨insert e S, Finset.insert_subset_insert _ hS, ?_⟩
      rw [Finset.sum_insert fun h' => he (hS h'), hsum]
      omega
  · rintro ⟨S, hS, rfl⟩
    by_cases heS : e ∈ S
    · right
      have hsum := Finset.add_sum_erase S (fun x => x) heS
      refine ⟨by omega, (hm _).2 ⟨S.erase e, ?_, by omega⟩⟩
      intro t ht
      rcases Finset.mem_insert.1 (hS (Finset.mem_of_mem_erase ht)) with rfl | h
      · exact absurd rfl (Finset.ne_of_mem_erase ht)
      · exact h
    · left
      exact (hm _).2 ⟨S, fun t ht =>
        (Finset.mem_insert.1 (hS ht)).resolve_left fun h => heS (h ▸ ht), rfl⟩

/-- If `insert e C` has distinct subset sums, then the masks of `C` and of `C + e` are disjoint. -/
theorem and_shiftLeft_eq_zero {mask e : ℕ} {C : Finset ℕ} (hm : MaskOf mask C) (he : e ∉ C)
    (hd : SumDistinct (insert e C)) : mask &&& (mask <<< e) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftLeft]
  by_contra hne
  simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hne
  obtain ⟨h1, hge, h2⟩ := hne
  obtain ⟨S₁, hS₁, hsum₁⟩ := (hm j).1 h1
  obtain ⟨S₂, hS₂, hsum₂⟩ := (hm (j - e)).1 h2
  have heS₂ : e ∉ S₂ := fun h => he (hS₂ h)
  have heS₁ : e ∉ S₁ := fun h => he (hS₁ h)
  have := hd (insert e S₂) (Finset.insert_subset_insert e hS₂) S₁
    (hS₁.trans (Finset.subset_insert _ _)) (by rw [Finset.sum_insert heS₂, hsum₂, hsum₁]; omega)
  exact heS₁ (this ▸ Finset.mem_insert_self e S₂)

/-- **Soundness of the search.** -/
theorem noDiss_sound : ∀ (rest : List ℕ) (need mask : ℕ) (C : Finset ℕ), MaskOf mask C →
    noDiss need mask rest = true → ∀ D : Finset ℕ, D ⊆ rest.toFinset → Disjoint C D →
      D.card = need → ¬ SumDistinct (C ∪ D)
  | [], need, mask, C, _, h, D, hD, _, hcard => by
      have hD0 : D = ∅ := Finset.subset_empty.1 (by simpa using hD)
      subst hD0
      rw [Finset.card_empty] at hcard
      subst hcard
      simp [noDiss] at h
  | e :: rest, 0, mask, C, _, h, D, _, _, _ => by simp [noDiss] at h
  | e :: rest, need + 1, mask, C, hm, h, D, hD, hdisj, hcard => by
      intro hsd
      rw [noDiss] at h
      by_cases hlen : rest.length < need
      · -- not enough elements left
        have h1 : D.card ≤ (e :: rest).toFinset.card := Finset.card_le_card hD
        have h2 : (e :: rest).toFinset.card ≤ (e :: rest).length := List.toFinset_card_le _
        simp only [List.length_cons] at h2
        omega
      · rw [ite_eq_right hlen, Bool.and_eq_true] at h
        by_cases heD : e ∈ D
        · have heC : e ∉ C := fun hc => Finset.disjoint_left.1 hdisj hc heD
          have hsub : insert e C ⊆ C ∪ D := by
            intro t ht
            rcases Finset.mem_insert.1 ht with rfl | ht
            · exact Finset.mem_union_right _ heD
            · exact Finset.mem_union_left _ ht
          have hzero := and_shiftLeft_eq_zero hm heC (hsd.mono hsub)
          have h1 := h.1
          rw [ite_eq_left hzero] at h1
          refine noDiss_sound rest need _ (insert e C) (maskOf_insert hm heC) h1 (D.erase e) ?_ ?_ ?_ ?_
          · intro t ht
            have := hD (Finset.mem_of_mem_erase ht)
            rw [List.toFinset_cons, Finset.mem_insert] at this
            exact this.resolve_left (Finset.ne_of_mem_erase ht)
          · rw [Finset.disjoint_left]
            intro t ht ht'
            rcases Finset.mem_insert.1 ht with rfl | ht
            · exact Finset.ne_of_mem_erase ht' rfl
            · exact Finset.disjoint_left.1 hdisj ht (Finset.mem_of_mem_erase ht')
          · rw [Finset.card_erase_of_mem heD, hcard]
            rfl
          · have heq : insert e C ∪ D.erase e = C ∪ D := by
              ext t
              simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ((rfl | h) | ⟨_, h⟩)
                · exact Or.inr heD
                · exact Or.inl h
                · exact Or.inr h
              · rintro (h | h)
                · exact Or.inl (Or.inr h)
                · by_cases hte : t = e
                  · exact Or.inl (Or.inl hte)
                  · exact Or.inr ⟨hte, h⟩
            rw [heq]
            exact hsd
        · refine noDiss_sound rest (need + 1) mask C hm h.2 D ?_ hdisj hcard hsd
          intro t ht
          have := hD ht
          rw [List.toFinset_cons, Finset.mem_insert] at this
          exact this.resolve_left fun hte => heD (hte ▸ ht)

/-! ### Tuples of integers and of real numbers -/

/-- A tuple of natural numbers with no signed relation has distinct subset sums. -/
theorem sumDistinct_of_noRel {k : ℕ} (n : Fin k → ℕ) (h : NoRel fun i => (n i : ℤ)) :
    SumDistinct (Finset.univ.image n) := by
  classical
  have hinj : Function.Injective n := fun i j hij => h.injective (by simp only [hij])
  intro S hS S' hS' hsum
  have key : ∀ V : Finset ℕ, V ⊆ Finset.univ.image n →
      ((∑ t ∈ V, t : ℕ) : ℤ) = ∑ i, if n i ∈ V then (n i : ℤ) else 0 := by
    intro V hV
    have hVeq : V = (Finset.univ.filter fun i => n i ∈ V).image n := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ht
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hV ht)
        exact ⟨i, ht, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    conv_lhs => rw [hVeq]
    rw [Finset.sum_image fun i _ j _ hij => hinj hij, Nat.cast_sum, Finset.sum_filter]
  set ε : Fin k → ℤ := fun i => (if n i ∈ S then 1 else 0) - (if n i ∈ S' then 1 else 0) with hε
  have hε3 : ∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1 := by
    intro i
    simp only [hε]
    split_ifs <;> simp
  have hzero : ∑ i, ε i * (n i : ℤ) = 0 := by
    have h3 : ∑ i, ε i * (n i : ℤ) =
        (∑ i, if n i ∈ S then (n i : ℤ) else 0) - ∑ i, if n i ∈ S' then (n i : ℤ) else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hε]
      split_ifs <;> ring
    rw [h3, ← key S hS, ← key S' hS', hsum, sub_self]
  have hall := h ε hε3 hzero
  ext t
  constructor
  · intro ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hS ht)
    have := hall i
    simp only [hε, ht, ite_true] at this
    by_contra hnot
    simp [hnot] at this
  · intro ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hS' ht)
    have := hall i
    simp only [hε, ht, ite_true] at this
    by_contra hnot
    simp [hnot] at this

/-- If the search succeeds for the list `L`, no `k + 1` elements of `L` are free of signed
relations. -/
theorem not_noRel_of_noDiss {L : List ℕ} {k : ℕ} (h : noDiss (k + 1) 1 L = true)
    (n : Fin (k + 1) → ℕ) (hn : ∀ i, n i ∈ L) : ¬ NoRel fun i => (n i : ℤ) := by
  intro hrel
  have hinj : Function.Injective n := fun i j hij => hrel.injective (by simp only [hij])
  refine noDiss_sound L (k + 1) 1 ∅ maskOf_one h (Finset.univ.image n) ?_ (Finset.disjoint_empty_left _)
    ?_ ?_
  · intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact List.mem_toFinset.2 (hn i)
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.empty_union]
    exact sumDistinct_of_noRel n hrel

/-- A dissociated tuple of real numbers which are, up to sign, integers gives a tuple of integers
with no signed relation.  (The converse of `addDissociated_range_of_noRel`.) -/
theorem noRel_of_addDissociated {k : ℕ} (y : Fin k → ℝ) (hy : Function.Injective y)
    (h : AddDissociated (Set.range y)) (x : Fin k → ℤ)
    (hx : ∀ i, (x i : ℝ) = y i ∨ (x i : ℝ) = -y i) : NoRel x := by
  classical
  intro ε hε hsum
  set s : Fin k → ℤ := fun i => if (x i : ℝ) = y i then 1 else -1 with hs
  have hxs : ∀ i, (x i : ℝ) = (s i : ℝ) * y i := by
    intro i
    simp only [hs]
    split_ifs with h1
    · simp [h1]
    · rcases hx i with h2 | h2
      · exact absurd h2 h1
      · rw [h2]; push_cast; ring
  set δ : Fin k → ℤ := fun i => ε i * s i with hδ
  have hδ3 : ∀ i, δ i = -1 ∨ δ i = 0 ∨ δ i = 1 := by
    intro i
    simp only [hδ, hs]
    rcases hε i with e | e | e <;> split_ifs <;> simp [e]
  have hsumR : ∑ i, (δ i : ℝ) * y i = 0 := by
    have h1 : ((∑ i, ε i * x i : ℤ) : ℝ) = 0 := by rw [hsum]; simp
    push_cast at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hxs i]
    simp only [hδ]
    push_cast
    ring
  set U : Finset ℝ := (Finset.univ.filter fun i => δ i = 1).image y with hU
  set V : Finset ℝ := (Finset.univ.filter fun i => δ i = -1).image y with hV
  have hUsum : ∑ t ∈ U, t = ∑ i, if δ i = 1 then y i else 0 := by
    rw [hU, Finset.sum_image fun i _ j _ hij => hy hij, Finset.sum_filter]
  have hVsum : ∑ t ∈ V, t = ∑ i, if δ i = -1 then y i else 0 := by
    rw [hV, Finset.sum_image fun i _ j _ hij => hy hij, Finset.sum_filter]
  have hUV : ∑ t ∈ U, t = ∑ t ∈ V, t := by
    have hdiff : ∑ i, ((if δ i = 1 then y i else 0) - (if δ i = -1 then y i else 0)) =
        ∑ i, (δ i : ℝ) * y i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hδ3 i with e | e | e <;> simp [e]
    rw [hUsum, hVsum, ← sub_eq_zero, ← Finset.sum_sub_distrib, hdiff, hsumR]
  have hUr : (U : Set ℝ) ⊆ Set.range y := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    exact ⟨i, rfl⟩
  have hVr : (V : Set ℝ) ⊆ Set.range y := by
    intro t ht
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
    exact ⟨i, rfl⟩
  have hEq : U = V := h hUr hVr hUV
  have hδ0 : ∀ i, δ i = 0 := by
    intro i
    rcases hδ3 i with e | e | e
    · have hmem : y i ∈ V := Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩, rfl⟩
      rw [← hEq] at hmem
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmem
      have hji' := hy hji
      subst hji'
      have := (Finset.mem_filter.1 hj).2
      omega
    · exact e
    · have hmem : y i ∈ U := Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩, rfl⟩
      rw [hEq] at hmem
      obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hmem
      have hji' := hy hji
      subst hji'
      have := (Finset.mem_filter.1 hj).2
      omega
  intro i
  have h1 := hδ0 i
  have h2 : s i ≠ 0 := by
    simp only [hs]
    split_ifs <;> simp
  exact (mul_eq_zero.1 h1).resolve_right h2

/-- If the search succeeds for the list `L`, then a dissociated set of real numbers all of which
are `0` or of the form `±t` with `t ∈ L` has at most `k` elements. -/
theorem card_le_of_noDiss {L : List ℕ} {k : ℕ} (h : noDiss (k + 1) 1 L = true) (B : Finset ℝ)
    (hB : AddDissociated (B : Set ℝ))
    (hBL : ∀ b ∈ B, b = 0 ∨ ∃ t ∈ L, b = (t : ℝ) ∨ b = -(t : ℝ)) : B.card ≤ k := by
  classical
  by_contra hcard
  obtain ⟨B', hB'B, hB'⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ B.card by omega)
  set y : Fin (k + 1) → ℝ := fun i => B'.orderEmbOfFin hB' i with hy
  have hyinj : Function.Injective y := (B'.orderEmbOfFin hB').injective
  have hyB : ∀ i, y i ∈ B := fun i => hB'B (Finset.orderEmbOfFin_mem B' hB' i)
  have hdiss : AddDissociated (Set.range y) := by
    refine AddDissociated.subset ?_ hB
    rintro _ ⟨i, rfl⟩
    exact hyB i
  -- no element is zero
  have hne : ∀ i, y i ≠ 0 := by
    intro i h0
    have hsub : ((({y i} : Finset ℝ)) : Set ℝ) ⊆ Set.range y := by
      intro t ht
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at ht
      exact ⟨i, ht.symm⟩
    have hemp : ((∅ : Finset ℝ) : Set ℝ) ⊆ Set.range y := by simp
    have := hdiss hsub hemp (by simp [h0])
    simp at this
  have hex : ∀ i, ∃ t ∈ L, y i = (t : ℝ) ∨ y i = -(t : ℝ) := fun i =>
    (hBL (y i) (hyB i)).resolve_left (hne i)
  choose n hnL hny using hex
  refine not_noRel_of_noDiss h n hnL (noRel_of_addDissociated y hyinj hdiss _ fun i => ?_)
  rcases hny i with h1 | h1
  · left
    rw [h1]
    simp
  · right
    rw [h1]
    simp

/-! ### Upper bounds for `f` -/

/-- If `A` has `n` elements and all dissociated subsets of `A` have at most `m` elements, then
`f n ≤ m`. -/
theorem f_le {n m : ℕ} (A : Finset ℝ) (hA : A.card = n)
    (h : ∀ B ⊆ A, AddDissociated (B : Set ℝ) → B.card ≤ m) : f n ≤ m := by
  refine csSup_le ⟨0, fun A' _ => ⟨∅, Finset.empty_subset _, Nat.zero_le _, by simp⟩⟩ ?_
  intro k hk
  obtain ⟨B, hBA, hkB, hB⟩ := hk A hA
  exact hkB.trans (h B hBA hB)

/-- If the search succeeds for a list `L` of distinct positive integers, then `f n ≤ k` for all
`n ≤ 2 * L.length + 1`: take `n` of the numbers `0` and `±t`, `t ∈ L`. -/
theorem f_le_of_noDiss {L : List ℕ} {k n : ℕ} (hpos : ∀ t ∈ L, 0 < t) (hnd : L.Nodup)
    (h : noDiss (k + 1) 1 L = true) (hn : n ≤ 2 * L.length + 1) : f n ≤ k := by
  classical
  set P : Finset ℝ := L.toFinset.image fun t : ℕ => (t : ℝ) with hP
  have hPmem : ∀ p ∈ P, ∃ t ∈ L, p = (t : ℝ) := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    exact ⟨t, List.mem_toFinset.1 ht, rfl⟩
  have hPpos : ∀ p ∈ P, 0 < p := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := hPmem p hp
    exact_mod_cast hpos t ht
  have hPcard : P.card = L.length := by
    rw [hP, Finset.card_image_of_injective _ Nat.cast_injective, List.toFinset_card_of_nodup hnd]
  have hNcard : (P.image fun p => -p).card = L.length := by
    rw [Finset.card_image_of_injective _ neg_injective, hPcard]
  have hdisj : Disjoint P (P.image fun p => -p) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hp'
    have h1 := hPpos p hp
    have h2 := hPpos q hq
    linarith
  have h0 : (0 : ℝ) ∉ P ∪ P.image fun p => -p := by
    intro h0
    rcases Finset.mem_union.1 h0 with h0 | h0
    · exact lt_irrefl _ (hPpos 0 h0)
    · obtain ⟨q, hq, hq0⟩ := Finset.mem_image.1 h0
      have := hPpos q hq
      linarith
  have hUcard : (insert (0 : ℝ) (P ∪ P.image fun p => -p)).card = 2 * L.length + 1 := by
    rw [Finset.card_insert_of_notMem h0, Finset.card_union_of_disjoint hdisj, hPcard, hNcard]
    ring
  obtain ⟨A, hAU, hA⟩ := Finset.exists_subset_card_eq (hUcard ▸ hn)
  refine f_le A hA fun B hBA hB => card_le_of_noDiss h B hB fun b hb => ?_
  rcases Finset.mem_insert.1 (hAU (hBA hb)) with h1 | h1
  · exact Or.inl h1
  · right
    rcases Finset.mem_union.1 h1 with h2 | h2
    · obtain ⟨t, ht, rfl⟩ := hPmem b h2
      exact ⟨t, ht, Or.inl rfl⟩
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 h2
      obtain ⟨t, ht, rfl⟩ := hPmem q hq
      exact ⟨t, ht, Or.inr rfl⟩

/-! ### Exact values -/

/-- `f 0 = f 1 = 0`: the set `{0}` has no nonempty dissociated subset. -/
theorem f_eq_zero {n : ℕ} (h : n ≤ 1) : f n = 0 :=
  Nat.le_zero.1 (f_le_of_noDiss (L := []) (by simp) (by simp) (by decide) (by simpa using h))

/-- `f 2 = f 3 = 1`: witnessed by `{-1, 0, 1}`. -/
theorem f_eq_one {n : ℕ} (h2 : 2 ≤ n) (h3 : n ≤ 3) : f n = 1 :=
  le_antisymm (f_le_of_noDiss (L := [1]) (by decide) (by decide) (by decide +kernel) (by simpa using h3))
    (one_le_f h2)

/-- `f n = 2` for `4 ≤ n ≤ 7`: witnessed by `{0, ±1, ±2, ±3}`. -/
theorem f_eq_two {n : ℕ} (h4 : 4 ≤ n) (h7 : n ≤ 7) : f n = 2 :=
  le_antisymm (f_le_of_noDiss (L := [1, 2, 3]) (by decide) (by decide) (by decide +kernel)
    (by simpa using h7)) (two_le_f h4)

/-- `f n = 3` for `8 ≤ n ≤ 13`: witnessed by `{0, ±1, …, ±6}`. -/
theorem f_eq_three {n : ℕ} (h8 : 8 ≤ n) (h13 : n ≤ 13) : f n = 3 :=
  le_antisymm (f_le_of_noDiss (L := [1, 2, 3, 4, 5, 6]) (by decide) (by decide) (by decide +kernel)
    (by simpa using h13)) (three_le_f h8)

/-- `f n = 4` for `14 ≤ n ≤ 27`: witnessed by `{0} ∪ {±t : t ∈ {1, …, 10, 12, 13, 15}}`. -/
theorem f_eq_four {n : ℕ} (h14 : 14 ≤ n) (h27 : n ≤ 27) : f n = 4 :=
  le_antisymm (f_le_of_noDiss (L := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15]) (by decide)
    (by decide) (by decide +kernel) (by simpa using h27)) (four_le_f h14)

/-- `f n = 5` for `28 ≤ n ≤ 49`: witnessed by `{0} ∪ {±t : t ∈ {1, …, 21, 24, 25, 27}}`. -/
theorem f_eq_five {n : ℕ} (h28 : 28 ≤ n) (h49 : n ≤ 49) : f n = 5 :=
  le_antisymm (f_le_of_noDiss
    (L := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 24, 25, 27])
    (by decide) (by decide) (by decide +kernel) (by simpa using h49)) (five_le_f h28)

/-! ### The range `50 ≤ n ≤ 63`

Here the lower bound `5 ≤ f n` is all that `Main.lean` proves.  From above, the set
`{0, ±1, …, ±31}` shows `f n ≤ 6`: there are no seven numbers in `{1, …, 31}` with distinct subset
sums.  (This is a known fact about sets with distinct subset sums; the smallest possible largest
element of such a set with seven elements is `44`.)  So `f n` is `5` or `6` for these `n`.

The search for `{1, …, 31}` is cut into nine pieces, each checked by the kernel on its own, to keep
the memory needed for the check small. -/

/-- One step of the search, on a list of the form `[s, s + 1, …]`. -/
theorem noDiss_range'_succ (need mask s len : ℕ) (hlen : need ≤ len)
    (h1 : noDiss need (mask ||| (mask <<< s)) (List.range' (s + 1) len) = true)
    (h2 : noDiss (need + 1) mask (List.range' (s + 1) len) = true) :
    noDiss (need + 1) mask (List.range' s (len + 1)) = true := by
  rw [List.range'_succ, noDiss, List.length_range']
  have hlen' : ¬ len < need := by omega
  rw [ite_eq_right hlen', h1, h2]
  split_ifs <;> rfl

private theorem nd31_1 : noDiss 6 (1 ||| (1 <<< 1)) (List.range' 2 30) = true := by decide +kernel
private theorem nd31_2 : noDiss 6 (1 ||| (1 <<< 2)) (List.range' 3 29) = true := by decide +kernel
private theorem nd31_3 : noDiss 6 (1 ||| (1 <<< 3)) (List.range' 4 28) = true := by decide +kernel
private theorem nd31_4 : noDiss 6 (1 ||| (1 <<< 4)) (List.range' 5 27) = true := by decide +kernel
private theorem nd31_5 : noDiss 6 (1 ||| (1 <<< 5)) (List.range' 6 26) = true := by decide +kernel
private theorem nd31_6 : noDiss 6 (1 ||| (1 <<< 6)) (List.range' 7 25) = true := by decide +kernel
private theorem nd31_7 : noDiss 6 (1 ||| (1 <<< 7)) (List.range' 8 24) = true := by decide +kernel
private theorem nd31_8 : noDiss 6 (1 ||| (1 <<< 8)) (List.range' 9 23) = true := by decide +kernel
private theorem nd31_9 : noDiss 7 1 (List.range' 9 23) = true := by decide +kernel

/-- There are no seven numbers in `{1, …, 31}` with distinct subset sums. -/
theorem noDiss_range_31 : noDiss 7 1 (List.range' 1 31) = true :=
  noDiss_range'_succ 6 1 1 30 (by norm_num) nd31_1 <|
  noDiss_range'_succ 6 1 2 29 (by norm_num) nd31_2 <|
  noDiss_range'_succ 6 1 3 28 (by norm_num) nd31_3 <|
  noDiss_range'_succ 6 1 4 27 (by norm_num) nd31_4 <|
  noDiss_range'_succ 6 1 5 26 (by norm_num) nd31_5 <|
  noDiss_range'_succ 6 1 6 25 (by norm_num) nd31_6 <|
  noDiss_range'_succ 6 1 7 24 (by norm_num) nd31_7 <|
  noDiss_range'_succ 6 1 8 23 (by norm_num) nd31_8 nd31_9

/-- `f n ≤ 6` for `n ≤ 63`: witnessed by `{0, ±1, …, ±31}`. -/
theorem f_le_six {n : ℕ} (h63 : n ≤ 63) : f n ≤ 6 :=
  f_le_of_noDiss (L := List.range' 1 31) (fun t ht => by rw [List.mem_range'_1] at ht; omega)
    List.nodup_range' noDiss_range_31 (by simpa using h63)

/-- For `50 ≤ n ≤ 63`, `f n` is `5` or `6`.  (The conjecture of Erdős Problem 963 only asks for
`5 ≤ f n` here.) -/
theorem f_eq_five_or_six {n : ℕ} (h50 : 50 ≤ n) (h63 : n ≤ 63) : f n = 5 ∨ f n = 6 := by
  have h1 := five_le_f (n := n) (by omega)
  have h2 := f_le_six h63
  omega

end Erdos963
