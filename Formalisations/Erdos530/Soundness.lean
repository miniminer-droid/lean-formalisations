/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Positivity
import Formalisations.Erdos530.Cone
import Formalisations.Erdos530.Packed

/-!
# Erdős Problem 530: correctness of the case-tree checker

This file proves that the program of `Checker.lean` is sound: if
`checkAt ap N k holes path T = true` then every strictly increasing configuration of `N` real
numbers satisfying the equations of `path` contains `k` points forming a Sidon set
(`validAt_of_checkAt`), provided the same holds for the paths listed in `holes`.  If `ap = true`
there is one more possibility: the configuration is an arithmetic progression.

## Outline

* A packed number `v` stands for the real vector `sem v`.  A configuration is a function
  `x : ℕ → ℝ`, normalised by `x 0 = 0` and `x i = 0` for `i ≥ N`.
* `InC N Eqs x`: the normalised configuration `x` is nondecreasing and satisfies the equations
  `Eqs`.  These `x` form a cone.
* `Inv N Eqs R`: the list `R` consists of vectors of that cone, generates it, and the bit mask of
  every generator records exactly its nonzero gaps.
* `inv_root`, `step_sound`: the invariant holds at the root and is preserved by `step`.
* `pos_of_gens`: the criterion for skipping a quad.
* `Tree.check_sound`: the induction over the tree.
-/

namespace Erdos530

/-! ### Conditionals on the basic comparison functions -/

theorem cond_blt {α : Type*} (a b : ℕ) (x y : α) :
    (bif Nat.blt a b then x else y) = if a < b then x else y := by
  by_cases h : a < b
  · have : Nat.blt a b = true := by simpa [Nat.blt_eq] using h
    simp [this, h]
  · have : Nat.blt a b = false := by
      rcases hb : Nat.blt a b with _ | _
      · rfl
      · exact absurd (by simpa [Nat.blt_eq] using hb) h
    simp [this, h]

theorem cond_beq {α : Type*} (a b : ℕ) (x y : α) :
    (bif Nat.beq a b then x else y) = if a = b then x else y := by
  by_cases h : a = b
  · simp [h]
  · have : Nat.beq a b = false := by
      rcases hb : Nat.beq a b with _ | _
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    simp [this, h]

/-! ### Vectors, linear forms, cones -/

/-- The real vector stored in a packed number. -/
def sem (v : ℕ) : ℕ → ℝ := fun i => (fld v i : ℝ)

@[simp] theorem sem_apply (v i : ℕ) : sem v i = (fld v i : ℝ) := rfl

/-- The linear form `x a + x d - x b - x c` of a quad `(a, b, c, d)`. -/
def sF (τ : Quad) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x τ.1 + x τ.2.2.2 - x τ.2.1 - x τ.2.2.1
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' c x := by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem sF_apply (τ : Quad) (x : ℕ → ℝ) :
    sF τ x = x τ.1 + x τ.2.2.2 - x τ.2.1 - x τ.2.2.1 := rfl

/-- The linear form `x (t + 1) - x t` (zero when `t + 1` is not below `N`). -/
def gapF (N t : ℕ) : (ℕ → ℝ) →ₗ[ℝ] ℝ where
  toFun x := if t + 1 < N then x (t + 1) - x t else 0
  map_add' x y := by
    split_ifs
    · simp only [Pi.add_apply]; ring
    · simp
  map_smul' c x := by
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
    · simp

theorem gapF_apply (N t : ℕ) (x : ℕ → ℝ) :
    gapF N t x = if t + 1 < N then x (t + 1) - x t else 0 := rfl

/-- The linear conditions on a configuration: normalisation and the equations of `Eqs`. -/
def Lin (N : ℕ) (Eqs : List Quad) (x : ℕ → ℝ) : Prop :=
  x 0 = 0 ∧ (∀ i, N ≤ i → x i = 0) ∧ ∀ τ ∈ Eqs, sF τ x = 0

theorem Lin.comb {N : ℕ} {Eqs : List Quad} (a b : ℝ) (u v : ℕ → ℝ) (hu : Lin N Eqs u)
    (hv : Lin N Eqs v) : Lin N Eqs (a • u + b • v) := by
  refine ⟨by simp [hu.1, hv.1], fun i hi => by simp [hu.2.1 i hi, hv.2.1 i hi], fun τ hτ => ?_⟩
  rw [map_add, map_smul, map_smul, hu.2.2 τ hτ, hv.2.2 τ hτ]; simp

/-- The cone of nondecreasing normalised configurations satisfying the equations of `Eqs`. -/
def InC (N : ℕ) (Eqs : List Quad) (x : ℕ → ℝ) : Prop :=
  Lin N Eqs x ∧ ∀ t, 0 ≤ gapF N t x

theorem InC.of_cons {N : ℕ} {Eqs : List Quad} {τ : Quad} {x : ℕ → ℝ}
    (h : InC N (τ :: Eqs) x) : InC N Eqs x :=
  ⟨⟨h.1.1, h.1.2.1, fun σ hσ => h.1.2.2 σ (List.mem_cons_of_mem _ hσ)⟩, h.2⟩

theorem InC.smul {N : ℕ} {Eqs : List Quad} {x : ℕ → ℝ} (h : InC N Eqs x) {k : ℝ}
    (hk : 0 ≤ k) : InC N Eqs (k • x) := by
  refine ⟨?_, fun t => ?_⟩
  · have := Lin.comb k 0 x x h.1 h.1
    simpa using this
  · rw [map_smul, smul_eq_mul]; exact mul_nonneg hk (h.2 t)

/-- The bit mask `m` records exactly the positive gaps of `y`. -/
def MaskFor (N m : ℕ) (y : ℕ → ℝ) : Prop := ∀ t, m.testBit t = true ↔ 0 < gapF N t y

theorem MaskFor.smul {N m : ℕ} {y : ℕ → ℝ} (h : MaskFor N m y) {k : ℝ} (hk : 0 < k) :
    MaskFor N m (k • y) := by
  intro t
  rw [h t, map_smul, smul_eq_mul]
  constructor
  · intro h; exact mul_pos hk h
  · intro h; exact (pos_iff_pos_of_mul_pos h).mp hk

theorem MaskFor.lor {N m₁ m₂ : ℕ} {y₁ y₂ : ℕ → ℝ} (h₁ : MaskFor N m₁ y₁) (h₂ : MaskFor N m₂ y₂)
    (g₁ : ∀ t, 0 ≤ gapF N t y₁) (g₂ : ∀ t, 0 ≤ gapF N t y₂) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : MaskFor N (m₁ ||| m₂) (a • y₁ + b • y₂) := by
  intro t
  rw [Nat.testBit_or, Bool.or_eq_true, h₁ t, h₂ t, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul]
  constructor
  · rintro (h | h)
    · have := mul_pos ha h
      have := mul_nonneg hb.le (g₂ t)
      linarith
    · have := mul_pos hb h
      have := mul_nonneg ha.le (g₁ t)
      linarith
  · intro h
    by_contra hcon
    simp only [not_or, not_lt] at hcon
    have e1 : gapF N t y₁ = 0 := le_antisymm hcon.1 (g₁ t)
    have e2 : gapF N t y₂ = 0 := le_antisymm hcon.2 (g₂ t)
    rw [e1, e2] at h
    simp at h

theorem InCone.sum {V : Type*} [AddCommGroup V] [Module ℝ V] {S : Set V} {ι : Type*}
    (s : Finset ι) (c : ι → ℝ) (f : ι → V) (hc : ∀ t ∈ s, 0 ≤ c t) (hf : ∀ t ∈ s, f t ∈ S) :
    InCone S (∑ t ∈ s, c t • f t) :=
  Finset.sum_induction _ (InCone S) (fun _ _ => InCone.add) InCone.zero
    fun t ht => InCone.smul _ (hc t ht) (InCone.of (hf t ht))

/-- The invariant of the checker: `R` is a list of generators of the cone `InC N Eqs`, with exact
masks. -/
structure Inv (N : ℕ) (Eqs : List Quad) (R : List Gen) : Prop where
  mem : ∀ v ∈ R, InC N Eqs (sem v.1)
  mask : ∀ v ∈ R, MaskFor N v.2 (sem v.1)
  gen : ∀ x, InC N Eqs x → InCone {y | ∃ v ∈ R, y = sem v.1} x

/-! ### The root -/

theorem fld_rootVec (N t i : ℕ) : fld (rootVec N t) i = if t < i ∧ i < N then 1 else 0 := by
  unfold rootVec
  rw [fld_packL]
  · by_cases hi : i < N
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      simp [hi]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hi)]
      simp [hi]
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨a, _, rfl⟩ := hx
    rw [cond_blt]; split_ifs <;> norm_num

theorem sem_rootVec (N t i : ℕ) : sem (rootVec N t) i = if t < i ∧ i < N then 1 else 0 := by
  rw [sem_apply, fld_rootVec]; split_ifs <;> simp

theorem gapF_rootVec (N t s : ℕ) :
    gapF N s (sem (rootVec N t)) = if s + 1 < N ∧ s = t then 1 else 0 := by
  rw [gapF_apply]
  simp only [sem_rootVec]
  split_ifs <;> first | omega | norm_num

theorem mem_rootGens {N : ℕ} {v : Gen} (h : v ∈ rootGens N) :
    ∃ t, t + 1 < N ∧ v = (rootVec N t, 2 ^ t) := by
  unfold rootGens at h
  simp only [List.mem_map, List.mem_range] at h
  obtain ⟨t, ht, rfl⟩ := h
  exact ⟨t, by omega, rfl⟩

theorem inv_root (N : ℕ) : Inv N [] (rootGens N) where
  mem := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_rootGens hv
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [sem_rootVec]; simp
    · intro i hi
      rw [sem_rootVec]
      have : ¬ (t < i ∧ i < N) := by omega
      simp [this]
    · intro τ hτ
      simp at hτ
    · intro s
      rw [gapF_rootVec]
      split_ifs <;> norm_num
  mask := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_rootGens hv
    intro s
    rw [gapF_rootVec, Nat.testBit_two_pow]
    by_cases hs : s = t
    · subst hs
      simp [ht]
    · have h1 : ¬ (s + 1 < N ∧ s = t) := fun h => hs h.2
      have h2 : ¬ (t = s) := fun h => hs h.symm
      simp [h1, h2]
  gen := by
    intro x hx
    have key : x = ∑ t ∈ Finset.range (N - 1), gapF N t x • sem (rootVec N t) := by
      funext i
      rw [Finset.sum_apply]
      by_cases hi : i < N
      · have h1 : ∀ t ∈ Finset.range (N - 1), (gapF N t x • sem (rootVec N t)) i =
            if t < i then x (t + 1) - x t else 0 := by
          intro t ht
          have ht' := Finset.mem_range.mp ht
          rw [Pi.smul_apply, smul_eq_mul, gapF_apply, sem_rootVec]
          have h2 : t + 1 < N := by omega
          by_cases h3 : t < i
          · simp [h2, h3, hi]
          · simp [h3]
        rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
        have h4 : (Finset.range (N - 1)).filter (fun t => t < i) = Finset.range i := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_range]
          omega
        rw [h4, Finset.sum_range_sub (fun t => x t), hx.1.1, sub_zero]
      · rw [hx.1.2.1 i (by omega)]
        symm
        apply Finset.sum_eq_zero
        intro t _
        rw [Pi.smul_apply, smul_eq_mul, sem_rootVec]
        have : ¬ (t < i ∧ i < N) := fun h => hi h.2
        simp [this]
    rw [key]
    refine InCone.sum _ _ _ (fun t _ => hx.2 t) fun t ht => ?_
    refine ⟨(rootVec N t, 2 ^ t), ?_, rfl⟩
    unfold rootGens
    simp only [List.mem_map, List.mem_range]
    exact ⟨t, Finset.mem_range.mp ht, rfl⟩

/-! ### Splitting the generators by the sign of a form -/

theorem part_cons (τ : Quad) (v : Gen) (R : List Gen) :
    part τ (v :: R) =
      if inner τ v.1 < outer τ v.1 then
        ((part τ R).1, (v, outer τ v.1 - inner τ v.1) :: (part τ R).2.1, (part τ R).2.2)
      else if outer τ v.1 < inner τ v.1 then
        ((part τ R).1, (part τ R).2.1, (v, inner τ v.1 - outer τ v.1) :: (part τ R).2.2)
      else (v :: (part τ R).1, (part τ R).2.1, (part τ R).2.2) := by
  rw [part]
  rcases part τ R with ⟨z, p, n⟩
  simp only
  rw [cond_blt, cond_blt]
  rfl

theorem outer_eq (τ : Quad) (v : ℕ) : outer τ v = fld v τ.1 + fld v τ.2.2.2 := rfl

theorem inner_eq (τ : Quad) (v : ℕ) : inner τ v = fld v τ.2.1 + fld v τ.2.2.1 := rfl

/-- The form of a quad on a packed vector, in terms of the two sums computed by the checker. -/
theorem sF_sem (τ : Quad) (v : ℕ) : sF τ (sem v) = (outer τ v : ℝ) - (inner τ v : ℝ) := by
  rw [sF_apply, outer_eq, inner_eq]
  simp only [sem_apply]
  push_cast
  ring

theorem sF_pos_iff (τ : Quad) (v : ℕ) : 0 < sF τ (sem v) ↔ inner τ v < outer τ v := by
  rw [sF_sem, sub_pos, Nat.cast_lt]

theorem sF_neg_iff (τ : Quad) (v : ℕ) : sF τ (sem v) < 0 ↔ outer τ v < inner τ v := by
  rw [sF_sem, sub_neg, Nat.cast_lt]

theorem cast_sub_pos (τ : Quad) (v : ℕ) (h : inner τ v < outer τ v) :
    ((outer τ v - inner τ v : ℕ) : ℝ) = sF τ (sem v) := by
  rw [Nat.cast_sub h.le, sF_sem]

theorem cast_sub_neg (τ : Quad) (v : ℕ) (h : outer τ v < inner τ v) :
    ((inner τ v - outer τ v : ℕ) : ℝ) = -sF τ (sem v) := by
  rw [Nat.cast_sub h.le, sF_sem]
  ring

theorem part_z {τ : Quad} : ∀ {R : List Gen} {v : Gen}, v ∈ (part τ R).1 →
    v ∈ R ∧ sF τ (sem v.1) = 0
  | [], v, h => by simp [part] at h
  | u :: R, v, h => by
    rw [part_cons] at h
    split_ifs at h with h1 h2
    · exact ⟨List.mem_cons_of_mem _ (part_z h).1, (part_z h).2⟩
    · exact ⟨List.mem_cons_of_mem _ (part_z h).1, (part_z h).2⟩
    · rcases List.mem_cons.mp h with rfl | h
      · refine ⟨List.mem_cons_self, le_antisymm ?_ ?_⟩
        · exact not_lt.mp fun hc => h1 ((sF_pos_iff τ _).mp hc)
        · exact not_lt.mp fun hc => h2 ((sF_neg_iff τ _).mp hc)
      · exact ⟨List.mem_cons_of_mem _ (part_z h).1, (part_z h).2⟩

theorem part_p {τ : Quad} : ∀ {R : List Gen} {q : Gen × ℕ}, q ∈ (part τ R).2.1 →
    q.1 ∈ R ∧ (q.2 : ℝ) = sF τ (sem q.1.1) ∧ 0 < sF τ (sem q.1.1)
  | [], q, h => by simp [part] at h
  | u :: R, q, h => by
    rw [part_cons] at h
    split_ifs at h with h1 h2
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, cast_sub_pos τ _ h1, (sF_pos_iff τ _).mpr h1⟩
      · exact ⟨List.mem_cons_of_mem _ (part_p h).1, (part_p h).2⟩
    · exact ⟨List.mem_cons_of_mem _ (part_p h).1, (part_p h).2⟩
    · exact ⟨List.mem_cons_of_mem _ (part_p h).1, (part_p h).2⟩

theorem part_n {τ : Quad} : ∀ {R : List Gen} {q : Gen × ℕ}, q ∈ (part τ R).2.2 →
    q.1 ∈ R ∧ (q.2 : ℝ) = -sF τ (sem q.1.1) ∧ sF τ (sem q.1.1) < 0
  | [], q, h => by simp [part] at h
  | u :: R, q, h => by
    rw [part_cons] at h
    split_ifs at h with h1 h2
    · exact ⟨List.mem_cons_of_mem _ (part_n h).1, (part_n h).2⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self, cast_sub_neg τ _ h2, (sF_neg_iff τ _).mpr h2⟩
      · exact ⟨List.mem_cons_of_mem _ (part_n h).1, (part_n h).2⟩
    · exact ⟨List.mem_cons_of_mem _ (part_n h).1, (part_n h).2⟩

theorem part_cover {τ : Quad} : ∀ {R : List Gen} {v : Gen}, v ∈ R →
    (sF τ (sem v.1) = 0 → v ∈ (part τ R).1) ∧
    (0 < sF τ (sem v.1) → ∃ a, (v, a) ∈ (part τ R).2.1) ∧
    (sF τ (sem v.1) < 0 → ∃ b, (v, b) ∈ (part τ R).2.2)
  | [], v, h => by simp at h
  | u :: R, v, h => by
    rw [part_cons]
    rcases List.mem_cons.mp h with rfl | h
    · split_ifs with h1 h2
      · have hp := (sF_pos_iff τ _).mpr h1
        exact ⟨fun h0 => absurd h0 hp.ne', fun _ => ⟨_, List.mem_cons_self⟩,
          fun hn => absurd hn (not_lt.mpr hp.le)⟩
      · have hn := (sF_neg_iff τ _).mpr h2
        exact ⟨fun h0 => absurd h0 hn.ne, fun hp => absurd hp (not_lt.mpr hn.le),
          fun _ => ⟨_, List.mem_cons_self⟩⟩
      · exact ⟨fun _ => List.mem_cons_self, fun hp => absurd ((sF_pos_iff τ _).mp hp) h1,
          fun hn => absurd ((sF_neg_iff τ _).mp hn) h2⟩
    · obtain ⟨c1, c2, c3⟩ := part_cover (τ := τ) h
      split_ifs with h1 h2
      · exact ⟨c1, fun hp => (c2 hp).imp fun a ha => List.mem_cons_of_mem _ ha, c3⟩
      · exact ⟨c1, c2, fun hn => (c3 hn).imp fun a ha => List.mem_cons_of_mem _ ha⟩
      · exact ⟨fun h0 => List.mem_cons_of_mem _ (c1 h0), c2, c3⟩

/-! ### Candidates -/

/-- The vector of a candidate. -/
def Cand.vec : Cand → ℕ → ℝ
  | .old v => sem v.1
  | .pair p n => (p.2 : ℝ) • sem n.1.1 + (n.2 : ℝ) • sem p.1.1

/-- What is known about the candidates formed in `step`. -/
def Cand.OK (N : ℕ) (Eqs : List Quad) (τ : Quad) : Cand → Prop
  | .old v => InC N Eqs (sem v.1) ∧ MaskFor N v.2 (sem v.1) ∧ sF τ (sem v.1) = 0
  | .pair p n => (InC N Eqs (sem p.1.1) ∧ MaskFor N p.1.2 (sem p.1.1)) ∧
      (InC N Eqs (sem n.1.1) ∧ MaskFor N n.1.2 (sem n.1.1)) ∧
      ((p.2 : ℝ) = sF τ (sem p.1.1) ∧ 0 < sF τ (sem p.1.1)) ∧
      ((n.2 : ℝ) = -sF τ (sem n.1.1) ∧ sF τ (sem n.1.1) < 0)

theorem Cand.OK.inC {N : ℕ} {Eqs : List Quad} {τ : Quad} {c : Cand} (h : c.OK N Eqs τ) :
    InC N (τ :: Eqs) c.vec := by
  cases c with
  | old v =>
    obtain ⟨h1, _, h3⟩ := h
    refine ⟨⟨h1.1.1, h1.1.2.1, fun σ hσ => ?_⟩, h1.2⟩
    rcases List.mem_cons.mp hσ with rfl | hσ
    · exact h3
    · exact h1.1.2.2 σ hσ
  | pair p n =>
    obtain ⟨⟨hp, _⟩, ⟨hn, _⟩, ⟨hα, hpos⟩, ⟨hβ, hneg⟩⟩ := h
    have hlin := Lin.comb (p.2 : ℝ) (n.2 : ℝ) _ _ hn.1 hp.1
    refine ⟨⟨hlin.1, hlin.2.1, fun σ hσ => ?_⟩, fun t => ?_⟩
    · rcases List.mem_cons.mp hσ with rfl | hσ
      · show sF σ ((p.2 : ℝ) • sem n.1.1 + (n.2 : ℝ) • sem p.1.1) = 0
        rw [map_add, map_smul, map_smul, hα, hβ, smul_eq_mul, smul_eq_mul]
        ring
      · exact hlin.2.2 σ hσ
    · show 0 ≤ gapF N t ((p.2 : ℝ) • sem n.1.1 + (n.2 : ℝ) • sem p.1.1)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (hn.2 t))
        (mul_nonneg (Nat.cast_nonneg _) (hp.2 t))

theorem Cand.OK.maskFor {N : ℕ} {Eqs : List Quad} {τ : Quad} {c : Cand}
    (h : c.OK N Eqs τ) : MaskFor N c.mask c.vec := by
  cases c with
  | old v => exact h.2.1
  | pair p n =>
    obtain ⟨⟨hp, mp⟩, ⟨hn, mn⟩, ⟨hα, hpos⟩, ⟨hβ, hneg⟩⟩ := h
    have key := MaskFor.lor mn mp hn.2 hp.2 (a := (p.2 : ℝ)) (b := (n.2 : ℝ))
      (by rw [hα]; exact hpos) (by rw [hβ]; linarith)
    intro t
    show (p.1.2 ||| n.1.2).testBit t = true ↔
      0 < gapF N t ((p.2 : ℝ) • sem n.1.1 + (n.2 : ℝ) • sem p.1.1)
    rw [← key t, Nat.testBit_or, Nat.testBit_or, Bool.or_comm]

theorem mem_olds {c : Cand} : ∀ {z : List Gen}, c ∈ olds z ↔ ∃ v ∈ z, c = .old v
  | [] => by simp [olds]
  | v :: z => by
    rw [olds, List.mem_cons, mem_olds]
    simp only [List.mem_cons, exists_eq_or_imp]

theorem mem_pairsP {c : Cand} {p : Gen × ℕ} {k : List Cand} :
    ∀ {ns : List (Gen × ℕ)}, c ∈ pairsP p ns k ↔ (∃ n ∈ ns, c = .pair p n) ∨ c ∈ k
  | [] => by simp [pairsP]
  | n :: ns => by
    rw [pairsP, List.mem_cons, mem_pairsP]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem mem_pairs {c : Cand} {ns : List (Gen × ℕ)} :
    ∀ {ps : List (Gen × ℕ)}, c ∈ pairs ns ps ↔ ∃ p ∈ ps, ∃ n ∈ ns, c = .pair p n
  | [] => by simp [pairs]
  | p :: ps => by
    rw [pairs, mem_pairsP, mem_pairs]
    simp only [List.mem_cons, exists_eq_or_imp]

theorem subAny_spec {m : ℕ} : ∀ {L : List Cand}, subAny m L = true →
    ∃ r ∈ L, 0 < r.mask ∧ r.mask &&& m = r.mask
  | [], h => by simp [subAny] at h
  | r :: L, h => by
    rw [subAny, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact ⟨r, List.mem_cons_self, by simpa [Nat.blt_eq] using h1, Nat.eq_of_beq_eq_true h2⟩
    · obtain ⟨r', hr', h'⟩ := subAny_spec h
      exact ⟨r', List.mem_cons_of_mem _ hr', h'⟩

/-- The vectors of a list of candidates. -/
def vecs (L : List Cand) : Set (ℕ → ℝ) := {y | ∃ c ∈ L, y = c.vec}

/-- A candidate `w` may be dropped when another candidate `r` has a nonzero mask contained in the
mask of `w`. -/
theorem drop_cand {N : ℕ} {Eqs : List Quad} {τ : Quad} {S : Set (ℕ → ℝ)} {w r : Cand}
    (hw : w.OK N Eqs τ) (hr : r.OK N Eqs τ) (hrS : r.vec ∈ S)
    (hS : ∀ y ∈ S, InC N (τ :: Eqs) y) (hpos : 0 < r.mask) (hsub : r.mask &&& w.mask = r.mask)
    (hgen : ∀ x, InC N (τ :: Eqs) x → InCone (insert w.vec S) x) :
    ∀ x, InC N (τ :: Eqs) x → InCone S x := by
  intro x hx
  have hmr := hr.maskFor
  have hmw := hw.maskFor
  have hcr := hr.inC
  have hcw := hw.inC
  obtain ⟨t₀, ht₀⟩ := Nat.exists_testBit_of_ne_zero (by omega : r.mask ≠ 0)
  obtain ⟨j, hj, hdom⟩ := exists_ratio_min N (fun i => gapF N i r.vec) (fun i => gapF N i w.vec)
    hcr.2 hcw.2 (fun i hi => by rw [gapF_apply, ite_eq_right (by omega)]) (j₀ := t₀)
    ((hmr t₀).mp ht₀)
  have hwj : 0 < gapF N j w.vec := by
    apply (hmw j).mp
    have h1 := (hmr j).mpr hj
    rw [← hsub, Nat.testBit_and, Bool.and_eq_true] at h1
    exact h1.2
  exact InCone.of_insert (Lin N (τ :: Eqs)) (fun a b u v => Lin.comb a b u v) (gapF N)
    (fun x hk hg => hgen x ⟨hk, hg⟩) (fun y hy => (hS y hy).2) hrS hcr.1 hcw.1 j hj hwj hdom
    hx.1 hx.2

theorem prune_sound {N : ℕ} {Eqs : List Quad} {τ : Quad} : ∀ (rest done : List Cand),
    (∀ c ∈ done, c.OK N Eqs τ) → (∀ c ∈ rest, c.OK N Eqs τ) →
    (∀ x, InC N (τ :: Eqs) x → InCone (vecs (done ++ rest)) x) →
    (∀ c ∈ prune done rest, c.OK N Eqs τ) ∧
      ∀ x, InC N (τ :: Eqs) x → InCone (vecs (prune done rest)) x
  | [], done, hd, _, hgen => by
    rw [prune]
    exact ⟨hd, by simpa using hgen⟩
  | w :: rest, done, hd, hr, hgen => by
    rw [prune]
    have hw := hr w List.mem_cons_self
    have hr' : ∀ c ∈ rest, c.OK N Eqs τ := fun c hc => hr c (List.mem_cons_of_mem _ hc)
    by_cases hb : (subAny w.mask done || subAny w.mask rest) = true
    · rw [hb, Bool.cond_true]
      have hex : ∃ r ∈ done ++ rest, 0 < r.mask ∧ r.mask &&& w.mask = r.mask := by
        rcases Bool.or_eq_true_iff.mp hb with h | h
        · obtain ⟨r, hr1, hr2⟩ := subAny_spec h
          exact ⟨r, List.mem_append_left _ hr1, hr2⟩
        · obtain ⟨r, hr1, hr2⟩ := subAny_spec h
          exact ⟨r, List.mem_append_right _ hr1, hr2⟩
      obtain ⟨r, hrm, hpos, hsub⟩ := hex
      have hall : ∀ c ∈ done ++ rest, c.OK N Eqs τ := by
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact hd c h
        · exact hr' c h
      refine prune_sound rest done hd hr' ?_
      refine drop_cand hw (hall r hrm) ⟨r, hrm, rfl⟩ ?_ hpos hsub ?_
      · rintro y ⟨c, hc, rfl⟩
        exact (hall c hc).inC
      · intro x hx
        refine InCone.mono ?_ (hgen x hx)
        rintro y ⟨c, hc, rfl⟩
        rcases List.mem_append.mp hc with h | h
        · exact Set.mem_insert_of_mem _ ⟨c, List.mem_append_left _ h, rfl⟩
        · rcases List.mem_cons.mp h with rfl | h
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ ⟨c, List.mem_append_right _ h, rfl⟩
    · rw [Bool.not_eq_true] at hb
      rw [hb, Bool.cond_false]
      refine prune_sound rest (w :: done) ?_ hr' ?_
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | h
        · exact hw
        · exact hd c h
      · intro x hx
        refine InCone.mono ?_ (hgen x hx)
        rintro y ⟨c, hc, rfl⟩
        refine ⟨c, ?_, rfl⟩
        simp only [List.mem_append, List.mem_cons] at hc ⊢
        tauto

/-! ### Building the new generators -/

theorem fld_eq_zero_of_inC {N : ℕ} {Eqs : List Quad} {v : ℕ} (h : InC N Eqs (sem v)) :
    ∀ j, N ≤ j → fld v j = 0 := by
  intro j hj
  have := h.1.2.1 j hj
  simpa using this

theorem fld_le_top {N : ℕ} {Eqs : List Quad} {v : ℕ} (h : InC N Eqs (sem v)) :
    ∀ j, fld v j ≤ fld v (N - 1) := by
  have step : ∀ d j, j + d + 1 = N → fld v j ≤ fld v (N - 1) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      have : j = N - 1 := by omega
      rw [this]
    | succ d ih =>
      intro j hj
      have h1 := h.2 j
      rw [gapF_apply, ite_eq_left (by omega)] at h1
      have h2 : fld v j ≤ fld v (j + 1) := by
        have : (fld v j : ℝ) ≤ fld v (j + 1) := by simpa using h1
        exact_mod_cast this
      exact h2.trans (ih (j + 1) (by omega))
  intro j
  rcases Nat.lt_or_ge j N with hj | hj
  · exact step (N - 1 - j) j (by omega)
  · rw [fld_eq_zero_of_inC h j hj]; exact Nat.zero_le _

theorem comb_sem {N : ℕ} {Eqs : List Quad} {τ : Quad} {p n : Gen × ℕ}
    (h : (Cand.pair p n).OK N Eqs τ) (hfit : combFits N p n = true) :
    ∃ k : ℝ, 0 < k ∧ sem (combVec N p n) = k • (Cand.pair p n).vec := by
  obtain ⟨⟨hp, _⟩, ⟨hn, _⟩, _, _⟩ := h
  obtain ⟨g, hdvd, hval⟩ := fld_combVec N p n (fld_le_top hp) (fld_le_top hn)
    (fld_eq_zero_of_inC hp) (fld_eq_zero_of_inC hn) hfit
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · refine ⟨1, one_pos, ?_⟩
    funext i
    have h0 : p.2 * fld n.1.1 i + n.2 * fld p.1.1 i = 0 := by simpa using hdvd i
    have h1 : (p.2 : ℝ) * fld n.1.1 i + (n.2 : ℝ) * fld p.1.1 i = 0 := by exact_mod_cast h0
    rw [sem_apply, hval i, one_smul]
    show ((_ / 0 : ℕ) : ℝ) = (p.2 : ℝ) * fld n.1.1 i + (n.2 : ℝ) * fld p.1.1 i
    rw [h1]; simp
  · refine ⟨1 / g, by positivity, ?_⟩
    funext i
    obtain ⟨q, hq⟩ := hdvd i
    have h1 : (p.2 : ℝ) * fld n.1.1 i + (n.2 : ℝ) * fld p.1.1 i = (g : ℝ) * q := by
      exact_mod_cast hq
    rw [sem_apply, hval i, hq, Nat.mul_div_cancel_left _ hg]
    show (q : ℝ) = (1 / (g : ℝ)) * ((p.2 : ℝ) * fld n.1.1 i + (n.2 : ℝ) * fld p.1.1 i)
    have hg' : (g : ℝ) ≠ 0 := by positivity
    rw [h1, one_div, inv_mul_cancel_left₀ hg']

theorem build_sound {N : ℕ} {Eqs : List Quad} {τ : Quad} : ∀ (L : List Cand)
    (R' : List Gen), build N L = some R' → (∀ c ∈ L, c.OK N Eqs τ) →
    (∀ v ∈ R', InC N (τ :: Eqs) (sem v.1) ∧ MaskFor N v.2 (sem v.1)) ∧
      ∀ c ∈ L, ∃ v ∈ R', ∃ k : ℝ, 0 < k ∧ sem v.1 = k • c.vec
  | [], R', h, _ => by
    rw [build] at h
    cases h
    simp
  | .old v :: L, R', h, hok => by
    rw [build] at h
    rcases hb : build N L with _ | R
    · rw [hb] at h; simp at h
    · rw [hb] at h
      simp only [Option.some.injEq] at h
      subst h
      obtain ⟨ih1, ih2⟩ := build_sound L R hb fun c hc => hok c (List.mem_cons_of_mem _ hc)
      have hv := hok (.old v) List.mem_cons_self
      refine ⟨fun v' hv' => ?_, fun c hc => ?_⟩
      · rcases List.mem_cons.mp hv' with rfl | hv'
        · exact ⟨hv.inC, hv.maskFor⟩
        · exact ih1 v' hv'
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨v, List.mem_cons_self, 1, one_pos, by rw [one_smul]; rfl⟩
        · obtain ⟨v', hv', k, hk, e⟩ := ih2 c hc
          exact ⟨v', List.mem_cons_of_mem _ hv', k, hk, e⟩
  | .pair p n :: L, R', h, hok => by
    rw [build] at h
    by_cases hfit : combFits N p n = true
    · rw [hfit, Bool.cond_true] at h
      rcases hb : build N L with _ | R
      · rw [hb] at h; simp at h
      · rw [hb] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨ih1, ih2⟩ := build_sound L R hb fun c hc => hok c (List.mem_cons_of_mem _ hc)
        have hc := hok (.pair p n) List.mem_cons_self
        obtain ⟨k, hk, e⟩ := comb_sem hc hfit
        refine ⟨fun v' hv' => ?_, fun c hc' => ?_⟩
        · rcases List.mem_cons.mp hv' with rfl | hv'
          · refine ⟨?_, ?_⟩
            · show InC N (τ :: Eqs) (sem (combVec N p n))
              rw [e]; exact hc.inC.smul hk.le
            · show MaskFor N (Cand.pair p n).mask (sem (combVec N p n))
              rw [e]; exact hc.maskFor.smul hk
          · exact ih1 v' hv'
        · rcases List.mem_cons.mp hc' with rfl | hc'
          · exact ⟨_, List.mem_cons_self, k, hk, e⟩
          · obtain ⟨v', hv', k', hk', e'⟩ := ih2 c hc'
            exact ⟨v', List.mem_cons_of_mem _ hv', k', hk', e'⟩
    · rw [Bool.not_eq_true] at hfit
      rw [hfit, Bool.cond_false] at h
      simp at h

theorem step_eq (N : ℕ) (R : List Gen) (τ : Quad) :
    step N R τ = build N (prune (olds (part τ R).1) (pairs (part τ R).2.2 (part τ R).2.1)) := by
  unfold step
  rcases part τ R with ⟨z, p, n⟩
  rfl

/-- `step` preserves the invariant. -/
theorem step_sound {N : ℕ} {Eqs : List Quad} {R R' : List Gen} {τ : Quad}
    (inv : Inv N Eqs R) (h : step N R τ = some R') : Inv N (τ :: Eqs) R' := by
  rw [step_eq] at h
  have okz : ∀ c ∈ olds (part τ R).1, c.OK N Eqs τ := by
    intro c hc
    obtain ⟨v, hv, rfl⟩ := mem_olds.mp hc
    have := part_z hv
    exact ⟨inv.mem v this.1, inv.mask v this.1, this.2⟩
  have okp : ∀ c ∈ pairs (part τ R).2.2 (part τ R).2.1, c.OK N Eqs τ := by
    intro c hc
    obtain ⟨q, hq, r, hr, rfl⟩ := mem_pairs.mp hc
    have hq' := part_p hq
    have hr' := part_n hr
    exact ⟨⟨inv.mem _ hq'.1, inv.mask _ hq'.1⟩, ⟨inv.mem _ hr'.1, inv.mask _ hr'.1⟩, hq'.2, hr'.2⟩
  have gen0 : ∀ x, InC N (τ :: Eqs) x →
      InCone (vecs (olds (part τ R).1 ++ pairs (part τ R).2.2 (part τ R).2.1)) x := by
    intro x hx
    have h1 := inv.gen x hx.of_cons
    have h0 : sF τ x = 0 := hx.1.2.2 τ List.mem_cons_self
    refine InCone.mono ?_ (InCone.dd (sF τ) h1 h0)
    rintro y (⟨⟨v, hv, rfl⟩, hy0⟩ | ⟨p', ⟨vp, hvp, rfl⟩, n', ⟨vn, hvn, rfl⟩, hpp, hnn, rfl⟩)
    · exact ⟨.old v, List.mem_append_left _ (mem_olds.mpr ⟨v, (part_cover hv).1 hy0, rfl⟩), rfl⟩
    · obtain ⟨a, ha⟩ := (part_cover hvp).2.1 hpp
      obtain ⟨b, hb⟩ := (part_cover hvn).2.2 hnn
      refine ⟨.pair (vp, a) (vn, b),
        List.mem_append_right _ (mem_pairs.mpr ⟨_, ha, _, hb, rfl⟩), ?_⟩
      have ea := (part_p ha).2.1
      have eb := (part_n hb).2.1
      show _ = (a : ℝ) • sem vn.1 + (b : ℝ) • sem vp.1
      rw [ea, eb, neg_smul, sub_eq_add_neg]
  obtain ⟨okpr, genpr⟩ := prune_sound _ _ okz okp gen0
  obtain ⟨b1, b2⟩ := build_sound _ R' h okpr
  refine ⟨fun v hv => (b1 v hv).1, fun v hv => (b1 v hv).2, fun x hx => ?_⟩
  refine InCone.trans ?_ (genpr x hx)
  rintro y ⟨c, hc, rfl⟩
  obtain ⟨v, hv, k, hk, e⟩ := b2 c hc
  have : c.vec = k⁻¹ • sem v.1 := by rw [e, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  rw [this]
  exact InCone.smul _ (inv_nonneg.mpr hk.le) (InCone.of ⟨v, hv, rfl⟩)

theorem gensAt_sound {N : ℕ} : ∀ (path : List Quad) (R : List Gen),
    gensAt N path = some R → Inv N path R
  | [], R, h => by
    rw [gensAt] at h
    cases h
    exact inv_root N
  | τ :: path, R, h => by
    rw [gensAt] at h
    rcases hb : gensAt N path with _ | R₀
    · rw [hb] at h; simp at h
    · rw [hb] at h
      exact step_sound (gensAt_sound path R₀ hb) h

/-! ### The criterion for skipping a quad -/

theorem exists_eps (a b : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) :
    ∀ n : ℕ, (∀ t < n, 0 < b t) → ∃ ε : ℝ, 0 < ε ∧ ∀ t < n, ε * a t ≤ b t
  | 0, _ => ⟨1, one_pos, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
  | n + 1, hb => by
    obtain ⟨ε, hε, h⟩ := exists_eps a b ha n fun t ht => hb t (Nat.lt_succ_of_lt ht)
    have hbn := hb n (Nat.lt_succ_self n)
    have han := ha n
    have hpos : 0 < a n + 1 := by linarith
    refine ⟨min ε (b n / (a n + 1)), lt_min hε (div_pos hbn hpos), fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (ha t)).trans (h t ht)
    · calc min ε (b t / (a t + 1)) * a t ≤ b t / (a t + 1) * a t :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (ha t)
        _ ≤ b t := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
            nlinarith [hbn.le, han]

/-- The criterion for skipping a quad: a form which is nonnegative on all generators and
positive on one of them is positive on every strictly increasing configuration of the cone.
(Such a configuration is an interior point: a small multiple of any generator can be subtracted
from it without leaving the cone.) -/
theorem pos_of_gens {N : ℕ} {Eqs : List Quad} {R : List Gen} (inv : Inv N Eqs R)
    (h : (ℕ → ℝ) →ₗ[ℝ] ℝ) (h0 : ∀ v ∈ R, 0 ≤ h (sem v.1)) {v₀ : Gen} (hv₀ : v₀ ∈ R)
    (hpos : 0 < h (sem v₀.1)) {x : ℕ → ℝ} (hx : InC N Eqs x)
    (hstrict : ∀ t, t + 1 < N → x t < x (t + 1)) : 0 < h x := by
  have hp := inv.mem v₀ hv₀
  obtain ⟨ε, hε, hle⟩ := exists_eps (fun t => gapF N t (sem v₀.1)) (fun t => gapF N t x) hp.2
    (N - 1) (fun t ht => by
      rw [gapF_apply, ite_eq_left (by omega)]
      linarith [hstrict t (by omega)])
  have hx' : InC N Eqs (x - ε • sem v₀.1) := by
    refine ⟨?_, fun t => ?_⟩
    · have := Lin.comb 1 (-ε) x (sem v₀.1) hx.1 hp.1
      simpa [sub_eq_add_neg] using this
    · rw [map_sub, map_smul, smul_eq_mul, sub_nonneg]
      by_cases ht : t < N - 1
      · exact hle t ht
      · rw [gapF_apply, gapF_apply, ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
  have h1 := InCone.map_nonneg h
    (fun y hy => by obtain ⟨v, hv, rfl⟩ := hy; exact h0 v hv) (inv.gen _ hx')
  rw [map_sub, map_smul, smul_eq_mul] at h1
  nlinarith [mul_pos hε hpos]

/-! ### The packed signs -/

/-- The sign code of the form of `τ` on the vector with coordinates `f`. -/
def codeOf (f : ℕ → ℕ) (τ : Quad) : ℕ := code (f τ.1) (f τ.2.1) (f τ.2.2.1) (f τ.2.2.2)

/-- A list of base-4 digits as a number. -/
def pk : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + 4 * pk cs

theorem pkD_eq (f : ℕ → ℕ) (a b c : ℕ) (T : List Quad) : ∀ S : List ℕ,
    pkD (f a) (f b) (f c) (S.map f) (pk (T.map (codeOf f))) =
      pk ((quadsD a b c S T).map (codeOf f))
  | [] => rfl
  | d :: S => by
    show Nat.add (code (f a) (f b) (f c) (f d))
      (Nat.mul 4 (pkD (f a) (f b) (f c) (S.map f) (pk (T.map (codeOf f))))) = _
    rw [pkD_eq f a b c T S]
    rfl

theorem pkC_eq (f : ℕ → ℕ) (a b : ℕ) (T : List Quad) : ∀ S : List ℕ,
    pkC (f a) (f b) (S.map f) (pk (T.map (codeOf f))) = pk ((quadsC a b S T).map (codeOf f))
  | [] => rfl
  | c :: S => by
    show pkD (f a) (f b) (f c) (S.map f) (pkC (f a) (f b) (S.map f) (pk (T.map (codeOf f)))) = _
    rw [pkC_eq f a b T S, pkD_eq]
    rfl

theorem pkB_eq (f : ℕ → ℕ) (a : ℕ) (T : List Quad) : ∀ S : List ℕ,
    pkB (f a) (S.map f) (pk (T.map (codeOf f))) = pk ((quadsB a S T).map (codeOf f))
  | [] => rfl
  | b :: S => by
    show pkD (f a) (f b) (f b) (S.map f)
      (pkC (f a) (f b) (S.map f) (pkB (f a) (S.map f) (pk (T.map (codeOf f))))) = _
    rw [pkB_eq f a T S, pkC_eq, pkD_eq]
    rfl

theorem pkA_eq (f : ℕ → ℕ) : ∀ S : List ℕ, pkA (S.map f) = pk ((quadsOf S).map (codeOf f))
  | [] => rfl
  | a :: S => by
    show pkB (f a) (S.map f) (pkA (S.map f)) = _
    rw [pkA_eq f S, pkB_eq]
    rfl

/-- The packed signs of the forms of the quads `ts`, combined over the generators `R`. -/
def aggL (ts : List Quad) : List Gen → ℕ
  | [] => 0
  | v :: R => pk (ts.map (codeOf (fld v.1))) ||| aggL ts R

theorem aggOf_eq (S : List ℕ) : ∀ R : List Gen, aggOf S R = aggL (quadsOf S) R
  | [] => rfl
  | v :: R => by
    show Nat.lor (pkA (S.map fun p => fld v.1 p)) (aggOf S R) = _
    rw [aggOf_eq S R, pkA_eq]
    rfl

/-- The combined sign digit of one quad. -/
def dig (τ : Quad) : List Gen → ℕ
  | [] => 0
  | v :: R => codeOf (fld v.1) τ ||| dig τ R

theorem codeOf_lt (f : ℕ → ℕ) (τ : Quad) : codeOf f τ < 4 := by
  unfold codeOf code
  rw [cond_blt, cond_blt]
  split_ifs <;> norm_num

theorem aggL_mod (τ : Quad) (ts : List Quad) :
    ∀ R : List Gen, aggL (τ :: ts) R % 4 = dig τ R
  | [] => rfl
  | v :: R => by
    show (pk ((τ :: ts).map (codeOf (fld v.1))) ||| aggL (τ :: ts) R) % 2 ^ 2 = _
    rw [Nat.or_mod_two_pow]
    show (codeOf (fld v.1) τ + 4 * pk (ts.map (codeOf (fld v.1)))) % 4 |||
      aggL (τ :: ts) R % 4 = _
    rw [aggL_mod τ ts R, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (codeOf_lt _ _)]
    rfl

theorem aggL_div (τ : Quad) (ts : List Quad) :
    ∀ R : List Gen, aggL (τ :: ts) R / 4 = aggL ts R
  | [] => Nat.zero_div 4
  | v :: R => by
    show (pk ((τ :: ts).map (codeOf (fld v.1))) ||| aggL (τ :: ts) R) / 2 ^ 2 = _
    rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_or_distrib, Nat.shiftRight_eq_div_pow,
      Nat.shiftRight_eq_div_pow]
    show (codeOf (fld v.1) τ + 4 * pk (ts.map (codeOf (fld v.1)))) / 4 |||
      aggL (τ :: ts) R / 4 = _
    rw [aggL_div τ ts R, Nat.add_mul_div_left _ _ (by norm_num),
      Nat.div_eq_of_lt (codeOf_lt _ _), Nat.zero_add]
    rfl

theorem dig_testBit (τ : Quad) (i : ℕ) : ∀ R : List Gen,
    (dig τ R).testBit i = true ↔ ∃ v ∈ R, (codeOf (fld v.1) τ).testBit i = true
  | [] => by simp [dig]
  | v :: R => by
    show (codeOf (fld v.1) τ ||| dig τ R).testBit i = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, dig_testBit τ i R]
    simp only [List.mem_cons, exists_eq_or_imp]

theorem codeOf_testBit_zero (f : ℕ → ℕ) (τ : Quad) :
    (codeOf f τ).testBit 0 = true ↔ f τ.2.1 + f τ.2.2.1 < f τ.1 + f τ.2.2.2 := by
  have e1 : Nat.testBit 1 0 = true := by decide
  have e2 : Nat.testBit 2 0 = false := by decide
  have e0 : Nat.testBit 0 0 = false := by decide
  unfold codeOf code
  rw [cond_blt, cond_blt]
  split_ifs with h1 h2
  · simp only [e1, true_iff]; exact h1
  · simp only [e2, Bool.false_eq_true, false_iff]; exact h1
  · simp only [e0, Bool.false_eq_true, false_iff]; exact h1

theorem codeOf_testBit_one (f : ℕ → ℕ) (τ : Quad) :
    (codeOf f τ).testBit 1 = true ↔ f τ.1 + f τ.2.2.2 < f τ.2.1 + f τ.2.2.1 := by
  have e1 : Nat.testBit 1 1 = false := by decide
  have e2 : Nat.testBit 2 1 = true := by decide
  have e0 : Nat.testBit 0 1 = false := by decide
  unfold codeOf code
  rw [cond_blt, cond_blt]
  split_ifs with h1 h2
  · simp only [e1, Bool.false_eq_true, false_iff]
    intro h; exact absurd h1 (not_lt.mpr h.le)
  · simp only [e2, true_iff]; exact h2
  · simp only [e0, Bool.false_eq_true, false_iff]; exact h2

/-- The equation of a quad whose sign digit is `1` or `2` cannot hold in a strictly increasing
configuration of the cone. -/
theorem skip_sound {N : ℕ} {Eqs : List Quad} {R : List Gen} (inv : Inv N Eqs R) (τ : Quad)
    (hd : dig τ R = 1 ∨ dig τ R = 2) {x : ℕ → ℝ} (hx : InC N Eqs x)
    (hstrict : ∀ t, t + 1 < N → x t < x (t + 1)) : sF τ x ≠ 0 := by
  rcases hd with hd | hd
  · have b0 : (dig τ R).testBit 0 = true := by rw [hd]; decide
    have b1 : ¬ (dig τ R).testBit 1 = true := by rw [hd]; decide
    obtain ⟨v₀, hv₀, hc⟩ := (dig_testBit τ 0 R).mp b0
    have hpos : 0 < sF τ (sem v₀.1) :=
      (sF_pos_iff τ _).mpr ((codeOf_testBit_zero _ _).mp hc)
    have h0 : ∀ v ∈ R, 0 ≤ sF τ (sem v.1) := by
      intro v hv
      by_contra hneg
      exact b1 ((dig_testBit τ 1 R).mpr
        ⟨v, hv, (codeOf_testBit_one _ _).mpr ((sF_neg_iff τ _).mp (not_le.mp hneg))⟩)
    exact (pos_of_gens inv (sF τ) h0 hv₀ hpos hx hstrict).ne'
  · have b0 : ¬ (dig τ R).testBit 0 = true := by rw [hd]; decide
    have b1 : (dig τ R).testBit 1 = true := by rw [hd]; decide
    obtain ⟨v₀, hv₀, hc⟩ := (dig_testBit τ 1 R).mp b1
    have hneg : sF τ (sem v₀.1) < 0 :=
      (sF_neg_iff τ _).mpr ((codeOf_testBit_one _ _).mp hc)
    have h0 : ∀ v ∈ R, 0 ≤ (-sF τ) (sem v.1) := by
      intro v hv
      rw [LinearMap.neg_apply, neg_nonneg]
      by_contra hpos
      exact b0 ((dig_testBit τ 0 R).mpr
        ⟨v, hv, (codeOf_testBit_zero _ _).mpr ((sF_pos_iff τ _).mp (not_le.mp hpos))⟩)
    have := pos_of_gens inv (-sF τ) h0 hv₀
      (by rw [LinearMap.neg_apply]; linarith) hx hstrict
    rw [LinearMap.neg_apply] at this
    intro h
    rw [h] at this
    simp at this

/-! ### Good subsets -/

/-- `x` has `k` points among the first `N` which form a Sidon set: no equation
`x a + x d = x b + x c` with `a < b ≤ c < d` holds among them. -/
def GoodSet (N k : ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ S : Finset ℕ, S.card = k ∧ (∀ i ∈ S, i < N) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b ≤ c → c < d → x a + x d ≠ x b + x c

/-- The configuration is an arithmetic progression starting at `0`: `x i = i * d` for `i < N`. -/
def IsAPConf (N : ℕ) (x : ℕ → ℝ) : Prop := ∃ d : ℝ, ∀ i, i < N → x i = i * d

/-- What a case tree proves about a configuration: it has `k` points forming a Sidon set or, if
the flag `ap` is set, it is an arithmetic progression. -/
def Concl (ap : Bool) (N k : ℕ) (x : ℕ → ℝ) : Prop :=
  GoodSet N k x ∨ (ap = true ∧ IsAPConf N x)

/-- Every strictly increasing configuration of `N` points which satisfies the equations of `path`
contains `k` points forming a Sidon set (or is an arithmetic progression, if `ap = true`). -/
def ValidAt (ap : Bool) (N k : ℕ) (path : List Quad) : Prop :=
  ∀ x, InC N path x → (∀ t, t + 1 < N → x t < x (t + 1)) → Concl ap N k x

theorem apVec_spec {v : ℕ} : ∀ {n : ℕ}, apVec v n = true → ∀ j, j < n → fld v j = j * fld v 1
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    have e : apVec v (n + 1) = (Nat.beq (fld v n) (Nat.mul n (fld v 1)) && apVec v n) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact apVec_spec h.2 j hj
    · exact Nat.eq_of_beq_eq_true h.1

/-- A cone accepted by `apLeaf` consists of arithmetic progressions. -/
theorem apLeaf_sound {N : ℕ} {path : List Quad} {R : List Gen} (inv : Inv N path R)
    (h : apLeaf N R = true) {x : ℕ → ℝ} (hx : InC N path x) : IsAPConf N x := by
  rcases R with _ | ⟨v, _ | ⟨w, R⟩⟩
  · simp [apLeaf] at h
  · have hv : ∀ j, j < N → fld v.1 j = j * fld v.1 1 := apVec_spec h
    have hgen := inv.gen x hx
    have hset : {y : ℕ → ℝ | ∃ w ∈ [v], y = sem w.1} = {sem v.1} := by
      ext y
      simp
    rw [hset] at hgen
    obtain ⟨c, _, rfl⟩ := InCone.exists_smul_of_singleton hgen
    refine ⟨c * fld v.1 1, fun i hi => ?_⟩
    show c * (fld v.1 i : ℝ) = i * (c * fld v.1 1)
    rw [hv i hi]
    push_cast
    ring
  · simp [apLeaf] at h

theorem sortedB_cons {a : ℕ} : ∀ {l : List ℕ}, sortedB (a :: l) = true →
    (∀ y ∈ l, a < y) ∧ sortedB l = true
  | [], _ => ⟨by simp, rfl⟩
  | b :: l, h => by
    have e : sortedB (a :: b :: l) = (Nat.blt a b && sortedB (b :: l)) := rfl
    rw [e, Bool.and_eq_true] at h
    have hab : a < b := by simpa [Nat.blt_eq] using h.1
    obtain ⟨h1, _⟩ := sortedB_cons h.2
    refine ⟨fun y hy => ?_, h.2⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hab
    · exact hab.trans (h1 y hy)

theorem nodup_of_sortedB : ∀ {l : List ℕ}, sortedB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := sortedB_cons h
    exact List.nodup_cons.mpr ⟨fun ha => lt_irrefl _ (h1 a ha), nodup_of_sortedB h2⟩

theorem belowB_spec {N : ℕ} : ∀ {l : List ℕ}, belowB N l = true → ∀ i ∈ l, i < N
  | [], _, i, hi => by simp at hi
  | a :: l, h, i, hi => by
    have e : belowB N (a :: l) = (Nat.blt a N && belowB N l) := rfl
    rw [e, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hi with rfl | hi
    · simpa [Nat.blt_eq] using h.1
    · exact belowB_spec h.2 i hi

theorem mem_quadsD {a b c : ℕ} {τ : Quad} {k : List Quad} : ∀ {S : List ℕ},
    τ ∈ quadsD a b c S k ↔ (∃ d ∈ S, τ = (a, b, c, d)) ∨ τ ∈ k
  | [] => by simp [quadsD]
  | d :: S => by
    rw [quadsD, List.mem_cons, mem_quadsD]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

theorem subset_quadsC {a b : ℕ} {τ : Quad} {k : List Quad} : ∀ {S : List ℕ},
    τ ∈ k → τ ∈ quadsC a b S k
  | [], h => h
  | c :: S, h => by
    rw [quadsC]
    exact mem_quadsD.mpr (Or.inr (subset_quadsC h))

theorem mem_quadsC_of {a b c d : ℕ} {k : List Quad} : ∀ {S : List ℕ}, sortedB S = true →
    c ∈ S → d ∈ S → c < d → (a, b, c, d) ∈ quadsC a b S k
  | [], _, hc, _, _ => by simp at hc
  | s :: S, hs, hc, hd, hcd => by
    obtain ⟨h1, h2⟩ := sortedB_cons hs
    rw [quadsC]
    rcases List.mem_cons.mp hc with hcs | hc
    · have hd' : d ∈ S := by
        rcases List.mem_cons.mp hd with hds | hd
        · omega
        · exact hd
      subst hcs
      exact mem_quadsD.mpr (Or.inl ⟨d, hd', rfl⟩)
    · have hsc := h1 c hc
      have hd' : d ∈ S := by
        rcases List.mem_cons.mp hd with hds | hd
        · omega
        · exact hd
      exact mem_quadsD.mpr (Or.inr (mem_quadsC_of h2 hc hd' hcd))

theorem subset_quadsB {a : ℕ} {τ : Quad} {k : List Quad} : ∀ {S : List ℕ},
    τ ∈ k → τ ∈ quadsB a S k
  | [], h => h
  | b :: S, h => by
    rw [quadsB]
    exact mem_quadsD.mpr (Or.inr (subset_quadsC (subset_quadsB h)))

theorem mem_quadsB_of {a b c d : ℕ} {k : List Quad} : ∀ {S : List ℕ}, sortedB S = true →
    b ∈ S → c ∈ S → d ∈ S → b ≤ c → c < d → (a, b, c, d) ∈ quadsB a S k
  | [], _, hb, _, _, _, _ => by simp at hb
  | s :: S, hs, hb, hc, hd, hbc, hcd => by
    obtain ⟨h1, h2⟩ := sortedB_cons hs
    rw [quadsB]
    rcases List.mem_cons.mp hb with hbs | hb
    · have hd' : d ∈ S := by
        rcases List.mem_cons.mp hd with hds | hd
        · omega
        · exact hd
      subst hbs
      rcases List.mem_cons.mp hc with hcb | hc
      · subst hcb
        exact mem_quadsD.mpr (Or.inl ⟨d, hd', rfl⟩)
      · exact mem_quadsD.mpr (Or.inr (mem_quadsC_of h2 hc hd' hcd))
    · have hsb := h1 b hb
      have hc' : c ∈ S := by
        rcases List.mem_cons.mp hc with hcs | hc
        · omega
        · exact hc
      have hd' : d ∈ S := by
        rcases List.mem_cons.mp hd with hds | hd
        · omega
        · exact hd
      exact mem_quadsD.mpr (Or.inr (subset_quadsC (mem_quadsB_of h2 hb hc' hd' hbc hcd)))

theorem mem_quadsOf_of {a b c d : ℕ} : ∀ {S : List ℕ}, sortedB S = true →
    a ∈ S → b ∈ S → c ∈ S → d ∈ S → a < b → b ≤ c → c < d → (a, b, c, d) ∈ quadsOf S
  | [], _, ha, _, _, _, _, _, _ => by simp at ha
  | s :: S, hs, ha, hb, hc, hd, hab, hbc, hcd => by
    obtain ⟨h1, h2⟩ := sortedB_cons hs
    rw [quadsOf]
    rcases List.mem_cons.mp ha with has | ha
    · have hb' : b ∈ S := by
        rcases List.mem_cons.mp hb with hbs | hb
        · omega
        · exact hb
      have hc' : c ∈ S := by
        rcases List.mem_cons.mp hc with hcs | hc
        · omega
        · exact hc
      have hd' : d ∈ S := by
        rcases List.mem_cons.mp hd with hds | hd
        · omega
        · exact hd
      subst has
      exact mem_quadsB_of h2 hb' hc' hd' hbc hcd
    · have hsa := h1 a ha
      have hb' : b ∈ S := by
        rcases List.mem_cons.mp hb with hbs | hb
        · omega
        · exact hb
      have hc' : c ∈ S := by
        rcases List.mem_cons.mp hc with hcs | hc
        · omega
        · exact hc
      have hd' : d ∈ S := by
        rcases List.mem_cons.mp hd with hds | hd
        · omega
        · exact hd
      exact subset_quadsB (mem_quadsOf_of h2 ha hb' hc' hd' hab hbc hcd)

theorem goodSet_of_list {N k : ℕ} {x : ℕ → ℝ} {S : List ℕ} (hS : validSubset N k S = true)
    (h : ∀ τ ∈ quadsOf S, sF τ x ≠ 0) : GoodSet N k x := by
  unfold validSubset at hS
  rw [Bool.and_eq_true, Bool.and_eq_true] at hS
  obtain ⟨hlen, hbelow, hsorted⟩ := hS
  refine ⟨S.toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup (nodup_of_sortedB hsorted)]
    exact Nat.eq_of_beq_eq_true hlen
  · intro i hi
    exact belowB_spec hbelow i (List.mem_toFinset.mp hi)
  · intro a ha b hb c hc d hd hab hbc hcd heq
    refine h _ (mem_quadsOf_of hsorted (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
      (List.mem_toFinset.mp hc) (List.mem_toFinset.mp hd) hab hbc hcd) ?_
    rw [sF_apply]
    linarith

theorem InC.cons {N : ℕ} {Eqs : List Quad} {τ : Quad} {x : ℕ → ℝ} (h : InC N Eqs x)
    (h0 : sF τ x = 0) : InC N (τ :: Eqs) x := by
  refine ⟨⟨h.1.1, h.1.2.1, fun σ hσ => ?_⟩, h.2⟩
  rcases List.mem_cons.mp hσ with rfl | hσ
  · exact h0
  · exact h.1.2.2 σ hσ

/-! ### The induction over the tree -/

mutual

theorem Tree.check_sound {ap : Bool} {N k : ℕ} {holes : List (List Quad)}
    (hh : ∀ p ∈ holes, ValidAt ap N k p) : ∀ (T : Tree) (path : List Quad) (R : List Gen),
    Inv N path R → Tree.check ap N k holes path R T = true → ValidAt ap N k path
  | .skip, _, _, _, h => by simp [Tree.check] at h
  | .hole, _, _, _, h => by simp [Tree.check] at h
  | .ap, _, _, inv, h => by
    rw [Tree.check, Bool.and_eq_true] at h
    intro x hx _
    exact Or.inr ⟨h.1, apLeaf_sound inv h.2 hx⟩
  | .node S ch, path, R, inv, h => by
    rw [Tree.check, Bool.and_eq_true] at h
    obtain ⟨hS, hF⟩ := h
    rw [aggOf_eq] at hF
    have key := Forest.check_sound hh ch path R (quadsOf S) inv hF
    intro x hx hstrict
    by_cases hall : ∀ τ ∈ quadsOf S, sF τ x ≠ 0
    · exact Or.inl (goodSet_of_list hS hall)
    · simp only [ne_eq, not_forall, not_not] at hall
      obtain ⟨τ, hτ, h0⟩ := hall
      exact key τ hτ x hx hstrict h0

theorem Forest.check_sound {ap : Bool} {N k : ℕ} {holes : List (List Quad)}
    (hh : ∀ p ∈ holes, ValidAt ap N k p) : ∀ (F : Forest) (path : List Quad) (R : List Gen)
    (ts : List Quad), Inv N path R →
    Forest.check ap N k holes path R (aggL ts R) ts F = true →
    ∀ τ ∈ ts, ∀ x, InC N path x → (∀ t, t + 1 < N → x t < x (t + 1)) → sF τ x = 0 →
      Concl ap N k x
  | .nil, _, _, ts, _, h => by
    cases ts with
    | nil => intro τ hτ; simp at hτ
    | cons τ ts => simp [Forest.check] at h
  | .cons t f, path, R, ts, inv, h => by
    cases ts with
    | nil => cases t <;> simp [Forest.check] at h
    | cons τ ts =>
      have iht := fun (R' : List Gen) (inv' : Inv N (τ :: path) R')
        (hc : Tree.check ap N k holes (τ :: path) R' t = true) =>
        Tree.check_sound hh t (τ :: path) R' inv' hc
      have tail : Forest.check ap N k holes path R (Nat.div (aggL (τ :: ts) R) 4) ts f = true →
          ∀ σ ∈ ts, ∀ x, InC N path x → (∀ t, t + 1 < N → x t < x (t + 1)) → sF σ x = 0 →
            Concl ap N k x := by
        intro h2
        have h2' : Forest.check ap N k holes path R (aggL ts R) ts f = true := by
          rw [← aggL_div τ ts R]; exact h2
        exact Forest.check_sound hh f path R ts inv h2'
      cases t with
      | skip =>
        simp only [Forest.check, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        intro σ hσ x hx hstrict h0
        rcases List.mem_cons.mp hσ with rfl | hσ
        · have hd : dig σ R = 1 ∨ dig σ R = 2 := by
            rw [← aggL_mod σ ts R]
            rcases Bool.or_eq_true_iff.mp h1 with h | h
            · exact Or.inl (Nat.eq_of_beq_eq_true h)
            · exact Or.inr (Nat.eq_of_beq_eq_true h)
          exact absurd h0 (skip_sound inv σ hd hx hstrict)
        · exact tail h2 σ hσ x hx hstrict h0
      | hole =>
        simp only [Forest.check, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        intro σ hσ x hx hstrict h0
        rcases List.mem_cons.mp hσ with rfl | hσ
        · have hmem : (σ :: path) ∈ holes := by simpa using h1
          exact hh _ hmem x (hx.cons h0) hstrict
        · exact tail h2 σ hσ x hx hstrict h0
      | ap =>
        simp only [Forest.check, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        intro σ hσ x hx hstrict h0
        rcases List.mem_cons.mp hσ with rfl | hσ
        · rcases hst : step N R σ with _ | R'
          · rw [hst] at h1; simp at h1
          · rw [hst] at h1
            exact iht R' (step_sound inv hst) h1 x (hx.cons h0) hstrict
        · exact tail h2 σ hσ x hx hstrict h0
      | node S ch =>
        simp only [Forest.check, Bool.and_eq_true] at h
        obtain ⟨h1, h2⟩ := h
        intro σ hσ x hx hstrict h0
        rcases List.mem_cons.mp hσ with rfl | hσ
        · rcases hst : step N R σ with _ | R'
          · rw [hst] at h1; simp at h1
          · rw [hst] at h1
            exact iht R' (step_sound inv hst) h1 x (hx.cons h0) hstrict
        · exact tail h2 σ hσ x hx hstrict h0

end

/-- **Soundness of the checker.**  If the checker accepts the tree `T` at `path`, and the paths in
`holes` are valid, then `path` is valid. -/
theorem validAt_of_checkAt {ap : Bool} {N k : ℕ} {holes : List (List Quad)} {path : List Quad}
    {T : Tree} (h : checkAt ap N k holes path T = true) (hh : ∀ p ∈ holes, ValidAt ap N k p) :
    ValidAt ap N k path := by
  unfold checkAt at h
  rcases hg : gensAt N path with _ | R
  · rw [hg] at h; simp at h
  · rw [hg] at h
    exact Tree.check_sound hh T path R (gensAt_sound path R hg) h

end Erdos530
