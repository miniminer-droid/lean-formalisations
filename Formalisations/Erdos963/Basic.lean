/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 963: basic machinery

*Reference:* [erdosproblems.com/963](https://www.erdosproblems.com/963)

A set of real numbers is *dissociated* if all its finite subsets have different sums
(`AddDissociated` in Mathlib).  Erdős asked whether every set of `n` real numbers contains a
dissociated subset with at least `⌊log₂ n⌋` elements.

This file contains the general machinery used in `Formalisations/Erdos963/Main.lean`:

* `NoRel x`: the integer tuple `x` satisfies no nontrivial relation `∑ εᵢ xᵢ = 0` with
  `εᵢ ∈ {-1, 0, 1}`;
* `Good m k`: every set of `m` positive integers contains a `k`-tuple with no such relation;
* `GoodOdd m k`: the same for sets of positive *odd* integers;
* `Good.step`: the odd/even induction `Good m₁ k → GoodOdd m₂ (k+1) → Good (m₁+m₂-1) (k+1)`;
* `exists_dissociated_of_good_of_pos`: if `Good m k` then every set of `m` positive real numbers
  has a dissociated subset with `k` elements.  The passage from real numbers to integers uses a
  `ℚ`-linear functional `ℝ → ℚ` which does not vanish on the finitely many relevant sums and
  differences;
* `exists_dissociated_of_good`: if `Good m k` then every set of `2m` real numbers (of any sign,
  possibly containing `0`) has a dissociated subset with `k` elements.
-/

namespace Erdos963

open Finset

/-! ### Tuples without signed relations -/

/-- The integer tuple `x` satisfies no nontrivial relation `∑ εᵢ xᵢ = 0` with all
`εᵢ ∈ {-1, 0, 1}`. -/
def NoRel {k : ℕ} (x : Fin k → ℤ) : Prop :=
  ∀ ε : Fin k → ℤ, (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) → ∑ i, ε i * x i = 0 → ∀ i, ε i = 0

theorem NoRel.injective {k : ℕ} {x : Fin k → ℤ} (h : NoRel x) : Function.Injective x := by
  classical
  intro i j hij
  by_contra hne
  have key := h (fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0)) ?_ ?_ i
  · simp [hne] at key
  · intro l
    by_cases h1 : l = i
    · subst h1
      simp [hne]
    · by_cases h2 : l = j
      · subst h2
        simp [h1]
      · simp [h1, h2]
  · simp [sub_mul, Finset.sum_sub_distrib, hij]

/-- Doubling all entries preserves `NoRel`. -/
theorem NoRel.two_mul {k : ℕ} {x : Fin k → ℤ} (h : NoRel x) : NoRel fun i => 2 * x i := by
  intro ε hε hsum
  apply h ε hε
  have : ∑ i, ε i * (2 * x i) = 2 * ∑ i, ε i * x i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this] at hsum
  omega

/-- Prepending an odd number to a doubled `NoRel` tuple gives a `NoRel` tuple. -/
theorem NoRel.cons_odd {k : ℕ} {x : Fin k → ℤ} (h : NoRel x) {o : ℤ} (ho : o % 2 = 1) :
    NoRel (Fin.cons o fun i => 2 * x i : Fin (k + 1) → ℤ) := by
  intro ε hε hsum
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.cons_zero, Fin.cons_succ] at hsum
  have h2 : ∑ i : Fin k, ε i.succ * (2 * x i) = 2 * ∑ i : Fin k, ε i.succ * x i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h2] at hsum
  generalize hS : ∑ i : Fin k, ε i.succ * x i = S at hsum
  have h0 : ε 0 = 0 := by
    rcases hε 0 with e | e | e <;> rw [e] at hsum <;> omega
  rw [h0] at hsum
  have hS0 : S = 0 := by omega
  have hrest := h (fun i => ε i.succ) (fun i => hε i.succ) (hS.trans hS0)
  intro i
  refine Fin.cases h0 (fun j => hrest j) i

/-! ### `Good` and `GoodOdd` -/

/-- Every set of at least `m` positive integers contains a `k`-tuple with no signed relation. -/
def Good (m k : ℕ) : Prop :=
  ∀ P : Finset ℤ, (∀ p ∈ P, 0 < p) → m ≤ P.card → ∃ x : Fin k → ℤ, (∀ i, x i ∈ P) ∧ NoRel x

/-- Every set of at least `m` positive odd integers contains a `k`-tuple with no signed
relation. -/
def GoodOdd (m k : ℕ) : Prop :=
  ∀ P : Finset ℤ, (∀ p ∈ P, 0 < p) → (∀ p ∈ P, p % 2 = 1) → m ≤ P.card →
    ∃ x : Fin k → ℤ, (∀ i, x i ∈ P) ∧ NoRel x

private theorem card_image_half {E : Finset ℤ} (hE : ∀ p ∈ E, p % 2 = 0) :
    (E.image (· / 2)).card = E.card := by
  apply Finset.card_image_of_injOn
  intro p hp q hq hpq
  have h1 := hE p hp
  have h2 := hE q hq
  have hpq' : p / 2 = q / 2 := hpq
  omega

/-- **The odd/even induction.**  If every `m₁` positive integers contain `k` numbers with no
signed relation, and every `m₂` positive odd integers contain `k + 1` such numbers, then every
`m₁ + m₂ - 1` positive integers contain `k + 1` such numbers. -/
theorem Good.step {m₁ m₂ k : ℕ} (h₁ : Good m₁ k) (h₂ : GoodOdd m₂ (k + 1))
    (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) : Good (m₁ + m₂ - 1) (k + 1) := by
  -- strong induction on a bound for the elements of the set
  have key : ∀ b : ℕ, ∀ P : Finset ℤ, (∀ p ∈ P, 0 < p) → (∀ p ∈ P, p ≤ b) →
      m₁ + m₂ - 1 ≤ P.card → ∃ x : Fin (k + 1) → ℤ, (∀ i, x i ∈ P) ∧ NoRel x := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
      intro P hpos hb hcard
      by_cases hodd : ∃ o ∈ P, o % 2 = 1
      · obtain ⟨o, hoP, ho⟩ := hodd
        by_cases hE : m₁ ≤ (P.filter fun p => p % 2 = 0).card
        · -- enough even elements: halve them and add the odd element
          set E := P.filter fun p => p % 2 = 0 with hEdef
          have hEeven : ∀ p ∈ E, p % 2 = 0 := fun p hp => (Finset.mem_filter.1 hp).2
          have hEP : ∀ p ∈ E, p ∈ P := fun p hp => (Finset.mem_filter.1 hp).1
          obtain ⟨x, hx, hxrel⟩ := h₁ (E.image (· / 2))
            (by
              intro q hq
              obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
              have := hpos p (hEP p hp)
              have := hEeven p hp
              show 0 < p / 2
              omega)
            (by rw [card_image_half hEeven]; exact hE)
          refine ⟨Fin.cons o fun i => 2 * x i, ?_, hxrel.cons_odd ho⟩
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · simpa using hoP
          · simp only [Fin.cons_succ]
            obtain ⟨p, hp, hpx⟩ := Finset.mem_image.1 (hx j)
            have := hEeven p hp
            have hpx' : p / 2 = x j := hpx
            have : 2 * x j = p := by omega
            rw [this]; exact hEP p hp
        · -- many odd elements
          have hsplit := Finset.card_filter_add_card_filter_not (s := P) (fun p : ℤ => p % 2 = 0)
          have hO : m₂ ≤ (P.filter fun p => p % 2 = 1).card := by
            have hcongr : (P.filter fun p => ¬ p % 2 = 0) = P.filter fun p => p % 2 = 1 := by
              apply Finset.filter_congr; intro p _; omega
            rw [hcongr] at hsplit
            omega
          obtain ⟨x, hx, hxrel⟩ := h₂ (P.filter fun p => p % 2 = 1)
            (fun p hp => hpos p (Finset.mem_filter.1 hp).1)
            (fun p hp => (Finset.mem_filter.1 hp).2) hO
          exact ⟨x, fun i => (Finset.mem_filter.1 (hx i)).1, hxrel⟩
      · -- all elements even: halve everything and use the induction hypothesis
        have heven : ∀ p ∈ P, p % 2 = 0 := fun p hp => by
          have : ¬ p % 2 = 1 := fun h => hodd ⟨p, hp, h⟩
          omega
        have hne : P.Nonempty := by
          rw [← Finset.card_pos]; omega
        obtain ⟨p₀, hp₀⟩ := hne
        have hb0 : b / 2 < b := by
          have h1 := hpos p₀ hp₀
          have h2 := hb p₀ hp₀
          omega
        obtain ⟨x, hx, hxrel⟩ := ih (b / 2) hb0 (P.image (· / 2))
          (by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
            have := hpos p hp
            have := heven p hp
            show 0 < p / 2
            omega)
          (by
            intro q hq
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
            have := hb p hp
            have := hpos p hp
            show p / 2 ≤ ((b / 2 : ℕ) : ℤ)
            omega)
          (by rw [card_image_half heven]; exact hcard)
        refine ⟨fun i => 2 * x i, fun i => ?_, hxrel.two_mul⟩
        obtain ⟨p, hp, hpx⟩ := Finset.mem_image.1 (hx i)
        have := heven p hp
        have hpx' : p / 2 = x i := hpx
        have : 2 * x i = p := by omega
        show 2 * x i ∈ P
        rw [this]; exact hp
  intro P hpos hcard
  refine key (P.sum id).toNat P hpos (fun p hp => ?_) hcard
  have h1 : p ≤ P.sum id :=
    Finset.single_le_sum (f := id) (fun q hq => (hpos q hq).le) hp
  have h2 : 0 ≤ P.sum id := Finset.sum_nonneg fun q hq => (hpos q hq).le
  rw [Int.toNat_of_nonneg h2]
  exact h1

/-- A set of at least `m` integers contains a strictly increasing `m`-tuple. -/
theorem exists_strictMono_of_card {m : ℕ} {P : Finset ℤ} (h : m ≤ P.card) :
    ∃ x : Fin m → ℤ, StrictMono x ∧ ∀ i, x i ∈ P := by
  obtain ⟨Q, hQP, hQ⟩ := Finset.exists_subset_card_eq h
  exact ⟨Q.orderEmbOfFin hQ, (Q.orderEmbOfFin hQ).strictMono,
    fun i => hQP (Finset.orderEmbOfFin_mem Q hQ i)⟩

/-! ### From integers to real numbers -/

/-- Transfer of dissociation along a `ℚ`-linear functional: if the integers `x i` are, up to
sign, the values `c * φ (y i)` and `x` has no signed relation, then the reals `y i` form a
dissociated set. -/
theorem addDissociated_range_of_noRel {k : ℕ} (y : Fin k → ℝ) (hy : Function.Injective y)
    (φ : ℝ →ₗ[ℚ] ℚ) (c : ℚ) (x : Fin k → ℤ)
    (hx : ∀ i, (x i : ℚ) = c * φ (y i) ∨ (x i : ℚ) = -(c * φ (y i))) (h : NoRel x) :
    AddDissociated (Set.range y) := by
  classical
  intro T hT U hU hTU'
  simp only [Set.mem_ofPred_eq] at hT hU
  have hTU : ∑ t ∈ T, t = ∑ t ∈ U, t := hTU'
  -- sums over subsets of the range are sums over indices
  have hsum : ∀ V : Finset ℝ, (V : Set ℝ) ⊆ Set.range y →
      φ (∑ t ∈ V, t) = ∑ i, if y i ∈ V then φ (y i) else 0 := by
    intro V hV
    have hVeq : V = (Finset.univ.filter fun i => y i ∈ V).image y := by
      ext t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ht
        obtain ⟨i, rfl⟩ := hV ht
        exact ⟨i, ht, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    conv_lhs => rw [hVeq]
    rw [Finset.sum_image (fun i _ j _ hij => hy hij), map_sum, Finset.sum_filter]
  -- the sign vector of the pair `(T, U)`
  set s : Fin k → ℤ := fun i => if (x i : ℚ) = c * φ (y i) then 1 else -1 with hs
  set ε : Fin k → ℤ := fun i => (if y i ∈ T then 1 else 0) - (if y i ∈ U then 1 else 0) with hε
  have hsx : ∀ i, ((s i * x i : ℤ) : ℚ) = c * φ (y i) := by
    intro i
    simp only [hs]
    split_ifs with h1
    · simpa using h1
    · rcases hx i with h2 | h2
      · exact absurd h2 h1
      · push_cast; rw [h2]; ring
  have hzero : ∑ i, (ε i * s i) * x i = 0 := by
    have hcast : ((∑ i, (ε i * s i) * x i : ℤ) : ℚ) = 0 := by
      have h1 : ((∑ i, (ε i * s i) * x i : ℤ) : ℚ) = ∑ i, (ε i : ℚ) * (c * φ (y i)) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        have := hsx i
        push_cast at this
        rw [mul_assoc, this]
      rw [h1]
      have h2 : ∑ i, (ε i : ℚ) * (c * φ (y i)) =
          c * ((∑ i, if y i ∈ T then φ (y i) else 0) - ∑ i, if y i ∈ U then φ (y i) else 0) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hε]
        split_ifs <;> push_cast <;> ring
      rw [h2, ← hsum T hT, ← hsum U hU, hTU, sub_self, mul_zero]
    exact_mod_cast hcast
  have hall := h (fun i => ε i * s i)
    (by
      intro i
      simp only [hε, hs]
      split_ifs <;> simp)
    hzero
  have hε0 : ∀ i, ε i = 0 := by
    intro i
    have h1 := hall i
    have h2 : s i ≠ 0 := by simp only [hs]; split_ifs <;> simp
    exact (mul_eq_zero.1 h1).resolve_right h2
  ext t
  constructor
  · intro ht
    obtain ⟨i, rfl⟩ := hT ht
    have := hε0 i
    simp only [hε, ht, ite_true] at this
    by_contra hnot
    simp [hnot] at this
  · intro ht
    obtain ⟨i, rfl⟩ := hU ht
    have := hε0 i
    simp only [hε, ht, ite_true] at this
    by_contra hnot
    simp [hnot] at this

/-- **From integers to reals** (core version).  If every set of `m` positive integers contains
`k` numbers with no signed relation, then every set of at least `m` nonzero real numbers, no two
of which are negatives of each other, contains a dissociated subset with exactly `k` elements. -/
theorem exists_dissociated_of_good_of_neg_notMem {m k : ℕ} (hgood : Good m k) (A : Finset ℝ)
    (h0 : (0 : ℝ) ∉ A) (hneg : ∀ a ∈ A, -a ∉ A) (hA : m ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  -- a `ℚ`-linear functional which does not vanish on the nonzero elements, sums and differences
  set W : Finset ℝ := ((A ∪ (A ×ˢ A).image fun p => p.1 - p.2) ∪
    (A ×ˢ A).image fun p => p.1 + p.2).erase 0 with hW
  obtain ⟨φ, hφ⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ) (M := ℝ)
    (fun w : W => (w : ℝ)) (fun w => (Finset.mem_erase.1 w.2).1)
  have hφ1 : ∀ a ∈ A, φ a ≠ 0 := by
    intro a ha
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    exact hφ ⟨a, Finset.mem_erase.2 ⟨ha0, by simp [ha]⟩⟩
  have hφ2 : ∀ a ∈ A, ∀ a' ∈ A, φ a = φ a' → a = a' := by
    intro a ha a' ha' heq
    by_contra hne
    have hmem : a - a' ∈ W := Finset.mem_erase.2 ⟨sub_ne_zero.2 hne, by
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      exact Finset.mem_image.2 ⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩⟩
    have := hφ ⟨a - a', hmem⟩
    simp only [map_sub] at this
    exact this (sub_eq_zero.2 heq)
  have hφ3 : ∀ a ∈ A, ∀ a' ∈ A, φ a = -φ a' → a + a' = 0 := by
    intro a ha a' ha' heq
    by_contra hne
    have hmem : a + a' ∈ W := Finset.mem_erase.2 ⟨hne, by
      refine Finset.mem_union_right _ ?_
      exact Finset.mem_image.2 ⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩⟩
    have := hφ ⟨a + a', hmem⟩
    simp only [map_add] at this
    exact this (by rw [heq]; ring)
  -- clear denominators
  set N : ℕ := ∏ a ∈ A, (φ a).den with hN
  have hN0 : (N : ℚ) ≠ 0 := by
    rw [hN]; push_cast
    exact Finset.prod_ne_zero_iff.2 fun a _ => by exact_mod_cast (φ a).den_ne_zero
  set Z : ℝ → ℤ := fun a => ((N : ℚ) * φ a).num with hZdef
  have hZ : ∀ a ∈ A, (Z a : ℚ) = N * φ a := by
    intro a ha
    obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem (fun a => (φ a).den) ha
    have h1 : (N : ℚ) * φ a = ((t * (φ a).num : ℤ) : ℚ) := by
      have h2 : (N : ℚ) = (φ a).den * t := by rw [hN]; exact_mod_cast ht
      rw [h2]; push_cast
      have h3 := Rat.mul_den_eq_num (φ a)
      rw [← h3]; ring
    simp only [hZdef]
    rw [h1, Rat.num_intCast]
  -- the set of positive integers `|Z a|`
  set P : Finset ℤ := A.image fun a => |Z a| with hP
  have hZ0 : ∀ a ∈ A, Z a ≠ 0 := by
    intro a ha hz
    have := hZ a ha
    rw [hz] at this
    simp only [Int.cast_zero] at this
    exact hφ1 a ha ((mul_eq_zero.1 this.symm).resolve_left hN0)
  have hPpos : ∀ p ∈ P, 0 < p := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    exact abs_pos.2 (hZ0 a ha)
  have hinj : Set.InjOn (fun a => |Z a|) (A : Set ℝ) := by
    intro a ha a' ha' habs
    rw [Finset.mem_coe] at ha ha'
    rcases abs_eq_abs.1 habs with h1 | h1
    · apply hφ2 a ha a' ha'
      have h2 : (Z a : ℚ) = Z a' := by rw [h1]
      rw [hZ a ha, hZ a' ha'] at h2
      exact mul_left_cancel₀ hN0 h2
    · exfalso
      have h2 : (Z a : ℚ) = -Z a' := by rw [h1]; push_cast; ring
      rw [hZ a ha, hZ a' ha'] at h2
      have h3 : φ a = -φ a' := by
        apply mul_left_cancel₀ hN0; rw [h2]; ring
      have h4 := hφ3 a ha a' ha' h3
      have h5 : a = -a' := by linarith
      exact hneg a' ha' (h5 ▸ ha)
  have hcard : m ≤ P.card := by
    rw [hP, Finset.card_image_of_injOn hinj]
    exact hA
  obtain ⟨x, hxP, hxrel⟩ := hgood P hPpos hcard
  have hex : ∀ i, ∃ a ∈ A, |Z a| = x i := fun i => by
    simpa [hP] using hxP i
  choose y hyA hyx using hex
  have hyinj : Function.Injective y := by
    intro i j hij
    apply hxrel.injective
    rw [← hyx i, ← hyx j, hij]
  have hdiss : AddDissociated (Set.range y) := by
    refine addDissociated_range_of_noRel y hyinj φ N x (fun i => ?_) hxrel
    have hmem := hyA i
    rcases abs_choice (Z (y i)) with h1 | h1
    · left
      rw [← hyx i, h1, hZ _ hmem]
    · right
      rw [← hyx i, h1]; push_cast; rw [hZ _ hmem]
  refine ⟨Finset.univ.image y, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 ht
    exact hyA i
  · rw [Finset.card_image_of_injective _ hyinj, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact hdiss

/-- If every set of `m` positive integers contains `k` numbers with no signed relation, then every
set of at least `m` positive real numbers contains a dissociated subset with exactly `k`
elements. -/
theorem exists_dissociated_of_good_of_pos {m k : ℕ} (hgood : Good m k) (A : Finset ℝ)
    (hpos : ∀ a ∈ A, 0 < a) (hA : m ≤ A.card) :
    ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) :=
  exists_dissociated_of_good_of_neg_notMem hgood A (fun h => lt_irrefl _ (hpos 0 h))
    (fun a ha h => by
      have h1 := hpos a ha
      have h2 := hpos _ h
      linarith) hA

/-- **From integers to reals.**  If every set of `m` positive integers contains `k` numbers with
no signed relation, then every set of at least `2m` real numbers (of arbitrary sign, possibly
containing `0`) contains a dissociated subset with exactly `k` elements: at least `m` of the
numbers are positive, or at least `m` of them are negative. -/
theorem exists_dissociated_of_good {m k : ℕ} (hgood : Good m k) (A : Finset ℝ)
    (hA : 2 * m ≤ A.card) : ∃ B ⊆ A, B.card = k ∧ AddDissociated (B : Set ℝ) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := A) (fun a : ℝ => 0 < a)
  have hsub : (A.filter fun a => ¬ 0 < a) ⊆ insert 0 (A.filter fun a => a < 0) := by
    intro a ha
    obtain ⟨haA, hna⟩ := Finset.mem_filter.1 ha
    rcases lt_trichotomy a 0 with h | h | h
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨haA, h⟩)
    · rw [h]; exact Finset.mem_insert_self _ _
    · exact absurd h hna
  have h3 : (A.filter fun a => ¬ 0 < a).card ≤ (A.filter fun a => a < 0).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  by_cases hp : m ≤ (A.filter fun a => 0 < a).card
  · obtain ⟨B, hB, h⟩ := exists_dissociated_of_good_of_neg_notMem hgood (A.filter fun a => 0 < a)
      (by simp)
      (fun a ha h => by
        have h1 := (Finset.mem_filter.1 ha).2
        have h2 := (Finset.mem_filter.1 h).2
        linarith) hp
    exact ⟨B, hB.trans (Finset.filter_subset _ _), h⟩
  · have hn : m ≤ (A.filter fun a => a < 0).card := by omega
    obtain ⟨B, hB, h⟩ := exists_dissociated_of_good_of_neg_notMem hgood (A.filter fun a => a < 0)
      (by simp)
      (fun a ha h => by
        have h1 := (Finset.mem_filter.1 ha).2
        have h2 := (Finset.mem_filter.1 h).2
        linarith) hn
    exact ⟨B, hB.trans (Finset.filter_subset _ _), h⟩

end Erdos963
