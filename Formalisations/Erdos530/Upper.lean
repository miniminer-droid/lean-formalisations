/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Dedup
import Formalisations.Erdos530.Defs

/-!
# Erdős Problem 530: a verified search for Sidon subsets of `{0, 1, …, N - 1}`

`canExt N m 0 0` is a search for `m` numbers among `0, 1, …, N - 1` forming a Sidon set: the
numbers are tried one after the other, and a number may be picked when its distances to the numbers
picked before are all different from the distances between those numbers.  The distances are kept
in two bit masks, so that the Lean kernel can run the search quickly.

The theorem `card_lt_of_canExt` says: if the search fails (`canExt N m 0 0 = false`), then every
Sidon subset of `{0, 1, …, N - 1}` has fewer than `m` elements.  It is used for the upper bounds
on `ℓ(N)`.
-/

namespace Erdos530

/-- The search: can `m` further numbers be picked among the next `n` numbers?  Bit `i` of `D` says
that the number `i` places before the current one was picked, and bit `i` of `used` that two of the
numbers picked so far differ by `i`. -/
def canExt : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, m, _, _ => Nat.beq m 0
  | n + 1, m, D, used =>
    Nat.beq m 0 ||
      (!Nat.blt (n + 1) m &&
        ((Nat.beq (Nat.land D used) 0 &&
            canExt n (Nat.pred m) (Nat.shiftLeft (Nat.lor D 1) 1) (Nat.lor used D)) ||
          canExt n m (Nat.shiftLeft D 1) used))

/-- The search succeeds whenever a Sidon set `S` has `m` elements among the next `n` numbers
`a, a + 1, …, a + n - 1`, provided the two bit masks only record distances which really occur
between elements of `S` below `a`. -/
theorem canExt_of_sidon (S : ℕ → Prop) [DecidablePred S]
    (hS : ∀ x y z w, S x → S y → S z → S w → x + y = z + w →
      (x = z ∧ y = w) ∨ (x = w ∧ y = z)) :
    ∀ (n m a D used : ℕ),
      (∀ i, D.testBit i = true → ∃ c, S c ∧ c < a ∧ c + i = a) →
      (∀ i, used.testBit i = true → ∃ c c', S c ∧ S c' ∧ c < c' ∧ c' < a ∧ c + i = c') →
      m ≤ (List.range' a n).countP (fun t => decide (S t)) →
      canExt n m D used = true
  | 0, m, a, D, used, _, _, hm => by
    have : m = 0 := by simpa using hm
    subst this
    rfl
  | n + 1, m, a, D, used, hD, hU, hm => by
    have e : canExt (n + 1) m D used = (Nat.beq m 0 || (!Nat.blt (n + 1) m &&
        ((Nat.beq (Nat.land D used) 0 &&
            canExt n (Nat.pred m) (Nat.shiftLeft (Nat.lor D 1) 1) (Nat.lor used D)) ||
          canExt n m (Nat.shiftLeft D 1) used))) := rfl
    rw [e]
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rfl
    · have hlen : m ≤ n + 1 := by
        have h1 := hm.trans List.countP_le_length
        simpa using h1
      have hblt : Nat.blt (n + 1) m = false := by
        rcases hb : Nat.blt (n + 1) m with _ | _
        · rfl
        · have : n + 1 < m := by simpa [Nat.blt_eq] using hb
          omega
      rw [List.range'_succ, List.countP_cons] at hm
      by_cases ha : S a
      · have hland : Nat.land D used = 0 := by
          apply Nat.eq_of_testBit_eq
          intro i
          rw [Nat.zero_testBit]
          show (D &&& used).testBit i = false
          rw [Nat.testBit_and]
          by_contra hcon
          have hboth : D.testBit i = true ∧ used.testBit i = true := by
            rcases hd : D.testBit i with _ | _
            · rw [hd] at hcon; simp at hcon
            · rcases hu : used.testBit i with _ | _
              · rw [hd, hu] at hcon; simp at hcon
              · exact ⟨rfl, rfl⟩
          obtain ⟨c, hc, hca, hci⟩ := hD i hboth.1
          obtain ⟨c1, c2, hc1, hc2, h12, h2a, h1i⟩ := hU i hboth.2
          rcases hS a c1 c c2 ha hc1 hc hc2 (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · omega
          · omega
        have ih := canExt_of_sidon S hS n (Nat.pred m) (a + 1) (Nat.shiftLeft (Nat.lor D 1) 1)
          (Nat.lor used D) ?_ ?_ ?_
        · rw [hland, ih, hblt]
          simp
        · intro i hi
          have hi' : ((D ||| 1) <<< 1).testBit i = true := hi
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_or,
            Bool.or_eq_true] at hi'
          obtain ⟨hge, hbit⟩ := hi'
          rcases hbit with hbit | hbit
          · obtain ⟨c, hc, hca, hci⟩ := hD (i - 1) hbit
            exact ⟨c, hc, by omega, by omega⟩
          · have : i - 1 = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hbit
            exact ⟨a, ha, by omega, by omega⟩
        · intro i hi
          have hi' : (used ||| D).testBit i = true := hi
          rw [Nat.testBit_or, Bool.or_eq_true] at hi'
          rcases hi' with hbit | hbit
          · obtain ⟨c1, c2, hc1, hc2, h12, h2a, h1i⟩ := hU i hbit
            exact ⟨c1, c2, hc1, hc2, h12, by omega, h1i⟩
          · obtain ⟨c, hc, hca, hci⟩ := hD i hbit
            exact ⟨c, a, hc, ha, hca, by omega, hci⟩
        · have hdec : decide (S a) = true := decide_eq_true ha
          rw [hdec] at hm
          simp only [ite_true] at hm
          have : Nat.pred m = m - 1 := rfl
          omega
      · have ih := canExt_of_sidon S hS n m (a + 1) (Nat.shiftLeft D 1) used ?_ ?_ ?_
        · rw [ih, hblt]
          simp
        · intro i hi
          have hi' : (D <<< 1).testBit i = true := hi
          rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi'
          obtain ⟨c, hc, hca, hci⟩ := hD (i - 1) hi'.2
          exact ⟨c, hc, by omega, by omega⟩
        · intro i hi
          obtain ⟨c1, c2, hc1, hc2, h12, h2a, h1i⟩ := hU i hi
          exact ⟨c1, c2, hc1, hc2, h12, by omega, h1i⟩
        · have hdec : decide (S a) = false := decide_eq_false ha
          rw [hdec] at hm
          simpa using hm

/-- Let `c` be an injective map from `ℕ` which respects equations `x + y = z + w`, for example the
inclusion of `ℕ` into `ℝ`, or `i ↦ a + i * δ` with `δ ≠ 0`.  If the search finds no `m` numbers
among `0, …, N - 1` forming a Sidon set, then every Sidon subset of `{c 0, …, c (N - 1)}` has
fewer than `m` elements. -/
theorem card_lt_of_canExt {α : Type*} [DecidableEq α] [AddCommMonoid α] (c : ℕ → α)
    (hadd : ∀ x y z w : ℕ, x + y = z + w → c x + c y = c z + c w)
    (hc : Function.Injective c) {N m : ℕ} (h : canExt N m 0 0 = false) {t : Finset α}
    (hts : t ⊆ ((List.range N).map c).toFinset) (hfree : IsSidon (t : Set α)) : t.card < m := by
  classical
  by_contra hge
  have hm : m ≤ t.card := not_lt.mp hge
  have hS : ∀ x y z w, c x ∈ t → c y ∈ t → c z ∈ t → c w ∈ t → x + y = z + w →
      (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
    intro x y z w hx hy hz hw hxyzw
    have h1 : c x + c y = c z + c w := hadd x y z w hxyzw
    rcases hfree (c x) (Finset.mem_coe.mpr hx) (c z) (Finset.mem_coe.mpr hz) (c y)
        (Finset.mem_coe.mpr hy) (c w) (Finset.mem_coe.mpr hw) h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl ⟨hc e1, hc e2⟩
    · exact Or.inr ⟨hc e1, hc e2⟩
  have hcount : t.card ≤ (List.range' 0 N).countP (fun n => decide (c n ∈ t)) := by
    have h2 : t ⊆ (((List.range' 0 N).filter (fun n => decide (c n ∈ t))).map c).toFinset := by
      intro z hz
      have hz' := hts hz
      rw [List.mem_toFinset, List.mem_map] at hz'
      obtain ⟨n, hn, rfl⟩ := hz'
      rw [List.mem_toFinset, List.mem_map]
      refine ⟨n, List.mem_filter.mpr ⟨?_, decide_eq_true hz⟩, rfl⟩
      rw [List.range_eq_range'] at hn
      exact hn
    calc t.card ≤ ((((List.range' 0 N).filter (fun n => decide (c n ∈ t))).map c).toFinset).card :=
          Finset.card_le_card h2
      _ ≤ (((List.range' 0 N).filter (fun n => decide (c n ∈ t))).map c).length :=
          List.toFinset_card_le _
      _ = ((List.range' 0 N).filter (fun n => decide (c n ∈ t))).length := List.length_map _
      _ = (List.range' 0 N).countP (fun n => decide (c n ∈ t)) :=
          List.countP_eq_length_filter.symm
  have key := canExt_of_sidon (fun n => c n ∈ t) hS N m 0 0 0 (by simp) (by simp)
    (hm.trans hcount)
  rw [h] at key
  exact Bool.false_ne_true key

theorem card_map_toFinset {α : Type*} [DecidableEq α] {c : ℕ → α} (hc : Function.Injective c)
    {l : List ℕ} (hl : l.Nodup) : ((l.map c).toFinset).card = l.length := by
  rw [List.toFinset_card_of_nodup (hl.map hc), List.length_map]

end Erdos530
