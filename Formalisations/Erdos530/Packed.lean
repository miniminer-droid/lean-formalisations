/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Formalisations.Erdos530.Checker

/-!
# Erdős Problem 530: arithmetic of packed vectors

The checker of `Checker.lean` stores a vector of natural numbers in one natural number, 64 bits per
coordinate.  This file proves the facts about that representation which the correctness proof
needs:

* `fld_lin`: a linear combination of packed vectors is computed coordinate by coordinate, as long
  as no coordinate of the result reaches `2 ^ 64`;
* `fld_div`: dividing a packed vector by a common divisor of its coordinates divides every
  coordinate;
* `fld_packL`: the coordinates of `packL l` are the entries of `l`;
* `fld_combVec`: the resulting description of `combVec`.
-/

namespace Erdos530

theorem fld_eq (v i : ℕ) : fld v i = v / 2 ^ (64 * i) % 2 ^ 64 := by
  show (v >>> (64 * i)) % 18446744073709551616 = _
  rw [Nat.shiftRight_eq_div_pow]
  norm_num

theorem fld_zero (v : ℕ) : fld v 0 = v % 2 ^ 64 := by simp [fld_eq]

theorem fld_succ (v i : ℕ) : fld v (i + 1) = fld (v / 2 ^ 64) i := by
  rw [fld_eq, fld_eq, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3
  ring

theorem fld_lt (v i : ℕ) : fld v i < 2 ^ 64 := by
  rw [fld_eq]; exact Nat.mod_lt _ (by positivity)

@[simp] theorem fld_zero_left (i : ℕ) : fld 0 i = 0 := by simp [fld_eq]

private theorem lin_split (α β u v B : ℕ) :
    α * u + β * v = (α * (u % B) + β * (v % B)) + B * (α * (u / B) + β * (v / B)) := by
  conv_lhs => rw [← Nat.mod_add_div u B, ← Nat.mod_add_div v B]
  ring

/-- A linear combination of packed vectors is computed coordinate by coordinate when nothing
overflows. -/
theorem fld_lin (α β : ℕ) : ∀ (i u v : ℕ), (∀ j, α * fld u j + β * fld v j < 2 ^ 64) →
    fld (α * u + β * v) i = α * fld u i + β * fld v i := by
  intro i
  induction i with
  | zero =>
    intro u v h
    have h0 := h 0
    rw [fld_zero, fld_zero] at h0
    rw [fld_zero, fld_zero, fld_zero, lin_split α β u v (2 ^ 64), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h0]
  | succ i ih =>
    intro u v h
    have h0 := h 0
    rw [fld_zero, fld_zero] at h0
    have key : (α * u + β * v) / 2 ^ 64 = α * (u / 2 ^ 64) + β * (v / 2 ^ 64) := by
      rw [lin_split α β u v (2 ^ 64), Nat.add_mul_div_left _ _ (by positivity),
        Nat.div_eq_of_lt h0, Nat.zero_add]
    rw [fld_succ, fld_succ, fld_succ, key]
    exact ih _ _ fun j => by simpa [fld_succ] using h (j + 1)

/-- A number dividing all coordinates divides the packed vector. -/
theorem dvd_of_fld (g : ℕ) : ∀ w : ℕ, (∀ i, g ∣ fld w i) → g ∣ w := by
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ih =>
    intro h
    by_cases hw : w = 0
    · subst hw; exact dvd_zero g
    · have h1 : w / 2 ^ 64 < w := Nat.div_lt_self (Nat.pos_of_ne_zero hw) (by norm_num)
      have h2 : g ∣ w / 2 ^ 64 := ih _ h1 fun i => by simpa [fld_succ] using h (i + 1)
      have h3 : g ∣ w % 2 ^ 64 := by simpa [fld_zero] using h 0
      rw [← Nat.mod_add_div w (2 ^ 64)]
      exact Nat.dvd_add h3 (Nat.dvd_mul_left_of_dvd h2 _)

private theorem div_split (g B w : ℕ) (hg : 0 < g) (hB : 0 < B) (h0 : g ∣ w % B)
    (h1 : g ∣ w / B) : (w / g) % B = (w % B) / g ∧ (w / g) / B = (w / B) / g := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  have hw : w = g * (a + B * b) := by
    have := Nat.mod_add_div w B
    rw [ha, hb] at this
    rw [← this]; ring
  have hq : w / g = a + B * b := by rw [hw]; exact Nat.mul_div_cancel_left _ hg
  have ha' : a < B := by
    have h2 : g * a < B := ha ▸ Nat.mod_lt w hB
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left a hg) h2
  rw [hq, ha, hb, Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha', Nat.add_mul_div_left _ _ hB,
    Nat.div_eq_of_lt ha', Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- Dividing a packed vector by a common divisor of its coordinates divides every coordinate. -/
theorem fld_div (g : ℕ) : ∀ (i w : ℕ), (∀ j, g ∣ fld w j) → fld (w / g) i = fld w i / g := by
  intro i
  induction i with
  | zero =>
    intro w h
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      simp
    · have h0 : g ∣ w % 2 ^ 64 := by simpa [fld_zero] using h 0
      have h1 : g ∣ w / 2 ^ 64 := dvd_of_fld g _ fun i => by simpa [fld_succ] using h (i + 1)
      rw [fld_zero, fld_zero]
      exact (div_split g (2 ^ 64) w hg (by positivity) h0 h1).1
  | succ i ih =>
    intro w h
    rcases Nat.eq_zero_or_pos g with hg | hg
    · subst hg
      have hw : w = 0 := by simpa using dvd_of_fld 0 w h
      subst hw
      simp
    · have h0 : g ∣ w % 2 ^ 64 := by simpa [fld_zero] using h 0
      have h1 : g ∣ w / 2 ^ 64 := dvd_of_fld g _ fun i => by simpa [fld_succ] using h (i + 1)
      rw [fld_succ, fld_succ, (div_split g (2 ^ 64) w hg (by positivity) h0 h1).2]
      exact ih _ fun j => by simpa [fld_succ] using h (j + 1)

theorem packL_cons (x : ℕ) (l : List ℕ) : packL (x :: l) = x + 2 ^ 64 * packL l := rfl

/-- The coordinates of `packL l` are the entries of `l`. -/
theorem fld_packL : ∀ (l : List ℕ) (i : ℕ), (∀ x ∈ l, x < 2 ^ 64) →
    fld (packL l) i = l.getD i 0
  | [], i, _ => by simp [packL]
  | x :: l, 0, h => by
    have hx : x < 2 ^ 64 := h x (by simp)
    rw [packL_cons, fld_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    simp
  | x :: l, i + 1, h => by
    have hx : x < 2 ^ 64 := h x (by simp)
    rw [packL_cons, fld_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hx,
      Nat.zero_add, fld_packL l i fun y hy => h y (by simp [hy])]
    simp

theorem gcdF_dvd (w : ℕ) : ∀ (n acc : ℕ), gcdF w n acc ∣ acc ∧ ∀ i < n, gcdF w n acc ∣ fld w i
  | 0, acc => ⟨dvd_refl _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, acc => by
    by_cases h1 : acc = 1
    · subst h1
      have : gcdF w (n + 1) 1 = 1 := rfl
      rw [this]
      exact ⟨dvd_refl _, fun i _ => one_dvd _⟩
    · have hb : Nat.beq acc 1 = false := by
        rcases hb : Nat.beq acc 1 with _ | _
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) h1
      have : gcdF w (n + 1) acc = gcdF w n (Nat.gcd (fld w n) acc) := by
        show (bif Nat.beq acc 1 then 1 else gcdF w n (Nat.gcd (fld w n) acc)) = _
        rw [hb]; rfl
      rw [this]
      obtain ⟨ih1, ih2⟩ := gcdF_dvd w n (Nat.gcd (fld w n) acc)
      refine ⟨ih1.trans (Nat.gcd_dvd_right _ _), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ih2 i hi
      · exact ih1.trans (Nat.gcd_dvd_left _ _)

/-- The coordinates of the vector computed by `combVec`: the coordinates of the combination
`p.2 • n + n.2 • p`, divided by a common divisor `g`. -/
theorem fld_combVec (N : ℕ) (p n : Gen × ℕ)
    (hp : ∀ j, fld p.1.1 j ≤ fld p.1.1 (N - 1)) (hn : ∀ j, fld n.1.1 j ≤ fld n.1.1 (N - 1))
    (hp0 : ∀ j, N ≤ j → fld p.1.1 j = 0) (hn0 : ∀ j, N ≤ j → fld n.1.1 j = 0)
    (hfit : combFits N p n = true) :
    ∃ g : ℕ, (∀ i, g ∣ p.2 * fld n.1.1 i + n.2 * fld p.1.1 i) ∧
      ∀ i, fld (combVec N p n) i = (p.2 * fld n.1.1 i + n.2 * fld p.1.1 i) / g := by
  have hfit' : p.2 * fld n.1.1 (N - 1) + n.2 * fld p.1.1 (N - 1) < 2 ^ 64 := by
    have : Nat.blt (p.2 * fld n.1.1 (N - 1) + n.2 * fld p.1.1 (N - 1)) (2 ^ 64) = true := hfit
    simpa [Nat.blt_eq] using this
  have hlin : ∀ i, fld (p.2 * n.1.1 + n.2 * p.1.1) i = p.2 * fld n.1.1 i + n.2 * fld p.1.1 i := by
    intro i
    refine fld_lin _ _ i _ _ fun j => lt_of_le_of_lt ?_ hfit'
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hn j)) (Nat.mul_le_mul_left _ (hp j))
  have hg := gcdF_dvd (p.2 * n.1.1 + n.2 * p.1.1) N 0
  have hdvd : ∀ i, gcdF (p.2 * n.1.1 + n.2 * p.1.1) N 0 ∣ fld (p.2 * n.1.1 + n.2 * p.1.1) i := by
    intro i
    rcases Nat.lt_or_ge i N with hi | hi
    · exact hg.2 i hi
    · rw [hlin, hp0 i hi, hn0 i hi]; simp
  refine ⟨gcdF (p.2 * n.1.1 + n.2 * p.1.1) N 0, fun i => by rw [← hlin]; exact hdvd i, fun i => ?_⟩
  rw [← hlin]
  exact fld_div _ i _ hdvd

end Erdos530
