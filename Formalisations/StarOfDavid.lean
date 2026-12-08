/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# The Star of David theorem

The six neighbours of an entry `C(n+1, k+1)` of Pascal's triangle form a hexagon. Taking every
other vertex gives two triangles, which together look like a Star of David. The *Star of David
theorem* (conjectured by H. W. Gould in 1972, proved by Hillman and Hoggatt) states that the two
triangles have the same greatest common divisor:

`gcd (C(n, k), C(n+1, k+2), C(n+2, k+1)) = gcd (C(n, k+1), C(n+1, k), C(n+2, k+2))`.

We also record the older and easier fact (Hoggatt–Hansell) that the two triangles have the same
product.

## Main results

* `Nat.Choose.starOfDavid_mul`: the products over the two triangles agree.
* `Nat.Choose.starOfDavid_gcd`: the gcds over the two triangles agree (Star of David theorem).
* `Nat.Choose.starOfDavid_gcd'`: the same statement in the textbook indexing, around `C(n, k)`
  with `1 ≤ k` and `1 ≤ n`.

## Proof sketch

Write `a₁ = C(n, k)`, `a₂ = C(n+1, k+2)`, `a₃ = C(n+2, k+1)` and `b₁ = C(n, k+1)`,
`b₂ = C(n+1, k)`, `b₃ = C(n+2, k+2)`. Pascal's rule gives `a₃ = a₁ + b₁ + b₂` and
`b₃ = a₁ + b₁ + a₂`, and the absorption identities give

* `(k + 1) * b₁ = (n - k) * a₁`,
* `(k + 2) * a₂ = (n + 1) * b₁`,
* `(n + 1 - k) * b₂ = (n + 1) * a₁`.

If `d` divides `a₁`, `a₂` and `a₃`, then it divides `b₁ + b₂`, and
`b₁ = (n + 1 - k) * (b₁ + b₂) - (n + 1) * a₁ - (k + 2) * a₂ + (n - k) * a₁` shows `d ∣ b₁`.
The other direction is symmetric.
-/

namespace Nat.Choose

/-- Pascal's rule two rows down: `C(n+2, k+1) = C(n, k) + C(n, k+1) + C(n+1, k)`. -/
private lemma a₃_eq (n k : ℕ) :
    (n + 2).choose (k + 1) = n.choose k + n.choose (k + 1) + (n + 1).choose k := by
  rw [Nat.choose_succ_succ' (n + 1) k, Nat.choose_succ_succ' n k]
  ring

/-- Pascal's rule two rows down: `C(n+2, k+2) = C(n, k) + C(n, k+1) + C(n+1, k+2)`. -/
private lemma b₃_eq (n k : ℕ) :
    (n + 2).choose (k + 2) = n.choose k + n.choose (k + 1) + (n + 1).choose (k + 2) := by
  rw [Nat.choose_succ_succ' (n + 1) (k + 1), Nat.choose_succ_succ' n k]

/-- Integer form of `(k + 1) * C(n, k+1) = (n - k) * C(n, k)`, valid for all `n` and `k`. -/
private lemma absorb₁ (n k : ℕ) :
    ((k : ℤ) + 1) * n.choose (k + 1) = ((n : ℤ) - k) * n.choose k := by
  rcases le_or_gt k n with h | h
  · have := Nat.choose_succ_right_eq n k
    rw [mul_comm, mul_comm (n.choose k)] at this
    have h' := congrArg (Nat.cast : ℕ → ℤ) this
    push_cast [Nat.cast_sub h] at h'
    exact h'
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (h.trans (Nat.lt_succ_self k))]

/-- Integer form of `(k + 2) * C(n+1, k+2) = (n + 1) * C(n, k+1)`. -/
private lemma absorb₂ (n k : ℕ) :
    ((k : ℤ) + 2) * (n + 1).choose (k + 2) = ((n : ℤ) + 1) * n.choose (k + 1) := by
  have h' := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq n (k + 1))
  push_cast at h'
  linear_combination -h'

/-- Integer form of `(n + 1 - k) * C(n+1, k) = (n + 1) * C(n, k)`, valid for all `n` and `k`. -/
private lemma absorb₃ (n k : ℕ) :
    ((n : ℤ) + 1 - k) * (n + 1).choose k = ((n : ℤ) + 1) * n.choose k := by
  rcases le_or_gt k (n + 1) with h | h
  · have := Nat.choose_mul_succ_eq n k
    have h' := congrArg (Nat.cast : ℕ → ℤ) this
    push_cast [Nat.cast_sub h] at h'
    linear_combination -h'
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt ((Nat.lt_succ_self n).trans h)]

/-- Integer form of `(k + 2) * C(n+2, k+2) = (n + 1 - k) * C(n+2, k+1)`. -/
private lemma absorb₄ (n k : ℕ) :
    ((k : ℤ) + 2) * (n + 2).choose (k + 2) = ((n : ℤ) + 1 - k) * (n + 2).choose (k + 1) := by
  rcases le_or_gt k (n + 1) with h | h
  · have h₁ := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq (n + 1) (k + 1))
    have h₂ := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (n + 1) (k + 1))
    have h' : n + 1 + 1 - (k + 1) = n + 1 - k := by omega
    rw [h'] at h₂
    push_cast [Nat.cast_sub h] at h₁ h₂
    linear_combination -h₁ + h₂
  · simp [Nat.choose_eq_zero_of_lt (show n + 2 < k + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n + 2 < k + 2 by omega)]

/-- **Hoggatt–Hansell identity**: the two triangles of the Star of David around `C(n+1, k+1)` in
Pascal's triangle have the same product. -/
theorem starOfDavid_mul (n k : ℕ) :
    n.choose k * (n + 1).choose (k + 2) * (n + 2).choose (k + 1) =
      n.choose (k + 1) * (n + 1).choose k * (n + 2).choose (k + 2) := by
  have hpos : (0 : ℤ) < ((k : ℤ) + 2) * (n + 1) := by positivity
  zify
  apply mul_left_cancel₀ hpos.ne'
  linear_combination ((n : ℤ) + 1) * n.choose k * (n + 2).choose (k + 1) * absorb₂ n k
    - ((n : ℤ) + 1) * n.choose (k + 1) * (n + 1).choose k * absorb₄ n k
    - ((n : ℤ) + 1) * n.choose (k + 1) * (n + 2).choose (k + 1) * absorb₃ n k

/-- If `d` divides the first triangle `C(n, k)`, `C(n+1, k+2)`, `C(n+2, k+1)` of the Star of
David, then it divides `C(n, k+1)`. -/
private lemma dvd_b₁ {n k d : ℕ} (h₁ : d ∣ n.choose k) (h₂ : d ∣ (n + 1).choose (k + 2))
    (h₃ : d ∣ (n + 2).choose (k + 1)) : d ∣ n.choose (k + 1) := by
  rw [a₃_eq] at h₃
  rw [← Int.natCast_dvd_natCast] at h₁ h₂ h₃ ⊢
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  obtain ⟨z, hz⟩ := h₃
  push_cast at hz
  refine ⟨((n : ℤ) + 1 - k) * (z - x) - (n + 1) * x - (k + 2) * y + (n - k) * x, ?_⟩
  linear_combination ((n : ℤ) + 1 - k) * hz - ((n : ℤ) + 2) * hx - (k + 2 : ℤ) * hy
    - absorb₃ n k + absorb₂ n k + absorb₁ n k

/-- If `d` divides the second triangle `C(n, k+1)`, `C(n+1, k)`, `C(n+2, k+2)` of the Star of
David, then it divides `C(n, k)`. -/
private lemma dvd_a₁ {n k d : ℕ} (h₁ : d ∣ n.choose (k + 1)) (h₂ : d ∣ (n + 1).choose k)
    (h₃ : d ∣ (n + 2).choose (k + 2)) : d ∣ n.choose k := by
  rw [b₃_eq] at h₃
  rw [← Int.natCast_dvd_natCast] at h₁ h₂ h₃ ⊢
  obtain ⟨x, hx⟩ := h₁
  obtain ⟨y, hy⟩ := h₂
  obtain ⟨z, hz⟩ := h₃
  push_cast at hz
  refine ⟨(k + 2) * (z - x) - (n + 1) * x - ((n : ℤ) + 1 - k) * y + (k + 1) * x, ?_⟩
  linear_combination (k + 2 : ℤ) * hz - ((n : ℤ) + 2) * hx - ((n : ℤ) + 1 - k) * hy
    - absorb₂ n k + absorb₃ n k - absorb₁ n k

/-- **Star of David theorem**: the two triangles of the Star of David around `C(n+1, k+1)` in
Pascal's triangle have the same greatest common divisor. -/
theorem starOfDavid_gcd (n k : ℕ) :
    Nat.gcd (Nat.gcd (n.choose k) ((n + 1).choose (k + 2))) ((n + 2).choose (k + 1)) =
      Nat.gcd (Nat.gcd (n.choose (k + 1)) ((n + 1).choose k)) ((n + 2).choose (k + 2)) := by
  apply Nat.dvd_antisymm
  · set d := Nat.gcd (Nat.gcd (n.choose k) ((n + 1).choose (k + 2))) ((n + 2).choose (k + 1))
    have h₁ : d ∣ n.choose k := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have h₂ : d ∣ (n + 1).choose (k + 2) := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have h₃ : d ∣ (n + 2).choose (k + 1) := Nat.gcd_dvd_right _ _
    have hb₁ : d ∣ n.choose (k + 1) := dvd_b₁ h₁ h₂ h₃
    have hb₂ : d ∣ (n + 1).choose k := by
      rw [a₃_eq] at h₃
      exact (Nat.dvd_add_right (Nat.dvd_add h₁ hb₁)).mp h₃
    have hb₃ : d ∣ (n + 2).choose (k + 2) := by
      rw [b₃_eq]
      exact Nat.dvd_add (Nat.dvd_add h₁ hb₁) h₂
    exact Nat.dvd_gcd (Nat.dvd_gcd hb₁ hb₂) hb₃
  · set d := Nat.gcd (Nat.gcd (n.choose (k + 1)) ((n + 1).choose k)) ((n + 2).choose (k + 2))
    have h₁ : d ∣ n.choose (k + 1) := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
    have h₂ : d ∣ (n + 1).choose k := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
    have h₃ : d ∣ (n + 2).choose (k + 2) := Nat.gcd_dvd_right _ _
    have ha₁ : d ∣ n.choose k := dvd_a₁ h₁ h₂ h₃
    have ha₂ : d ∣ (n + 1).choose (k + 2) := by
      rw [b₃_eq] at h₃
      exact (Nat.dvd_add_right (Nat.dvd_add ha₁ h₁)).mp h₃
    have ha₃ : d ∣ (n + 2).choose (k + 1) := by
      rw [a₃_eq]
      exact Nat.dvd_add (Nat.dvd_add ha₁ h₁) h₂
    exact Nat.dvd_gcd (Nat.dvd_gcd ha₁ ha₂) ha₃

/-- **Star of David theorem**, in the textbook indexing around the entry `C(n, k)`:
`gcd (C(n-1, k-1), C(n, k+1), C(n+1, k)) = gcd (C(n-1, k), C(n, k-1), C(n+1, k+1))`. -/
theorem starOfDavid_gcd' {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    Nat.gcd (Nat.gcd ((n - 1).choose (k - 1)) (n.choose (k + 1))) ((n + 1).choose k) =
      Nat.gcd (Nat.gcd ((n - 1).choose k) (n.choose (k - 1))) ((n + 1).choose (k + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact starOfDavid_gcd n k

end Nat.Choose
