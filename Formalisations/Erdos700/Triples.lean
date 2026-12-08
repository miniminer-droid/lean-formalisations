/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 700 (b): close prime triples with increasing gaps

The three-prime lemma (`Erdos700.lt_gcd_sq`) needs primes `p < q < r` whose second gap is larger
than the first and which are very close together: `2 * (r - p) ^ 2 ≤ p`.  This file proves that
there are such triples with `p` as large as we like (`Erdos700.exists_triple`).

No deep fact about primes is used.  The proof has three steps.

* **Counting** (`count_lower`).  The central binomial coefficient `C(2n, n)` exceeds `4 ^ n / n`,
  and each prime power dividing it is at most `2n`, so there are at least about `2n / log₂ (2n)`
  primes up to `2n`.  This is Erdős's classical argument, built from lemmas already in Mathlib.
* **Clustering** (`exists_cluster`).  Hence between `2 * 4 ^ j` and `8 ^ j` there must be `j + 2`
  consecutive primes inside a window shorter than `2 ^ j`: otherwise the primes would be too
  spread out to be that numerous.
* **Doubling** (`doubling`).  If no three of those primes had a larger second gap, then the
  distance to the last prime of the window would at least double at every step backwards, and
  the window would have length at least `2 ^ j`.

This elementary route (counting, pigeonhole, doubling) is the one in Adam Tresmontant's write-up
of November 2026; the constants here are ours.
-/

namespace Erdos700

open Finset

/-! ### Counting primes with the central binomial coefficient -/

/-- `C(2n, n) ≤ (2n) ^ π(2n)`, where `π(2n) = Nat.count Nat.Prime (2n + 1)` is the number of
primes up to `2n`. -/
theorem centralBinom_le (n : ℕ) (hn : 0 < n) :
    Nat.centralBinom n ≤ (2 * n) ^ Nat.count Nat.Prime (2 * n + 1) := by
  calc Nat.centralBinom n
      = ∏ p ∈ range (2 * n + 1), p ^ (Nat.centralBinom n).factorization p :=
        (Nat.prod_pow_factorization_centralBinom n).symm
    _ ≤ ∏ p ∈ range (2 * n + 1), if p.Prime then 2 * n else 1 := by
        apply Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
        intro p _
        split_ifs with hp
        · rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.pow_factorization_choose_le (by omega)
        · rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero]
    _ = (2 * n) ^ Nat.count Nat.Prime (2 * n + 1) := by
        rw [← Finset.prod_filter, Finset.prod_const, Nat.count_eq_card_filter_range]

/-- A lower bound for the number of primes up to `8 ^ (i + 1)`. -/
theorem count_lower (i : ℕ) :
    8 ^ (i + 1) < 2 + 3 * i + 3 * (i + 1) * Nat.count Nat.Prime (8 ^ (i + 1) + 1) := by
  set π := Nat.count Nat.Prime (8 ^ (i + 1) + 1) with hπ
  have h8 : (8 : ℕ) ^ i = 2 ^ (3 * i) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  have hn4 : 4 ≤ 4 * 8 ^ i := by
    have : 0 < 8 ^ i := by positivity
    omega
  have h2n : 2 * (4 * 8 ^ i) = 8 ^ (i + 1) := by ring
  have h1 := Nat.four_pow_lt_mul_centralBinom (4 * 8 ^ i) hn4
  have h2 := centralBinom_le (4 * 8 ^ i) (by omega)
  rw [h2n] at h2
  have h3 : 4 ^ (4 * 8 ^ i) < 4 * 8 ^ i * (8 ^ (i + 1)) ^ π :=
    lt_of_lt_of_le h1 (Nat.mul_le_mul_left _ h2)
  have e1 : (4 : ℕ) ^ (4 * 8 ^ i) = 2 ^ (8 ^ (i + 1)) := by
    rw [← h2n, pow_mul 2 2 (4 * 8 ^ i)]
    norm_num
  have h8' : (8 : ℕ) ^ (i + 1) = 2 ^ (3 * (i + 1)) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  have e2 : 4 * 8 ^ i * (8 ^ (i + 1)) ^ π = 2 ^ (2 + 3 * i + 3 * (i + 1) * π) := by
    rw [h8', h8, pow_add, pow_add, pow_mul 2 (3 * (i + 1)) π]
    norm_num
  rw [e1, e2] at h3
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3

/-! ### Two elementary inequalities -/

theorem three_mul_le_two_pow (j : ℕ) (hj : 9 ≤ j) : 3 * j * (j + 4) ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    nlinarith

theorem add_two_le_four_pow (j : ℕ) (hj : 1 ≤ j) : j + 2 ≤ 4 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    rw [pow_succ]
    omega

/-! ### Clustering -/

/-- If consecutive blocks of `t` terms of a sequence always advance by at least `L`, then the
sequence grows at least linearly. -/
theorem add_mul_le_of_forall {P : ℕ → ℕ} {i₁ t L : ℕ}
    (h : ∀ i, i₁ ≤ i → P i + L ≤ P (i + t)) (s : ℕ) : P i₁ + s * L ≤ P (i₁ + s * t) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h1 := h (i₁ + s * t) (Nat.le_add_right _ _)
    have h2 : i₁ + (s + 1) * t = i₁ + s * t + t := by ring
    rw [h2]
    have h3 : (s + 1) * L = s * L + L := by ring
    omega

/-- Between `2 * 4 ^ j` and `8 ^ j` there are `j + 2` consecutive primes within a window shorter
than `2 ^ j`. -/
theorem exists_cluster (j : ℕ) (hj : 9 ≤ j) :
    ∃ i, 2 * 4 ^ j ≤ Nat.nth Nat.Prime i ∧
      Nat.nth Nat.Prime (i + (j + 1)) < Nat.nth Nat.Prime i + 2 ^ j := by
  have hinf := Nat.infinite_setOfPred_prime
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  set i₁ := Nat.count Nat.Prime (2 * 4 ^ j) with hi₁
  have hstart : 2 * 4 ^ j ≤ Nat.nth Nat.Prime i₁ := Nat.le_nth_count hinf _
  have hi₁le : i₁ ≤ 2 * 4 ^ j := Nat.count_le _
  by_contra hcon
  have hall : ∀ i, i₁ ≤ i →
      Nat.nth Nat.Prime i + 2 ^ j ≤ Nat.nth Nat.Prime (i + (j + 1)) := by
    intro i hi
    by_contra hlt
    exact hcon ⟨i, hstart.trans (hmono.monotone hi), not_le.1 hlt⟩
  -- the primes from index `i₁` on are spread out, so few of them lie below `8 ^ j`
  have hspread := add_mul_le_of_forall hall (4 ^ j + 1)
  have h8 : (8 : ℕ) ^ j = 4 ^ j * 2 ^ j := by rw [← Nat.mul_pow]
  have h2pos : 0 < 2 ^ j := by positivity
  have hbig : 8 ^ j + 1 ≤ Nat.nth Nat.Prime (i₁ + (4 ^ j + 1) * (j + 1)) := by
    have : (4 ^ j + 1) * 2 ^ j = 4 ^ j * 2 ^ j + 2 ^ j := by ring
    omega
  have hcount : Nat.count Nat.Prime (8 ^ j + 1) ≤ i₁ + (4 ^ j + 1) * (j + 1) := by
    calc Nat.count Nat.Prime (8 ^ j + 1)
        ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime (i₁ + (4 ^ j + 1) * (j + 1))) :=
          Nat.count_monotone _ hbig
      _ = i₁ + (4 ^ j + 1) * (j + 1) := Nat.count_nth_of_infinite hinf _
  -- but there are many primes below `8 ^ j`
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hlow := count_lower i
  have hA := add_two_le_four_pow (i + 1) (by omega)
  have hB := three_mul_le_two_pow (i + 1) hj
  set A := 4 ^ (i + 1) with hAdef
  set B := 2 ^ (i + 1) with hBdef
  set π := Nat.count Nat.Prime (8 ^ (i + 1) + 1) with hπ
  have h1 : 3 * (i + 1) * π ≤ 3 * (i + 1) * (2 * A + (A + 1) * (i + 1 + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : 3 * (i + 1) * (i + 1 + 4) * A ≤ B * A := Nat.mul_le_mul_right _ hB
  have h3 : 3 * (i + 1) * (i + 1 + 2) ≤ 3 * (i + 1) * A := Nat.mul_le_mul_left _ hA
  rw [h8] at hlow
  nlinarith

/-! ### Doubling -/

/-- If, in a strictly increasing sequence, no three terms `P x < P (x + 1) < P y` of a window have
a second gap larger than the first, then the window is exponentially long. -/
theorem doubling {P : ℕ → ℕ} (hP : StrictMono P) (i t : ℕ)
    (h : ∀ x y, i ≤ x → x + 1 < y → y ≤ i + t + 1 → P y + P x ≤ 2 * P (x + 1)) :
    P i + 2 ^ t ≤ P (i + t + 1) := by
  have key : ∀ s x, x + s = i + t → i ≤ x → P x + 2 ^ s ≤ P (i + t + 1) := by
    intro s
    induction s with
    | zero =>
      intro x hx _
      have : x = i + t := by omega
      subst this
      have := hP (Nat.lt_succ_self (i + t))
      simpa using this
    | succ s ih =>
      intro x hx hix
      have h1 := ih (x + 1) (by omega) (by omega)
      have h2 := h x (i + t + 1) hix (by omega) le_rfl
      rw [pow_succ]
      omega
  exact key t i (by omega) le_rfl

/-! ### Close prime triples with increasing gaps -/

/-- For every `j ≥ 9` there are primes `p < p + a < p + a + c` with `p ≥ 2 * 4 ^ j`, second gap
larger than the first (`a < c`), and `2 * (a + c) ^ 2 ≤ p`. -/
theorem exists_triple (j : ℕ) (hj : 9 ≤ j) :
    ∃ p a c : ℕ, 2 * 4 ^ j ≤ p ∧ p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime ∧
      0 < a ∧ a < c ∧ 2 * (a + c) ^ 2 ≤ p := by
  have hinf := Nat.infinite_setOfPred_prime
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf
  have hprime : ∀ i, (Nat.nth Nat.Prime i).Prime := fun i => Nat.nth_mem_of_infinite hinf i
  obtain ⟨i, hi, hwin⟩ := exists_cluster j hj
  -- some triple in the window has a larger second gap
  have hex : ∃ x y, i ≤ x ∧ x + 1 < y ∧ y ≤ i + j + 1 ∧
      2 * Nat.nth Nat.Prime (x + 1) < Nat.nth Nat.Prime y + Nat.nth Nat.Prime x := by
    by_contra hcon
    have hall : ∀ x y, i ≤ x → x + 1 < y → y ≤ i + j + 1 →
        Nat.nth Nat.Prime y + Nat.nth Nat.Prime x ≤ 2 * Nat.nth Nat.Prime (x + 1) := by
      intro x y hx hxy hy
      by_contra hlt
      exact hcon ⟨x, y, hx, hxy, hy, not_le.1 hlt⟩
    have := doubling hmono i j hall
    have e : i + (j + 1) = i + j + 1 := by ring
    rw [e] at hwin
    omega
  obtain ⟨x, y, hx, hxy, hy, hgap⟩ := hex
  have h1 : Nat.nth Nat.Prime x < Nat.nth Nat.Prime (x + 1) := hmono (Nat.lt_succ_self x)
  have h2 : Nat.nth Nat.Prime (x + 1) < Nat.nth Nat.Prime y := hmono hxy
  have h3 : Nat.nth Nat.Prime i ≤ Nat.nth Nat.Prime x := hmono.monotone hx
  have h4 : Nat.nth Nat.Prime y ≤ Nat.nth Nat.Prime (i + (j + 1)) :=
    hmono.monotone (by omega)
  refine ⟨Nat.nth Nat.Prime x, Nat.nth Nat.Prime (x + 1) - Nat.nth Nat.Prime x,
    Nat.nth Nat.Prime y - Nat.nth Nat.Prime (x + 1), by omega, hprime x, ?_, ?_, by omega,
    by omega, ?_⟩
  · have : Nat.nth Nat.Prime x + (Nat.nth Nat.Prime (x + 1) - Nat.nth Nat.Prime x) =
        Nat.nth Nat.Prime (x + 1) := by omega
    rw [this]
    exact hprime _
  · have : Nat.nth Nat.Prime x + (Nat.nth Nat.Prime (x + 1) - Nat.nth Nat.Prime x) +
        (Nat.nth Nat.Prime y - Nat.nth Nat.Prime (x + 1)) = Nat.nth Nat.Prime y := by omega
    rw [this]
    exact hprime _
  · have hle : Nat.nth Nat.Prime (x + 1) - Nat.nth Nat.Prime x +
        (Nat.nth Nat.Prime y - Nat.nth Nat.Prime (x + 1)) ≤ 2 ^ j := by omega
    have hsq := Nat.pow_le_pow_left hle 2
    have e : ((2 : ℕ) ^ j) ^ 2 = 4 ^ j := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e] at hsq
    omega

end Erdos700
