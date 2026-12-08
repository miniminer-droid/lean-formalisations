/-
Erdős Problem 709: concrete lower bounds from the quadratic configurations of `Quadratic.lean`.

The problem is OPEN.  This file does not solve it.

Each theorem below says `f n ≥ r + 1` for all `n` from an explicit threshold on.  The
configuration has `lam * Q` lines, where `Q` is the product of the listed moduli; the times are
`1, …, r` with `r = 2 * c`, centred at `c`.  The moduli are `4`, odd prime powers and odd
primes, pairwise coprime.  The number of values of `x ^ 2 + s * x` modulo `q` is at most
`rhoFn q`: `2` for `q = 4`, `4` for `q = 9`, `11` for `q = 25`, `22` for `q = 49` (checked by
`decide`), and `(q + 1) / 2` for every other odd `q` (`card_quadValues_le_of_odd`).

The moduli were chosen by the script `explore/quadratic.py`.  The thresholds are those given by
the bound proved in `Quadratic.lean`; they are not claimed to be the best possible.
-/
import Formalisations.Erdos709.Quadratic
import Mathlib.Algebra.BigOperators.Intervals

namespace Erdos709

open Finset

/-! ### The sum of the block lengths -/

private lemma sum_Icc_one_eq_sum_range (g : ℕ → ℕ) (r : ℕ) :
    ∑ t ∈ Finset.Icc 1 r, g t = ∑ i ∈ Finset.range r, g (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma sum_range_dist (c : ℕ) :
    ∑ i ∈ Finset.range (2 * c), (i + 1 - c + (c - (i + 1))) = c ^ 2 := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h1 : 2 * (c + 1) = 2 * c + 1 + 1 := by ring
    rw [h1, Finset.sum_range_succ', Finset.sum_range_succ]
    have h2 : ∀ i ∈ Finset.range (2 * c),
        (i + 1 + 1 - (c + 1) + (c + 1 - (i + 1 + 1))) = (i + 1 - c + (c - (i + 1))) := by
      intro i _
      omega
    rw [Finset.sum_congr rfl h2, ih]
    have h3 : 2 * c + 1 + 1 - (c + 1) + (c + 1 - (2 * c + 1 + 1)) = c + 1 := by omega
    have h4 : 0 + 1 - (c + 1) + (c + 1 - (0 + 1)) = c := by omega
    rw [h3, h4]
    ring

/-- For the times `1, …, 2 * c` centred at `c`: `∑ (|t - c| * lam + 1) = c ^ 2 * lam + 2 * c`. -/
lemma sum_weights_even (c lam : ℕ) :
    ∑ t ∈ Finset.Icc 1 (2 * c), ((t - c + (c - t)) * lam + 1) = c ^ 2 * lam + 2 * c := by
  rw [sum_Icc_one_eq_sum_range, Finset.sum_add_distrib, ← Finset.sum_mul, sum_range_dist]
  simp

/-! ### Numbers of values for the moduli used -/

lemma card_quadValues_four (s : ℤ) : (quadValues 4 s).card ≤ 2 := by
  have h : ∀ σ : ZMod 4, ((Finset.range 4).image
      (fun x : ℕ => (x : ZMod 4) ^ 2 + σ * (x : ZMod 4))).card ≤ 2 := by decide +kernel
  exact h (s : ZMod 4)

lemma card_quadValues_nine (s : ℤ) : (quadValues 9 s).card ≤ 4 := by
  have h : ∀ σ : ZMod 9, ((Finset.range 9).image
      (fun x : ℕ => (x : ZMod 9) ^ 2 + σ * (x : ZMod 9))).card ≤ 4 := by decide +kernel
  exact h (s : ZMod 9)

lemma card_quadValues_twentyFive (s : ℤ) : (quadValues 25 s).card ≤ 11 := by
  have h : ∀ σ : ZMod 25, ((Finset.range 25).image
      (fun x : ℕ => (x : ZMod 25) ^ 2 + σ * (x : ZMod 25))).card ≤ 11 := by decide +kernel
  exact h (s : ZMod 25)

lemma card_quadValues_fortyNine (s : ℤ) : (quadValues 49 s).card ≤ 22 := by
  have h : ∀ σ : ZMod 49, ((Finset.range 49).image
      (fun x : ℕ => (x : ZMod 49) ^ 2 + σ * (x : ZMod 49))).card ≤ 22 := by decide +kernel
  exact h (s : ZMod 49)

/-- The bound used for the number of values of `x ^ 2 + s * x` modulo `q`. -/
def rhoFn (q : ℕ) : ℕ :=
  if q = 4 then 2 else if q = 9 then 4 else if q = 25 then 11 else if q = 49 then 22
  else (q + 1) / 2

lemma card_quadValues_le_rhoFn {q : ℕ} (hq : q = 4 ∨ q % 2 = 1) (s : ℤ) :
    (quadValues q s).card ≤ rhoFn q := by
  unfold rhoFn
  split_ifs with h4 h9 h25 h49
  · subst h4
    exact card_quadValues_four s
  · subst h9
    exact card_quadValues_nine s
  · subst h25
    exact card_quadValues_twentyFive s
  · subst h49
    exact card_quadValues_fortyNine s
  · exact card_quadValues_le_of_odd (Nat.odd_iff.2 (by omega)) s

/-- The form of `le_f_of_moduli` used for the concrete cases: the moduli are `4` or odd and
pairwise coprime, the times are `1, …, 2 * c`, centred at `c`. -/
theorem le_f_of_moduli_even (S : Finset ℕ) (lam c n : ℕ)
    (hS : ∀ i ∈ S, i = 4 ∨ i % 2 = 1)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime i j)
    (h : (c ^ 2 * lam + 2 * c) * ∏ i ∈ S, rhoFn i < lam * ∏ i ∈ S, i)
    (hn : (c ^ 2 * lam + 2 * c) * ∏ i ∈ S, rhoFn i < n) :
    ((2 * c : ℕ) : ℝ) + 1 ≤ f n :=
  le_f_of_moduli S (fun i => i) rhoFn lam c (2 * c) n (c ^ 2 * lam + 2 * c)
    (fun i hi => by rcases hS i hi with h | h <;> omega) hcop
    (fun i hi s => card_quadValues_le_rhoFn (hS i hi) s)
    (sum_weights_even c lam).le h hn

/-! ### Concrete cases -/

/-- `f n ≥ 7` for `n ≥ 2305` (about `2.30e+03`): moduli `[4, 9, 5, 7]`, `2520` lines. -/
theorem seven_le_f_of_quad {n : ℕ} (hn : 2305 ≤ n) : (7 : ℝ) ≤ f n := by
  have h := le_f_of_moduli_even ({4, 9, 5, 7} : Finset ℕ) 2 3 n
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (lt_of_lt_of_le (by decide +kernel) hn)
  norm_num at h ⊢
  exact h

/-- `f n ≥ 11` for `n ≥ 126721` (about `1.27e+05`): moduli `[4, 9, 25, 7, 11]`, `138600` lines. -/
theorem eleven_le_f_of_quad {n : ℕ} (hn : 126721 ≤ n) : (11 : ℝ) ≤ f n := by
  have h := le_f_of_moduli_even ({4, 9, 25, 7, 11} : Finset ℕ) 2 5 n
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (lt_of_lt_of_le (by decide +kernel) hn)
  norm_num at h ⊢
  exact h

/-- `f n ≥ 21` for `n ≥ 29272321` (about `2.93e+07`): moduli `[4, 9, 25, 7, 11, 13, 17]`, `30630600` lines. -/
theorem twentyOne_le_f_of_quad {n : ℕ} (hn : 29272321 ≤ n) : (21 : ℝ) ≤ f n := by
  have h := le_f_of_moduli_even ({4, 9, 25, 7, 11, 13, 17} : Finset ℕ) 2 10 n
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (lt_of_lt_of_le (by decide +kernel) hn)
  norm_num at h ⊢
  exact h

/-- `f n ≥ 101` for `n ≥ 189301432320001` (about `1.89e+14`): moduli `[4, 9, 25, 7, 11, 13, 17, 19, 23, 29, 31, 37]`, `222622144044300` lines. -/
theorem hundredOne_le_f_of_quad {n : ℕ} (hn : 189301432320001 ≤ n) : (101 : ℝ) ≤ f n := by
  have h := le_f_of_moduli_even ({4, 9, 25, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) 1 50 n
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (lt_of_lt_of_le (by decide +kernel) hn)
  norm_num at h ⊢
  exact h

/-- `f n ≥ 1001` for `n ≥ 49955725875760201728000001` (about `5.00e+25`): moduli `[4, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71]`, `49964850459107369638873020` lines. -/
theorem thousandOne_le_f_of_quad {n : ℕ} (hn : 49955725875760201728000001 ≤ n) : (1001 : ℝ) ≤ f n := by
  have h := le_f_of_moduli_even ({4, 9, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 71} : Finset ℕ) 1 500 n
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (lt_of_lt_of_le (by decide +kernel) hn)
  norm_num at h ⊢
  exact h

/-- `f n ≥ 10001` for `n ≥ 467797482887584675303373930496000000001` (about `4.68e+38`): moduli `[4, 9, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]`, `484169272428558869198151450939668774700` lines. -/
theorem tenThousandOne_le_f_of_quad {n : ℕ} (hn : 467797482887584675303373930496000000001 ≤ n) : (10001 : ℝ) ≤ f n := by
  have h := le_f_of_moduli_even ({4, 9, 25, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) 1 5000 n
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (lt_of_lt_of_le (by decide +kernel) hn)
  norm_num at h ⊢
  exact h

/-- `f n ≥ 1000001` for `n ≥ 24154285521089719239025088147609359050217140768473088000000000000001` (about `2.42e+67`): moduli `[4, 9, 25, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]`, `28888422622079517811708386477034032875892573918186392262478904738100` lines. -/
theorem millionOne_le_f_of_quad {n : ℕ} (hn : 24154285521089719239025088147609359050217140768473088000000000000001 ≤ n) : (1000001 : ℝ) ≤ f n := by
  have h := le_f_of_moduli_even ({4, 9, 25, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167} : Finset ℕ) 1 500000 n
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (lt_of_lt_of_le (by decide +kernel) hn)
  norm_num at h ⊢
  exact h

end Erdos709
