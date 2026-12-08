/-
Erdős Problem 709 (https://www.erdosproblems.com/709): the growth of `f`.

The problem is OPEN.  This file does not solve it.

Erdős and Surányi proved `(log n)^c ≪ f n ≪ √n` for some `c > 0`.  From the constructions in
`Basic.lean`, `Tensor.lean` and `Parabola.lean` we get a lower bound which is larger than every
power of `log n`.  Proved here, with no `sorry`:

* `exp_sqrt_log_le` : **`exp (√(log n) / 6) ≤ (3/2) * f n` for every `n ≥ 1`**;
* `exp_sqrt_log_isBigO_f` : hence `exp (√(log n) / 6) ≪ f n`;
* `log_rpow_isLittleO_f` : **`(log n) ^ C = o(f n)` for every real `C`**;
* `ersu_lower`, `van_doorn_lower` : the two lower bounds recorded for this problem in the
  `formal-conjectures` library (`(log n)^c ≪ f n` for some `c > 0`, and
  `log n / log log n ≪ f n`), stated exactly as they are stated there.  Both follow at once.

The constant `1/6` is not optimised; on paper the same construction gives
`f n ≥ exp ((√(log 2) - ε) * √(log n))` for every `ε > 0` and all large `n`.

A much stronger bound for large `n`, `f n ≥ exp (log n / (128 * log (log n)))`, is proved in
`QuadraticGrowth.lean` from a different configuration (due to Green and Ruzsa).  The bound of
this file is kept because it holds for every `n ≥ 1`.
-/
import Formalisations.Erdos709.Parabola
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos709

open Filter Asymptotics

/-- **An explicit lower bound for every `n`.**  `f n ≥ (2/3) * exp (√(log n) / 6)`. -/
theorem exp_sqrt_log_le (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (Real.sqrt (Real.log n) / 6) ≤ 3 / 2 * f n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt (Real.log n) / 2 := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊y⌋₊ := ⟨_, rfl⟩
  have hk1 : (k : ℝ) ≤ y := hk ▸ Nat.floor_le hy0
  have hk2 : y < k + 1 := hk ▸ Nat.lt_floor_add_one y
  -- `4 * k ^ 2 ≤ log n`
  have h4 : 4 * (k : ℝ) ^ 2 ≤ Real.log n := by
    have h1 : (k : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk1 2
    have h2 : y ^ 2 = Real.log n / 4 := by
      rw [hy, div_pow, Real.sq_sqrt hL]; norm_num
    linarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by
    have := Real.add_one_le_exp 2
    linarith
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
    exact_mod_cast this
  -- `3 ^ (k ^ 2 + k) ≤ n`
  have hA : (3 : ℝ) ^ (k ^ 2 + k) ≤ n := by
    calc (3 : ℝ) ^ (k ^ 2 + k) ≤ (Real.exp 2) ^ (k ^ 2 + k) :=
          pow_le_pow_left₀ (by norm_num) h3 _
      _ = Real.exp (((k ^ 2 + k : ℕ) : ℝ) * 2) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp (Real.log n) := by
          apply Real.exp_le_exp.mpr
          push_cast
          linarith
      _ = n := Real.exp_log hn0
  have hA' : 3 ^ (k ^ 2 + k) ≤ n * 2 ^ (k ^ 2) := by
    have h1 : 3 ^ (k ^ 2 + k) ≤ n := by exact_mod_cast hA
    exact h1.trans (Nat.le_mul_of_pos_right n (by positivity))
  have hB : ((3 : ℝ) / 2) ^ k ≤ f n := pow_le_f k n hA'
  -- `exp (1/3) ≤ 3/2`
  have hE : Real.exp (1 / 3) ≤ 3 / 2 := by
    have h1 : (1 : ℝ) / 3 ≤ Real.log (3 / 2) := by
      have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
      norm_num at this ⊢
      linarith
    exact (Real.le_log_iff_exp_le (by norm_num)).mp h1
  calc Real.exp (Real.sqrt (Real.log n) / 6)
      ≤ Real.exp (((k + 1 : ℕ) : ℝ) * (1 / 3)) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have : Real.sqrt (Real.log n) / 6 = y / 3 := by rw [hy]; ring
        linarith
    _ = Real.exp (1 / 3) ^ (k + 1) := Real.exp_natCast_mul _ _
    _ ≤ (3 / 2) ^ (k + 1) := pow_le_pow_left₀ (Real.exp_pos _).le hE _
    _ = 3 / 2 * (3 / 2) ^ k := by ring
    _ ≤ 3 / 2 * f n := mul_le_mul_of_nonneg_left hB (by norm_num)

/-- `exp (√(log n) / 6) ≪ f n`. -/
theorem exp_sqrt_log_isBigO_f :
    (fun n : ℕ ↦ Real.exp (Real.sqrt (Real.log n) / 6)) =O[atTop] f := by
  refine IsBigO.of_bound (3 / 2) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hf : 0 ≤ f n := le_trans zero_le_one (one_le_f hn)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hf]
  exact exp_sqrt_log_le n hn

/-- **`f` grows faster than every power of `log n`.** -/
theorem log_rpow_isLittleO_f (C : ℝ) : (fun n : ℕ ↦ Real.log n ^ C) =o[atTop] f := by
  have hg : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop (2 * C)
    (show (0 : ℝ) < 1 / 6 by norm_num)).comp_tendsto hg
  have h2 : (fun n : ℕ ↦ Real.log n ^ C) =o[atTop]
      (fun n : ℕ ↦ Real.exp (Real.sqrt (Real.log n) / 6)) := by
    refine h1.congr' ?_ ?_
    · filter_upwards with n
      simp only [Function.comp]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Real.log_natCast_nonneg n)]
      congr 1; ring
    · filter_upwards with n
      simp only [Function.comp]
      congr 1; ring
  exact h2.trans_isBigO exp_sqrt_log_isBigO_f

/-- The lower bound of Erdős and Surányi, exactly as stated in `formal-conjectures`
(`Erdos709.erdos_709.variants.ersu_lower`).  Here it holds with any exponent. -/
theorem ersu_lower : ∃ c > (0 : ℝ), (fun n : ℕ ↦ Real.log n ^ c) =O[atTop] f :=
  ⟨1, one_pos, (log_rpow_isLittleO_f 1).isBigO⟩

/-- The lower bound `log n / log log n ≪ f n`, exactly as stated in `formal-conjectures`
(`Erdos709.erdos_709.variants.van_doorn_lower`). -/
theorem van_doorn_lower :
    (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) =O[atTop] f := by
  have h1 : (fun n : ℕ ↦ Real.log n / Real.log (Real.log n)) =O[atTop]
      (fun n : ℕ ↦ Real.log n ^ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log n) :=
      (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop 1
    filter_upwards [hev] with n h
    have hL : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (div_nonneg hL (by linarith)),
      Real.norm_of_nonneg hL]
    exact div_le_self hL h
  exact h1.trans (log_rpow_isLittleO_f 1).isBigO

end Erdos709
