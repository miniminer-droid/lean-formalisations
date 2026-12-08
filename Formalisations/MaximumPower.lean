/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The maximum power transfer theorem

A source of voltage `V` with internal resistance `Rs > 0` is connected to a load of resistance
`Rl`. The current is `V / (Rs + Rl)` and the power dissipated in the load is
`V ^ 2 * Rl / (Rs + Rl) ^ 2`. The *maximum power transfer theorem* (Jacobi's law, c. 1840) says
that this power is largest exactly when the load resistance equals the source resistance, and
the largest value is `V ^ 2 / (4 * Rs)`.

For alternating current, voltages and impedances are complex numbers. With an RMS voltage phasor
`V`, source impedance `Zs` with `0 < re Zs` and load impedance `Zl` with `0 ≤ re Zl`, the average
power delivered to the load is `‖V / (Zs + Zl)‖ ^ 2 * re Zl`. It is largest exactly when the load
impedance is the complex conjugate of the source impedance ("conjugate matching").

## Main definitions

* `MaximumPower.dcLoadPower V Rs Rl`: the power delivered to a resistive load.
* `MaximumPower.acLoadPower V Zs Zl`: the average power delivered to a complex load.

## Main results

* `MaximumPower.dcLoadPower_le`, `MaximumPower.dcLoadPower_eq_iff`: the DC theorem.
* `MaximumPower.acLoadPower_le`, `MaximumPower.acLoadPower_eq_iff`: the AC theorem.
* `MaximumPower.acLoadPower_conj`: the power delivered to a conjugate-matched load.
-/

open ComplexConjugate

namespace MaximumPower

/-! ### Direct current -/

/-- The power dissipated in a load of resistance `Rl` connected to a source of voltage `V` with
internal resistance `Rs`: the current is `V / (Rs + Rl)` and the power is current squared times
`Rl`. -/
noncomputable def dcLoadPower (V Rs Rl : ℝ) : ℝ := (V / (Rs + Rl)) ^ 2 * Rl

/-- **Maximum power transfer theorem** (DC): the power delivered to the load is at most
`V ^ 2 / (4 * Rs)`. -/
theorem dcLoadPower_le (V : ℝ) {Rs Rl : ℝ} (hs : 0 < Rs) (hl : 0 ≤ Rl) :
    dcLoadPower V Rs Rl ≤ V ^ 2 / (4 * Rs) := by
  have hpos : 0 < Rs + Rl := by linarith
  have key : V ^ 2 * (Rs + Rl) ^ 2 - V ^ 2 * Rl * (4 * Rs) = V ^ 2 * (Rs - Rl) ^ 2 := by ring
  have hnn : 0 ≤ V ^ 2 * (Rs - Rl) ^ 2 := by positivity
  rw [dcLoadPower, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- **Maximum power transfer theorem** (DC), equality case: for a nonzero source voltage, the
maximum is attained exactly when the load resistance equals the source resistance. -/
theorem dcLoadPower_eq_iff {V Rs Rl : ℝ} (hV : V ≠ 0) (hs : 0 < Rs) (hl : 0 ≤ Rl) :
    dcLoadPower V Rs Rl = V ^ 2 / (4 * Rs) ↔ Rl = Rs := by
  have hpos : 0 < Rs + Rl := by linarith
  have key : V ^ 2 * (Rs + Rl) ^ 2 - V ^ 2 * Rl * (4 * Rs) = V ^ 2 * (Rs - Rl) ^ 2 := by ring
  have hV2 : V ^ 2 ≠ 0 := pow_ne_zero 2 hV
  rw [dcLoadPower, div_pow, div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro h
    have h0 : V ^ 2 * (Rs - Rl) ^ 2 = 0 := by linarith
    have h1 : (Rs - Rl) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hV2
    have h2 : Rs - Rl = 0 := by simpa using h1
    linarith
  · rintro rfl
    ring

/-- The power delivered to a matched load is `V ^ 2 / (4 * Rs)`. -/
theorem dcLoadPower_self {V Rs : ℝ} (hV : V ≠ 0) (hs : 0 < Rs) :
    dcLoadPower V Rs Rs = V ^ 2 / (4 * Rs) :=
  (dcLoadPower_eq_iff hV hs hs.le).mpr rfl

/-! ### Alternating current -/

/-- The average power delivered to a load of impedance `Zl` by a source with RMS voltage phasor
`V` and internal impedance `Zs`: the current phasor is `V / (Zs + Zl)` and the power is its
squared magnitude times the resistance `re Zl` of the load. -/
noncomputable def acLoadPower (V Zs Zl : ℂ) : ℝ := ‖V / (Zs + Zl)‖ ^ 2 * Zl.re

private lemma normSq_add_pos {Zs Zl : ℂ} (hs : 0 < Zs.re) (hl : 0 ≤ Zl.re) :
    0 < (Zs.re + Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2 := by
  have : 0 < Zs.re + Zl.re := by linarith
  positivity

private lemma acLoadPower_eq (V : ℂ) {Zs Zl : ℂ} :
    acLoadPower V Zs Zl = ‖V‖ ^ 2 * Zl.re / ((Zs.re + Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2) := by
  have h : ‖Zs + Zl‖ ^ 2 = (Zs.re + Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  rw [acLoadPower, norm_div, div_pow, h, div_mul_eq_mul_div]

/-- **Maximum power transfer theorem** (AC): the average power delivered to the load is at most
`‖V‖ ^ 2 / (4 * re Zs)`. -/
theorem acLoadPower_le (V : ℂ) {Zs Zl : ℂ} (hs : 0 < Zs.re) (hl : 0 ≤ Zl.re) :
    acLoadPower V Zs Zl ≤ ‖V‖ ^ 2 / (4 * Zs.re) := by
  have hN := normSq_add_pos hs hl
  have key : ‖V‖ ^ 2 * ((Zs.re + Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2) - ‖V‖ ^ 2 * Zl.re * (4 * Zs.re) =
      ‖V‖ ^ 2 * ((Zs.re - Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2) := by ring
  have hnn : 0 ≤ ‖V‖ ^ 2 * ((Zs.re - Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2) := by positivity
  rw [acLoadPower_eq, div_le_div_iff₀ hN (by positivity)]
  linarith

/-- **Maximum power transfer theorem** (AC), equality case: for a nonzero source voltage, the
maximum is attained exactly when the load impedance is the complex conjugate of the source
impedance. -/
theorem acLoadPower_eq_iff {V Zs Zl : ℂ} (hV : V ≠ 0) (hs : 0 < Zs.re) (hl : 0 ≤ Zl.re) :
    acLoadPower V Zs Zl = ‖V‖ ^ 2 / (4 * Zs.re) ↔ Zl = conj Zs := by
  have hN := normSq_add_pos hs hl
  have key : ‖V‖ ^ 2 * ((Zs.re + Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2) - ‖V‖ ^ 2 * Zl.re * (4 * Zs.re) =
      ‖V‖ ^ 2 * ((Zs.re - Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2) := by ring
  have hV2 : ‖V‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hV)
  rw [acLoadPower_eq, div_eq_div_iff hN.ne' (by positivity)]
  constructor
  · intro h
    have h0 : ‖V‖ ^ 2 * ((Zs.re - Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2) = 0 := by linarith
    have h1 : (Zs.re - Zl.re) ^ 2 + (Zs.im + Zl.im) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left hV2
    have h2 : (Zs.re - Zl.re) ^ 2 = 0 := by nlinarith [sq_nonneg (Zs.re - Zl.re), sq_nonneg (Zs.im + Zl.im)]
    have h3 : (Zs.im + Zl.im) ^ 2 = 0 := by nlinarith [sq_nonneg (Zs.re - Zl.re), sq_nonneg (Zs.im + Zl.im)]
    have h4 : Zs.re - Zl.re = 0 := by simpa using h2
    have h5 : Zs.im + Zl.im = 0 := by simpa using h3
    apply Complex.ext
    · rw [Complex.conj_re]
      linarith
    · rw [Complex.conj_im]
      linarith
  · rintro rfl
    rw [Complex.conj_re, Complex.conj_im]
    ring

/-- The power delivered to a conjugate-matched load is `‖V‖ ^ 2 / (4 * re Zs)`. -/
theorem acLoadPower_conj {V Zs : ℂ} (hV : V ≠ 0) (hs : 0 < Zs.re) :
    acLoadPower V Zs (conj Zs) = ‖V‖ ^ 2 / (4 * Zs.re) :=
  (acLoadPower_eq_iff hV hs (by rw [Complex.conj_re]; exact hs.le)).mpr rfl

end MaximumPower
