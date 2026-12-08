/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The parallel axis theorem

The *moment of inertia* of a body about an axis measures how hard it is to spin the body about
that axis: it is the sum over the particles of the body of mass times squared distance to the
axis. The *parallel axis theorem* (Huygens–Steiner theorem) says that the moment of inertia
about any axis equals the moment of inertia about the parallel axis through the centre of mass,
plus the total mass times the squared distance between the two axes.

We prove this for a finite system of point masses `m i` at positions `x i` in a real inner
product space `E` (for instance `ℝ³`). An axis is given by a point `a` on it and a unit direction
vector `u`. The squared distance from a point `y` to the axis is `‖y - a‖² - ⟪y - a, u⟫²`
(see `ParallelAxis.sqDistToAxis_eq`, which identifies this with the squared distance from `y` to
its orthogonal projection onto the axis).

## Main definitions

* `ParallelAxis.sqDistToAxis a u y`: squared distance from `y` to the axis through `a` with unit
  direction `u`.
* `ParallelAxis.momentOfInertia s m x a u`: moment of inertia of the point masses about that axis.

## Main results

* `ParallelAxis.momentOfInertia_eq`: **parallel axis theorem**.
* `ParallelAxis.momentOfInertia_le`: for positive total mass, among all parallel axes the one
  through the centre of mass has the least moment of inertia.
* `ParallelAxis.sum_mul_norm_sub_sq`: the analogous statement for the polar moment about a point
  (Lagrange's identity), `∑ mᵢ ‖xᵢ - a‖² = ∑ mᵢ ‖xᵢ - c‖² + M ‖c - a‖²`.
-/

open Finset
open scoped RealInnerProductSpace

namespace ParallelAxis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- The squared distance from the point `y` to the axis through `a` with unit direction `u`. -/
noncomputable def sqDistToAxis (a u y : E) : ℝ := ‖y - a‖ ^ 2 - ⟪y - a, u⟫ ^ 2

/-- `sqDistToAxis a u y` is the squared distance from `y` to its orthogonal projection
`a + ⟪y - a, u⟫ • u` onto the axis. -/
theorem sqDistToAxis_eq {a u y : E} (hu : ‖u‖ = 1) :
    sqDistToAxis a u y = ‖y - (a + ⟪y - a, u⟫ • u)‖ ^ 2 := by
  have h : y - (a + ⟪y - a, u⟫ • u) = (y - a) - ⟪y - a, u⟫ • u := by abel
  rw [h, norm_sub_sq_real, norm_smul, real_inner_smul_right, hu, sqDistToAxis, Real.norm_eq_abs,
    mul_one, sq_abs]
  ring

/-- The moment of inertia of the point masses `m i` at positions `x i`, `i ∈ s`, about the axis
through `a` with unit direction `u`. -/
noncomputable def momentOfInertia (s : Finset ι) (m : ι → ℝ) (x : ι → E) (a u : E) : ℝ :=
  ∑ i ∈ s, m i * sqDistToAxis a u (x i)

/-- If `c` is the centre of mass then the mass-weighted sum of `⟪x i - c, w⟫` vanishes. -/
private lemma sum_mul_inner_eq_zero {s : Finset ι} {m : ι → ℝ} {x : ι → E} {c : E}
    (hc : ∑ i ∈ s, m i • (x i - c) = 0) (w : E) : ∑ i ∈ s, m i * ⟪x i - c, w⟫ = 0 := by
  simp_rw [← real_inner_smul_left]
  rw [← sum_inner, hc, inner_zero_left]

/-- **Parallel axis theorem** (Huygens–Steiner). Let `c` be the centre of mass of the point masses
`m i` at `x i`, i.e. `∑ m i • (x i - c) = 0`. Then the moment of inertia about the axis through
`a` with direction `u` equals the moment of inertia about the parallel axis through `c` plus the
total mass times the squared distance between the two axes. -/
theorem momentOfInertia_eq {s : Finset ι} {m : ι → ℝ} {x : ι → E} {c : E}
    (hc : ∑ i ∈ s, m i • (x i - c) = 0) (a u : E) :
    momentOfInertia s m x a u =
      momentOfInertia s m x c u + (∑ i ∈ s, m i) * sqDistToAxis a u c := by
  have h1 := sum_mul_inner_eq_zero hc (c - a)
  have h2 := sum_mul_inner_eq_zero hc u
  have hterm : ∀ i ∈ s, m i * sqDistToAxis a u (x i) =
      m i * sqDistToAxis c u (x i) + m i * sqDistToAxis a u c
        + 2 * (m i * ⟪x i - c, c - a⟫) - 2 * ⟪c - a, u⟫ * (m i * ⟪x i - c, u⟫) := by
    intro i _
    have e : x i - a = (x i - c) + (c - a) := by abel
    simp only [sqDistToAxis]
    rw [e, norm_add_sq_real, inner_add_left]
    ring
  rw [momentOfInertia, sum_congr rfl hterm, sum_sub_distrib, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← mul_sum, h1, h2, ← sum_mul, momentOfInertia]
  ring

/-- For positive total mass, the moment of inertia about an axis through the centre of mass is
the smallest among all parallel axes. -/
theorem momentOfInertia_le {s : Finset ι} {m : ι → ℝ} {x : ι → E} {c : E}
    (hc : ∑ i ∈ s, m i • (x i - c) = 0) (hm : 0 ≤ ∑ i ∈ s, m i) (a : E) {u : E} (hu : ‖u‖ = 1) :
    momentOfInertia s m x c u ≤ momentOfInertia s m x a u := by
  rw [momentOfInertia_eq hc a u, sqDistToAxis_eq hu]
  have : 0 ≤ (∑ i ∈ s, m i) * ‖c - (a + ⟪c - a, u⟫ • u)‖ ^ 2 := by positivity
  linarith

/-- The point version of the parallel axis theorem (Lagrange's identity): the polar moment of
inertia about a point `a` equals the polar moment about the centre of mass `c` plus the total
mass times `‖c - a‖²`. -/
theorem sum_mul_norm_sub_sq {s : Finset ι} {m : ι → ℝ} {x : ι → E} {c : E}
    (hc : ∑ i ∈ s, m i • (x i - c) = 0) (a : E) :
    ∑ i ∈ s, m i * ‖x i - a‖ ^ 2 =
      ∑ i ∈ s, m i * ‖x i - c‖ ^ 2 + (∑ i ∈ s, m i) * ‖c - a‖ ^ 2 := by
  have h1 := sum_mul_inner_eq_zero hc (c - a)
  have hterm : ∀ i ∈ s, m i * ‖x i - a‖ ^ 2 =
      m i * ‖x i - c‖ ^ 2 + m i * ‖c - a‖ ^ 2 + 2 * (m i * ⟪x i - c, c - a⟫) := by
    intro i _
    have e : x i - a = (x i - c) + (c - a) := by abel
    rw [e, norm_add_sq_real]
    ring
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← mul_sum, h1, ← sum_mul]
  ring

end ParallelAxis
