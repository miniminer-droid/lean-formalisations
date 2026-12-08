/-
Erdős Problem 709: lower bounds from the quadratic configurations of Green and Ruzsa.

The problem is OPEN.  This file does not solve it.

Credit.  Nothing in this file is a new idea.

* The configuration is due to Ben Green and Imre Ruzsa, "On the arithmetic Kakeya conjecture of
  Katz and Tao" (Periodica Mathematica Hungarica 78 (2019), arXiv:1712.02108), Section 5:
  modulo an odd number `Q` the numbers `d ^ 2 + j * d` take few values, because
  `d ^ 2 + j * d = (d + j / 2) ^ 2 - j ^ 2 / 4` and only about half of the residues modulo each
  prime are squares.  They use it to build small sets of integers that contain an arithmetic
  progression of length `k` with every common difference.
* Kaizhe Chen and Samuel Korsky, "Improved Bounds for Distinct Multiples in Intervals"
  (arXiv:2607.26450, 2026), use that configuration, together with the Chinese remainder
  theorem, to construct long intervals without distinct multiples of the primes up to `n`.
  Their theorem implies a lower bound for the function `f` of Problem 709 of the same strength
  as the one proved in `QuadraticGrowth.lean`.

What is done here is to feed the configuration into the main theorem of `Basic.lean`
(`le_f_of_lines`), which turns any such configuration into a lower bound for `f`, and to check
every step in Lean.  Problem 709 allows arbitrary sets of integers, so no primes in short
intervals are needed and the statement is completely explicit.

The configuration (`quadLines Q N c`).  Line number `E` (for `E < N`, where `N` is a multiple
of `Q`) has slope `E` and intercept `c * (N - 1 - E) + (E ^ 2 + c) % Q`.  At time `t` its
position is congruent to `E ^ 2 + (t - c) * E` modulo `Q`, and lies in a block of
`(|t - c| * N / Q + 1) * Q` consecutive integers.  So the number of positions at time `t` is at
most `(|t - c| * N / Q + 1)` times the number of values of `x ^ 2 + (t - c) * x` modulo `Q`
(`card_slice_quadLines_le`).

The number of values (`quadValues`).
* It is multiplicative over coprime moduli (`card_quadValues_mul_le`, Chinese remainder
  theorem).
* For an odd modulus `q` it is at most `(q + 1) / 2` (`card_quadValues_le_of_odd`).

Results.
* `le_f_of_quadLines`: the general statement.
* `le_f_of_moduli`: the same for a product of pairwise coprime moduli.
-/
import Formalisations.Erdos709.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.LinearCombination

namespace Erdos709

open Finset

/-! ### Values of `x ^ 2 + s * x` modulo `Q` -/

/-- The set of values of `x ^ 2 + s * x` modulo `Q`. -/
def quadValues (Q : ℕ) (s : ℤ) : Finset (ZMod Q) :=
  (Finset.range Q).image (fun x : ℕ => (x : ZMod Q) ^ 2 + (s : ZMod Q) * (x : ZMod Q))

lemma natCast_mem_quadValues {Q : ℕ} (hQ : 0 < Q) (s : ℤ) (x : ℕ) :
    (x : ZMod Q) ^ 2 + (s : ZMod Q) * (x : ZMod Q) ∈ quadValues Q s := by
  refine Finset.mem_image.2 ⟨x % Q, Finset.mem_range.2 (Nat.mod_lt _ hQ), ?_⟩
  rw [ZMod.natCast_mod]

/-- The number of values is multiplicative over coprime moduli (we only need `≤`). -/
lemma card_quadValues_mul_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (h : Nat.Coprime m n) (s : ℤ) :
    (quadValues (m * n) s).card ≤ (quadValues m s).card * (quadValues n s).card := by
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_injOn (fun v => ZMod.chineseRemainder h v)
  · intro v hv
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
    refine Finset.mem_product.2 ⟨?_, ?_⟩
    · have := natCast_mem_quadValues hm s x
      simpa using this
    · have := natCast_mem_quadValues hn s x
      simpa using this
  · exact (ZMod.chineseRemainder h).injective.injOn

/-- For an odd modulus `q`, the polynomial `x ^ 2 + s * x` takes at most `(q + 1) / 2` values:
complete the square, and note that `y` and `-y` have the same square. -/
lemma card_quadValues_le_of_odd {q : ℕ} (hq : Odd q) (s : ℤ) :
    (quadValues q s).card ≤ (q + 1) / 2 := by
  obtain ⟨k, rfl⟩ := hq
  have h2 : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 = 1 := by
    have h : ((2 * k + 1 + 1 : ℕ) : ZMod (2 * k + 1)) = 1 := by
      rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    have h' : (2 * k + 1 + 1 : ℕ) = (k + 1) * 2 := by ring
    rw [h'] at h
    push_cast at h ⊢
    exact h
  have hsub : quadValues (2 * k + 1) s ⊆ (Finset.range (k + 1)).image
      (fun y : ℕ => (y : ZMod (2 * k + 1)) ^ 2 -
        (((k + 1 : ℕ) : ZMod (2 * k + 1)) * (s : ZMod (2 * k + 1))) ^ 2) := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hv
    set a : ZMod (2 * k + 1) :=
      (x : ZMod (2 * k + 1)) + ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (s : ZMod (2 * k + 1)) with ha
    refine Finset.mem_image.2 ⟨a.valMinAbs.natAbs, Finset.mem_range.2 ?_, ?_⟩
    · have := ZMod.natAbs_valMinAbs_le a
      omega
    · have hsq : ((a.valMinAbs.natAbs : ℕ) : ZMod (2 * k + 1)) ^ 2 = a ^ 2 := by
        have h1 : ((a.valMinAbs.natAbs : ℕ) : ℤ) ^ 2 = a.valMinAbs ^ 2 := by
          rw [Int.natCast_natAbs, sq_abs]
        have h3 := congrArg (fun z : ℤ => (z : ZMod (2 * k + 1))) h1
        simp only [Int.cast_pow, Int.cast_natCast, ZMod.coe_valMinAbs] at h3
        exact h3
      rw [hsq, ha]
      linear_combination (s : ZMod (2 * k + 1)) * (x : ZMod (2 * k + 1)) * h2
  calc (quadValues (2 * k + 1) s).card
      ≤ ((Finset.range (k + 1)).image _).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (k + 1)).card := Finset.card_image_le
    _ = k + 1 := Finset.card_range _
    _ = (2 * k + 1 + 1) / 2 := by omega

/-- The number of values for a product of pairwise coprime moduli. -/
lemma card_quadValues_prod_le {ι : Type*} [DecidableEq ι] (S : Finset ι) (q ρ : ι → ℕ) (s : ℤ)
    (hpos : ∀ i ∈ S, 0 < q i)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (q i) (q j))
    (hρ : ∀ i ∈ S, (quadValues (q i) s).card ≤ ρ i) :
    (quadValues (∏ i ∈ S, q i) s).card ≤ ∏ i ∈ S, ρ i := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Finset.card_image_le.trans (by simp)
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hposS : 0 < ∏ i ∈ S, q i :=
      Finset.prod_pos fun i hi => hpos i (Finset.mem_insert_of_mem hi)
    have hc : Nat.Coprime (q a) (∏ i ∈ S, q i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a S) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
    calc (quadValues (q a * ∏ i ∈ S, q i) s).card
        ≤ (quadValues (q a) s).card * (quadValues (∏ i ∈ S, q i) s).card :=
          card_quadValues_mul_le (hpos a (Finset.mem_insert_self a S)) hposS hc s
      _ ≤ ρ a * ∏ i ∈ S, ρ i :=
          Nat.mul_le_mul (hρ a (Finset.mem_insert_self a S))
            (ih (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
              (fun i hi j hj => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
              (fun i hi => hρ i (Finset.mem_insert_of_mem hi)))

/-! ### Counting integers in a block by residue -/

/-- A set of integers inside a block of `w * Q` consecutive integers, all of whose residues
modulo `Q` lie in `S`, has at most `w * |S|` elements. -/
lemma card_le_of_block {Q : ℕ} (hQ : 0 < Q) (S : Finset (ZMod Q)) (T : Finset ℕ) (a w : ℕ)
    (hT : ∀ z ∈ T, a ≤ z ∧ z < a + w * Q ∧ (z : ZMod Q) ∈ S) :
    T.card ≤ w * S.card := by
  have h : T.card ≤ ((Finset.range w) ×ˢ S).card := by
    apply Finset.card_le_card_of_injOn (fun z => ((z - a) / Q, (z : ZMod Q)))
    · intro z hz
      obtain ⟨h1, h2, h3⟩ := hT z hz
      refine Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, h3⟩
      rw [Nat.div_lt_iff_lt_mul hQ]
      omega
    · intro z hz z' hz' hzz'
      obtain ⟨h1, -, -⟩ := hT z hz
      obtain ⟨h1', -, -⟩ := hT z' hz'
      have hdiv : (z - a) / Q = (z' - a) / Q := (Prod.ext_iff.1 hzz').1
      have hcast : (z : ZMod Q) = (z' : ZMod Q) := (Prod.ext_iff.1 hzz').2
      have hmod : z ≡ z' [MOD Q] := (ZMod.natCast_eq_natCast_iff z z' Q).1 hcast
      have hmod' : a + (z - a) ≡ a + (z' - a) [MOD Q] := by
        rwa [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' h1']
      have hmod'' : (z - a) % Q = (z' - a) % Q := Nat.ModEq.add_left_cancel' a hmod'
      have e1 := Nat.div_add_mod (z - a) Q
      have e2 := Nat.div_add_mod (z' - a) Q
      rw [hdiv, hmod''] at e1
      have : z - a = z' - a := e1.symm.trans e2
      omega
  simpa [Finset.card_product] using h

/-! ### The quadratic configuration -/

/-- The quadratic configuration with `N` lines: line number `E` has slope `E` and intercept
`c * (N - 1 - E) + (E ^ 2 + c) % Q`. -/
def quadLines (Q N c : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N).image (fun E => (c * (N - 1 - E) + (E ^ 2 + c) % Q, E))

lemma injOn_quadLines (Q N c : ℕ) : Set.InjOn Prod.snd (quadLines Q N c : Set (ℕ × ℕ)) := by
  intro p hp p' hp' h
  obtain ⟨E, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
  obtain ⟨E', -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp')
  have : E = E' := h
  subst this
  rfl

lemma card_quadLines (Q N c : ℕ) : (quadLines Q N c).card = N := by
  unfold quadLines
  rw [Finset.card_image_of_injective _ (fun E E' h => (Prod.ext_iff.1 h).2), Finset.card_range]

/-- The residue modulo `Q` of the position of line `E` at time `t`. -/
lemma cast_val_quadLines {Q N c : ℕ} (hdvd : Q ∣ N) (t E : ℕ) (hE : E < N) :
    ((val t (c * (N - 1 - E) + (E ^ 2 + c) % Q, E) : ℕ) : ZMod Q) =
      (E : ZMod Q) ^ 2 + (((t : ℤ) - (c : ℤ) : ℤ) : ZMod Q) * (E : ZMod Q) := by
  have hu : ((N - 1 - E : ℕ) : ZMod Q) + (E : ZMod Q) + 1 = 0 := by
    have h1 : N - 1 - E + E + 1 = N := by omega
    have h2 : ((N - 1 - E + E + 1 : ℕ) : ZMod Q) = 0 := by
      rw [h1]
      exact (ZMod.natCast_eq_zero_iff N Q).2 hdvd
    push_cast at h2
    exact h2
  have hw : (((E ^ 2 + c) % Q : ℕ) : ZMod Q) = (E : ZMod Q) ^ 2 + (c : ZMod Q) := by
    rw [ZMod.natCast_mod]
    push_cast
    rfl
  simp only [val]
  push_cast
  rw [hw]
  linear_combination (c : ZMod Q) * hu

/-- The number of positions at time `t`. -/
lemma card_slice_quadLines_le {Q : ℕ} (hQ : 0 < Q) (lam c t : ℕ) :
    (slice (quadLines Q (lam * Q) c) t).card ≤
      ((t - c + (c - t)) * lam + 1) * (quadValues Q ((t : ℤ) - (c : ℤ))).card := by
  rcases Nat.eq_zero_or_pos lam with rfl | hlam
  · simp [slice, quadLines]
  obtain ⟨M, hM⟩ : ∃ M, lam * Q = M + 1 := ⟨lam * Q - 1, by
    have : 0 < lam * Q := Nat.mul_pos hlam hQ
    omega⟩
  rcases le_total c t with hct | htc
  · -- times after the centre
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hct
    have hd : c + d - c + (c - (c + d)) = d := by omega
    rw [hd]
    apply card_le_of_block hQ _ _ (c * M)
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 hp
    have hE' : E < lam * Q := Finset.mem_range.1 hE
    have hcast := cast_val_quadLines (Q := Q) (N := lam * Q) (c := c) (Dvd.intro_left lam rfl)
      (c + d) E hE'
    obtain ⟨u, hu⟩ : ∃ u, M = u + E := ⟨M - E, by omega⟩
    have hsub : lam * Q - 1 - E = u := by omega
    have hw : (E ^ 2 + c) % Q < Q := Nat.mod_lt _ hQ
    have hval : val (c + d) (c * (lam * Q - 1 - E) + (E ^ 2 + c) % Q, E) =
        c * M + (d * E + (E ^ 2 + c) % Q) := by
      simp only [val]
      rw [hsub, hu]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hval]
      exact Nat.le_add_right _ _
    · rw [hval]
      have h1 : d * E ≤ d * M := Nat.mul_le_mul_left d (by omega)
      have h2 : (d * lam + 1) * Q = d * (M + 1) + Q := by rw [← hM]; ring
      have h3 : d * (M + 1) = d * M + d := by ring
      omega
    · rw [hcast]
      have := natCast_mem_quadValues hQ (((c + d : ℕ) : ℤ) - (c : ℤ)) E
      simpa using this
  · -- times before the centre
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htc
    have hd : t - (t + d) + (t + d - t) = d := by omega
    rw [hd]
    apply card_le_of_block hQ _ _ (t * M)
    intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.1 hp
    have hE' : E < lam * Q := Finset.mem_range.1 hE
    have hcast := cast_val_quadLines (Q := Q) (N := lam * Q) (c := t + d) (Dvd.intro_left lam rfl)
      t E hE'
    obtain ⟨u, hu⟩ : ∃ u, M = u + E := ⟨M - E, by omega⟩
    have hsub : lam * Q - 1 - E = u := by omega
    have hw : (E ^ 2 + (t + d)) % Q < Q := Nat.mod_lt _ hQ
    have hval : val t ((t + d) * (lam * Q - 1 - E) + (E ^ 2 + (t + d)) % Q, E) =
        t * M + (d * u + (E ^ 2 + (t + d)) % Q) := by
      simp only [val]
      rw [hsub, hu]
      ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hval]
      exact Nat.le_add_right _ _
    · rw [hval]
      have h1 : d * u ≤ d * M := Nat.mul_le_mul_left d (by omega)
      have h2 : (d * lam + 1) * Q = d * (M + 1) + Q := by rw [← hM]; ring
      have h3 : d * (M + 1) = d * M + d := by ring
      omega
    · rw [hcast]
      have := natCast_mem_quadValues hQ ((t : ℤ) - ((t + d : ℕ) : ℤ)) E
      simpa using this

/-- **Quadratic configurations.**  Let `Q ≥ 1`, `lam ≥ 1`, `c` and `r` be natural numbers and
let `W` be the sum over the times `t = 1, …, r` of
`(|t - c| * lam + 1) * #{values of x ^ 2 + (t - c) * x modulo Q}`.
If `W < lam * Q` and `W < n`, then `r + 1 ≤ f n`. -/
theorem le_f_of_quadLines (Q lam c r n : ℕ) (hQ : 0 < Q)
    (h : ∑ t ∈ Finset.Icc 1 r,
      ((t - c + (c - t)) * lam + 1) * (quadValues Q ((t : ℤ) - (c : ℤ))).card < lam * Q)
    (hn : ∑ t ∈ Finset.Icc 1 r,
      ((t - c + (c - t)) * lam + 1) * (quadValues Q ((t : ℤ) - (c : ℤ))).card < n) :
    (r : ℝ) + 1 ≤ f n := by
  have hpts : points (quadLines Q (lam * Q) c) r ≤ ∑ t ∈ Finset.Icc 1 r,
      ((t - c + (c - t)) * lam + 1) * (quadValues Q ((t : ℤ) - (c : ℤ))).card :=
    Finset.sum_le_sum fun t _ => card_slice_quadLines_le hQ lam c t
  refine le_f_of_lines (quadLines Q (lam * Q) c) r n (injOn_quadLines _ _ _) ?_ ?_
  · rw [card_quadLines]
    exact lt_of_le_of_lt hpts h
  · exact lt_of_le_of_lt hpts hn

/-- The same with a bound `ρ` for the number of values that does not depend on the time, and a
bound `W` for the sum of the block lengths. -/
theorem le_f_of_quadLines_uniform (Q lam c r n ρ W : ℕ) (hQ : 0 < Q)
    (hρ : ∀ s : ℤ, (quadValues Q s).card ≤ ρ)
    (hW : ∑ t ∈ Finset.Icc 1 r, ((t - c + (c - t)) * lam + 1) ≤ W)
    (h : W * ρ < lam * Q) (hn : W * ρ < n) : (r : ℝ) + 1 ≤ f n := by
  have hle : ∑ t ∈ Finset.Icc 1 r,
      ((t - c + (c - t)) * lam + 1) * (quadValues Q ((t : ℤ) - (c : ℤ))).card ≤ W * ρ := by
    calc ∑ t ∈ Finset.Icc 1 r,
          ((t - c + (c - t)) * lam + 1) * (quadValues Q ((t : ℤ) - (c : ℤ))).card
        ≤ ∑ t ∈ Finset.Icc 1 r, ((t - c + (c - t)) * lam + 1) * ρ :=
          Finset.sum_le_sum fun t _ => Nat.mul_le_mul_left _ (hρ _)
      _ = (∑ t ∈ Finset.Icc 1 r, ((t - c + (c - t)) * lam + 1)) * ρ := by
          rw [Finset.sum_mul]
      _ ≤ W * ρ := Nat.mul_le_mul_right _ hW
  exact le_f_of_quadLines Q lam c r n hQ (lt_of_le_of_lt hle h) (lt_of_le_of_lt hle hn)

/-- **Quadratic configurations with a product of pairwise coprime moduli.**  If the moduli
`q i` (`i ∈ S`) are pairwise coprime and `x ^ 2 + s * x` takes at most `ρ i` values modulo
`q i`, then with `Q = ∏ q i`, `ρ = ∏ ρ i` and `W ≥ ∑_{t = 1}^{r} (|t - c| * lam + 1)`:
if `W * ρ < lam * Q` and `W * ρ < n`, then `r + 1 ≤ f n`. -/
theorem le_f_of_moduli {ι : Type*} [DecidableEq ι] (S : Finset ι) (q ρ : ι → ℕ)
    (lam c r n W : ℕ)
    (hpos : ∀ i ∈ S, 0 < q i)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (q i) (q j))
    (hρ : ∀ i ∈ S, ∀ s : ℤ, (quadValues (q i) s).card ≤ ρ i)
    (hW : ∑ t ∈ Finset.Icc 1 r, ((t - c + (c - t)) * lam + 1) ≤ W)
    (h : W * ∏ i ∈ S, ρ i < lam * ∏ i ∈ S, q i) (hn : W * ∏ i ∈ S, ρ i < n) :
    (r : ℝ) + 1 ≤ f n :=
  le_f_of_quadLines_uniform (∏ i ∈ S, q i) lam c r n (∏ i ∈ S, ρ i) W
    (Finset.prod_pos hpos)
    (fun s => card_quadValues_prod_le S q ρ s hpos hcop (fun i hi => hρ i hi s)) hW h hn

end Erdos709
