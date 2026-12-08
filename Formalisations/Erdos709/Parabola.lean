/-
Erdős Problem 709 (https://www.erdosproblems.com/709): a family of line configurations for
every number of time steps, and the lower bound `f n ≥ (3/2) ^ k`.

The problem is OPEN.  This file does not solve it.

The parabola configuration.  Fix `s` and `r` and put `D = 2 * s + r + 2`.  For `u < D` take the
line with slope `2 * (D - u)` and intercept `u ^ 2 + 2 * s * (D - u)`.  At time `t` its position
is `u ^ 2 + 2 * c * (D - u)` with `c = s + t`, and

  `u ^ 2 + 2 * c * (D - u) = (u - c) ^ 2 + c * (2 * D - c)`.

So the position only depends on the distance `|u - c|`, and for `1 ≤ t ≤ r` this distance is at
most `s + r`.  The `D = 2 * s + r + 2` lines therefore occupy at most `s + r + 1` positions at
each of the times `1, …, r` (`card_slice_parabola_le`): nearly two lines per position.

Taking powers (see `Tensor.lean`) gives, with no `sorry`:

* `le_f_of_parabola` : if `r * (s + r + 1) ^ k < (2 * s + r + 2) ^ k` then `f n ≥ r + 1` for
  every `n > r * (s + r + 1) ^ k`;
* `le_f_of_pow_lt` : if `r ≥ 1` and `r * 2 ^ k < 3 ^ k` then `f n ≥ r + 1` for every
  `n ≥ (3 * r) ^ k`;
* `pow_le_f` : **if `3 ^ (k ^ 2 + k) ≤ n * 2 ^ (k ^ 2)` then `f n ≥ (3/2) ^ k`.**

For example `f n ≥ 5` for every `n ≥ 4001` (`five_le_f_of_parabola`), `f n ≥ 11` for every
`n ≥ 44774561` (`eleven_le_f`) and `f n ≥ 21` for every `n ≥ 352468336641` (`twentyOne_le_f`).
-/
import Formalisations.Erdos709.Tensor

namespace Erdos709

open Finset

/-- The parabola configuration: `2 * s + r + 2` lines which occupy at most `s + r + 1` positions
at each of the times `1, …, r`. -/
def parabola (s r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (2 * s + r + 2)).image
    (fun u => (u ^ 2 + 2 * s * (2 * s + r + 2 - u), 2 * (2 * s + r + 2 - u)))

lemma injOn_parabola (s r : ℕ) : Set.InjOn Prod.snd (parabola s r : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  simp only [parabola, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_range]
    at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨u', hu', rfl⟩ := hy
  have h : u = u' := by
    simp only at hxy
    omega
  rw [h]

lemma card_parabola (s r : ℕ) : (parabola s r).card = 2 * s + r + 2 := by
  rw [parabola, Finset.card_image_of_injOn, Finset.card_range]
  intro u hu u' hu' h
  have hu1 : u < 2 * s + r + 2 := Finset.mem_range.mp (Finset.mem_coe.mp hu)
  have hu2 : u' < 2 * s + r + 2 := Finset.mem_range.mp (Finset.mem_coe.mp hu')
  have h2 := congrArg Prod.snd h
  simp only at h2
  omega

/-- The position of a line of the parabola configuration at a time `1 ≤ t ≤ r` is
`d ^ 2 + (a constant depending only on t)` for some `d ≤ s + r`. -/
lemma val_parabola (s r t u : ℕ) (ht : 1 ≤ t) (htr : t ≤ r) (hu : u < 2 * s + r + 2) :
    ∃ d, d < s + r + 1 ∧
      val t (u ^ 2 + 2 * s * (2 * s + r + 2 - u), 2 * (2 * s + r + 2 - u))
        = d ^ 2 + (s + t) * (s + t + 2 * (s + r + 2 - t)) := by
  obtain ⟨w, rfl⟩ : ∃ w, r = t + w := ⟨r - t, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, u + v = 2 * s + (t + w) + 2 := ⟨2 * s + (t + w) + 2 - u, by omega⟩
  have hv' : 2 * s + (t + w) + 2 - u = v := by omega
  have he : s + (t + w) + 2 - t = s + w + 2 := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = s + t := ⟨_, rfl⟩
  have h0 : u ^ 2 + 2 * s * v + t * (2 * v) = u ^ 2 + 2 * c * v := by rw [hc]; ring
  rw [hv', he]
  simp only [val]
  rw [h0, ← hc]
  rcases le_or_gt c u with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨d, by omega, ?_⟩
    have hvd : s + w + 2 = d + v := by omega
    rw [hvd]; ring
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
    refine ⟨d + 1, by omega, ?_⟩
    have hv2 : v = d + 1 + (s + w + 2) := by omega
    rw [hv2, hd]; ring

lemma card_slice_parabola_le (s r t : ℕ) (ht : t ∈ Finset.Icc 1 r) :
    (slice (parabola s r) t).card ≤ s + r + 1 := by
  have hsub : slice (parabola s r) t ⊆ (Finset.range (s + r + 1)).image
      (fun d => d ^ 2 + (s + t) * (s + t + 2 * (s + r + 2 - t))) := by
    intro x hx
    simp only [slice, parabola, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hx
    obtain ⟨d, hd, hval⟩ :=
      val_parabola s r t u (Finset.mem_Icc.mp ht).1 (Finset.mem_Icc.mp ht).2 hu
    exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, hval.symm⟩
  calc (slice (parabola s r) t).card
      ≤ ((Finset.range (s + r + 1)).image
          (fun d => d ^ 2 + (s + t) * (s + t + 2 * (s + r + 2 - t)))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (s + r + 1)).card := Finset.card_image_le
    _ = s + r + 1 := Finset.card_range _

/-- **The parabola family.**  If `r * (s + r + 1) ^ k < (2 * s + r + 2) ^ k`, then
`f n ≥ r + 1` for every `n > r * (s + r + 1) ^ k`. -/
theorem le_f_of_parabola (s r k n : ℕ)
    (h : r * (s + r + 1) ^ k < (2 * s + r + 2) ^ k) (hn : r * (s + r + 1) ^ k < n) :
    (r : ℝ) + 1 ≤ f n :=
  le_f_of_uniform (parabola s r) r (s + r + 1) k n (injOn_parabola s r)
    (fun t ht => card_slice_parabola_le s r t ht) (by rwa [card_parabola]) hn

/-- For instance, `f n ≥ 5` for every `n ≥ 4001`.  (`Small.lean` does much better for this
particular value, with configurations found by computer search.) -/
theorem five_le_f_of_parabola {n : ℕ} (hn : 4001 ≤ n) : 5 ≤ f n := by
  have h := le_f_of_parabola 5 4 3 n (by norm_num) (by norm_num; omega)
  norm_num at h ⊢
  exact h

/-- `f n ≥ 11` for every `n ≥ 44774561`. -/
theorem eleven_le_f {n : ℕ} (hn : 44774561 ≤ n) : 11 ≤ f n := by
  have h := le_f_of_parabola 35 10 4 n (by norm_num) (by norm_num; omega)
  norm_num at h ⊢
  exact h

/-- `f n ≥ 21` for every `n ≥ 352468336641`. -/
theorem twentyOne_le_f {n : ℕ} (hn : 352468336641 ≤ n) : 21 ≤ f n := by
  have h := le_f_of_parabola 91 20 5 n (by norm_num) (by norm_num; omega)
  norm_num at h ⊢
  exact h

/-- The case `s = r - 1`: if `r ≥ 1` and `r * 2 ^ k < 3 ^ k`, then `f n ≥ r + 1` for every
`n ≥ (3 * r) ^ k`. -/
theorem le_f_of_pow_lt (r k n : ℕ) (hr : 1 ≤ r) (h : r * 2 ^ k < 3 ^ k)
    (hn : (3 * r) ^ k ≤ n) : (r : ℝ) + 1 ≤ f n := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have e1 : s + (s + 1) + 1 = 2 * (s + 1) := by ring
  have e2 : 2 * s + (s + 1) + 2 = 3 * (s + 1) := by ring
  have h1 : (s + 1) * (s + (s + 1) + 1) ^ k < (2 * s + (s + 1) + 2) ^ k := by
    rw [e1, e2, mul_pow, mul_pow]
    calc (s + 1) * (2 ^ k * (s + 1) ^ k) = ((s + 1) * 2 ^ k) * (s + 1) ^ k := by ring
      _ < 3 ^ k * (s + 1) ^ k := Nat.mul_lt_mul_of_pos_right h (by positivity)
  refine le_f_of_parabola s (s + 1) k n h1 (lt_of_lt_of_le ?_ hn)
  rw [← e2]
  exact h1

/-- **`f n ≥ (3/2) ^ k` as soon as `n ≥ 3 ^ (k ^ 2 + k) / 2 ^ (k ^ 2)`.** -/
theorem pow_le_f (k n : ℕ) (h : 3 ^ (k ^ 2 + k) ≤ n * 2 ^ (k ^ 2)) :
    ((3 : ℝ) / 2) ^ k ≤ f n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hn : 1 ≤ n := by simpa using h
    simpa using one_le_f hn
  have h2pos : 0 < 2 ^ k := by positivity
  have h23 : 2 ^ k < 3 ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
  obtain ⟨r, hr⟩ : ∃ r, r = (3 ^ k - 1) / 2 ^ k := ⟨_, rfl⟩
  have hr1 : 1 ≤ r := by
    rw [hr]
    exact Nat.div_pos (by omega) h2pos
  have hr2 : r * 2 ^ k < 3 ^ k := by
    have := Nat.div_mul_le_self (3 ^ k - 1) (2 ^ k)
    rw [← hr] at this
    omega
  have hr3 : 3 ^ k ≤ (r + 1) * 2 ^ k := by
    have := Nat.lt_mul_div_succ (3 ^ k - 1) h2pos
    rw [← hr] at this
    have e : 2 ^ k * (r + 1) = (r + 1) * 2 ^ k := Nat.mul_comm _ _
    omega
  have hn : (3 * r) ^ k ≤ n := by
    have e1 : (3 * r) ^ k * 2 ^ (k ^ 2) = 3 ^ k * (r * 2 ^ k) ^ k := by
      rw [mul_pow, mul_pow, ← pow_mul, sq]; ring
    have e2 : 3 ^ k * (3 ^ k) ^ k = 3 ^ (k ^ 2 + k) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have h3 : (r * 2 ^ k) ^ k ≤ (3 ^ k) ^ k := Nat.pow_le_pow_left hr2.le k
    have h4 : (3 * r) ^ k * 2 ^ (k ^ 2) ≤ n * 2 ^ (k ^ 2) := by
      rw [e1]
      exact (Nat.mul_le_mul_left _ h3).trans (e2 ▸ h)
    exact Nat.le_of_mul_le_mul_right h4 (by positivity)
  have hmain := le_f_of_pow_lt r k n hr1 hr2 hn
  refine le_trans ?_ hmain
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast hr3

end Erdos709
