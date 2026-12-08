/-
Erdős Problem 488 (https://www.erdosproblems.com/488) for small sets.

The problem is OPEN and is not solved here.  This file continues `Basic.lean` and proves, with
no `sorry`:

* `Erdos488.sharp_of_dense` : the sharp inequality is trivial when at least half of `[1, n+1]`
  is covered, i.e. when `n + 1 ≤ 2 · |B ∩ [1,n]|`;
* `Erdos488.sharp_of_two_mem` : hence it holds whenever `2 ∈ A` (a case that was already known);
* `Erdos488.t2_ineq` : the "two-modulus lemma".  If `s(k)` counts the `j ≤ k` divisible by
  neither `r₁` nor `r₂`, then `s(K) · (q+1) ≤ 2 · K · s(q)` for all `K ≥ q ≥ 1`, with exactly
  one exception: `{r₁, r₂} = {2, 3}`, `q = 4`, `K = 7` (`Erdos488.t2_ineq_fails` shows that the
  exception is genuine, and `Erdos488.t1_ineq` is the special case of a single modulus);
* `Erdos488.sharp_pair`, `Erdos488.sharp_triple`, `Erdos488.sharp_of_card_le_three` : the sharp
  inequality holds for every set `A` with at most three elements;
* `Erdos488.exists_peelable_of_card_le_three` : in such a set some generator can always be
  "peeled", i.e. its private multiples satisfy the sharp inequality on their own
  (`Erdos488.priv_pair_ineq_fails` shows that not every generator can be: `12` in `{8, 9, 12}`
  with `n = 56`, `m = 84`);
* `Erdos488.sharp_of_card_filter_le_three` : more generally, the sharp inequality holds
  whenever at most three elements `a` of `A` satisfy `4a ≤ n`, and
  `Erdos488.sharp_of_card_sdiff_le_three` : whenever all but at most three generators are
  "good" in the sense of the general reduction theorem of `Basic.lean`;
* `Erdos488.erdos_488_of_card_le_three`, `Erdos488.erdos_488_of_card_filter_le_three`,
  `Erdos488.erdos_488_of_two_mem` : the same results in the form of the
  `google-deepmind/formal-conjectures` statement.

How the three-element case works.  Add the generators one at a time (`Sharp.insert_of_priv`).
When `x` is added to `{y, z}`, the multiple `k · x` is already covered exactly when
`y / gcd(y, x)` or `z / gcd(z, x)` divides `k`, so the number of new multiples is a
two-modulus count and the two-modulus lemma applies.  In the one exceptional configuration the
generator with modulus 2 is added last instead, and that generator cannot be exceptional too.
-/
import Formalisations.Erdos488.Basic
import Mathlib.Data.Nat.GCD.Basic

namespace Erdos488

open Finset

/-! ### The dense case -/

private theorem cnt_le (A : Finset ℕ) (x : ℕ) : cnt A x ≤ x := by
  unfold cnt
  calc ((Icc 1 x).filter (fun c => ∃ a ∈ A, a ∣ c)).card
      ≤ (Icc 1 x).card := card_filter_le _ _
    _ = x := by simp

/-- If at least half of the numbers up to `n + 1` are covered, the sharp inequality is
trivial, because at most `m` numbers up to `m` can be covered. -/
theorem sharp_of_dense {A : Finset ℕ} {n : ℕ} (m : ℕ) (h : n + 1 ≤ 2 * cnt A n) :
    Sharp A n m := by
  unfold Sharp
  calc cnt A m * (n + 1) ≤ m * (2 * cnt A n) := Nat.mul_le_mul (cnt_le A m) h
    _ = 2 * m * cnt A n := by ring

/-! ### Counting numbers that avoid two moduli -/

/-- `t2 r1 r2 k` is the number of `j` in `[1, k]` divisible by neither `r1` nor `r2`. -/
def t2 (r1 r2 k : ℕ) : ℕ :=
  ((Icc 1 k).filter (fun j => ¬ r1 ∣ j ∧ ¬ r2 ∣ j)).card

theorem t2_comm (r1 r2 k : ℕ) : t2 r1 r2 k = t2 r2 r1 k := by
  unfold t2
  congr 1
  apply filter_congr
  intro j _
  exact and_comm

theorem t2_le (r1 r2 k : ℕ) : t2 r1 r2 k ≤ k := by
  unfold t2
  calc ((Icc 1 k).filter (fun j => ¬ r1 ∣ j ∧ ¬ r2 ∣ j)).card
      ≤ (Icc 1 k).card := card_filter_le _ _
    _ = k := by simp

theorem t2_one_left (r2 k : ℕ) : t2 1 r2 k = 0 := by
  unfold t2
  rw [card_eq_zero, filter_eq_empty_iff]
  intro j _ h
  exact h.1 (one_dvd j)

theorem t2_one_right (r1 k : ℕ) : t2 r1 1 k = 0 := by
  rw [t2_comm, t2_one_left]

/-- The number of multiples of `d` in `[1, k]` is `k / d`. -/
private theorem card_multiples {d : ℕ} (hd : 0 < d) (k : ℕ) :
    ((Icc 1 k).filter (fun j => d ∣ j)).card = k / d := by
  have h := priv_eq_sift ∅ hd k
  rw [sift_empty] at h
  rw [← h]
  unfold priv
  congr 1
  apply filter_congr
  intro c _
  simp

/-- Inclusion–exclusion for two moduli. -/
theorem t2_formula {r1 r2 : ℕ} (h1 : 0 < r1) (h2 : 0 < r2) (k : ℕ) :
    t2 r1 r2 k + k / r1 + k / r2 = k + k / Nat.lcm r1 r2 := by
  have hL : 0 < Nat.lcm r1 r2 := Nat.lcm_pos h1 h2
  have e1 := card_multiples h1 k
  have e2 := card_multiples h2 k
  have eL := card_multiples hL k
  have hinter : (Icc 1 k).filter (fun j => r1 ∣ j) ∩ (Icc 1 k).filter (fun j => r2 ∣ j) =
      (Icc 1 k).filter (fun j => Nat.lcm r1 r2 ∣ j) := by
    rw [← filter_and]
    apply filter_congr
    intro j _
    exact Nat.lcm_dvd_iff.symm
  have hunion := card_union_add_card_inter ((Icc 1 k).filter (fun j => r1 ∣ j))
    ((Icc 1 k).filter (fun j => r2 ∣ j))
  rw [hinter, e1, e2, eL] at hunion
  have hcompl : ((Icc 1 k).filter (fun j => r1 ∣ j) ∪ (Icc 1 k).filter (fun j => r2 ∣ j)).card
      + t2 r1 r2 k = k := by
    have h := card_filter_add_card_filter_not (s := Icc 1 k) (fun j => r1 ∣ j ∨ r2 ∣ j)
    rw [filter_or, Nat.card_Icc, Nat.add_sub_cancel] at h
    have e : (Icc 1 k).filter (fun j => ¬ (r1 ∣ j ∨ r2 ∣ j)) =
        (Icc 1 k).filter (fun j => ¬ r1 ∣ j ∧ ¬ r2 ∣ j) := by
      apply filter_congr
      intro j _
      exact not_or
    rw [e] at h
    exact h
  omega

/-- Ignoring the second modulus gives an upper bound. -/
theorem t2_add_div_le {r1 : ℕ} (h1 : 0 < r1) (r2 k : ℕ) : t2 r1 r2 k + k / r1 ≤ k := by
  have h := card_filter_add_card_filter_not (s := Icc 1 k) (fun j => r1 ∣ j)
  rw [card_multiples h1, Nat.card_Icc, Nat.add_sub_cancel] at h
  have hsub : t2 r1 r2 k ≤ ((Icc 1 k).filter (fun j => ¬ r1 ∣ j)).card := by
    unfold t2
    apply card_le_card
    intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.1⟩
  omega

/-- The union bound gives a lower bound. -/
theorem le_t2_add {r1 r2 : ℕ} (h1 : 0 < r1) (h2 : 0 < r2) (k : ℕ) :
    k ≤ t2 r1 r2 k + k / r1 + k / r2 := by
  rw [t2_formula h1 h2 k]
  exact Nat.le_add_right _ _

theorem t2_of_dvd {r1 r2 : ℕ} (h : r1 ∣ r2) (k : ℕ) : t2 r1 r2 k = t2 r1 r1 k := by
  unfold t2
  congr 1
  apply filter_congr
  intro j _
  constructor
  · intro hj; exact ⟨hj.1, hj.1⟩
  · intro hj; exact ⟨hj.1, fun h' => hj.1 (h.trans h')⟩

theorem t2_self_add {r : ℕ} (hr : 0 < r) (k : ℕ) : t2 r r k + k / r = k := by
  have := t2_formula hr hr k
  rw [Nat.lcm_self] at this
  omega

/-! ### The two-modulus lemma -/

/-- The generic criterion: if `t2 r1 r2 q` is large enough compared with `q`, the inequality
holds for every `K > q`, using only that at least every `r1`-th number is removed. -/
theorem t2_ineq_of_gc {ρ r2 q K : ℕ} (hqK : q + 1 ≤ K)
    (hgc : ρ * (q + 2) ≤ 2 * (ρ + 1) * t2 (ρ + 1) r2 q) :
    t2 (ρ + 1) r2 K * (q + 1) ≤ 2 * K * t2 (ρ + 1) r2 q := by
  have hA : (ρ + 1) * t2 (ρ + 1) r2 K ≤ ρ * (K + 1) := by
    have h1 := t2_add_div_le (Nat.succ_pos ρ) r2 K
    have h2 := Nat.div_add_mod K (ρ + 1)
    have h3 := Nat.mod_lt K (Nat.succ_pos ρ)
    have h4 := Nat.mul_le_mul_left (ρ + 1) h1
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos ρ)
  have hpoly : (K + 1) * (q + 1) ≤ K * (q + 2) := by nlinarith
  calc (ρ + 1) * (t2 (ρ + 1) r2 K * (q + 1))
      = ((ρ + 1) * t2 (ρ + 1) r2 K) * (q + 1) := by ring
    _ ≤ (ρ * (K + 1)) * (q + 1) := Nat.mul_le_mul_right _ hA
    _ = ρ * ((K + 1) * (q + 1)) := by ring
    _ ≤ ρ * (K * (q + 2)) := Nat.mul_le_mul_left _ hpoly
    _ = K * (ρ * (q + 2)) := by ring
    _ ≤ K * (2 * (ρ + 1) * t2 (ρ + 1) r2 q) := Nat.mul_le_mul_left _ hgc
    _ = (ρ + 1) * (2 * K * t2 (ρ + 1) r2 q) := by ring

/-- How the hypothesis of the generic criterion is obtained from a union bound. -/
private theorem gc_hyp {ρ q s v1 v2 : ℕ} (hs : q ≤ s + v1 + v2) (hv1 : (ρ + 1) * v1 ≤ q)
    (hstar : 2 * ρ + 2 * (ρ + 1) * v2 ≤ ρ * q) : ρ * (q + 2) ≤ 2 * (ρ + 1) * s := by
  have h := Nat.mul_le_mul_left (2 * (ρ + 1)) hs
  nlinarith

/-- The pair `(2, 3)`, which contains the only exception. -/
theorem t2_ineq_two_three {q K : ℕ} (hq : 3 ≤ q) (hqK : q < K) (hex : ¬ (q = 4 ∧ K = 7)) :
    t2 2 3 K * (q + 1) ≤ 2 * K * t2 2 3 q := by
  have hFK := t2_formula (by norm_num : 0 < 2) (by norm_num : 0 < 3) K
  have hFq := t2_formula (by norm_num : 0 < 2) (by norm_num : 0 < 3) q
  have hL : Nat.lcm 2 3 = 6 := by decide
  rw [hL] at hFK hFq
  by_cases h5 : 5 ≤ q
  · have a : 3 * t2 2 3 K ≤ K + 2 := by omega
    have b : q ≤ 3 * t2 2 3 q + 1 := by omega
    obtain ⟨e, rfl⟩ : ∃ e, q = 5 + e := ⟨q - 5, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, K = 5 + e + 1 + d := ⟨K - (5 + e + 1), by omega⟩
    nlinarith [Nat.mul_le_mul_right (5 + e + 1) a,
      Nat.mul_le_mul_left (2 * (5 + e + 1 + d)) b, Nat.zero_le (e * e), Nat.zero_le (d * e)]
  · have hq' : q = 3 ∨ q = 4 := by omega
    rcases hq' with rfl | rfl
    · have e : t2 2 3 3 = 1 := by omega
      rw [e]
      omega
    · have e : t2 2 3 4 = 1 := by omega
      have hK7 : K ≠ 7 := fun h => hex ⟨rfl, h⟩
      have a : 3 * t2 2 3 K ≤ K + 2 := by omega
      rw [e]
      by_cases h10 : 10 ≤ K
      · omega
      · have hK10 : K < 10 := by omega
        interval_cases K <;> omega

/-- The pair `(2, 5)` for the few small `q` not covered by the generic criterion. -/
theorem t2_ineq_two_five {q K : ℕ} (hq5 : 5 ≤ q) (hq9 : q ≤ 9) (hqK : q < K) :
    t2 2 5 K * (q + 1) ≤ 2 * K * t2 2 5 q := by
  have hFK := t2_formula (by norm_num : 0 < 2) (by norm_num : 0 < 5) K
  have hFq := t2_formula (by norm_num : 0 < 2) (by norm_num : 0 < 5) q
  have hL : Nat.lcm 2 5 = 10 := by decide
  rw [hL] at hFK hFq
  interval_cases q
  · have e : t2 2 5 5 = 2 := by omega
    rw [e]
    omega
  · have e : t2 2 5 6 = 2 := by omega
    rw [e]
    omega
  · have e : t2 2 5 7 = 3 := by omega
    rw [e]
    omega
  · have e : t2 2 5 8 = 3 := by omega
    rw [e]
    omega
  · have e : t2 2 5 9 = 4 := by omega
    rw [e]
    omega

/-- The pair `(3, 4)` for the few small `q` not covered by the generic criterion. -/
theorem t2_ineq_three_four {q K : ℕ} (hq4 : 4 ≤ q) (hq7 : q ≤ 7) (hqK : q < K) :
    t2 3 4 K * (q + 1) ≤ 2 * K * t2 3 4 q := by
  have hFK := t2_formula (by norm_num : 0 < 3) (by norm_num : 0 < 4) K
  have hFq := t2_formula (by norm_num : 0 < 3) (by norm_num : 0 < 4) q
  have hL : Nat.lcm 3 4 = 12 := by decide
  rw [hL] at hFK hFq
  interval_cases q
  · have e : t2 3 4 4 = 2 := by omega
    rw [e]
    omega
  · have e : t2 3 4 5 = 3 := by omega
    rw [e]
    omega
  · have e : t2 3 4 6 = 3 := by omega
    rw [e]
    omega
  · have e : t2 3 4 7 = 4 := by omega
    rw [e]
    omega

/-- **The two-modulus lemma.**  Let `s(k)` be the number of `j ≤ k` divisible by neither `r1`
nor `r2` (both at least 2).  Then `s(K) · (q + 1) ≤ 2 · K · s(q)` for all `K ≥ q ≥ 1`, except
when `{r1, r2} = {2, 3}`, `q = 4` and `K = 7` (where `s(4) = 1` and `s(7) = 3`). -/
theorem t2_ineq {r1 r2 q K : ℕ} (h1 : 2 ≤ r1) (h2 : 2 ≤ r2) (hq : 1 ≤ q) (hqK : q ≤ K)
    (hex : ¬ (((r1 = 2 ∧ r2 = 3) ∨ (r1 = 3 ∧ r2 = 2)) ∧ q = 4 ∧ K = 7)) :
    t2 r1 r2 K * (q + 1) ≤ 2 * K * t2 r1 r2 q := by
  wlog hle : r1 ≤ r2 generalizing r1 r2
  · have h := this h2 h1 (by tauto) (by omega)
    rwa [t2_comm r2 r1 K, t2_comm r2 r1 q] at h
  rcases Nat.eq_or_lt_of_le hqK with rfl | hlt
  · -- `K = q`
    have : q + 1 ≤ 2 * q := by omega
    calc t2 r1 r2 q * (q + 1) ≤ t2 r1 r2 q * (2 * q) := Nat.mul_le_mul_left _ this
      _ = 2 * q * t2 r1 r2 q := by ring
  have hr1 : 0 < r1 := by omega
  have hr2 : 0 < r2 := by omega
  obtain ⟨ρ, rfl⟩ : ∃ ρ, r1 = ρ + 1 := ⟨r1 - 1, by omega⟩
  have hF := le_t2_add hr1 hr2 q
  have hv1 : (ρ + 1) * (q / (ρ + 1)) ≤ q := Nat.mul_div_le q (ρ + 1)
  have hv2 : r2 * (q / r2) ≤ q := Nat.mul_div_le q r2
  -- `q = 1`
  rcases Nat.eq_or_lt_of_le hq with rfl | hq2
  · have e1 : 1 / (ρ + 1) = 0 := Nat.div_eq_of_lt (by omega)
    have e2 : 1 / r2 = 0 := Nat.div_eq_of_lt (by omega)
    rw [e1, e2] at hF
    have hK := t2_le (ρ + 1) r2 K
    nlinarith
  -- the generic criterion, with a union bound `q ≤ s(q) + q / r1 + v2`
  have gen : ∀ v2 : ℕ, q ≤ t2 (ρ + 1) r2 q + q / (ρ + 1) + v2 →
      2 * ρ + 2 * (ρ + 1) * v2 ≤ ρ * q →
      t2 (ρ + 1) r2 K * (q + 1) ≤ 2 * K * t2 (ρ + 1) r2 q := fun v2 hs hstar =>
    t2_ineq_of_gc hlt (gc_hyp hs hv1 hstar)
  by_cases hv : q / r2 = 0
  · -- `q < r2`: the second modulus is not yet active
    apply gen 0
    · rw [hv] at hF
      exact hF
    · nlinarith
  have hqr2 : r2 ≤ q := by
    by_contra hcon
    exact hv (Nat.div_eq_of_lt (by omega))
  by_cases hdvd : (ρ + 1) ∣ r2
  · -- the second modulus is redundant
    apply gen 0
    · rw [t2_of_dvd hdvd]
      have := t2_self_add hr1 q
      omega
    · nlinarith
  have hne : ρ + 1 ≠ r2 := fun h => hdvd (h ▸ dvd_refl _)
  rcases (by omega : ρ = 1 ∨ ρ = 2 ∨ 3 ≤ ρ) with rfl | rfl | hρ
  · -- `r1 = 2`
    rcases (by omega : r2 = 3 ∨ r2 = 4 ∨ r2 = 5 ∨ r2 = 6 ∨ 7 ≤ r2) with rfl | rfl | rfl | rfl | h7
    · exact t2_ineq_two_three hqr2 hlt (fun h => hex ⟨Or.inl ⟨rfl, rfl⟩, h⟩)
    · exact absurd (by decide : (1 + 1) ∣ 4) hdvd
    · by_cases hq9 : q ≤ 9
      · exact t2_ineq_two_five hqr2 hq9 hlt
      · apply gen (q / 5) hF
        omega
    · exact absurd (by decide : (1 + 1) ∣ 6) hdvd
    · apply gen (q / r2) hF
      have : 7 * (q / r2) ≤ r2 * (q / r2) := Nat.mul_le_mul_right _ h7
      omega
  · -- `r1 = 3`
    rcases (by omega : r2 = 4 ∨ 5 ≤ r2) with rfl | h5
    · by_cases hq7 : q ≤ 7
      · exact t2_ineq_three_four hqr2 hq7 hlt
      · apply gen (q / 4) hF
        omega
    · apply gen (q / r2) hF
      have : 5 * (q / r2) ≤ r2 * (q / r2) := Nat.mul_le_mul_right _ h5
      omega
  · -- `r1 ≥ 4`, so `r2 ≥ 5`
    apply gen (q / r2) hF
    have h5 : 5 * (q / r2) ≤ q :=
      le_trans (Nat.mul_le_mul_right _ (by omega : 5 ≤ r2)) hv2
    have hq5 : 5 ≤ q := by omega
    nlinarith [Nat.mul_le_mul_left ρ hq5, Nat.mul_le_mul_right q hρ,
      Nat.mul_le_mul_left (ρ + 1) h5]

/-- **The single-modulus lemma.**  For `r ≥ 2` the number of `j ≤ k` not divisible by `r` is
`k - k / r`, and `(K - K / r) · (q + 1) ≤ 2 · K · (q - q / r)` for all `K ≥ q ≥ 1`, with no
exception. -/
theorem t1_ineq {r q K : ℕ} (hr : 2 ≤ r) (hq : 1 ≤ q) (hqK : q ≤ K) :
    (K - K / r) * (q + 1) ≤ 2 * K * (q - q / r) := by
  have h := t2_ineq hr hr hq hqK (by omega)
  have eK := t2_self_add (by omega : 0 < r) K
  have eq := t2_self_add (by omega : 0 < r) q
  rw [show t2 r r K = K - K / r by omega, show t2 r r q = q - q / r by omega] at h
  exact h

/-- The exception in the two-modulus lemma is genuine: for the moduli 2 and 3 one has
`s(4) = 1`, `s(7) = 3` and `3 · 5 = 15 > 14 = 2 · 7 · 1`. -/
theorem t2_ineq_fails : 2 * 7 * t2 2 3 4 < t2 2 3 7 * (4 + 1) := by
  have h7 := t2_formula (by norm_num : 0 < 2) (by norm_num : 0 < 3) 7
  have h4 := t2_formula (by norm_num : 0 < 2) (by norm_num : 0 < 3) 4
  have hL : Nat.lcm 2 3 = 6 := by decide
  rw [hL] at h7 h4
  omega

/-! ### Peeling one generator off a pair -/

/-- `y ∣ k * x` exactly when `y / gcd y x` divides `k`. -/
theorem dvd_mul_iff_div_gcd_dvd {y : ℕ} (hy : 0 < y) (x k : ℕ) :
    y ∣ k * x ↔ y / Nat.gcd y x ∣ k := by
  have hg : 0 < Nat.gcd y x := Nat.gcd_pos_of_pos_left x hy
  have hcop : Nat.Coprime (y / Nat.gcd y x) (x / Nat.gcd y x) :=
    Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨y', hy'⟩ := Nat.gcd_dvd_left y x
  obtain ⟨x', hx'⟩ := Nat.gcd_dvd_right y x
  have ey : y / Nat.gcd y x = y' := Nat.div_eq_of_eq_mul_right hg hy'
  have ex : x / Nat.gcd y x = x' := Nat.div_eq_of_eq_mul_right hg hx'
  rw [ey, ex] at hcop
  rw [ey]
  generalize Nat.gcd y x = g at hg hy' hx'
  subst hy' hx'
  rw [show k * (g * x') = g * (k * x') by ring, Nat.mul_dvd_mul_iff_left hg]
  exact hcop.dvd_mul_right

/-- The sifted count for a pair of other generators is a two-modulus count. -/
theorem sift_pair {y z : ℕ} (hy : 0 < y) (hz : 0 < z) (x K : ℕ) :
    sift {y, z} x K = t2 (y / Nat.gcd y x) (z / Nat.gcd z x) K := by
  unfold sift t2
  congr 1
  apply filter_congr
  intro k _
  rw [← dvd_mul_iff_div_gcd_dvd hy, ← dvd_mul_iff_div_gcd_dvd hz]
  simp

/-- The private multiples satisfy the sharp inequality as soon as the sifted counts satisfy
the termwise inequality. -/
theorem priv_ineq_of_sift (A : Finset ℕ) {M n m : ℕ} (hM : 0 < M)
    (h : sift A M (m / M) * (n / M + 1) ≤ 2 * (m / M) * sift A M (n / M)) :
    priv A M m * (n + 1) ≤ 2 * m * priv A M n := by
  rw [priv_eq_sift A hM, priv_eq_sift A hM]
  have h1 : n + 1 ≤ (n / M + 1) * M := by
    have := Nat.lt_mul_div_succ n hM
    rw [Nat.mul_comm] at this
    exact this
  have h2 : m / M * M ≤ m := Nat.div_mul_le_self m M
  calc sift A M (m / M) * (n + 1)
      ≤ sift A M (m / M) * ((n / M + 1) * M) := Nat.mul_le_mul_left _ h1
    _ = (sift A M (m / M) * (n / M + 1)) * M := by ring
    _ ≤ (2 * (m / M) * sift A M (n / M)) * M := Nat.mul_le_mul_right _ h
    _ = 2 * (m / M * M) * sift A M (n / M) := by ring
    _ ≤ 2 * m * sift A M (n / M) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)

/-- The only configuration in which the two-modulus lemma does not allow the generator `x` to
be peeled off the pair `{y, z}`: one of `y`, `z` first meets the multiples of `x` at `2x`, the
other at `3x`, and `n / x = 4`, `m / x = 7`. -/
def Exceptional (n m x y z : ℕ) : Prop :=
  ((y / Nat.gcd y x = 2 ∧ z / Nat.gcd z x = 3) ∨ (y / Nat.gcd y x = 3 ∧ z / Nat.gcd z x = 2)) ∧
    n / x = 4 ∧ m / x = 7

/-- A generator `x` can be peeled off a pair `{y, z}` unless the configuration is
exceptional. -/
theorem priv_pair_ineq {x y z n m : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hxn : x ≤ n)
    (hnm : n < m) (hex : ¬ Exceptional n m x y z) :
    priv {y, z} x m * (n + 1) ≤ 2 * m * priv {y, z} x n := by
  apply priv_ineq_of_sift _ hx
  rw [sift_pair hy hz, sift_pair hy hz]
  have hr1 : 1 ≤ y / Nat.gcd y x :=
    Nat.div_pos (Nat.gcd_le_left x hy) (Nat.gcd_pos_of_pos_left x hy)
  have hr2 : 1 ≤ z / Nat.gcd z x :=
    Nat.div_pos (Nat.gcd_le_left x hz) (Nat.gcd_pos_of_pos_left x hz)
  by_cases h1 : y / Nat.gcd y x = 1
  · rw [h1, t2_one_left, t2_one_left]
    simp
  by_cases h2 : z / Nat.gcd z x = 1
  · rw [h2, t2_one_right, t2_one_right]
    simp
  exact t2_ineq (by omega) (by omega) ((Nat.one_le_div_iff hx).mpr hxn)
    (Nat.div_le_div_right hnm.le) hex

/-- The exceptional configuration really occurs: for `A = {8, 9, 12}`, `n = 56`, `m = 84`
the generator `12` cannot be peeled off `{8, 9}`, because `12` has 1 private multiple up to 56
and 3 up to 84, and `3 · 57 = 171 > 168 = 2 · 84 · 1`.  (The set still satisfies the sharp
inequality, by `sharp_of_card_le_three` below: its proof peels `8` instead.) -/
theorem priv_pair_ineq_fails :
    2 * 84 * priv {8, 9} 12 56 < priv {8, 9} 12 84 * (56 + 1) := by
  rw [priv_eq_sift _ (by norm_num : 0 < 12), priv_eq_sift _ (by norm_num : 0 < 12),
    sift_pair (by norm_num) (by norm_num), sift_pair (by norm_num) (by norm_num)]
  have e1 : 8 / Nat.gcd 8 12 = 2 := by decide
  have e2 : 9 / Nat.gcd 9 12 = 3 := by decide
  have e3 : 56 / 12 = 4 := by norm_num
  have e4 : 84 / 12 = 7 := by norm_num
  rw [e1, e2, e3, e4]
  have h7 := t2_formula (by norm_num : 0 < 2) (by norm_num : 0 < 3) 7
  have h4 := t2_formula (by norm_num : 0 < 2) (by norm_num : 0 < 3) 4
  have hL : Nat.lcm 2 3 = 6 := by decide
  rw [hL] at h7 h4
  omega

/-! ### Sets with at most three elements -/

theorem sharp_singleton {a n m : ℕ} (ha : 0 < a) (han : a ≤ n) (hnm : n < m) :
    Sharp {a} n m := by
  apply sharp_of_lcm _ _ hnm
  · intro x hx y hy hne
    rw [mem_singleton] at hx hy
    exact absurd (hy.trans hx.symm) hne
  · intro h
    rw [mem_singleton] at h
    omega
  · intro x hx
    rw [mem_singleton] at hx
    omega

/-- The sharp inequality holds for every two-element set. -/
theorem sharp_pair {a b n m : ℕ} (ha : 0 < a) (hb : 0 < b) (han : a ≤ n) (hbn : b ≤ n)
    (hnm : n < m) : Sharp {a, b} n m := by
  have hS : Sharp {b} n m := sharp_singleton hb hbn hnm
  have hp : priv {b} a m * (n + 1) ≤ 2 * m * priv {b} a n := by
    have h := priv_pair_ineq (n := n) (m := m) ha hb hb han hnm (by
      rintro ⟨h | h, -⟩ <;> omega)
    rwa [pair_eq_singleton] at h
  exact Sharp.insert_of_priv hp hS

/-- If `a` is the partner of an exceptional generator `x` with `a / gcd a x = 2`, then `a`
itself is not exceptional: `a = 2g` and `x = 3g` cannot both have exactly four multiples up
to `n`. -/
theorem partner_contra {a x n : ℕ} (ha : 0 < a) (h2 : a / Nat.gcd a x = 2)
    (h23 : x / Nat.gcd x a = 2 ∨ x / Nat.gcd x a = 3) (hnx : n / x = 4) (hna : n / a = 4)
    (hne : a ≠ x) : False := by
  have e1 : a / Nat.gcd a x * Nat.gcd a x = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a x)
  rw [h2] at e1
  have e2 : x / Nat.gcd x a * Nat.gcd x a = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x a)
  rw [Nat.gcd_comm x a] at e2 h23
  have h4x : n / x * x ≤ n := Nat.div_mul_le_self n x
  have h5a : n < a * (n / a + 1) := Nat.lt_mul_div_succ n ha
  rw [hnx] at h4x
  rw [hna] at h5a
  rcases h23 with h | h <;> rw [h] at e2 <;> omega

/-- **In a three-element set some generator can be peeled off the other two.**  If `c` is
exceptional with respect to `{a, b}`, then the partner of `c` with modulus 2 is not
exceptional. -/
theorem peel_triple {a b c n m : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (han : a ≤ n) (hbn : b ≤ n) (hcn : c ≤ n) (hnm : n < m) (hac : a ≠ c) (hbc : b ≠ c) :
    priv {a, b} c m * (n + 1) ≤ 2 * m * priv {a, b} c n ∨
      priv {b, c} a m * (n + 1) ≤ 2 * m * priv {b, c} a n ∨
      priv {a, c} b m * (n + 1) ≤ 2 * m * priv {a, c} b n := by
  by_cases hex : Exceptional n m c a b
  · obtain ⟨hmod, hnc, -⟩ := hex
    rcases hmod with ⟨ha2, -⟩ | ⟨-, hb2⟩
    · -- `a` is the partner with modulus 2: peel `a` off `{b, c}`
      right; left
      apply priv_pair_ineq ha hb hc han hnm
      rintro ⟨hmod', hna, -⟩
      have h23 : c / Nat.gcd c a = 2 ∨ c / Nat.gcd c a = 3 := by
        rcases hmod' with ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inr h
        · exact Or.inl h
      exact partner_contra ha ha2 h23 hnc hna hac
    · -- `b` is the partner with modulus 2: peel `b` off `{a, c}`
      right; right
      apply priv_pair_ineq hb ha hc hbn hnm
      rintro ⟨hmod', hnb, -⟩
      have h23 : c / Nat.gcd c b = 2 ∨ c / Nat.gcd c b = 3 := by
        rcases hmod' with ⟨-, h⟩ | ⟨-, h⟩
        · exact Or.inr h
        · exact Or.inl h
      exact partner_contra hb hb2 h23 hnc hnb hbc
  · -- the generic case: peel `c` off `{a, b}`
    left
    exact priv_pair_ineq hc ha hb hcn hnm hex

/-- The sharp inequality holds for every three-element set. -/
theorem sharp_triple {a b c n m : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (han : a ≤ n) (hbn : b ≤ n) (hcn : c ≤ n) (hnm : n < m) (hac : a ≠ c) (hbc : b ≠ c) :
    Sharp {a, b, c} n m := by
  rcases peel_triple ha hb hc han hbn hcn hnm hac hbc with h | h | h
  · have h' := Sharp.insert_of_priv h (sharp_pair ha hb han hbn hnm)
    have e : insert c ({a, b} : Finset ℕ) = {a, b, c} := by
      ext x
      simp only [mem_insert, mem_singleton]
      tauto
    rwa [e] at h'
  · exact Sharp.insert_of_priv h (sharp_pair hb hc hbn hcn hnm)
  · have h' := Sharp.insert_of_priv h (sharp_pair ha hc han hcn hnm)
    rwa [insert_comm] at h'

/-- **The sharp inequality holds for every set with at most three elements.** -/
theorem sharp_of_card_le_three {A : Finset ℕ} {n m : ℕ} (hcard : A.card ≤ 3) (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (hnm : n < m) : Sharp A n m := by
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3) with h | h | h | h
  · rw [card_eq_zero] at h
    subst h
    exact sharp_empty n m
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    exact sharp_singleton (hpos a (by simp)) (hmax a (by simp)) hnm
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp h
    exact sharp_pair (hpos a (by simp)) (hpos b (by simp)) (hmax a (by simp))
      (hmax b (by simp)) hnm
  · obtain ⟨a, b, c, -, hac, hbc, rfl⟩ := card_eq_three.mp h
    exact sharp_triple (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hmax a (by simp)) (hmax b (by simp)) (hmax c (by simp)) hnm hac hbc

/-- **The sharp inequality holds whenever at most three elements `a` of `A` satisfy
`4a ≤ n`.**  (The other elements are removed by the reduction theorem.) -/
theorem sharp_of_card_filter_le_three {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (hnm : n < m)
    (hcard : (A.filter (fun a => 4 * a ≤ n)).card ≤ 3) : Sharp A n m := by
  apply sharp_of_sharp_filter h0 hmax hnm
  apply sharp_of_card_le_three hcard
  · intro h
    exact h0 (mem_filter.mp h).1
  · intro a ha
    exact hmax a (mem_filter.mp ha).1
  · exact hnm

/-- **The sharp inequality holds whenever all but at most three generators are good** in the
sense of the general reduction theorem `sharp_of_sharp_sdiff`: a generator `a` is good if
`n < 4a`, or if more than half of its multiples up to `n` are divisible by no other element
of `A`. -/
theorem sharp_of_card_sdiff_le_three {A T : Finset ℕ} {n m : ℕ} (hTA : T ⊆ A) (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (hnm : n < m)
    (hgood : ∀ a ∈ T, n < 4 * a ∨ n / a + 1 ≤ 2 * priv (A.erase a) a n)
    (hcard : (A \ T).card ≤ 3) : Sharp A n m := by
  apply sharp_of_sharp_sdiff hTA (fun h => h0 (hTA h)) (fun a ha => hmax a (hTA ha)) hnm hgood
  apply sharp_of_card_le_three hcard
  · intro h
    exact h0 (mem_sdiff.mp h).1
  · intro a ha
    exact hmax a (mem_sdiff.mp ha).1
  · exact hnm

/-! ### A peelable generator always exists in a set with at most three elements -/

private theorem erase_triple {a b c : ℕ} (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset ℕ).erase c = {a, b} := by
  ext x
  simp only [mem_erase, mem_insert, mem_singleton]
  constructor
  · rintro ⟨hx, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hx
  · rintro (h | h)
    · exact ⟨h ▸ hac, Or.inl h⟩
    · exact ⟨h ▸ hbc, Or.inr (Or.inl h)⟩

/-- **A peelable generator exists in every nonempty set with at most three elements**: some
`a ∈ A` is such that the multiples of `a` divisible by no other element of `A` satisfy the
sharp inequality on their own.  (For general `A` this is an open strengthening of the
problem; it implies the sharp inequality by induction on the size of `A`.) -/
theorem exists_peelable_of_card_le_three {A : Finset ℕ} {n m : ℕ} (hA : A.Nonempty)
    (hcard : A.card ≤ 3) (h0 : 0 ∉ A) (hmax : ∀ a ∈ A, a ≤ n) (hnm : n < m) :
    ∃ a ∈ A, priv (A.erase a) a m * (n + 1) ≤ 2 * m * priv (A.erase a) a n := by
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have hc0 : 0 < A.card := card_pos.mpr hA
  rcases (by omega : A.card = 1 ∨ A.card = 2 ∨ A.card = 3) with h | h | h
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    have ha0 : 0 < a := hpos a (by simp)
    refine ⟨a, mem_singleton_self a, ?_⟩
    rw [erase_singleton]
    apply priv_ineq_of_sift _ ha0
    rw [sift_empty, sift_empty]
    have hq : 1 ≤ n / a := (Nat.one_le_div_iff ha0).mpr (hmax a (by simp))
    calc m / a * (n / a + 1) ≤ m / a * (2 * (n / a)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (m / a) * (n / a) := by ring
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h
    refine ⟨a, by simp, ?_⟩
    rw [erase_insert (by simpa using hab)]
    have h := priv_pair_ineq (n := n) (m := m) (hpos a (by simp)) (hpos b (by simp))
      (hpos b (by simp)) (hmax a (by simp)) hnm (by
        rintro ⟨h | h, -⟩ <;> omega)
    rwa [pair_eq_singleton] at h
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp h
    rcases peel_triple (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hmax a (by simp)) (hmax b (by simp)) (hmax c (by simp)) hnm hac hbc with h | h | h
    · refine ⟨c, by simp, ?_⟩
      rw [erase_triple hac hbc]
      exact h
    · refine ⟨a, by simp, ?_⟩
      rw [erase_insert (by simp [hab, hac])]
      exact h
    · refine ⟨b, by simp, ?_⟩
      rw [insert_comm a b, erase_insert (by simp [Ne.symm hab, hbc])]
      exact h

/-! ### The case `2 ∈ A` -/

/-- The sharp inequality holds whenever `2 ∈ A`: either every element is even and `B` is the
set of even numbers, or some element is odd and then at least half of `[1, n+1]` is
covered. -/
theorem sharp_of_two_mem {A : Finset ℕ} {n m : ℕ} (h2 : 2 ∈ A) (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (hnm : n < m) : Sharp A n m := by
  by_cases hodd : ∃ a ∈ A, ¬ 2 ∣ a
  · obtain ⟨a, ha, hodd⟩ := hodd
    apply sharp_of_dense
    have hsub : insert a ((Icc 1 n).filter (fun j => 2 ∣ j)) ⊆
        (Icc 1 n).filter (fun c => ∃ a ∈ A, a ∣ c) := by
      intro c hc
      rw [mem_insert] at hc
      rcases hc with rfl | hc
      · rw [mem_filter, mem_Icc]
        exact ⟨⟨Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha)), hmax _ ha⟩, _, ha, dvd_refl _⟩
      · rw [mem_filter] at hc ⊢
        exact ⟨hc.1, 2, h2, hc.2⟩
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hodd]), card_multiples (by norm_num)] at hcard
    unfold cnt
    omega
  · have hall : ∀ a ∈ A, 2 ∣ a := fun a ha => by
      by_contra h
      exact hodd ⟨a, ha, h⟩
    have e : ∀ x, cnt A x = cnt {2} x := by
      intro x
      unfold cnt
      congr 1
      apply filter_congr
      intro c _
      constructor
      · rintro ⟨a, ha, hac⟩
        exact ⟨2, mem_singleton_self 2, (hall a ha).trans hac⟩
      · rintro ⟨a, ha, hac⟩
        rw [mem_singleton] at ha
        subst ha
        exact ⟨2, h2, hac⟩
    have h := sharp_singleton (by norm_num : 0 < 2) (hmax 2 h2) hnm
    unfold Sharp at h ⊢
    rw [e, e]
    exact h

/-! ### Statements in the form used by `google-deepmind/formal-conjectures` -/

/-- **Erdős Problem 488 holds for every set with at most three elements**, in the form of the
`formal-conjectures` statement. -/
theorem erdos_488_of_card_le_three : ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n → A.card ≤ 3 →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA h0 _ n m hnm hmax hcard
  have hmax' := le_of_max_le hmax
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have := lt_of_sharp ha ha0 (hmax' a ha) hnm (sharp_of_card_le_three hcard h0 hmax' hnm)
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

/-- **Erdős Problem 488 holds whenever at most three elements `a` of `A` satisfy `4a ≤ n`**,
in the form of the `formal-conjectures` statement.  This contains both
`erdos_488_of_card_le_three` and `erdos_488_of_lt_four_mul`. -/
theorem erdos_488_of_card_filter_le_three : ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n → (A.filter (fun a => 4 * a ≤ n)).card ≤ 3 →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA h0 _ n m hnm hmax hcard
  have hmax' := le_of_max_le hmax
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have := lt_of_sharp ha ha0 (hmax' a ha) hnm
    (sharp_of_card_filter_le_three h0 hmax' hnm hcard)
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

/-- **Erdős Problem 488 holds whenever `2 ∈ A`**, in the form of the `formal-conjectures`
statement.  (This case was already known; see the discussion thread of the problem.) -/
theorem erdos_488_of_two_mem : ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n → 2 ∈ A →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A _ h0 _ n m hnm hmax h2
  have hmax' := le_of_max_le hmax
  have := lt_of_sharp h2 (by norm_num) (hmax' 2 h2) hnm (sharp_of_two_mem h2 h0 hmax' hnm)
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

end Erdos488
