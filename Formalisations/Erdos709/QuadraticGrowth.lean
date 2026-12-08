/-
Erdős Problem 709: the growth of `f`, from the quadratic configurations of `Quadratic.lean`.

The problem is OPEN.  This file does not solve it.

Take for the modulus `Q` the product of all odd primes up to `x`.  The polynomial
`y ^ 2 + s * y` takes at most `(p + 1) / 2 ≤ (2 / 3) * p` values modulo each odd prime `p`, so
at most `(2 / 3) ^ m * Q` values modulo `Q`, where `m` is the number of odd primes up to `x`.
The quadratic configuration with `r` time steps then has `Q` lines and at most
`(r + 1) ^ 2 * (2 / 3) ^ m * Q` positions, and `Q ≤ 4 ^ x`.  A Chebyshev-type lower bound for
the number of primes, `4 ^ k ≤ (2 * k) ^ (m + 2)` for `x = 2 * k`, proved here from the central
binomial coefficient, shows that `m` is about `x / log x`.  The outcome:

* `le_f_of_oddPrimes` : if `(r + 1) ^ 2 * 2 ^ m < 3 ^ m` and `n ≥ primorial x` (the product of
  the primes up to `x`), then `r + 1 ≤ f n`;
* `two_pow_sub_one_le_f` : if `4 * e ≤ m` and `n ≥ primorial x`, then `2 ^ e - 1 ≤ f n`;
* `two_pow_sub_one_le_f_of_log` : an explicit form without primes: if
  `(4 * e + 5) * (log₂ (2 * k) + 1) ≤ 2 * k` and `n ≥ 16 ^ k`, then `2 ^ e - 1 ≤ f n`;
* `exp_log_div_log_log_le` : **`f n ≥ exp (log n / (128 * log (log n)))`, that is
  `f n ≥ n ^ (1 / (128 * log log n))`, for every `n ≥ 16 ^ 128`**;
* `exp_log_div_log_log_isBigO_f` : the same as an asymptotic statement.

The constant `1 / 128` is not optimised.  On paper the same construction gives
`f n ≥ n ^ ((c - ε) / log log n)` with `c = (log 2) / 2` for every `ε > 0` and all large `n`.

Credit: the configuration is due to Green and Ruzsa, who use it to show that some set of
`N ^ (1 - c / log log k)` integers contains an arithmetic progression of length `k` with each
common difference `1, …, N`.  A lower bound for `f` of this strength, with the constant
`(log 2) / 2 - o(1)`, follows from a theorem of Chen and Korsky (arXiv:2607.26450, 2026) about
distinct multiples of the primes up to `n`, proved with the same configuration.  See
`Quadratic.lean` and the README.  What is added here is the formal proof.
-/
import Formalisations.Erdos709.Quadratic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Primorial

namespace Erdos709

open Finset Filter Asymptotics

/-! ### The odd primes up to `x` -/

/-- The odd primes up to `x`. -/
def oddPrimes (x : ℕ) : Finset ℕ := (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≠ 2)

lemma prime_of_mem_oddPrimes {x p : ℕ} (hp : p ∈ oddPrimes x) : p.Prime :=
  (Finset.mem_filter.1 hp).2.1

lemma ne_two_of_mem_oddPrimes {x p : ℕ} (hp : p ∈ oddPrimes x) : p ≠ 2 :=
  (Finset.mem_filter.1 hp).2.2

lemma three_le_of_mem_oddPrimes {x p : ℕ} (hp : p ∈ oddPrimes x) : 3 ≤ p := by
  have h2 := (prime_of_mem_oddPrimes hp).two_le
  have h3 := ne_two_of_mem_oddPrimes hp
  omega

lemma odd_of_mem_oddPrimes {x p : ℕ} (hp : p ∈ oddPrimes x) : Odd p :=
  (prime_of_mem_oddPrimes hp).odd_of_ne_two (ne_two_of_mem_oddPrimes hp)

lemma prod_oddPrimes_le_primorial (x : ℕ) : ∏ p ∈ oddPrimes x, p ≤ primorial x := by
  apply Nat.le_of_dvd (primorial_pos x)
  unfold primorial
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  rw [oddPrimes, Finset.mem_filter] at hp
  exact Finset.mem_filter.2 ⟨hp.1, hp.2.1⟩

/-- `3 ^ m * ∏ (p + 1) / 2 ≤ 2 ^ m * ∏ p` over the odd primes up to `x`. -/
lemma three_pow_mul_prod_le (x : ℕ) :
    3 ^ (oddPrimes x).card * ∏ p ∈ oddPrimes x, ((p + 1) / 2) ≤
      2 ^ (oddPrimes x).card * ∏ p ∈ oddPrimes x, p := by
  rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hp
  have h3 := three_le_of_mem_oddPrimes hp
  omega

/-- **Quadratic configuration modulo the product of the odd primes up to `x`.** -/
theorem le_f_of_oddPrimes (x r n : ℕ)
    (h : (r + 1) ^ 2 * 2 ^ (oddPrimes x).card < 3 ^ (oddPrimes x).card)
    (hn : primorial x ≤ n) : (r : ℝ) + 1 ≤ f n := by
  have hW : ∑ t ∈ Finset.Icc 1 r, ((t - 0 + (0 - t)) * 1 + 1) ≤ (r + 1) ^ 2 := by
    calc ∑ t ∈ Finset.Icc 1 r, ((t - 0 + (0 - t)) * 1 + 1)
        ≤ ∑ _t ∈ Finset.Icc 1 r, (r + 1) := by
          apply Finset.sum_le_sum
          intro t ht
          have := (Finset.mem_Icc.1 ht).2
          omega
      _ = r * (r + 1) := by simp
      _ ≤ (r + 1) ^ 2 := by nlinarith
  have hQpos : 0 < ∏ p ∈ oddPrimes x, p :=
    Finset.prod_pos fun p hp => (prime_of_mem_oddPrimes hp).pos
  have hlt : (r + 1) ^ 2 * ∏ p ∈ oddPrimes x, ((p + 1) / 2) < ∏ p ∈ oddPrimes x, p := by
    have h1 : (r + 1) ^ 2 * (∏ p ∈ oddPrimes x, ((p + 1) / 2)) * 3 ^ (oddPrimes x).card <
        (∏ p ∈ oddPrimes x, p) * 3 ^ (oddPrimes x).card := by
      calc (r + 1) ^ 2 * (∏ p ∈ oddPrimes x, ((p + 1) / 2)) * 3 ^ (oddPrimes x).card
          = (r + 1) ^ 2 * (3 ^ (oddPrimes x).card * ∏ p ∈ oddPrimes x, ((p + 1) / 2)) := by
            ring
        _ ≤ (r + 1) ^ 2 * (2 ^ (oddPrimes x).card * ∏ p ∈ oddPrimes x, p) :=
            Nat.mul_le_mul_left _ (three_pow_mul_prod_le x)
        _ = ((r + 1) ^ 2 * 2 ^ (oddPrimes x).card) * ∏ p ∈ oddPrimes x, p := by ring
        _ < 3 ^ (oddPrimes x).card * ∏ p ∈ oddPrimes x, p :=
            Nat.mul_lt_mul_of_pos_right h hQpos
        _ = (∏ p ∈ oddPrimes x, p) * 3 ^ (oddPrimes x).card := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  refine le_f_of_moduli (oddPrimes x) (fun p => p) (fun p => (p + 1) / 2) 1 0 r n
    ((r + 1) ^ 2) (fun p hp => (prime_of_mem_oddPrimes hp).pos) ?_ ?_ hW ?_ ?_
  · intro p hp q hq hpq
    exact (Nat.coprime_primes (prime_of_mem_oddPrimes hp) (prime_of_mem_oddPrimes hq)).2 hpq
  · intro p hp s
    exact card_quadValues_le_of_odd (odd_of_mem_oddPrimes hp) s
  · rw [one_mul]
    exact hlt
  · exact lt_of_lt_of_le hlt ((prod_oddPrimes_le_primorial x).trans hn)

/-- If there are at least `4 * e` odd primes up to `x` and `n ≥ primorial x`, then `f n ≥ 2 ^ e - 1`. -/
theorem two_pow_sub_one_le_f (x e n : ℕ) (he : 4 * e ≤ (oddPrimes x).card) (hn : primorial x ≤ n) :
    (2 : ℝ) ^ e - 1 ≤ f n := by
  rcases Nat.eq_zero_or_pos e with rfl | hepos
  · have h1 : (1 : ℝ) ≤ f n := one_le_f ((primorial_pos x).trans_le hn)
    norm_num
    linarith
  · have h2 : 2 ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) hepos
    obtain ⟨r, hr⟩ : ∃ r, 2 ^ e = r + 2 := ⟨2 ^ e - 2, by omega⟩
    have key : (r + 1) ^ 2 * 2 ^ (oddPrimes x).card < 3 ^ (oddPrimes x).card := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le he
      have h4 : 4 ^ e * 2 ^ (oddPrimes x).card ≤ 3 ^ (oddPrimes x).card := by
        rw [hd, pow_add, pow_add, pow_mul, pow_mul]
        have a1 : 4 ^ e * (2 ^ 4) ^ e ≤ (3 ^ 4) ^ e := by
          rw [← mul_pow]
          exact Nat.pow_le_pow_left (by norm_num) e
        have a2 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
        calc 4 ^ e * ((2 ^ 4) ^ e * 2 ^ d) = (4 ^ e * (2 ^ 4) ^ e) * 2 ^ d := by ring
          _ ≤ (3 ^ 4) ^ e * 3 ^ d := Nat.mul_le_mul a1 a2
      have h5 : (r + 1) ^ 2 < 4 ^ e := by
        have h6 : (4 : ℕ) ^ e = (2 ^ e) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [h6, hr]
        nlinarith
      calc (r + 1) ^ 2 * 2 ^ (oddPrimes x).card
          < 4 ^ e * 2 ^ (oddPrimes x).card := Nat.mul_lt_mul_of_pos_right h5 (by positivity)
        _ ≤ 3 ^ (oddPrimes x).card := h4
    have h7 := le_f_of_oddPrimes x r n key hn
    have hcast : (2 : ℝ) ^ e = (r : ℝ) + 2 := by exact_mod_cast hr
    linarith

/-! ### A Chebyshev-type bound for the number of primes -/

/-- With `m` the number of odd primes up to `2 * k`: `4 ^ k ≤ (2 * k) ^ (m + 2)`.  This is
Chebyshev's argument: the central binomial coefficient `(2k choose k)` is at least
`4 ^ k / (2 * k)`, and each prime power dividing it is at most `2 * k`. -/
theorem four_pow_le_pow_card_oddPrimes (k : ℕ) (hk : 0 < k) :
    4 ^ k ≤ (2 * k) ^ ((oddPrimes (2 * k)).card + 2) := by
  have h1 : 4 ^ k ≤ 2 * k * k.centralBinom := Nat.four_pow_le_two_mul_self_mul_centralBinom k hk
  have h2 : k.centralBinom ≤
      (2 * k) ^ ((Finset.range (2 * k + 1)).filter Nat.Prime).card := by
    have hprod : ∏ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime,
        p ^ k.centralBinom.factorization p = k.centralBinom := by
      rw [Finset.prod_filter_of_ne]
      · exact Nat.prod_pow_factorization_centralBinom k
      · intro p _ hp
        by_contra hnp
        exact hp (by rw [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero])
    calc k.centralBinom
        = ∏ p ∈ (Finset.range (2 * k + 1)).filter Nat.Prime,
            p ^ k.centralBinom.factorization p := hprod.symm
      _ ≤ (2 * k) ^ ((Finset.range (2 * k + 1)).filter Nat.Prime).card := by
          apply Finset.prod_le_pow_card
          intro p _
          rw [Nat.centralBinom_eq_two_mul_choose]
          exact Nat.pow_factorization_choose_le (by omega)
  have h3 : ((Finset.range (2 * k + 1)).filter Nat.Prime).card ≤
      (oddPrimes (2 * k)).card + 1 := by
    have hsub : (Finset.range (2 * k + 1)).filter Nat.Prime ⊆ insert 2 (oddPrimes (2 * k)) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      by_cases h : p = 2
      · rw [h]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hp.1, hp.2, h⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  calc 4 ^ k ≤ 2 * k * k.centralBinom := h1
    _ ≤ 2 * k * (2 * k) ^ ((Finset.range (2 * k + 1)).filter Nat.Prime).card :=
        Nat.mul_le_mul_left _ h2
    _ ≤ 2 * k * (2 * k) ^ ((oddPrimes (2 * k)).card + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h3)
    _ = (2 * k) ^ ((oddPrimes (2 * k)).card + 2) := by ring

/-- **An explicit form without primes.**  If `(4 * e + 5) * (log₂ (2 * k) + 1) ≤ 2 * k` and
`n ≥ 16 ^ k`, then `f n ≥ 2 ^ e - 1`. -/
theorem two_pow_sub_one_le_f_of_log (k e n : ℕ) (hk : 0 < k)
    (he : (4 * e + 5) * (Nat.log 2 (2 * k) + 1) ≤ 2 * k) (hn : 16 ^ k ≤ n) :
    (2 : ℝ) ^ e - 1 ≤ f n := by
  have hlt : 2 * k < 2 ^ (Nat.log 2 (2 * k) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h1 : 4 ^ k ≤ (2 * k) ^ ((oddPrimes (2 * k)).card + 2) :=
    four_pow_le_pow_card_oddPrimes k hk
  have h2 : 2 ^ (2 * k) <
      2 ^ ((Nat.log 2 (2 * k) + 1) * ((oddPrimes (2 * k)).card + 2)) := by
    calc 2 ^ (2 * k) = 4 ^ k := by rw [pow_mul]; norm_num
      _ ≤ (2 * k) ^ ((oddPrimes (2 * k)).card + 2) := h1
      _ < (2 ^ (Nat.log 2 (2 * k) + 1)) ^ ((oddPrimes (2 * k)).card + 2) :=
          Nat.pow_lt_pow_left hlt (by omega)
      _ = 2 ^ ((Nat.log 2 (2 * k) + 1) * ((oddPrimes (2 * k)).card + 2)) := by rw [← pow_mul]
  have h3 : 2 * k < (Nat.log 2 (2 * k) + 1) * ((oddPrimes (2 * k)).card + 2) :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
  have h4 : 4 * e ≤ (oddPrimes (2 * k)).card := by
    have h5 : (4 * e + 5) * (Nat.log 2 (2 * k) + 1) <
        ((oddPrimes (2 * k)).card + 2) * (Nat.log 2 (2 * k) + 1) := by
      calc (4 * e + 5) * (Nat.log 2 (2 * k) + 1) ≤ 2 * k := he
        _ < (Nat.log 2 (2 * k) + 1) * ((oddPrimes (2 * k)).card + 2) := h3
        _ = ((oddPrimes (2 * k)).card + 2) * (Nat.log 2 (2 * k) + 1) := by ring
    have h6 : 4 * e + 5 < (oddPrimes (2 * k)).card + 2 := Nat.lt_of_mul_lt_mul_right h5
    omega
  apply two_pow_sub_one_le_f (2 * k) e n h4
  calc primorial (2 * k) ≤ 4 ^ (2 * k) := primorial_le_four_pow _
    _ = 16 ^ k := by rw [pow_mul]; norm_num
    _ ≤ n := hn

/-! ### The growth of `f` -/

private lemma twentySix_mul_le_two_pow (j : ℕ) (hj : 8 ≤ j) : 26 * (j + 1) ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h1 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    omega

/-- **`f n ≥ exp (log n / (128 * log (log n)))` for every `n ≥ 16 ^ 128`.**  In other words
`f n ≥ n ^ (1 / (128 * log log n))`. -/
theorem exp_log_div_log_log_le (n : ℕ) (hn : 16 ^ 128 ≤ n) :
    Real.exp (Real.log n / (128 * Real.log (Real.log n))) ≤ f n := by
  -- the parameters
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = Nat.log 16 n := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = Nat.log 2 (2 * k) := ⟨_, rfl⟩
  have hn0 : n ≠ 0 := by
    have : 0 < 16 ^ 128 := by positivity
    omega
  have hk128 : 128 ≤ k := hk ▸ Nat.le_log_of_pow_le (by norm_num) hn
  have hk1 : 16 ^ k ≤ n := hk ▸ Nat.pow_log_le_self 16 hn0
  have hk2 : n < 16 ^ (k + 1) := hk ▸ Nat.lt_pow_succ_log_self (by norm_num) n
  have hj8 : 8 ≤ j := hj ▸ Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hj1 : 2 ^ j ≤ 2 * k := hj ▸ Nat.pow_log_le_self 2 (by omega)
  -- `13 * (j + 1) ≤ k`
  have hkj : 13 * (j + 1) ≤ k := by
    have := twentySix_mul_le_two_pow j hj8
    omega
  -- the exponent `e = e' + 1`
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 * k / (j + 1) := ⟨_, rfl⟩
  have hq1 : q * (j + 1) ≤ 2 * k := hq ▸ Nat.div_mul_le_self _ _
  have hq2 : 2 * k < (q + 1) * (j + 1) := by
    have := Nat.lt_mul_div_succ (2 * k) (show 0 < j + 1 by omega)
    rw [← hq] at this
    calc 2 * k < (j + 1) * (q + 1) := this
      _ = (q + 1) * (j + 1) := Nat.mul_comm _ _
  have hq26 : 26 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega)]
    omega
  obtain ⟨e', he'⟩ : ∃ e' : ℕ, e' = (q - 9) / 4 := ⟨_, rfl⟩
  have he1 : 4 * e' + 9 ≤ q := by omega
  have he2 : q ≤ 4 * e' + 12 := by omega
  have hfe : (2 : ℝ) ^ (e' + 1) - 1 ≤ f n := by
    apply two_pow_sub_one_le_f_of_log k (e' + 1) n (by omega) _ hk1
    rw [← hj]
    calc (4 * (e' + 1) + 5) * (j + 1) ≤ q * (j + 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 * k := hq1
  -- `k + 1 ≤ 16 * e' * j`
  have hkey : k + 1 ≤ 16 * (e' * j) := by
    have h1 : 2 * k < (4 * e' + 13) * (j + 1) :=
      lt_of_lt_of_le hq2 (Nat.mul_le_mul_right _ (by omega))
    have h2 : (4 * e' + 13) * (j + 1) = 4 * (e' * j) + 4 * e' + 13 * (j + 1) := by ring
    have h3 : e' ≤ e' * j := Nat.le_mul_of_pos_right e' (by omega)
    omega
  -- real estimates
  have hℓ : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at this ⊢
    linarith
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hL1 : (k : ℝ) * (4 * Real.log 2) ≤ Real.log n := by
    have h1 : ((16 : ℝ)) ^ k ≤ n := by exact_mod_cast hk1
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow, hlog16] at h2
  have hL2 : Real.log n ≤ ((k : ℝ) + 1) * (4 * Real.log 2) := by
    have h1 : (n : ℝ) ≤ (16 : ℝ) ^ (k + 1) := by exact_mod_cast hk2.le
    have h2 := Real.log_le_log hnpos h1
    rw [Real.log_pow, hlog16] at h2
    push_cast at h2
    exact h2
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hL3 : ((2 : ℝ)) ^ j ≤ Real.log n := by
    have h1 : ((2 : ℝ)) ^ j ≤ 2 * k := by exact_mod_cast hj1
    nlinarith
  have hLL : (j : ℝ) * Real.log 2 ≤ Real.log (Real.log n) := by
    have h2 := Real.log_le_log (by positivity) hL3
    rwa [Real.log_pow] at h2
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hLLpos : 0 < Real.log (Real.log n) := lt_of_lt_of_le (by positivity) hLL
  have hkey' : (k : ℝ) + 1 ≤ 16 * ((e' : ℝ) * j) := by exact_mod_cast hkey
  -- the main inequality
  have hmain : Real.log n / (128 * Real.log (Real.log n)) ≤ (e' : ℝ) * Real.log 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hℓ0 : 0 < Real.log 2 := by linarith
    have he0 : (0 : ℝ) ≤ e' := Nat.cast_nonneg e'
    calc Real.log n ≤ ((k : ℝ) + 1) * (4 * Real.log 2) := hL2
      _ ≤ 16 * ((e' : ℝ) * j) * (4 * Real.log 2) :=
          mul_le_mul_of_nonneg_right hkey' (by positivity)
      _ = (e' : ℝ) * Real.log 2 * (128 * ((j : ℝ) * (1 / 2))) := by ring
      _ ≤ (e' : ℝ) * Real.log 2 * (128 * ((j : ℝ) * Real.log 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_left hℓ hj0.le
      _ ≤ (e' : ℝ) * Real.log 2 * (128 * Real.log (Real.log n)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
  calc Real.exp (Real.log n / (128 * Real.log (Real.log n)))
      ≤ Real.exp ((e' : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmain
    _ = Real.exp (Real.log 2) ^ e' := Real.exp_natCast_mul _ _
    _ = (2 : ℝ) ^ e' := by rw [Real.exp_log (by norm_num)]
    _ ≤ (2 : ℝ) ^ (e' + 1) - 1 := by
        have h1 : (1 : ℝ) ≤ 2 ^ e' := one_le_pow₀ (by norm_num)
        rw [pow_succ]
        linarith
    _ ≤ f n := hfe

/-- `exp (log n / (128 * log log n)) ≪ f n`. -/
theorem exp_log_div_log_log_isBigO_f :
    (fun n : ℕ ↦ Real.exp (Real.log n / (128 * Real.log (Real.log n)))) =O[atTop] f := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (16 ^ 128)] with n hn
  have h := exp_log_div_log_log_le n hn
  have hf : 0 ≤ f n := le_trans (Real.exp_pos _).le h
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hf, one_mul]
  exact h

end Erdos709
