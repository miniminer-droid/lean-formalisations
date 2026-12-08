/-
Erdős Problem 488 (https://www.erdosproblems.com/488): the multiplicity criterion.

The problem is OPEN.  This file does not solve it.

Notation as in `Basic.lean`: `A` is a finite set of positive integers, `cnt A x` is the number
of integers in `[1, x]` divisible by at least one element of `A` (the "marked" numbers), and
`Sharp A n m` is the inequality `cnt A m * (n + 1) ≤ 2 * m * cnt A n`.

Idea.  Count the multiples *with repetition*: let `tot A x = ∑_{a ∈ A} ⌊x / a⌋`.  This is the
number of pairs `(a, t)` with `a ∈ A`, `t ≤ x` and `a ∣ t`; equivalently it is the sum over
`t ≤ x` of `mult A t`, the number of elements of `A` dividing `t` (`tot_eq_sum_mult`).  For
`tot` the inequality of the problem is true and easy (`tot_ineq_two`):

  `tot A m * (n + 1) ≤ 2 * m * tot A n`   whenever every element of `A` is at most `n`.

So all of the difficulty of the problem is in the passage from "with repetition" to "each
number counted once".  The ratio `tot A x / cnt A x` is the average number of elements of `A`
dividing a marked number up to `x`: its average multiplicity.  Proved here, with no `sorry`:

* `sharp_of_mult` : if the average multiplicity up to `n` is at most the average multiplicity
  up to `m`, the sharp inequality holds for `(A, n, m)`;
* `sharp_of_tot_add_card_le` : if `tot A n + |A| ≤ 2 * cnt A n`, the sharp inequality holds for
  every `m`;
* `sharp_of_mean_mult_le` : in particular, if `k * a ≤ n` for every `a ∈ A`, it holds for every
  `m` as soon as the average multiplicity up to `n` is at most `2k / (k + 1)`;
* `erdos_488_of_mean_mult` : combined with the reduction theorem of `Basic.lean`: Erdős's
  inequality holds for `m > n ≥ max A` whenever the generators `a` with `4a ≤ n` have average
  multiplicity at most `8/5` up to `n`;
* `two_mul_tot_le` : the Bonferroni inequality `2 * tot ≤ 2 * cnt + pairs`, where `pairs`
  counts the common multiples of ordered pairs of distinct generators;
* `erdos_488_of_pairwise_coprime` : **Erdős's inequality holds for every set of pairwise
  coprime integers whose reciprocals add up to at most `3/4`**, for all `m > n ≥ max A`;
* `erdos_488_of_subset_primes` : for instance, for every set of primes between 7 and 83.

So a counterexample to the conjecture needs marked numbers up to `n` that are divisible, on
average, by more than `8/5` of the small generators.

See `README.md` in this folder for a plain-language account.
-/
import Formalisations.Erdos488.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Cast.Order.Field

namespace Erdos488

open Finset

/-! ### Counting multiples with repetition -/

/-- `mult A t` is the number of elements of `A` that divide `t`. -/
def mult (A : Finset ℕ) (t : ℕ) : ℕ :=
  (A.filter (fun a => a ∣ t)).card

/-- `tot A x = ∑_{a ∈ A} ⌊x / a⌋`: the multiples of elements of `A` up to `x`, counted with
repetition. -/
def tot (A : Finset ℕ) (x : ℕ) : ℕ :=
  ∑ a ∈ A, x / a

/-- The number of multiples of `a` in `[1, x]` is `⌊x / a⌋`. -/
theorem card_filter_dvd {a : ℕ} (ha : 0 < a) (x : ℕ) :
    ((Icc 1 x).filter (fun t => a ∣ t)).card = x / a := by
  have h := cnt_singleton ha x
  unfold cnt at h
  simpa using h

/-- `tot A x` is the sum of the multiplicities of the integers in `[1, x]`. -/
theorem tot_eq_sum_mult {A : Finset ℕ} (h0 : 0 ∉ A) (x : ℕ) :
    tot A x = ∑ t ∈ Icc 1 x, mult A t := by
  unfold tot mult
  have h1 : ∀ a ∈ A, x / a = ∑ t ∈ Icc 1 x, if a ∣ t then 1 else 0 := by
    intro a ha
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
    rw [← card_filter_dvd ha0 x, card_filter]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl (fun t _ => ?_)
  rw [card_filter]

/-- A number is marked exactly when its multiplicity is positive. -/
theorem mult_pos_iff (A : Finset ℕ) (t : ℕ) : 0 < mult A t ↔ ∃ a ∈ A, a ∣ t := by
  unfold mult
  rw [card_pos]
  constructor
  · rintro ⟨a, ha⟩
    rw [mem_filter] at ha
    exact ⟨a, ha.1, ha.2⟩
  · rintro ⟨a, ha, hdvd⟩
    exact ⟨a, mem_filter.mpr ⟨ha, hdvd⟩⟩

/-- `cnt A x` is the number of integers in `[1, x]` of positive multiplicity. -/
theorem cnt_eq_card_mult_pos (A : Finset ℕ) (x : ℕ) :
    cnt A x = ((Icc 1 x).filter (fun t => 0 < mult A t)).card := by
  unfold cnt
  congr 1
  ext t
  simp only [mem_filter, mult_pos_iff]

/-- The union bound: counting once gives at most counting with repetition. -/
theorem cnt_le_tot {A : Finset ℕ} (h0 : 0 ∉ A) (x : ℕ) : cnt A x ≤ tot A x := by
  rw [tot_eq_sum_mult h0, cnt_eq_card_mult_pos, card_filter]
  refine sum_le_sum (fun t _ => ?_)
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

/-- If `tot A x = 0` then nothing up to `x` is marked. -/
theorem cnt_eq_zero_of_tot_eq_zero {A : Finset ℕ} (h0 : 0 ∉ A) {x : ℕ} (h : tot A x = 0) :
    cnt A x = 0 :=
  Nat.eq_zero_of_le_zero (h ▸ cnt_le_tot h0 x)

/-- If `k * a ≤ n` for every `a ∈ A`, then `k * |A| ≤ tot A n`. -/
theorem mul_card_le_tot {A : Finset ℕ} {n k : ℕ} (h0 : 0 ∉ A) (hk : ∀ a ∈ A, k * a ≤ n) :
    k * A.card ≤ tot A n := by
  unfold tot
  rw [card_eq_sum_ones, mul_sum]
  refine sum_le_sum (fun a ha => ?_)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  rw [mul_one]
  exact (Nat.le_div_iff_mul_le ha0).mpr (hk a ha)

/-! ### The inequality of the problem holds when multiples are counted with repetition -/

/-- The one-generator inequality. -/
theorem div_ineq_card {a : ℕ} (ha : 0 < a) (n m : ℕ) :
    m / a * (n + 1) ≤ m * (n / a + 1) := by
  have h1 : m / a * a ≤ m := Nat.div_mul_le_self m a
  have h2 : n + 1 ≤ a * (n / a + 1) := Nat.lt_mul_div_succ n ha
  calc m / a * (n + 1) ≤ m / a * (a * (n / a + 1)) := Nat.mul_le_mul_left _ h2
    _ = m / a * a * (n / a + 1) := by ring
    _ ≤ m * (n / a + 1) := Nat.mul_le_mul_right _ h1

/-- **The inequality with repetition.**  For every finite set `A` of positive integers and
all `n`, `m`:  `tot A m * (n + 1) ≤ m * (tot A n + |A|)`. -/
theorem tot_ineq_card {A : Finset ℕ} (h0 : 0 ∉ A) (n m : ℕ) :
    tot A m * (n + 1) ≤ m * (tot A n + A.card) := by
  unfold tot
  rw [sum_mul, card_eq_sum_ones, ← sum_add_distrib, mul_sum]
  refine sum_le_sum (fun a ha => ?_)
  exact div_ineq_card (Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))) n m

/-- Erdős's inequality, in its sharp form, holds for `tot` in place of `cnt`. -/
theorem tot_ineq_two {A : Finset ℕ} {n : ℕ} (h0 : 0 ∉ A) (hmax : ∀ a ∈ A, a ≤ n) (m : ℕ) :
    tot A m * (n + 1) ≤ 2 * m * tot A n := by
  have h1 : A.card ≤ tot A n := by
    have := mul_card_le_tot (k := 1) h0 (fun a ha => by simpa using hmax a ha)
    simpa using this
  calc tot A m * (n + 1) ≤ m * (tot A n + A.card) := tot_ineq_card h0 n m
    _ ≤ m * (tot A n + tot A n) := Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)
    _ = 2 * m * tot A n := by ring

/-! ### The multiplicity criterion -/

/-- **Multiplicity criterion, general form.**  If
`cnt A m * (tot A n + |A|) ≤ 2 * cnt A n * tot A m`, then the sharp inequality holds for
`(A, n, m)`. -/
theorem sharp_of_mult_card {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A)
    (h : cnt A m * (tot A n + A.card) ≤ 2 * (cnt A n * tot A m)) : Sharp A n m := by
  unfold Sharp
  rcases Nat.eq_zero_or_pos (tot A m) with hz | hpos
  · rw [cnt_eq_zero_of_tot_eq_zero h0 hz]
    simp
  · have key : tot A m * (cnt A m * (n + 1)) ≤ tot A m * (2 * m * cnt A n) := by
      calc tot A m * (cnt A m * (n + 1)) = cnt A m * (tot A m * (n + 1)) := by ring
        _ ≤ cnt A m * (m * (tot A n + A.card)) :=
            Nat.mul_le_mul_left _ (tot_ineq_card h0 n m)
        _ = m * (cnt A m * (tot A n + A.card)) := by ring
        _ ≤ m * (2 * (cnt A n * tot A m)) := Nat.mul_le_mul_left _ h
        _ = tot A m * (2 * m * cnt A n) := by ring
    exact Nat.le_of_mul_le_mul_left key hpos

/-- **Multiplicity criterion, simplest form.**  If marked numbers up to `n` are divisible, on
average, by no more elements of `A` than marked numbers up to `m`, that is, if
`tot A n / cnt A n ≤ tot A m / cnt A m`, then the sharp inequality holds for `(A, n, m)`. -/
theorem sharp_of_mult {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A) (hmax : ∀ a ∈ A, a ≤ n)
    (h : cnt A m * tot A n ≤ cnt A n * tot A m) : Sharp A n m := by
  apply sharp_of_mult_card h0
  have h1 : A.card ≤ tot A n := by
    have := mul_card_le_tot (k := 1) h0 (fun a ha => by simpa using hmax a ha)
    simpa using this
  calc cnt A m * (tot A n + A.card) ≤ cnt A m * (tot A n + tot A n) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left h1 _)
    _ = 2 * (cnt A m * tot A n) := by ring
    _ ≤ 2 * (cnt A n * tot A m) := Nat.mul_le_mul_left _ h

/-- **Small multiplicity is enough.**  If `tot A n + |A| ≤ 2 * cnt A n`, the sharp inequality
holds for every `m`. -/
theorem sharp_of_tot_add_card_le {A : Finset ℕ} {n : ℕ} (h0 : 0 ∉ A)
    (h : tot A n + A.card ≤ 2 * cnt A n) (m : ℕ) : Sharp A n m := by
  apply sharp_of_mult_card h0
  calc cnt A m * (tot A n + A.card) ≤ cnt A m * (2 * cnt A n) := Nat.mul_le_mul_left _ h
    _ = 2 * (cnt A n * cnt A m) := by ring
    _ ≤ 2 * (cnt A n * tot A m) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (cnt_le_tot h0 m))

/-- **Small average multiplicity is enough.**  Suppose `k ≥ 1` and `k * a ≤ n` for every
`a ∈ A`.  If the average multiplicity up to `n` is at most `2k / (k + 1)`, then the sharp
inequality holds for every `m`. -/
theorem sharp_of_mean_mult_le {A : Finset ℕ} {n k : ℕ} (h0 : 0 ∉ A) (hk1 : 1 ≤ k)
    (hk : ∀ a ∈ A, k * a ≤ n) (h : (k + 1) * tot A n ≤ 2 * k * cnt A n) (m : ℕ) :
    Sharp A n m := by
  apply sharp_of_tot_add_card_le h0 _ m
  have h1 := mul_card_le_tot h0 hk
  have key : k * (tot A n + A.card) ≤ k * (2 * cnt A n) := by
    calc k * (tot A n + A.card) = k * tot A n + k * A.card := by ring
      _ ≤ k * tot A n + tot A n := Nat.add_le_add_left h1 _
      _ = (k + 1) * tot A n := by ring
      _ ≤ 2 * k * cnt A n := h
      _ = k * (2 * cnt A n) := by ring
  exact Nat.le_of_mul_le_mul_left key hk1

/-- **Combined with the reduction theorem.**  Let `m > n ≥ max A`, and let `A'` be the set of
generators `a` with `4a ≤ n`.  If the average multiplicity of `A'` up to `n` is at most `8/5`,
the sharp inequality holds for `(A, n, m)`. -/
theorem sharp_of_mean_mult_filter {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (hnm : n < m)
    (h : 5 * tot (A.filter (fun a => 4 * a ≤ n)) n ≤
      8 * cnt (A.filter (fun a => 4 * a ≤ n)) n) : Sharp A n m := by
  apply sharp_of_sharp_filter h0 hmax hnm
  refine sharp_of_mean_mult_le (k := 4) (fun h => h0 (mem_filter.mp h).1) (by norm_num)
    (fun a ha => (mem_filter.mp ha).2) ?_ m
  simpa using h

/-! ### Common multiples of pairs, and the Bonferroni inequality -/

/-- `pairs A x` is the number of triples `(a, b, t)` with `a ≠ b` in `A`, `t ≤ x`, and both
`a` and `b` dividing `t`. -/
def pairs (A : Finset ℕ) (x : ℕ) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ A.erase a, x / Nat.lcm a b

/-- The number of common multiples of `a` and `b` in `[1, x]` is `⌊x / lcm(a, b)⌋`. -/
theorem card_filter_dvd_dvd {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (x : ℕ) :
    ((Icc 1 x).filter (fun t => a ∣ t ∧ b ∣ t)).card = x / Nat.lcm a b := by
  rw [← card_filter_dvd (Nat.lcm_pos ha hb) x]
  congr 1
  ext t
  simp only [mem_filter, Nat.lcm_dvd_iff]

/-- A number of multiplicity `X` is a common multiple of `X (X - 1)` ordered pairs. -/
theorem mult_mul_pred (A : Finset ℕ) (t : ℕ) :
    mult A t * (mult A t - 1) =
      ∑ a ∈ A, ∑ b ∈ A.erase a, if a ∣ t ∧ b ∣ t then 1 else 0 := by
  have inner : ∀ a ∈ A, (∑ b ∈ A.erase a, if a ∣ t ∧ b ∣ t then 1 else 0) =
      if a ∣ t then mult A t - 1 else 0 := by
    intro a ha
    by_cases hat : a ∣ t
    · simp only [hat, true_and, ite_true]
      rw [← card_filter, filter_erase, card_erase_of_mem (mem_filter.mpr ⟨ha, hat⟩)]
      rfl
    · simp [hat]
  rw [sum_congr rfl inner, ← sum_filter, sum_const_nat (fun _ _ => rfl)]
  rfl

/-- `pairs A x` is the sum of `X (X - 1)` over the integers up to `x`, where `X` is the
multiplicity. -/
theorem sum_mult_mul_pred {A : Finset ℕ} (h0 : 0 ∉ A) (x : ℕ) :
    ∑ t ∈ Icc 1 x, mult A t * (mult A t - 1) = pairs A x := by
  unfold pairs
  rw [sum_congr rfl (fun t _ => mult_mul_pred A t), sum_comm]
  refine sum_congr rfl (fun a ha => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun b hb => ?_)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have hb0 : 0 < b := Nat.pos_of_ne_zero (fun h => h0 (h ▸ (mem_erase.mp hb).2))
  rw [← card_filter, card_filter_dvd_dvd ha0 hb0]

/-- **Bonferroni's inequality** for the marked numbers:
`2 * tot A x ≤ 2 * cnt A x + pairs A x`. -/
theorem two_mul_tot_le {A : Finset ℕ} (h0 : 0 ∉ A) (x : ℕ) :
    2 * tot A x ≤ 2 * cnt A x + pairs A x := by
  rw [tot_eq_sum_mult h0, cnt_eq_card_mult_pos, card_filter, ← sum_mult_mul_pred h0,
    mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum (fun t _ => ?_)
  generalize mult A t = X
  rcases X with _ | _ | Y
  · simp
  · simp
  · have h1 : Y + 1 + 1 - 1 = Y + 1 := by omega
    have h2 : 0 < Y + 1 + 1 := by omega
    simp only [h1, h2, ite_true]
    nlinarith

/-- If `k * a ≤ n` for every `a ∈ A` and the common multiples of pairs are few,
`k * pairs A n + tot A n ≤ k * tot A n`, then the sharp inequality holds for every `m`. -/
theorem sharp_of_pairs_le {A : Finset ℕ} {n k : ℕ} (h0 : 0 ∉ A) (hk1 : 1 ≤ k)
    (hk : ∀ a ∈ A, k * a ≤ n) (h : k * pairs A n + tot A n ≤ k * tot A n) (m : ℕ) :
    Sharp A n m := by
  apply sharp_of_mean_mult_le h0 hk1 hk _ m
  have hb := two_mul_tot_le h0 n
  have key : (k + 1) * tot A n + k * pairs A n ≤ 2 * k * cnt A n + k * pairs A n := by
    calc (k + 1) * tot A n + k * pairs A n = k * tot A n + (k * pairs A n + tot A n) := by ring
      _ ≤ k * tot A n + k * tot A n := Nat.add_le_add_left h _
      _ = k * (2 * tot A n) := by ring
      _ ≤ k * (2 * cnt A n + pairs A n) := Nat.mul_le_mul_left _ hb
      _ = 2 * k * cnt A n + k * pairs A n := by ring
  exact Nat.le_of_add_le_add_right key

/-! ### Pairwise coprime sets -/

/-- For pairwise coprime `A`, the common multiples of pairs number at most
`tot A x * ∑ 1/a`. -/
theorem pairs_le_of_coprime {A : Finset ℕ}
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) (x : ℕ) :
    (pairs A x : ℚ) ≤ tot A x * ∑ a ∈ A, (1 / a : ℚ) := by
  unfold pairs tot
  rw [Nat.cast_sum, Nat.cast_sum, sum_mul]
  refine sum_le_sum (fun a ha => ?_)
  rw [Nat.cast_sum]
  have hsub : ∑ b ∈ A.erase a, (1 / b : ℚ) ≤ ∑ b ∈ A, (1 / b : ℚ) :=
    sum_le_sum_of_subset_of_nonneg (erase_subset a A) (fun b _ _ => by positivity)
  calc ∑ b ∈ A.erase a, ((x / Nat.lcm a b : ℕ) : ℚ)
      ≤ ∑ b ∈ A.erase a, ((x / a : ℕ) : ℚ) * (1 / b : ℚ) := by
        refine sum_le_sum (fun b hb => ?_)
        have hb' := mem_erase.mp hb
        have hab : Nat.Coprime a b := hcop a ha b hb'.2 (fun h => hb'.1 h.symm)
        rw [hab.lcm_eq_mul, ← Nat.div_div_eq_div_mul, mul_one_div]
        exact Nat.cast_div_le
    _ = ((x / a : ℕ) : ℚ) * ∑ b ∈ A.erase a, (1 / b : ℚ) := by rw [mul_sum]
    _ ≤ ((x / a : ℕ) : ℚ) * ∑ b ∈ A, (1 / b : ℚ) :=
        mul_le_mul_of_nonneg_left hsub (by positivity)

/-- **Pairwise coprime sets, sharp form.**  If the elements of `A` are pairwise coprime, their
reciprocals add up to at most `3/4`, and `m > n ≥ max A`, then the sharp inequality holds. -/
theorem sharp_of_pairwise_coprime {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (hnm : n < m)
    (hcop : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b)
    (hsum : ∑ a ∈ A, (1 / a : ℚ) ≤ 3 / 4) : Sharp A n m := by
  apply sharp_of_sharp_filter h0 hmax hnm
  set A' := A.filter (fun a => 4 * a ≤ n) with hA'
  have hsubset : A' ⊆ A := filter_subset _ _
  have h0' : 0 ∉ A' := fun h => h0 (hsubset h)
  have hcop' : ∀ a ∈ A', ∀ b ∈ A', a ≠ b → Nat.Coprime a b :=
    fun a ha b hb hab => hcop a (hsubset ha) b (hsubset hb) hab
  have hsum' : ∑ a ∈ A', (1 / a : ℚ) ≤ 3 / 4 :=
    (sum_le_sum_of_subset_of_nonneg hsubset (fun b _ _ => by positivity)).trans hsum
  refine sharp_of_pairs_le (k := 4) h0' (by norm_num) (fun a ha => (mem_filter.mp ha).2) ?_ m
  have hp := pairs_le_of_coprime hcop' n
  have htot : (0 : ℚ) ≤ (tot A' n : ℚ) := Nat.cast_nonneg _
  have hq : (4 * (pairs A' n : ℚ) + tot A' n) ≤ 4 * (tot A' n : ℚ) := by
    have := mul_le_mul_of_nonneg_left hsum' htot
    linarith
  exact_mod_cast hq

/-! ### In the form used by `google-deepmind/formal-conjectures` -/

/-- **A proved special case of Erdős Problem 488.**  The inequality of the problem holds, in
exactly the form of the `formal-conjectures` statement, whenever the generators `a` with
`4a ≤ n` have average multiplicity at most `8/5` up to `n`: that is, `5 · ∑ ⌊n / a⌋` over
those generators is at most `8` times the number of integers up to `n` divisible by one of
them. -/
theorem erdos_488_of_mean_mult : ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n →
      5 * (∑ a ∈ A.filter (fun a => 4 * a ≤ n), n / a) ≤
        8 * ((Finset.Icc 1 n).filter
          (fun c => ∃ a ∈ A.filter (fun a => 4 * a ≤ n), a ∣ c)).card →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA h0 _ n m hnm hmax h
  have hmax' := le_of_max_le hmax
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have := lt_of_sharp ha ha0 (hmax' a ha) hnm (sharp_of_mean_mult_filter h0 hmax' hnm h)
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

/-- **Erdős Problem 488 for pairwise coprime sets with small reciprocal sum.**  The
inequality of the problem holds, in exactly the form of the `formal-conjectures` statement,
for every finite set `A` of pairwise coprime integers with `∑_{a ∈ A} 1/a ≤ 3/4`. -/
theorem erdos_488_of_pairwise_coprime : ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    (∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime a b) → ∑ a ∈ A, (1 / a : ℚ) ≤ 3 / 4 →
    ∀ n : ℕ, ∀ m > n, A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA h0 _ hcop hsum n m hnm hmax
  have hmax' := le_of_max_le hmax
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have := lt_of_sharp ha ha0 (hmax' a ha) hnm
    (sharp_of_pairwise_coprime h0 hmax' hnm hcop hsum)
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

/-- The twenty primes from 7 to 83. -/
def primes7to83 : Finset ℕ :=
  {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83}

theorem primes7to83_coprime :
    ∀ a ∈ primes7to83, ∀ b ∈ primes7to83, a ≠ b → Nat.Coprime a b := by
  decide

theorem primes7to83_sum : ∑ a ∈ primes7to83, (1 / a : ℚ) ≤ 3 / 4 := by
  simp only [primes7to83]
  norm_num [Finset.sum_insert]

/-- **An explicit family.**  Erdős's inequality holds for every nonempty set of primes
between 7 and 83 (there are `2^20 - 1` such sets), for all `m > n ≥ max A`. -/
theorem erdos_488_of_subset_primes : ∀ (A : Finset ℕ), A.Nonempty → A ⊆ primes7to83 →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA hsub
  have h0 : 0 ∉ A := fun h => absurd (hsub h) (by decide)
  have h1 : 1 ∉ A := fun h => absurd (hsub h) (by decide)
  exact erdos_488_of_pairwise_coprime A hA h0 h1
    (fun a ha b hb hab => primes7to83_coprime a (hsub ha) b (hsub hb) hab)
    ((sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => by positivity)).trans primes7to83_sum)

end Erdos488
