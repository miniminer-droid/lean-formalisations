/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Formalisations.Erdos963.Trees

/-!
# Erdős Problem 963 for sets of at most 63 real numbers

*Reference:* [erdosproblems.com/963](https://www.erdosproblems.com/963)

A set of real numbers is *dissociated* if all its finite subsets have different sums
(`AddDissociated` in Mathlib).  Let `f n` be the largest `k` such that every set of `n` real
numbers contains a dissociated subset with at least `k` elements.  Erdős asked whether
`f n ≥ ⌊log₂ n⌋` for all `n ≥ 1`.  **This is an open problem, and this file does not solve it.**
It proves the inequality for all `n ≤ 63`:

* `Erdos963.erdos_963_of_le_63`: `Nat.log 2 n ≤ f n` for all `n ≤ 63`;
* `Erdos963.exists_dissociated_of_card_le_63`: the same statement without `f`: every set `A` of at
  most 63 real numbers contains a dissociated subset with at least `⌊log₂ |A|⌋` elements;
* `Erdos963.exists_dissociated_of_pos`: every set `A` of at most 31 *positive* real numbers contains
  a dissociated subset with at least `⌊log₂ |A|⌋ + 1` elements (this is the sharp form: a set and
  its negative together have twice as many elements but no larger dissociated subsets);
* `Erdos963.min_log_five_le_f`: for every `n`, `min ⌊log₂ n⌋ 5 ≤ f n`.

## The proof

Everything is reduced to statements `Good m k`: *every set of `m` positive integers contains `k`
numbers with no relation `∑ εᵢ xᵢ = 0`, `εᵢ ∈ {-1, 0, 1}`, other than the trivial one*
(`Formalisations/Erdos963/Basic.lean`; real numbers are replaced by integers with the help of a
`ℚ`-linear functional `ℝ → ℚ`).  The question of Erdős is equivalent to `Good (2 ^ d) (d + 1)` for
all `d`.  We prove `Good 1 1`, `Good 2 2`, `Good 4 3`, `Good 7 4` and `Good 14 5`.  The last two are
best possible (`{1, …, 6}` and `{1, …, 10, 12, 13, 15}` are sets of 6 and 13 positive integers
without 4, respectively 5, such numbers), and they are stronger than what the question asks for
(`Good 8 4` and `Good 16 5`).

The main tool is an induction which separates odd and even numbers (`Good.step`): if `Good m₁ k`
holds and every set of `m₂` positive *odd* integers contains `k + 1` numbers with no relation, then
`Good (m₁ + m₂ - 1) (k + 1)` holds.  For odd numbers only relations with an even number of terms
are possible, which makes the following two finite statements accessible to an exhaustive case
analysis:

* among 7 positive integers there are 4 with no relation (134 case distinctions);
* among 8 positive odd integers there are 5 with no relation (2800 case distinctions).

The case analyses were found by a computer search.  They are stored as certificates
(`Cert74.lean`, `Cert85.lean`) and verified inside Lean's kernel by a checker whose correctness is
proved in `Formalisations/Erdos963/Checker.lean`.

Matching upper bounds, and with them the exact value of `f n` for all `n ≤ 49`, are proved in
`Formalisations/Erdos963/Upper.lean`.

## What is not proved

The general question (all `n`) remains open.  The method does not extend as it stands: the next
case `n ≤ 127` would need `Good 32 6`, which by the induction above would follow from the
statement that among 19 positive odd integers there are 6 with no relation.  The case analysis for
that is much larger (there are 42 possible kinds of relation between 6 odd numbers instead of 10
between 5), and a general argument would have to deal with relations between odd numbers in which
the two sides have different numbers of terms.

The definition of `f` is the one used for the formal statement of the problem in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/963.lean`, Apache 2.0 license); the lemma `le_f` is taken from
there as well.
-/

namespace Erdos963

/-- `f n` is the largest `k` such that every set of `n` real numbers has a dissociated subset with
at least `k` elements.  The set of such `k` contains `0` and is bounded by `n`, so the supremum is a
maximum.  (Same definition as in `google-deepmind/formal-conjectures`.) -/
noncomputable def f (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∀ A : Finset ℝ, A.card = n →
    ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)}

/-- If every set of `n` reals has a dissociated subset with at least `k` elements, then
`k ≤ f n`. -/
theorem le_f {n k : ℕ}
    (h : ∀ A : Finset ℝ, A.card = n → ∃ B ⊆ A, k ≤ B.card ∧ AddDissociated (B : Set ℝ)) :
    k ≤ f n := by
  refine le_csSup ⟨n, fun m hm => ?_⟩ h
  obtain ⟨A, hA⟩ := Infinite.exists_subset_card_eq ℝ n
  obtain ⟨B, hBA, hmB, -⟩ := hm A hA
  exact hmB.trans ((Finset.card_le_card hBA).trans hA.le)

/-! ### Small sets of integers -/

/-- A positive integer satisfies no relation. -/
theorem good_one_one : Good 1 1 := by
  intro P hpos hcard
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < P.card)
  refine ⟨fun _ => p, fun _ => hp, ?_⟩
  intro ε hε hsum i
  rw [Fin.sum_univ_one] at hsum
  have hsum' : ε 0 * p = 0 := hsum
  have hp0 := hpos p hp
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  rcases hε 0 with h | h | h
  · rw [h] at hsum'; omega
  · exact h
  · rw [h] at hsum'; omega

/-- Two different positive integers satisfy no relation. -/
theorem good_two_two : Good 2 2 := by
  intro P hpos hcard
  obtain ⟨x, hx, hxP⟩ := exists_strictMono_of_card hcard
  refine ⟨x, hxP, ?_⟩
  intro ε hε hsum
  rw [Fin.sum_univ_two] at hsum
  have h0 := hpos _ (hxP 0)
  have h01 : x 0 < x 1 := hx (by decide)
  have key : ε 0 = 0 ∧ ε 1 = 0 := by
    rcases hε 0 with e0 | e0 | e0 <;> rcases hε 1 with e1 | e1 | e1 <;>
      rw [e0, e1] at hsum <;> omega
  intro i
  fin_cases i
  · exact key.1
  · exact key.2

/-- Three different positive odd integers satisfy no relation. -/
theorem goodOdd_three_three : GoodOdd 3 3 := by
  intro P hpos hodd hcard
  obtain ⟨x, hx, hxP⟩ := exists_strictMono_of_card hcard
  refine ⟨x, hxP, ?_⟩
  intro ε hε hsum
  rw [Fin.sum_univ_three] at hsum
  have h0 := hpos _ (hxP 0)
  have h01 : x 0 < x 1 := hx (by decide)
  have h12 : x 1 < x 2 := hx (by decide)
  have o0 := hodd _ (hxP 0)
  have o1 := hodd _ (hxP 1)
  have o2 := hodd _ (hxP 2)
  have key : ε 0 = 0 ∧ ε 1 = 0 ∧ ε 2 = 0 := by
    rcases hε 0 with e0 | e0 | e0 <;> rcases hε 1 with e1 | e1 | e1 <;>
      rcases hε 2 with e2 | e2 | e2 <;> rw [e0, e1, e2] at hsum <;> omega
  intro i
  fin_cases i
  · exact key.1
  · exact key.2.1
  · exact key.2.2

/-- Among any 4 positive integers there are 3 with no signed relation. -/
theorem good_four_three : Good 4 3 :=
  Good.step good_two_two goodOdd_three_three (by norm_num) (by norm_num)

/-- Among any 14 positive integers there are 5 with no signed relation.  (This is best possible:
`{1, …, 10, 12, 13, 15}` has no 5 such elements.) -/
theorem good_fourteen_five : Good 14 5 :=
  Good.step good_seven_four goodOdd_eight_five (by norm_num) (by norm_num)

/-! ### Sets of real numbers -/

/-- **Erdős Problem 963 for at most 31 positive reals, in sharp form.**  Every set `A` of at most
31 positive real numbers contains a dissociated subset with at least `⌊log₂ |A|⌋ + 1` elements. -/
theorem exists_dissociated_of_pos (A : Finset ℝ) (hpos : ∀ a ∈ A, 0 < a) (h1 : 1 ≤ A.card)
    (h31 : A.card ≤ 31) :
    ∃ B ⊆ A, Nat.log 2 A.card + 1 ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  have key : ∀ m k, Good m k → m ≤ A.card → A.card < 2 ^ k →
      ∃ B ⊆ A, Nat.log 2 A.card + 1 ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
    intro m k hg hm hk
    obtain ⟨B, hBA, hBk, hB⟩ := exists_dissociated_of_good_of_pos hg A hpos hm
    have hlog : Nat.log 2 A.card < k := Nat.log_lt_of_lt_pow (by omega) hk
    exact ⟨B, hBA, by omega, hB⟩
  rcases Nat.lt_or_ge A.card 2 with h2 | h2
  · exact key 1 1 good_one_one h1 (lt_of_lt_of_le h2 (by norm_num))
  rcases Nat.lt_or_ge A.card 4 with h4 | h4
  · exact key 2 2 good_two_two h2 (lt_of_lt_of_le h4 (by norm_num))
  rcases Nat.lt_or_ge A.card 8 with h8 | h8
  · exact key 4 3 good_four_three h4 (lt_of_lt_of_le h8 (by norm_num))
  rcases Nat.lt_or_ge A.card 16 with h16 | h16
  · exact key 7 4 good_seven_four (by omega) (lt_of_lt_of_le h16 (by norm_num))
  · exact key 14 5 good_fourteen_five (by omega) (lt_of_le_of_lt h31 (by norm_num))

/-- **Erdős Problem 963 for at most 63 reals.**  Every set `A` of at most 63 real numbers contains
a dissociated subset with at least `⌊log₂ |A|⌋` elements. -/
theorem exists_dissociated_of_card_le_63 (A : Finset ℝ) (h63 : A.card ≤ 63) :
    ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
  rcases Nat.lt_or_ge A.card 2 with h2 | h2
  · refine ⟨∅, Finset.empty_subset _, ?_, by simp⟩
    have : Nat.log 2 A.card = 0 := Nat.log_of_lt h2
    omega
  have key : ∀ m k, Good m k → 2 * m ≤ A.card → A.card < 2 ^ (k + 1) →
      ∃ B ⊆ A, Nat.log 2 A.card ≤ B.card ∧ AddDissociated (B : Set ℝ) := by
    intro m k hg hm hk
    obtain ⟨B, hBA, hBk, hB⟩ := exists_dissociated_of_good hg A hm
    have hlog : Nat.log 2 A.card < k + 1 := Nat.log_lt_of_lt_pow (by omega) hk
    exact ⟨B, hBA, by omega, hB⟩
  rcases Nat.lt_or_ge A.card 4 with h4 | h4
  · exact key 1 1 good_one_one (by omega) (lt_of_lt_of_le h4 (by norm_num))
  rcases Nat.lt_or_ge A.card 8 with h8 | h8
  · exact key 2 2 good_two_two (by omega) (lt_of_lt_of_le h8 (by norm_num))
  rcases Nat.lt_or_ge A.card 16 with h16 | h16
  · exact key 4 3 good_four_three (by omega) (lt_of_lt_of_le h16 (by norm_num))
  rcases Nat.lt_or_ge A.card 32 with h32 | h32
  · exact key 7 4 good_seven_four (by omega) (lt_of_lt_of_le h32 (by norm_num))
  · exact key 14 5 good_fourteen_five (by omega) (lt_of_le_of_lt h63 (by norm_num))

/-- **Erdős Problem 963 for `n ≤ 63`**: `f n ≥ ⌊log₂ n⌋`. -/
theorem erdos_963_of_le_63 (n : ℕ) (h63 : n ≤ 63) : Nat.log 2 n ≤ f n :=
  le_f fun A hA => by
    have := exists_dissociated_of_card_le_63 A (hA ▸ h63)
    rwa [hA] at this

/-- Lower bounds for `f` coming from `Good m k`. -/
theorem le_f_of_good {m k n : ℕ} (hg : Good m k) (hn : 2 * m ≤ n) : k ≤ f n :=
  le_f fun A hA => by
    obtain ⟨B, hBA, hBk, hB⟩ := exists_dissociated_of_good hg A (hA ▸ hn)
    exact ⟨B, hBA, hBk.ge, hB⟩

theorem one_le_f {n : ℕ} (hn : 2 ≤ n) : 1 ≤ f n := le_f_of_good good_one_one hn

theorem two_le_f {n : ℕ} (hn : 4 ≤ n) : 2 ≤ f n := le_f_of_good good_two_two hn

theorem three_le_f {n : ℕ} (hn : 8 ≤ n) : 3 ≤ f n := le_f_of_good good_four_three hn

theorem four_le_f {n : ℕ} (hn : 14 ≤ n) : 4 ≤ f n := le_f_of_good good_seven_four hn

theorem five_le_f {n : ℕ} (hn : 28 ≤ n) : 5 ≤ f n := le_f_of_good good_fourteen_five hn

/-- For every `n`, `f n ≥ min ⌊log₂ n⌋ 5`. -/
theorem min_log_five_le_f (n : ℕ) : min (Nat.log 2 n) 5 ≤ f n := by
  rcases Nat.lt_or_ge n 64 with h | h
  · exact (min_le_left _ _).trans (erdos_963_of_le_63 n (by omega))
  · exact (min_le_right _ _).trans (five_le_f (by omega))

end Erdos963
