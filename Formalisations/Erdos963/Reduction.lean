/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Formalisations.Erdos963.Main

/-!
# Erdős Problem 963: what would be enough for all `n`

**This file does not solve the problem.**  It proves a *conditional* statement, which isolates
what is missing.

By the odd/even induction (`Good.step`), the whole question of Erdős comes down to a statement
about odd numbers:

> **Odd statement.**  For every `j`, among any `2 ^ j + 1` positive odd integers there are `j + 2`
> with no signed relation.

* `Erdos963.erdos_963_of_goodOdd`: if the odd statement holds for all `j ≥ 4`, then
  `Nat.log 2 n ≤ f n` for **all** `n`, which is the conjecture.
* `Erdos963.erdos_963_of_goodOdd'`: the first missing case can be weakened a little, because
  `Good 14 5` is stronger than the `Good 16 5` which the conjecture needs: it is enough to know
  that among any 19 positive odd integers there are 6 with no relation, and the odd statement for
  `j ≥ 5`.

The odd statement is true for `j ≤ 3`: for `j = 0, 1` any two, respectively three, positive odd
integers have no relation (`goodOdd_two_two`, `goodOdd_three_three`); for `j = 2`, among any 5
positive odd integers there are 4 with no relation (`goodOdd_five_four`, proved here directly);
and for `j = 3` already 8 odd integers suffice (`goodOdd_nine_five`).  The first open case is
`j = 4`: *among any 17 positive odd integers, are there 6 with no relation?*

Whether the odd statement is true for all `j` is not known.  See the README for what was tried.

## A stronger statement on a clock

The last section of the file states a version of the problem for residues modulo an arbitrary
integer `g` (`GoodCyc`), and proves that it implies the odd statement (`GoodCyc.goodOdd`: take the
largest of the odd numbers as the modulus), hence the conjecture (`erdos_963_of_goodCyc`).  This
clock statement is also not known to be true; computer searches found no counterexample (see the
README).
-/

namespace Erdos963

theorem Good.mono {m m' k : ℕ} (h : Good m k) (hm : m ≤ m') : Good m' k :=
  fun P hpos hcard => h P hpos (hm.trans hcard)

theorem GoodOdd.mono {m m' k : ℕ} (h : GoodOdd m k) (hm : m ≤ m') : GoodOdd m' k :=
  fun P hpos hodd hcard => h P hpos hodd (hm.trans hcard)

/-- A statement about all positive integers holds in particular for the odd ones. -/
theorem Good.goodOdd {m k : ℕ} (h : Good m k) : GoodOdd m k :=
  fun P hpos _ hcard => h P hpos hcard

/-- The odd statement for `j = 0`. -/
theorem goodOdd_two_two : GoodOdd (2 ^ 0 + 1) (0 + 2) := good_two_two.goodOdd

/-- Four positive odd integers `a < b < c < d` have no signed relation unless `a + d = b + c` or
`a + b + c = d`. -/
theorem noRel_four_of_odd {a b c d : ℤ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (oa : a % 2 = 1) (ob : b % 2 = 1) (oc : c % 2 = 1) (od : d % 2 = 1)
    (h1 : a + d ≠ b + c) (h2 : a + b + c ≠ d) : NoRel ![a, b, c, d] := by
  intro ε hε hsum
  rw [Fin.sum_univ_four] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hsum
  have key : ε 0 = 0 ∧ ε 1 = 0 ∧ ε 2 = 0 ∧ ε 3 = 0 := by
    rcases hε 0 with e0 | e0 | e0 <;> rcases hε 1 with e1 | e1 | e1 <;>
      rcases hε 2 with e2 | e2 | e2 <;> rcases hε 3 with e3 | e3 | e3 <;>
      rw [e0, e1, e2, e3] at hsum <;> omega
  intro i
  fin_cases i
  · exact key.1
  · exact key.2.1
  · exact key.2.2.1
  · exact key.2.2.2

/-- The odd statement for `j = 2`: among any 5 positive odd integers there are 4 with no signed
relation.  (Best possible: `1 + 7 = 3 + 5`.) -/
theorem goodOdd_five_four : GoodOdd (2 ^ 2 + 1) (2 + 2) := by
  intro P hpos hodd hcard
  obtain ⟨x, hx, hxP⟩ := exists_strictMono_of_card hcard
  have p0 := hpos _ (hxP 0)
  have h01 : x 0 < x 1 := hx (by decide)
  have h12 : x 1 < x 2 := hx (by decide)
  have h23 : x 2 < x 3 := hx (by decide)
  have h34 : x 3 < x 4 := hx (by decide)
  have o0 := hodd _ (hxP 0)
  have o1 := hodd _ (hxP 1)
  have o2 := hodd _ (hxP 2)
  have o3 := hodd _ (hxP 3)
  have o4 := hodd _ (hxP 4)
  -- one of the five 4-subsets has neither of the two possible relations
  have key : (x 0 + x 3 ≠ x 1 + x 2 ∧ x 0 + x 1 + x 2 ≠ x 3) ∨
      (x 0 + x 4 ≠ x 1 + x 2 ∧ x 0 + x 1 + x 2 ≠ x 4) ∨
      (x 0 + x 4 ≠ x 1 + x 3 ∧ x 0 + x 1 + x 3 ≠ x 4) ∨
      (x 0 + x 4 ≠ x 2 + x 3 ∧ x 0 + x 2 + x 3 ≠ x 4) ∨
      (x 1 + x 4 ≠ x 2 + x 3 ∧ x 1 + x 2 + x 3 ≠ x 4) := by omega
  have mem : ∀ a b c d : Fin 5, ∀ i, ![x a, x b, x c, x d] i ∈ P := by
    intro a b c d i
    fin_cases i <;> simp [hxP]
  rcases key with h | h | h | h | h
  · exact ⟨_, mem 0 1 2 3, noRel_four_of_odd p0 h01 h12 h23 o0 o1 o2 o3 h.1 h.2⟩
  · exact ⟨_, mem 0 1 2 4, noRel_four_of_odd p0 h01 h12 (h23.trans h34) o0 o1 o2 o4 h.1 h.2⟩
  · exact ⟨_, mem 0 1 3 4, noRel_four_of_odd p0 h01 (h12.trans h23) h34 o0 o1 o3 o4 h.1 h.2⟩
  · exact ⟨_, mem 0 2 3 4, noRel_four_of_odd p0 (h01.trans h12) h23 h34 o0 o2 o3 o4 h.1 h.2⟩
  · exact ⟨_, mem 1 2 3 4, noRel_four_of_odd (p0.trans h01) h12 h23 h34 o1 o2 o3 o4 h.1 h.2⟩

/-- The odd statement for `j = 3`: among any 9 positive odd integers there are 5 with no signed
relation (8 are enough). -/
theorem goodOdd_nine_five : GoodOdd (2 ^ 3 + 1) (3 + 2) := goodOdd_eight_five.mono (by norm_num)

/-- One step of the induction: the odd statement for `d` takes `Good (2 ^ d) (d + 1)` to
`Good (2 ^ (d + 1)) (d + 2)`. -/
theorem good_two_pow_succ {d : ℕ} (hg : Good (2 ^ d) (d + 1))
    (ho : GoodOdd (2 ^ d + 1) (d + 2)) : Good (2 ^ (d + 1)) (d + 1 + 1) := by
  have h := Good.step hg ho Nat.one_le_two_pow (Nat.le_add_left 1 _)
  have e : 2 ^ d + (2 ^ d + 1) - 1 = 2 ^ (d + 1) := by
    rw [pow_succ]
    omega
  rwa [e] at h

/-- From a starting point `d₀` on, the odd statement gives `Good (2 ^ d) (d + 1)`. -/
theorem good_two_pow_of_goodOdd {d₀ : ℕ} (hbase : Good (2 ^ d₀) (d₀ + 1))
    (h : ∀ j, d₀ ≤ j → GoodOdd (2 ^ j + 1) (j + 2)) :
    ∀ d, d₀ ≤ d → Good (2 ^ d) (d + 1) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact hbase
  | succ d hd ih => exact good_two_pow_succ ih (h d hd)

/-- `Good (2 ^ d) (d + 1)` for `d ≤ 4`, from the results of `Main.lean`. -/
theorem good_two_pow_of_le_four {d : ℕ} (hd : d ≤ 4) : Good (2 ^ d) (d + 1) := by
  interval_cases d
  · exact good_one_one
  · exact good_two_two
  · exact good_four_three
  · exact good_seven_four.mono (by norm_num)
  · exact good_fourteen_five.mono (by norm_num)

/-- `Good (2 ^ d) (d + 1)` for all `d` implies the conjecture `⌊log₂ n⌋ ≤ f n` for all `n`. -/
theorem erdos_963_of_good (h : ∀ d, Good (2 ^ d) (d + 1)) (n : ℕ) : Nat.log 2 n ≤ f n := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · rw [Nat.log_of_lt h2]
    exact Nat.zero_le _
  · have hpos : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) h2
    obtain ⟨d, hd⟩ : ∃ d, Nat.log 2 n = d + 1 := ⟨Nat.log 2 n - 1, by omega⟩
    rw [hd]
    refine le_f_of_good (h d) ?_
    have hle : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    rw [hd, pow_succ] at hle
    omega

/-- **Conditional result.**  If for every `j ≥ 4`, among any `2 ^ j + 1` positive odd integers
there are `j + 2` with no signed relation, then `⌊log₂ n⌋ ≤ f n` for all `n`: the question of
Erdős Problem 963 has a positive answer.  (The hypothesis is not known to be true.) -/
theorem erdos_963_of_goodOdd (h : ∀ j, 4 ≤ j → GoodOdd (2 ^ j + 1) (j + 2)) (n : ℕ) :
    Nat.log 2 n ≤ f n := by
  refine erdos_963_of_good (fun d => ?_) n
  rcases Nat.lt_or_ge d 4 with hd | hd
  · exact good_two_pow_of_le_four hd.le
  · exact good_two_pow_of_goodOdd (good_two_pow_of_le_four le_rfl) h d hd

/-- **Conditional result, with a weaker first case.**  It is enough to know that among any 19
positive odd integers there are 6 with no signed relation, and the odd statement for `j ≥ 5`. -/
theorem erdos_963_of_goodOdd' (h19 : GoodOdd 19 6)
    (h : ∀ j, 5 ≤ j → GoodOdd (2 ^ j + 1) (j + 2)) (n : ℕ) : Nat.log 2 n ≤ f n := by
  have h32 : Good (2 ^ 5) (5 + 1) := by
    have := Good.step good_fourteen_five h19 (by norm_num) (by norm_num)
    exact this
  refine erdos_963_of_good (fun d => ?_) n
  rcases Nat.lt_or_ge d 5 with hd | hd
  · exact good_two_pow_of_le_four (by omega)
  · exact good_two_pow_of_goodOdd h32 h d hd

/-- The first open case alone gives the conjecture up to `n = 127`: if among any 19 positive odd
integers there are 6 with no signed relation, then `⌊log₂ n⌋ ≤ f n` for all `n ≤ 127`. -/
theorem erdos_963_of_le_127_of_goodOdd (h19 : GoodOdd 19 6) (n : ℕ) (hn : n ≤ 127) :
    Nat.log 2 n ≤ f n := by
  rcases Nat.lt_or_ge n 64 with h | h
  · exact erdos_963_of_le_63 n (by omega)
  · have h32 : Good 32 6 := Good.step good_fourteen_five h19 (by norm_num) (by norm_num)
    have hlog : Nat.log 2 n < 7 := Nat.log_lt_of_lt_pow (by omega) (by omega)
    exact (by omega : Nat.log 2 n ≤ 6).trans (le_f_of_good h32 (by omega))

/-! ### A stronger statement on a clock

Residues modulo `g` instead of integers.  Two residues count as the same if they are equal or
opposite. -/

/-- The integer tuple `x` satisfies no nontrivial signed relation modulo `g`: no sum
`∑ εᵢ xᵢ` with all `εᵢ ∈ {-1, 0, 1}`, not all zero, is divisible by `g`. -/
def NoRelMod (g : ℤ) {k : ℕ} (x : Fin k → ℤ) : Prop :=
  ∀ ε : Fin k → ℤ, (∀ i, ε i = -1 ∨ ε i = 0 ∨ ε i = 1) → g ∣ ∑ i, ε i * x i → ∀ i, ε i = 0

/-- **The clock statement.**  For every modulus `g`: any `m` integers, none divisible by `g` and
no two of them equal or opposite modulo `g`, contain a `k`-tuple with no signed relation
modulo `g`.  (For `g = 0` this is the statement about integers.) -/
def GoodCyc (m k : ℕ) : Prop :=
  ∀ (g : ℤ) (P : Finset ℤ), (∀ p ∈ P, ¬ g ∣ p) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ g ∣ p - q ∧ ¬ g ∣ p + q) → m ≤ P.card →
    ∃ x : Fin k → ℤ, (∀ i, x i ∈ P) ∧ NoRelMod g x

/-- If `x` has no signed relation modulo `g > 0`, then `g` followed by `x` has no signed
relation at all. -/
theorem NoRelMod.cons {g : ℤ} (hg : 0 < g) {k : ℕ} {x : Fin k → ℤ} (h : NoRelMod g x) :
    NoRel (Fin.cons g x : Fin (k + 1) → ℤ) := by
  intro ε hε hsum
  rw [Fin.sum_univ_succ] at hsum
  simp only [Fin.cons_zero, Fin.cons_succ] at hsum
  have hdvd : g ∣ ∑ i : Fin k, ε i.succ * x i := ⟨-ε 0, by linarith⟩
  have hrest := h (fun i => ε i.succ) (fun i => hε i.succ) hdvd
  have hS : ∑ i : Fin k, ε i.succ * x i = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hrest i, zero_mul]
  have h0 : ε 0 = 0 := by
    rw [hS, add_zero] at hsum
    rcases mul_eq_zero.1 hsum with h | h
    · exact h
    · omega
  intro i
  exact Fin.cases h0 (fun j => hrest j) i

/-- **The clock statement implies the odd statement.**  Given `m + 1` positive odd integers, let
`g` be the largest.  The other `m` are nonzero modulo `g` and no two are equal or opposite modulo
`g` (two of them cannot add up to `g`, because `g` is odd and their sum is even).  A `k`-tuple
among them with no relation modulo `g`, together with `g`, has no relation. -/
theorem GoodCyc.goodOdd {m k : ℕ} (h : GoodCyc m k) : GoodOdd (m + 1) (k + 1) := by
  intro P hpos hodd hcard
  have hne : P.Nonempty := Finset.card_pos.1 (by omega)
  have hgP : P.max' hne ∈ P := Finset.max'_mem P hne
  have hgmax : ∀ p ∈ P, p ≤ P.max' hne := fun p hp => Finset.le_max' P p hp
  generalize P.max' hne = g at hgP hgmax
  have hgpos : 0 < g := hpos g hgP
  have hgodd := hodd g hgP
  have hlt : ∀ p ∈ P.erase g, 0 < p ∧ p < g ∧ p % 2 = 1 := by
    intro p hp
    obtain ⟨hpg, hpP⟩ := Finset.mem_erase.1 hp
    exact ⟨hpos p hpP, lt_of_le_of_ne (hgmax p hpP) hpg, hodd p hpP⟩
  have hnz : ∀ p ∈ P.erase g, ¬ g ∣ p := by
    intro p hp hdvd
    obtain ⟨h1, h2, -⟩ := hlt p hp
    exact absurd (Int.le_of_dvd h1 hdvd) (not_le.2 h2)
  have hdist : ∀ p ∈ P.erase g, ∀ q ∈ P.erase g, p ≠ q → ¬ g ∣ p - q ∧ ¬ g ∣ p + q := by
    intro p hp q hq hpq
    obtain ⟨p1, p2, p3⟩ := hlt p hp
    obtain ⟨q1, q2, q3⟩ := hlt q hq
    constructor
    · intro hdvd
      have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
      omega
    · intro hdvd
      have hdvd' : g ∣ p + q - g := Dvd.dvd.sub hdvd (dvd_refl g)
      have := Int.eq_zero_of_abs_lt_dvd hdvd' (by rw [abs_lt]; constructor <;> omega)
      omega
  have hcard' : m ≤ (P.erase g).card := by
    rw [Finset.card_erase_of_mem hgP]
    omega
  obtain ⟨x, hx, hrel⟩ := h g (P.erase g) hnz hdist hcard'
  refine ⟨Fin.cons g x, fun i => ?_, hrel.cons hgpos⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hgP
  · simpa using Finset.mem_of_mem_erase (hx j)

/-- The clock statement for a single residue (a sanity check of the definition). -/
theorem goodCyc_one_one : GoodCyc 1 1 := by
  intro g P hP _ hcard
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < P.card)
  refine ⟨fun _ => p, fun _ => hp, ?_⟩
  intro ε hε hsum
  rw [Fin.sum_univ_one] at hsum
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rcases hε 0 with e | e | e
  · rw [e] at hsum
    exact absurd ((Int.dvd_neg).1 (by simpa using hsum)) (hP p hp)
  · exact e
  · rw [e] at hsum
    exact absurd (by simpa using hsum) (hP p hp)

/-- **Conditional result.**  If for every `j ≥ 4` and every modulus, any `2 ^ j` residues (nonzero,
no two equal or opposite) contain `j + 1` with no signed relation, then `⌊log₂ n⌋ ≤ f n` for all
`n`.  (The hypothesis is stronger than the odd statement and is not known to be true.) -/
theorem erdos_963_of_goodCyc (h : ∀ j, 4 ≤ j → GoodCyc (2 ^ j) (j + 1)) (n : ℕ) :
    Nat.log 2 n ≤ f n :=
  erdos_963_of_goodOdd (fun j hj => (h j hj).goodOdd) n

end Erdos963
