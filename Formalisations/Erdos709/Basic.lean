/-
Erdős Problem 709 (https://www.erdosproblems.com/709): lower bounds from "line configurations".

The problem is OPEN.  This file does not solve it; it proves a new lower bound.

The problem.  Let `f n` be the least `c` such that for every set `A` of `n` integers, all at
least 2, every block of at least `c * max A` consecutive integers contains distinct numbers
`x_a` (`a ∈ A`) with `a ∣ x_a`.  Erdős and Surányi proved `(log n)^c ≪ f n ≪ √n` and asked for
good bounds.  The definitions `window`, `HasDistinctMultiples`, `IsAdmissible` and `f` below are
copied from the statement of the problem in the `formal-conjectures` library, so that the
theorems here are about exactly that statement.

The method.  A *line configuration* is a finite set `L` of pairs `(X, E)` of natural numbers
(think of the line `t ↦ X + t * E`: intercept `X`, slope `E`) with pairwise distinct slopes.
Its *slice* at time `t` is the set of positions `X + t * E`.  `points L r` is the total number
of positions over the times `t = 1, …, r`.

Main theorem (`le_f_of_lines`).  If `points L r < |L|` and `points L r < n`, then
`r + 1 ≤ f n`.

Proof idea.  Take `Λ = B!` where `B` bounds the slopes, and a large `m ≡ 1 (mod Λ)`.  The
numbers `m + Λ * E`, one for each line, are pairwise coprime, so by the Chinese remainder
theorem there is `k` with `(m + Λ * E) ∣ k + Λ * X` for every line.  In the block of integers
strictly between `k + Λ * Xmax` and `k + (r + 1) * m`, the multiples of `m + Λ * E` are exactly
the numbers `k + t * m + Λ * (X + t * E)` with `1 ≤ t ≤ r`: they sit in `r` clusters, and
inside cluster `t` the multiple belonging to a line is at the position of that line in slice
`t`.  So all the multiples of all the `|L|` generators lie in a set of at most `points L r`
integers, and no choice of distinct multiples exists.  The block has length close to
`(r + 1) * m`, while the largest generator is `m + Λ * B`, which is close to `m`.

See `README.md` in this folder for a plain-language account.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Erdos709

open Finset

/-! ### The problem (definitions as in the `formal-conjectures` statement) -/

/-- The block of `length` consecutive positive integers immediately after `start`. -/
def window (start length : ℕ) : Finset ℕ := Finset.Icc (start + 1) (start + length)

/-- A block contains distinct multiples of all elements of `A`. -/
def HasDistinctMultiples (A : Finset ℕ) (start length : ℕ) : Prop :=
  ∃ choice : ℕ → ℕ,
    Set.InjOn choice (A : Set ℕ) ∧
    ∀ a ∈ A, choice a ∈ window start length ∧ a ∣ choice a

/-- `IsAdmissible n c`: for every set `A` of `n` integers, all at least 2, every block of at
least `c * max A` consecutive positive integers contains distinct multiples of the elements
of `A`. -/
def IsAdmissible (n : ℕ) (c : ℝ) : Prop :=
  ∀ A : Finset ℕ, A.card = n → (∀ a ∈ A, 2 ≤ a) →
    ∀ start length : ℕ, c * ((A.sup id : ℕ) : ℝ) ≤ (length : ℝ) →
      HasDistinctMultiples A start length

/-- `f n` is the infimum of the admissible `c`: the function of Erdős Problem 709. -/
noncomputable def f (n : ℕ) : ℝ := sInf {c : ℝ | IsAdmissible n c}

/-! ### Line configurations -/

/-- The position at time `t` of the line `p = (intercept, slope)`. -/
def val (t : ℕ) (p : ℕ × ℕ) : ℕ := p.1 + t * p.2

/-- The set of positions of the lines of `L` at time `t`. -/
def slice (L : Finset (ℕ × ℕ)) (t : ℕ) : Finset ℕ := L.image (val t)

/-- The total number of positions of the lines of `L` over the times `1, …, r`. -/
def points (L : Finset (ℕ × ℕ)) (r : ℕ) : ℕ := ∑ t ∈ Finset.Icc 1 r, (slice L t).card

lemma points_mono {L L' : Finset (ℕ × ℕ)} (h : L' ⊆ L) (r : ℕ) : points L' r ≤ points L r :=
  Finset.sum_le_sum (fun _ _ => Finset.card_le_card (Finset.image_subset_image h))

/-! ### The generators are pairwise coprime -/

private lemma coprime_gen_aux {B K e d : ℕ} (hd0 : 0 < d) (hd : e + d ≤ B) :
    Nat.Coprime (B.factorial * K + 1 + B.factorial * e)
      (B.factorial * K + 1 + B.factorial * (e + d)) := by
  by_contra hcop
  obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
  have h3 : B.factorial * K + 1 + B.factorial * (e + d)
      = (B.factorial * K + 1 + B.factorial * e) + B.factorial * d := by ring
  rw [h3] at h2
  have h4 : p ∣ B.factorial * d := (Nat.dvd_add_right h1).mp h2
  have h5 : p ∣ B.factorial := by
    rcases (Nat.Prime.dvd_mul hp).mp h4 with h | h
    · exact h
    · exact (Nat.Prime.dvd_factorial hp).mpr ((Nat.le_of_dvd hd0 h).trans (by omega))
  have h6 : B.factorial * K + 1 + B.factorial * e = B.factorial * (K + e) + 1 := by ring
  rw [h6] at h1
  have h7 : p ∣ 1 := (Nat.dvd_add_right (Dvd.dvd.mul_right h5 _)).mp h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h7)

/-- With `Λ = B!` and `m = Λ * K + 1`, the numbers `m + Λ * e` for distinct `e ≤ B` are pairwise
coprime: a common prime factor would divide `Λ * (e' - e)`, hence `Λ`, hence `m - 1` and `m`. -/
lemma coprime_gen {B K e e' : ℕ} (he : e ≤ B) (he' : e' ≤ B) (hne : e ≠ e') :
    Nat.Coprime (B.factorial * K + 1 + B.factorial * e)
      (B.factorial * K + 1 + B.factorial * e') := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact coprime_gen_aux (d := d + 1) (Nat.succ_pos _) (by omega)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact (coprime_gen_aux (d := d + 1) (Nat.succ_pos _) (by omega)).symm

/-! ### Where the multiples of a generator are -/

/-- If `m + Λ * E` divides `k + Λ * X`, then every multiple `x` of `m + Λ * E` strictly between
`k + Λ * Xm` and `k + (r + 1) * m` is of the form `k + t * m + Λ * (X + t * E)` with
`1 ≤ t ≤ r`. -/
lemma multiple_in_window {Λ m k X E Xm r x : ℕ}
    (hdiv : (m + Λ * E) ∣ k + Λ * X) (hX : X ≤ Xm)
    (hx : (m + Λ * E) ∣ x) (hlo : k + Λ * Xm + 1 ≤ x)
    (hhi : x + (Λ * Xm + 1) ≤ k + Λ * Xm + (r + 1) * m) :
    ∃ t, 1 ≤ t ∧ t ≤ r ∧ k + t * m + Λ * (X + t * E) = x := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hdiv
  have hΛX : Λ * X ≤ Λ * Xm := Nat.mul_le_mul_left _ hX
  have hab : b < a := by
    by_contra h
    have h1 : (m + Λ * E) * a ≤ (m + Λ * E) * b := Nat.mul_le_mul_left _ (not_lt.mp h)
    omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have h2 : (m + Λ * E) * (b + t + 1) = (m + Λ * E) * b + (t + 1) * (m + Λ * E) := by ring
  refine ⟨t + 1, by omega, ?_, ?_⟩
  · by_contra h
    have ht : r + 1 ≤ t + 1 := by omega
    have h1 : (r + 1) * m ≤ (t + 1) * (m + Λ * E) := Nat.mul_le_mul ht (Nat.le_add_right _ _)
    omega
  · rw [ha, h2, ← hb]; ring

/-! ### The bad window -/

/-- The heart of the construction.  Let `L` be a set of lines with distinct slopes whose slices
at the times `1, …, r` have fewer than `|L|` points in total.  If the numbers `m + Λ * E`
(`E` a slope of `L`) are pairwise coprime, then there is a block of
`(r + 1) * m - (Λ * Xm + 1)` consecutive integers in which no set containing all of these
numbers has distinct multiples. -/
theorem exists_bad_window (L : Finset (ℕ × ℕ)) (r Xm Λ m : ℕ)
    (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)))
    (hXm : ∀ p ∈ L, p.1 ≤ Xm) (hΛ : 0 < Λ) (hm : 0 < m)
    (hcop : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → Nat.Coprime (m + Λ * p.2) (m + Λ * q.2))
    (hpts : points L r < L.card) :
    ∃ k : ℕ, ∀ A : Finset ℕ, L.image (fun p => m + Λ * p.2) ⊆ A →
      ¬ HasDistinctMultiples A (k + Λ * Xm) ((r + 1) * m - (Λ * Xm + 1)) := by
  classical
  have hjpos : ∀ p ∈ L, m + Λ * p.2 ≠ 0 := fun p _ => by omega
  have hcop' : Set.Pairwise (L : Set (ℕ × ℕ))
      (Function.onFun Nat.Coprime (fun p : ℕ × ℕ => m + Λ * p.2)) :=
    fun p hp q hq hpq => hcop p hp q hq hpq
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset
    (fun p : ℕ × ℕ => (m + Λ * p.2 - 1) * (Λ * p.1)) (fun p => m + Λ * p.2) L hjpos hcop'
  have hdiv : ∀ p ∈ L, (m + Λ * p.2) ∣ k + Λ * p.1 := by
    intro p hp
    have h1 : k ≡ (m + Λ * p.2 - 1) * (Λ * p.1) [MOD (m + Λ * p.2)] := hk p hp
    have h2 := h1.add_right (Λ * p.1)
    have h3 : (m + Λ * p.2 - 1) * (Λ * p.1) + Λ * p.1 = (m + Λ * p.2) * (Λ * p.1) := by
      have h4 : m + Λ * p.2 - 1 + 1 = m + Λ * p.2 := by omega
      calc (m + Λ * p.2 - 1) * (Λ * p.1) + Λ * p.1
          = (m + Λ * p.2 - 1 + 1) * (Λ * p.1) := by ring
        _ = (m + Λ * p.2) * (Λ * p.1) := by rw [h4]
    rw [h3] at h2
    exact (Nat.modEq_zero_iff_dvd).mp
      (h2.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  refine ⟨k, fun A hA hH => ?_⟩
  obtain ⟨choice, hci, hc⟩ := hH
  let Marked : Finset ℕ :=
    (Finset.Icc 1 r).biUnion (fun t => (slice L t).image (fun v => k + t * m + Λ * v))
  have hcard : Marked.card ≤ points L r :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun t _ => Finset.card_image_le))
  have hmem : ∀ p ∈ L, m + Λ * p.2 ∈ A := fun p hp =>
    hA (Finset.mem_image_of_mem (fun p : ℕ × ℕ => m + Λ * p.2) hp)
  have hmap : ∀ p ∈ L, choice (m + Λ * p.2) ∈ Marked := by
    intro p hp
    obtain ⟨hw, hd⟩ := hc _ (hmem p hp)
    simp only [window, Finset.mem_Icc] at hw
    have hhi : choice (m + Λ * p.2) + (Λ * Xm + 1) ≤ k + Λ * Xm + (r + 1) * m := by omega
    obtain ⟨t, ht1, htr, hx⟩ := multiple_in_window (hdiv p hp) (hXm p hp) hd hw.1 hhi
    exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, htr⟩,
      Finset.mem_image.mpr ⟨val t p, Finset.mem_image_of_mem _ hp, hx⟩⟩
  have hinj' : Set.InjOn (fun p : ℕ × ℕ => choice (m + Λ * p.2)) (L : Set (ℕ × ℕ)) := by
    intro p hp q hq h
    have h1 : m + Λ * p.2 = m + Λ * q.2 := hci (hmem p hp) (hmem q hq) h
    exact hinj hp hq (Nat.eq_of_mul_eq_mul_left hΛ (Nat.add_left_cancel h1))
  have h := Finset.card_le_card_of_injOn _ hmap hinj'
  omega

/-! ### Consequences for admissible constants -/

lemma isAdmissible_mono {n : ℕ} {c c' : ℝ} (h : c ≤ c') (hc : IsAdmissible n c) :
    IsAdmissible n c' := by
  intro A hA h2 start length hlen
  exact hc A hA h2 start length
    ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans hlen)

private theorem not_isAdmissible_of_lines_aux (L : Finset (ℕ × ℕ)) (r n : ℕ)
    (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ))) (hpts : points L r < L.card)
    (hn : L.card ≤ n) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < r + 1) : ¬ IsAdmissible n c := by
  classical
  intro hadm
  obtain ⟨B, hB⟩ : ∃ B, ∀ p ∈ L, p.2 ≤ B :=
    ⟨L.sup Prod.snd, fun p hp => Finset.le_sup (f := Prod.snd) hp⟩
  obtain ⟨Xm, hXm⟩ : ∃ Xm, ∀ p ∈ L, p.1 ≤ Xm :=
    ⟨L.sup Prod.fst, fun p hp => Finset.le_sup (f := Prod.fst) hp⟩
  obtain ⟨Λ, hΛdef⟩ : ∃ Λ, Λ = B.factorial := ⟨_, rfl⟩
  have hΛpos : 0 < Λ := hΛdef ▸ Nat.factorial_pos B
  have hδ : 0 < (r : ℝ) + 1 - c := by linarith
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge
    ((c * ((Λ : ℝ) * B) + (Λ : ℝ) * Xm + 1) / ((r : ℝ) + 1 - c))
  obtain ⟨K, hKdef⟩ : ∃ K, K = max K₀ (max Xm (n + 1)) := ⟨_, rfl⟩
  have hK0 : K₀ ≤ K := hKdef ▸ le_max_left _ _
  have hKX : Xm ≤ K := hKdef ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hKn : n + 1 ≤ K := hKdef ▸ (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨m, hmdef⟩ : ∃ m, m = Λ * K + 1 := ⟨_, rfl⟩
  have hKm : K < m := by
    have : K ≤ Λ * K := Nat.le_mul_of_pos_left K hΛpos
    omega
  have hcop : ∀ p ∈ L, ∀ q ∈ L, p ≠ q → Nat.Coprime (m + Λ * p.2) (m + Λ * q.2) := by
    intro p hp q hq hpq
    subst hmdef hΛdef
    exact coprime_gen (hB p hp) (hB q hq) (fun h => hpq (hinj hp hq h))
  obtain ⟨k, hk⟩ := exists_bad_window L r Xm Λ m hinj hXm hΛpos (by omega) hcop hpts
  -- the set: the generators, padded with small numbers
  let G : Finset ℕ := L.image (fun p => m + Λ * p.2)
  let P : Finset ℕ := Finset.Icc 2 (n - L.card + 1)
  have hG_card : G.card = L.card := by
    refine Finset.card_image_of_injOn (fun p hp q hq h => ?_)
    exact hinj hp hq (Nat.eq_of_mul_eq_mul_left hΛpos (Nat.add_left_cancel h))
  have hP_card : P.card = n - L.card := by
    simp only [P, Nat.card_Icc]; omega
  have hG_ge : ∀ x ∈ G, m ≤ x := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.le_add_right _ _
  have hG_le : ∀ x ∈ G, x ≤ m + Λ * B := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hB p hp)) _
  have hP_mem : ∀ x ∈ P, 2 ≤ x ∧ x ≤ n + 1 := by
    intro x hx
    have := Finset.mem_Icc.mp hx
    omega
  have hdisj : Disjoint G P := by
    refine Finset.disjoint_left.mpr (fun x hxG hxP => ?_)
    have := hG_ge x hxG
    have := hP_mem x hxP
    omega
  have hA_card : (G ∪ P).card = n := by
    rw [Finset.card_union_of_disjoint hdisj, hG_card, hP_card]; omega
  have hA2 : ∀ a ∈ G ∪ P, 2 ≤ a := by
    intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · have := hG_ge a h; omega
    · exact (hP_mem a h).1
  have hsup : (G ∪ P).sup id ≤ m + Λ * B := by
    refine Finset.sup_le (fun a ha => ?_)
    rcases Finset.mem_union.mp ha with h | h
    · exact hG_le a h
    · have := hP_mem a h
      show a ≤ m + Λ * B
      omega
  have hle : Λ * Xm + 1 ≤ (r + 1) * m := by
    have h1 : Λ * Xm ≤ Λ * K := Nat.mul_le_mul_left _ hKX
    have h2 : m ≤ (r + 1) * m := Nat.le_mul_of_pos_left m (Nat.succ_pos r)
    omega
  have hlen : c * (((G ∪ P).sup id : ℕ) : ℝ)
      ≤ (((r + 1) * m - (Λ * Xm + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hle]
    push_cast
    have h1 : c * (((G ∪ P).sup id : ℕ) : ℝ) ≤ c * ((m : ℝ) + Λ * B) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hsup) hc0
    have h2 : c * ((Λ : ℝ) * B) + (Λ : ℝ) * Xm + 1 ≤ K₀ * ((r : ℝ) + 1 - c) :=
      (div_le_iff₀ hδ).mp hK₀
    have h3 : (K₀ : ℝ) ≤ m := by exact_mod_cast (hK0.trans hKm.le)
    have h4 : (K₀ : ℝ) * ((r : ℝ) + 1 - c) ≤ (m : ℝ) * ((r : ℝ) + 1 - c) :=
      mul_le_mul_of_nonneg_right h3 hδ.le
    nlinarith [h1, h2, h4]
  exact hk (G ∪ P) Finset.subset_union_left (hadm (G ∪ P) hA_card hA2 _ _ hlen)

/-- **Lower bounds from line configurations.**  Let `L` be a finite set of lines
`(intercept, slope)` with pairwise distinct slopes, whose slices at the times `1, …, r` have
fewer than `|L|` points in total, and fewer than `n`.  Then no `c < r + 1` is admissible for
sets of `n` integers. -/
theorem not_isAdmissible_of_lines (L : Finset (ℕ × ℕ)) (r n : ℕ)
    (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ))) (hpts : points L r < L.card)
    (hn : points L r < n) (c : ℝ) (hc : c < r + 1) : ¬ IsAdmissible n c := by
  classical
  intro hadm
  have hadm' : IsAdmissible n (max c 0) := isAdmissible_mono (le_max_left _ _) hadm
  have hc' : max c 0 < (r : ℝ) + 1 := max_lt hc (by positivity)
  rcases le_or_gt L.card n with h | h
  · exact not_isAdmissible_of_lines_aux L r n hinj hpts h _ (le_max_right _ _) hc' hadm'
  · obtain ⟨L', hL', hcard⟩ := Finset.exists_subset_card_eq h.le
    refine not_isAdmissible_of_lines_aux L' r n (hinj.mono (by exact_mod_cast hL')) ?_
      hcard.le _ (le_max_right _ _) hc' hadm'
    calc points L' r ≤ points L r := points_mono hL' r
      _ < n := hn
      _ = L'.card := hcard.symm

/-! ### `n` is admissible, so `f n` is an infimum of a nonempty set -/

private lemma exists_choice (A : Finset ℕ) : ∀ (start length : ℕ),
    (∀ a ∈ A, 0 < a ∧ A.card * a ≤ length) → HasDistinctMultiples A start length := by
  classical
  induction A using Finset.induction_on with
  | empty => intro start length _; exact ⟨id, by simp, by simp⟩
  | insert a s ha ih =>
    intro start length h
    have hcard : (insert a s).card = s.card + 1 := Finset.card_insert_of_notMem ha
    obtain ⟨choice, hinj, hch⟩ := ih start length (fun b hb => by
      obtain ⟨hb0, hb1⟩ := h b (Finset.mem_insert_of_mem hb)
      refine ⟨hb0, le_trans (Nat.mul_le_mul_right b ?_) hb1⟩
      rw [hcard]; exact Nat.le_succ _)
    obtain ⟨ha0, ha1⟩ := h a (Finset.mem_insert_self a s)
    rw [hcard] at ha1
    let T : Finset ℕ := (Finset.range (s.card + 1)).image (fun i => a * (start / a + 1 + i))
    have hT : T.card = s.card + 1 := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro i i' hii
      have := Nat.eq_of_mul_eq_mul_left ha0 hii
      omega
    have hlt : (s.image choice).card < T.card := by
      rw [hT]; exact Nat.lt_succ_of_le Finset.card_image_le
    obtain ⟨x, hxT, hxs⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxT
    rw [Finset.mem_range] at hi
    refine ⟨Function.update choice a (a * (start / a + 1 + i)), ?_, ?_⟩
    · intro u hu v hv huv
      have hu' : u = a ∨ u ∈ s := Finset.mem_insert.mp hu
      have hv' : v = a ∨ v ∈ s := Finset.mem_insert.mp hv
      by_cases hua : u = a
      · by_cases hva : v = a
        · rw [hua, hva]
        · exfalso
          rw [hua, Function.update_self, Function.update_of_ne hva] at huv
          exact hxs (Finset.mem_image.mpr ⟨v, hv'.resolve_left hva, huv.symm⟩)
      · by_cases hva : v = a
        · exfalso
          rw [hva, Function.update_self, Function.update_of_ne hua] at huv
          exact hxs (Finset.mem_image.mpr ⟨u, hu'.resolve_left hua, huv⟩)
        · rw [Function.update_of_ne hua, Function.update_of_ne hva] at huv
          exact hinj (hu'.resolve_left hua) (hv'.resolve_left hva) huv
    · intro b hb
      by_cases hba : b = a
      · rw [hba, Function.update_self]
        refine ⟨?_, dvd_mul_right _ _⟩
        simp only [window, Finset.mem_Icc]
        have h1 : start < a * (start / a + 1) := Nat.lt_mul_div_succ start ha0
        have h2 : a * (start / a) ≤ start := Nat.mul_div_le start a
        have h3 : a * (start / a + 1 + i) = a * (start / a) + a * (1 + i) := by ring
        have h4 : a * (1 + i) ≤ a * (s.card + 1) := Nat.mul_le_mul_left _ (by omega)
        have h5 : a * (start / a + 1 + i) = a * (start / a + 1) + a * i := by ring
        have h6 : a * (s.card + 1) = (s.card + 1) * a := Nat.mul_comm _ _
        constructor
        · omega
        · omega
      · rw [Function.update_of_ne hba]
        exact hch b ((Finset.mem_insert.mp hb).resolve_left hba)

/-- The constant `n` is admissible for sets of `n` integers: a block of `n * max A` consecutive
integers contains at least `n` multiples of each element of `A`, so distinct multiples can be
chosen one element at a time. -/
theorem isAdmissible_self (n : ℕ) : IsAdmissible n n := by
  intro A hA h2 start length hlen
  have hlen' : n * A.sup id ≤ length := by exact_mod_cast hlen
  refine exists_choice A start length (fun a ha => ⟨by have := h2 a ha; omega, ?_⟩)
  rw [hA]
  exact (Nat.mul_le_mul_left n (Finset.le_sup (f := id) ha)).trans hlen'

/-- **Lower bounds for `f` from line configurations.**  If the lines of `L` have distinct slopes
and their slices at the times `1, …, r` have fewer than `|L|` points in total, then
`f n ≥ r + 1` for every `n` larger than that number of points. -/
theorem le_f_of_lines (L : Finset (ℕ × ℕ)) (r n : ℕ)
    (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ))) (hpts : points L r < L.card)
    (hn : points L r < n) : (r : ℝ) + 1 ≤ f n := by
  refine le_csInf ⟨n, isAdmissible_self n⟩ (fun c hc => ?_)
  by_contra h
  exact not_isAdmissible_of_lines L r n hinj hpts hn c (not_le.mp h) hc

/-- `f n ≥ 1` for every `n ≥ 1`. -/
theorem one_le_f {n : ℕ} (hn : 1 ≤ n) : 1 ≤ f n := by
  have h := le_f_of_lines {(0, 0)} 0 n (by simp) (by simp [points]) (by simp [points]; omega)
  simpa using h

end Erdos709
