/-
The "window conjecture" for Erdős Problem 488 (https://www.erdosproblems.com/488).

Notation as in `Basic.lean`: `A` is a finite set of positive integers, `B` is the set of
positive multiples of elements of `A`, and `cnt A x = |B ∩ [1, x]|`.

Computer experiments suggest the following strengthening of Erdős's conjecture.

  **Window conjecture.**  If `n ≥ max A`, then every run of `n + 1` consecutive positive
  integers contains at most `2 · |B ∩ [1, n]|` elements of `B`.

This is a CONJECTURE.  It is not proved here in general.  This file

* states it precisely (`Erdos488.WindowBound`, `Erdos488.WindowConjecture`);
* proves what it would give: the sharp form of Erdős's inequality whenever `n + 1` divides
  `m` (`WindowBound.sharp_of_dvd`), Erdős's inequality with `3` in place of `2` for every
  `m > n` (`WindowBound.three`, `WindowBound.erdos_three`,
  `erdos_488_three_of_windowConjecture`), and more precisely with `2 + 1/j` in place of `2`
  once `m ≥ j (n + 1)` (`WindowBound.two_add_inv`);
* proves the window bound itself in some cases:
  - for every window that contains a common multiple of all elements of `A`
    (`window_of_common_multiple`), hence for all windows as soon as `lcm A ≤ n + 1`
    (`windowBound_of_dvd`);
  - for all sets with at most three elements (`windowBound_singleton`, `windowBound_pair`,
    `windowBound_triple`, `windowBound_of_card_le_three`);
  - when at most three elements `a` of `A` satisfy `6a ≤ n`
    (`windowBound_of_card_filter_le_three`), in particular when `max A ≤ n < 6 · min A`
    (`windowBound_of_lt_six_mul`);
  - when every element of `A` has a common multiple in `[1, n]` with at most two other
    elements of `A` (`windowBound_of_partners`), in particular when no two elements of `A`
    have a common multiple in `[1, n]` (`windowBound_of_lcm`);
  - more generally, generators `a` with `n < 6a`, generators more than half of whose
    multiples up to `n` are divisible by no other generator, and generators with at most two
    such partners can be removed from `A` (`windowBound_of_sdiff`, `windowBound_of_good`,
    `windowBound_of_filter`, `windowBound_of_card_sdiff_le_three`).

In the proved cases the consequences hold unconditionally (`erdos_three_of_dvd`,
`sharp_of_dvd_of_dvd`, `sharp_of_card_filter_le_three_of_dvd`,
`erdos_488_three_of_card_filter_le_three`, `erdos_488_three_of_lt_six_mul`).

Everything is proved with no `sorry`.  Helper lemmas are in the namespace `Erdos488.Window`.
-/
import Formalisations.Erdos488.Basic

namespace Erdos488

open Finset

/-! Helper lemmas with generic names are put in the namespace `Erdos488.Window`, so that they
cannot clash with lemmas of other files of this folder.  The definitions and the main theorems
are in `Erdos488` itself. -/
namespace Window
end Window

open Window

/-! ### The statement -/

/-- `WindowBound A n` says: every run of `n + 1` consecutive positive integers
`t + 1, t + 2, ..., t + n + 1` contains at most `2 · |B ∩ [1, n]|` elements of `B`.

For `n ≥ max A` this is a **conjecture**, not a theorem (it is proved below only in special
cases).  Evidence: an exhaustive computer check of all sets `A ⊆ [2, 22]` with no element
dividing another and `lcm A ≤ 100000`, all `n` from `max A` to `6 · max A`, and all window
positions `t` (978,549 pairs `(A, n)`), found no failure.  Equality occurs for `A = {a}`,
`n = 2a - 1`.  (Without `n ≥ max A` it is false.) -/
def WindowBound (A : Finset ℕ) (n : ℕ) : Prop :=
  ∀ t : ℕ, cnt A (t + (n + 1)) ≤ cnt A t + 2 * cnt A n

/-- The window conjecture for all finite sets of positive integers.  This is an open
statement; this file proves special cases only. -/
def WindowConjecture : Prop :=
  ∀ (A : Finset ℕ) (n : ℕ), A.Nonempty → 0 ∉ A → (∀ a ∈ A, a ≤ n) → WindowBound A n

/-! ### Small facts about `cnt` -/

@[simp] theorem Window.cnt_zero (A : Finset ℕ) : cnt A 0 = 0 := by
  simp [cnt]

/-- Going one step further adds at most one element of `B`. -/
theorem Window.cnt_succ_le (A : Finset ℕ) (x : ℕ) : cnt A (x + 1) ≤ cnt A x + 1 := by
  unfold cnt
  calc ((Icc 1 (x + 1)).filter (fun c => ∃ a ∈ A, a ∣ c)).card
      ≤ (insert (x + 1) ((Icc 1 x).filter (fun c => ∃ a ∈ A, a ∣ c))).card := by
        apply card_le_card
        intro c hc
        simp only [mem_filter, mem_Icc, mem_insert] at hc ⊢
        by_cases h : c = x + 1
        · exact Or.inl h
        · exact Or.inr ⟨⟨hc.1.1, by omega⟩, hc.2⟩
    _ ≤ ((Icc 1 x).filter (fun c => ∃ a ∈ A, a ∣ c)).card + 1 := card_insert_le _ _

/-- Translating by a common multiple `y` of `A`: the elements of `B` in `(y, y + d]` are the
elements of `B` in `[1, d]` shifted by `y`. -/
theorem Window.cnt_add_le_of_dvd {A : Finset ℕ} {y : ℕ} (hy : ∀ a ∈ A, a ∣ y) (d : ℕ) :
    cnt A (y + d) ≤ cnt A y + cnt A d := by
  unfold cnt
  calc ((Icc 1 (y + d)).filter (fun c => ∃ a ∈ A, a ∣ c)).card
      ≤ ((Icc 1 y).filter (fun c => ∃ a ∈ A, a ∣ c) ∪
          ((Icc 1 d).filter (fun c => ∃ a ∈ A, a ∣ c)).image (fun c => y + c)).card := by
        apply card_le_card
        intro c hc
        simp only [mem_filter, mem_Icc, mem_union, mem_image] at hc ⊢
        obtain ⟨⟨hc1, hc2⟩, a, ha, hac⟩ := hc
        by_cases h : c ≤ y
        · exact Or.inl ⟨⟨hc1, h⟩, a, ha, hac⟩
        · right
          refine ⟨c - y, ⟨⟨by omega, by omega⟩, a, ha, ?_⟩, by omega⟩
          exact Nat.dvd_sub hac (hy a ha)
    _ ≤ ((Icc 1 y).filter (fun c => ∃ a ∈ A, a ∣ c)).card +
          ((Icc 1 d).filter (fun c => ∃ a ∈ A, a ∣ c)).card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

/-- Reflecting in a common multiple `x + d + 1` of `A`: the elements of `B` in `(x, x + d]`
are mirror images of elements of `B` in `[1, d]`. -/
theorem Window.cnt_add_le_of_dvd_succ {A : Finset ℕ} {x d : ℕ} (hy : ∀ a ∈ A, a ∣ x + d + 1) :
    cnt A (x + d) ≤ cnt A x + cnt A d := by
  unfold cnt
  calc ((Icc 1 (x + d)).filter (fun c => ∃ a ∈ A, a ∣ c)).card
      ≤ ((Icc 1 x).filter (fun c => ∃ a ∈ A, a ∣ c) ∪
          ((Icc 1 d).filter (fun c => ∃ a ∈ A, a ∣ c)).image (fun c => x + d + 1 - c)).card := by
        apply card_le_card
        intro c hc
        simp only [mem_filter, mem_Icc, mem_union, mem_image] at hc ⊢
        obtain ⟨⟨hc1, hc2⟩, a, ha, hac⟩ := hc
        by_cases h : c ≤ x
        · exact Or.inl ⟨⟨hc1, h⟩, a, ha, hac⟩
        · right
          refine ⟨x + d + 1 - c, ⟨⟨by omega, by omega⟩, a, ha, ?_⟩, by omega⟩
          exact Nat.dvd_sub (hy a ha) hac
    _ ≤ ((Icc 1 x).filter (fun c => ∃ a ∈ A, a ∣ c)).card +
          ((Icc 1 d).filter (fun c => ∃ a ∈ A, a ∣ c)).card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

/-- If `2x ≤ n` and `A` has an element `a ≤ n`, then `B` has an element in `(x, n]`. -/
theorem Window.cnt_succ_le_of_two_mul_le {A : Finset ℕ} {a n x : ℕ} (ha : a ∈ A) (ha0 : 0 < a)
    (han : a ≤ n) (hx : 2 * x ≤ n) : cnt A x + 1 ≤ cnt A n := by
  obtain ⟨z, hz1, hz2, hz3⟩ : ∃ z, x < z ∧ z ≤ n ∧ a ∣ z := by
    by_cases h : x < a
    · exact ⟨a, h, han, dvd_refl a⟩
    · refine ⟨a * (n / a), ?_, Nat.mul_div_le n a, Dvd.intro _ rfl⟩
      have h1 := Nat.lt_mul_div_succ n ha0
      have h2 : a * (n / a + 1) = a * (n / a) + a := Nat.mul_succ _ _
      omega
  unfold cnt
  calc ((Icc 1 x).filter (fun c => ∃ a ∈ A, a ∣ c)).card + 1
      = (insert z ((Icc 1 x).filter (fun c => ∃ a ∈ A, a ∣ c))).card := by
        rw [card_insert_of_notMem]
        simp only [mem_filter, mem_Icc, not_and]
        intro h
        omega
    _ ≤ ((Icc 1 n).filter (fun c => ∃ a ∈ A, a ∣ c)).card := by
        apply card_le_card
        intro c hc
        simp only [mem_insert, mem_filter, mem_Icc] at hc ⊢
        rcases hc with rfl | ⟨⟨h1, h2⟩, h3⟩
        · exact ⟨⟨by omega, hz2⟩, a, ha, hz3⟩
        · exact ⟨⟨h1, by omega⟩, h3⟩

/-! ### What the window bound would give -/

/-- Chaining `j` windows after an initial stretch of length `r`. -/
theorem WindowBound.cnt_add_mul_le {A : Finset ℕ} {n : ℕ} (h : WindowBound A n) (r j : ℕ) :
    cnt A (r + j * (n + 1)) ≤ cnt A r + 2 * j * cnt A n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : r + (j + 1) * (n + 1) = r + j * (n + 1) + (n + 1) := by ring
    rw [e]
    calc cnt A (r + j * (n + 1) + (n + 1))
        ≤ cnt A (r + j * (n + 1)) + 2 * cnt A n := h (r + j * (n + 1))
      _ ≤ cnt A r + 2 * j * cnt A n + 2 * cnt A n := Nat.add_le_add_right ih _
      _ = cnt A r + 2 * (j + 1) * cnt A n := by ring

/-- The first `j` windows together contain at most `2 j · |B ∩ [1, n]|` elements of `B`.
Letting `j → ∞`, this says that the density of `B` is at most `2 |B ∩ [1, n]| / (n + 1)`. -/
theorem WindowBound.cnt_mul_le {A : Finset ℕ} {n : ℕ} (h : WindowBound A n) (j : ℕ) :
    cnt A (j * (n + 1)) ≤ 2 * j * cnt A n := by
  have := h.cnt_add_mul_le 0 j
  simpa using this

/-- **The window bound gives the sharp form of Erdős's inequality whenever `n + 1`
divides `m`.** -/
theorem WindowBound.sharp_of_dvd {A : Finset ℕ} {n m : ℕ} (h : WindowBound A n)
    (hm : (n + 1) ∣ m) : Sharp A n m := by
  obtain ⟨j, rfl⟩ := hm
  unfold Sharp
  have h1 := h.cnt_mul_le j
  rw [Nat.mul_comm (n + 1) j]
  calc cnt A (j * (n + 1)) * (n + 1) ≤ 2 * j * cnt A n * (n + 1) :=
        Nat.mul_le_mul_right _ h1
    _ = 2 * (j * (n + 1)) * cnt A n := by ring

/-- **The window bound gives Erdős's inequality with `3` in place of `2`, for every
`m > n`**, in the sharp form `|B ∩ [1,m]| · (n+1) ≤ 3 · m · |B ∩ [1,n]|`. -/
theorem WindowBound.three {A : Finset ℕ} {n m : ℕ} (h : WindowBound A n) (hnm : n < m) :
    cnt A m * (n + 1) ≤ 3 * m * cnt A n := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r ≤ n ∧ m = r + j * (n + 1) :=
    ⟨m / (n + 1), m % (n + 1), Nat.lt_succ_iff.mp (Nat.mod_lt m (Nat.succ_pos n)),
      (Nat.mod_add_div' m (n + 1)).symm⟩
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      simp at hnm
      omega
    · exact h0
  have h1 := h.cnt_add_mul_le r j
  have h2 : cnt A r ≤ cnt A n := cnt_mono A hr
  have h3 : cnt A n ≤ j * cnt A n := Nat.le_mul_of_pos_left _ hj
  have h4 : cnt A (r + j * (n + 1)) ≤ 3 * j * cnt A n := by linarith
  calc cnt A (r + j * (n + 1)) * (n + 1) ≤ 3 * j * cnt A n * (n + 1) :=
        Nat.mul_le_mul_right _ h4
    _ = 3 * (j * (n + 1)) * cnt A n := by ring
    _ ≤ 3 * (r + j * (n + 1)) * cnt A n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- A finer version: once `m ≥ j (n + 1)`, the window bound gives the constant `2 + 1/j`, that
is, `|B ∩ [1,m]| · (n+1) · j ≤ (2j + 1) · m · |B ∩ [1,n]|`.  So the constant tends to `2` as
`m / n` grows.  (`WindowBound.three` is the case `j = 1`.) -/
theorem WindowBound.two_add_inv {A : Finset ℕ} {n m j : ℕ} (h : WindowBound A n)
    (hjm : j * (n + 1) ≤ m) : cnt A m * (n + 1) * j ≤ (2 * j + 1) * m * cnt A n := by
  have hjj : j ≤ m / (n + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr hjm
  obtain ⟨j', r, hr, hjj', rfl⟩ : ∃ j' r, r ≤ n ∧ j ≤ j' ∧ m = r + j' * (n + 1) :=
    ⟨m / (n + 1), m % (n + 1), Nat.lt_succ_iff.mp (Nat.mod_lt m (Nat.succ_pos n)), hjj,
      (Nat.mod_add_div' m (n + 1)).symm⟩
  have h1 := h.cnt_add_mul_le r j'
  have h2 : cnt A r ≤ cnt A n := cnt_mono A hr
  have h4 : cnt A (r + j' * (n + 1)) ≤ (2 * j' + 1) * cnt A n := by linarith
  have h5 : (2 * j' + 1) * j ≤ (2 * j + 1) * j' := by linarith
  calc cnt A (r + j' * (n + 1)) * (n + 1) * j
      ≤ (2 * j' + 1) * cnt A n * (n + 1) * j :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
    _ = (2 * j' + 1) * j * ((n + 1) * cnt A n) := by ring
    _ ≤ (2 * j + 1) * j' * ((n + 1) * cnt A n) := Nat.mul_le_mul_right _ h5
    _ = (2 * j + 1) * (j' * (n + 1)) * cnt A n := by ring
    _ ≤ (2 * j + 1) * (r + j' * (n + 1)) * cnt A n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

/-- The same in the form of Erdős's question: `|B ∩ [1,m]| / m < 3 · |B ∩ [1,n]| / n`. -/
theorem WindowBound.erdos_three {A : Finset ℕ} {a n m : ℕ} (h : WindowBound A n) (ha : a ∈ A)
    (ha0 : 0 < a) (han : a ≤ n) (hnm : n < m) :
    (cnt A m : ℚ) / m < 3 * (cnt A n : ℚ) / n := by
  have hn : 0 < n := lt_of_lt_of_le ha0 han
  have hm : 0 < m := lt_trans hn hnm
  have hcn : 0 < cnt A n := cnt_pos ha ha0 han
  have hcm : 0 < cnt A m := lt_of_lt_of_le hcn (cnt_mono A hnm.le)
  have key : cnt A m * n < 3 * cnt A n * m := by
    calc cnt A m * n < cnt A m * (n + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hcm
      _ ≤ 3 * m * cnt A n := h.three hnm
      _ = 3 * cnt A n * m := by ring
  rw [div_lt_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hn)]
  exact_mod_cast key

/-- **If the window conjecture is true, then Erdős's inequality holds with `3` in place of
`2`**, in the form of the `formal-conjectures` statement of Problem 488. -/
theorem erdos_488_three_of_windowConjecture (H : WindowConjecture) :
    ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        3 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA h0 _ n m hnm hmax
  have hmax' := le_of_max_le hmax
  have hW := H A n hA h0 hmax'
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have := hW.erdos_three ha ha0 (hmax' a ha) hnm
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

/-- If the window conjecture is true, then the sharp form of Erdős's inequality holds
whenever `n + 1` divides `m`. -/
theorem sharp_of_windowConjecture (H : WindowConjecture) {A : Finset ℕ} (h0 : 0 ∉ A)
    {n m : ℕ} (hmax : ∀ a ∈ A, a ≤ n) (hm : (n + 1) ∣ m) : Sharp A n m := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact sharp_empty n m
  · exact (H A n hA h0 hmax).sharp_of_dvd hm

/-! ### Cases where the window bound is proved -/

/-- **Windows through a common multiple.**  If the window `t + 1, ..., t + n + 1` contains a
common multiple `y` of all elements of `A`, it contains at most `2 · |B ∩ [1, n]|` elements
of `B`.  (Reflect the part of the window below `y`, and translate the part above `y`, into
`[1, n]`.) -/
theorem window_of_common_multiple {A : Finset ℕ} {a n t y : ℕ} (ha : a ∈ A) (ha0 : 0 < a)
    (han : a ≤ n) (hy : ∀ b ∈ A, b ∣ y) (hty : t < y) (hyt : y ≤ t + (n + 1)) :
    cnt A (t + (n + 1)) ≤ cnt A t + 2 * cnt A n := by
  -- `j` elements of the window lie below `y`, and `n - j` above
  obtain ⟨j, rfl⟩ : ∃ j, y = t + j + 1 := ⟨y - t - 1, by omega⟩
  have hj : j ≤ n := by omega
  -- the part above `y`
  have h1 : cnt A (t + (n + 1)) ≤ cnt A (t + j + 1) + cnt A (n - j) := by
    have := cnt_add_le_of_dvd hy (n - j)
    rwa [show t + j + 1 + (n - j) = t + (n + 1) by omega] at this
  -- the point `y` itself
  have h2 : cnt A (t + j + 1) ≤ cnt A (t + j) + 1 := cnt_succ_le A (t + j)
  -- the part below `y`
  have h3 : cnt A (t + j) ≤ cnt A t + cnt A j := cnt_add_le_of_dvd_succ hy
  -- one of the two parts is short, so it misses the largest element of `B ∩ [1, n]`
  have h4 : cnt A j + cnt A (n - j) + 1 ≤ 2 * cnt A n := by
    by_cases h : 2 * j ≤ n
    · have e1 := cnt_succ_le_of_two_mul_le ha ha0 han h
      have e2 := cnt_mono A (Nat.sub_le n j)
      omega
    · have e1 := cnt_succ_le_of_two_mul_le ha ha0 han (show 2 * (n - j) ≤ n by omega)
      have e2 := cnt_mono A hj
      omega
  omega

/-- **The window bound holds as soon as `lcm A ≤ n + 1`.**  More precisely: if some positive
common multiple `L` of the elements of `A` satisfies `L ≤ n + 1`, then every window of length
`n + 1` contains a multiple of `L`, so the previous theorem applies to every window. -/
theorem windowBound_of_dvd {A : Finset ℕ} {a n L : ℕ} (ha : a ∈ A) (ha0 : 0 < a)
    (han : a ≤ n) (hL0 : 0 < L) (hL : ∀ b ∈ A, b ∣ L) (hLn : L ≤ n + 1) : WindowBound A n := by
  intro t
  refine window_of_common_multiple ha ha0 han (y := L * (t / L + 1)) ?_ ?_ ?_
  · intro b hb
    exact Dvd.dvd.mul_right (hL b hb) _
  · exact Nat.lt_mul_div_succ t hL0
  · have h1 : L * (t / L + 1) = L * (t / L) + L := Nat.mul_succ _ _
    have h2 : L * (t / L) ≤ t := Nat.mul_div_le t L
    omega

/-- The window bound for a single generator `a ≤ n`.  It is an equality when `n = 2a - 1`
and the window contains two multiples of `a`. -/
theorem windowBound_singleton {a n : ℕ} (ha0 : 0 < a) (han : a ≤ n) : WindowBound {a} n :=
  windowBound_of_dvd (mem_singleton_self a) ha0 han ha0
    (fun b hb => by rw [mem_singleton] at hb; rw [hb]) (by omega)

/-- So, unconditionally: if `lcm A ≤ n + 1`, Erdős's inequality holds with `3` in place of
`2` for every `m > n`. -/
theorem erdos_three_of_dvd {A : Finset ℕ} {a n m L : ℕ} (ha : a ∈ A) (ha0 : 0 < a)
    (han : a ≤ n) (hL0 : 0 < L) (hL : ∀ b ∈ A, b ∣ L) (hLn : L ≤ n + 1) (hnm : n < m) :
    (cnt A m : ℚ) / m < 3 * (cnt A n : ℚ) / n :=
  (windowBound_of_dvd ha ha0 han hL0 hL hLn).erdos_three ha ha0 han hnm

/-- And, unconditionally: if `lcm A ≤ n + 1` and `n + 1` divides `m`, the sharp form of
Erdős's inequality holds. -/
theorem sharp_of_dvd_of_dvd {A : Finset ℕ} {a n m L : ℕ} (ha : a ∈ A) (ha0 : 0 < a)
    (han : a ≤ n) (hL0 : 0 < L) (hL : ∀ b ∈ A, b ∣ L) (hLn : L ≤ n + 1) (hm : (n + 1) ∣ m) :
    Sharp A n m :=
  (windowBound_of_dvd ha ha0 han hL0 hL hLn).sharp_of_dvd hm

/-! ### Window peeling

As in `Basic.lean`, generators can be added one at a time: `|B ∩ window|` grows by the number
of private multiples of the new generator in the window. -/

theorem windowBound_empty (n : ℕ) : WindowBound ∅ n := by
  intro t
  simp

/-- The number of multiples of `M` in `[1, x]`. -/
theorem Window.card_multiples {M : ℕ} (hM : 0 < M) (x : ℕ) :
    ((Icc 1 x).filter (fun c => M ∣ c)).card = x / M := by
  rw [← cnt_singleton hM x]
  unfold cnt
  congr 1
  ext c
  simp

/-- The private multiples of `M` in the window `(t, t + d]` are among the multiples of `M`
in that window. -/
theorem Window.priv_add_le (A : Finset ℕ) {M : ℕ} (hM : 0 < M) (t d : ℕ) :
    priv A M (t + d) + t / M ≤ priv A M t + (t + d) / M := by
  have hS : (Icc 1 t).filter (fun c => M ∣ c) ⊆ (Icc 1 (t + d)).filter (fun c => M ∣ c) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.le_add_right t d))
  have h1 : (Icc 1 (t + d)).filter (fun c => M ∣ c ∧ ¬ ∃ a ∈ A, a ∣ c) ⊆
      (Icc 1 t).filter (fun c => M ∣ c ∧ ¬ ∃ a ∈ A, a ∣ c) ∪
        ((Icc 1 (t + d)).filter (fun c => M ∣ c) \ (Icc 1 t).filter (fun c => M ∣ c)) := by
    intro c hc
    simp only [mem_filter, mem_Icc, mem_union, mem_sdiff] at hc ⊢
    by_cases h : c ≤ t
    · exact Or.inl ⟨⟨hc.1.1, h⟩, hc.2⟩
    · exact Or.inr ⟨⟨hc.1, hc.2.1⟩, fun h' => h h'.1.2⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h4 := card_sdiff_add_card_eq_card hS
  rw [card_multiples hM, card_multiples hM] at h4
  unfold priv
  omega

/-- A window of length `n + 1` contains at most `n / M + 1` multiples of `M`. -/
theorem Window.div_window_le {M : ℕ} (hM : 0 < M) (t n : ℕ) :
    (t + (n + 1)) / M ≤ t / M + (n / M + 1) := by
  have h2 : (t + (n + 1)) / M < t / M + n / M + 2 := by
    rw [Nat.div_lt_iff_lt_mul hM]
    have e1 := Nat.lt_mul_div_succ t hM
    have e2 := Nat.lt_mul_div_succ n hM
    have e3 : (t / M + n / M + 2) * M = M * (t / M + 1) + M * (n / M + 1) := by ring
    omega
  omega

/-- **Window peeling, general form.**  If the window bound holds for `A` and for the private
multiples of a new generator `M`, then it holds for `insert M A`. -/
theorem WindowBound.insert_of_priv {A : Finset ℕ} {M n : ℕ}
    (hp : ∀ t, priv A M (t + (n + 1)) ≤ priv A M t + 2 * priv A M n) (h : WindowBound A n) :
    WindowBound (insert M A) n := by
  intro t
  rw [cnt_insert, cnt_insert, cnt_insert]
  have h1 := h t
  have h2 := hp t
  omega

/-- If more than half of the multiples of `M` up to `n` are private, `M` can be added (because
a window of length `n + 1` contains at most `n / M + 1` multiples of `M`). -/
theorem WindowBound.insert_of_half {A : Finset ℕ} {M n : ℕ} (hM : 0 < M)
    (hhalf : n / M + 1 ≤ 2 * priv A M n) (h : WindowBound A n) :
    WindowBound (insert M A) n := by
  apply WindowBound.insert_of_priv _ h
  intro t
  have h1 := priv_add_le A hM t (n + 1)
  have h2 := div_window_le hM t n
  omega

/-! ### Window peeling for generators `M` with `M ≤ n < 6M`

The private multiples of such a generator satisfy the window bound on their own, whatever the
other generators are.  Write the multiples of `M` as `k * M`.  A window of length `n + 1`
contains at most `q + 1` consecutive values of `k`, where `q = n / M ≤ 5`, so the claim becomes
a statement about `sift A M`: among any `q + 1` consecutive `k`, at most `2 · sift A M q`
survive. -/

theorem Window.sift_mono (A : Finset ℕ) (M : ℕ) {K K' : ℕ} (h : K ≤ K') :
    sift A M K ≤ sift A M K' := by
  unfold sift
  exact card_le_card (filter_subset_filter _ (Icc_subset_Icc_right h))

/-- Counting survivors in the window `(K, K + r]`: every explicitly listed non-survivor in the
window lowers the count by one. -/
theorem Window.sift_window (A : Finset ℕ) (M K r : ℕ) (E : Finset ℕ)
    (hE : ∀ k ∈ E, K < k ∧ k ≤ K + r ∧ ∃ a ∈ A, a ∣ k * M) :
    sift A M (K + r) + E.card ≤ sift A M K + r := by
  have hsub : E ⊆ Icc (K + 1) (K + r) := by
    intro k hk
    rw [mem_Icc]
    exact ⟨(hE k hk).1, (hE k hk).2.1⟩
  have h1 : (Icc 1 (K + r)).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M) ⊆
      (Icc 1 K).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M) ∪ (Icc (K + 1) (K + r) \ E) := by
    intro k hk
    simp only [mem_filter, mem_Icc, mem_union, mem_sdiff] at hk ⊢
    by_cases h : k ≤ K
    · exact Or.inl ⟨⟨hk.1.1, h⟩, hk.2⟩
    · exact Or.inr ⟨⟨by omega, hk.1.2⟩, fun hkE => hk.2 (hE k hkE).2.2⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 := card_sdiff_add_card_eq_card hsub
  rw [Nat.card_Icc] at h3
  unfold sift
  omega

/-- A window of `r` consecutive `k` contains at most `r` survivors. -/
theorem Window.sift_add_le (A : Finset ℕ) (M K r : ℕ) : sift A M (K + r) ≤ sift A M K + r := by
  have := sift_window A M K r ∅ (by simp)
  simpa using this

/-- If `d * M` is divisible by an element of `A`, then no multiple of `d` survives, and a
window of `r` consecutive `k` contains at least `r / d` multiples of `d`. -/
theorem Window.sift_add_div_le (A : Finset ℕ) (M K r : ℕ) {d : ℕ} (hd0 : 0 < d)
    (hd : ∃ a ∈ A, a ∣ d * M) : sift A M (K + r) + r / d ≤ sift A M K + r := by
  have hcard : ((range (r / d)).image (fun i => d * (K / d + 1 + i))).card = r / d := by
    rw [card_image_of_injective _ (fun a b h => by
      have h' : d * (K / d + 1 + a) = d * (K / d + 1 + b) := h
      have := Nat.eq_of_mul_eq_mul_left hd0 h'
      omega), card_range]
  have := sift_window A M K r ((range (r / d)).image (fun i => d * (K / d + 1 + i))) (by
    intro k hk
    simp only [mem_image, mem_range] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    have e1 := Nat.lt_mul_div_succ K hd0
    have e2 := Nat.mul_div_le K d
    have e3 := Nat.mul_div_le r d
    have e4 : d * (1 + i) ≤ d * (r / d) := Nat.mul_le_mul_left d (by omega)
    have e5 : d * (K / d + 1 + i) = d * (K / d) + d * (1 + i) := by ring
    have e6 : d * (K / d + 1) ≤ d * (K / d + 1 + i) := Nat.mul_le_mul_left d (by omega)
    refine ⟨by omega, by omega, ?_⟩
    obtain ⟨a, ha, hdvd⟩ := hd
    refine ⟨a, ha, ?_⟩
    rw [show d * (K / d + 1 + i) * M = (K / d + 1 + i) * (d * M) by ring]
    exact Dvd.dvd.mul_left hdvd _)
  rw [hcard] at this
  exact this

/-- If both `2M` and `3M` are divisible by elements of `A`, then among six consecutive `k` at
most two survive: three are even, and one more is an odd multiple of `3`. -/
theorem Window.sift_add_six_le (A : Finset ℕ) (M K : ℕ) (h2 : ∃ a ∈ A, a ∣ 2 * M)
    (h3 : ∃ a ∈ A, a ∣ 3 * M) : sift A M (K + 6) ≤ sift A M K + 2 := by
  have hcard : (insert (6 * ((K + 3) / 6) + 3)
      ((range 3).image (fun i => 2 * (K / 2 + 1 + i)))).card = 4 := by
    rw [card_insert_of_notMem, card_image_of_injective _ (fun a b h => by
      have h' : 2 * (K / 2 + 1 + a) = 2 * (K / 2 + 1 + b) := h
      omega)]
    · simp
    · simp only [mem_image, mem_range, not_exists, not_and]
      intro i _ hi
      omega
  have := sift_window A M K 6 (insert (6 * ((K + 3) / 6) + 3)
      ((range 3).image (fun i => 2 * (K / 2 + 1 + i)))) (by
    intro k hk
    simp only [mem_insert, mem_image, mem_range] at hk
    rcases hk with rfl | ⟨i, hi, rfl⟩
    · refine ⟨by omega, by omega, ?_⟩
      obtain ⟨a, ha, hdvd⟩ := h3
      refine ⟨a, ha, ?_⟩
      rw [show (6 * ((K + 3) / 6) + 3) * M = (2 * ((K + 3) / 6) + 1) * (3 * M) by ring]
      exact Dvd.dvd.mul_left hdvd _
    · refine ⟨by omega, by omega, ?_⟩
      obtain ⟨a, ha, hdvd⟩ := h2
      refine ⟨a, ha, ?_⟩
      rw [show 2 * (K / 2 + 1 + i) * M = (K / 2 + 1 + i) * (2 * M) by ring]
      exact Dvd.dvd.mul_left hdvd _)
  rw [hcard] at this
  omega

/-- The key inequality for window peeling.  For `1 ≤ q ≤ 5`, among any `q + 1` consecutive
values of `k` at most `2 · sift A M q` survive.  (It fails for `q = 6`: if `2M`, `3M`, `5M`
are divisible by elements of `A`, only `k = 1` survives up to `6`, but `7, 11, 13` may all
survive in the window `7, ..., 13`.) -/
theorem Window.sift_window_ineq (A : Finset ℕ) (M : ℕ) {q r : ℕ} (hq1 : 1 ≤ q) (hq5 : q ≤ 5)
    (hr : r = q + 1) (K : ℕ) : sift A M (K + r) ≤ sift A M K + 2 * sift A M q := by
  by_cases h1 : ∃ a ∈ A, a ∣ 1 * M
  · rw [sift_eq_zero A M (K + r) h1]
    exact Nat.zero_le _
  -- it suffices to find a lower bound `c` for `sift A M q` with `sift (K + r) ≤ sift K + 2c`
  suffices h : ∃ c, c ≤ sift A M q ∧ sift A M (K + r) ≤ sift A M K + 2 * c by
    obtain ⟨c, hc, hc'⟩ := h
    omega
  have t1 := sift_add_le A M K r
  have b1 : 1 ≤ sift A M q := by
    have := card_le_sift A M q {1} (by
      intro k hk
      rw [mem_singleton] at hk
      subst hk
      exact ⟨le_refl _, hq1, h1⟩)
    simpa using this
  by_cases h2 : ∃ a ∈ A, a ∣ 2 * M <;> by_cases h3 : ∃ a ∈ A, a ∣ 3 * M
  · -- both `2M` and `3M` are covered: at most two of six consecutive `k` survive
    have t6 : sift A M (K + r) ≤ sift A M K + 2 :=
      (sift_mono A M (show K + r ≤ K + 6 by omega)).trans (sift_add_six_le A M K h2 h3)
    exact ⟨1, b1, by omega⟩
  · -- `2M` is covered, `3M` is not: `k = 1` and (if `q ≥ 3`) `k = 3` survive
    have t2 := sift_add_div_le A M K r (by norm_num : 0 < 2) h2
    by_cases hq3 : q ≤ 2
    · exact ⟨1, b1, by omega⟩
    · have b2 : 2 ≤ sift A M q := by
        have := card_le_sift A M q {1, 3} (by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact ⟨by omega, by omega, h1⟩
          · exact ⟨by omega, by omega, h3⟩)
        simpa using this
      exact ⟨2, b2, by omega⟩
  · -- `3M` is covered, `2M` is not: `k = 1` and (if `q ≥ 2`) `k = 2` survive
    have t3 := sift_add_div_le A M K r (by norm_num : 0 < 3) h3
    by_cases hq2 : q ≤ 1
    · exact ⟨1, b1, by omega⟩
    · have b2 : 2 ≤ sift A M q := by
        have := card_le_sift A M q {1, 2} (by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact ⟨by omega, by omega, h1⟩
          · exact ⟨by omega, by omega, h2⟩)
        simpa using this
      exact ⟨2, b2, by omega⟩
  · -- neither is covered: `k = 1, 2, 3` survive, as far as they are `≤ q`
    by_cases hq2 : q ≤ 1
    · exact ⟨1, b1, by omega⟩
    · by_cases hq3 : q ≤ 3
      · have b2 : 2 ≤ sift A M q := by
          have := card_le_sift A M q {1, 2} (by
            intro k hk
            simp only [mem_insert, mem_singleton] at hk
            rcases hk with rfl | rfl
            · exact ⟨by omega, by omega, h1⟩
            · exact ⟨by omega, by omega, h2⟩)
          simpa using this
        exact ⟨2, b2, by omega⟩
      · have b3 : 3 ≤ sift A M q := by
          have := card_le_sift A M q {1, 2, 3} (by
            intro k hk
            simp only [mem_insert, mem_singleton] at hk
            rcases hk with rfl | rfl | rfl
            · exact ⟨by omega, by omega, h1⟩
            · exact ⟨by omega, by omega, h2⟩
            · exact ⟨by omega, by omega, h3⟩)
          simpa using this
        exact ⟨3, b3, by omega⟩

/-- The private multiples of a generator `M` with `M ≤ n < 6M` satisfy the window bound on
their own, whatever the other generators are. -/
theorem Window.priv_window_ineq (A : Finset ℕ) {M n : ℕ} (hM : 0 < M) (hMn : M ≤ n)
    (hn6 : n < 6 * M) (t : ℕ) : priv A M (t + (n + 1)) ≤ priv A M t + 2 * priv A M n := by
  rw [priv_eq_sift A hM, priv_eq_sift A hM, priv_eq_sift A hM]
  have hq1 : 1 ≤ n / M := (Nat.one_le_div_iff hM).mpr hMn
  have hq5 : n / M ≤ 5 := by
    have : n / M < 6 := (Nat.div_lt_iff_lt_mul hM).mpr hn6
    omega
  calc sift A M ((t + (n + 1)) / M) ≤ sift A M (t / M + (n / M + 1)) :=
        sift_mono A M (div_window_le hM t n)
    _ ≤ sift A M (t / M) + 2 * sift A M (n / M) := sift_window_ineq A M hq1 hq5 rfl (t / M)

/-- **Window peeling.**  If the window bound holds for `A`, it still holds after adding a
generator `M` with `M ≤ n < 6M`. -/
theorem WindowBound.insert {A : Finset ℕ} {M n : ℕ} (hM : 0 < M) (hMn : M ≤ n)
    (hn6 : n < 6 * M) (h : WindowBound A n) : WindowBound (insert M A) n :=
  WindowBound.insert_of_priv (priv_window_ineq A hM hMn hn6) h

/-! ### Sets with two elements

With a single other generator `a`, the multiples `k * M` of a new generator `M` that are
divisible by `a` are exactly those with `d ∣ k`, where `d = a / gcd(a, M)`.  This is simple
enough that the window bound for the private multiples of `M` can be proved for every
`n ≥ M`.  It gives the window bound for all two-element sets. -/

theorem Window.dvd_mul_iff_div_gcd_dvd {a M : ℕ} (ha : 0 < a) (k : ℕ) :
    a ∣ k * M ↔ a / Nat.gcd a M ∣ k := by
  have hg : 0 < Nat.gcd a M := Nat.gcd_pos_of_pos_left M ha
  obtain ⟨g, d, M', hg0, hd, hM', hcop, hdiv⟩ : ∃ g d M', 0 < g ∧ a = g * d ∧ M = g * M' ∧
      Nat.Coprime d M' ∧ a / Nat.gcd a M = d := by
    obtain ⟨d, hd⟩ := Nat.gcd_dvd_left a M
    obtain ⟨M', hM'⟩ := Nat.gcd_dvd_right a M
    have hcop := Nat.coprime_div_gcd_div_gcd hg
    rw [Nat.div_eq_of_eq_mul_right hg hd, Nat.div_eq_of_eq_mul_right hg hM'] at hcop
    exact ⟨Nat.gcd a M, d, M', hg, hd, hM', hcop, Nat.div_eq_of_eq_mul_right hg hd⟩
  rw [hdiv]
  subst hd hM'
  rw [show k * (g * M') = g * (k * M') by ring, Nat.mul_dvd_mul_iff_left hg0]
  exact ⟨fun h => Nat.Coprime.dvd_of_dvd_mul_right hcop h, fun h => Dvd.dvd.mul_right h _⟩

/-- With a single other generator `a`, exactly the multiples of `d = a / gcd(a, M)` are sifted
out. -/
theorem Window.sift_singleton {a M : ℕ} (ha : 0 < a) (K : ℕ) :
    sift {a} M K + K / (a / Nat.gcd a M) = K := by
  have hd0 : 0 < a / Nat.gcd a M :=
    Nat.div_pos (Nat.gcd_le_left M ha) (Nat.gcd_pos_of_pos_left M ha)
  have h1 : sift {a} M K = ((Icc 1 K).filter (fun k => ¬ a / Nat.gcd a M ∣ k)).card := by
    unfold sift
    congr 1
    ext k
    simp only [mem_filter, mem_singleton, exists_eq_left, dvd_mul_iff_div_gcd_dvd ha]
  have h2 := card_filter_add_card_filter_not (s := Icc 1 K) (fun k => a / Nat.gcd a M ∣ k)
  rw [card_multiples hd0, Nat.card_Icc] at h2
  rw [h1]
  omega

/-- With a single other generator, among any `q + 1` consecutive values of `k` at most
`2 · sift {a} M q` survive, for every `q ≥ 1`. -/
theorem Window.sift_window_ineq_singleton {a M : ℕ} (ha : 0 < a) {q : ℕ} (hq1 : 1 ≤ q)
    (K : ℕ) : sift {a} M (K + (q + 1)) ≤ sift {a} M K + 2 * sift {a} M q := by
  have hd0 : 0 < a / Nat.gcd a M :=
    Nat.div_pos (Nat.gcd_le_left M ha) (Nat.gcd_pos_of_pos_left M ha)
  have s1 := sift_singleton (M := M) ha (K + (q + 1))
  have s2 := sift_singleton (M := M) ha K
  have s3 := sift_singleton (M := M) ha q
  generalize a / Nat.gcd a M = d at hd0 s1 s2 s3
  have e1 := Nat.mul_div_le K d
  have e2 := Nat.mul_div_le q d
  -- the window contains at least as many multiples of `d` as `[1, q]`
  have f1 : K / d + q / d ≤ (K + (q + 1)) / d := by
    rw [Nat.le_div_iff_mul_le hd0]
    have : (K / d + q / d) * d = d * (K / d) + d * (q / d) := by ring
    omega
  by_cases hd1 : d = 1
  · -- `d = 1`: nothing survives
    subst hd1
    omega
  · -- `d ≥ 2`: at most half of `[1, q]` is sifted out
    have f2 : 2 * (q / d) ≤ d * (q / d) := Nat.mul_le_mul_right _ (by omega)
    omega

/-- The private multiples of a new generator `M ≤ n`, relative to a single other generator,
satisfy the window bound on their own. -/
theorem Window.priv_window_ineq_singleton {a M n : ℕ} (ha : 0 < a) (hM : 0 < M) (hMn : M ≤ n)
    (t : ℕ) : priv {a} M (t + (n + 1)) ≤ priv {a} M t + 2 * priv {a} M n := by
  rw [priv_eq_sift _ hM, priv_eq_sift _ hM, priv_eq_sift _ hM]
  have hq1 : 1 ≤ n / M := (Nat.one_le_div_iff hM).mpr hMn
  calc sift {a} M ((t + (n + 1)) / M) ≤ sift {a} M (t / M + (n / M + 1)) :=
        sift_mono _ M (div_window_le hM t n)
    _ ≤ sift {a} M (t / M) + 2 * sift {a} M (n / M) :=
        sift_window_ineq_singleton ha hq1 (t / M)

/-- **The window bound holds for every set with two elements.** -/
theorem windowBound_pair {a b n : ℕ} (ha0 : 0 < a) (hb0 : 0 < b) (han : a ≤ n) (hbn : b ≤ n) :
    WindowBound {a, b} n :=
  WindowBound.insert_of_priv (priv_window_ineq_singleton hb0 ha0 han)
    (windowBound_singleton hb0 hbn)

/-! ### Sets with three elements

With two other generators `y, z`, the multiples `k * M` of a new generator `M` that are already
covered are those with `r₁ ∣ k` or `r₂ ∣ k`, where `r₁ = y / gcd(y, M)` and
`r₂ = z / gcd(z, M)`.  A window of `q + 1` consecutive `k` either contains a common multiple of
`r₁` and `r₂` (then reflect and translate, as in `window_of_common_multiple`), or the multiples
of `r₁` and of `r₂` in it are distinct, and one can count.  There are no exceptional cases.
It gives the window bound for all sets with three elements.  (With three other generators the
method stops: see the remark at `sift_window_ineq`.) -/

/-- Translating by `y`, when `y * M` is divisible by all elements of `A`: survivors in
`(y, y + d]` are survivors in `[1, d]` shifted by `y`. -/
theorem Window.sift_add_le_of_dvd {A : Finset ℕ} {M y : ℕ} (hy : ∀ a ∈ A, a ∣ y * M) (d : ℕ) :
    sift A M (y + d) ≤ sift A M y + sift A M d := by
  unfold sift
  calc ((Icc 1 (y + d)).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).card
      ≤ ((Icc 1 y).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M) ∪
          ((Icc 1 d).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).image (fun k => y + k)).card := by
        apply card_le_card
        intro k hk
        simp only [mem_filter, mem_Icc, mem_union, mem_image] at hk ⊢
        obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
        by_cases h : k ≤ y
        · exact Or.inl ⟨⟨hk1, h⟩, hk3⟩
        · right
          refine ⟨k - y, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          rintro ⟨a, ha, hdvd⟩
          apply hk3
          refine ⟨a, ha, ?_⟩
          have e : k * M = (k - y) * M + y * M := by
            rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
          rw [e]
          exact dvd_add hdvd (hy a ha)
    _ ≤ ((Icc 1 y).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).card +
          ((Icc 1 d).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

/-- Reflecting in `x + d + 1`, when `(x + d + 1) * M` is divisible by all elements of `A`:
survivors in `(x, x + d]` are mirror images of survivors in `[1, d]`. -/
theorem Window.sift_add_le_of_dvd_succ {A : Finset ℕ} {M x d : ℕ}
    (hy : ∀ a ∈ A, a ∣ (x + d + 1) * M) : sift A M (x + d) ≤ sift A M x + sift A M d := by
  unfold sift
  calc ((Icc 1 (x + d)).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).card
      ≤ ((Icc 1 x).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M) ∪
          ((Icc 1 d).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).image
            (fun k => x + d + 1 - k)).card := by
        apply card_le_card
        intro k hk
        simp only [mem_filter, mem_Icc, mem_union, mem_image] at hk ⊢
        obtain ⟨⟨hk1, hk2⟩, hk3⟩ := hk
        by_cases h : k ≤ x
        · exact Or.inl ⟨⟨hk1, h⟩, hk3⟩
        · right
          refine ⟨x + d + 1 - k, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
          rintro ⟨a, ha, hdvd⟩
          apply hk3
          refine ⟨a, ha, ?_⟩
          have e : k * M = (x + d + 1) * M - (x + d + 1 - k) * M := by
            rw [← Nat.sub_mul, Nat.sub_sub_self (by omega)]
          rw [e]
          exact Nat.dvd_sub (hy a ha) hdvd
    _ ≤ ((Icc 1 x).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).card +
          ((Icc 1 d).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).card :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

/-- If the window `(K, K + q + 1]` contains a `y` such that `y * M` is divisible by all elements
of `A`, then at most `2 · sift A M q` of its elements survive. -/
theorem Window.sift_window_of_common_multiple {A : Finset ℕ} {M K q y : ℕ} (hA : A.Nonempty)
    (hy : ∀ a ∈ A, a ∣ y * M) (hKy : K < y) (hyK : y ≤ K + (q + 1)) :
    sift A M (K + (q + 1)) ≤ sift A M K + 2 * sift A M q := by
  obtain ⟨j, rfl⟩ : ∃ j, y = K + j + 1 := ⟨y - K - 1, by omega⟩
  have hj : j ≤ q := by omega
  -- the part above `y`
  have h1 : sift A M (K + (q + 1)) ≤ sift A M (K + j + 1) + sift A M (q - j) := by
    have := sift_add_le_of_dvd hy (q - j)
    rwa [show K + j + 1 + (q - j) = K + (q + 1) by omega] at this
  -- `y` itself does not survive
  have h2 : sift A M (K + j + 1) ≤ sift A M (K + j) := by
    obtain ⟨a, ha⟩ := hA
    have := sift_window A M (K + j) 1 {K + j + 1} (by
      intro k hk
      rw [mem_singleton] at hk
      subst hk
      exact ⟨by omega, by omega, a, ha, hy a ha⟩)
    rw [card_singleton] at this
    omega
  -- the part below `y`
  have h3 : sift A M (K + j) ≤ sift A M K + sift A M j := sift_add_le_of_dvd_succ hy
  have h4 := sift_mono A M hj
  have h5 := sift_mono A M (Nat.sub_le q j)
  omega

/-- The first `r / d` multiples of `d` above `K` lie in the window `(K, K + r]`. -/
theorem Window.mem_mults {d K r k : ℕ} (hd0 : 0 < d)
    (hk : k ∈ (range (r / d)).image (fun i => d * (K / d + 1 + i))) :
    K < k ∧ k ≤ K + r ∧ d ∣ k := by
  simp only [mem_image, mem_range] at hk
  obtain ⟨i, hi, rfl⟩ := hk
  have e1 := Nat.lt_mul_div_succ K hd0
  have e2 := Nat.mul_div_le K d
  have e3 := Nat.mul_div_le r d
  have e4 : d * (1 + i) ≤ d * (r / d) := Nat.mul_le_mul_left d (by omega)
  have e5 : d * (K / d + 1 + i) = d * (K / d) + d * (1 + i) := by ring
  have e6 : d * (K / d + 1) ≤ d * (K / d + 1 + i) := Nat.mul_le_mul_left d (by omega)
  exact ⟨by omega, by omega, Dvd.intro _ rfl⟩

theorem Window.card_mults {d : ℕ} (hd0 : 0 < d) (K r : ℕ) :
    ((range (r / d)).image (fun i => d * (K / d + 1 + i))).card = r / d := by
  rw [card_image_of_injective _ (fun a b h => by
    have h' : d * (K / d + 1 + a) = d * (K / d + 1 + b) := h
    have := Nat.eq_of_mul_eq_mul_left hd0 h'
    omega), card_range]

/-- With two other generators `y, z`, among any `q + 1` consecutive values of `k` at most
`2 · sift {y, z} M q` survive, for every `q ≥ 1`. -/
theorem Window.sift_window_ineq_pair {y z M : ℕ} (hy : 0 < y) (hz : 0 < z) {q : ℕ}
    (hq1 : 1 ≤ q) (K : ℕ) :
    sift {y, z} M (K + (q + 1)) ≤ sift {y, z} M K + 2 * sift {y, z} M q := by
  by_cases h1 : ∃ a ∈ ({y, z} : Finset ℕ), a ∣ 1 * M
  · rw [sift_eq_zero _ M (K + (q + 1)) h1]
    exact Nat.zero_le _
  -- `k * M` is divisible by `y` or `z` exactly when `r1 ∣ k` or `r2 ∣ k`
  have hr1 : 0 < y / Nat.gcd y M :=
    Nat.div_pos (Nat.gcd_le_left M hy) (Nat.gcd_pos_of_pos_left M hy)
  have hr2 : 0 < z / Nat.gcd z M :=
    Nat.div_pos (Nat.gcd_le_left M hz) (Nat.gcd_pos_of_pos_left M hz)
  have hk1 : ∀ k, y ∣ k * M ↔ y / Nat.gcd y M ∣ k := dvd_mul_iff_div_gcd_dvd hy
  have hk2 : ∀ k, z ∣ k * M ↔ z / Nat.gcd z M ∣ k := dvd_mul_iff_div_gcd_dvd hz
  generalize y / Nat.gcd y M = r1 at hr1 hk1
  generalize z / Nat.gcd z M = r2 at hr2 hk2
  have killed : ∀ k, (∃ a ∈ ({y, z} : Finset ℕ), a ∣ k * M) ↔ (r1 ∣ k ∨ r2 ∣ k) := by
    intro k
    rw [← hk1, ← hk2]
    simp
  -- neither `r1` nor `r2` is `1`
  have hr1' : r1 ≠ 1 := by
    rintro rfl
    exact h1 ((killed 1).mpr (Or.inl (dvd_refl 1)))
  have hr2' : r2 ≠ 1 := by
    rintro rfl
    exact h1 ((killed 1).mpr (Or.inr (dvd_refl 1)))
  by_cases hcm : ∃ k, K < k ∧ k ≤ K + (q + 1) ∧ r1 ∣ k ∧ r2 ∣ k
  · -- the window contains a common multiple of `r1` and `r2`: reflect and translate
    obtain ⟨k, hKk, hkK, hd1, hd2⟩ := hcm
    refine sift_window_of_common_multiple ⟨y, by simp⟩ ?_ hKk hkK
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (hk1 k).mpr hd1
    · exact (hk2 k).mpr hd2
  · -- no common multiple in the window: its multiples of `r1` and of `r2` are distinct
    have hdisj : Disjoint ((range ((q + 1) / r1)).image (fun i => r1 * (K / r1 + 1 + i)))
        ((range ((q + 1) / r2)).image (fun i => r2 * (K / r2 + 1 + i))) := by
      rw [disjoint_left]
      intro k hk hk'
      obtain ⟨a1, a2, a3⟩ := mem_mults hr1 hk
      obtain ⟨-, -, b3⟩ := mem_mults hr2 hk'
      exact hcm ⟨k, a1, a2, a3, b3⟩
    have c1 := sift_window {y, z} M K (q + 1)
      ((range ((q + 1) / r1)).image (fun i => r1 * (K / r1 + 1 + i)) ∪
        (range ((q + 1) / r2)).image (fun i => r2 * (K / r2 + 1 + i))) (by
      intro k hk
      rw [mem_union] at hk
      rcases hk with hk | hk
      · obtain ⟨a1, a2, a3⟩ := mem_mults hr1 hk
        exact ⟨a1, a2, (killed k).mpr (Or.inl a3)⟩
      · obtain ⟨a1, a2, a3⟩ := mem_mults hr2 hk
        exact ⟨a1, a2, (killed k).mpr (Or.inr a3)⟩)
    rw [card_union_of_disjoint hdisj, card_mults hr1, card_mults hr2] at c1
    -- at most `q / r1 + q / r2` of the `k ≤ q` do not survive
    have c2 : q ≤ sift {y, z} M q + q / r1 + q / r2 := by
      have hsub : Icc 1 q ⊆
          ((Icc 1 q).filter (fun k => ¬ ∃ a ∈ ({y, z} : Finset ℕ), a ∣ k * M) ∪
            (Icc 1 q).filter (fun k => r1 ∣ k)) ∪ (Icc 1 q).filter (fun k => r2 ∣ k) := by
        intro k hk
        simp only [mem_union, mem_filter]
        by_cases hkill : ∃ a ∈ ({y, z} : Finset ℕ), a ∣ k * M
        · rcases (killed k).mp hkill with h | h
          · exact Or.inl (Or.inr ⟨hk, h⟩)
          · exact Or.inr ⟨hk, h⟩
        · exact Or.inl (Or.inl ⟨hk, hkill⟩)
      have h := (card_le_card hsub).trans
        ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
      rw [Nat.card_Icc, card_multiples hr1, card_multiples hr2] at h
      unfold sift
      omega
    have u1 : q / r1 ≤ (q + 1) / r1 := Nat.div_le_div_right (Nat.le_add_right q 1)
    have u2 : q / r2 ≤ (q + 1) / r2 := Nat.div_le_div_right (Nat.le_add_right q 1)
    have m1 := Nat.mul_div_le q r1
    have m2 := Nat.mul_div_le q r2
    -- it remains to see that `q / r1 + q / r2 + 1 ≤ q`
    by_cases h3 : 3 ≤ r1
    · have f1 := Nat.mul_le_mul_right (q / r1) h3
      have f2 := Nat.mul_le_mul_right (q / r2) (show 2 ≤ r2 by omega)
      omega
    · by_cases h3' : 3 ≤ r2
      · have f1 := Nat.mul_le_mul_right (q / r2) h3'
        have f2 := Nat.mul_le_mul_right (q / r1) (show 2 ≤ r1 by omega)
        omega
      · -- `r1 = r2 = 2`: but then the window contains an even number
        exfalso
        have e1 : r1 = 2 := by omega
        have e2 : r2 = 2 := by omega
        subst e1 e2
        exact hcm ⟨2 * (K / 2 + 1), by omega, by omega, Dvd.intro _ rfl, Dvd.intro _ rfl⟩

/-- The private multiples of a new generator `M ≤ n`, relative to two other generators, satisfy
the window bound on their own. -/
theorem Window.priv_window_ineq_pair {y z M n : ℕ} (hy : 0 < y) (hz : 0 < z) (hM : 0 < M)
    (hMn : M ≤ n) (t : ℕ) :
    priv {y, z} M (t + (n + 1)) ≤ priv {y, z} M t + 2 * priv {y, z} M n := by
  rw [priv_eq_sift _ hM, priv_eq_sift _ hM, priv_eq_sift _ hM]
  have hq1 : 1 ≤ n / M := (Nat.one_le_div_iff hM).mpr hMn
  calc sift {y, z} M ((t + (n + 1)) / M) ≤ sift {y, z} M (t / M + (n / M + 1)) :=
        sift_mono _ M (div_window_le hM t n)
    _ ≤ sift {y, z} M (t / M) + 2 * sift {y, z} M (n / M) :=
        sift_window_ineq_pair hy hz hq1 (t / M)

/-- **The window bound holds for every set with three elements.** -/
theorem windowBound_triple {a b c n : ℕ} (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c)
    (han : a ≤ n) (hbn : b ≤ n) (hcn : c ≤ n) : WindowBound {a, b, c} n :=
  WindowBound.insert_of_priv (priv_window_ineq_pair hb0 hc0 ha0 han)
    (windowBound_pair hb0 hc0 hbn hcn)

/-! ### Generators with at most two partners

Call `a ∈ A` a *partner* of `M` if `a` and `M` have a common multiple in `[1, n]`.  Only the
partners of `M` decide which multiples of `M` up to `n` are private; the other generators can
only remove numbers from a window.  So the two preceding sections apply whenever `M` has at
most two partners. -/

/-- Removing generators can only add survivors, in every window. -/
theorem Window.sift_window_anti {A A' : Finset ℕ} (h : A' ⊆ A) (M K L : ℕ) :
    sift A M (K + L) + sift A' M K ≤ sift A' M (K + L) + sift A M K := by
  have hS : (Icc 1 K).filter (fun k => ¬ ∃ a ∈ A', a ∣ k * M) ⊆
      (Icc 1 (K + L)).filter (fun k => ¬ ∃ a ∈ A', a ∣ k * M) :=
    filter_subset_filter _ (Icc_subset_Icc_right (Nat.le_add_right K L))
  have h1 : (Icc 1 (K + L)).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M) ⊆
      (Icc 1 K).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M) ∪
        ((Icc 1 (K + L)).filter (fun k => ¬ ∃ a ∈ A', a ∣ k * M) \
          (Icc 1 K).filter (fun k => ¬ ∃ a ∈ A', a ∣ k * M)) := by
    intro k hk
    simp only [mem_filter, mem_Icc, mem_union, mem_sdiff] at hk ⊢
    by_cases hkK : k ≤ K
    · exact Or.inl ⟨⟨hk.1.1, hkK⟩, hk.2⟩
    · exact Or.inr ⟨⟨hk.1, fun ⟨a, ha, hdvd⟩ => hk.2 ⟨a, h ha, hdvd⟩⟩, fun h' => hkK h'.1.2⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h4 := card_sdiff_add_card_eq_card hS
  unfold sift
  omega

/-- Generators that are not partners of `M` do not affect the survivors up to `n / M`. -/
theorem Window.sift_filter_lcm (A : Finset ℕ) {M n q : ℕ} (hqn : q * M ≤ n) (hM : 0 < M) :
    sift (A.filter (fun a => Nat.lcm a M ≤ n)) M q = sift A M q := by
  unfold sift
  congr 1
  apply filter_congr
  intro k hk
  rw [mem_Icc] at hk
  apply not_congr
  constructor
  · rintro ⟨a, ha, hdvd⟩
    exact ⟨a, (mem_filter.mp ha).1, hdvd⟩
  · rintro ⟨a, ha, hdvd⟩
    refine ⟨a, mem_filter.mpr ⟨ha, ?_⟩, hdvd⟩
    have h1 : Nat.lcm a M ∣ k * M := Nat.lcm_dvd hdvd (Dvd.intro_left k rfl)
    have h2 : Nat.lcm a M ≤ k * M := Nat.le_of_dvd (Nat.mul_pos hk.1 hM) h1
    have h3 : k * M ≤ q * M := Nat.mul_le_mul_right M hk.2
    omega

/-- The window inequality for the survivors when there are at most two other generators. -/
theorem Window.sift_window_ineq_of_card_le_two {A : Finset ℕ} (hcard : A.card ≤ 2)
    (h0 : 0 ∉ A) (M : ℕ) {q : ℕ} (hq1 : 1 ≤ q) (K : ℕ) :
    sift A M (K + (q + 1)) ≤ sift A M K + 2 * sift A M q := by
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have h3 : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases h3 with h | h | h
  · rw [card_eq_zero] at h
    subst h
    rw [sift_empty, sift_empty, sift_empty]
    omega
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    exact sift_window_ineq_singleton (hpos a (mem_singleton_self a)) hq1 K
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp h
    exact sift_window_ineq_pair (hpos a (by simp)) (hpos b (by simp)) hq1 K

/-- **Peeling a generator with at most two partners.**  If at most two elements `a` of `A`
have a common multiple with `M` in `[1, n]`, then the private multiples of `M` satisfy the
window bound on their own. -/
theorem Window.priv_window_ineq_of_card_le_two {A : Finset ℕ} {M n : ℕ} (h0 : 0 ∉ A)
    (hM : 0 < M) (hMn : M ≤ n) (hcard : (A.filter (fun a => Nat.lcm a M ≤ n)).card ≤ 2)
    (t : ℕ) : priv A M (t + (n + 1)) ≤ priv A M t + 2 * priv A M n := by
  rw [priv_eq_sift A hM, priv_eq_sift A hM, priv_eq_sift A hM]
  have hq1 : 1 ≤ n / M := (Nat.one_le_div_iff hM).mpr hMn
  have e := sift_filter_lcm A (Nat.div_mul_le_self n M) hM
  have w := sift_window_ineq_of_card_le_two hcard (fun h => h0 (mem_filter.mp h).1) M hq1
    (t / M)
  have a1 := sift_window_anti (filter_subset (fun a => Nat.lcm a M ≤ n) A) M (t / M)
    (n / M + 1)
  have a2 := sift_mono A M (div_window_le hM t n)
  omega

/-! ### Reduction theorems and the cases they settle -/

/-- **General window reduction theorem.**  Call a generator `a` *good* for `(A, n)` if

* `n < 6a`, or
* more than half of the multiples of `a` up to `n` are divisible by no other element of `A`, or
* at most two other elements of `A` have a common multiple with `a` in `[1, n]`.

Any set `T` of good generators can be thrown away: the window bound for `A \ T` implies the
window bound for `A`. -/
theorem windowBound_of_sdiff {A T : Finset ℕ} {n : ℕ} (hTA : T ⊆ A) (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ T, a ≤ n)
    (hgood : ∀ a ∈ T, n < 6 * a ∨ n / a + 1 ≤ 2 * priv (A.erase a) a n ∨
      ((A.erase a).filter (fun b => Nat.lcm b a ≤ n)).card ≤ 2)
    (h : WindowBound (A \ T) n) : WindowBound A n := by
  have key : ∀ T' : Finset ℕ, T' ⊆ T → WindowBound ((A \ T) ∪ T') n := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => intro _; simpa using h
    | insert a T' haT' ih =>
      intro hsub
      rw [union_insert]
      have haT : a ∈ T := hsub (mem_insert_self a T')
      have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ hTA haT))
      have ih' := ih (fun b hb => hsub (mem_insert_of_mem hb))
      have hsubset : (A \ T) ∪ T' ⊆ A.erase a := by
        intro b hb
        rw [mem_union, mem_sdiff] at hb
        rw [mem_erase]
        rcases hb with ⟨hbA, hbT⟩ | hbT'
        · exact ⟨fun hba => hbT (hba ▸ haT), hbA⟩
        · exact ⟨fun hba => haT' (hba ▸ hbT'), hTA (hsub (mem_insert_of_mem hbT'))⟩
      rcases hgood a haT with h6 | hhalf | hpart
      · exact WindowBound.insert ha0 (hmax a haT) h6 ih'
      · exact WindowBound.insert_of_half ha0
          (hhalf.trans (Nat.mul_le_mul_left 2 (priv_anti hsubset a n))) ih'
      · exact WindowBound.insert_of_priv
          (priv_window_ineq_of_card_le_two (fun h => h0 (mem_of_mem_erase (hsubset h))) ha0
            (hmax a haT) ((card_le_card (filter_subset_filter _ hsubset)).trans hpart)) ih'
  have := key T (Subset.refl T)
  rwa [sdiff_union_of_subset hTA] at this

/-- The window bound holds whenever every generator is good. -/
theorem windowBound_of_good {A : Finset ℕ} {n : ℕ} (h0 : 0 ∉ A) (hmax : ∀ a ∈ A, a ≤ n)
    (hgood : ∀ a ∈ A, n < 6 * a ∨ n / a + 1 ≤ 2 * priv (A.erase a) a n ∨
      ((A.erase a).filter (fun b => Nat.lcm b a ≤ n)).card ≤ 2) :
    WindowBound A n := by
  apply windowBound_of_sdiff (Subset.refl A) h0 hmax hgood
  rw [sdiff_self]
  exact windowBound_empty n

/-- **Window reduction theorem.**  To prove the window bound for `(A, n)` it is enough to
prove it for the generators `a` with `6a ≤ n`. -/
theorem windowBound_of_filter {A : Finset ℕ} {n : ℕ} (h0 : 0 ∉ A) (hmax : ∀ a ∈ A, a ≤ n)
    (h : WindowBound (A.filter (fun a => 6 * a ≤ n)) n) : WindowBound A n := by
  have key : ∀ T : Finset ℕ, (∀ a ∈ T, 0 < a ∧ a ≤ n ∧ n < 6 * a) →
      WindowBound (A.filter (fun a => 6 * a ≤ n) ∪ T) n := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using h
    | insert a T _ ih =>
      intro hT
      rw [union_insert]
      have haT := hT a (mem_insert_self a T)
      exact WindowBound.insert haT.1 haT.2.1 haT.2.2
        (ih (fun b hb => hT b (mem_insert_of_mem hb)))
  have := key (A.filter (fun a => ¬ 6 * a ≤ n)) (by
    intro a ha
    rw [mem_filter] at ha
    refine ⟨?_, hmax a ha.1, by omega⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; exact absurd ha.1 h0
    · exact h)
  rwa [filter_union_filter_not_eq] at this

/-- **The window bound holds whenever every generator `a` satisfies `a ≤ n < 6a`**, that is,
for `max A ≤ n < 6 · min A`. -/
theorem windowBound_of_lt_six_mul {A : Finset ℕ} {n : ℕ} (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (h6 : ∀ a ∈ A, n < 6 * a) : WindowBound A n :=
  windowBound_of_good h0 hmax (fun a ha => Or.inl (h6 a ha))

/-- **The window bound holds when no two distinct elements of `A` have a common multiple in
`[1, n]`.** -/
theorem windowBound_of_lcm {A : Finset ℕ} {n : ℕ} (h0 : 0 ∉ A) (hmax : ∀ a ∈ A, a ≤ n)
    (hlcm : ∀ a ∈ A, ∀ b ∈ A, b ≠ a → n < Nat.lcm a b) : WindowBound A n := by
  apply windowBound_of_good h0 hmax
  intro a ha
  right
  left
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  rw [priv_erase_eq_div ha0 (hlcm a ha)]
  have : 1 ≤ n / a := (Nat.one_le_div_iff ha0).mpr (hmax a ha)
  omega

/-- **The window bound holds when every generator has at most two partners**: for every
`a ∈ A`, at most two other elements of `A` have a common multiple with `a` in `[1, n]`. -/
theorem windowBound_of_partners {A : Finset ℕ} {n : ℕ} (h0 : 0 ∉ A) (hmax : ∀ a ∈ A, a ≤ n)
    (hpart : ∀ a ∈ A, ((A.erase a).filter (fun b => Nat.lcm b a ≤ n)).card ≤ 2) :
    WindowBound A n :=
  windowBound_of_good h0 hmax (fun a ha => Or.inr (Or.inr (hpart a ha)))

/-- **The window conjecture is true for sets with at most three elements.** -/
theorem windowBound_of_card_le_three {A : Finset ℕ} {n : ℕ} (hcard : A.card ≤ 3) (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) : WindowBound A n := by
  have hpos : ∀ a ∈ A, 0 < a := fun a ha => Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have h3 : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 ∨ A.card = 3 := by omega
  rcases h3 with h | h | h | h
  · rw [card_eq_zero] at h
    subst h
    exact windowBound_empty n
  · obtain ⟨a, rfl⟩ := card_eq_one.mp h
    exact windowBound_singleton (hpos a (mem_singleton_self a)) (hmax a (mem_singleton_self a))
  · obtain ⟨a, b, -, rfl⟩ := card_eq_two.mp h
    exact windowBound_pair (hpos a (by simp)) (hpos b (by simp)) (hmax a (by simp))
      (hmax b (by simp))
  · obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.mp h
    exact windowBound_triple (hpos a (by simp)) (hpos b (by simp)) (hpos c (by simp))
      (hmax a (by simp)) (hmax b (by simp)) (hmax c (by simp))

/-- **The window bound holds whenever at most three elements `a` of `A` satisfy `6a ≤ n`.**
(This contains the case `max A ≤ n < 6 · min A` and the case of sets with at most three
elements.) -/
theorem windowBound_of_card_filter_le_three {A : Finset ℕ} {n : ℕ} (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (hcard : (A.filter (fun a => 6 * a ≤ n)).card ≤ 3) :
    WindowBound A n := by
  apply windowBound_of_filter h0 hmax
  apply windowBound_of_card_le_three hcard
  · intro h
    exact h0 (mem_filter.mp h).1
  · intro a ha
    exact hmax a (mem_filter.mp ha).1

/-- More generally, the window bound holds whenever all but at most three generators are good
in the sense of `windowBound_of_sdiff`. -/
theorem windowBound_of_card_sdiff_le_three {A T : Finset ℕ} {n : ℕ} (hTA : T ⊆ A) (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n)
    (hgood : ∀ a ∈ T, n < 6 * a ∨ n / a + 1 ≤ 2 * priv (A.erase a) a n ∨
      ((A.erase a).filter (fun b => Nat.lcm b a ≤ n)).card ≤ 2)
    (hcard : (A \ T).card ≤ 3) : WindowBound A n := by
  apply windowBound_of_sdiff hTA h0 (fun a ha => hmax a (hTA ha)) hgood
  apply windowBound_of_card_le_three hcard
  · intro h
    exact h0 (mem_sdiff.mp h).1
  · intro a ha
    exact hmax a (mem_sdiff.mp ha).1

/-! ### Unconditional consequences in these cases -/

/-- If at most three elements `a` of `A` satisfy `6a ≤ n` and `n + 1` divides `m`, the sharp
form of Erdős's inequality holds. -/
theorem sharp_of_card_filter_le_three_of_dvd {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (hcard : (A.filter (fun a => 6 * a ≤ n)).card ≤ 3)
    (hm : (n + 1) ∣ m) : Sharp A n m :=
  (windowBound_of_card_filter_le_three h0 hmax hcard).sharp_of_dvd hm

/-- **A proved weak form of Erdős Problem 488.**  With `3` in place of `2`, the inequality of
the problem holds, in the form of the `formal-conjectures` statement, under the additional
hypothesis that at most three elements `a` of `A` satisfy `6a ≤ n`. -/
theorem erdos_488_three_of_card_filter_le_three : ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n → (A.filter (fun a => 6 * a ≤ n)).card ≤ 3 →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        3 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA h0 _ n m hnm hmax hcard
  have hmax' := le_of_max_le hmax
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have :=
    (windowBound_of_card_filter_le_three h0 hmax' hcard).erdos_three ha ha0 (hmax' a ha) hnm
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

/-- The special case `max A ≤ n < 6 · min A` of the previous theorem.  (For `n < 4 · min A` the
inequality with `2` itself is proved in `Basic.lean`.) -/
theorem erdos_488_three_of_lt_six_mul : ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n → (∀ a ∈ A, n < 6 * a) →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        3 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA h0 _ n m hnm hmax h6
  have hmax' := le_of_max_le hmax
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have := (windowBound_of_lt_six_mul h0 hmax' h6).erdos_three ha ha0 (hmax' a ha) hnm
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

end Erdos488
