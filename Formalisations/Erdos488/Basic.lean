/-
Partial results on Erdős Problem 488 (https://www.erdosproblems.com/488).

The problem.  Let `A` be a finite set of positive integers and let `B` be the set of positive
integers divisible by at least one element of `A`.  Erdős asked whether, for all
`m > n ≥ max A`,

  `|B ∩ [1,m]| / m < 2 · |B ∩ [1,n]| / n`.

The problem is OPEN.  This file does not solve it.  It proves, with no `sorry`:

* `Erdos488.erdos_iff_sharp` : the conjecture (for all `A`) is equivalent to the cleaner
  non-strict inequality `|B ∩ [1,m]| · (n+1) ≤ 2 · m · |B ∩ [1,n]|` (for all `A`);
* `Erdos488.sharp_singleton_eq` : that inequality is an equality for `A = {a}`, `n = 2a - 1`,
  `m = 2a`;
* `Erdos488.Sharp.insert` : a "peeling" lemma, adding a generator `M` with `M ≤ n < 4M`
  preserves the inequality;
* `Erdos488.sharp_of_sharp_filter` : a reduction, the generators `a` with `n < 4a` can
  be thrown away, i.e. it is enough to treat `(A ∩ [1, n/4], n, m)`;
* `Erdos488.sharp_of_sharp_sdiff` : a more general reduction, which also throws away every
  generator more than half of whose multiples up to `n` are private to it;
* `Erdos488.erdos_488_of_lt_four_mul` : the conjecture holds, in the form of the statement
  in `google-deepmind/formal-conjectures`, whenever `n < 4 · min A`;
* `Erdos488.erdos_488_of_lcm` : the conjecture holds whenever no two elements of `A` have a
  common multiple in `[1, n]`.

See `README.md` in this folder for a plain-language account, computer experiments, and the
approaches that did not work.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order

namespace Erdos488

open Finset

/-! ### Definitions -/

/-- `cnt A x` is the number of integers in `[1, x]` that are divisible by at least one
element of `A`.  In the notation of the problem this is `|B ∩ [1, x]|`. -/
def cnt (A : Finset ℕ) (x : ℕ) : ℕ :=
  ((Icc 1 x).filter (fun c => ∃ a ∈ A, a ∣ c)).card

/-- The sharp form of Erdős's inequality: `|B ∩ [1,m]| · (n+1) ≤ 2 · m · |B ∩ [1,n]|`. -/
def Sharp (A : Finset ℕ) (n m : ℕ) : Prop :=
  cnt A m * (n + 1) ≤ 2 * m * cnt A n

/-- `priv A M x` is the number of multiples of `M` in `[1, x]` that are divisible by no
element of `A` (the "private" multiples of `M`). -/
def priv (A : Finset ℕ) (M x : ℕ) : ℕ :=
  ((Icc 1 x).filter (fun c => M ∣ c ∧ ¬ ∃ a ∈ A, a ∣ c)).card

/-- `sift A M K` is the number of `k` in `[1, K]` such that `k * M` is divisible by no
element of `A`. -/
def sift (A : Finset ℕ) (M K : ℕ) : ℕ :=
  ((Icc 1 K).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).card

/-! ### Basic facts about `cnt` -/

@[simp] theorem cnt_empty (x : ℕ) : cnt ∅ x = 0 := by
  simp [cnt]

theorem cnt_mono (A : Finset ℕ) {x y : ℕ} (h : x ≤ y) : cnt A x ≤ cnt A y := by
  unfold cnt
  apply card_le_card
  intro c hc
  simp only [mem_filter, mem_Icc] at hc ⊢
  exact ⟨⟨hc.1.1, hc.1.2.trans h⟩, hc.2⟩

theorem cnt_pos {A : Finset ℕ} {a x : ℕ} (ha : a ∈ A) (ha0 : 0 < a) (hax : a ≤ x) :
    0 < cnt A x := by
  unfold cnt
  apply card_pos.mpr
  exact ⟨a, by simp only [mem_filter, mem_Icc]; exact ⟨⟨ha0, hax⟩, a, ha, dvd_refl a⟩⟩

/-- Adding a generator `M` adds exactly the private multiples of `M`. -/
theorem cnt_insert (A : Finset ℕ) (M x : ℕ) :
    cnt (insert M A) x = cnt A x + priv A M x := by
  unfold cnt priv
  rw [← card_union_of_disjoint]
  · congr 1
    ext c
    simp only [mem_filter, mem_union, mem_Icc, exists_mem_insert]
    constructor
    · rintro ⟨hc, h | h⟩
      · by_cases h' : ∃ a ∈ A, a ∣ c
        · exact Or.inl ⟨hc, h'⟩
        · exact Or.inr ⟨hc, h, h'⟩
      · exact Or.inl ⟨hc, h⟩
    · rintro (⟨hc, h⟩ | ⟨hc, h, -⟩)
      · exact ⟨hc, Or.inr h⟩
      · exact ⟨hc, Or.inl h⟩
  · rw [disjoint_left]
    intro c hc hc'
    simp only [mem_filter] at hc hc'
    exact hc'.2.2 hc.2

/-! ### Private multiples and the sifted count -/

theorem priv_eq_sift (A : Finset ℕ) {M : ℕ} (hM : 0 < M) (x : ℕ) :
    priv A M x = sift A M (x / M) := by
  unfold priv sift
  symm
  apply card_bij (fun k _ => k * M)
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    refine ⟨⟨Nat.mul_pos hk.1.1 hM, (Nat.le_div_iff_mul_le hM).mp hk.1.2⟩,
      Dvd.intro_left k rfl, hk.2⟩
  · intro k₁ _ k₂ _ h
    exact Nat.eq_of_mul_eq_mul_right hM h
  · intro c hc
    simp only [mem_filter, mem_Icc] at hc
    obtain ⟨⟨hc1, hc2⟩, ⟨k, rfl⟩, hc3⟩ := hc
    refine ⟨k, ?_, Nat.mul_comm k M⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · subst h; simp at hc1
      · exact h
    · rw [Nat.le_div_iff_mul_le hM, Nat.mul_comm]; exact hc2
    · rwa [Nat.mul_comm]

theorem sift_le (A : Finset ℕ) (M K : ℕ) : sift A M K ≤ K := by
  unfold sift
  calc ((Icc 1 K).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M)).card
      ≤ (Icc 1 K).card := card_filter_le _ _
    _ = K := by simp

/-- If some element of `A` divides `M`, then `M` has no private multiples at all. -/
theorem sift_eq_zero (A : Finset ℕ) (M K : ℕ) (h1 : ∃ a ∈ A, a ∣ 1 * M) :
    sift A M K = 0 := by
  unfold sift
  rw [card_eq_zero, filter_eq_empty_iff]
  intro k _
  obtain ⟨a, ha, hdvd⟩ := h1
  rw [one_mul] at hdvd
  exact not_not.mpr ⟨a, ha, Dvd.dvd.mul_left hdvd k⟩

/-- A set of explicitly un-sifted `k ≤ q` gives a lower bound for `sift A M q`. -/
theorem card_le_sift (A : Finset ℕ) (M q : ℕ) (S : Finset ℕ)
    (hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ q ∧ ¬ ∃ a ∈ A, a ∣ k * M) : S.card ≤ sift A M q := by
  apply card_le_card
  intro k hk
  simp only [mem_filter, mem_Icc]
  exact ⟨⟨(hS k hk).1, (hS k hk).2.1⟩, (hS k hk).2.2⟩

/-- If `2M` is divisible by an element of `A`, then every even multiple of `M` is too, so at
most "half" of the `k ≤ K` survive. -/
theorem sift_add_half_le (A : Finset ℕ) (M K : ℕ) (h2 : ∃ a ∈ A, a ∣ 2 * M) :
    sift A M K + K / 2 ≤ K := by
  have hE : ((Icc 1 (K / 2)).image (fun j => 2 * j)).card = K / 2 := by
    rw [card_image_of_injective _ (fun a b h => by simpa using h)]
    simp
  have hdisj : Disjoint ((Icc 1 K).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M))
      ((Icc 1 (K / 2)).image (fun j => 2 * j)) := by
    rw [disjoint_left]
    intro k hk hk'
    simp only [mem_filter, mem_image, mem_Icc] at hk hk'
    obtain ⟨j, -, rfl⟩ := hk'
    obtain ⟨a, ha, hdvd⟩ := h2
    refine hk.2 ⟨a, ha, ?_⟩
    rw [show 2 * j * M = j * (2 * M) by ring]
    exact Dvd.dvd.mul_left hdvd j
  have hsub : (Icc 1 K).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M) ∪
      (Icc 1 (K / 2)).image (fun j => 2 * j) ⊆ Icc 1 K := by
    apply union_subset (filter_subset _ _)
    intro k hk
    simp only [mem_image, mem_Icc] at hk ⊢
    obtain ⟨j, ⟨hj1, hj2⟩, rfl⟩ := hk
    constructor <;> omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hE, Nat.card_Icc] at this
  unfold sift
  omega

/-- If both `2M` and `3M` are divisible by elements of `A`, then in addition `k = 3` does not
survive. -/
theorem sift_add_half_add_one_le (A : Finset ℕ) (M K : ℕ) (h2 : ∃ a ∈ A, a ∣ 2 * M)
    (h3 : ∃ a ∈ A, a ∣ 3 * M) (hK : 3 ≤ K) :
    sift A M K + K / 2 + 1 ≤ K := by
  have hE : (insert 3 ((Icc 1 (K / 2)).image (fun j => 2 * j))).card = K / 2 + 1 := by
    rw [card_insert_of_notMem, card_image_of_injective _ (fun a b h => by simpa using h)]
    · simp
    · simp only [mem_image, mem_Icc, not_exists, not_and]
      intro j _ hj
      omega
  have hdisj : Disjoint ((Icc 1 K).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M))
      (insert 3 ((Icc 1 (K / 2)).image (fun j => 2 * j))) := by
    rw [disjoint_left]
    intro k hk hk'
    simp only [mem_filter, mem_insert, mem_image, mem_Icc] at hk hk'
    rcases hk' with rfl | ⟨j, -, rfl⟩
    · exact hk.2 h3
    · obtain ⟨a, ha, hdvd⟩ := h2
      refine hk.2 ⟨a, ha, ?_⟩
      rw [show 2 * j * M = j * (2 * M) by ring]
      exact Dvd.dvd.mul_left hdvd j
  have hsub : (Icc 1 K).filter (fun k => ¬ ∃ a ∈ A, a ∣ k * M) ∪
      insert 3 ((Icc 1 (K / 2)).image (fun j => 2 * j)) ⊆ Icc 1 K := by
    apply union_subset (filter_subset _ _)
    intro k hk
    simp only [mem_insert, mem_image, mem_Icc] at hk ⊢
    rcases hk with rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩
    · omega
    · constructor <;> omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, hE, Nat.card_Icc] at this
  unfold sift
  omega

/-- The key termwise inequality.  For `1 ≤ q ≤ 3` and `K ≥ q`,
`sift K · (q+1) ≤ 2 · K · sift q`.  (It fails for `q = 4`.) -/
theorem sift_ineq (A : Finset ℕ) (M : ℕ) {q K : ℕ} (hq1 : 1 ≤ q) (hq3 : q ≤ 3)
    (hqK : q ≤ K) : sift A M K * (q + 1) ≤ 2 * K * sift A M q := by
  by_cases h1 : ∃ a ∈ A, a ∣ 1 * M
  · rw [sift_eq_zero A M K h1]; simp
  have hK := sift_le A M K
  -- it suffices to find a lower bound `c` for `sift A M q` with `sift K · (q+1) ≤ 2 · K · c`
  suffices h : ∃ c, c ≤ sift A M q ∧ sift A M K * (q + 1) ≤ 2 * K * c by
    obtain ⟨c, hc, hc'⟩ := h
    exact hc'.trans (Nat.mul_le_mul_left _ hc)
  have b1 : 1 ≤ sift A M q := by
    have := card_le_sift A M q {1} (by
      intro k hk
      rw [mem_singleton] at hk
      subst hk
      exact ⟨le_refl _, hq1, h1⟩)
    simpa using this
  by_cases h2 : ∃ a ∈ A, a ∣ 2 * M <;> by_cases h3 : ∃ a ∈ A, a ∣ 3 * M
  · -- both `2M` and `3M` are covered
    have hh := sift_add_half_le A M K h2
    interval_cases q
    · exact ⟨1, b1, by omega⟩
    · exact ⟨1, b1, by omega⟩
    · have hh3 := sift_add_half_add_one_le A M K h2 h3 hqK
      exact ⟨1, b1, by omega⟩
  · -- `2M` is covered, `3M` is not
    have hh := sift_add_half_le A M K h2
    interval_cases q
    · exact ⟨1, b1, by omega⟩
    · exact ⟨1, b1, by omega⟩
    · have b2 : 2 ≤ sift A M 3 := by
        have := card_le_sift A M 3 {1, 3} (by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact ⟨by omega, by omega, h1⟩
          · exact ⟨by omega, by omega, h3⟩)
        simpa using this
      exact ⟨2, b2, by omega⟩
  · -- `3M` is covered, `2M` is not
    interval_cases q
    · exact ⟨1, b1, by omega⟩
    · have b2 : 2 ≤ sift A M 2 := by
        have := card_le_sift A M 2 {1, 2} (by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact ⟨by omega, by omega, h1⟩
          · exact ⟨by omega, by omega, h2⟩)
        simpa using this
      exact ⟨2, b2, by omega⟩
    · have b2 : 2 ≤ sift A M 3 := by
        have := card_le_sift A M 3 {1, 2} (by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact ⟨by omega, by omega, h1⟩
          · exact ⟨by omega, by omega, h2⟩)
        simpa using this
      exact ⟨2, b2, by omega⟩
  · -- neither is covered
    interval_cases q
    · exact ⟨1, b1, by omega⟩
    · have b2 : 2 ≤ sift A M 2 := by
        have := card_le_sift A M 2 {1, 2} (by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact ⟨by omega, by omega, h1⟩
          · exact ⟨by omega, by omega, h2⟩)
        simpa using this
      exact ⟨2, b2, by omega⟩
    · have b3 : 3 ≤ sift A M 3 := by
        have := card_le_sift A M 3 {1, 2, 3} (by
          intro k hk
          simp only [mem_insert, mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact ⟨by omega, by omega, h1⟩
          · exact ⟨by omega, by omega, h2⟩
          · exact ⟨by omega, by omega, h3⟩)
        simpa using this
      exact ⟨3, b3, by omega⟩

/-- The private multiples of a generator `M` with `M ≤ n < 4M` satisfy the sharp inequality
on their own, whatever the other generators are. -/
theorem priv_ineq (A : Finset ℕ) {M n m : ℕ} (hM : 0 < M) (hMn : M ≤ n) (hn4 : n < 4 * M)
    (hnm : n < m) : priv A M m * (n + 1) ≤ 2 * m * priv A M n := by
  rw [priv_eq_sift A hM, priv_eq_sift A hM]
  have hq1 : 1 ≤ n / M := (Nat.one_le_div_iff hM).mpr hMn
  have hq3 : n / M ≤ 3 := by
    have : n / M < 4 := (Nat.div_lt_iff_lt_mul hM).mpr hn4
    omega
  have hqK : n / M ≤ m / M := Nat.div_le_div_right hnm.le
  have key := sift_ineq A M hq1 hq3 hqK
  have h1 : n + 1 ≤ (n / M + 1) * M := by
    have := Nat.lt_mul_div_succ n hM
    rw [Nat.mul_comm] at this
    exact this
  have h2 : m / M * M ≤ m := Nat.div_mul_le_self m M
  calc sift A M (m / M) * (n + 1)
      ≤ sift A M (m / M) * ((n / M + 1) * M) := Nat.mul_le_mul_left _ h1
    _ = (sift A M (m / M) * (n / M + 1)) * M := by ring
    _ ≤ (2 * (m / M) * sift A M (n / M)) * M := Nat.mul_le_mul_right _ key
    _ = 2 * (m / M * M) * sift A M (n / M) := by ring
    _ ≤ 2 * m * sift A M (n / M) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)

/-- Removing generators can only increase the number of private multiples. -/
theorem priv_anti {A A' : Finset ℕ} (h : A' ⊆ A) (M x : ℕ) : priv A M x ≤ priv A' M x := by
  unfold priv
  apply card_le_card
  intro c hc
  simp only [mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.1, fun ⟨a, ha, hac⟩ => hc.2.2 ⟨a, h ha, hac⟩⟩

theorem priv_le_div (A : Finset ℕ) {M : ℕ} (hM : 0 < M) (x : ℕ) : priv A M x ≤ x / M := by
  rw [priv_eq_sift A hM]
  exact sift_le A M _

/-- If more than half of the multiples of `M` up to `n` are private, then the private
multiples of `M` satisfy the sharp inequality on their own. -/
theorem priv_ineq_of_half (A : Finset ℕ) {M n : ℕ} (m : ℕ) (hM : 0 < M)
    (hhalf : n / M + 1 ≤ 2 * priv A M n) : priv A M m * (n + 1) ≤ 2 * m * priv A M n := by
  have h1 : n + 1 ≤ (n / M + 1) * M := by
    have := Nat.lt_mul_div_succ n hM
    rw [Nat.mul_comm] at this
    exact this
  have h2 : priv A M m ≤ m / M := priv_le_div A hM m
  have h3 : m / M * M ≤ m := Nat.div_mul_le_self m M
  calc priv A M m * (n + 1) ≤ (m / M) * ((n / M + 1) * M) := Nat.mul_le_mul h2 h1
    _ = (m / M * M) * (n / M + 1) := by ring
    _ ≤ m * (2 * priv A M n) := Nat.mul_le_mul h3 hhalf
    _ = 2 * m * priv A M n := by ring

/-! ### Peeling and the reduction theorems -/

theorem sharp_empty (n m : ℕ) : Sharp ∅ n m := by
  simp [Sharp]

/-- **Peeling lemma, general form.**  If the sharp inequality holds for `A` and for the
private multiples of a new generator `M`, then it holds for `insert M A`. -/
theorem Sharp.insert_of_priv {A : Finset ℕ} {M n m : ℕ}
    (hp : priv A M m * (n + 1) ≤ 2 * m * priv A M n) (h : Sharp A n m) :
    Sharp (insert M A) n m := by
  unfold Sharp at *
  rw [cnt_insert, cnt_insert]
  calc (cnt A m + priv A M m) * (n + 1)
      = cnt A m * (n + 1) + priv A M m * (n + 1) := Nat.add_mul _ _ _
    _ ≤ 2 * m * cnt A n + 2 * m * priv A M n := Nat.add_le_add h hp
    _ = 2 * m * (cnt A n + priv A M n) := (Nat.mul_add _ _ _).symm

/-- **Peeling lemma.**  If the sharp inequality holds for `A` at `(n, m)`, it still holds
after adding a generator `M` with `M ≤ n < 4M`. -/
theorem Sharp.insert {A : Finset ℕ} {M n m : ℕ} (hM : 0 < M) (hMn : M ≤ n)
    (hn4 : n < 4 * M) (hnm : n < m) (h : Sharp A n m) : Sharp (insert M A) n m :=
  Sharp.insert_of_priv (priv_ineq A hM hMn hn4 hnm) h

/-- **Reduction theorem.**  To prove the sharp inequality for `(A, n, m)` it is enough to
prove it for the generators `a` with `4a ≤ n`. -/
theorem sharp_of_sharp_filter {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (hnm : n < m)
    (h : Sharp (A.filter (fun a => 4 * a ≤ n)) n m) : Sharp A n m := by
  have key : ∀ T : Finset ℕ, (∀ a ∈ T, 0 < a ∧ a ≤ n ∧ n < 4 * a) →
      Sharp (A.filter (fun a => 4 * a ≤ n) ∪ T) n m := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simpa using h
    | insert a T _ ih =>
      intro hT
      rw [union_insert]
      have haT := hT a (mem_insert_self a T)
      exact Sharp.insert haT.1 haT.2.1 haT.2.2 hnm
        (ih (fun b hb => hT b (mem_insert_of_mem hb)))
  have := key (A.filter (fun a => ¬ 4 * a ≤ n)) (by
    intro a ha
    rw [mem_filter] at ha
    refine ⟨?_, hmax a ha.1, by omega⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; exact absurd ha.1 h0
    · exact h)
  rwa [filter_union_filter_not_eq] at this

/-- The sharp inequality holds whenever every generator `a` satisfies `a ≤ n < 4a`. -/
theorem sharp_of_lt_four_mul {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A)
    (hmax : ∀ a ∈ A, a ≤ n) (h4 : ∀ a ∈ A, n < 4 * a) (hnm : n < m) : Sharp A n m := by
  apply sharp_of_sharp_filter h0 hmax hnm
  have : A.filter (fun a => 4 * a ≤ n) = ∅ := by
    rw [filter_eq_empty_iff]
    intro a ha
    have := h4 a ha
    omega
  rw [this]
  exact sharp_empty n m

/-- **General reduction theorem.**  Call a generator `a` *good* for `(A, n)` if `n < 4a`, or
if more than half of the multiples of `a` up to `n` are divisible by no other element of `A`.
Any set `T` of good generators can be thrown away: the sharp inequality for `A \ T` implies
the sharp inequality for `A`. -/
theorem sharp_of_sharp_sdiff {A T : Finset ℕ} {n m : ℕ} (hTA : T ⊆ A) (h0 : 0 ∉ T)
    (hmax : ∀ a ∈ T, a ≤ n) (hnm : n < m)
    (hgood : ∀ a ∈ T, n < 4 * a ∨ n / a + 1 ≤ 2 * priv (A.erase a) a n)
    (h : Sharp (A \ T) n m) : Sharp A n m := by
  have key : ∀ T' : Finset ℕ, T' ⊆ T → Sharp ((A \ T) ∪ T') n m := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => intro _; simpa using h
    | insert a T' haT' ih =>
      intro hsub
      rw [union_insert]
      have haT : a ∈ T := hsub (mem_insert_self a T')
      have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ haT))
      have ih' := ih (fun b hb => hsub (mem_insert_of_mem hb))
      apply Sharp.insert_of_priv _ ih'
      rcases hgood a haT with h4 | hhalf
      · exact priv_ineq _ ha0 (hmax a haT) h4 hnm
      · apply priv_ineq_of_half _ m ha0
        have hsubset : (A \ T) ∪ T' ⊆ A.erase a := by
          intro b hb
          rw [mem_union, mem_sdiff] at hb
          rw [mem_erase]
          rcases hb with ⟨hbA, hbT⟩ | hbT'
          · exact ⟨fun hba => hbT (hba ▸ haT), hbA⟩
          · exact ⟨fun hba => haT' (hba ▸ hbT'), hTA (hsub (mem_insert_of_mem hbT'))⟩
        exact hhalf.trans (Nat.mul_le_mul_left 2 (priv_anti hsubset a n))
  have := key T (Subset.refl T)
  rwa [sdiff_union_of_subset hTA] at this

/-- The sharp inequality holds whenever every generator is good. -/
theorem sharp_of_good {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A) (hmax : ∀ a ∈ A, a ≤ n)
    (hnm : n < m) (hgood : ∀ a ∈ A, n < 4 * a ∨ n / a + 1 ≤ 2 * priv (A.erase a) a n) :
    Sharp A n m := by
  apply sharp_of_sharp_sdiff (Subset.refl A) h0 hmax hnm hgood
  rw [sdiff_self]
  exact sharp_empty n m

/-- If no two distinct generators have a common multiple in `[1, n]`, then every multiple
of `a` up to `n` is private. -/
theorem priv_erase_eq_div {A : Finset ℕ} {n a : ℕ} (ha0 : 0 < a)
    (hlcm : ∀ b ∈ A, b ≠ a → n < Nat.lcm a b) : priv (A.erase a) a n = n / a := by
  rw [priv_eq_sift _ ha0]
  unfold sift
  rw [filter_true_of_mem, Nat.card_Icc, Nat.add_sub_cancel]
  intro k hk
  rw [mem_Icc] at hk
  rintro ⟨b, hb, hdvd⟩
  rw [mem_erase] at hb
  have h1 : Nat.lcm a b ∣ k * a := Nat.lcm_dvd (Dvd.intro_left k rfl) hdvd
  have h2 : Nat.lcm a b ≤ k * a := Nat.le_of_dvd (Nat.mul_pos hk.1 ha0) h1
  have h3 : k * a ≤ n := (Nat.le_div_iff_mul_le ha0).mp hk.2
  have h4 := hlcm b hb.2 hb.1
  omega

/-- The sharp inequality holds when no two distinct generators have a common multiple in
`[1, n]`. -/
theorem sharp_of_lcm {A : Finset ℕ} {n m : ℕ} (h0 : 0 ∉ A) (hmax : ∀ a ∈ A, a ≤ n)
    (hnm : n < m) (hlcm : ∀ a ∈ A, ∀ b ∈ A, b ≠ a → n < Nat.lcm a b) : Sharp A n m := by
  apply sharp_of_good h0 hmax hnm
  intro a ha
  right
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  rw [priv_erase_eq_div ha0 (hlcm a ha)]
  have : 1 ≤ n / a := (Nat.one_le_div_iff ha0).mpr (hmax a ha)
  omega

/-! ### The sharp inequality is sharp -/

theorem sift_empty (M K : ℕ) : sift ∅ M K = K := by
  simp [sift]

theorem cnt_singleton {a : ℕ} (ha : 0 < a) (x : ℕ) : cnt {a} x = x / a := by
  have := cnt_insert ∅ a x
  rw [priv_eq_sift ∅ ha, sift_empty, cnt_empty, zero_add] at this
  simpa using this

/-- Equality holds in the sharp inequality for a single generator `a`, with `n = 2a - 1`
and `m = 2a`.  So neither the factor `2` nor the `n + 1` can be improved. -/
theorem sharp_singleton_eq {a : ℕ} (ha : 0 < a) :
    cnt {a} (2 * a) * ((2 * a - 1) + 1) = 2 * (2 * a) * cnt {a} (2 * a - 1) := by
  rw [cnt_singleton ha, cnt_singleton ha]
  have h1 : 2 * a / a = 2 := Nat.mul_div_cancel 2 ha
  have h2 : (2 * a - 1) / a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [h1, h2]
  omega

/-! ### From the sharp form to Erdős's inequality, and back -/

/-- The sharp inequality implies Erdős's strict inequality. -/
theorem lt_of_sharp {A : Finset ℕ} {a n m : ℕ} (ha : a ∈ A) (ha0 : 0 < a) (han : a ≤ n)
    (hnm : n < m) (h : Sharp A n m) :
    (cnt A m : ℚ) / m < 2 * (cnt A n : ℚ) / n := by
  have hn : 0 < n := lt_of_lt_of_le ha0 han
  have hm : 0 < m := lt_trans hn hnm
  have hcn : 0 < cnt A n := cnt_pos ha ha0 han
  have hcm : 0 < cnt A m := lt_of_lt_of_le hcn (cnt_mono A hnm.le)
  unfold Sharp at h
  have key : cnt A m * n < 2 * cnt A n * m := by
    calc cnt A m * n < cnt A m * (n + 1) := Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self n) hcm
      _ ≤ 2 * m * cnt A n := h
      _ = 2 * cnt A n * m := by ring
  rw [div_lt_div_iff₀ (by exact_mod_cast hm) (by exact_mod_cast hn)]
  exact_mod_cast key

/-- Scaling all generators by `g` and passing from `x` to `g * x + r` with `r < g` does not
change the count. -/
theorem cnt_image_mul (A : Finset ℕ) {g : ℕ} (hg : 0 < g) (x r : ℕ) (hr : r < g) :
    cnt (A.image (fun a => g * a)) (g * x + r) = cnt A x := by
  unfold cnt
  symm
  apply card_bij (fun c _ => g * c)
  · intro c hc
    simp only [mem_filter, mem_Icc, mem_image] at hc ⊢
    obtain ⟨⟨hc1, hc2⟩, a, ha, hac⟩ := hc
    refine ⟨⟨Nat.mul_pos hg hc1, ?_⟩, g * a, ⟨a, ha, rfl⟩, Nat.mul_dvd_mul_left g hac⟩
    calc g * c ≤ g * x := Nat.mul_le_mul_left g hc2
      _ ≤ g * x + r := Nat.le_add_right _ _
  · intro c₁ _ c₂ _ h
    exact Nat.eq_of_mul_eq_mul_left hg h
  · intro c hc
    simp only [mem_filter, mem_Icc, mem_image] at hc
    obtain ⟨⟨hc1, hc2⟩, a', ⟨a, ha, rfl⟩, ⟨t, rfl⟩⟩ := hc
    refine ⟨a * t, ?_, by ring⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨?_, ?_⟩, a, ha, Dvd.intro t rfl⟩
    · rcases Nat.eq_zero_or_pos (a * t) with h | h
      · rw [Nat.mul_assoc, h] at hc1; simp at hc1
      · exact h
    · by_contra hlt
      rw [not_le] at hlt
      have h1 : g * (x + 1) ≤ g * (a * t) := Nat.mul_le_mul_left g hlt
      have h2 : g * a * t = g * (a * t) := Nat.mul_assoc g a t
      have h3 : g * (x + 1) = g * x + g := Nat.mul_succ g x
      omega

/-- If Erdős's strict inequality holds for all sets, then the sharp inequality holds for all
sets.  (Scale `A` by a large factor `g`; then `n` may be replaced by `g(n+1) - 1`.) -/
theorem sharp_of_erdos
    (H : ∀ A : Finset ℕ, A.Nonempty → 0 ∉ A → 1 ∉ A → ∀ n m : ℕ, n < m → (∀ a ∈ A, a ≤ n) →
      (cnt A m : ℚ) / m < 2 * (cnt A n : ℚ) / n)
    {A : Finset ℕ} (hA : A.Nonempty) (h0 : 0 ∉ A) {n m : ℕ} (hnm : n < m)
    (hmax : ∀ a ∈ A, a ≤ n) : Sharp A n m := by
  by_contra hns
  unfold Sharp at hns
  rw [not_le] at hns
  set F := cnt A m with hF
  set f := cnt A n with hf
  -- scale by `g = F + 2`
  have hg : 0 < F + 2 := by omega
  have hA' : (A.image (fun a => (F + 2) * a)).Nonempty := hA.image _
  have h0' : 0 ∉ A.image (fun a => (F + 2) * a) := by
    simp only [mem_image, not_exists, not_and]
    intro a ha h
    rcases Nat.mul_eq_zero.mp h with h | h
    · omega
    · exact h0 (h ▸ ha)
  have h1' : 1 ∉ A.image (fun a => (F + 2) * a) := by
    simp only [mem_image, not_exists, not_and]
    intro a _ h
    have := Nat.eq_one_of_mul_eq_one_right h
    omega
  have hnm' : (F + 2) * n + (F + 1) < (F + 2) * m := by
    have : (F + 2) * (n + 1) ≤ (F + 2) * m := Nat.mul_le_mul_left _ hnm
    have h3 : (F + 2) * (n + 1) = (F + 2) * n + (F + 2) := Nat.mul_succ _ n
    omega
  have hmax' : ∀ a' ∈ A.image (fun a => (F + 2) * a), a' ≤ (F + 2) * n + (F + 1) := by
    intro a' ha'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp ha'
    calc (F + 2) * a ≤ (F + 2) * n := Nat.mul_le_mul_left _ (hmax a ha)
      _ ≤ (F + 2) * n + (F + 1) := Nat.le_add_right _ _
  have key := H _ hA' h0' h1' _ _ hnm' hmax'
  have e1 : cnt (A.image (fun a => (F + 2) * a)) ((F + 2) * m) = F := by
    have := cnt_image_mul A hg m 0 hg
    simpa using this
  have e2 : cnt (A.image (fun a => (F + 2) * a)) ((F + 2) * n + (F + 1)) = f :=
    cnt_image_mul A hg n (F + 1) (by omega)
  rw [e1, e2] at key
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have hn : 0 < n := lt_of_lt_of_le ha0 (hmax a ha)
  have hm : 0 < m := lt_trans hn hnm
  have hn' : (0 : ℚ) < (((F + 2) * n + (F + 1) : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < (F + 2) * n + (F + 1))
  have hm' : (0 : ℚ) < (((F + 2) * m : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos hg hm
  rw [div_lt_div_iff₀ hm' hn'] at key
  have key' : F * ((F + 2) * n + (F + 1)) < 2 * f * ((F + 2) * m) := by
    exact_mod_cast key
  -- `hns : 2 * m * f < F * (n + 1)`
  have h3 : (F + 2) * (2 * m * f + 1) ≤ (F + 2) * (F * (n + 1)) :=
    Nat.mul_le_mul_left _ hns
  nlinarith [key', h3]

/-! ### Statements in the form used by `google-deepmind/formal-conjectures` -/

/-- The count appearing in the `formal-conjectures` statement of Erdős 488 is `cnt`. -/
theorem card_filter_eq_cnt (A : Finset ℕ) (x : ℕ) :
    ((Finset.Icc 1 x).filter (· ∈ {n : ℕ | n ≥ 1 ∧ ∃ a ∈ A, a ∣ n})).card = cnt A x := by
  unfold cnt
  congr 1
  ext c
  simp only [mem_filter, mem_Icc, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h, -, h'⟩; exact ⟨h, h'⟩
  · rintro ⟨h, h'⟩; exact ⟨h, h.1, h'⟩

theorem le_of_max_le {A : Finset ℕ} {n : ℕ} (h : A.max ≤ n) : ∀ a ∈ A, a ≤ n := by
  intro a ha
  exact WithBot.coe_le_coe.mp ((Finset.le_max ha).trans h)

/-- The statement of Erdős Problem 488 exactly as in `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/488.lean`).  It is an open problem. -/
def Erdos488Statement : Prop :=
  ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n

/-- The sharp form of Erdős Problem 488: for every finite set `A` of positive integers and
all `m > n ≥ max A`, `|B ∩ [1,m]| · (n+1) ≤ 2 · m · |B ∩ [1,n]|`. -/
def SharpStatement : Prop :=
  ∀ (A : Finset ℕ), 0 ∉ A → ∀ n m : ℕ, n < m → (∀ a ∈ A, a ≤ n) → Sharp A n m

/-- **Erdős Problem 488 is equivalent to its sharp form.** -/
theorem erdos_iff_sharp : Erdos488Statement ↔ SharpStatement := by
  constructor
  · intro H A h0 n m hnm hmax
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact sharp_empty n m
    · refine sharp_of_erdos ?_ hA h0 hnm hmax
      intro A' hA' h0' h1' n' m' hnm' hmax'
      have := H A' hA' h0' h1' n' m' hnm' (Finset.max_le (fun a ha =>
        WithBot.coe_le_coe.mpr (hmax' a ha)))
      rw [card_filter_eq_cnt, card_filter_eq_cnt] at this
      exact this
  · intro H A hA h0 _ n m hnm hmax
    have hmax' := le_of_max_le hmax
    obtain ⟨a, ha⟩ := hA
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
    have := lt_of_sharp ha ha0 (hmax' a ha) hnm (H A h0 n m hnm hmax')
    rw [card_filter_eq_cnt, card_filter_eq_cnt]
    exact this

/-- **A proved special case of Erdős Problem 488.**  The inequality of the problem holds, in
exactly the form of the `formal-conjectures` statement, under the additional hypothesis that
`n < 4a` for every `a ∈ A` (that is, `max A ≤ n < 4 · min A`). -/
theorem erdos_488_of_lt_four_mul : ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n → (∀ a ∈ A, n < 4 * a) →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA h0 _ n m hnm hmax h4
  have hmax' := le_of_max_le hmax
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have := lt_of_sharp ha ha0 (hmax' a ha) hnm (sharp_of_lt_four_mul h0 hmax' h4 hnm)
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

/-- **Another proved special case.**  The inequality of Erdős Problem 488 holds, in the form
of the `formal-conjectures` statement, when no two distinct elements of `A` have a common
multiple in `[1, n]`. -/
theorem erdos_488_of_lcm : ∀ (A : Finset ℕ), A.Nonempty →
    0 ∉ A → 1 ∉ A →
    letI B := {n ≥ 1 | ∃ a ∈ A, a ∣ n}
    ∀ n : ℕ, ∀ m > n, A.max ≤ n → (∀ a ∈ A, ∀ b ∈ A, b ≠ a → n < Nat.lcm a b) →
      ((Finset.Icc 1 m).filter (· ∈ B)).card / (m : ℚ) <
        2 * ((Finset.Icc 1 n).filter (· ∈ B)).card / n := by
  intro A hA h0 _ n m hnm hmax hlcm
  have hmax' := le_of_max_le hmax
  obtain ⟨a, ha⟩ := hA
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  have := lt_of_sharp ha ha0 (hmax' a ha) hnm (sharp_of_lcm h0 hmax' hnm hlcm)
  rw [card_filter_eq_cnt, card_filter_eq_cnt]
  exact this

end Erdos488
