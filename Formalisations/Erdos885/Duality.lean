/-
Erdős Problem 885 (factor difference sets): a symmetry of the problem.

The problem is OPEN.  Nothing in this file solves it.  See the README in this folder.
-/
import Formalisations.Erdos885.Basic
import Mathlib.Data.Finset.Max

/-!
# Erdős Problem 885: duality

`m` integers with `r` common factor differences are the same thing as a rectangle of perfect
squares `4 N + d²`.  A rectangle can be read in two ways, and this gives

  `HasCommon m r ↔ HasCommon (r - 1) (m + 1)`   (for `m ≥ 1`, `r ≥ 2`).

Explicitly: if `4 Nᵢ + dⱼ² = sᵢⱼ²` and `d₁` is the smallest difference, then the `r - 1`
integers `dⱼ² - d₁²` (`j ≥ 2`) have the `m + 1` common factor differences `2 d₁` and `2 sᵢ₁`,
because `4 (dⱼ² - d₁²) + (2 sᵢ₁)² = (2 sᵢⱼ)²` and `4 (dⱼ² - d₁²) + (2 d₁)² = (2 dⱼ)²`.

In particular the case `k` of the problem (`HasCommon k k`) is equivalent to
`HasCommon (k - 1) (k + 1)`.
-/

namespace Erdos885

/-- One direction of the duality: from `m` integers with `r` common factor differences to
`r - 1` integers with `m + 1` common factor differences. -/
theorem HasCommon.dual {m r : ℕ} (h : HasCommon m r) (hm : 1 ≤ m) (hr : 2 ≤ r) :
    HasCommon (r - 1) (m + 1) := by
  obtain ⟨Ns, Ds, hpos, hNs, hDs, hsq⟩ := (hasCommon_iff_squares hm).mp h
  have hDne : Ds.Nonempty := Finset.card_pos.mp (by omega)
  -- the smallest difference
  set d₁ := Ds.min' hDne with hd₁
  have hd₁mem : d₁ ∈ Ds := Finset.min'_mem Ds hDne
  have hd₁le : ∀ d ∈ Ds, d₁ ≤ d := fun d hd => Finset.min'_le Ds d hd
  -- the square root of `4 n + d₁²`
  choose! s hs using fun n (hn : n ∈ Ns) => hsq n hn d₁ hd₁mem
  -- new integers and new differences
  let Ns' : Finset ℕ := (Ds.erase d₁).image fun d => d ^ 2 - d₁ ^ 2
  let Ds' : Finset ℕ := insert (2 * d₁) (Ns.image fun n => 2 * s n)
  have hlt : ∀ d ∈ Ds.erase d₁, d₁ < d := fun d hd =>
    lt_of_le_of_ne (hd₁le d (Finset.mem_of_mem_erase hd)) (Ne.symm (Finset.ne_of_mem_erase hd))
  have hsqlt : ∀ d ∈ Ds.erase d₁, d₁ ^ 2 < d ^ 2 := fun d hd =>
    Nat.pow_lt_pow_left (hlt d hd) (by norm_num)
  refine hasCommon_of_squares (Ns := Ns') (Ds := Ds') ?_ ?_ ?_ ?_ (by omega)
  · -- the new integers are positive
    intro n hn
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn
    have := hsqlt d hd
    omega
  · -- there are `r - 1` of them
    have hinj : Set.InjOn (fun d => d ^ 2 - d₁ ^ 2) (Ds.erase d₁ : Set ℕ) := by
      intro a ha b hb hab
      have h1 := hsqlt a ha
      have h2 := hsqlt b hb
      have h3 : a ^ 2 = b ^ 2 := by
        have : a ^ 2 - d₁ ^ 2 = b ^ 2 - d₁ ^ 2 := hab
        omega
      exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h3
    rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hd₁mem, hDs]
  · -- there are `m + 1` new differences
    have hinj : Set.InjOn (fun n => 2 * s n) (Ns : Set ℕ) := by
      intro a ha b hb hab
      have h1 := hs a ha
      have h2 := hs b hb
      have h3 : s a = s b := by
        have : 2 * s a = 2 * s b := hab
        omega
      rw [h3] at h1
      omega
    have hnot : 2 * d₁ ∉ Ns.image fun n => 2 * s n := by
      intro hmem
      obtain ⟨n, hn, hn2⟩ := Finset.mem_image.mp hmem
      have h1 := hs n hn
      have h2 : s n = d₁ := by omega
      rw [h2] at h1
      have := hpos n hn
      omega
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, hNs]
  · -- every `4 N' + d'²` is a perfect square
    intro n' hn' d' hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hn'
    have hdDs : d ∈ Ds := Finset.mem_of_mem_erase hd
    have hlt' := hsqlt d hd
    rcases Finset.mem_insert.mp hd' with rfl | hd'
    · refine ⟨2 * d, ?_⟩
      have e1 : (2 * d) ^ 2 = 4 * d ^ 2 := by ring
      have e2 : (2 * d₁) ^ 2 = 4 * d₁ ^ 2 := by ring
      omega
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd'
      obtain ⟨t, ht⟩ := hsq n hn d hdDs
      have h1 := hs n hn
      refine ⟨2 * t, ?_⟩
      have e1 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
      have e2 : (2 * s n) ^ 2 = 4 * s n ^ 2 := by ring
      omega

/-- **Duality.**  For `m ≥ 1` and `r ≥ 2`: there are `m` integers with `r` common factor
differences if and only if there are `r - 1` integers with `m + 1` common factor differences. -/
theorem hasCommon_iff_dual {m r : ℕ} (hm : 1 ≤ m) (hr : 2 ≤ r) :
    HasCommon m r ↔ HasCommon (r - 1) (m + 1) := by
  constructor
  · exact fun h => h.dual hm hr
  · intro h
    have h2 := h.dual (by omega) (by omega)
    have e1 : m + 1 - 1 = m := by omega
    have e2 : r - 1 + 1 = r := by omega
    rwa [e1, e2] at h2

/-- The case `k ≥ 2` of Erdős Problem 885 asks for `k` integers with `k` common factor
differences.  Equivalently: `k - 1` integers with `k + 1` common factor differences. -/
theorem erdos885For_iff_dual {k : ℕ} (hk : 2 ≤ k) :
    Erdos885For k ↔ HasCommon (k - 1) (k + 1) := by
  rw [erdos885For_iff_hasCommon]
  exact hasCommon_iff_dual (by omega) hk

end Erdos885
