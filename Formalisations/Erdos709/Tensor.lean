/-
Erdős Problem 709 (https://www.erdosproblems.com/709): products of line configurations, and the
first explicit lower bounds.

The problem is OPEN.  This file does not solve it.

`Basic.lean` proves: if a set `L` of lines with distinct slopes has fewer than `|L|` points in
its slices at the times `1, …, r`, then `f n ≥ r + 1` for every `n` above that number of points.

Here we show how to build such sets of lines.  The *product* of two configurations with base
`β` has the lines `(X + β * X', E + β * E')`.  If `β` is larger than every slope of the first
factor, the number of lines multiplies, while the number of points in each slice at most
multiplies (`card_tensor`, `card_slice_tensor_le`).  So if a configuration `L` has `g` lines
and slices of sizes `σ_1, …, σ_r`, its `k`-th power has `g ^ k` lines and at most
`σ_1 ^ k + ⋯ + σ_r ^ k` points (`le_f_of_tensorPow`).  A configuration with `g > max σ_t` is
therefore enough: take `k` large.

Proved here, with no `sorry`:

* `le_f_of_tensorList` : the same for a product of several different configurations;
* `three_le_f` : `f n ≥ 3` for every `n ≥ 6`  (six lines, slices of sizes 2 and 3);
* `four_le_f_of_ruzsa` : `f n ≥ 4` for every `n ≥ 28` (the square of a six-line configuration
  with three slices of size 3; the six lines are a classical example of Ruzsa on sums and
  differences).  `Small.lean` improves 28 to 17.
-/
import Formalisations.Erdos709.Basic
import Mathlib.Data.Finset.Prod

namespace Erdos709

open Finset

/-! ### Products -/

/-- The product of two line configurations with base `β`. -/
def tensor (β : ℕ) (L L' : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (L ×ˢ L').image (fun q => (q.1.1 + β * q.2.1, q.1.2 + β * q.2.2))

lemma val_tensor (t β : ℕ) (p p' : ℕ × ℕ) :
    val t (p.1 + β * p'.1, p.2 + β * p'.2) = val t p + β * val t p' := by
  simp only [val]; ring

lemma slice_tensor_subset (β : ℕ) (L L' : Finset (ℕ × ℕ)) (t : ℕ) :
    slice (tensor β L L') t ⊆
      (slice L t ×ˢ slice L' t).image (fun uv => uv.1 + β * uv.2) := by
  intro x hx
  simp only [slice, tensor, Finset.mem_image, Finset.mem_product] at hx ⊢
  obtain ⟨_, ⟨⟨p, p'⟩, ⟨hp, hp'⟩, rfl⟩, rfl⟩ := hx
  exact ⟨(val t p, val t p'), ⟨⟨p, hp, rfl⟩, ⟨p', hp', rfl⟩⟩, (val_tensor t β p p').symm⟩

/-- The slices of a product have at most the product of the numbers of points. -/
lemma card_slice_tensor_le (β : ℕ) (L L' : Finset (ℕ × ℕ)) (t : ℕ) :
    (slice (tensor β L L') t).card ≤ (slice L t).card * (slice L' t).card :=
  (Finset.card_le_card (slice_tensor_subset β L L' t)).trans
    (Finset.card_image_le.trans (Finset.card_product _ _).le)

private lemma slope_inj {β : ℕ} {L L' : Finset (ℕ × ℕ)}
    (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)))
    (hinj' : Set.InjOn Prod.snd (L' : Set (ℕ × ℕ)))
    (hβ : ∀ p ∈ L, p.2 < β) {q q' : (ℕ × ℕ) × (ℕ × ℕ)} (hq : q ∈ L ×ˢ L')
    (hq' : q' ∈ L ×ˢ L') (h : q.1.2 + β * q.2.2 = q'.1.2 + β * q'.2.2) : q = q' := by
  rw [Finset.mem_product] at hq hq'
  have h1 : q.1.2 < β := hβ _ hq.1
  have h2 : q'.1.2 < β := hβ _ hq'.1
  have h3 : q.1.2 = q'.1.2 := by
    have h5 := congrArg (· % β) h
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using h5
  have h4 : q.2.2 = q'.2.2 := by
    rw [h3] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)
  exact Prod.ext (hinj hq.1 hq'.1 h3) (hinj' hq.2 hq'.2 h4)

/-- The slopes of a product are again pairwise distinct. -/
lemma injOn_tensor {β : ℕ} {L L' : Finset (ℕ × ℕ)}
    (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)))
    (hinj' : Set.InjOn Prod.snd (L' : Set (ℕ × ℕ))) (hβ : ∀ p ∈ L, p.2 < β) :
    Set.InjOn Prod.snd (tensor β L L' : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  simp only [tensor, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨q', hq', rfl⟩ := hy
  rw [slope_inj hinj hinj' hβ hq hq' hxy]

/-- The number of lines of a product is the product of the numbers of lines. -/
lemma card_tensor {β : ℕ} {L L' : Finset (ℕ × ℕ)}
    (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)))
    (hinj' : Set.InjOn Prod.snd (L' : Set (ℕ × ℕ))) (hβ : ∀ p ∈ L, p.2 < β) :
    (tensor β L L').card = L.card * L'.card := by
  rw [tensor, Finset.card_image_of_injOn, Finset.card_product]
  intro q hq q' hq' h
  exact slope_inj hinj hinj' hβ (Finset.mem_coe.mp hq) (Finset.mem_coe.mp hq')
    (congrArg Prod.snd h)

/-! ### Powers -/

/-- The `k`-th power of a line configuration. -/
def tensorPow (L : Finset (ℕ × ℕ)) : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0)}
  | k + 1 => tensor (L.sup Prod.snd + 1) L (tensorPow L k)

private lemma lt_sup_succ (L : Finset (ℕ × ℕ)) : ∀ p ∈ L, p.2 < L.sup Prod.snd + 1 :=
  fun _ hp => Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hp)

lemma injOn_tensorPow {L : Finset (ℕ × ℕ)} (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ))) :
    ∀ k, Set.InjOn Prod.snd (tensorPow L k : Set (ℕ × ℕ))
  | 0 => by simp [tensorPow]
  | k + 1 => injOn_tensor hinj (injOn_tensorPow hinj k) (lt_sup_succ L)

lemma card_tensorPow {L : Finset (ℕ × ℕ)} (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ))) :
    ∀ k, (tensorPow L k).card = L.card ^ k
  | 0 => by simp [tensorPow]
  | k + 1 => by
    rw [tensorPow, card_tensor hinj (injOn_tensorPow hinj k) (lt_sup_succ L),
      card_tensorPow hinj k, pow_succ, mul_comm]

lemma card_slice_tensorPow_le (L : Finset (ℕ × ℕ)) (t : ℕ) :
    ∀ k, (slice (tensorPow L k) t).card ≤ (slice L t).card ^ k
  | 0 => by simp [tensorPow, slice]
  | k + 1 => by
    rw [pow_succ, mul_comm]
    exact (card_slice_tensor_le _ L (tensorPow L k) t).trans
      (Nat.mul_le_mul_left _ (card_slice_tensorPow_le L t k))

lemma points_tensorPow_le (L : Finset (ℕ × ℕ)) (r k : ℕ) :
    points (tensorPow L k) r ≤ ∑ t ∈ Finset.Icc 1 r, (slice L t).card ^ k :=
  Finset.sum_le_sum (fun t _ => card_slice_tensorPow_le L t k)

/-- **Powers of a configuration.**  If `L` has distinct slopes and
`σ_1 ^ k + ⋯ + σ_r ^ k < |L| ^ k`, where `σ_t` is the number of points of the slice of `L` at
time `t`, then `f n ≥ r + 1` for every `n > σ_1 ^ k + ⋯ + σ_r ^ k`. -/
theorem le_f_of_tensorPow (L : Finset (ℕ × ℕ)) (r k n : ℕ)
    (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)))
    (h : ∑ t ∈ Finset.Icc 1 r, (slice L t).card ^ k < L.card ^ k)
    (hn : ∑ t ∈ Finset.Icc 1 r, (slice L t).card ^ k < n) : (r : ℝ) + 1 ≤ f n :=
  le_f_of_lines (tensorPow L k) r n (injOn_tensorPow hinj k)
    ((points_tensorPow_le L r k).trans_lt (by rwa [card_tensorPow hinj k]))
    ((points_tensorPow_le L r k).trans_lt hn)

/-- The same with a uniform bound `σ` on the sizes of the slices: `r * σ ^ k < |L| ^ k` is
enough. -/
theorem le_f_of_uniform (L : Finset (ℕ × ℕ)) (r σ k n : ℕ)
    (hinj : Set.InjOn Prod.snd (L : Set (ℕ × ℕ)))
    (hσ : ∀ t ∈ Finset.Icc 1 r, (slice L t).card ≤ σ)
    (h : r * σ ^ k < L.card ^ k) (hn : r * σ ^ k < n) : (r : ℝ) + 1 ≤ f n := by
  have hsum : ∑ t ∈ Finset.Icc 1 r, (slice L t).card ^ k ≤ r * σ ^ k := by
    calc ∑ t ∈ Finset.Icc 1 r, (slice L t).card ^ k
        ≤ ∑ _t ∈ Finset.Icc 1 r, σ ^ k :=
          Finset.sum_le_sum (fun t ht => Nat.pow_le_pow_left (hσ t ht) k)
      _ = r * σ ^ k := by simp
  exact le_f_of_tensorPow L r k n hinj (hsum.trans_lt h) (hsum.trans_lt hn)

/-! ### Products of several configurations -/

/-- The product of a list of line configurations. -/
def tensorList : List (Finset (ℕ × ℕ)) → Finset (ℕ × ℕ)
  | [] => {(0, 0)}
  | L :: Ls => tensor (L.sup Prod.snd + 1) L (tensorList Ls)

lemma injOn_tensorList : ∀ Ls : List (Finset (ℕ × ℕ)),
    (∀ L ∈ Ls, Set.InjOn Prod.snd (L : Set (ℕ × ℕ))) →
    Set.InjOn Prod.snd (tensorList Ls : Set (ℕ × ℕ))
  | [], _ => by simp [tensorList]
  | L :: Ls, h =>
    injOn_tensor (h L List.mem_cons_self)
      (injOn_tensorList Ls (fun L' hL' => h L' (List.mem_cons_of_mem _ hL'))) (lt_sup_succ L)

lemma card_tensorList : ∀ Ls : List (Finset (ℕ × ℕ)),
    (∀ L ∈ Ls, Set.InjOn Prod.snd (L : Set (ℕ × ℕ))) →
    (tensorList Ls).card = (Ls.map Finset.card).prod
  | [], _ => by simp [tensorList]
  | L :: Ls, h => by
    have h' : ∀ L' ∈ Ls, Set.InjOn Prod.snd (L' : Set (ℕ × ℕ)) :=
      fun L' hL' => h L' (List.mem_cons_of_mem _ hL')
    rw [tensorList, card_tensor (h L List.mem_cons_self) (injOn_tensorList Ls h')
      (lt_sup_succ L), card_tensorList Ls h', List.map_cons, List.prod_cons]

lemma card_slice_tensorList_le (t : ℕ) : ∀ Ls : List (Finset (ℕ × ℕ)),
    (slice (tensorList Ls) t).card ≤ (Ls.map (fun L => (slice L t).card)).prod
  | [] => by simp [tensorList, slice]
  | L :: Ls => by
    rw [List.map_cons, List.prod_cons]
    exact (card_slice_tensor_le _ L (tensorList Ls) t).trans
      (Nat.mul_le_mul_left _ (card_slice_tensorList_le t Ls))

lemma points_tensorList_le (Ls : List (Finset (ℕ × ℕ))) (r : ℕ) :
    points (tensorList Ls) r
      ≤ ∑ t ∈ Finset.Icc 1 r, (Ls.map (fun L => (slice L t).card)).prod :=
  Finset.sum_le_sum (fun t _ => card_slice_tensorList_le t Ls)

/-- **Products of several configurations.**  If the configurations `L_1, …, L_j` have distinct
slopes and `∑_t ∏_i σ_t(L_i) < ∏_i |L_i|`, where `σ_t(L)` is the number of points of the slice
of `L` at time `t` and the sum is over the times `1, …, r`, then `f n ≥ r + 1` for every `n`
larger than that sum. -/
theorem le_f_of_tensorList (Ls : List (Finset (ℕ × ℕ))) (r n : ℕ)
    (hinj : ∀ L ∈ Ls, Set.InjOn Prod.snd (L : Set (ℕ × ℕ)))
    (h : ∑ t ∈ Finset.Icc 1 r, (Ls.map (fun L => (slice L t).card)).prod
      < (Ls.map Finset.card).prod)
    (hn : ∑ t ∈ Finset.Icc 1 r, (Ls.map (fun L => (slice L t).card)).prod < n) :
    (r : ℝ) + 1 ≤ f n :=
  le_f_of_lines (tensorList Ls) r n (injOn_tensorList Ls hinj)
    ((points_tensorList_le Ls r).trans_lt (by rwa [card_tensorList Ls hinj]))
    ((points_tensorList_le Ls r).trans_lt hn)

/-! ### Two explicit configurations -/

/-- Six lines whose slices at the times 1 and 2 are `{10, 11}` and `{12, 14, 18}`: five points
in total. -/
def sixLines : Finset (ℕ × ℕ) := {(8, 2), (6, 4), (2, 8), (10, 1), (8, 3), (4, 7)}

/-- Six lines whose slices at the times 1, 2 and 3 are `{6, 8, 12}`, `{10, 12, 13}` and
`{12, 14, 18}`: three points each. -/
def ruzsaLines : Finset (ℕ × ℕ) := {(2, 4), (6, 2), (0, 6), (12, 0), (3, 5), (11, 1)}

/-- **`f n ≥ 3` for every `n ≥ 6`.** -/
theorem three_le_f {n : ℕ} (hn : 6 ≤ n) : 3 ≤ f n := by
  have h5 : points sixLines 2 = 5 := by decide
  have h := le_f_of_lines sixLines 2 n (Finset.card_image_iff.mp (by decide))
    (by rw [h5]; decide) (by omega)
  norm_num at h ⊢
  exact h

/-- `f n ≥ 4` for every `n ≥ 28`, from the square of Ruzsa's six lines.  (`Small.lean` improves
28 to 17 with a different configuration.) -/
theorem four_le_f_of_ruzsa {n : ℕ} (hn : 28 ≤ n) : 4 ≤ f n := by
  have h27 : ∑ t ∈ Finset.Icc 1 3, (slice ruzsaLines t).card ^ 2 = 27 := by decide
  have h := le_f_of_tensorPow ruzsaLines 3 2 n (Finset.card_image_iff.mp (by decide))
    (by rw [h27]; decide) (by omega)
  norm_num at h ⊢
  exact h

end Erdos709
