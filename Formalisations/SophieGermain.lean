/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.NormNum.Prime

/-!
# Sophie Germain's theorem

Around 1820 Sophie Germain proved the first general result towards Fermat's Last Theorem.
A prime `p` is a *Sophie Germain prime* if `2 * p + 1` is also prime.

**Theorem** (Sophie Germain). Let `p` be an odd prime such that `2 * p + 1` is prime. If
`x ^ p + y ^ p = z ^ p` for integers `x`, `y`, `z`, then `p` divides `x * y * z`.

In other words the "first case" of Fermat's Last Theorem holds for every Sophie Germain prime
exponent.

## Main results

* `SophieGermain.dvd_mul_mul_of_add_add_eq_zero`: the symmetric form: if
  `x ^ p + y ^ p + z ^ p = 0` then `p ∣ x * y * z`.
* `SophieGermain.dvd_mul_mul_of_add_eq`: if `x ^ p + y ^ p = z ^ p` then `p ∣ x * y * z`.
* `SophieGermain.fermat_first_case`: if `p` divides none of `x`, `y`, `z` then
  `x ^ p + y ^ p ≠ z ^ p`.

## Proof sketch

Write `q = 2 * p + 1`. By Fermat's little theorem every `p`-th power is `0`, `1` or `-1` modulo
`q`, so three `p`-th powers summing to zero modulo `q` must include one divisible by `q`.

Suppose `x ^ p + y ^ p + z ^ p = 0` with `x`, `y`, `z` pairwise coprime and none divisible by `p`.
Then `q` divides one of them, say `x`. Factor `y ^ p + z ^ p = (y + z) * S` where
`S = ∑ i < p, y ^ i * (-z) ^ (p - 1 - i)`. Modulo any prime dividing `y + z` we have
`S ≡ p * y ^ (p - 1)`, from which `y + z` and `S` are coprime (using `p ∤ x`), hence both are
`p`-th powers: `y + z = a ^ p` and `S = t ^ p`. Likewise `x + z = b ^ p` and `x + y = c ^ p`.
Then `b ^ p + c ^ p - a ^ p = 2 * x ≡ 0` modulo `q`, so `q` divides one of `a`, `b`, `c`; it cannot
be `b` or `c` since `q ∣ x` and `x`, `y`, `z` are pairwise coprime, so `q ∣ a`, i.e.
`y + z ≡ 0`. Therefore `t ^ p = S ≡ p * y ^ (p - 1)` modulo `q`, and `y ≡ c ^ p ≡ ±1`, giving
`t ^ p ≡ p`. But `p` is not `0`, `1` or `-1` modulo `q = 2 * p + 1`, a contradiction.
-/

open Finset

namespace SophieGermain

/-- The cofactor `S` in the factorisation `u ^ p + v ^ p = (u + v) * S` for odd `p`. -/
def cofactor (p : ℕ) (u v : ℤ) : ℤ := ∑ i ∈ range p, u ^ i * (-v) ^ (p - 1 - i)

lemma cofactor_mul {p : ℕ} (hp : Odd p) (u v : ℤ) : cofactor p u v * (u + v) = u ^ p + v ^ p := by
  have h := (Commute.all u (-v)).geom_sum₂_mul p
  rw [hp.neg_pow, sub_neg_eq_add, sub_neg_eq_add] at h
  exact h

/-- Modulo any `r` dividing `u + v`, the cofactor is congruent to `p * u ^ (p - 1)`. -/
lemma cofactor_cast_eq {p r : ℕ} {u v : ℤ} (h : ((u + v : ℤ) : ZMod r) = 0) :
    ((cofactor p u v : ℤ) : ZMod r) = p * (u : ZMod r) ^ (p - 1) := by
  have hv : (-(v : ZMod r)) = u := by
    push_cast at h
    linear_combination -h
  have hterm : ∀ i ∈ range p, (u : ZMod r) ^ i * (u : ZMod r) ^ (p - 1 - i) = (u : ZMod r) ^ (p - 1) := by
    intro i hi
    rw [← pow_add]
    congr 1
    have := mem_range.mp hi
    omega
  simp only [cofactor]
  push_cast
  rw [hv, sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul]

section ModQ

variable {p q : ℕ} [Fact q.Prime]

/-- Modulo the prime `q = 2 * p + 1`, every `p`-th power is `0`, `1` or `-1`. -/
lemma pow_eq_zero_or_one_or_neg_one (hq : q = 2 * p + 1) (hp : p ≠ 0) (a : ZMod q) :
    a ^ p = 0 ∨ a ^ p = 1 ∨ a ^ p = -1 := by
  by_cases ha : a = 0
  · left
    rw [ha, zero_pow hp]
  · right
    have h := ZMod.pow_card_sub_one_eq_one ha
    have h2 : (a ^ p - 1) * (a ^ p + 1) = 0 := by
      have e : q - 1 = p * 2 := by omega
      rw [e, pow_mul] at h
      linear_combination h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl (sub_eq_zero.mp h3)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h3)

/-- Modulo a prime `q ≥ 5`, a sum of three numbers each equal to `1` or `-1` is nonzero. -/
lemma add_add_ne_zero (hq : 5 ≤ q) {s₁ s₂ s₃ : ZMod q} (h₁ : s₁ = 1 ∨ s₁ = -1)
    (h₂ : s₂ = 1 ∨ s₂ = -1) (h₃ : s₃ = 1 ∨ s₃ = -1) : s₁ + s₂ + s₃ ≠ 0 := by
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    omega
  have h1 : (1 : ZMod q) ≠ 0 := one_ne_zero
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases h₃ with rfl | rfl <;>
    intro h <;>
    first
      | exact h3 (by linear_combination h)
      | exact h3 (by linear_combination -h)
      | exact h1 (by linear_combination h)
      | exact h1 (by linear_combination -h)

/-- Modulo the prime `q = 2 * p + 1`, if three `p`-th powers sum to zero then one of the bases is
zero. -/
lemma eq_zero_of_pow_add_pow_add_pow_eq_zero (hq : q = 2 * p + 1) (hp : 2 ≤ p) {a b c : ZMod q}
    (h : a ^ p + b ^ p + c ^ p = 0) : a = 0 ∨ b = 0 ∨ c = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨ha, hb, hc⟩ := hcon
  have hp0 : p ≠ 0 := by omega
  have key : ∀ t : ZMod q, t ≠ 0 → t ^ p = 1 ∨ t ^ p = -1 := fun t ht =>
    (pow_eq_zero_or_one_or_neg_one hq hp0 t).resolve_left (pow_ne_zero p ht)
  exact add_add_ne_zero (by omega) (key a ha) (key b hb) (key c hc) h

end ModQ

/-- If `u ^ p + v ^ p + w ^ p = 0` with `u`, `v` coprime and `p ∤ w`, then `u + v` and the
cofactor of `u ^ p + v ^ p` are both `p`-th powers. -/
lemma exists_eq_pow {p : ℕ} (hp : p.Prime) (hodd : Odd p) {u v w : ℤ} (huv : IsCoprime u v)
    (hw : ¬(p : ℤ) ∣ w) (h : u ^ p + v ^ p + w ^ p = 0) :
    (∃ a, u + v = a ^ p) ∧ ∃ t, cofactor p u v = t ^ p := by
  have hmul : (u + v) * cofactor p u v = (-w) ^ p := by
    rw [mul_comm, cofactor_mul hodd, hodd.neg_pow]
    linarith
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (u + v) (cofactor p u v) := by
    apply isCoprime_of_prime_dvd
    · rintro ⟨h1, -⟩
      have h2 : w ^ p = 0 := by
        have := cofactor_mul hodd u v
        rw [h1, mul_zero] at this
        linarith
      rw [pow_eq_zero_iff hp.ne_zero] at h2
      exact hw (h2 ▸ dvd_zero _)
    · intro z hz h1 h2
      have hr : z.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hz
      have hrz : (z.natAbs : ℤ) ∣ z := Int.natAbs_dvd.mpr dvd_rfl
      have := Fact.mk hr
      have h1' : ((u + v : ℤ) : ZMod z.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hrz.trans h1)
      have h2' : ((cofactor p u v : ℤ) : ZMod z.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hrz.trans h2)
      rw [cofactor_cast_eq h1'] at h2'
      rcases mul_eq_zero.mp h2' with h3 | h3
      · -- the common prime is `p`, which then divides `w`
        have h4 : z.natAbs ∣ p := (ZMod.natCast_eq_zero_iff p _).mp h3
        have h5 : z.natAbs = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp h4
        rw [h5] at hrz
        have h6 : (p : ℤ) ∣ (-w) ^ p := by
          rw [← hmul]
          exact Dvd.dvd.mul_right (hrz.trans h1) _
        exact hw (dvd_neg.mp (hpZ.dvd_of_dvd_pow h6))
      · -- the common prime divides both `u` and `v`
        have hne : p - 1 ≠ 0 := by have := hp.two_le; omega
        rw [pow_eq_zero_iff hne] at h3
        have hru : (z.natAbs : ℤ) ∣ u := (ZMod.intCast_zmod_eq_zero_iff_dvd u _).mp h3
        have hrv : (z.natAbs : ℤ) ∣ v := (dvd_add_right hru).mp (hrz.trans h1)
        have hunit := huv.isUnit_of_dvd' hru hrv
        exact hr.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hunit))
  exact Int.eq_pow_of_mul_eq_pow_odd hcop hodd hmul

/-- The heart of Sophie Germain's argument: a pairwise coprime solution with no term divisible by
`p` cannot have `x` divisible by `q = 2 * p + 1`. -/
lemma false_of_dvd {p q : ℕ} [Fact q.Prime] (hq : q = 2 * p + 1) (hp : p.Prime) (hodd : Odd p)
    {x y z : ℤ} (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (hx : ¬(p : ℤ) ∣ x) (hy : ¬(p : ℤ) ∣ y) (hz : ¬(p : ℤ) ∣ z)
    (h : x ^ p + y ^ p + z ^ p = 0) (hqx : (q : ℤ) ∣ x) : False := by
  have hqprime : q.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  obtain ⟨⟨a, ha⟩, ⟨t, ht⟩⟩ := exists_eq_pow hp hodd hyz hx (by linarith : y ^ p + z ^ p + x ^ p = 0)
  obtain ⟨⟨b, hb⟩, -⟩ := exists_eq_pow hp hodd hxz hy (by linarith : x ^ p + z ^ p + y ^ p = 0)
  obtain ⟨⟨c, hc⟩, -⟩ := exists_eq_pow hp hodd hxy hz h
  have hx0 : (x : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mpr hqx
  have ha' : (y : ZMod q) + z = (a : ZMod q) ^ p := by
    have := congrArg (Int.cast : ℤ → ZMod q) ha
    push_cast at this
    exact this
  have hb' : (z : ZMod q) = (b : ZMod q) ^ p := by
    have := congrArg (Int.cast : ℤ → ZMod q) hb
    push_cast at this
    rw [hx0, zero_add] at this
    exact this
  have hc' : (y : ZMod q) = (c : ZMod q) ^ p := by
    have := congrArg (Int.cast : ℤ → ZMod q) hc
    push_cast at this
    rw [hx0, zero_add] at this
    exact this
  have hsum : (b : ZMod q) ^ p + (c : ZMod q) ^ p + (-(a : ZMod q)) ^ p = 0 := by
    rw [hodd.neg_pow, ← ha', ← hb', ← hc']
    ring
  have hnot : ∀ w : ℤ, IsCoprime x w → (w : ZMod q) ≠ 0 := by
    intro w hxw h0
    have hqw := (ZMod.intCast_zmod_eq_zero_iff_dvd w q).mp h0
    have hunit := hxw.isUnit_of_dvd' hqx hqw
    exact hqprime.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hunit))
  have hy0 := hnot y hxy
  have hz0 := hnot z hxz
  rcases eq_zero_of_pow_add_pow_add_pow_eq_zero hq hp.two_le hsum with hb0 | hc0 | ha0
  · exact hz0 (by rw [hb', hb0, zero_pow hp0])
  · exact hy0 (by rw [hc', hc0, zero_pow hp0])
  · have ha0' : (a : ZMod q) = 0 := neg_eq_zero.mp ha0
    have hyz0 : ((y + z : ℤ) : ZMod q) = 0 := by
      push_cast
      rw [ha', ha0', zero_pow hp0]
    have hcof := cofactor_cast_eq (p := p) hyz0
    rw [ht] at hcof
    push_cast at hcof
    have hyp : (y : ZMod q) ^ (p - 1) = 1 := by
      rcases pow_eq_zero_or_one_or_neg_one hq hp0 (c : ZMod q) with h1 | h1 | h1
      · exact absurd (hc'.trans h1) hy0
      · rw [hc', h1, one_pow]
      · rw [hc', h1]
        exact (Nat.Odd.sub_odd hodd odd_one).neg_one_pow
    rw [hyp, mul_one] at hcof
    have hp2 := hp.two_le
    rcases pow_eq_zero_or_one_or_neg_one hq hp0 (t : ZMod q) with h1 | h1 | h1 <;>
      rw [h1] at hcof
    · have h2 : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp hcof.symm
      have := Nat.le_of_dvd hp.pos h2
      omega
    · have h2 : ((1 : ℕ) : ZMod q) = (p : ZMod q) := by exact_mod_cast hcof
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        at h2
      omega
    · have h2 : ((p + 1 : ℕ) : ZMod q) = 0 := by
        push_cast
        linear_combination -hcof
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by omega) h2
      omega

/-- Sophie Germain's theorem for pairwise coprime `x`, `y`, `z`. -/
lemma false_of_isCoprime {p : ℕ} (hp : p.Prime) (hodd : Odd p) (hq : (2 * p + 1).Prime)
    {x y z : ℤ} (hxy : IsCoprime x y) (hxz : IsCoprime x z) (hyz : IsCoprime y z)
    (hx : ¬(p : ℤ) ∣ x) (hy : ¬(p : ℤ) ∣ y) (hz : ¬(p : ℤ) ∣ z)
    (h : x ^ p + y ^ p + z ^ p = 0) : False := by
  have := Fact.mk hq
  have hcast : (x : ZMod (2 * p + 1)) ^ p + (y : ZMod (2 * p + 1)) ^ p +
      (z : ZMod (2 * p + 1)) ^ p = 0 := by
    have := congrArg (Int.cast : ℤ → ZMod (2 * p + 1)) h
    push_cast at this
    exact this
  rcases eq_zero_of_pow_add_pow_add_pow_eq_zero rfl hp.two_le hcast with h0 | h0 | h0
  · exact false_of_dvd rfl hp hodd hxy hxz hyz hx hy hz h
      ((ZMod.intCast_zmod_eq_zero_iff_dvd x _).mp h0)
  · exact false_of_dvd rfl hp hodd hxy.symm hyz hxz hy hx hz (by linarith)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd y _).mp h0)
  · exact false_of_dvd rfl hp hodd hxz.symm hyz.symm hxy hz hx hy (by linarith)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd z _).mp h0)

/-- In a solution of `x ^ p + y ^ p + z ^ p = 0`, if `y` and `z` are coprime then so are `x` and
`y`. -/
lemma isCoprime_of_add_add_eq_zero {p : ℕ} (hp : 0 < p) {x y z : ℤ}
    (h : x ^ p + y ^ p + z ^ p = 0) (hyz : IsCoprime y z) : IsCoprime x y := by
  have h1 : IsCoprime y (z ^ p) := hyz.pow_right
  have h2 : IsCoprime y (z ^ p + y * y ^ (p - 1)) := h1.add_mul_left_right _
  have h3 : z ^ p + y * y ^ (p - 1) = -(x ^ p) := by
    rw [← pow_succ', Nat.sub_add_cancel hp]
    linarith
  rw [h3, IsCoprime.neg_right_iff, IsCoprime.pow_right_iff hp] at h2
  exact h2.symm

/-- **Sophie Germain's theorem**, symmetric form. Let `p` be an odd prime such that `2 * p + 1`
is also prime. If integers `x`, `y`, `z` satisfy `x ^ p + y ^ p + z ^ p = 0`, then `p` divides
`x * y * z`. -/
theorem dvd_mul_mul_of_add_add_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : (2 * p + 1).Prime) {x y z : ℤ} (h : x ^ p + y ^ p + z ^ p = 0) :
    (p : ℤ) ∣ x * y * z := by
  by_contra hnd
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hx : ¬(p : ℤ) ∣ x := fun hh => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hh y) z)
  have hy : ¬(p : ℤ) ∣ y := fun hh => hnd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh x) z)
  have hz : ¬(p : ℤ) ∣ z := fun hh => hnd (dvd_mul_of_dvd_right hh (x * y))
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (dvd_zero _)
  -- Divide out the gcd `d` of `y` and `z`; it also divides `x`.
  have hgpos : 0 < Int.gcd y z := Int.gcd_pos_of_ne_zero_left z hy0
  obtain ⟨y', z', hgcd, hy', hz'⟩ := Int.exists_gcd_one hgpos
  set d : ℤ := (Int.gcd y z : ℤ) with hd
  have hd0 : d ≠ 0 := by
    rw [hd]
    exact_mod_cast hgpos.ne'
  have hdx : d ∣ x := by
    rw [← Int.pow_dvd_pow_iff hp.ne_zero]
    refine ⟨-(y' ^ p + z' ^ p), ?_⟩
    rw [hy', hz'] at h
    linear_combination h
  obtain ⟨x', hx'⟩ := hdx
  have hyz' : IsCoprime y' z' := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
  have h' : x' ^ p + y' ^ p + z' ^ p = 0 := by
    have hdp : d ^ p ≠ 0 := pow_ne_zero p hd0
    apply mul_left_cancel₀ hdp
    rw [hx', hy', hz'] at h
    linear_combination h
  have hxy' : IsCoprime x' y' := isCoprime_of_add_add_eq_zero hp.pos h' hyz'
  have hxz' : IsCoprime x' z' :=
    isCoprime_of_add_add_eq_zero hp.pos (by linarith : x' ^ p + z' ^ p + y' ^ p = 0) hyz'.symm
  refine false_of_isCoprime hp hodd hq hxy' hxz' hyz' (fun hh => hx ?_) (fun hh => hy ?_)
    (fun hh => hz ?_) h'
  · rw [hx']
    exact dvd_mul_of_dvd_right hh d
  · rw [hy']
    exact dvd_mul_of_dvd_left hh d
  · rw [hz']
    exact dvd_mul_of_dvd_left hh d

/-- **Sophie Germain's theorem**. Let `p` be an odd prime such that `2 * p + 1` is also prime.
If integers `x`, `y`, `z` satisfy `x ^ p + y ^ p = z ^ p`, then `p` divides `x * y * z`. -/
theorem dvd_mul_mul_of_add_eq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : (2 * p + 1).Prime)
    {x y z : ℤ} (h : x ^ p + y ^ p = z ^ p) : (p : ℤ) ∣ x * y * z := by
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have h' : x ^ p + y ^ p + (-z) ^ p = 0 := by
    rw [hodd.neg_pow]
    linarith
  have := dvd_mul_mul_of_add_add_eq_zero hp hp2 hq h'
  rwa [mul_neg, dvd_neg] at this

/-- **Sophie Germain's theorem**, "first case of Fermat's Last Theorem" form: for an odd prime
`p` with `2 * p + 1` prime, the equation `x ^ p + y ^ p = z ^ p` has no integer solutions in
which none of `x`, `y`, `z` is divisible by `p`. -/
theorem fermat_first_case {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : (2 * p + 1).Prime)
    {x y z : ℤ} (hx : ¬(p : ℤ) ∣ x) (hy : ¬(p : ℤ) ∣ y) (hz : ¬(p : ℤ) ∣ z) :
    x ^ p + y ^ p ≠ z ^ p := by
  intro h
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd (dvd_mul_mul_of_add_eq hp hp2 hq h) with h1 | h1
  · rcases hpZ.dvd_or_dvd h1 with h2 | h2
    · exact hx h2
    · exact hy h2
  · exact hz h1

/-- Example: the first case of Fermat's Last Theorem for exponent `5` (as `11` is prime). -/
example {x y z : ℤ} (hx : ¬(5 : ℤ) ∣ x) (hy : ¬(5 : ℤ) ∣ y) (hz : ¬(5 : ℤ) ∣ z) :
    x ^ 5 + y ^ 5 ≠ z ^ 5 :=
  fermat_first_case (p := 5) (by norm_num) (by norm_num) (by norm_num) hx hy hz

end SophieGermain
