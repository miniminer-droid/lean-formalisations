/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 963: a verified checker for case-tree certificates

The finite case analyses used in `Formalisations/Erdos963/Main.lean` have thousands of cases.  Instead of
writing each case as a tactic proof, we check them by *reflection*: this file defines

* linear forms `Form` over an integer sequence `y : ℕ → ℤ` and their evaluation;
* a type `Tree` of case trees.  An inner node names a subset `S` of the indices and has one child
  for every relation pattern that the numbers `y i`, `i ∈ S`, might satisfy.  A leaf carries a
  certificate that the equations collected on the way are contradictory: either a *Farkas
  certificate* (a combination of the equations and of the order constraints which is a negative
  constant) or a *modular certificate* (a combination of the equations all of whose coefficients
  are divisible by `q` while its constant term is not);
* a boolean function `Tree.check` which verifies a tree, and the theorem `Tree.check_sound`: if the
  check succeeds, then it is impossible that every admissible subset `S` satisfies one of the
  patterns.

The certificates themselves are data (`Cert74.lean`, `Cert85.lean`) and the check is evaluated by
the Lean kernel (`decide +kernel`), so no axioms beyond the standard ones are used.
-/

namespace Erdos963

/-! ### Linear forms -/

/-- `evalFrom y cs j = cs[0] * y j + cs[1] * y (j + 1) + ⋯`. -/
def evalFrom (y : ℕ → ℤ) : List ℤ → ℕ → ℤ
  | [], _ => 0
  | c :: cs, j => c * y j + evalFrom y cs (j + 1)

/-- A linear form `const + ∑ⱼ coeffs[j] * y j` in the variables `y 0, y 1, …`. -/
structure Form where
  /-- the constant term -/
  const : ℤ
  /-- the coefficients of `y 0, y 1, …` -/
  coeffs : List ℤ
  deriving DecidableEq

/-- The value of a linear form. -/
def Form.eval (f : Form) (y : ℕ → ℤ) : ℤ := f.const + evalFrom y f.coeffs 0

/-- `axpyList μ cs acc = μ • cs + acc`, coefficientwise (short lists are padded with zeros). -/
def axpyList (μ : ℤ) : List ℤ → List ℤ → List ℤ
  | [], acc => acc
  | c :: cs, [] => (μ * c) :: axpyList μ cs []
  | c :: cs, a :: as => (μ * c + a) :: axpyList μ cs as

theorem evalFrom_axpyList (y : ℕ → ℤ) (μ : ℤ) :
    ∀ (cs acc : List ℤ) (j : ℕ),
      evalFrom y (axpyList μ cs acc) j = μ * evalFrom y cs j + evalFrom y acc j
  | [], acc, j => by simp [axpyList, evalFrom]
  | c :: cs, [], j => by
      simp only [axpyList, evalFrom, evalFrom_axpyList y μ cs [] (j + 1)]
      ring
  | c :: cs, a :: as, j => by
      simp only [axpyList, evalFrom, evalFrom_axpyList y μ cs as (j + 1)]
      ring

/-- `Form.axpy μ f g = μ • f + g`. -/
def Form.axpy (μ : ℤ) (f g : Form) : Form :=
  ⟨μ * f.const + g.const, axpyList μ f.coeffs g.coeffs⟩

theorem Form.eval_axpy (y : ℕ → ℤ) (μ : ℤ) (f g : Form) :
    (Form.axpy μ f g).eval y = μ * f.eval y + g.eval y := by
  simp only [Form.axpy, Form.eval, evalFrom_axpyList]
  ring

/-- The linear combination `∑ᵢ μᵢ • fᵢ`. -/
def comb : List ℤ → List Form → Form
  | μ :: μs, f :: fs => Form.axpy μ f (comb μs fs)
  | _, _ => ⟨0, []⟩

theorem eval_comb (y : ℕ → ℤ) :
    ∀ (μs : List ℤ) (fs : List Form), (∀ f ∈ fs, f.eval y = 0) → (comb μs fs).eval y = 0
  | [], _, _ => by simp [comb, Form.eval, evalFrom]
  | _ :: _, [], _ => by simp [comb, Form.eval, evalFrom]
  | μ :: μs, f :: fs, h => by
      rw [comb, Form.eval_axpy, h f List.mem_cons_self,
        eval_comb y μs fs fun g hg => h g (List.mem_cons_of_mem _ hg)]
      ring

/-- The linear combination `∑ᵢ lᵢ • fᵢ` with natural number coefficients. -/
def combNat : List ℕ → List Form → Form
  | l :: ls, f :: fs => Form.axpy (l : ℤ) f (combNat ls fs)
  | _, _ => ⟨0, []⟩

theorem eval_combNat_nonneg (y : ℕ → ℤ) :
    ∀ (ls : List ℕ) (fs : List Form), (∀ f ∈ fs, 0 ≤ f.eval y) → 0 ≤ (combNat ls fs).eval y
  | [], _, _ => by simp [combNat, Form.eval, evalFrom]
  | _ :: _, [], _ => by simp [combNat, Form.eval, evalFrom]
  | l :: ls, f :: fs, h => by
      rw [combNat, Form.eval_axpy]
      have h1 := h f List.mem_cons_self
      have h2 := eval_combNat_nonneg y ls fs fun g hg => h g (List.mem_cons_of_mem _ hg)
      have h3 : (0 : ℤ) ≤ (l : ℤ) := Int.natCast_nonneg l
      exact add_nonneg (mul_nonneg h3 h1) h2

/-! ### Leaf certificates -/

/-- The form is a negative constant. -/
def Form.isNeg (f : Form) : Bool :=
  decide (f.const < 0) && f.coeffs.all fun c => c == 0

theorem evalFrom_of_all_zero (y : ℕ → ℤ) :
    ∀ (cs : List ℤ) (j : ℕ), (cs.all fun c => c == 0) = true → evalFrom y cs j = 0
  | [], _, _ => rfl
  | c :: cs, j, h => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      simp [evalFrom, h.1, evalFrom_of_all_zero y cs (j + 1) h.2]

theorem Form.eval_neg_of_isNeg (y : ℕ → ℤ) {f : Form} (h : f.isNeg = true) : f.eval y < 0 := by
  simp only [Form.isNeg, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Form.eval, evalFrom_of_all_zero y _ _ h.2]
  simpa using h.1

/-- All coefficients of the form are divisible by `q`, but its constant term is not. -/
def Form.isNonzeroMod (f : Form) (q : ℤ) : Bool :=
  decide (f.const % q ≠ 0) && f.coeffs.all fun c => c % q == 0

theorem evalFrom_dvd (y : ℕ → ℤ) (q : ℤ) :
    ∀ (cs : List ℤ) (j : ℕ), (cs.all fun c => c % q == 0) = true → q ∣ evalFrom y cs j
  | [], _, _ => by simp [evalFrom]
  | c :: cs, j, h => by
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      have h1 : q ∣ c := Int.dvd_of_emod_eq_zero h.1
      have h2 : q ∣ evalFrom y cs (j + 1) := evalFrom_dvd y q cs (j + 1) h.2
      exact Int.dvd_add (Int.dvd_trans h1 (Int.dvd_mul_right c (y j))) h2

theorem Form.eval_ne_zero_of_isNonzeroMod (y : ℕ → ℤ) {f : Form} {q : ℤ}
    (h : f.isNonzeroMod q = true) : f.eval y ≠ 0 := by
  simp only [Form.isNonzeroMod, Bool.and_eq_true, decide_eq_true_eq] at h
  intro h0
  apply h.1
  have h2 := evalFrom_dvd y q f.coeffs 0 h.2
  have h3 : f.const = -evalFrom y f.coeffs 0 := by
    rw [Form.eval] at h0
    linarith
  rw [h3]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.2 h2)

/-! ### Instantiating a pattern at a subset -/

/-- Add `c` to the coefficient with index `j`. -/
def addAt : ℕ → ℤ → List ℤ → List ℤ
  | 0, c, [] => [c]
  | 0, c, a :: as => (c + a) :: as
  | j + 1, c, [] => 0 :: addAt j c []
  | j + 1, c, a :: as => a :: addAt j c as

theorem evalFrom_addAt (y : ℕ → ℤ) :
    ∀ (j : ℕ) (c : ℤ) (l : List ℤ) (i : ℕ),
      evalFrom y (addAt j c l) i = c * y (i + j) + evalFrom y l i
  | 0, c, [], i => by simp [addAt, evalFrom]
  | 0, c, a :: as, i => by
      simp only [addAt, evalFrom, Nat.add_zero]
      ring
  | j + 1, c, [], i => by
      simp only [addAt, evalFrom, evalFrom_addAt y j c [] (i + 1)]
      rw [show i + 1 + j = i + (j + 1) by omega]
      ring
  | j + 1, c, a :: as, i => by
      simp only [addAt, evalFrom, evalFrom_addAt y j c as (i + 1)]
      rw [show i + 1 + j = i + (j + 1) by omega]
      ring

/-- The coefficient list of `∑ₜ p[t] * y (S[t])`. -/
def instCoeffs : List ℤ → List ℕ → List ℤ
  | p :: ps, s :: ss => addAt s p (instCoeffs ps ss)
  | _, _ => []

/-- `dot y p S = ∑ₜ p[t] * y (S[t])`. -/
def dot (y : ℕ → ℤ) : List ℤ → List ℕ → ℤ
  | p :: ps, s :: ss => p * y s + dot y ps ss
  | _, _ => 0

theorem evalFrom_instCoeffs (y : ℕ → ℤ) :
    ∀ (ps : List ℤ) (ss : List ℕ), evalFrom y (instCoeffs ps ss) 0 = dot y ps ss
  | [], _ => by simp [instCoeffs, dot, evalFrom]
  | _ :: _, [] => by simp [instCoeffs, dot, evalFrom]
  | p :: ps, s :: ss => by
      simp only [instCoeffs, dot, evalFrom_addAt, Nat.zero_add, evalFrom_instCoeffs y ps ss]

/-- A pattern `p` (a linear form in `k` variables) instantiated at the indices `S`. -/
def Form.inst (p : Form) (S : List ℕ) : Form := ⟨p.const, instCoeffs p.coeffs S⟩

theorem Form.eval_inst (y : ℕ → ℤ) (p : Form) (S : List ℕ) :
    (p.inst S).eval y = p.const + dot y p.coeffs S := by
  simp only [Form.inst, Form.eval, evalFrom_instCoeffs]

/-! ### Order constraints -/

/-- The form `y (i + 1) - y i - 1`. -/
def gapForm (i : ℕ) : Form := ⟨-1, addAt (i + 1) 1 (addAt i (-1) [])⟩

theorem gapForm_eval (y : ℕ → ℤ) (i : ℕ) : (gapForm i).eval y = y (i + 1) - y i - 1 := by
  simp only [gapForm, Form.eval, evalFrom_addAt, evalFrom, Nat.zero_add]
  ring

/-- The forms expressing `c₀ ≤ y 0 < y 1 < ⋯ < y (m - 1)` (each of them is `≥ 0`). -/
def orderForms (c₀ : ℤ) (m : ℕ) : List Form :=
  ⟨-c₀, [1]⟩ :: (List.range (m - 1)).map gapForm

theorem orderForms_nonneg (y : ℕ → ℤ) (c₀ : ℤ) (m : ℕ) (h0 : c₀ ≤ y 0)
    (hmono : ∀ i, i + 1 < m → y i < y (i + 1)) : ∀ f ∈ orderForms c₀ m, 0 ≤ f.eval y := by
  intro f hf
  rcases List.mem_cons.1 hf with rfl | hf
  · simp only [Form.eval, evalFrom]
    linarith
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    rw [gapForm_eval]
    have := hmono i (by have := List.mem_range.1 hi; omega)
    omega

/-! ### Case trees -/

/-- `S` is strictly increasing with all entries `< m`. -/
def incBelow (m : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => decide (a < m)
  | a :: b :: l => decide (a < b) && incBelow m (b :: l)

/-- `S` is a strictly increasing list of `k` indices `< m`. -/
def validSubset (m k : ℕ) (S : List ℕ) : Bool := (S.length == k) && incBelow m S

mutual
/-- A case tree (see the module documentation). -/
inductive Tree where
  /-- Farkas certificate: `∑ μᵢ • eqᵢ + ∑ lᵢ • ineqᵢ` is a negative constant. -/
  | farkas (mu : List ℤ) (lam : List ℕ) : Tree
  /-- Modular certificate: all coefficients of `∑ μᵢ • eqᵢ` are divisible by `q`, the constant
  term is not. -/
  | modular (q : ℤ) (mu : List ℤ) : Tree
  /-- Case distinction: which pattern is satisfied at the subset `S`? -/
  | node (S : List ℕ) (alts : Forest) : Tree
/-- A list of case trees. -/
inductive Forest where
  | nil : Forest
  | cons (t : Tree) (ts : Forest) : Forest
end

/-- The data of a case analysis: `m` variables `y 0 < ⋯ < y (m-1)`, subsets of size `k`, the list
of patterns (linear forms in `k` variables) one of which holds at every subset, and a list of
linear forms which are known to be nonnegative. -/
structure Problem where
  /-- number of variables -/
  m : ℕ
  /-- size of the subsets -/
  k : ℕ
  /-- the patterns -/
  pats : List Form
  /-- forms known to be nonnegative -/
  ineqs : List Form

mutual
/-- Check a case tree, given the list `eqs` of forms known to vanish. -/
def Tree.check (P : Problem) : Tree → List Form → Bool
  | .farkas mu lam, eqs => (Form.axpy 1 (comb mu eqs) (combNat lam P.ineqs)).isNeg
  | .modular q mu, eqs => (comb mu eqs).isNonzeroMod q
  | .node S alts, eqs => validSubset P.m P.k S && alts.check P S P.pats eqs
/-- Check a list of case trees against the list of remaining patterns. -/
def Forest.check (P : Problem) (S : List ℕ) : Forest → List Form → List Form → Bool
  | .nil, [], _ => true
  | .cons t ts, p :: ps, eqs => t.check P (p.inst S :: eqs) && ts.check P S ps eqs
  | _, _, _ => false
end

mutual
/-- **Soundness of the checker.** -/
theorem Tree.check_sound (P : Problem) (y : ℕ → ℤ) (hineq : ∀ f ∈ P.ineqs, 0 ≤ f.eval y)
    (Hall : ∀ S, validSubset P.m P.k S = true → ∃ p ∈ P.pats, (p.inst S).eval y = 0) :
    ∀ (t : Tree) (eqs : List Form), t.check P eqs = true → (∀ e ∈ eqs, e.eval y = 0) → False
  | .farkas mu lam, eqs, h, he => by
      rw [Tree.check] at h
      have h1 := Form.eval_neg_of_isNeg y h
      rw [Form.eval_axpy, eval_comb y mu eqs he] at h1
      have h2 := eval_combNat_nonneg y lam P.ineqs hineq
      linarith
  | .modular q mu, eqs, h, he => by
      rw [Tree.check] at h
      exact Form.eval_ne_zero_of_isNonzeroMod y h (eval_comb y mu eqs he)
  | .node S alts, eqs, h, he => by
      rw [Tree.check, Bool.and_eq_true] at h
      obtain ⟨p, hp, hp0⟩ := Hall S h.1
      exact Forest.check_sound P y hineq Hall S alts P.pats eqs h.2 he p hp hp0
theorem Forest.check_sound (P : Problem) (y : ℕ → ℤ) (hineq : ∀ f ∈ P.ineqs, 0 ≤ f.eval y)
    (Hall : ∀ S, validSubset P.m P.k S = true → ∃ p ∈ P.pats, (p.inst S).eval y = 0)
    (S : List ℕ) :
    ∀ (ts : Forest) (ps eqs : List Form), ts.check P S ps eqs = true →
      (∀ e ∈ eqs, e.eval y = 0) → ∀ p ∈ ps, (p.inst S).eval y ≠ 0
  | .nil, [], _, _, _, p, hp => by simp at hp
  | .nil, _ :: _, _, h, _, _, _ => by simp [Forest.check] at h
  | .cons _ _, [], _, h, _, _, _ => by simp [Forest.check] at h
  | .cons t ts, p :: ps, eqs, h, he, p', hp' => by
      rw [Forest.check, Bool.and_eq_true] at h
      rcases List.mem_cons.1 hp' with rfl | hp'
      · intro h0
        refine Tree.check_sound P y hineq Hall t (p'.inst S :: eqs) h.1 fun e he' => ?_
        rcases List.mem_cons.1 he' with rfl | he'
        · exact h0
        · exact he e he'
      · exact Forest.check_sound P y hineq Hall S ts ps eqs h.2 he p' hp'
end

/-! ### Checking a tree in pieces -/

theorem Tree.check_node_of (P : Problem) (S : List ℕ) (alts : Forest) (eqs : List Form)
    (hS : validSubset P.m P.k S = true) (h : alts.check P S P.pats eqs = true) :
    (Tree.node S alts).check P eqs = true := by
  rw [Tree.check, hS, h]
  rfl

theorem Forest.check_cons_of (P : Problem) (S : List ℕ) (t : Tree) (ts : Forest) (p : Form)
    (ps eqs : List Form) (h1 : t.check P (p.inst S :: eqs) = true)
    (h2 : ts.check P S ps eqs = true) : (Forest.cons t ts).check P S (p :: ps) eqs = true := by
  rw [Forest.check, h1, h2]
  rfl

theorem Forest.check_nil (P : Problem) (S : List ℕ) (eqs : List Form) :
    Forest.nil.check P S [] eqs = true := by
  rw [Forest.check]

end Erdos963
