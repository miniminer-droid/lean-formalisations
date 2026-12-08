/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Notation

/-!
# Erdős Problem 201: a checker for case analyses over ordered configurations (definitions)

A *configuration* is a strictly increasing sequence `x 0 < x 1 < … < x (N-1)` of real numbers.
We want to prove statements of the form

  every configuration of `N` points contains `k` points with no three in arithmetic progression.

The proof is a case tree.  A node names a `k`-subset `S` of the indices.  If no three points of `S`
are in arithmetic progression we are done; otherwise one of the triples `(a, b, c)` of `S` satisfies
`x a + x c = 2 * x b`, and the tree continues with a child for that triple, in which the equation is
known.  The configurations satisfying a list of such equations form a polyhedral cone, and the
checker keeps a list of generators of that cone:

* a triple can be skipped when the linear form `x a + x c - 2 * x b` is nonnegative on all
  generators and positive on one of them, or the same with the signs reversed (`aggOf`);
* passing to a child intersects the cone with a hyperplane; the new generators are computed by the
  double description method (`step`), and redundant ones are pruned (`prune`).

A generator is stored as one natural number, 64 bits per coordinate (`fld`), so that the Lean
kernel can form linear combinations with a few multiplications.  Everything here is a plain
program, written with the basic functions `Nat.add`, `Nat.mul`, … so that the kernel can run it
quickly.  The correctness proof is in `Soundness.lean`.
-/

namespace Erdos201

/-- A triple of indices `(a, b, c)`, standing for the equation `x a + x c = 2 * x b`. -/
abbrev Triple := ℕ × ℕ × ℕ

/-- Coordinate `i` of the packed vector `v` (64 bits per coordinate). -/
def fld (v i : ℕ) : ℕ := Nat.mod (Nat.shiftRight v (Nat.mul 64 i)) 18446744073709551616

/-- A generator: its coordinates `v 0 ≤ v 1 ≤ …` packed in a natural number, and the bit mask of
the indices `t` of its nonzero gaps `v (t+1) - v t`. -/
abbrev Gen := ℕ × ℕ

/-! ### Triples of a subset, and the signs of their forms -/

/-- Prepend the triples `(a, b, c)`, `c` in the list, to `k`. -/
def triplesC (a b : ℕ) : List ℕ → List Triple → List Triple
  | [], k => k
  | c :: S, k => (a, b, c) :: triplesC a b S k

/-- Prepend the triples `(a, b, c)` with `b` before `c` in the list to `k`. -/
def triplesB (a : ℕ) : List ℕ → List Triple → List Triple
  | [], k => k
  | b :: S, k => triplesC a b S (triplesB a S k)

/-- The triples `(a, b, c)` with `a` before `b` before `c` in the list. -/
def triplesOf : List ℕ → List Triple
  | [] => []
  | a :: S => triplesB a S (triplesOf S)

/-- The sign of `ya + yc - 2 * yb`: `0` if zero, `1` if positive, `2` if negative. -/
def code (ya yb yc : ℕ) : ℕ :=
  bif Nat.blt (Nat.mul 2 yb) (Nat.add ya yc) then 1
  else bif Nat.blt (Nat.add ya yc) (Nat.mul 2 yb) then 2 else 0

/-- The signs for the triples `(ya, yb, yc)`, `yc` in the list, as digits in base `4`, in front of
the digits `k`. -/
def pkC (ya yb : ℕ) : List ℕ → ℕ → ℕ
  | [], k => k
  | yc :: ys, k => Nat.add (code ya yb yc) (Nat.mul 4 (pkC ya yb ys k))

/-- The same for the triples `(ya, yb, yc)` with `yb` before `yc` in the list. -/
def pkB (ya : ℕ) : List ℕ → ℕ → ℕ
  | [], k => k
  | yb :: ys, k => pkC ya yb ys (pkB ya ys k)

/-- The signs of the forms of all triples of a list of coordinates, as digits in base `4`. -/
def pkA : List ℕ → ℕ
  | [] => 0
  | ya :: ys => pkB ya ys (pkA ys)

/-- For each triple of `S` (a digit in base `4`): bit `0` says that the form of the triple is
positive on some generator, bit `1` that it is negative on some generator. -/
def aggOf (S : List ℕ) : List Gen → ℕ
  | [] => 0
  | v :: R => Nat.lor (pkA (S.map fun p => fld v.1 p)) (aggOf S R)

/-! ### Intersecting with a hyperplane -/

/-- Split the generators according to the sign of the form of `τ`: where it vanishes, where it is
positive (with its value), where it is negative (with minus its value). -/
def part (τ : Triple) : List Gen → List Gen × List (Gen × ℕ) × List (Gen × ℕ)
  | [] => ([], [], [])
  | v :: R =>
    match part τ R with
    | (z, p, n) =>
      bif Nat.blt (Nat.mul 2 (fld v.1 τ.2.1)) (Nat.add (fld v.1 τ.1) (fld v.1 τ.2.2)) then
        (z, (v, Nat.sub (Nat.add (fld v.1 τ.1) (fld v.1 τ.2.2)) (Nat.mul 2 (fld v.1 τ.2.1))) :: p, n)
      else bif Nat.blt (Nat.add (fld v.1 τ.1) (fld v.1 τ.2.2)) (Nat.mul 2 (fld v.1 τ.2.1)) then
        (z, p, (v, Nat.sub (Nat.mul 2 (fld v.1 τ.2.1)) (Nat.add (fld v.1 τ.1) (fld v.1 τ.2.2))) :: n)
      else (v :: z, p, n)

/-- A common divisor of the coordinates `0, …, n - 1` of `w` and of `acc` (their greatest common
divisor, computed from the top, stopping early when it is `1`). -/
def gcdF (w : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | i + 1, acc => bif Nat.beq acc 1 then 1 else gcdF w i (Nat.gcd (fld w i) acc)

/-- A candidate generator of the smaller cone: a generator of the old cone on which the form
vanishes, or the combination of a generator `p` where the form is positive (stored with the value
of the form) and a generator `n` where it is negative (stored with minus the value). -/
inductive Cand where
  | old (v : Gen) : Cand
  | pair (p n : Gen × ℕ) : Cand

/-- The mask of the nonzero gaps of a candidate. -/
def Cand.mask : Cand → ℕ
  | .old v => v.2
  | .pair p n => Nat.lor p.1.2 n.1.2

/-- The combinations of `p` with all of `ns`, in front of `k`. -/
def pairsP (p : Gen × ℕ) : List (Gen × ℕ) → List Cand → List Cand
  | [], k => k
  | n :: ns, k => .pair p n :: pairsP p ns k

/-- All combinations of a positive and a negative generator. -/
def pairs (ns : List (Gen × ℕ)) : List (Gen × ℕ) → List Cand
  | [] => []
  | p :: ps => pairsP p ns (pairs ns ps)

/-- Some element of `L` has a nonzero mask contained in `m`. -/
def subAny (m : ℕ) : List Cand → Bool
  | [] => false
  | r :: L => (Nat.blt 0 r.mask && Nat.beq (Nat.land r.mask m) r.mask) || subAny m L

/-- Remove redundant candidates: those whose mask contains the mask of another one. -/
def prune : List Cand → List Cand → List Cand
  | done, [] => done
  | done, w :: rest =>
    bif subAny w.mask done || subAny w.mask rest then prune done rest else prune (w :: done) rest

/-- The packed combination `α * n + β * p`, where `α` is the value of the form at `p` and `-β` its
value at `n`, divided by a common divisor of its coordinates. -/
def combVec (N : ℕ) (p n : Gen × ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul p.2 n.1.1) (Nat.mul n.2 p.1.1))
    (gcdF (Nat.add (Nat.mul p.2 n.1.1) (Nat.mul n.2 p.1.1)) N 0)

/-- No coordinate of the combination overflows (the last coordinate is the largest). -/
def combFits (N : ℕ) (p n : Gen × ℕ) : Bool :=
  Nat.blt (Nat.add (Nat.mul p.2 (fld n.1.1 (Nat.sub N 1))) (Nat.mul n.2 (fld p.1.1 (Nat.sub N 1))))
    18446744073709551616

/-- Turn candidates into generators (`none` if a coordinate overflows). -/
def build (N : ℕ) : List Cand → Option (List Gen)
  | [] => some []
  | .old v :: L =>
    match build N L with
    | some R => some (v :: R)
    | none => none
  | .pair p n :: L =>
    bif combFits N p n then
      match build N L with
      | some R => some ((combVec N p n, Nat.lor p.1.2 n.1.2) :: R)
      | none => none
    else none

/-- The generators of the old cone on which the form vanishes, as candidates. -/
def olds : List Gen → List Cand
  | [] => []
  | v :: z => .old v :: olds z

/-- Generators of the cone generated by `R` intersected with the hyperplane of the triple `τ`
(`none` if a coordinate overflowed). -/
def step (N : ℕ) (R : List Gen) (τ : Triple) : Option (List Gen) :=
  match part τ R with
  | (z, p, n) => build N (prune (olds z) (pairs n p))

/-! ### The starting cone -/

/-- Pack a list of coordinates into a natural number. -/
def packL : List ℕ → ℕ
  | [] => 0
  | x :: l => Nat.add x (Nat.mul 18446744073709551616 (packL l))

/-- The packed vector with coordinates `0, …, 0, 1, …, 1` (`N` of them), the first `1` at index
`t + 1`. -/
def rootVec (N t : ℕ) : ℕ := packL ((List.range N).map fun i => bif Nat.blt t i then 1 else 0)

/-- Generators of the cone of all nondecreasing configurations starting at `0`. -/
def rootGens (N : ℕ) : List Gen := (List.range (N - 1)).map fun t => (rootVec N t, Nat.pow 2 t)

/-- Generators of the cone cut out by the equations of a list of triples (latest first). -/
def gensAt (N : ℕ) : List Triple → Option (List Gen)
  | [] => some (rootGens N)
  | τ :: path =>
    match gensAt N path with
    | some R => step N R τ
    | none => none

/-! ### Case trees -/

mutual
/-- A case tree. -/
inductive Tree where
  /-- the triple cannot be an arithmetic progression here -/
  | skip : Tree
  /-- this case is proved elsewhere -/
  | hole : Tree
  /-- try the subset `S`; one entry of `ch` for each triple of `S` -/
  | node (S : List ℕ) (ch : Forest) : Tree
/-- A list of case trees. -/
inductive Forest where
  | nil : Forest
  | cons (t : Tree) (f : Forest) : Forest
end

/-- The list is strictly increasing. -/
def sortedB : List ℕ → Bool
  | [] => true
  | a :: l =>
    match l with
    | [] => true
    | b :: _ => Nat.blt a b && sortedB l

/-- All elements are below `N`. -/
def belowB (N : ℕ) : List ℕ → Bool
  | [] => true
  | a :: l => Nat.blt a N && belowB N l

/-- `S` lists `k` indices below `N` in increasing order. -/
def validSubset (N k : ℕ) (S : List ℕ) : Bool :=
  Nat.beq S.length k && (belowB N S && sortedB S)

mutual
/-- Check a case tree at the cone generated by `R`, which is cut out by the equations of `path`. -/
def Tree.check (N k : ℕ) (holes : List (List Triple)) (path : List Triple) (R : List Gen) :
    Tree → Bool
  | .skip => false
  | .hole => false
  | .node S ch =>
    validSubset N k S && Forest.check N k holes path R (aggOf S R) (triplesOf S) ch
/-- Check the children of a node against the triples of its subset; `agg` holds the signs of the
forms of the remaining triples on the generators, as digits in base `4`. -/
def Forest.check (N k : ℕ) (holes : List (List Triple)) (path : List Triple) (R : List Gen) :
    ℕ → List Triple → Forest → Bool
  | _, [], .nil => true
  | agg, τ :: ts, .cons t f =>
    (match t with
      | .skip => Nat.beq (Nat.mod agg 4) 1 || Nat.beq (Nat.mod agg 4) 2
      | .hole => holes.contains (τ :: path)
      | t =>
        match step N R τ with
        | some R' => Tree.check N k holes (τ :: path) R' t
        | none => false) &&
      Forest.check N k holes path R (Nat.div agg 4) ts f
  | _, _, _ => false
end

/-- Check a case tree at the cone cut out by the equations of `path`. -/
def checkAt (N k : ℕ) (holes : List (List Triple)) (path : List Triple) (T : Tree) : Bool :=
  match gensAt N path with
  | some R => Tree.check N k holes path R T
  | none => false

end Erdos201
