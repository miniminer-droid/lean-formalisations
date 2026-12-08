/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Notation

/-!
# Erdős Problem 530: a checker for case analyses over ordered configurations (definitions)

A *configuration* is a strictly increasing sequence `x 0 < x 1 < … < x (N-1)` of real numbers.
We want to prove statements of the form

  every configuration of `N` points contains `k` points which form a Sidon set.

The `k` chosen points `x s₁ < … < x sₖ` form a Sidon set unless one of the equations

  `x a + x d = x b + x c`,  with `a < b ≤ c < d` among the chosen indices,

holds (for `b = c` this says that `x a, x b, x d` is a three-term arithmetic progression).  We call
`(a, b, c, d)` a *quad*.

The proof is a case tree.  A node names a `k`-subset `S` of the indices.  If none of the equations
of the quads of `S` holds we are done; otherwise one of them holds, and the tree continues with a
child for that quad, in which the equation is known.  The configurations satisfying a list of such
equations form a polyhedral cone, and the checker keeps a list of generators of that cone:

* a quad can be skipped when the linear form `x a + x d - x b - x c` is nonnegative on all
  generators and positive on one of them, or the same with the signs reversed (`aggOf`);
* passing to a child intersects the cone with a hyperplane; the new generators are computed by the
  double description method (`step`), and redundant ones are pruned (`prune`).

A generator is stored as one natural number, 64 bits per coordinate (`fld`), so that the Lean
kernel can form linear combinations with a few multiplications.  Everything here is a plain
program, written with the basic functions `Nat.add`, `Nat.mul`, … so that the kernel can run it
quickly.  The correctness proof is in `Soundness.lean`.

A tree may also end in a leaf `Tree.ap`, which claims that the only configurations left are the
arithmetic progressions (evenly spaced points).  Such leaves are only accepted when the checker is
called with the flag `ap = true`; they are used to show that arithmetic progressions are the only
sets of 6 or 11 numbers without a Sidon subset of 4 or 5 elements.

The same method was used for three-term progressions in `Formalisations/Erdos201` (in the pull
request for Problem 201); this folder is self-contained.
-/

namespace Erdos530

/-- A quadruple of indices `(a, b, c, d)`, standing for the equation `x a + x d = x b + x c`. -/
abbrev Quad := ℕ × ℕ × ℕ × ℕ

/-- Coordinate `i` of the packed vector `v` (64 bits per coordinate). -/
def fld (v i : ℕ) : ℕ := Nat.mod (Nat.shiftRight v (Nat.mul 64 i)) 18446744073709551616

/-- A generator: its coordinates `v 0 ≤ v 1 ≤ …` packed in a natural number, and the bit mask of
the indices `t` of its nonzero gaps `v (t+1) - v t`. -/
abbrev Gen := ℕ × ℕ

/-! ### Quads of a subset, and the signs of their forms -/

/-- Prepend the quads `(a, b, c, d)`, `d` in the list, to `k`. -/
def quadsD (a b c : ℕ) : List ℕ → List Quad → List Quad
  | [], k => k
  | d :: S, k => (a, b, c, d) :: quadsD a b c S k

/-- Prepend the quads `(a, b, c, d)` with `c` before `d` in the list to `k`. -/
def quadsC (a b : ℕ) : List ℕ → List Quad → List Quad
  | [], k => k
  | c :: S, k => quadsD a b c S (quadsC a b S k)

/-- Prepend to `k` the quads `(a, b, c, d)` with `b` in the list, `c` equal to `b` or after `b`,
and `d` after `c`. -/
def quadsB (a : ℕ) : List ℕ → List Quad → List Quad
  | [], k => k
  | b :: S, k => quadsD a b b S (quadsC a b S (quadsB a S k))

/-- The quads `(a, b, c, d)` of a list: `a` before `b`, `c` equal to `b` or after it, `d` after
`c`. -/
def quadsOf : List ℕ → List Quad
  | [] => []
  | a :: S => quadsB a S (quadsOf S)

/-- The sign of `ya + yd - yb - yc`: `0` if zero, `1` if positive, `2` if negative. -/
def code (ya yb yc yd : ℕ) : ℕ :=
  bif Nat.blt (Nat.add yb yc) (Nat.add ya yd) then 1
  else bif Nat.blt (Nat.add ya yd) (Nat.add yb yc) then 2 else 0

/-- The signs for the quads `(ya, yb, yc, yd)`, `yd` in the list, as digits in base `4`, in front
of the digits `k`. -/
def pkD (ya yb yc : ℕ) : List ℕ → ℕ → ℕ
  | [], k => k
  | yd :: ys, k => Nat.add (code ya yb yc yd) (Nat.mul 4 (pkD ya yb yc ys k))

/-- The same for the quads `(ya, yb, yc, yd)` with `yc` before `yd` in the list. -/
def pkC (ya yb : ℕ) : List ℕ → ℕ → ℕ
  | [], k => k
  | yc :: ys, k => pkD ya yb yc ys (pkC ya yb ys k)

/-- The same for the quads `(ya, yb, yc, yd)` with `yb` in the list, in the order of `quadsB`. -/
def pkB (ya : ℕ) : List ℕ → ℕ → ℕ
  | [], k => k
  | yb :: ys, k => pkD ya yb yb ys (pkC ya yb ys (pkB ya ys k))

/-- The signs of the forms of all quads of a list of coordinates, as digits in base `4`. -/
def pkA : List ℕ → ℕ
  | [] => 0
  | ya :: ys => pkB ya ys (pkA ys)

/-- For each quad of `S` (a digit in base `4`): bit `0` says that the form of the quad is positive
on some generator, bit `1` that it is negative on some generator. -/
def aggOf (S : List ℕ) : List Gen → ℕ
  | [] => 0
  | v :: R => Nat.lor (pkA (S.map fun p => fld v.1 p)) (aggOf S R)

/-! ### Intersecting with a hyperplane -/

/-- The value `v a + v d` of the outer pair of the quad `τ` on the packed vector `v`. -/
def outer (τ : Quad) (v : ℕ) : ℕ := Nat.add (fld v τ.1) (fld v τ.2.2.2)

/-- The value `v b + v c` of the inner pair of the quad `τ` on the packed vector `v`. -/
def inner (τ : Quad) (v : ℕ) : ℕ := Nat.add (fld v τ.2.1) (fld v τ.2.2.1)

/-- Split the generators according to the sign of the form of `τ`: where it vanishes, where it is
positive (with its value), where it is negative (with minus its value). -/
def part (τ : Quad) : List Gen → List Gen × List (Gen × ℕ) × List (Gen × ℕ)
  | [] => ([], [], [])
  | v :: R =>
    match part τ R with
    | (z, p, n) =>
      bif Nat.blt (inner τ v.1) (outer τ v.1) then
        (z, (v, Nat.sub (outer τ v.1) (inner τ v.1)) :: p, n)
      else bif Nat.blt (outer τ v.1) (inner τ v.1) then
        (z, p, (v, Nat.sub (inner τ v.1) (outer τ v.1)) :: n)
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

/-- Generators of the cone generated by `R` intersected with the hyperplane of the quad `τ`
(`none` if a coordinate overflowed). -/
def step (N : ℕ) (R : List Gen) (τ : Quad) : Option (List Gen) :=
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

/-- Generators of the cone cut out by the equations of a list of quads (latest first). -/
def gensAt (N : ℕ) : List Quad → Option (List Gen)
  | [] => some (rootGens N)
  | τ :: path =>
    match gensAt N path with
    | some R => step N R τ
    | none => none

/-! ### Case trees -/

mutual
/-- A case tree. -/
inductive Tree where
  /-- the equation of the quad cannot hold here -/
  | skip : Tree
  /-- this case is proved elsewhere -/
  | hole : Tree
  /-- the only configurations left are arithmetic progressions -/
  | ap : Tree
  /-- try the subset `S`; one entry of `ch` for each quad of `S` -/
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

/-- The coordinates `j < n` of the packed vector `v` satisfy `v j = j * v 1`: they are evenly
spaced, starting at `0`. -/
def apVec (v : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => Nat.beq (fld v j) (Nat.mul j (fld v 1)) && apVec v j

/-- The cone has a single generator, and its `N` coordinates are evenly spaced. -/
def apLeaf (N : ℕ) : List Gen → Bool
  | [] => false
  | v :: R =>
    match R with
    | [] => apVec v.1 N
    | _ :: _ => false

mutual
/-- Check a case tree at the cone generated by `R`, which is cut out by the equations of `path`.
Leaves `Tree.ap` are accepted only if `ap = true`. -/
def Tree.check (ap : Bool) (N k : ℕ) (holes : List (List Quad)) (path : List Quad)
    (R : List Gen) : Tree → Bool
  | .skip => false
  | .hole => false
  | .ap => ap && apLeaf N R
  | .node S ch =>
    validSubset N k S && Forest.check ap N k holes path R (aggOf S R) (quadsOf S) ch
/-- Check the children of a node against the quads of its subset; `agg` holds the signs of the
forms of the remaining quads on the generators, as digits in base `4`. -/
def Forest.check (ap : Bool) (N k : ℕ) (holes : List (List Quad)) (path : List Quad)
    (R : List Gen) : ℕ → List Quad → Forest → Bool
  | _, [], .nil => true
  | agg, τ :: ts, .cons t f =>
    (match t with
      | .skip => Nat.beq (Nat.mod agg 4) 1 || Nat.beq (Nat.mod agg 4) 2
      | .hole => holes.contains (τ :: path)
      | t =>
        match step N R τ with
        | some R' => Tree.check ap N k holes (τ :: path) R' t
        | none => false) &&
      Forest.check ap N k holes path R (Nat.div agg 4) ts f
  | _, _, _ => false
end

/-- Check a case tree at the cone cut out by the equations of `path`. -/
def checkAt (ap : Bool) (N k : ℕ) (holes : List (List Quad)) (path : List Quad) (T : Tree) :
    Bool :=
  match gensAt N path with
  | some R => Tree.check ap N k holes path R T
  | none => false

end Erdos530
