/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean
import Formalisations.Erdos530.Checker

/-!
# Erdős Problem 530: compact syntax for case trees

The case trees checked by `Formalisations/Erdos530/Checker.lean` have thousands of nodes.  Writing
them as ordinary Lean terms makes Lean's elaborator slow, so this file provides the term syntax

  `tree% k "…"`

which reads a case tree for `k`-subsets from a string of space-separated tokens:

* `0` is `Tree.hole`;
* `A` is `Tree.ap` (a leaf at which only arithmetic progressions are left);
* `m c t₁ … tₙ` is the node whose subset has bit mask `m`; bit `j` of `c` says whether the `j`-th
  quad of the subset (in the order of `quadsOf`) has a child (the children `t₁, …, tₙ` follow, in
  order) or is skipped.

This is only a convenient way of writing down a term of type `Tree`: nothing about the parser needs
to be trusted, because the resulting tree is checked by `Tree.check` inside the Lean kernel.
-/

namespace Erdos530

open Lean Elab Term

instance : Inhabited Tree := ⟨.skip⟩

/-- Parse a tree from a flat array of tokens (`none` stands for `A`), starting at position `i`. -/
private partial def parseTree (k : Nat) (a : Array (Option Nat)) (i : Nat) :
    Except String (Tree × Nat) := do
  if i ≥ a.size then throw "unexpected end of tree"
  match a[i]! with
  | none => return (.ap, i + 1)
  | some m =>
    if m == 0 then return (.hole, i + 1)
    if i + 1 ≥ a.size then throw "unexpected end of tree"
    let some c := a[i + 1]! | throw "a number is expected after the mask of a node"
    let S := (List.range 64).filter fun b => m.testBit b
    let mut j := i + 2
    let mut ts : Array Tree := #[]
    for t in [0:k * (k - 1) * (k - 2) / 6 + k * (k - 1) * (k - 2) * (k - 3) / 24] do
      if c.testBit t then
        let (child, j') ← parseTree k a j
        ts := ts.push child
        j := j'
      else
        ts := ts.push .skip
    return (.node S (ts.foldr (fun t f => Forest.cons t f) Forest.nil), j)

mutual
/-- The expression denoting a tree. -/
private partial def treeToExpr : Tree → Expr
  | .skip => mkConst ``Tree.skip
  | .hole => mkConst ``Tree.hole
  | .ap => mkConst ``Tree.ap
  | .node S ch => mkApp2 (mkConst ``Tree.node) (toExpr S) (forestToExpr ch)
/-- The expression denoting a list of trees. -/
private partial def forestToExpr : Forest → Expr
  | .nil => mkConst ``Forest.nil
  | .cons t ts => mkApp2 (mkConst ``Forest.cons) (treeToExpr t) (forestToExpr ts)
end

/-- `tree% k "…"` is the case tree for `k`-subsets encoded by the string (see the module
documentation). -/
elab "tree% " k:num s:str : term => do
  let toks := (s.getString.splitOn " ").filter (· ≠ "")
  let arr ← toks.toArray.mapM fun t =>
    if t == "A" then pure (none : Option Nat)
    else match t.toNat? with
      | some v => pure (some v)
      | none => throwError "tree%: bad token '{t}'"
  match parseTree k.getNat arr 0 with
  | .ok (t, j) =>
    if j ≠ arr.size then throwError "tree%: trailing data"
    return treeToExpr t
  | .error e => throwError "tree%: {e}"

end Erdos530
