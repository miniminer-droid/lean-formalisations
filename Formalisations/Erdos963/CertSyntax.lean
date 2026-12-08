/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Formalisations.Erdos963.Checker

/-!
# Erdős Problem 963: compact syntax for case-tree certificates

The certificates checked by `Formalisations/Erdos963/Checker.lean` are large (tens of thousands of
leaves).  Writing them as ordinary Lean terms makes Lean's elaborator slow, so this file provides
the term syntax

  `cert_tree% "…"`

which reads a case tree from a string of space-separated integers:

* `0 n μ₁ … μₙ l λ₁ … λₗ` is the leaf `Tree.farkas [μ₁, …, μₙ] [λ₁, …, λₗ]`;
* `1 q n μ₁ … μₙ` is the leaf `Tree.modular q [μ₁, …, μₙ]`;
* `2 k s₁ … sₖ c t₁ … t_c` is the node `Tree.node [s₁, …, sₖ]` with the `c` children `t₁, …, t_c`.

This is only a convenient way of writing down a term of type `Tree`: nothing about the parser needs
to be trusted, because the resulting tree is checked by `Tree.check` inside the Lean kernel.
-/

namespace Erdos963

open Lean Elab Term

instance : Inhabited Tree := ⟨.farkas [] []⟩

/-- Parse a tree from a flat array of integers, starting at position `i`. -/
private partial def parseTree (a : Array Int) (i : Nat) : Except String (Tree × Nat) := do
  if i ≥ a.size then throw "unexpected end of certificate"
  let tag := a[i]!
  if tag == 0 then
    let n := a[i + 1]!.toNat
    let mu := (a.extract (i + 2) (i + 2 + n)).toList
    let j := i + 2 + n
    let l := a[j]!.toNat
    let lam := (a.extract (j + 1) (j + 1 + l)).toList.map Int.toNat
    return (.farkas mu lam, j + 1 + l)
  else if tag == 1 then
    let q := a[i + 1]!
    let n := a[i + 2]!.toNat
    let mu := (a.extract (i + 3) (i + 3 + n)).toList
    return (.modular q mu, i + 3 + n)
  else if tag == 2 then
    let k := a[i + 1]!.toNat
    let S := (a.extract (i + 2) (i + 2 + k)).toList.map Int.toNat
    let c := a[i + 2 + k]!.toNat
    let mut j := i + 3 + k
    let mut ts : Array Tree := #[]
    for _ in [0:c] do
      let (t, j') ← parseTree a j
      ts := ts.push t
      j := j'
    return (.node S (ts.foldr (fun t f => Forest.cons t f) Forest.nil), j)
  else
    throw s!"bad tag {tag} at position {i}"

mutual
/-- The expression denoting a tree. -/
private partial def treeToExpr : Tree → Expr
  | .farkas mu lam => mkApp2 (mkConst ``Tree.farkas) (toExpr mu) (toExpr lam)
  | .modular q mu => mkApp2 (mkConst ``Tree.modular) (toExpr q) (toExpr mu)
  | .node S alts => mkApp2 (mkConst ``Tree.node) (toExpr S) (forestToExpr alts)
/-- The expression denoting a list of trees. -/
private partial def forestToExpr : Forest → Expr
  | .nil => mkConst ``Forest.nil
  | .cons t ts => mkApp2 (mkConst ``Forest.cons) (treeToExpr t) (forestToExpr ts)
end

/-- `cert_tree% "…"` is the case tree encoded by the string (see the module documentation). -/
elab "cert_tree% " s:str : term => do
  let toks := (s.getString.splitOn " ").filter (· ≠ "")
  let arr ← toks.toArray.mapM fun t =>
    match t.toInt? with
    | some v => pure v
    | none => throwError "cert_tree%: bad token '{t}'"
  match parseTree arr 0 with
  | .ok (t, j) =>
    if j ≠ arr.size then throwError "cert_tree%: trailing data"
    return treeToExpr t
  | .error e => throwError "cert_tree%: {e}"

end Erdos963
