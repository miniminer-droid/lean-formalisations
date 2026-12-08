# Lean formalisations

Computer-checked proofs of published theorems, written in [Lean 4](https://lean-lang.org) on top
of the [Mathlib](https://github.com/leanprover-community/mathlib4) library.

Every proof here compiles with no `sorry` (no gaps) and uses only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Contents

### Star of David theorem — [`Formalisations/StarOfDavid.lean`](Formalisations/StarOfDavid.lean)

Pick any entry of Pascal's triangle. Its six neighbours form a hexagon, and taking every other
corner gives two triangles that together look like a Star of David. The theorem says that the two
triangles of numbers always have the same greatest common divisor:

    gcd(C(n-1, k-1), C(n, k+1), C(n+1, k)) = gcd(C(n-1, k), C(n, k-1), C(n+1, k+1))

It was conjectured by H. W. Gould in 1972 and proved by A. P. Hillman and V. E. Hoggatt Jr. It is
listed (Wikidata [Q7601243](https://www.wikidata.org/wiki/Q7601243)) on the
[1000+ theorems](https://1000-plus.github.io/) list of results awaiting formalisation.

| Lean name | Statement |
| --- | --- |
| `Nat.Choose.starOfDavid_gcd` | the two triangles around `C(n+1, k+1)` have the same gcd, for all `n k : ℕ` |
| `Nat.Choose.starOfDavid_gcd'` | the same in textbook indexing around `C(n, k)`, for `1 ≤ n`, `1 ≤ k` |
| `Nat.Choose.starOfDavid_mul` | the two triangles have the same product (Hoggatt–Hansell identity) |

## Checking it yourself

Install Lean via [elan](https://github.com/leanprover/elan), then run:

    lake exe cache get
    lake build

A successful build means Lean has verified every step.

## How this was made

The Lean code was written by Claude (Anthropic's AI model) at the request of the repository owner,
who is not a mathematician. Correctness does not rest on trusting either of us: it rests on the
Lean checker accepting the proof. What a human should still review is that the *statements* in the
table above say what the theorem is meant to say.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
