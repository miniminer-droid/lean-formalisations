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

### Lambek–Moser theorem — [`Formalisations/LambekMoser.lean`](Formalisations/LambekMoser.lean)

Take any list of whole numbers that never decreases and grows without bound, `f(0), f(1), ...`.
Build a second list `f*` by counting: `f*(j)` is how many entries of `f` are at most `j`. Now add
each entry's position to it. The numbers `f(i) + i` and the numbers `f*(j) + j` together hit every
whole number exactly once. For example `f(i) = i` gives the even numbers and the odd numbers.
The theorem (J. Lambek and L. Moser, 1954) also says the reverse: every way of splitting the whole
numbers into two infinite groups comes from such a pair. It is Wikidata
[Q6481192](https://www.wikidata.org/wiki/Q6481192) on the 1000+ theorems list.

| Lean name | Statement |
| --- | --- |
| `LambekMoser.isCompl_range` | the sets `{f i + i}` and `{f* j + j}` are complementary |
| `LambekMoser.exists_of_infinite` | converse: every split of `ℕ` into two infinite sets arises this way |
| `LambekMoser.dual_eq_ncard` | `f* j` really is the number of `i` with `f i ≤ j` |
| `LambekMoser.dual_dual` | applying `*` twice gives back `f` |

Numbers are indexed from 0 here; the textbook version indexes from 1, which is the same statement
shifted by one.

### Cohn's irreducibility criterion — [`Formalisations/CohnCriterion.lean`](Formalisations/CohnCriterion.lean)

Take a prime number, say 1997, and use its digits as the coefficients of a polynomial:
`x³ + 9x² + 9x + 7`. Cohn's criterion says this polynomial can never be factored into smaller
polynomials with whole-number coefficients. The same holds for the digits of a prime written in
any base. It is Wikidata [Q2269888](https://www.wikidata.org/wiki/Q2269888) on the 1000+ theorems
list.

**Scope, stated honestly:** this file proves the criterion for every base `b ≥ 3`, which includes
Cohn's original base 10. Base 2 is also true but needs a finer argument and is *not* proved here.

**Why it matters:** polynomials that cannot be factored are the building blocks for finite
fields, which underpin error-correcting codes (QR codes, CDs, deep-space links) and much of
modern cryptography. Cohn's criterion is a simple recipe for producing such polynomials from
prime numbers.

| Lean name | Statement |
| --- | --- |
| `Cohn.irreducible_ofDigits` | for a prime `p` and base `b ≥ 3`, the digit polynomial of `p` is irreducible over `ℤ` |
| `Cohn.irreducible_ofDigits_ten` | the base-10 case |
| `Cohn.irreducible_of_prime_eval` | if `f` has coefficients in `[0, b)`, `b ≥ 3`, and `f(b)` is prime, then `f` is irreducible |
| `Cohn.norm_lt_of_isRoot` | the supporting bound on where the complex roots of such a polynomial can lie |

### Sophie Germain's theorem — [`Formalisations/SophieGermain.lean`](Formalisations/SophieGermain.lean)

Fermat's Last Theorem says `xᵖ + yᵖ = zᵖ` has no solutions in positive whole numbers for `p > 2`.
Around 1820 Sophie Germain made the first general progress on it: if `p` is an odd prime and
`2p + 1` is also prime (such `p` are now called Sophie Germain primes: 3, 5, 11, 23, 29, ...),
then in any whole-number solution, `p` must divide one of `x`, `y`, `z`. It is Wikidata
[Q3527162](https://www.wikidata.org/wiki/Q3527162) on the 1000+ theorems list.

**Why it matters:** besides its place in the 350-year story of Fermat's Last Theorem, the primes
it is about are used in practice. Primes of the form `2p + 1` with `p` prime ("safe primes") are
the recommended choice for Diffie–Hellman key exchange, one of the methods that secures
connections on the internet.

| Lean name | Statement |
| --- | --- |
| `SophieGermain.dvd_mul_mul_of_add_eq` | if `p` is an odd prime, `2p + 1` is prime and `xᵖ + yᵖ = zᵖ`, then `p ∣ x * y * z` |
| `SophieGermain.fermat_first_case` | so there is no solution with none of `x`, `y`, `z` divisible by `p` |
| `SophieGermain.dvd_mul_mul_of_add_add_eq_zero` | the symmetric form `xᵖ + yᵖ + zᵖ = 0` |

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
