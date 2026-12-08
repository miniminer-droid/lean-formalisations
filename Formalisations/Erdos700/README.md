# Erdős Problem 700, part (b): a machine-checked proof

**In one sentence:** this folder contains a complete Lean proof that there are infinitely many
composite numbers `n` with `f(n) > √n`, which is part (b) of
[Erdős Problem 700](https://www.erdosproblems.com/700).

**What is new here and what is not.** The answer to part (b) was found by other people earlier in
2026 (see [Credit](#credit-and-earlier-work)). The mathematics is theirs. What this folder adds is
the machine-checked proof: as far as I could find, no complete Lean proof of part (b) existed
before, and the public Lean statement of it was still marked as open. Parts (a) and (c) of the
problem are not addressed, so Problem 700 as a whole remains open.

## The problem

For a whole number `n`, look at row `n` of Pascal's triangle and take the greatest common divisor
of `n` with each entry `C(n, k)` for `1 < k ≤ n/2`. Let `f(n)` be the smallest of these:

    f(n) = min over 1 < k ≤ n/2 of gcd(n, C(n, k)).

Erdős and Szekeres (1978) asked three things about `f`. Part (b) is:

> Are there infinitely many composite `n` such that `f(n) > √n`?

If `n` is prime then `f(n) = n`, which is why the question is about composite numbers. For most
composite numbers `f(n)` is small. For example, if `q` is the full power of some prime in `n`
(and `q < n`), then `f(n) ≤ n / q`. So `n` needs at least three different prime factors, none of
whose powers reaches `√n`, to have a chance.

## What is proved

| Lean name | File | Statement |
| --- | --- | --- |
| `Erdos700.erdos_700_parts_ii` | `Main.lean` | **Part (b):** the set of composite `n` with `f(n)² > n` is infinite |
| `Erdos700.f_eq` | `Main.lean` | for primes `p < q < r` with `q - p < r - q` and `2 (r - p)² ≤ p`: `f(pqr) = pq` exactly |
| `Erdos700.mul_le_gcd` | `ThreePrimes.lean` | the three-prime lemma: for such primes and every `0 < k < pqr`, `gcd(pqr, C(pqr, k)) ≥ pq` |
| `Erdos700.gcd_choose_eq` | `ThreePrimes.lean` | the bound is attained at `k = r` |
| `Erdos700.exists_triple` | `Triples.lean` | for every `j ≥ 9` there is such a prime triple with `p ≥ 2 · 4^j` |
| `Erdos700.count_lower` | `Triples.lean` | there are more than `(8^j - 3j) / (3j)` primes up to `8^j` |

`Erdos700.erdos_700_parts_ii` is word for word the statement `erdos_700.parts.ii` in Google
DeepMind's [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/700.lean),
with the same definition of `f`. The proof uses no `sorry` and only the three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## The idea

Take three primes `p < q < r` that are very close together compared with their size, and let
`n = pqr`.

1. **Only pairs of primes can hurt.** `gcd(n, C(n, k))` is a product of some of `p, q, r`. Because
   the primes are close together, any product of two of them is bigger than `√n`. So `f(n) > √n`
   unless some `k` makes *two* of the three primes fail to divide `C(n, k)`.
2. **Lucas' theorem turns this into digits.** A prime `x` fails to divide `C(n, k)` only if every
   digit of `k`, written in base `x`, is at most the matching digit of `n`. If two primes `x`, `y`
   fail, then `k = x·y·m`, and one gets digit conditions on `y·m` in base `x` and on `x·m` in
   base `y`.
3. **The digits are explicit.** Since `q = p + a` and `r = p + a + c` with `a`, `c` tiny compared
   with `p`, the relevant numbers have only two or three digits and those digits are simple
   expressions in `a` and `c`. When the second gap is larger than the first (`a < c`), the
   conditions contradict each other in all three cases. When it is not, they can be met, and the
   lemma is false.
4. **There are infinitely many such triples.** No deep theorem is needed. Counting with the
   central binomial coefficient shows there are many primes below `8^j`. So some run of `j + 2`
   consecutive primes above `2 · 4^j` fits in a window shorter than `2^j`. If no three primes of
   that run had a larger second gap, the distance to the last prime of the run would at least
   double at every step backwards, and the window would be longer than `2^j`.

## Credit and earlier work

The mathematics here is **not** original to this repository.

* **Patrick White, with Claude**, on *Erdős Problem a Day*, page dated 24 July 2026:
  [the three-prime lemma](https://erdosproblemaday.com/day/700-gcd-binomial) in the form
  `f(pqr) = pq` if `c > a` and `f(pqr) = p` if `c ≤ a`, for `p > 10 D²`, with infinitely many
  triples obtained from Maynard's theorem on primes in admissible tuples.
* **Liam Price, with GPT 5.6**: according to the page below, the three-prime result appears in a
  manuscript that erdosproblems.com credits to them. I could not read erdosproblems.com from here
  (it blocks automated readers), so this is second-hand and I do not know the date.
* **Adam Tresmontant**, submitted 21 November 2026:
  [an elementary proof](https://erdosproblemaday.com/day/700-tresmontant-elementary-proof-of-b-checked)
  with the hypotheses `h > d` and `2e² < p` (the ones used here), which replaces Maynard's theorem
  by Chebyshev's bound and a pigeonhole and doubling argument. `Triples.lean` follows this
  elementary route.
* A Lean proof of a related **four-prime** criterion exists at
  [aichiwuhuarou/jsp-000570-lean](https://github.com/aichiwuhuarou/jsp-000570-lean); its README
  says the infinite family is not formalised there.
* The request to mark part (b) as solved in formal-conjectures is
  [issue 6704](https://github.com/google-deepmind/formal-conjectures/issues/6704).

How this folder came about: on 8 December 2026 the three-prime lemma was worked out again in this
project, without knowledge of the sources above, while attempting the problem. A literature
search then showed that it was already known, with the same hypotheses. The contribution was
therefore redirected to what seemed to be missing, a complete formal proof. If a complete Lean
proof of part (b) already exists somewhere, I did not find it, and no claim of being first is
made.

## Checking it yourself

    lake exe cache get
    lake build Formalisations.Erdos700.Main

To see the axioms, add `#print axioms Erdos700.erdos_700_parts_ii` to a file that imports
`Formalisations.Erdos700.Main`.

There is also a numerical check, independent of the Lean code:

    python3 Formalisations/Erdos700/search/three_primes_check.py 6000 200

For all prime triples with `p ≤ 6000` and `2 (r - p)² ≤ p` it reports that `f(pqr) > √(pqr)` holds
for all 2,952 triples whose second gap is larger and fails for all 3,060 others. It also
recomputes `f(pqr) = pq` from scratch for the five such triples with `p ≤ 200`. This is evidence
only; the proof is the Lean code.

## What is not done

* Parts (a) and (c) of Problem 700.
* How common these `n` are. The argument gives roughly `X^(1/3) / log X` of them up to `X`, but
  that count is not formalised. Experimentally there are far more composite `n` with
  `f(n) > √n` than this family provides: by my count 21,806 below one million. (The sequence of
  such `n` is reported to be [OEIS A402268](https://oeis.org/A402268).)
* The size condition `2 (r - p)² ≤ p` is not claimed to be best possible, but some condition of
  this shape is needed: the lemma fails for many triples with `p` a little below `2 (r - p)²`.
