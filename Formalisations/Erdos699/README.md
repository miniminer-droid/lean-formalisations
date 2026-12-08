# Erdős Problem 699: partial results

**The problem is open, and nothing in this folder settles it.** What is here: computer-checked
partial results (Lean 4 with Mathlib, no `sorry`, only Lean's three standard axioms) and the
results of some computer searches.

## The problem in plain words

Row `n` of Pascal's triangle holds the binomial coefficients `C(n, 0), C(n, 1), …, C(n, n)`.
Take two entries from the left half of the same row, in positions `i < j`.

> **Erdős Problem 699** (Erdős and Szekeres, 1978). For all `1 ≤ i < j ≤ n/2`, is there always a
> prime number `p ≥ i` that divides both `C(n, i)` and `C(n, j)`?

Erdős and Szekeres proved that the two entries always share *some* prime factor. They also asked
whether the shared prime can be taken strictly larger than `i`, apart from exceptions. Below this
is called the **strong form**, and a triple `(n, i, j)` where it fails is called an **exception**
(other sources say "near-miss"). In every known exception the prime `p = i` still divides both
entries, so no counterexample to the problem itself is known.

The problem is [number 699 on erdosproblems.com](https://www.erdosproblems.com/699) and B31 in
Guy's *Unsolved Problems in Number Theory*. Its Lean statement is in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/699.lean).

## What is proved here

All of the following are checked by Lean. In the files, `Good n i j` means "some prime `p ≥ i`
divides both `C(n, i)` and `C(n, j)`" and `StrictGood n i j` means the same with `p > i`.

### Cases of the problem itself ([`SmallCases.lean`](SmallCases.lean), [`Cubic.lean`](Cubic.lean))

| Lean name | Statement |
| --- | --- |
| `Erdos699.erdos_699_of_le_two` | the problem holds for `i ≤ 2` (this is the Erdős–Szekeres theorem) |
| `Erdos699.erdos_699_three_of_lt` | **the problem holds for `i = 3` unless a very large power of two divides `n`.** Precisely: let `2^a` be the largest power of two dividing `n`. If `27 · 8^a < 5 (n - 1)(n - 2)`, the problem holds for `(n, 3, j)` for every `j` |
| `Erdos699.erdos_699_three_of_not_sixteen_dvd` | in particular, the problem holds for `i = 3` whenever `n` is not a multiple of 16 |
| `Erdos699.erdos_699_three_of_not_four_dvd` | (a first step towards the two rows above) the problem holds for `i = 3` whenever `n` is not a multiple of 4 |
| `Erdos699.erdos_699_three_central` | the problem holds for `i = 3` and the middle entry, `n = 2j` |
| `Erdos699.erdos_699_four_central` | the problem holds for `i = 4` and the middle entry, `n = 2j` |
| `Erdos699.erdos_699_of_lt_minFac` | the strong form holds whenever every prime factor of `n` is larger than `i` |

So for `i = 3` the only case left open by this folder is: `j < n/2`, and `n` divisible by a power
of two `2^a` with `27 · 8^a ≥ 5 (n - 1)(n - 2)`, which means roughly `2^a > 0.57 · n^(2/3)`.
Such `n` are rare: there are 371 of them up to one million and 37,875 up to `10^12`
(about `3.8 · N^(1/3)` of them up to `N`). The powers of two themselves are among them.

Put together with the published exhaustive search below `10^12` (see "earlier work" below; that
search is not checked in Lean), a counterexample with `i = 3` would have to be a multiple of
`2^26 = 67,108,864`.

### What an exception or counterexample must look like ([`Basic.lean`](Basic.lean))

Suppose no prime `p > i` divides both `C(n, i)` and `C(n, j)`. Then:

| Lean name | Statement |
| --- | --- |
| `Erdos699.exists_pow_dvd_sub_of_not_strictGood` | if `p > i` is prime, `r < i` and `p^e` divides `n - r`, then `p^e` divides one of `j, j - 1, …, j - r` |
| `Erdos699.dvd_of_not_strictGood` | every divisor of `n` built only from primes `> i` divides `j` |
| `Erdos699.four_mul_pred_le_of_not_strictGood` | for `i ≥ 2`: `4 (n - 1) ≤ S² · S'`, where `S` and `S'` are the parts of `n` and `n - 1` built from primes `≤ i`. In words, `n` and `n - 1` must be made mostly of small primes |
| `Erdos699.ten_mul_pred_le_of_not_strictGood` (in `Cubic.lean`) | for `i ≥ 3` and `j < n/2`: `10 (n - 1)(n - 2) ≤ S³ · S₁ · S₂`, where `S`, `S₁`, `S₂` are the parts of `n`, `n - 1`, `n - 2` built from primes `≤ i`. So all three of `n`, `n - 1`, `n - 2` must be made mostly of small primes |
| `Erdos699.five_mul_le_of_not_good_three` (in `Cubic.lean`) | for a counterexample with `i = 3` and `n = 2^a · m`, `m` odd: `5 (n - 1)(n - 2) ≤ 27 · 8^a` |
| `Erdos699.prime_le_of_central` | if `n = 2j`: the odd numbers `n - 1, n - 3, …` down to `n - i + 1` have no prime factor larger than `i` |
| `Erdos699.four_mul_pred_le_four_pow` (in `SmallCases.lean`) | for `i = 2`: if `n = 2^a · m` with `m` odd then `4 (n - 1) ≤ 4^a`, so `n` is "almost" a power of two |
| `Erdos699.strictGood_two_of_not_sixteen_dvd` (in `SmallCases.lean`) | for `i = 2` the strong form holds unless `16` divides `n` |
| `Erdos699.eq_three_pow_add_one_of_central` (in `SmallCases.lean`) | for `i = 3` and `n = 2j` the strong form can only fail when `n = 3^d + 1` |

Everything rests on one identity, `Erdos699.sub_dvd_choose_mul_descFactorial`:
`n - r` divides `C(n, j) · j (j - 1) ⋯ (j - r)`.

The idea behind the `i = 3` theorem, in a few lines. Call a prime *usable* if it is at least 3
and divides `C(n, 3)`. Let `R` be the part of `n` made of usable primes, so `n = S · R` where `S`
is a power of two, possibly times 3. In a counterexample `R` divides `j`, so `j = R · u` and
`n - j = R · v` with `u + v = S`. Every usable prime power dividing `n - 1` must divide `u` or
`v`, and every one dividing `n - 2` must divide `u`, `v` or `v - u`. So the usable parts of
`n - 1` and `n - 2` multiply to at most `u · v · (v - u)`, which is never more than `S³ / 10`.
But those usable parts are almost all of `(n - 1)(n - 2)`. Hence `n²` is at most about `S³`.

### Exceptions to the strong form at powers of two ([`NearMiss.lean`](NearMiss.lean))

For `i = 2` and `n = 2^a` the only odd primes dividing `C(n, 2)` are the prime factors of the
Mersenne number `2^a - 1`. When `2^a - 1 = P · Q` has just two prime factors, a well-chosen `j`
can sometimes avoid both. Lean checks each row of this table, including that `P` and `Q` are
prime (`Erdos699.not_strictGood_two_pow_4`, …, `Erdos699.not_strictGood_two_pow_727`):

| `n` | `j` | `2^a - 1 = P · Q` | Known before? |
| --- | --- | --- | --- |
| `2^4` | 6 | 3 · 5 | yes |
| `2^9` | 147 | 7 · 73 | yes |
| `2^11` | 713 | 23 · 89 | yes |
| `2^41` | 285920731515 | 13367 · 164511353 | yes |
| `2^67` | 23206563898901803639 | 193707721 · 761838257287 | not that I could find |
| `2^101` | 137177249633792241973877360183 | 7432339208719 · 341117531003194129 | not that I could find |
| `2^137` | 16141961986503368055107762054812561012816 | 32032215596496435569 · 5439042183600204290159 | not that I could find |
| `2^149` | 128187607486771957240347442690809417317798185 | 86656268566282183151 · 8235109336690846723986161 | not that I could find |
| `2^227` | a 69-digit number | 17-digit prime · 52-digit prime | not that I could find |
| `2^523` | a 157-digit number | 69-digit prime · 90-digit prime | not that I could find |
| `2^727` | a 219-digit number | 98-digit prime · 122-digit prime | not that I could find |

`Erdos699.mem_exceptionalSet` says that any finite list of exceptions for the strong form, as it
is stated in formal-conjectures, must contain all eleven triples. None of them is a counterexample
to Problem 699 itself, because `p = 2` divides both entries.

There is a twelfth, at `n = 2^997`, where `2^997 - 1` is a 57-digit prime times a 244-digit prime.
Lean proves that the 57-digit number is prime, but the 244-digit one is too large for the
certificate method used here, so `Erdos699.not_strictGood_two_pow_997` takes its primality (a
published fact) as an explicit hypothesis.

## Computer searches (ordinary programs, not checked by Lean)

The scripts are in [`search/`](search).

* **`i = 2`, `n = 2^a`, all `a ≤ 180`.** The full factorisation of `2^a - 1` was computed and
  every candidate `j` tested. Exceptions occur exactly for `a = 4, 9, 11, 41, 67, 101, 137, 149`
  (log: [`search/two_pow_search_2_180.log`](search/two_pow_search_2_180.log)).
* **`i = 2`, `n = 2^a`, `180 < a ≤ 1063`.** Only the 23 exponents for which `2^a - 1` is a product
  of two primes ([OEIS A085724](https://oeis.org/A085724)) were tested. Exceptions occur for
  `a = 227, 523, 727, 997` and not for the other 19. Exponents in this range where `2^a - 1` has
  three or more prime factors were not examined.
* **`i = 3`, `n = 3^m + 1`, `j = n/2`.** By `Erdos699.eq_three_pow_add_one_of_central` these are
  the only candidates for an exception with `i = 3` in the middle of the row. For `m ≤ 222` the
  only exceptions are the known ones, `m = 2, 3, 5, 7, 13` (that is `n = 10, 28, 244, 2188,
  1594324`).
* A brute-force check straight from the definition for all `n ≤ 600` agrees with the known list of
  exceptions and finds no counterexample.

A remark that is a guess, not a theorem: of the 42 Mersenne numbers with exponent up to 1063 that
are a product of two primes, 12 give an exception. The usual heuristics suggest, without proof,
that there are infinitely many such Mersenne numbers. If the pattern continues, the strong form
has infinitely many exceptions and no finite list of them can be complete.

## What was tried and did not work

* **A full proof for `i = 3`.** By `Erdos699.five_mul_le_of_not_good_three` a counterexample
  needs `n = 2^a · m` with `m` odd and smaller than about `2.4 · 2^(a/2)`. For such `n` (for
  instance `n = 2^a` itself) the size argument has nothing left to give. What remains is the
  requirement that some `j` below `n/2` leaves remainder 0, 1 or 2 on division by every large
  prime power dividing `n - 1` and `n - 2`. Heuristically that essentially never happens, but
  ruling it out needs control of the prime factors of numbers like `2^a - 1`, and I could not do
  it. An enumeration of all `n ≤ 3 · 10^7` found no `(n, 3, j)` satisfying even the necessary
  conditions.
* **The middle entry `j = n/2` for general `i`.** By `Erdos699.prime_le_of_central` a failure
  needs about `i/2` consecutive odd numbers just below `n` with no prime factor above `i`. Ruling
  that out for all `i` needs results on prime factors of consecutive terms of an arithmetic
  progression (in the direction of Sylvester's theorem and its refinements by Laishram and Shorey)
  that are not in Mathlib, and that I did not attempt to formalise. Only `i = 3` and `i = 4` are
  done here.
* **A law behind the exceptions at powers of two.** Every Mersenne number that is a product of
  two primes of comparable size gave an exception up to exponent 727, which looked like a theorem
  in waiting. But `2^1061 - 1` is of that kind and gives none, so there is no such law.

## How this relates to earlier work

* P. Erdős and G. Szekeres, *Some number theoretic problems on binomial coefficients*, Austral.
  Math. Soc. Gaz. 5 (1978), 97–99: the problem, the proof that the gcd exceeds 1, and the
  observation that the strong form fails for `i = 2` at some powers of two.
* The [forum thread](https://www.erdosproblems.com/forum/thread/699) on erdosproblems.com: a
  search by Cong Lu for `n ≤ 10^7` that found the nine exceptions known at the time. The thread is
  also reported to contain an AI-assisted proof of the problem in the range `j ≤ 3i/2`. I could
  not open the thread from the machine this was written on, so that is second-hand and I have not
  compared it with the lemmas here. None of the results in this folder is restricted to that
  range.
* [OEIS A399402](https://oeis.org/A399402) (Paul J. Lee, 2026) and the repository
  [Paulee314/erdos699](https://github.com/Paulee314/erdos699): an exhaustive search for
  `n < 10^12` (no counterexample, no further exception), the families `2^k` for `k ≤ 62` and
  `3^m + 1` for `m ≤ 39`, the exception at `2^41`, and the bound `n ≤ j²` for a counterexample.
* [AllenGrahamHart/FormalConjectures-Bench](https://github.com/AllenGrahamHart/FormalConjectures-Bench):
  a Lean proof of the Sylvester–Schur theorem, which is listed with Problem 699.

**On novelty.** None of the statements in this folder is in Mathlib, and I did not find a Lean
proof of any of them elsewhere. Mathematically, the results for `i ≤ 2` are due to Erdős and
Szekeres. I did not find the `i = 3` results, the structural lemmas in this form, or the
exceptions from `2^67` onwards in the sources above, but the arguments are elementary and the
mechanism behind the exceptions was described by Erdős and Szekeres, so they may well be known to
specialists. One overlap is worth naming: the Erdős–Szekeres identity (the tool behind the lemma
`n ≤ j²` of Paulee314/erdos699) gives, in two lines, that a counterexample with `i = 3` and `n` a
multiple of 4 needs `2^a ≥ C(n, 3) / C(j, 3) > 8`, so `16` divides `n`. The bound
`27 · 8^a ≥ 5 (n - 1)(n - 2)` proved here is a different and, for large `n`, much stronger
restriction. Nobody other than the Lean checker has reviewed this work.

## Checking it yourself

```
lake exe cache get   # download prebuilt Mathlib
lake build           # compiles every file; any gap or error would fail here
```

```
python3 search/two_pow_exceptions.py known          # exponents 197 to 1063; no dependencies
python3 search/two_pow_exceptions.py search 2 180   # needs the cypari2 package
python3 search/three_pow_plus_one.py 222
python3 search/brute_force.py 600
python3 search/cubic_bound_check.py 1500            # numerical test of the inequality behind Cubic.lean
```
