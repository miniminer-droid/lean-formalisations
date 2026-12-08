# Plain-English summary

This page lists everything in this repository in everyday language, for readers who are not
mathematicians. The [README](README.md) has the exact statements and the Lean names; each
Erdős folder also has its own README with the full story.

## How to read this page

- **Proved** means the Lean proof checker has accepted every step. Nobody has to trust the
  author (an AI, Claude) or the repository owner for the logic. What a human expert should still
  check is that each formal *statement* really says what the words here say.
- **Open** means nobody in the world knows the answer yet. For the Erdős problems below, the open
  question itself is *not* solved here; what is proved is a piece of it.
- **Computer search, not proved** marks results found by an ordinary program whose answer Lean
  has not checked. Treat those as strong evidence, not proof.
- **Novelty.** "New as far as I can tell" means a search of papers, preprints and websites found
  no earlier source. It does not mean an expert has confirmed it. Some sources (for example
  Riddell's 1969 paper) could not be read.

## At a glance

| Item | What kind of result | Proved here | Still open | Novelty |
| --- | --- | --- | --- | --- |
| Star of David theorem | known theorem | all of it | nothing | not in Mathlib |
| Lambek–Moser theorem | known theorem | all of it, with the converse | nothing | not in Mathlib |
| Cohn's irreducibility criterion | known theorem | every base 3 and up (includes base 10) | base 2 not done here | not in Mathlib |
| Sophie Germain's theorem | known theorem | all of it | nothing | not in Mathlib |
| Maximum power transfer theorem | known theorem | DC and AC circuits | nothing | not in Mathlib |
| Parallel axis theorem | known theorem | finite collections of point masses | solid bodies (integrals) not done | not in Mathlib |
| Gauss–Markov theorem | known theorem | the matrix-algebra core | the step from probability language not formalised | not in Mathlib |
| Erdős problem 201 | open problem | exact answers for 1 to 13 numbers | the general question; 14 numbers | small values new as far as I can tell |
| Erdős problem 488 | open problem | many special cases | the general question | partial results only |
| Erdős problem 530 | open problem | exact answers for 1 to 17 numbers | the general question | small values new as far as I can tell |
| Erdős problem 699 | open problem | the first cases, and many special cases of the next | the general question | partly new, partly overlaps known work |
| Erdős problem 700, part (b) | answered by others in 2026 | a complete formal proof of that answer | parts (a) and (c) | the maths is **not** new; the formal proof is |
| Erdős problem 709 | open problem | a lower bound and explicit small cases | the true size; no upper bound proved | growth rate **not** new (Chen and Korsky, July 2026) |
| Erdős problem 885 | open problem | a reformulation, a symmetry, explicit examples | the case of 5 | partial results only |
| Erdős problem 963 | open problem | the conjecture for up to 63 numbers | the general question | new as far as I can tell |

## Known theorems (textbook results that were missing from Mathlib)

These are established results, proved long ago by others. What this repository adds is a
machine-checked proof. None of them was in Mathlib (the main Lean library) when written here.
Other large Lean collections may contain some of them, so no claim is made beyond "not in
Mathlib".

- **Star of David theorem.** In Pascal's triangle, the six numbers around any entry split into
  two triangles, and the two triangles always share the same greatest common divisor (and the
  same product).
- **Lambek–Moser theorem.** A recipe that turns any non-decreasing list of whole numbers into a
  way of splitting all whole numbers into two groups, and the fact that every such split comes
  from this recipe.
- **Cohn's irreducibility criterion.** Write a prime number's digits as the coefficients of a
  polynomial (1997 gives x³ + 9x² + 9x + 7); that polynomial can never be factored. Proved for
  every base from 3 up, which covers ordinary base 10. Base 2 is true but not proved here.
- **Sophie Germain's theorem.** The first general progress on Fermat's Last Theorem (around
  1820): for primes p where 2p + 1 is also prime, any solution of xᵖ + yᵖ = zᵖ must have p
  dividing one of the three numbers.
- **Maximum power transfer theorem.** A load draws the most power from a source when its
  resistance matches the source's (for AC, the mirror-image impedance). Proved for the standard
  circuit formulas.
- **Parallel axis theorem.** How hard an object is to spin about an axis equals how hard it is
  about the parallel axis through its centre of mass, plus mass times distance squared. Proved
  for any finite set of point masses; solid bodies are not covered.
- **Gauss–Markov theorem.** Least-squares line fitting is the most precise method among
  unbiased linear ones. Proved in its matrix form; the translation from probability language is
  explained in the file but not itself checked by Lean.

## Erdős problems (open research questions)

Paul Erdős left hundreds of unsolved problems, collected at
[erdosproblems.com](https://www.erdosproblems.com). None of the open ones below is solved here.

### Problem 201: big sets without evenly spaced triples

Among any N different numbers, how many can you always pick so that no three of the picked ones
are evenly spaced (like 2, 5, 8)?

- **Proved:** the exact answer for every N from 1 to 13 (1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6),
  and that the answer is 6 or 7 for N = 14, 15, 16. It also shows that for N = 5, 11 and 13 the
  answer is smaller than for the simplest sets (1, 2, ..., N).
- **Computer search, not proved:** a search suggests the answer for 14, 15 and 16 is 7, as
  Riddell guessed in 1969. Lean has not checked this, so it is not claimed.
- **Open:** the general behaviour as N grows.
- **Novelty:** the values from 6 to 13 are new as far as I can tell. Riddell's 1969 paper, which
  may contain some of them, could not be read.

### Problem 488: how evenly multiples are spread

Pick some whole numbers and mark all their multiples. Erdős asked whether the share of marked
numbers further out can never be more than twice the share near the start.

- **Proved:** the question is equivalent to a cleaner inequality, and it holds in many special
  cases: at most three starting numbers, whenever 2 is one of them, pairwise coprime numbers
  with small total of reciprocals, sets of primes from 7 to 83, and others listed in the folder.
- **Computer search, not proved:** no counterexample in hundreds of millions of tested cases.
- **Open:** the general question. These are partial results only.

### Problem 530: big sets with all pair sums different

Among any N different numbers, how many can you always pick so that all sums of two picked
numbers are different (a "Sidon set")?

- **Proved:** the exact answer for every N from 1 to 17 (1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, then
  5 for 12 to 17), and that it is 5 or 6 for N = 18 to 25. Also: up to 17, the worst case is
  always the simple list 0, 1, ..., N − 1; and 6 (or 11) numbers contain 4 (or 5) such numbers
  unless they are evenly spaced.
- **Open:** the general growth (Erdős asked whether it is about √N) and the value at 18, which
  was out of reach for the method.
- **Novelty:** these exact small values are new as far as I can tell.

### Problem 699: prime factors shared by binomial coefficients

Take two entries C(n, i) and C(n, j) from the left half of the same row of Pascal's triangle,
with i < j. Erdős and Szekeres asked whether some prime at least as big as i always divides both.
The "cases" below are the values of i.

- **Proved:** the first two cases completely, and the third case for every row number not
  divisible by 16 (and more generally unless the row number has a very large power of 2 in it).
  Also a list of 11 exceptions to a stronger version, at powers of 2.
- **Open:** the third case for rows with huge powers of 2, and the general question.
- **Novelty:** partly overlaps earlier work (searches by others, an older identity of Erdős and
  Szekeres); the folder README says which parts. Exceptions from 2⁶⁷ on were not found elsewhere.

### Problem 700, part (b): a known answer, checked by computer

Are there infinitely many non-prime numbers n such that every entry C(n, k) of row n of Pascal's
triangle (except the 1 and n at the ends) shares a common factor bigger than √n with n?

- **Proved:** yes, by a complete Lean proof (numbers of the form p·q·r for suitable primes).
- **Novelty:** the mathematics is **not** new. Others answered it in 2026 (see the folder README
  for credits). What is new, as far as I can tell, is a complete machine-checked proof. Parts (a)
  and (c) of the problem are not addressed.

### Problem 709: distinct multiples in a stretch of numbers

Given n numbers, how long a stretch of consecutive integers guarantees a different multiple of
each?

- **Proved:** a lower bound that grows a little slower than any power of n, plus explicit cases
  (at least 3 from n = 6, at least 4 from n = 17, at least 5 from n = 70, and so on).
- **Open:** the true size; no upper bound is proved here.
- **Novelty:** the growth rate is **not** new. It follows from a July 2026 paper of Chen and
  Korsky (on a sister problem), using an arrangement of Green and Ruzsa. An earlier version of
  this folder wrongly suggested it was new; that is corrected. The explicit small cases and the
  formal proof were not found elsewhere.

### Problem 885: numbers sharing many factor differences

A "factor difference" of N is a − b when N = a × b. Can you always find k numbers sharing k
factor differences? Known up to k = 4; open at k = 5.

- **Proved:** the question is the same as one about two sets whose sums are all perfect squares;
  a symmetry that turns the open case into an equivalent one; explicit examples (three numbers
  sharing six differences, five sharing four) and 29 example tables.
- **Computer search, not proved:** in the ranges searched, no four numbers share five
  differences. A second, larger search (42 hours of computing) was made in the hope of finding
  such four numbers; it found none, and 10 more example tables.
- **Open:** k = 5 and beyond. Partial results only; the examples build on a November 2026 table
  by Salem Levinstein.

### Problem 963: independent subsets

Call some numbers *independent* if no two different selections of them have the same total.
Erdős asked whether any n different numbers always contain about log₂ n independent ones
(8 contain 3, 16 contain 4, and so on).

- **Proved:** yes for every n up to 63, and the exact guaranteed amount for every n up to 49.
  Also two "if ... then" results: if a certain statement about odd numbers is true, the whole
  conjecture follows (that statement is not proved).
- **Open:** the general question.
- **Novelty:** new as far as I can tell.

## Next step

The strongest items (problems 201, 530 and 963) have not yet been reviewed by a mathematician.
Until they are, read "proved" as "machine-checked statement whose wording still needs expert
eyes".
