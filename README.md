# Lean formalisations

Computer-checked proofs of published theorems, written in [Lean 4](https://lean-lang.org) on top
of the [Mathlib](https://github.com/leanprover-community/mathlib4) library.

Every proof here compiles with no `sorry` (no gaps) and uses only Lean's three standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

The repository also holds partial results on open problems. Those sections are marked
**open problem** and say exactly what is and is not proved.

**New here?** [SUMMARY.md](SUMMARY.md) explains every result in plain English: what it says,
what is proved, what is still open, and what is new.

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

### Maximum power transfer theorem — [`Formalisations/MaximumPower.lean`](Formalisations/MaximumPower.lean)

Connect a battery or signal source to a load. Every real source has some internal resistance.
The theorem (Jacobi, around 1840) says the load receives the most power exactly when its
resistance equals the source's internal resistance. For alternating current, where resistance
becomes a complex number called impedance, the best load is the "mirror image" (complex
conjugate) of the source impedance. It is Wikidata [Q17103352](https://www.wikidata.org/wiki/Q17103352) on
the 1000+ theorems list.

**Why it matters:** this is the rule behind impedance matching in radio antennas, audio
amplifiers and speakers, solar panel controllers and wireless charging.

| Lean name | Statement |
| --- | --- |
| `MaximumPower.dcLoadPower_le` | DC: load power is at most `V² / (4 Rs)` |
| `MaximumPower.dcLoadPower_eq_iff` | DC: the maximum is reached exactly when `Rl = Rs` |
| `MaximumPower.acLoadPower_le` | AC: load power is at most `‖V‖² / (4 re Zs)` |
| `MaximumPower.acLoadPower_eq_iff` | AC: the maximum is reached exactly when `Zl = conj Zs` |

The physics is modelled by the standard circuit formulas (current = voltage / total impedance,
power = current² × load resistance), stated as definitions at the top of the file.

### Parallel axis theorem — [`Formalisations/ParallelAxis.lean`](Formalisations/ParallelAxis.lean)

How hard it is to spin an object depends on the axis you spin it about; that difficulty is
called the moment of inertia. The theorem (Huygens and Steiner) says: the moment of inertia about
any axis equals the moment about the parallel axis through the centre of mass, plus the total
mass times the squared distance between the two axes. So an object is always easiest to spin
about an axis through its centre of mass. It is Wikidata
[Q828284](https://www.wikidata.org/wiki/Q828284) on the 1000+ theorems list.

**Why it matters:** engineers use it daily to compute how beams bend, how flywheels, wheels and
robot arms respond to motors, and how spacecraft tumble.

| Lean name | Statement |
| --- | --- |
| `ParallelAxis.momentOfInertia_eq` | `I(axis through a) = I(parallel axis through centre of mass) + M · d²` |
| `ParallelAxis.momentOfInertia_le` | the axis through the centre of mass has the least moment of inertia |
| `ParallelAxis.sum_mul_norm_sub_sq` | the same for the moment about a point instead of an axis |

Proved for any finite collection of point masses in a space of any dimension. Continuous bodies
(which need integrals) are not covered.

### Gauss–Markov theorem — [`Formalisations/GaussMarkov.lean`](Formalisations/GaussMarkov.lean)

When you fit a straight line (or any linear model) through noisy data, the usual method is
"least squares". The Gauss–Markov theorem explains why: among all methods that are linear in the
data and correct on average, least squares has the smallest possible uncertainty. It is Wikidata
[Q428134](https://www.wikidata.org/wiki/Q428134) on the 1000+ theorems list.

**Why it matters:** least-squares regression is one of the most used tools in science, economics,
engineering and machine learning. This theorem is the standard justification for it.

| Lean name | Statement |
| --- | --- |
| `GaussMarkov.gauss_markov` | for every unbiased linear estimator `C`, `C Cᵀ − B Bᵀ` is positive semidefinite, where `B` is least squares |
| `GaussMarkov.eq_ols_of_forall_eq` | least squares is the only estimator achieving the minimum |
| `GaussMarkov.ols_mul`, `ols_mul_transpose` | least squares is unbiased, with covariance factor `(XᵀX)⁻¹` |

**Scope, stated honestly:** this is the matrix-algebra heart of the theorem. The translation from
probability ("unbiased" means `C X = 1`; the covariance is `σ² C Cᵀ`) is the standard textbook one
and is described in the file but not itself formalised.

### Erdős Problem 201 (open problem, partial results) — [`Formalisations/Erdos201/`](Formalisations/Erdos201/)

This entry is about an **open problem**, and the problem is **not solved here**. Call three
numbers *equally spaced* when the middle one is exactly halfway between the other two. Riddell's
function `G₃(N)` is the number of elements, no three of them equally spaced, that you are
guaranteed to find in *any* set of `N` whole numbers. Erdős asked how it compares with `R₃(N)`,
the best that can be done inside `{1, …, N}`, and whether the two are asymptotically equal
([problem 201](https://www.erdosproblems.com/201)).

| Lean name | Statement |
| --- | --- |
| `Erdos201.G_values` | `G₃(N) = 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6` for `N = 1, …, 13`. For example, among any 12 whole numbers there are always 6 with no three equally spaced, and 6 is best possible |
| `Erdos201.G_bounds_14_16` | `G₃(N)` is 6 or 7 for `N = 14, 15, 16` |
| `Erdos201.G_lt_rothNumberNat` | `G₃(N) < R₃(N)` for `N = 5, 11, 13, 14, 15, 16`: for these `N` the set `{1, …, N}` is not the worst case |
| `Erdos201.G_eq_rothNumberNat` | `G₃(N) = R₃(N)` for the other `N ≤ 12` |
| `Erdos201.GReal_values`, `Erdos201.GReal_eq_G` | the same values hold for sets of real numbers, Riddell's original setting |
| `Erdos201.le_G_iff` | the definition in words: `k ≤ G N` exactly when every set of `N` integers contains `k` elements with no three in arithmetic progression |

The value at `N = 5` and the bound at `N = 14` are Riddell's (1969). I found no source for the
other values, but I could not read Riddell's paper, so "new" here means "new as far as I can tell".

**Scope, stated honestly:** the problem asks what happens as `N` grows without bound, and thirteen
exact values do not answer that. Even `G₃(14)` is not determined here. The proofs that a guarantee
always holds are large case analyses (6,186 cases for 12 numbers) found by a search program and
checked inside Lean's kernel by a checker that is itself proved correct. The folder's
[README](Formalisations/Erdos201/README.md) explains the method, the earlier work, and what is not
done.

### Erdős Problem 488 (open problem, partial results) — [`Formalisations/Erdos488/`](Formalisations/Erdos488)

Pick a few whole numbers and mark all of their multiples. Compare the fraction of marked numbers
up to `n` with the fraction up to a larger `m`. Erdős asked whether, once `n` is at least the
largest number picked, the second fraction is always less than twice the first.
See [erdosproblems.com/488](https://www.erdosproblems.com/488).

**Scope, stated honestly:** the problem is open and is *not* solved here. What is proved is the
conjecture for every set of at most three numbers, for `n < 4 · min A`, for pairwise coprime
sets whose reciprocals add up to at most 3/4, and whenever marked numbers up to `n` are
divisible by few generators on average; also a reduction, an equivalent cleaner form, and
special cases of a stronger "window" conjecture. Details, computer experiments (including a
limit model in which the conjecture holds with only about 12% to spare), failed approaches and
where the real difficulty lies are in the [folder's README](Formalisations/Erdos488/README.md).

| Lean name | Statement |
| --- | --- |
| `Erdos488.erdos_488_of_card_le_three` | the conjecture holds for every set `A` with at most three elements (official statement plus that one hypothesis) |
| `Erdos488.erdos_488_of_card_filter_le_three` | more generally, it holds whenever at most three elements `a` of `A` satisfy `4a ≤ n`; in particular (`erdos_488_of_lt_four_mul`) whenever `n < 4 · min A` |
| `Erdos488.erdos_iff_sharp` | the conjecture is equivalent to `f(m) · (n + 1) ≤ 2 · m · f(n)`, where `f(x)` counts marked numbers up to `x` |
| `Erdos488.sharp_of_sharp_filter` | to prove that inequality, every element `a` of `A` with `n < 4a` can be deleted |
| `Erdos488.erdos_488_of_lcm` | the conjecture holds when no two elements of `A` share a multiple up to `n` |
| `Erdos488.erdos_488_of_pairwise_coprime` | the conjecture holds for every set of pairwise coprime numbers whose reciprocals add up to at most 3/4; for example (`erdos_488_of_subset_primes`) for every set of primes between 7 and 83 |
| `Erdos488.erdos_488_of_mean_mult` | the conjecture holds whenever the marked numbers up to `n` are divisible, on average, by at most 1.6 of the elements `a ≤ n/4` (when multiples are counted with repetition the inequality is easy: `tot_ineq_two`) |
| `Erdos488.erdos_488_three_of_card_filter_le_three` | with 3 in place of 2, the conjecture holds whenever at most three elements `a` of `A` satisfy `6a ≤ n`, in particular whenever `n < 6 · min A` |
| `Erdos488.erdos_488_three_of_windowConjecture` | if the window conjecture (every run of `n + 1` consecutive integers holds at most `2 f(n)` marked numbers) is true, the conjecture holds with 3 in place of 2 |

### Erdős Problem 530 (open problem, partial results) — [`Formalisations/Erdos530/`](Formalisations/Erdos530/)

This entry is also about an **open problem**, and the problem is **not solved here**. A set of
numbers is a *Sidon set* if all sums of two of its members are different. Let `ℓ(N)` be the size
of the Sidon set you are guaranteed to find inside any `N` real numbers. It is known that `ℓ(N)`
grows like a constant times `√N`; the problem
([number 530](https://www.erdosproblems.com/530)) asks whether `ℓ(N) ~ √N`, which is what the
evenly spaced set `{1, …, N}` would give.

| Lean name | Statement |
| --- | --- |
| `Erdos530.ell_values` | `ℓ(N) = 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5` for `N = 1, …, 17` |
| `Erdos530.ell_bounds_18_25` | `5 ≤ ℓ(N) ≤ 6` for `18 ≤ N ≤ 25` |
| `Erdos530.ell_le_intervalSidon`, `Erdos530.ell_eq_intervalSidon` | `ℓ(N)` is at most the size of the largest Sidon set inside `{0, 1, …, N - 1}`, with equality for `N ≤ 17`: there the evenly spaced set is a worst case |
| `Erdos530.hasSidon_four_iff` | six real numbers contain a Sidon set of four elements if and only if they are not evenly spaced |
| `Erdos530.hasSidon_five_iff` | eleven real numbers contain a Sidon set of five elements if and only if they are not evenly spaced |

The hardest single fact is that among any 12 real numbers there are always 5 forming a Sidon set.
It is proved by a case analysis with 1,167 cases, found by a search program and checked inside
Lean's kernel by a checker which is itself proved correct.

**Scope, stated honestly:** the problem is about large `N` and remains open; seventeen exact values
do not touch it. I found no earlier source for these small values, but could not read Riddell's
1969 paper where the question was first asked. The folder's
[README](Formalisations/Erdos530/README.md) explains the method, the earlier work and what is not
done.

### Erdős Problem 699 (open problem, partial results) — [`Formalisations/Erdos699/`](Formalisations/Erdos699/)

This entry is also about an **open problem**, and the problem is **not solved here**. Take two
entries `C(n, i)` and `C(n, j)` from the left half of the same row of Pascal's triangle, with
`i < j`. Erdős and Szekeres asked in 1978 whether there is always a prime `p ≥ i` dividing both
([problem 699](https://www.erdosproblems.com/699)), and whether one can even take `p > i` apart
from exceptions (the "strong form").

| Lean name | Statement |
| --- | --- |
| `Erdos699.erdos_699_three_of_lt` | the problem holds for `i = 3` unless a very large power of two divides `n`: it holds whenever `27 · 8^a < 5 (n - 1)(n - 2)`, where `2^a` is the largest power of two dividing `n` (roughly, whenever `2^a < 0.57 · n^(2/3)`) |
| `Erdos699.erdos_699_three_of_not_sixteen_dvd` | in particular the problem holds for `i = 3` whenever `n` is not a multiple of 16 |
| `Erdos699.erdos_699_three_central`, `Erdos699.erdos_699_four_central` | the problem holds for `i = 3` and for `i = 4` when `j = n/2` |
| `Erdos699.erdos_699_of_le_two` | the problem holds for `i ≤ 2` (the Erdős–Szekeres theorem) |
| `Erdos699.four_mul_pred_le_of_not_strictGood`, `Erdos699.ten_mul_pred_le_of_not_strictGood` | wherever the strong form fails, `n`, `n - 1` and `n - 2` are built mostly from primes `≤ i` |
| `Erdos699.mem_exceptionalSet` | eleven explicit exceptions to the strong form with `n` a power of two, up to `n = 2^727` |

Seven of the eleven exceptions (from `n = 2^67` on) lie beyond the published computer searches I
could find. They are exceptions to the strong form only, not counterexamples to the problem.

**Scope, stated honestly:** the problem remains open, including for `i = 3` when `n` is divisible
by a very large power of two (for example when `n` is itself a power of two). The folder's
[README](Formalisations/Erdos699/README.md) lists everything that is proved, the computer
searches, what was tried without success, and the earlier work of others that this builds on.

### Erdős Problem 700, part (b) (machine-checked proof of a known answer) — [`Formalisations/Erdos700/`](Formalisations/Erdos700/)

For a whole number `n`, let `f(n)` be the smallest value of `gcd(n, C(n, k))` over `1 < k ≤ n/2`.
Erdős and Szekeres asked in 1978 whether there are infinitely many composite `n` with
`f(n) > √n` ([problem 700](https://www.erdosproblems.com/700), part (b)). The answer is yes.

| Lean name | Statement |
| --- | --- |
| `Erdos700.erdos_700_parts_ii` | there are infinitely many composite `n` with `f(n)² > n` |
| `Erdos700.f_eq` | `f(pqr) = pq` for primes `p < q < r` with `q - p < r - q` and `2 (r - p)² ≤ p` |
| `Erdos700.exists_triple` | there are such prime triples beyond any bound |

**Scope, stated honestly:** the answer to part (b) was found by other people earlier in 2026, and
the mathematics is theirs (Patrick White with Claude; Liam Price with GPT; an elementary proof by
Adam Tresmontant, which this follows). It was worked out again here before those sources were
found, and no claim to the result is made. What this folder adds is a complete Lean proof of the
statement exactly as it appears in Google DeepMind's formal-conjectures, where it was still marked
open; I could not find another one. Parts (a) and (c) of Problem 700 are not addressed. The
folder's [README](Formalisations/Erdos700/README.md) has the idea of the proof, links and credits.

### Erdős Problem 709 (open problem, partial results) — [`Formalisations/Erdos709/`](Formalisations/Erdos709/)

Take `n` different whole numbers, each at least 2, and a stretch of consecutive integers. How
long must the stretch be, measured in units of the largest of the `n` numbers, to be sure that
it contains a different multiple for each of them? Call the answer `f(n)`. Erdős and Surányi
proved in 1959 that `f(n)` lies between a small power of `log n` and a multiple of `√n`, and
asked for good bounds ([problem 709](https://www.erdosproblems.com/709)).

| Lean name | Statement |
| --- | --- |
| `Erdos709.exp_log_div_log_log_le` | `f(n) ≥ exp(log n / (128 · log log n))`, that is `n^(1/(128 · log log n))`, for every `n ≥ 16^128` |
| `Erdos709.three_le_f`, `four_le_f`, `five_le_f`, `six_le_f`, `seven_le_f_of_quad` | `f(n) ≥ 3` for `n ≥ 6`, `≥ 4` for `n ≥ 17`, `≥ 5` for `n ≥ 70`, `≥ 6` for `n ≥ 559`, `≥ 7` for `n ≥ 2305` |
| `Erdos709.hundredOne_le_f_of_quad`, `thousandOne_le_f_of_quad`, `millionOne_le_f_of_quad` | `f(n) ≥ 101` for `n ≥ 1.9 × 10^14`, `≥ 1001` for `n ≥ 5.0 × 10^25`, `≥ 1 000 001` for `n ≥ 2.5 × 10^67` |
| `Erdos709.exp_sqrt_log_le` | `exp(√(log n) / 6) ≤ (3/2) · f(n)` for every `n ≥ 1` (weaker for large `n`, but with no restriction on `n`) |
| `Erdos709.le_f_of_lines` | the method: a set of lines with distinct slopes which occupies, over the times `1, …, r`, fewer positions than there are lines gives `f(n) ≥ r + 1` |
| `Erdos709.le_f_of_quadLines` | the arrangement of Green and Ruzsa (squares modulo a product of primes) as a statement about `f` |
| `Erdos709.ersu_lower`, `Erdos709.van_doorn_lower` | the two lower bounds recorded for this problem in Google DeepMind's formal-conjectures, word for word as stated there (without proof); both follow from the above |

The definitions of the problem are copied from the formal-conjectures statement.

**Scope, stated honestly:** the problem is open and is *not* solved here: the true size of
`f(n)` is still unknown, and no upper bound is proved. **The growth rate is not a new
discovery.** It comes from an arrangement of Green and Ruzsa (2017), and a paper of Chen and
Korsky from July 2026 ([arXiv:2607.26450](https://arxiv.org/abs/2607.26450)) on a sister
problem already implies a bound of this strength for Problem 709, by the same route. I found
that paper only after publishing a first version of this folder, which proved the weaker bound
`exp(√(log n)/6)` and wrongly suggested that it was new. What I have not found elsewhere is a
formal proof of these lower bounds, and explicit cases beyond the first; I could not read the
discussion thread for the problem on erdosproblems.com. The folder's
[README](Formalisations/Erdos709/README.md) explains the idea in plain words, gives examples
that anyone can check, and says what is whose.

### Erdős Problem 885 (open problem, partial results) — [`Formalisations/Erdos885/`](Formalisations/Erdos885/)

A *factor difference* of a whole number `N` is `|a - b|` for a way of writing `N = a · b`.
Erdős and Rosenfeld asked in 1997 whether, for every `k`, there are `k` numbers sharing at least
`k` factor differences ([problem 885](https://www.erdosproblems.com/885)). This is known for
`k ≤ 4` and open for `k = 5`.

| Lean name | Statement |
| --- | --- |
| `Erdos885.mem_factorDifferenceSet_iff` | `d` is a factor difference of `n` if and only if `4n + d²` is a perfect square |
| `Erdos885.hasCommon_iff_squareSumsets` | `m` numbers sharing `r` factor differences exist if and only if there are a set of `r` numbers and a set of `m + 1` numbers with every sum a perfect square |
| `Erdos885.hasCommon_iff_dual` | `m` numbers sharing `r` differences exist if and only if `r - 1` numbers sharing `m + 1` differences exist; so the open case, 5 and 5, is the same question as 4 and 6 |
| `Erdos885.hasCommon_three_six` | three numbers sharing six factor differences |
| `Erdos885.hasCommon_five_four` | five numbers sharing four factor differences (one number more than the known case `k = 4`) |
| `Erdos885.table1` … `Erdos885.table29` | 29 explicit triples of numbers sharing six factor differences, found by computer search |

**Scope, stated honestly:** the problem is open and is *not* solved here. The two explicit
examples come from a table of squares published by Salem Levinstein in November 2026 for a
different-looking question (two sets of numbers with all sums square). What this folder adds:
the proof that the two questions are the same, the symmetry above, and 28 further such
tables found by exhaustive computer searches. The searches (not checked in Lean) also show that
in the ranges covered there are no four numbers sharing five factor differences, which the case
`k = 5` would need first; they list the near misses. The folder's
[README](Formalisations/Erdos885/README.md) says exactly what range that is, what we expect
beyond it, and whose earlier work this builds on.

### Erdős Problem 963 (open problem, partial results) — [`Formalisations/Erdos963/`](Formalisations/Erdos963)

Call a collection of numbers *independent* if no two different sub-collections have the same
total (`{1, 2, 4}` is, `{1, 2, 3}` is not because `1 + 2 = 3`). Let `f(n)` be the number of
independent numbers you are guaranteed to find among any `n` different real numbers. Erdős asked
whether `f(n) ≥ ⌊log₂ n⌋` always: 8 numbers contain 3 independent ones, 16 contain 4, 32 contain
5, and so on. See [erdosproblems.com/963](https://www.erdosproblems.com/963).

**Scope, stated honestly:** the problem is open and is *not* solved here. What is proved is the
conjecture for every `n ≤ 63`, and the exact value of `f(n)` for every `n ≤ 49`. A second attempt
at the general case did not find a proof either; it pins down what is missing as a statement
about odd numbers, and as a sharper statement about residues (the last two rows of the table,
both conditional theorems). The proof method, the parts found by computer search (and why they
need not be trusted), and what was tried without success are in the
[folder's README](Formalisations/Erdos963/README.md).

| Lean name | Statement |
| --- | --- |
| `Erdos963.erdos_963_of_le_63` | the conjecture `⌊log₂ n⌋ ≤ f(n)` holds for all `n ≤ 63` |
| `Erdos963.exists_dissociated_of_card_le_63` | the same without `f`: any set of at most 63 real numbers contains `⌊log₂ |A|⌋` independent ones |
| `Erdos963.min_log_five_le_f` | for every `n`, `f(n) ≥ min(⌊log₂ n⌋, 5)` |
| `Erdos963.f_eq_zero`, …, `Erdos963.f_eq_five` | exact values: `f(n) = 0, 1, 2, 3, 4, 5` for `n` in `0–1`, `2–3`, `4–7`, `8–13`, `14–27`, `28–49` |
| `Erdos963.f_eq_five_or_six` | `f(n)` is 5 or 6 for `50 ≤ n ≤ 63` |
| `Erdos963.erdos_963_of_goodOdd` | **conditional:** *if* for every `j ≥ 4`, among any `2^j + 1` positive odd integers there are `j + 2` with no relation, *then* the conjecture holds for every `n` (the "if" part is not proved) |
| `Erdos963.erdos_963_of_goodCyc` | **conditional:** *if* for every `j ≥ 4` and every modulus, among any `2^j` residues (nonzero, no two equal or opposite) there are `j + 1` with no relation, *then* the conjecture holds for every `n` (the "if" part is not proved; no counterexample for moduli up to 128 when `j ≤ 4`) |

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

## A note on novelty

None of these results was in Mathlib when they were written here (December 2026). Several large
machine-generated Lean libraries now exist, and some of these theorems, or close relatives, may
appear in them; no claim is made that these are the first Lean proofs anywhere.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
