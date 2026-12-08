# Erdős Problem 488: partial results

**The problem is open, and this folder does not solve it.** It contains new partial results,
all checked by Lean with no `sorry`, plus a record of what was tried and where the real
difficulty seems to be.

Problem page: <https://www.erdosproblems.com/488>.
Official Lean statement: `FormalConjectures/ErdosProblems/488.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(still marked `research open` on 7 December 2026).

## The problem in plain words

Pick a few whole numbers, say 4 and 6. Mark every number that is a multiple of at least one of
them: 4, 6, 8, 12, 16, 18, 20, 24, ... Now look at what fraction of the numbers from 1 to `n`
are marked, and compare it with the fraction from 1 to some larger `m`.

Erdős asked: once `n` is at least as big as the largest number you picked, can the fraction up
to `m` ever be as much as **twice** the fraction up to `n`? He believed it cannot.

In symbols: `A` is a finite set of positive integers, `B` is the set of positive multiples of
elements of `A`, and `f(x) = |B ∩ [1, x]|`. The conjecture is

    f(m) / m  <  2 · f(n) / n      for all m > n ≥ max A.

The factor 2 cannot be lowered: with `A = {a}`, `n = 2a − 1`, `m = 2a` the two sides are
`1/a` and `2/(2a − 1)`.

## What is proved here (Lean-checked)

Four files. In all of them `cnt A x` is `f(x)`, and `Sharp A n m` is the inequality
`f(m) · (n + 1) ≤ 2 · m · f(n)`. Every theorem depends only on Lean's three standard axioms.

### [`Basic.lean`](Basic.lean): the sharp form and the peeling method

| Lean name | What it says |
| --- | --- |
| `Erdos488.erdos_iff_sharp` | The conjecture (for all `A`) is **equivalent** to the cleaner statement `f(m) · (n + 1) ≤ 2 · m · f(n)` (for all `A`). The left side is exactly the official `formal-conjectures` statement. |
| `Erdos488.sharp_singleton_eq` | That cleaner inequality is an **equality** for `A = {a}`, `n = 2a − 1`, `m = 2a`, so it cannot be improved. |
| `Erdos488.erdos_488_of_lt_four_mul` | **The conjecture is true whenever `n < 4 · min A`** (stated in exactly the official form, with that one extra hypothesis). |
| `Erdos488.erdos_488_of_lcm` | The conjecture is true whenever no two elements of `A` have a common multiple in `[1, n]`. |
| `Erdos488.sharp_of_sharp_filter` | **Reduction:** to prove the inequality for `(A, n, m)` you may delete every element `a` of `A` with `n < 4a`. So only the elements `a ≤ n/4` matter. |
| `Erdos488.sharp_of_sharp_sdiff` | A more general reduction: you may also delete every `a` for which more than half of its multiples up to `n` are multiples of no other element of `A`. |
| `Erdos488.Sharp.insert`, `Erdos488.priv_ineq` | The "peeling lemma" behind both reductions. |

### [`Small.lean`](Small.lean): every set of at most three numbers

| Lean name | What it says |
| --- | --- |
| `Erdos488.erdos_488_of_card_le_three` | **The conjecture is true for every set `A` with at most three elements** (official form plus `A.card ≤ 3`). |
| `Erdos488.erdos_488_of_card_filter_le_three` | More generally, **the conjecture is true whenever at most three elements `a` of `A` satisfy `4a ≤ n`**. This contains the previous line and the case `n < 4 · min A`. |
| `Erdos488.sharp_of_card_sdiff_le_three` | The same for the sharp form, when all but at most three elements can be deleted by the reductions of `Basic.lean`. |
| `Erdos488.exists_peelable_of_card_le_three` | In every set of at most three numbers, some element can be "peeled" (see below). For larger sets this is an open strengthening of the problem. |
| `Erdos488.t2_ineq` | The lemma behind it: if `s(k)` counts the `j ≤ k` divisible by neither `r₁` nor `r₂`, then `s(K)(q + 1) ≤ 2 K s(q)` for all `K ≥ q ≥ 1`, with **exactly one exception**: `{r₁, r₂} = {2, 3}`, `q = 4`, `K = 7`. |
| `Erdos488.t2_ineq_fails`, `Erdos488.priv_pair_ineq_fails` | The exception is real, and it is the reason the element 12 of `{8, 9, 12}` cannot be peeled at `n = 56`, `m = 84`. |
| `Erdos488.erdos_488_of_two_mem` | The conjecture is true whenever `2 ∈ A`. (This case was already known; see "What others have done".) |
| `Erdos488.sharp_of_dense` | The sharp form is trivially true when at least half of the numbers up to `n + 1` are marked. |

### [`Window.lean`](Window.lean): the window conjecture

The **window conjecture** says: if `n ≥ max A`, then *every* run of `n + 1` consecutive
integers contains at most `2 f(n)` marked numbers. It is a conjecture of this folder, not of
Erdős, and it is **not proved in general**. The file states it (`Erdos488.WindowBound`,
`Erdos488.WindowConjecture`), proves what it would give, and proves it in special cases.

| Lean name | What it says |
| --- | --- |
| `Erdos488.WindowBound.sharp_of_dvd` | The window bound for `(A, n)` gives the sharp form of Erdős's inequality for every `m` that is a multiple of `n + 1`. |
| `Erdos488.WindowBound.three`, `Erdos488.WindowBound.two_add_inv` | It gives Erdős's inequality with **3 in place of 2** for every `m > n`, and with `2 + 1/j` in place of 2 once `m ≥ j(n + 1)`. |
| `Erdos488.erdos_488_three_of_windowConjecture` | So: *if* the window conjecture is true, the official statement holds with 3 in place of 2. |
| `Erdos488.window_of_common_multiple`, `Erdos488.windowBound_of_dvd` | The window bound holds for every window that contains a common multiple of all elements of `A`; hence for all windows when `lcm A ≤ n + 1`. |
| `Erdos488.windowBound_of_card_le_three` | **The window conjecture is true for sets of at most three numbers.** |
| `Erdos488.windowBound_of_card_filter_le_three`, `Erdos488.windowBound_of_lt_six_mul` | It is true whenever at most three elements `a` of `A` satisfy `6a ≤ n`; in particular whenever `n < 6 · min A`. |
| `Erdos488.windowBound_of_partners`, `Erdos488.windowBound_of_lcm` | It is true when every element of `A` shares a multiple `≤ n` with at most two other elements. |
| `Erdos488.erdos_488_three_of_card_filter_le_three`, `Erdos488.erdos_488_three_of_lt_six_mul` | **Unconditional weak form:** the official statement with 3 in place of 2 holds whenever at most three elements `a` satisfy `6a ≤ n`, in particular whenever `n < 6 · min A`. |

### [`Multiplicity.lean`](Multiplicity.lean): counting with repetition

Let `S(x) = Σ ⌊x/a⌋`, summed over `a ∈ A`. This counts the marked numbers up to `x` *with
repetition*: a number is counted once for each element of `A` that divides it. The ratio
`S(x) / f(x)` is the average number of elements of `A` dividing a marked number up to `x`.
Call it the **average multiplicity** up to `x`. In Lean, `S` is `tot A x`.

| Lean name | What it says |
| --- | --- |
| `Erdos488.tot_ineq_two`, `Erdos488.tot_ineq_card` | **Counted with repetition, Erdős's inequality is true and easy:** `S(m)(n + 1) ≤ 2 m S(n)` for every `m`, once `n ≥ max A`. More precisely `S(m)(n + 1) ≤ m (S(n) + |A|)`. |
| `Erdos488.sharp_of_mult` | Hence the sharp inequality holds for `(A, n, m)` whenever the average multiplicity up to `n` is at most the average multiplicity up to `m`. (`sharp_of_mult_card` is the precise form.) |
| `Erdos488.sharp_of_tot_add_card_le` | It holds for every `m` whenever `S(n) + |A| ≤ 2 f(n)`. |
| `Erdos488.erdos_488_of_mean_mult` | **The conjecture is true whenever the small generators have average multiplicity at most 8/5 up to `n`.** Official form plus one hypothesis: `5 · Σ ⌊n/a⌋ ≤ 8 · (number of marked numbers up to n)`, both taken over the elements `a` with `4a ≤ n` only. |
| `Erdos488.two_mul_tot_le` | Bonferroni's inequality `2 S(x) ≤ 2 f(x) + P(x)`, where `P(x) = Σ ⌊x / lcm(a, b)⌋` over ordered pairs of distinct elements of `A`. |
| `Erdos488.erdos_488_of_pairwise_coprime` | **The conjecture is true for every set of pairwise coprime numbers whose reciprocals add up to at most 3/4** (official form plus those two hypotheses), for all `m > n ≥ max A`. |
| `Erdos488.erdos_488_of_subset_primes` | For example, it is true for every set of primes between 7 and 83. |

**How strong is all this?** Modest. Sets of three numbers and the range `n < 4 · min A` are
genuine but small slices of the problem. The multiplicity criterion is different in kind: it
puts no bound on the size of `A`, and it says what a counterexample would have to look like.
Its marked numbers up to `n` would have to be divisible by several generators at once: on
average by more than 1.6 of the small generators, and on average by more generators than the
marked numbers up to `m` are. On small sets the criterion decides everything: for every set inside
`[2, 30]` and every `n` up to `12 · max A` (272 million cases) its hypothesis holds, by a
computer check described below. It says nothing about sets like "all primes up to 73" or "all
integers between `x/5` and `x`", where marked numbers have many divisors in `A`. Those are
the hard cases; see "Where the difficulty is".

The equivalence with the `(n + 1)` form is still the most useful single tool: it replaces a
strict inequality by a clean one that has exact equality cases, which is what an induction
needs.

## Why these are true

**The sharp form.** If `f(m)(n + 1) ≤ 2 m f(n)` then `f(m) · n < 2 m f(n)`, which is Erdős's
inequality. Conversely, multiply every element of `A` by a large number `g`. The marked numbers
are multiplied by `g` too, so `f` at `g·n + (g − 1)` for the new set equals `f(n)` for the old
one. Erdős's inequality for the new set at `n' = g(n + 1) − 1`, `m' = g·m` reads
`f(m)(g(n + 1) − 1) < 2 g m f(n)`. If the sharp form failed, the left side would be at least
`g(2 m f(n) + 1) − f(m)`, which is impossible once `g > f(m)`.

**Peeling.** Add the elements of `A` one at a time. When `a` is added, `f(x)` grows by the
number `P(x)` of multiples of `a` up to `x` that were not already marked. If each newcomer
satisfies `P(m)(n + 1) ≤ 2 m P(n)`, adding up gives the sharp form for `A`.

Write `q = ⌊n/a⌋`, `K = ⌊m/a⌋`, and let `s(k)` be the number of `j ≤ k` with `j·a` not already
marked, so `P(n) = s(q)` and `P(m) = s(K)`. Since `n + 1 ≤ (q + 1)a` and `K·a ≤ m`, it is
enough to show `s(K)(q + 1) ≤ 2 K s(q)`. For `q ≤ 3` this is a short case check on whether
`a`, `2a`, `3a` were already marked. If `2a` was marked then every even multiple was, so
`s(K) ≤ ⌈K/2⌉`; if `2a` and `3a` were both marked then `s(K) ≤ ⌈K/2⌉ − 1`. In every case the
inequality follows.

**It stops at `q = 4`.** For `A = {8, 9, 12}`, `n = 56`, `m = 84` the element 12 has `q = 4`,
`P(56) = 1`, `P(84) = 3`, and `3 · 57 = 171 > 168 = 2 · 84 · 1`. The conjecture still holds for
this set (8 can be peeled instead), but no rule that treats one element at a time in a fixed
order survives all examples.

**Three numbers.** Whether `j·a` is already marked by another element `b` depends only on
whether `r = b / gcd(a, b)` divides `j`. So with two other elements, `s(k)` counts the `j ≤ k`
divisible by neither of two numbers `r₁, r₂`, and the two-modulus lemma `t2_ineq` says the
needed inequality holds except when `{r₁, r₂} = {2, 3}`, `q = 4`, `K = 7`. In a set
`{a, b, c}`, suppose `c` is in that exceptional position. Then one of the others, say `a`, has
`a / gcd(a, c) = 2`, so `a = 2g` with `g = gcd(a, c)`. For `a` to be exceptional as well we
would need `c = 3g` and `⌊n/c⌋ = ⌊n/a⌋ = 4`, that is `n ≥ 12g` and `n < 10g` at once. So `a`
can be peeled instead, leaving a two-element set, which is handled the same way.

**Windows.** The marked set is symmetric about any common multiple `y` of `A`: `y − j` is
marked exactly when `j` is, and `y + j` is marked exactly when `j` is. So a window through `y`
splits into two pieces that are copies of `[1, j]` and `[1, n − j]`, and one of the two is short
enough to miss the largest marked number below `n`. For general windows the file peels
generators as before; the window version of the peeling lemma works for `n < 6a`.

**Counting with repetition.** For one generator `a` with `q = ⌊n/a⌋` we have
`n + 1 ≤ (q + 1)a` and `⌊m/a⌋ · a ≤ m`, so `⌊m/a⌋ (n + 1) ≤ m (q + 1)`. Adding over `a ∈ A`
gives `S(m)(n + 1) ≤ m (S(n) + |A|)`, which is at most `2 m S(n)` when `n ≥ max A`. Since
`f(m) ≤ S(m)` always, `S(n) + |A| ≤ 2 f(n)` is enough for the sharp form. When every generator
is at most `n/4` we have `|A| ≤ S(n)/4`, so `S(n) ≤ (8/5) f(n)` is enough. For pairwise coprime
sets, Bonferroni gives `f(n) ≥ S(n) − P(n)/2`, and `P(n) ≤ S(n) · Σ 1/a` because
`⌊n/(ab)⌋ ≤ ⌊n/a⌋ / b`. With `Σ 1/a ≤ 3/4` this gives `f(n) ≥ (5/8) S(n)`.

## Proved on paper with a finite computer check, not yet in Lean

**The conjecture holds whenever `n < 10 · min A`.** (Lean has this with 4 in place of 10.)
One may assume no element of `A` divides another. Let `a` be the smallest element. For any
other `b`, the number `r = b / gcd(a, b)` is at least 3: it is not 1 because `b` does not divide
`a`, and `r = 2` would mean `b = 2a`. So `s(k)` counts the `j ≤ k` not divisible by any member
of a set `R` of numbers `≥ 3`. Members of `R` larger than `q = ⌊n/a⌋ ≤ 9` only make the
inequality easier, so the worst case is some `R ⊆ {3, ..., 9}`; `s` is periodic, so each such
`R` is a finite check. [`explore/minrule.py`](explore/minrule.py) does it: no failure for
`q ≤ 9`. Hence the smallest element can always be peeled, and one repeats. The constant 10 is
best possible *for this rule*: for `A = {6, 8, 9, 15, 21}`, `n = 65`, `m = 228` the element 6
has `P(65) = 2`, `P(228) = 14`, and `14 · 66 = 924 > 912 = 2 · 228 · 2`.

## Computer experiments

Programs are in [`explore/`](explore). They are evidence, not proof.

* `search1.c`: every set `A ⊆ [1, 24]` with no element dividing another (59,264 sets), every
  `n` from `max A` to `12 · max A`, every `m ≤ 2048`. No counterexample. The ratio
  `f(m)(n + 1) / (2 m f(n))` reaches 1 only for one-element sets.
* `exhaust.c`: every such set inside `[2, 22]` with `lcm ≤ 60000`, `n` up to `11 · max A`, and
  *all* `m` (exact, by periodicity): 1,636,734 cases. In every case some element can be peeled
  for all `m` at once. The rule "peel the element with the largest fraction of private
  multiples up to `n`" never failed. The rule "peel the smallest or the largest" fails, first at
  `A = {6, 8, 9, 11, 14, 15}`, `n = 73`.
* `window.c`: the window conjecture for all such sets inside `[2, 22]` with `lcm ≤ 100000`,
  `n` up to `6 · max A`, every window position: 978,549 cases, no failure. `wc_exhaust.c` is a
  second, independently written check (sets inside `[2, 20]`, 313,239 cases, no failure).
  Equality is common and not limited to one-element sets, for example `A = {3, 4}`, `n = 5`,
  and `A = {5, 6, 7}`, `n = 8`.
* `two_moduli.py`, `three_moduli.py`: exceptions to the two- and three-modulus versions of the
  peeling inequality. With three moduli there are infinitely many: `(2, 3, 5)` at `q = 6`, and
  `(2, 3, r)` at `q = 4`, `K = 7` for every `r ≥ 11` coprime to 6. A proof for four-element
  sets along the same lines looks possible but long.
* `verify_claims.py`: an independent recount of the specific numbers quoted in this README.
* `mult_cover.c`: how often the multiplicity criterion applies. For every set inside `[2, 30]`
  with no element dividing another (879,935 sets) and every `n` from `max A` to `12 · max A`
  (271,662,139 cases), the inequality `S(n) + |A'| ≤ 2 f(n)` holds for the set `A'` of
  generators `a ≤ n/4`. So in that whole range `sharp_of_tot_add_card_le` and the reduction
  theorem give the conjecture for every `m`. The simpler "8/5" form covers 99.1% of the cases.
  The criterion does fail for larger sets, for instance for `A` = the primes up to 73 and
  `n = 10^6`, where `S + |A| = 1,756,579 > 1,747,250 = 2f`. (The conjecture holds there for
  the simple reason that `2 ∈ A`.)
* `ivl488.c`, `verify_interval.py`: the "interval family" described below.
* `limit_model.c`, `limit_model_ld.c`, `limit_two_windows.c`, `limit_fit.py`: the limit model
  described under "Where the difficulty is".

## The three stronger conjectures: where they stand

The first version of this write-up listed three stronger statements suggested by experiment.

1. **A peelable element always exists.** For every `A` and `m > n ≥ max A` some `a ∈ A`
   satisfies `P_a(m)(n + 1) ≤ 2 m P_a(n)`, where `P_a` counts multiples of `a` that are
   multiples of no other element. This gives the conjecture by induction on `|A|`.
   *Status: proved for `|A| ≤ 3` (Lean) and when `n < 10 · min A` (paper plus computer). No
   counterexample in any search. Open in general.*
2. **The "exactly one" version.** Let `U(x)` count the numbers up to `x` that are multiples of
   exactly one element of `A`; claim `U(m)(n + 1) ≤ 2 m U(n)`.
   *Status: **false.*** For `A` = the 28 primes up to 107, `n = 445`, `m = 19291`:
   `U(445) = 73`, `U(19291) = 6405`, and `6405 · 446 = 2,856,630 > 2,816,486 = 2 · 19291 · 73`.
   (Erdős's inequality itself holds comfortably there.) So one cannot prove the conjecture by
   adding up the peeling inequality over all elements at once.
3. **The window conjecture.** *Status: stated in Lean and proved for `|A| ≤ 3`, for
   `n < 6 · min A`, and in the other cases listed above. No counterexample. Open in general.*

## Where the difficulty is

For small sets the largest value of the ratio `f(m)(n + 1) / (2 m f(n))` with every element
at most `n/4` is exactly 5/8, and the conjecture says the ratio never exceeds 1. For large sets
5/8 is not the truth. Take `A` = **all integers in `(x/5, x]`**. Then the best ratio with
`n ≥ 4x` is

| `x` | 100 | 200 | 400 | 800 | 1600 |
| --- | --- | --- | --- | --- | --- |
| ratio | 0.5613 | 0.5748 | 0.5866 | 0.5962 | 0.6041 |

(exact counts, `m` up to a finite bound; the first three were recomputed independently), and
about 0.63 at `x = 102400` (a random-sampling estimate, not exact). The ratio keeps creeping
up, by roughly 0.004 each time `x` doubles, with `n` near `0.4 x²`.

For this family the marked numbers are "the numbers with a divisor in `(x/5, x]`". How many
such numbers there are up to `N` is the *multiplication table problem*. Ford's theorem (2008)
gives the order of magnitude, but not the constants, and Erdős's inequality for this family
is a statement about exactly those constants.

### Why a factor of two: divisors come in pairs

`Multiplicity.lean` says where to look. In the notation of that file, the ratio in the
conjecture is

    (average multiplicity up to n) / (average multiplicity up to m)  ×  S(m)(n + 1) / (2 m S(n)),

and the last factor is at most 1 (it is close to 1/2 when all generators are small compared
with `n`). So the conjecture can only fail if marked numbers up to `n` are divisible by clearly
more generators, on average, than marked numbers up to `m`: about twice as many.

For interval sets there is a mechanism that produces exactly a factor of two. Let `A` = all
integers in `(y, z]` and `n = y·z`. If `t ≤ n` has a divisor `d` with `y < d ≤ z`, then
`t/d < z`, and for most such `t` also `t/d > y`. So the divisors of `t` inside the interval
pair off, `d` with `t/d`. If every marked number up to `n` had exactly one such pair, and every
marked number in general had exactly one divisor in the interval, then `f(n)/n` would be
exactly half the long-run density and the ratio would be exactly 1. Real marked numbers
usually have several divisors in the interval, and then the pairing costs less than a factor
of two. Everything depends on how much less.

### A limit model: the ratio climbs to at least 0.88

To see what happens for sets far too large to count, take `A` = all integers in
`(y, y^(1+u)]` and let `y → ∞` with `u` fixed. The question then stops depending on `y`.

* Measure prime factors on a logarithmic scale, in units of `log y`. The prime factors below
  `y^(1+u)` of a typical very large integer then look like a Poisson process with intensity
  `dξ/ξ` on `(0, 1+u]`. The prime factors of a typical integer of size `y^N` look like `N`
  times a Poisson–Dirichlet sequence (the pieces of a randomly broken stick of length `N`).
* The integer is marked exactly when some of its prime factors multiply to a number in
  `(y, y^(1+u)]`, that is, when some of the points add up to a number in `(1, 1+u]`.

So the density of marked numbers tends to `D(u)`, the probability that the Poisson process has
such a subset, and `f(n)/n` at `n = y^N` tends to `g_u(N)`, the same probability for the stick
of length `N`. These limits should follow from Billingsley's theorem on the distribution of
prime factors; I have not written out a proof. Both probabilities are easy to estimate by
random sampling ([`explore/limit_model.c`](explore/limit_model.c)). The program reproduces
three values that can be computed exactly, `D(1) = 1 − e^(−γ)/2 = 0.71927`,
`g_1(3) = 1 − log(3/2) = 0.59453` and `g_1(2.5) = 1 − log(5/4) = 0.77686`, to four decimal
places. Its values of `D(u)` also decay at the rate Ford's theorem requires, like
`u^δ (log 1/u)^(−3/2)` with `δ = 0.086` (a free fit of the exponent gives 0.083).

What the model shows:

1. **A dip at `n` = (smallest element) × (largest element).** As a function of `N`, `g_u(N)`
   drops sharply at `N = 2 + u`, exactly where the pairing happens. For `u = 0.01`:

   | `N` | 1.6 | 1.9 | 2.0 | 2.01 | 2.05 | 2.2 | 2.5 | 4 | ∞ |
   | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
   | `g_u(N)` | 0.288 | 0.245 | 0.196 | 0.165 | 0.222 | 0.245 | 0.254 | 0.254 | 0.2546 |

2. **The ratio grows as the interval gets relatively shorter.** The limiting ratio is
   `R(u) = D(u) / (2 g_u(2 + u))`, and the conjecture needs it to be at most 1.

   | `u` | 0.5 | 0.1 | 0.01 | 10⁻³ | 10⁻⁴ | 10⁻⁶ | 10⁻⁸ | 10⁻¹⁰ | 10⁻¹² | 10⁻¹⁴ |
   | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
   | `D(u)` | 0.622 | 0.428 | 0.255 | 0.160 | 0.105 | 0.0497 | 0.0252 | 0.0135 | 0.0074 | 0.0042 |
   | `R(u)` | 0.640 | 0.710 | 0.771 | 0.805 | 0.824 | 0.849 | 0.862 | 0.870 | 0.877 | 0.881 |

   The sampling error in `R` is at most 0.002. Choosing the best `m`, instead of letting
   `m → ∞`, adds about 1% (measured at `u = 0.01`).

3. **Where does it level off?** The formula `R(u) = 0.912 − 1.07 / (log(1/u) + 3.0)` fits
   every value with `u ≤ 0.1` within the sampling error. That would put the limit as `u → 0`
   near 0.91. Other shapes that fit the last few values acceptably give limits anywhere from
   0.90 to 1.00 ([`explore/limit_fit.py`](explore/limit_fit.py)), so the numbers alone do not
   settle whether the limit is below 1. A random-walk heuristic for the fine structure of
   these numbers suggests corrections of order `1 / log(1/u)`, which is the first shape; that
   is a heuristic, not a proof.

4. **Two windows are worse than one.** Taking `A` = the integers in two short intervals placed
   symmetrically about `√n` on the logarithmic scale also forces pairing, but gives smaller
   ratios. With each interval of logarithmic width `0.001 · log n`: 0.78 when the two touch at
   `√n` and form a single window, 0.73 when they sit at `n^(1/3)` and `n^(2/3)`, and 0.71 at
   `n^(1/4)` and `n^(3/4)` ([`explore/limit_two_windows.c`](explore/limit_two_windows.c)).

What this means:

* Among sets with every element at most `n/4`, the ratio is not bounded by 5/8. In this model
  it reaches at least 0.88. So Erdős's factor 2 has at most about 12% to spare, and any proof
  that gives away more than that at some step cannot work.
* The sets that realise these ratios are astronomically large: `u = 10⁻¹⁴` needs `log y` far
  above `10¹⁴`. None of this can be checked by direct counting. At sizes that can be counted
  the true ratio is below the model's: 0.6325 at `x = 102400`, against 0.69 in the model for
  the same `u = 0.162`.
* Whether the limit of `R(u)` is below 1 is a question about the fine structure of the
  multiplication table problem, which as far as I know is out of reach of current methods. If
  the limit were above 1 the conjecture would be false. Nothing here suggests that, but
  nothing here rules it out rigorously either. Any full proof of the conjecture has to deal
  with this family.

### Would a larger constant in place of 2 be easier?

Not obviously. Erdős's inequality with some fixed larger constant `C` in place of 2 is also
open in general; the window results above give 3 only in special cases. For `A` = all integers
in `(y, 2y]`, the statement `f(m)/m ≤ C · f(n)/n` for all `m > n ≥ 2y` says that the proportion
of numbers with a divisor in `(y, 2y]` is the same, up to a constant factor, at every scale
from `2y` upwards. Statements of that kind are the order-of-magnitude half of the
multiplication table problem, which Ford settled in 2008 after decades of partial results. So
a proof of the weak form for all sets would have to contain a uniform version of that theorem.
I do not see an elementary route, and did not find one.

## What was tried and did not work

These are hand arguments and are not machine-checked.

* Peeling in a fixed order. "Smallest first", "largest first" and "smallest or largest" fail
  on small examples found by the search.
* Adding the peeling inequality over all elements (the "exactly one" version): false, see
  above.
* Sending each marked number to its largest marked proper divisor, or splitting credit equally
  among the elements dividing it. Neither gives the constant 2. A marked number up to `m`
  cannot in general be charged to one of its own divisors among the marked numbers up to `n`:
  that scheme already fails for a single generator `a < n/9`.
* Inclusion–exclusion and Bonferroni bounds: too lossy when `A` is large.
* Induction on a prime dividing some elements, `f_A(x) = f_{A₀}(x) − f_{A₀}(x/p) + f_{A'}(x/p)`:
  needs a "relative" inequality that is false.
* Proving the window conjecture for arbitrary shifts of each residue class. That generalisation
  is false (take `g · {primes ≤ 1000}` with distinct shifts mod `g`), so a proof has to use the
  fact that all classes pass through 0.
* Restricting to "sparse" sets. Multiplying `A` by `g` and replacing `n` by `g(n + 1) − 1`
  turns any example into a sparse one with the same counts, so nothing is gained.

## What others have done

The problem has a discussion thread on erdosproblems.com with about 31 posts. I could not open
the site directly and read the thread only through a stored summary, so this account is
incomplete. According to that summary, people there have proved the conjecture when `2 ∈ A`,
for the three-element family `A = {2u, 3v, uv}`, and for some further special families (partly
checked in Lean), have tested tens of thousands of sets by computer without finding a
counterexample, and regard even weakened versions of the problem as hard. The community
database at [teorth/erdosproblems](https://github.com/teorth/erdosproblems) lists the problem as
open ("falsifiable"), last updated 29 March 2026.

Both of those proved cases are covered here: `2 ∈ A` by `erdos_488_of_two_mem`, and every
three-element set by `erdos_488_of_card_le_three`.

## Caveats

* I did not see the `(n + 1)` form, the case `n < 4 · min A`, the reduction, the result for all
  three-element sets, the window conjecture, the multiplicity criterion, the pairwise coprime
  case or the limit model in what I could read of that thread or on the problem page, but I
  have not done a thorough literature search. They may be known. Please read "new" as "not
  found by me".
* Lean guarantees the proofs. A human should still check that the *statements* say what is
  claimed above; `Erdos488Statement` in `Basic.lean` is a copy of the official statement.
* The section "Proved on paper" is not machine-checked, and the experiments are evidence only.
* The limit model is a random-sampling computation resting on limit theorems that I have not
  proved here. Its numbers carry sampling error, and its extrapolation to `u → 0` is a guess.
* For the multiplicity criterion, Lean checks the theorem. The statement that its hypothesis
  holds in 272 million small cases comes from a C program.
* Nothing here has been posted to erdosproblems.com, Mathlib, or arXiv.

## Reproducing

    lake build Formalisations.Erdos488.Basic Formalisations.Erdos488.Small Formalisations.Erdos488.Window Formalisations.Erdos488.Multiplicity

    cd Formalisations/Erdos488/explore
    gcc -O2 -o search1 search1.c && ./search1 24 2048 12
    gcc -O2 -o exhaust exhaust.c && ./exhaust 22 60000 11
    gcc -O2 -o wc_exhaust wc_exhaust.c && ./wc_exhaust 20 30000 6
    python3 minrule.py 11
    python3 verify_claims.py
    python3 verify_interval.py
    gcc -O2 -o mult_cover mult_cover.c && ./mult_cover 30 12
    gcc -O2 -o limit_model limit_model.c -lm
    ./limit_model 0 1 0 100000000 1          # D(1), exact value 0.719270
    ./limit_model 0 0.01 0 100000000 1       # D(0.01)
    ./limit_model 1 0.01 2.01 100000000 2    # g at the dip, N = 2 + u
    gcc -O2 -o limit_model_ld limit_model_ld.c -lm && ./limit_model_ld 1 1e-12 0 100000000 3
    gcc -O2 -o limit_two_windows limit_two_windows.c -lm && ./limit_two_windows 1 0.5 0.001 40000000 4
    python3 limit_fit.py
