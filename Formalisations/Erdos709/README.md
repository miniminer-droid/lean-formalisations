# Erdős Problem 709: lower bounds, checked by Lean

**The problem is open, and this folder does not solve it.** It contains machine-checked proofs
(Lean, no `sorry`) of lower bounds for the function `f(n)` of the problem.

**What is new here and what is not.** Please read this before anything else.

* **The growth rate proved here is not a new discovery.** The strongest bound in this folder,
  `f(n) ≥ n^(1 / (128 · log log n))`, comes from an arrangement of Ben Green and Imre Ruzsa
  (2017). In a paper posted on arXiv on 29 July 2026, Kaizhe Chen and Samuel Korsky used that
  arrangement, with the same Chinese-remainder set-up as here, on a sister problem (different
  multiples of the primes up to `n`), and their theorem gives a bound of this strength for
  Problem 709 in a few lines (explained [below](#relation-to-earlier-work)). Their paper does
  not mention Problem 709, and I found it only on 8 December 2026, after the first version of
  this folder was already public.
* **Correction.** The first version of this folder (earlier on 8 December 2026) proved a weaker
  bound, `f(n) ≥ (2/3) · exp(√(log n) / 6)`, by a construction I had found myself, and said
  that it was stronger than any lower bound I could find and so appeared to be new. My search
  had missed Chen and Korsky's paper: the bound that follows from it is stronger, four months
  older, and rests on the same basic picture. The Lean proofs of the first version are correct
  and are still here; what was wrong was the suggestion that the bound was new.
* **What I have not found elsewhere:** a formal proof of any of these lower bounds (the two
  lower bounds recorded for this problem in `formal-conjectures` are stated there without
  proof), and explicit cases such as `f(n) ≥ 4` for `n ≥ 17`, `f(n) ≥ 5` for `n ≥ 70` and
  `f(n) ≥ 7` for `n ≥ 2305`. "Not found" means only that: see
  [What I could not check](#what-i-could-not-check).

Problem page: <https://www.erdosproblems.com/709>.
Official Lean statement: `FormalConjectures/ErdosProblems/709.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(marked `research open`; read on 8 December 2026). The definitions of the problem in
[`Basic.lean`](Basic.lean) are copied from that file, so the theorems here are about exactly
that statement.

## The problem in plain words

Take `n` different whole numbers, each at least 2. Take a stretch of consecutive whole numbers.
We want to pick from the stretch a multiple of the first number, a multiple of the second, and
so on, **all different**.

For example, take the numbers 2 and 3 and the stretch 5, 6, 7. The only multiple of 2 in the
stretch is 6, and the only multiple of 3 is also 6, so it cannot be done. In a longer stretch it
can.

How long must the stretch be to be *sure* of success, whatever the `n` numbers are and wherever
the stretch starts? The natural unit of length is the largest of the `n` numbers. Erdős and
Surányi defined `f(n)` as the smallest multiplier that always works: every stretch of at least
`f(n) × (the largest number)` consecutive integers contains different multiples of all `n`
numbers.

They proved in 1959 that `f(n)` is at least a small power of `log n` and at most a constant
times `√n`, and asked for good bounds. Erdős asked again in 1992.

## What is proved here (Lean-checked)

> **`f(n) ≥ exp(log n / (128 · log log n))`, that is `f(n) ≥ n^(1 / (128 · log log n))`, for
> every `n ≥ 16^128`.**
> For comparison: every power of `log n` is eventually smaller than this, and every power of
> `n` is eventually larger.

> **Concrete cases:** `f(n) ≥ 3` for `n ≥ 6`, `≥ 4` for `n ≥ 17`, `≥ 5` for `n ≥ 70`, `≥ 6` for
> `n ≥ 559`, `≥ 7` for `n ≥ 2305`, `≥ 101` for `n ≥ 1.9 × 10^14`, `≥ 1001` for
> `n ≥ 5.0 × 10^25`, `≥ 1 000 001` for `n ≥ 2.5 × 10^67`.

(The known upper bounds are powers of `n`, so the true size of `f(n)` remains unknown.)

Every theorem below depends only on Lean's three standard axioms.

| File | Lean name | What it says |
| --- | --- | --- |
| [`Basic.lean`](Basic.lean) | `Erdos709.le_f_of_lines` | **The method.** If a set of "lines" with distinct slopes has, over the times `1, …, r`, fewer positions in total than there are lines, then `f(n) ≥ r + 1` for every `n` larger than that number of positions. |
| | `Erdos709.exists_bad_window` | The explicit stretch of integers behind that theorem. |
| | `Erdos709.isAdmissible_self` | `n` itself is always a valid multiplier (so `f(n)` is a genuine infimum). |
| [`Quadratic.lean`](Quadratic.lean) | `Erdos709.le_f_of_quadLines` | **The quadratic arrangement of Green and Ruzsa**, as a statement about `f`: for a modulus `Q`, a multiplier `λ` and a centre `c`, let `W` be the sum over `t = 1, …, r` of `(λ·\|t − c\| + 1)` times the number of values of `x² + (t − c)·x` modulo `Q`. If `W < λ·Q` and `W < n` then `f(n) ≥ r + 1`. |
| | `Erdos709.card_quadValues_mul_le`, `Erdos709.card_quadValues_le_of_odd` | The number of values of `x² + s·x` is multiplicative over coprime moduli, and at most `(q + 1)/2` for an odd modulus `q`. |
| | `Erdos709.le_f_of_moduli` | The same theorem for a product of pairwise coprime moduli. |
| [`QuadraticCases.lean`](QuadraticCases.lean) | `Erdos709.seven_le_f_of_quad`, `eleven_…`, `twentyOne_…`, `hundredOne_…`, `thousandOne_…`, `tenThousandOne_…`, `millionOne_le_f_of_quad` | **`f(n) ≥ 7` for `n ≥ 2305`, `≥ 11` for `n ≥ 126 721`, `≥ 21` for `n ≥ 29 272 321`, `≥ 101` for `n ≥ 189 301 432 320 001`, `≥ 1001` for `n ≥ 5.0 × 10^25`, `≥ 10 001` for `n ≥ 4.7 × 10^38`, `≥ 1 000 001` for `n ≥ 2.5 × 10^67`.** The exact thresholds are in the file. |
| [`QuadraticGrowth.lean`](QuadraticGrowth.lean) | `Erdos709.exp_log_div_log_log_le` | **`exp(log n / (128 · log log n)) ≤ f(n)` for every `n ≥ 16^128`.** |
| | `Erdos709.exp_log_div_log_log_isBigO_f` | The same as an asymptotic statement. |
| | `Erdos709.two_pow_sub_one_le_f_of_log` | An explicit form: if `(4e + 5)·(⌊log₂(2k)⌋ + 1) ≤ 2k` and `n ≥ 16^k` then `f(n) ≥ 2^e − 1`. |
| | `Erdos709.four_pow_le_pow_card_oddPrimes` | The fact about primes that is needed (Chebyshev's argument with the middle binomial coefficient): if there are `m` odd primes up to `2k`, then `4^k ≤ (2k)^(m + 2)`. |
| [`Tensor.lean`](Tensor.lean) | `Erdos709.le_f_of_tensorPow`, `Erdos709.le_f_of_tensorList` | Arrangements can be multiplied together: the numbers of lines multiply, the numbers of positions at each time at most multiply. |
| | `Erdos709.three_le_f` | **`f(n) ≥ 3` for every `n ≥ 6`.** |
| [`Small.lean`](Small.lean) | `Erdos709.four_le_f` | **`f(n) ≥ 4` for every `n ≥ 17`** (17 lines, 16 positions). |
| | `Erdos709.five_le_f` | **`f(n) ≥ 5` for every `n ≥ 70`** (a product of 5 lines and 14 lines). |
| | `Erdos709.six_le_f` | **`f(n) ≥ 6` for every `n ≥ 559`** (a product of 9, 9 and 7 lines). |
| [`Parabola.lean`](Parabola.lean) | `Erdos709.le_f_of_parabola`, `Erdos709.pow_le_f` | The construction of the first version of this folder (weaker than the quadratic arrangement): `f(n) ≥ (3/2)^k` whenever `n ≥ 3^(k²+k) / 2^(k²)`. |
| [`Growth.lean`](Growth.lean) | `Erdos709.exp_sqrt_log_le` | From that construction: `exp(√(log n) / 6) ≤ (3/2) · f(n)` for **every** `n ≥ 1` (weaker for large `n`, but with no restriction on `n`). |
| | `Erdos709.log_rpow_isLittleO_f` | For every real `C`, `(log n)^C = o(f(n))`. |
| | `Erdos709.ersu_lower`, `Erdos709.van_doorn_lower` | The two lower bounds recorded in `formal-conjectures` for this problem (`(log n)^c ≪ f(n)` for some `c > 0`, and `log n / log log n ≪ f(n)`), stated word for word as they are stated there, where they have no proof. Both follow at once from the line above. |

Some values, to give a feeling for the sizes. The second column is what the Lean theorems
above give; the third is `log n` for comparison.

| `n` at least | `f(n)` at least | `log n` | Lean theorem |
| --- | --- | --- | --- |
| 6 | 3 | 1.8 | `three_le_f` |
| 17 | 4 | 2.8 | `four_le_f` |
| 70 | 5 | 4.2 | `five_le_f` |
| 559 | 6 | 6.3 | `six_le_f` |
| 2305 | 7 | 7.7 | `seven_le_f_of_quad` |
| 126 721 | 11 | 11.7 | `eleven_le_f_of_quad` |
| 29 272 321 | 21 | 17.2 | `twentyOne_le_f_of_quad` |
| 1.9 × 10^14 | 101 | 32.9 | `hundredOne_le_f_of_quad` |
| 5.0 × 10^25 | 1001 | 59.2 | `thousandOne_le_f_of_quad` |
| 4.7 × 10^38 | 10 001 | 89.0 | `tenThousandOne_le_f_of_quad` |
| 2.5 × 10^67 | 1 000 001 | 155.2 | `millionOne_le_f_of_quad` |

The first four rows come from small arrangements found by a computer search; the others from
the quadratic arrangement, with moduli chosen by [`explore/quadratic.py`](explore/quadratic.py).
None of the thresholds is claimed to be best possible.

The constant `1/128` in the headline is not optimised (it was chosen to keep the Lean proof
short). On paper the same construction gives `f(n) ≥ n^((c − ε) / log log n)` with
`c = (log 2)/2` for every `ε > 0` and all large `n`, which is the constant in Chen and
Korsky's theorem; this last step is not formalised here.

## The idea, in plain words

**Clusters.** Take a large number `m` and several numbers slightly larger than `m`, say
`m + δ₁, m + δ₂, …`. Choose the starting point so that each of them has a multiple very close
to it. Walking along the number line from there, the multiples of all of these numbers come in
*clusters*: one near the start, the next about `m` further on, the next about `2m` further on.
A stretch placed between the first cluster and cluster number `r + 1` has length almost
`(r + 1) · m`, contains exactly `r` clusters, and each of our numbers has exactly one multiple
in each cluster.

**Lines.** Inside cluster number `t`, the multiple of `m + δ` sits at (its offset at the
start) `+ t · δ`. So each number behaves like a point moving at constant speed: a *line* with an
intercept (the starting offset) and a slope (`δ`). The clusters are snapshots of all the lines
at the times `1, 2, …, r`.

**Collisions.** If the lines are arranged so that at each of those times many of them are at
the same position, the snapshots contain few different positions. If all the snapshots together
contain fewer positions than there are lines, there are fewer available multiples than numbers,
and no choice of different multiples exists. That is the theorem `le_f_of_lines`.

The number theory needed is small. Taking the slopes to be multiples of a factorial makes the
numbers pairwise coprime (`coprime_gen`), and then the Chinese remainder theorem lets us choose
the starting offsets freely (`exists_bad_window`).

**Examples.** For two snapshots, take positions `{10, 11}` at time 1 and `{12, 14, 18}` at
time 2: there are `2 × 3 = 6` lines through one position of each, with 6 different slopes, and
only 5 positions. This gives `f(n) ≥ 3` from `n = 6` on. For three snapshots it is harder. Six
lines with only three positions at each of three times exist (a classical example of Ruzsa
about sums and differences of sets), but that is 9 positions for 6 lines: not enough yet.

**Multiplying examples.** Two configurations can be combined like the two digits of a
two-digit number. The numbers of lines multiply, and the number of positions in each snapshot
at most multiplies (`card_tensor`, `card_slice_tensor_le`). The square of the six-line example
has 36 lines and at most `9 + 9 + 9 = 27` positions. This gives `f(n) ≥ 4` from `n = 28` on
(`four_le_f_of_ruzsa`).

**Searching for small examples.** A computer search over small sets of positions
([`explore/gadget.c`](explore/gadget.c)) found better configurations: 17 lines with only
`6 + 4 + 6 = 16` positions over three snapshots, which gives `f(n) ≥ 4` from `n = 17` on, and
pairs and triples of small configurations whose products give `f(n) ≥ 5` from `n = 70` on and
`f(n) ≥ 6` from `n = 559` on. Lean does not trust the search: it recomputes the snapshots of
each configuration from scratch (`Small.lean`).

**The quadratic arrangement (Green and Ruzsa).** Fix a number `Q` and take `Q` lines, numbered
`E = 0, 1, …, Q − 1`. Line `E` has slope `E` and starts at the remainder of `E²` on division
by `Q`. At time `t` its position then leaves the same remainder as
`E² + t·E = (E + t/2)² − t²/4`: a square, shifted by an amount that depends only on the time.
Now a fact about remainders: on division by an odd prime `p`, only `(p + 1)/2` of the `p`
possible remainders are squares, about half. If `Q` is a product of `k` different odd primes,
only about one remainder in `2^k` is a square. So at every time the `Q` lines crowd into a small
fraction of the available places. There is a price: as time goes on the positions spread over
a longer range (about `t·Q`), which over `r` snapshots costs a factor of about `r²`. But every
extra prime gains a factor of about 2, so about `2·log₂ r` primes are enough to have fewer
positions than lines. The number of lines is then the product of the first `2·log₂ r` odd
primes, which is roughly `r^(3 · log log r)`. Turned around: with `n` numbers one reaches
`r ≈ n^(c / log log n)`. In Lean this is `le_f_of_quadLines`; the versions used for the table
also use the moduli 4, 9, 25 and 49, start the clock in the middle (`c`), and use several
copies of the range of slopes (`λ`), which saves a constant factor.

**An earlier family (the first version of this folder).** Lines `u = 0, 1, …, D − 1` with slope
`2(D − u)` and a suitable intercept are at position `(u − c)² + constant` at time `t`, where
`c = s + t`. Lines at equal distance from `c` on either side collide. With `D = 2s + r + 2`
lines there are at most `s + r + 1` positions at each of the times `1, …, r`: nearly two lines
per position (`card_slice_parabola_le`). Taking a high enough power then beats any number `r`
of snapshots. The power needed is about `log r`, so the number of integers needed is about
`exp(c · (log r)²)`. Turned around, this is the bound `exp(c · √(log n))`: more than any power
of `log n`, but much less than the quadratic arrangement gives.

## An example anyone can check

The six numbers

    210211, 210421, 210631, 210841, 211471, 211681

and the stretch of 627 902 consecutive integers starting at

    21801411711924345596581904741778

(2.97 times the largest of the six numbers). The only integers in this stretch divisible by any
of the six numbers are the five at offsets 210000, 210210, 420421, 420841 and 421681 from the
start. Six numbers, five possible multiples: no choice of six different multiples exists.

[`explore/realize.py`](explore/realize.py) produces this example and checks it by listing the
multiples directly. It does the same for the larger examples:

| numbers | length of the stretch / largest number | integers in the stretch divisible by any of them |
| --- | --- | --- |
| 6 | 2.99997 | 5 |
| 17 | 3.99989 | 16 |
| 70 | 4.99995 | 69 |
| 567 | 5.99988 | 550 |

[`explore/quadratic.py`](explore/quadratic.py) does the same for two small quadratic
arrangements:

| numbers | length of the stretch / largest number | integers in the stretch divisible by any of them |
| --- | --- | --- |
| 48 (moduli 4 and 3) | 3.99971 | 41 |
| 360 (moduli 4, 9 and 5) | 4.99997 | 278 |

These checks use exact integer arithmetic and are independent of the Lean proof.

## Relation to earlier work

Sources read on 8 December 2026.

**The problem itself.**

* P. Erdős and J. Surányi (1959) proved `(log n)^c ≪ f(n) ≪ √n` for some `c > 0`.
* The `formal-conjectures` file for this problem records one improvement of the lower bound,
  to `log n / log log n`, obtained from a result of W. van Doorn (Integers 26 (2026), #A7) on
  the sister problem described next.
* An AI-written working report at <https://erdosproblemaday.com/report/709> (27 July 2026)
  states the lower bound `liminf f(n) / log n ≥ 1/e`, obtained from a paper of S. D. Kominers
  on the sister problem, and the upper bound `f(n) ≤ 7⌈n^(3/7)⌉`, and says that its literature
  search found no other improvement. I have not checked those claims.
* Two preprints by Yi Yu on Zenodo (30 November and 1 December 2026,
  [10.5281/zenodo.24699859](https://doi.org/10.5281/zenodo.24699859) and
  [10.5281/zenodo.24701907](https://doi.org/10.5281/zenodo.24701907); described there as
  AI-generated and AI-reviewed) give upper bounds of the size of `n^(1/3)` for sets of numbers
  with special structure. They contain no lower bound.
* A pull request to `formal-conjectures` (number 8956, opened 1 December 2026) proves the
  Erdős–Surányi upper bound `f(n) ≪ √n` in Lean. The two lower-bound statements proved here
  (`ersu_lower`, `van_doorn_lower`) were still without proof in that library when I looked.

**The sister problem, and why its lower bounds carry over.** Erdős Problems 710 and 711 ask the
same question for the particular numbers `1, 2, …, N`: how long must a stretch be to contain
different multiples of all of them? Call the answer `F(N)`, and `h(N)` the answer for the
primes up to `N` only. If some stretch of length `H` contains no different multiples for the
primes up to `N`, then these primes are a set of fewer than `N` numbers, none larger than `N`,
that fails in a stretch of length `H`; so `f(n) ≥ H / N` where `n` is the number of primes up
to `N`. In this way every bound `h(N) ≥ N × (something)` gives `f(n) ≥ (something)`, with `n`
a little smaller than `N`. The two lower bounds for `f` in the previous list were obtained
like this.

* **K. Chen and S. Korsky, *Improved Bounds for Distinct Multiples in Intervals***
  ([arXiv:2607.26450](https://arxiv.org/abs/2607.26450), submitted 29 July 2026, revised
  13 August 2026) prove `F(N) ≥ h(N) ≥ N · exp(c · log N / log log N)` with
  `c = (log 2)/2 − o(1)`. By the remark above this gives
  **`f(n) ≥ exp(c′ · log n / log log n)`**, the growth rate proved in this folder. Their proof
  takes the primes in a short interval, chooses the starting point by the Chinese remainder
  theorem so that the multiples of the prime `p` in the stretch are `m + b_p + j·p` with `b_p`
  the remainder of `p²` modulo a product `Q` of small primes, and counts with Green and
  Ruzsa's observation about squares. That is the cluster picture and the quadratic arrangement
  of this folder. **So the idea and the growth rate are theirs** (and Green and Ruzsa's). The
  differences here are small: Problem 709 allows any numbers, so the numbers can be chosen in
  an arithmetic pattern instead of among the primes, which makes the argument shorter and
  gives explicit small cases; and everything is checked by Lean. Their paper also proves the
  upper bound `F(N) ≤ N^(4/3 + o(1))` for the sister problem, which is not touched here.
* **B. Green and I. Z. Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao***
  (Periodica Mathematica Hungarica 78 (2019), [arXiv:1712.02108](https://arxiv.org/abs/1712.02108)),
  Section 5: the quadratic arrangement. They use it to build a set of `N^(1 − c / log log k)`
  integers that contains an arithmetic progression of length `k` with every common difference
  from 1 to `N`.
* S. D. Kominers, *Long Intervals Without Distinct Multiples of the First n Positive Integers*
  ([arXiv:2607.10431](https://arxiv.org/abs/2607.10431), July 2026): `F(N) ≫ N log N` by a
  different method; asks whether `F(N) ≪ N log N` (Chen and Korsky: no).
* W. van Doorn, Y. Li and Q. Tang, *Optimal bounds for an Erdős problem on matching integers to
  distinct multiples* ([arXiv:2603.28636](https://arxiv.org/abs/2603.28636), March 2026) solve
  another sister problem (Erdős Problem 650) about stretches of length twice the largest
  number. Their extremal example is the two-snapshot case of the cluster idea, and they note
  that it reaches stretches of length just under three times the largest number.
* The line configurations are the objects of the "sums and differences" problem studied by
  Bourgain, Katz and Tao, and Ruzsa: a set of lines whose snapshots at a few times are small but
  whose slopes are all different. The six lines used for `four_le_f_of_ruzsa` are Ruzsa's
  example, moved into the natural numbers.

**What the first version of this folder contained.** The reduction to line configurations
(`le_f_of_lines`), products of configurations, the small cases found by search, and the
parabola family with the bound `exp(√(log n)/6)`. I found these without knowing the paper of
Chen and Korsky, which already contained the cluster picture for any number of snapshots and
a better arrangement.

## What I could not check

* **The discussion thread for Problem 709 on erdosproblems.com** (three posts at the time of
  writing), and the current text of the problem page. The site cannot be reached from the
  environment this was written in. It is quite possible that the bound from Chen and Korsky's
  paper is already recorded there.
* Whether the explicit small cases, or a formal proof, appear somewhere I did not look. I
  searched arXiv, Zenodo, GitHub and the web three times on 8 December 2026. The first two
  searches, by problem number and obvious keywords, missed the paper of Chen and Korsky; the
  third, by the method (the Green–Ruzsa arrangement), found it. So these searches can clearly
  miss things.

So "not found elsewhere" means only: not found by me.

## What is not proved

* **The problem itself.** The true order of growth of `f(n)` is unknown. The lower bound here is
  smaller than every power of `n`; the known upper bounds are powers of `n`.
* **The sharp constant.** The Lean theorem has `1/128` where the paper argument has
  `(log 2)/2 − ε`.
* **No upper bound is proved here**, apart from the trivial `isAdmissible_self`.
* **A lower bound that is a power of `n` should not be expected**, from this method or any
  other, unless a well-known conjecture is false. The reason, on paper (not formalised and not
  checked by anyone else): if some numbers have no distinct multiples in a stretch, Hall's
  marriage theorem gives a subfamily with fewer multiples in the stretch than members. Inside
  any piece of the stretch of length `r` times the largest number, each member has `r`
  consecutive multiples, and the pairs (first multiple, the number itself) form a line
  configuration with `r` snapshots and distinct slopes. So every limit on line configurations
  (how many lines for a given number of positions) is an upper bound for `f`. The theorems of
  Katz and Tao on sums and differences are such limits, and give bounds like the `n^(3/7)`
  quoted above (Chen and Korsky use the same link in an appendix of their paper for the
  sister problem). Their *arithmetic Kakeya conjecture* says that with many snapshots the
  number of lines is at most (number of positions)^(1 + ε); if it is true, `f(n)` grows more
  slowly than every power of `n`. So the growth of `f` is governed by how good line
  configurations can be, and that is a hard open question. The quadratic arrangement is the
  best configuration known.
* **Small values.** No upper bound for a small case is formalised here. That `f(n) ≥ 3` starts
  exactly at `n = 6` agrees with the theorem of van Doorn, Li and Tang (five numbers can always
  be matched in a stretch twice the largest); I have only checked `f(5) ≤ 2` by hand. The
  thresholds 17, 70, 559, 2305 and so on are only upper bounds for the true thresholds: the
  searches that found them are heuristic, and examples of a different kind may exist.

## Files

* [`Basic.lean`](Basic.lean): the problem, line configurations, the main theorem.
* [`Quadratic.lean`](Quadratic.lean): the quadratic arrangement as a theorem about `f`.
* [`QuadraticCases.lean`](QuadraticCases.lean): concrete cases, from `f(n) ≥ 7` to
  `f(n) ≥ 1 000 001`.
* [`QuadraticGrowth.lean`](QuadraticGrowth.lean): the growth rate `n^(1/(128 · log log n))`.
* [`Tensor.lean`](Tensor.lean): products and powers of configurations; `f(n) ≥ 3`.
* [`Small.lean`](Small.lean): explicit small cases, `f(n) ≥ 4, 5, 6`.
* [`Parabola.lean`](Parabola.lean), [`Growth.lean`](Growth.lean): the first version's family
  and its bound `exp(√(log n)/6)`, valid for every `n`; the two `formal-conjectures`
  statements.
* [`explore/realize.py`](explore/realize.py): exact-arithmetic check of the examples.
* [`explore/quadratic.py`](explore/quadratic.py): the quadratic arrangement: exact counts,
  exact-arithmetic check of two small cases, and the choice of moduli for the concrete cases.
* [`explore/gadget.c`](explore/gadget.c), [`scan.py`](explore/scan.py),
  [`combine.py`](explore/combine.py), [`tolean.py`](explore/tolean.py): the search for small
  configurations (simulated annealing), the search for good products, and the conversion to
  Lean.
