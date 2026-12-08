# Erdős Problem 709: a lower bound that beats every power of log n

**The problem is open, and this folder does not solve it.** It proves a lower bound which is
stronger than the lower bounds I could find in print or online, and every step is checked by
Lean with no `sorry`. Whether the bound is new is not certain: see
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
times `√n`, and asked for good bounds. Erdős asked again in 1992. The lower bounds I found
are all of the size of `log n` (details [below](#relation-to-earlier-work)).

## What is proved here (Lean-checked)

> **`f(n) ≥ (2/3) · exp(√(log n) / 6)` for every `n ≥ 1`.**
> So `f(n)` grows faster than `log n`, faster than `(log n)^100`, faster than any fixed power of
> `log n`.

(It is still far below the known upper bounds, which are powers of `n`. So the true size of
`f(n)` remains unknown.)

Every theorem below depends only on Lean's three standard axioms.

| File | Lean name | What it says |
| --- | --- | --- |
| [`Basic.lean`](Basic.lean) | `Erdos709.le_f_of_lines` | **The method.** If a set of "lines" with distinct slopes has, over the times `1, …, r`, fewer positions in total than there are lines, then `f(n) ≥ r + 1` for every `n` larger than that number of positions. |
| | `Erdos709.exists_bad_window` | The explicit stretch of integers behind that theorem. |
| | `Erdos709.isAdmissible_self` | `n` itself is always a valid multiplier (so `f(n) ≤ n`-type statements make sense and `f(n)` is a genuine infimum). |
| [`Tensor.lean`](Tensor.lean) | `Erdos709.le_f_of_tensorPow` | Examples can be multiplied together: if a configuration has `g` lines and `σ_t` positions at time `t`, and `σ_1^k + ⋯ + σ_r^k < g^k`, then `f(n) ≥ r + 1` for every `n > σ_1^k + ⋯ + σ_r^k`. |
| | `Erdos709.le_f_of_tensorList` | The same for a product of several different configurations. |
| | `Erdos709.three_le_f` | **`f(n) ≥ 3` for every `n ≥ 6`.** |
| [`Small.lean`](Small.lean) | `Erdos709.four_le_f` | **`f(n) ≥ 4` for every `n ≥ 17`** (17 lines, 16 positions). |
| | `Erdos709.five_le_f` | **`f(n) ≥ 5` for every `n ≥ 70`** (a product of 5 lines and 14 lines). |
| | `Erdos709.six_le_f` | **`f(n) ≥ 6` for every `n ≥ 559`** (a product of 9, 9 and 7 lines). |
| [`Parabola.lean`](Parabola.lean) | `Erdos709.le_f_of_parabola` | A family of examples for every `r`: if `r · (s + r + 1)^k < (2s + r + 2)^k` then `f(n) ≥ r + 1` for every `n > r · (s + r + 1)^k`. |
| | `Erdos709.eleven_le_f`, `Erdos709.twentyOne_le_f` | For instance `f(n) ≥ 11` for `n ≥ 44 774 561`, and `f(n) ≥ 21` for `n ≥ 352 468 336 641`. |
| | `Erdos709.pow_le_f` | **`f(n) ≥ (3/2)^k` whenever `n ≥ 3^(k²+k) / 2^(k²)`.** |
| [`Growth.lean`](Growth.lean) | `Erdos709.exp_sqrt_log_le` | **`exp(√(log n) / 6) ≤ (3/2) · f(n)` for every `n ≥ 1`.** |
| | `Erdos709.log_rpow_isLittleO_f` | **For every real `C`, `(log n)^C = o(f(n))`.** |
| | `Erdos709.ersu_lower`, `Erdos709.van_doorn_lower` | The two known lower bounds recorded in `formal-conjectures` for this problem (`(log n)^c ≪ f(n)` for some `c > 0`, and `log n / log log n ≪ f(n)`), stated word for word as they are stated there. Both follow at once from the line above. In `formal-conjectures` they are stated without proof. |

Some values, to give a feeling for the sizes. The second column is what the Lean theorems
above give (the first four rows are the explicit small cases, the others come from
`le_f_of_parabola` and `pow_le_f`); the third is `log n` for comparison.

| `n` at least | `f(n)` at least | `log n` |
| --- | --- | --- |
| 6 | 3 | 1.8 |
| 17 | 4 | 2.8 |
| 70 | 5 | 4.2 |
| 559 | 6 | 6.3 |
| 4.5 × 10^7 | 11 | 17.6 |
| 3.5 × 10^11 | 21 | 26.6 |
| 2.4 × 10^22 | 57.6 | 51.5 |
| 1.2 × 10^31 | 129.7 | 71.6 |
| 1.6 × 10^41 | 291.9 | 94.9 |

The constant `1/6` in the headline is not optimised (it was chosen to keep the Lean proof
short). On paper, the same theorem `le_f_of_parabola` gives
`f(n) ≥ exp((√(log 2) − ε) · √(log n))` for every `ε > 0` and all large `n`; this last step is
not formalised.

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

**A family for every number of snapshots.** Lines `u = 0, 1, …, D − 1` with slope
`2(D − u)` and a suitable intercept are at position `(u − c)² + constant` at time `t`, where
`c = s + t`. Lines at equal distance from `c` on either side collide. With `D = 2s + r + 2`
lines there are at most `s + r + 1` positions at each of the times `1, …, r`: nearly two lines
per position (`card_slice_parabola_le`). Taking a high enough power then beats any number `r`
of snapshots. The power needed is about `log r`, so the number of integers needed is about
`exp(c · (log r)²)`. Turned around, this is the bound `exp(c · √(log n))`.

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

This check uses exact integer arithmetic and is independent of the Lean proof.

## Relation to earlier work

Sources read on 8 December 2026.

* P. Erdős and J. Surányi (1959) proved `(log n)^c ≪ f(n) ≪ √n` for some `c > 0`.
* The `formal-conjectures` file for this problem records one improvement of the lower bound,
  to `log n / log log n`, obtained from a result of W. van Doorn (Integers, 2026, #A7).
* An AI-written working report at <https://erdosproblemaday.com/report/709> states the lower
  bound `liminf f(n) / log n ≥ 1/e` and the upper bound `f(n) ≤ 7⌈n^(3/7)⌉`, and says that its
  literature search found no other improvement. I have not checked those claims.
* Two preprints by Yi Yu on Zenodo (30 November and 1 December 2026,
  [10.5281/zenodo.24699859](https://doi.org/10.5281/zenodo.24699859) and
  [10.5281/zenodo.24701907](https://doi.org/10.5281/zenodo.24701907); described there as
  AI-generated and AI-reviewed) give upper bounds of the size of `n^(1/3)` for sets of numbers
  with special structure. They contain no lower bound.
* A pull request to `formal-conjectures` (number 8956, opened 1 December 2026) proves the
  Erdős–Surányi upper bound `f(n) ≪ √n` in Lean. The two lower-bound statements proved here
  (`ersu_lower`, `van_doorn_lower`) were still without proof in that library when I looked.
* W. van Doorn, Y. Li and Q. Tang, *Optimal bounds for an Erdős problem on matching integers to
  distinct multiples* ([arXiv:2603.28636](https://arxiv.org/abs/2603.28636), March 2026) solve
  a sister problem (Erdős Problem 650) about stretches of length twice the largest number. Their
  extremal example is the two-snapshot case of the cluster idea used here, and they note that it
  reaches stretches of length just under three times the largest number. For longer stretches
  they write that it is unclear what to expect. **The cluster idea is theirs**; what is added
  here is the reduction to line configurations for any number of snapshots, the product
  construction, and the parabola family.
* The line configurations are the objects of the "sums and differences" problem studied by
  Bourgain, Katz and Tao, and Ruzsa: a set of lines whose snapshots at a few times are small but
  whose slopes are all different. The six lines used for `four_le_f_of_ruzsa` are Ruzsa's
  example, moved into the natural numbers.

## What I could not check

* **The discussion thread for Problem 709 on erdosproblems.com** (three posts at the time of
  writing). The site cannot be reached from the environment this was written in. It is possible
  that this bound, or a better one, is already there.
* Whether the result appears in a paper or preprint I did not find. I searched arXiv, Zenodo,
  GitHub and the web for the problem number and for the obvious keywords (twice, the second
  time after the result was proved).

So "new" here means only: not found by me.

## What is not proved

* **The problem itself.** The true order of growth of `f(n)` is unknown. The lower bound here is
  smaller than every power of `n`; the known upper bounds are powers of `n`.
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
  quoted above. Their *arithmetic Kakeya conjecture* says that with many snapshots the number
  of lines is at most (number of positions)^(1 + ε); if it is true, `f(n)` grows more slowly
  than every power of `n`. So the growth of `f` is governed by how good line configurations can
  be, and that is a hard open question.
* **Small values.** No upper bound for a small case is formalised here. That `f(n) ≥ 3` starts
  exactly at `n = 6` agrees with the theorem of van Doorn, Li and Tang (five numbers can always
  be matched in a stretch twice the largest); I have only checked `f(5) ≤ 2` by hand. The
  thresholds 17, 70 and 559 for `f(n) ≥ 4, 5, 6` are only upper bounds for the true thresholds:
  the search that found them is heuristic, and examples of a different kind may exist.

## Files

* [`Basic.lean`](Basic.lean): the problem, line configurations, the main theorem.
* [`Tensor.lean`](Tensor.lean): products and powers of configurations; `f(n) ≥ 3`.
* [`Small.lean`](Small.lean): explicit small cases, `f(n) ≥ 4, 5, 6`.
* [`Parabola.lean`](Parabola.lean): the parabola family; `f(n) ≥ (3/2)^k`.
* [`Growth.lean`](Growth.lean): the growth statements with `exp`, `log` and `√`.
* [`explore/realize.py`](explore/realize.py): exact-arithmetic check of the examples.
* [`explore/gadget.c`](explore/gadget.c), [`scan.py`](explore/scan.py),
  [`combine.py`](explore/combine.py), [`tolean.py`](explore/tolean.py): the search for small
  configurations (simulated annealing), the search for good products, and the conversion to
  Lean.
