# Erdős Problem 963: partial results

**The problem is open, and this folder does not solve it.** It proves the conjectured inequality
for every `n ≤ 63` and finds the exact answer for every `n ≤ 49`. It also pins down what is
missing: Lean confirms that the whole conjecture would follow from one statement about odd
numbers, which nobody has proved (see "What would settle it" below). Everything is checked by
Lean with no `sorry` and only Lean's three standard axioms.

Problem page: <https://www.erdosproblems.com/963> (marked open; checked 8 December 2026).
Official Lean statement: `FormalConjectures/ErdosProblems/963.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).
The definition of `f` used here is the one from that file.

## The problem in plain words

Call a collection of numbers **independent** (mathematicians say *dissociated*) if no two
different sub-collections have the same total. For example `{1, 2, 4}` is independent: its eight
sub-collections add up to 0, 1, 2, 3, 4, 5, 6, 7, all different. But `{1, 2, 3}` is not, because
`1 + 2 = 3`.

Now somebody hands you `n` different real numbers, chosen as awkwardly as they like. How many
independent numbers can you always find among them? Call the guaranteed amount `f(n)`.

Erdős showed that you can always find about `log₃ n` (the number of times you can divide `n` by 3),
and asked whether you can always find `⌊log₂ n⌋` (the number of times you can halve `n`):

    f(n) ≥ ⌊log₂ n⌋   for every n ≥ 1?

So the question is whether 8 numbers always contain 3 independent ones, 16 always contain 4,
32 always contain 5, 64 always contain 6, and so on for ever.

## What is proved here (Lean-checked)

| Lean name | File | What it says |
| --- | --- | --- |
| `Erdos963.erdos_963_of_le_63` | `Main.lean` | **The conjecture holds for every `n ≤ 63`:** `Nat.log 2 n ≤ f n`. |
| `Erdos963.exists_dissociated_of_card_le_63` | `Main.lean` | The same without `f`: every set `A` of at most 63 real numbers contains at least `⌊log₂ |A|⌋` independent numbers. |
| `Erdos963.exists_dissociated_of_pos` | `Main.lean` | Sharper for positive numbers: every set of at most 31 *positive* real numbers contains at least `⌊log₂ |A|⌋ + 1` independent numbers. |
| `Erdos963.min_log_five_le_f` | `Main.lean` | For **every** `n`: `f n ≥ min(⌊log₂ n⌋, 5)`. In particular `f n ≥ 5` for all `n ≥ 28` (`five_le_f`). |
| `Erdos963.f_eq_zero`, `f_eq_one`, `f_eq_two`, `f_eq_three`, `f_eq_four`, `f_eq_five` | `Upper.lean` | **The exact value of `f n` for every `n ≤ 49`** (table below). |
| `Erdos963.f_le_six`, `f_eq_five_or_six` | `Upper.lean` | For `50 ≤ n ≤ 63`, `f n` is 5 or 6. |
| `Erdos963.erdos_963_of_goodOdd` | `Reduction.lean` | **Conditional.** *If* for every `j ≥ 4`, among any `2^j + 1` positive odd integers there are `j + 2` with no relation, *then* the conjecture holds for every `n`. The "if" part is not proved. |
| `Erdos963.erdos_963_of_le_127_of_goodOdd` | `Reduction.lean` | **Conditional.** *If* among any 19 positive odd integers there are 6 with no relation, *then* the conjecture holds for every `n ≤ 127`. |
| `Erdos963.erdos_963_of_goodCyc` | `Reduction.lean` | **Conditional.** *If* the "clock statement" of section 6 below holds for every `j ≥ 4`, *then* the conjecture holds for every `n`. The clock statement is not proved either. |

The exact values:

| `n` | 0, 1 | 2, 3 | 4 – 7 | 8 – 13 | 14 – 27 | 28 – 49 | 50 – 63 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `f(n)` | 0 | 1 | 2 | 3 | 4 | 5 | 5 or 6 |
| what the conjecture asks for, `⌊log₂ n⌋` | 0 | 1 | 2 | 3 | 3 or 4 | 4 or 5 | 5 |

So in this range the conjecture is true with a little room to spare: 14 numbers already guarantee
4 independent ones (the conjecture only promises that from 16 on), and 28 numbers already
guarantee 5 (promised from 32 on).

The building blocks, which may be useful to anyone who continues:

| Lean name | What it says |
| --- | --- |
| `Erdos963.Good.step` | The odd/even induction described below. |
| `Erdos963.good_seven_four` | Among any 7 positive integers there are 4 with no relation. (Best possible: `{1, …, 6}`.) |
| `Erdos963.goodOdd_five_four` | Among any 5 positive odd integers there are 4 with no relation. (Best possible: `1 + 7 = 3 + 5`.) |
| `Erdos963.goodOdd_eight_five` | Among any 8 positive odd integers there are 5 with no relation. (Best possible: `{1, 3, …, 13}`.) |
| `Erdos963.good_fourteen_five` | Among any 14 positive integers there are 5 with no relation. (Best possible: `{1, …, 10, 12, 13, 15}`.) |
| `Erdos963.exists_dissociated_of_good` | The passage from positive integers to arbitrary real numbers. |
| `Erdos963.noDiss_sound`, `f_le_of_noDiss` | A verified search that proves upper bounds for `f`. |

Here a *relation* between numbers `x₁, …, x_k` means an equation `±x_a ± x_b ± … = 0` using some
of them, each at most once. A collection of positive numbers is independent exactly when it has
no relation (move the minus signs to the other side).

**How strong is this?** It is a finite piece of an infinite question, so it is evidence, not a
solution. What it adds to what I could find written down: the computer searches reported on the
discussion page of the problem look at sets of small whole numbers, which can show that `f(n)` is
*at most* something but can never prove a statement about *all* sets of real numbers. Here `f(n)`
is determined exactly for all `n ≤ 49`, for arbitrary real numbers, with a machine-checked proof.

## How the proof works

**Step 1: only positive whole numbers matter.** Among `2m` real numbers at least `m` are positive
or at least `m` are negative (even if one of them is zero), and flipping all signs changes
nothing. Real numbers can be replaced
by whole numbers without creating or destroying relations (`Basic.lean` does this with a
`ℚ`-linear map `ℝ → ℚ`). Write `Good m k` for the statement *every set of `m` positive integers
contains `k` numbers with no relation*. Then `Good m k` gives `f(n) ≥ k` for all `n ≥ 2m`, and the
conjecture is equivalent to `Good (2^d) (d + 1)` for all `d`.

**Step 2: odd and even numbers (`Good.step`).** Suppose `Good m₁ k` is known, and suppose every
set of `m₂` positive *odd* integers contains `k + 1` numbers with no relation. Then
`Good (m₁ + m₂ − 1) (k + 1)` holds. Proof: take `m₁ + m₂ − 1` positive integers and divide them
all by 2 as often as possible, so that at least one is odd. If at least `m₂` of them are odd, we
are done by assumption. Otherwise at least `m₁` are even; halve those, pick `k` of them with no
relation, and add one odd number. A relation that used the odd number would say "odd = even".

**Step 3: two finite facts.** With step 2 the whole result follows from

* among any 7 positive integers there are 4 with no relation, and
* among any 8 positive odd integers there are 5 with no relation

(7 + 8 − 1 = 14, so `Good 14 5`, so `f(n) ≥ 5` for `n ≥ 28`). These are still statements about
infinitely many sets, so they cannot be checked by trying examples. They are proved by a **case
tree**. Sort the numbers. Pick 4 of the 7. If they had a relation, it would be one of 6 possible
kinds (for instance "the largest is the sum of the other three"). Each kind gives an equation.
In each case pick another 4 numbers, and so on. Every branch eventually runs into a
contradiction: the equations collected force two of the numbers to be equal or out of order, or
they are impossible for whole numbers (for instance they would make an even number odd). Since
every branch dies, some 4 numbers have no relation.

The tree for 7 numbers has 134 branch points and 671 dead ends. The tree for 8 odd numbers (5 at
a time, 10 kinds of relation) has 2,800 branch points and 25,201 dead ends.

**Step 4: upper bounds.** To show that `f(n)` is not larger than claimed one needs awkward sets.
They are `{0, ±1, ±2, ±3}`, `{0, ±1, …, ±6}`, `{0} ∪ {±t : t ∈ {1, …, 10, 12, 13, 15}}` and
`{0} ∪ {±t : t ∈ {1, …, 21, 24, 25, 27}}`. That such a set has no 3, 4, 5, 6 independent numbers
is a finite check, done by a small search program (`noDiss` in `Upper.lean`).

## Why you do not have to trust the computer search

The case trees were found by a Python script, and every dead end comes with a short certificate:
numbers which combine the collected equations into something visibly false, such as `0 ≤ −1`, or
into an equation that is impossible modulo some number. These certificates are data, stored in
`Cert74.lean` and `Cert85.lean`.

Lean does not take them on trust. `Checker.lean` contains a small checking program written in
Lean together with a Lean proof that if the program accepts a tree, the corresponding statement
is true (`Tree.check_sound`). Lean's kernel then runs that program on all 25,872 certificates.
The same goes for the search in `Upper.lean` (`noDiss_sound`). No `native_decide` and no extra
axioms are used, so the only things to trust are the Lean kernel and the statements of the final
theorems. A wrong certificate is rejected (tested).

## What is not proved, and what was tried

* **The conjecture for all `n`.** Still open.
* **`n` from 64 to 127** would need `Good 32 6`. By step 2 this would follow from "among any 19
  positive odd integers there are 6 with no relation". The same method applies in principle, but
  there are 42 kinds of relation between 6 odd numbers instead of 10 between 5, and the tree was
  too large for the search used here.
* **The exact value of `f(n)` for `50 ≤ n ≤ 63`** (5 or 6). This comes down to whether some set of
  25 positive numbers has no 6 independent ones. The best set found has 24.
* **A general argument.** See the next section.

## What would settle it (a second attempt, December 2026)

After the results above were written I made a focused attempt on the general case. **It did not
produce a proof.** This section records what came out of it, so that nobody has to repeat it.

Notation: `M(d)` is the largest size of a set of positive integers with no `d + 1` independent
numbers, and `Odd(d)` is the same for sets of odd integers. The conjecture says `M(d) ≤ 2^d − 1`
for all `d`. Proved above: `M(1), …, M(4) = 1, 3, 6, 13` and `Odd(1), …, Odd(4) = 1, 2, 4, 7`.

### 1. The missing piece, stated exactly ([`Reduction.lean`](Reduction.lean), Lean-checked)

> **Odd statement.** For every `j`: among any `2^j + 1` positive odd integers there are `j + 2`
> with no relation.

Lean proves that this statement implies the conjecture for every `n`
(`Erdos963.erdos_963_of_goodOdd`; the proof is the odd/even induction of step 2, repeated). The
odd statement is true for `j = 0, 1, 2, 3`, and those cases are proved here (`goodOdd_two_two`,
`goodOdd_three_three`, `goodOdd_five_four`, `goodOdd_nine_five`). The first open case is `j = 4`:

> Among any 17 positive odd integers, are there always 6 with no relation?

Because 14 numbers already do at the previous level what the conjecture only asks of 16, the
first case can be weakened: 19 odd integers instead of 17 are enough
(`erdos_963_of_goodOdd'`), and that case alone would give the conjecture for all `n ≤ 127`
(`erdos_963_of_le_127_of_goodOdd`).

### 2. The pattern holds one step further, as far as a search can tell

The observed pattern is `Odd(d) = M(d − 1) + 1` (it is `2, 4, 7` for `d = 2, 3, 4`). For `d = 5`
it predicts `Odd(5) = 14`: among any 15 positive odd integers there are 6 with no relation. That
is stronger than the 17 or 19 needed above. The program
[`search/extremal_search.cpp`](search/extremal_search.cpp) went through all sets of 15 odd
numbers up to 75 and found none without 6 independent numbers. It also found that
`{1, 3, …, 23, 27, 29}` is the only set of 14 odd numbers up to 45 without them. These searches
are evidence only. They are not checked in Lean, and they say nothing about larger numbers.

### 3. The pattern need not hold exactly

If `Odd(d) ≤ M(d − 1) + 1 + e(d)` with some error `e(d) ≥ 0`, the odd/even induction gives
`M(d) + 1 ≤ 2 (M(d − 1) + 1) + e(d)`. Starting from `M(4) + 1 = 14 = (7/8) · 16`, the conjecture
follows as long as `e(5)/2^5 + e(6)/2^6 + … ≤ 1/8`. For example it would be enough to prove
`Odd(5) = 14` (a finite statement) and `Odd(d) ≤ M(d − 1) + d − 2` for all `d ≥ 6`. So a proof
may lose a little at every step. (This remark is not formalised.)

### 4. Where the natural proof works, and where it breaks

The natural idea is: take `m + 1` odd numbers, subtract the smallest from the others and halve.
That leaves `m` positive integers, among which there are `k` with no relation if `Good m k` holds.
Then hope that the corresponding `k` odd numbers, together with the smallest, have no relation.

* This works for **balanced** relations, those with equally many terms on both sides, because
  they survive subtracting a constant from every number. So the step is fine whenever only
  balanced relations can occur. Two such situations: all the numbers lie within a factor
  `1 + 2/k` of each other; or all the numbers leave the same remainder when divided by some
  `Q > k + 1` that has no common factor with that remainder. (Not formalised.)
* It fails in general. For `{1, 5, 9, 15}` the halved differences are `{2, 4, 7}`, which have no
  relation, but `1 + 5 + 9 = 15`. The culprits are **unbalanced** relations, where a few large
  numbers equal many small ones. No single fixed way of choosing the numbers gets around this.
* A small simplification: if every odd number that leaves remainder 3 when divided by 4 is
  replaced by its negative, then in every relation the number of plus signs minus the number of
  minus signs is divisible by 4. In this form `1 + 5 + 9 − 15 = 0` has four plus signs. Unbalanced
  relations are therefore rigid, and in the small cases they can be dodged by hand (this gives a
  short proof for 5 odd numbers), but I could not turn that into an argument for all sizes.

### 5. A second route: distinct supports

Let `B` be a largest independent subset of a set `A` of positive integers, with `k` elements.
Every other number `a` in `A` is a sum of some elements of `B` with signs. Call the set of
elements used a *support* of `a` (a number can have several).

> **Distinct supports.** For a suitable choice of `B`, the numbers of `A` outside `B` can be given
> pairwise different supports.

If this is true for every `A`, the conjecture follows at once: a support is a subset of `B` with
at least two elements, there are `2^k − 1 − k` of those, so `A` has at most `2^k − 1` elements.
The script [`search/distinct_supports.py`](search/distinct_supports.py) looked for
counterexamples and found none:

* all 65,399 subsets of `{1, …, 16}` with at least three elements;
* the extremal sets used in this folder;
* 6,330 sets built to be awkward: a set `B` together with two numbers whose only support is the
  same subset of `B` (`B` with 4 elements up to 40, or 5 elements up to 22).

The choice of `B` matters. In about one set in 25 some largest independent subset fails, and
simple rules such as "take the lexicographically first one" or "take the one with the largest
sum" fail on examples like `{1, 3, 5, 7, 9, 20}`. A proof would need the right rule for choosing
`B`, or an exchange argument. I did not find one. I also do not know whether this statement
appears in the literature.

### 6. A sharper form of the question, on a clock ([`Reduction.lean`](Reduction.lean))

Replace the integers by the hours on a clock with `b` hours (mathematicians say: the residues
modulo `b`). Hours are added around the clock, and a relation is a signed sum that lands on 0.
Count an hour `x` and its opposite `b − x` as the same, and leave out the hour 0.

> **Clock statement.** On a clock of any size, among any `2^k` hours there are `k + 1` with no
> relation.

What I can say about it:

* **It would settle the problem.** Lean proves that the clock statement implies the odd
  statement of section 1 (`GoodCyc.goodOdd`), hence the conjecture (`erdos_963_of_goodCyc`). The
  idea: given positive odd integers, use the largest one as the size of the clock. The others are
  different hours (two of them cannot add up to the largest, because it is odd and their sum is
  even). Independent hours, together with the largest number, are independent integers.
* **It cannot be improved, for any `k`.** A clock with `2^(k+1) − 1` hours has `2^k − 1` hours up
  to sign, and no `k + 1` of them are independent, simply because `2^(k+1)` different sub-totals
  do not fit on that clock. For the integers there is room to spare (6 instead of 7, 13 instead
  of 15); on clocks there is none.
* **It is true in the cases I could check.** For `k = 1` and `k = 2` there is a short proof by
  hand (not formalised). The program [`search/cyclic_search.cpp`](search/cyclic_search.cpp) found
  no counterexample for `k = 3` and `k = 4` on any clock with at most 128 hours, nor for `k = 5`
  on clocks with at most 83 hours. These searches are not checked in Lean.
* **It explains the awkward sets used above.** In `{1, …, 10, 12, 13, 15}` take the largest
  number, 15, as the size of the clock. The other numbers are then all the hours of that clock,
  each written in both of its forms `x` and `15 − x`, except that 11 and 14 are left out. In the
  same way `{1, …, 21, 24, 25, 27}` is the clock with 27 hours, without 22, 23 and 26.
* **Clocks are special.** In other finite number systems the same statement is false: among
  pairs of residues modulo 3 there are 4 elements with no 3 independent ones, and among triples
  of residues modulo 5 there are 32 elements with no 6 independent ones
  ([`search/group_examples.py`](search/group_examples.py)). So a proof has to use that there is
  only one "direction" on a clock.
* **The two other statements are special to the integers.** On a clock with 20 hours the five odd
  hours `1, 3, 5, 7, 9` contain no 4 independent ones. So the odd statement does not carry over to
  clocks, and neither do the distinct supports of section 5 (three independent hours leave two
  others, and on this clock each of the two needs all three).

The clock statement asks for more than Erdős did, so it may well be false for larger `k` even
if the conjecture is true. I did not find it in the literature, and I do not know whether it is
new.

### 7. What was not attempted

A computer proof of the first open case (17 or 19 odd integers, 6 with no relation), which would
extend the Lean-checked range to `n ≤ 127`. The case analysis is much larger than the ones in this
folder: there are 42 kinds of relation between 6 odd numbers instead of 10 between 5.

## Earlier work

* The problem and the bound `f(n) ≥ ⌊log₃ n⌋` are due to Erdős.
* On the discussion page of the problem, the contributor KoishiChan sketched (December 2025) an
  argument that `f(n)` is asymptotically `log₂ n`; that does not give the exact inequality for
  each `n`. The contributor BAKKAOUI reported (September 2026) the set `{1, …, 10, 12, 13, 15}`,
  which is used above for `f(n) ≤ 4`, and searches over sets of small integers.
* That no 7 numbers in `{1, …, 43}` have distinct subset sums (used here only for `{1, …, 31}`) is
  a classical fact about the Conway–Guy sequence.
* The definition of `f` and the lemma `le_f` are taken from `formal-conjectures` (Apache 2.0).

I did not find the results of this folder elsewhere (discussion page and a web search, 8 December
2026). Small cases of open problems are often worked out privately, so please read this as "new
as far as I can tell", not as a priority claim.

## Files

| File | Contents |
| --- | --- |
| `Basic.lean` | Relations, `Good`, the odd/even induction, the passage from integers to real numbers. |
| `Rel.lean` | The list of possible relations between 4 integers and between 5 odd integers (generated). |
| `Checker.lean` | The certificate checker and its correctness proof. |
| `CertSyntax.lean` | A compact notation for certificates (only a parser; nothing here needs to be trusted). |
| `Cert74.lean`, `Cert85.lean` | The two case trees with their certificates (generated). |
| `Trees.lean` | Turns the checked certificates into the two finite facts of step 3. |
| `Main.lean` | The lower bounds and the main theorem. |
| `Upper.lean` | The upper bounds and the exact values. |
| `Reduction.lean` | The conditional results: what would be enough for all `n` (the odd statement and the clock statement). |
| `search/` | The Python scripts that found the trees and wrote the generated files, and the search programs of the second attempt. |

## Reproducing the generated files

The scripts need Python 3 and the `z3-solver` package. From this folder:

    python3 search/gen_rel.py .                                   # writes Rel.lean
    python3 search/tree_search.py 7 4 all /tmp/t74.pkl
    python3 search/gen_cert.py 7 4 all 40 /tmp/t74.pkl .          # writes Cert74.lean
    python3 search/tree_search.py 8 5 odd /tmp/t85.pkl
    python3 search/gen_cert.py 8 5 odd 100 /tmp/t85.pkl .         # writes Cert85.lean, a few minutes
    python3 search/verify_examples.py                             # the example sets, by brute force

Checking `Cert85.lean` takes Lean about two minutes and 3 GB of memory.

The searches of the second attempt (evidence only, nothing in Lean depends on them):

    g++ -O2 -o extremal_search search/extremal_search.cpp
    ./extremal_search 14 5 45 1                                   # the one extremal set of 14 odd numbers
    ./extremal_search 15 5 75 1                                   # no set of 15 odd numbers up to 75
    python3 search/distinct_supports.py exhaustive 16             # about two minutes
    python3 search/distinct_supports.py adversarial 4 40          # about 13 minutes
    python3 search/distinct_supports.py adversarial 5 22
    python3 search/distinct_supports.py examples
    g++ -O2 -o cyclic_search search/cyclic_search.cpp
    for b in $(seq 16 128); do ./cyclic_search $b 8 3; done       # clock statement, k = 3
    for b in $(seq 32 128); do ./cyclic_search $b 16 4; done      # clock statement, k = 4
    for b in $(seq 64 83); do ./cyclic_search $b 32 5; done       # clock statement, k = 5, slow
    python3 search/group_examples.py                              # the examples of section 6
