# Erdős Problem 963: partial results

**The problem is open, and this folder does not solve it.** It proves the conjectured inequality
for every `n ≤ 63` and finds the exact answer for every `n ≤ 49`. Everything is checked by Lean
with no `sorry` and only Lean's three standard axioms.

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
* **A general argument.** The halving idea of step 2 can be pushed through for all `n` if one
  only wants to exclude *balanced* relations (the same number of terms on both sides): every set
  of `2^d` integers contains `d + 1` numbers with no balanced relation, because balanced relations
  survive adding a constant to all numbers. (This remark is not formalised.) The obstacle is the
  unbalanced relations, such as `1 + 3 + 5 = 9`, where a few large numbers equal many small ones.
* **A pattern that would settle it.** Write `M(d)` for the largest size of a set of positive
  integers with no `d + 1` independent numbers, and `Odd(d)` for the same with odd integers only.
  Proved here: `M(1), …, M(4) = 1, 3, 6, 13`. From examples and searches: `M(5) ≥ 24`, and `Odd(d)`
  seems to be `M(d − 1) + 1` (it is `2, 4, 7` for `d = 2, 3, 4`, and at least `14` for `d = 5`).
  If `Odd(d) ≤ M(d − 1) + 1` held in general, step 2 would give `M(d) ≤ 2 M(d − 1) + 1` and with
  it the conjecture. I found no proof of this.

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
| `search/` | The Python scripts that found the trees and wrote the generated files. |

## Reproducing the generated files

The scripts need Python 3 and the `z3-solver` package. From this folder:

    python3 search/gen_rel.py .                                   # writes Rel.lean
    python3 search/tree_search.py 7 4 all /tmp/t74.pkl
    python3 search/gen_cert.py 7 4 all 40 /tmp/t74.pkl .          # writes Cert74.lean
    python3 search/tree_search.py 8 5 odd /tmp/t85.pkl
    python3 search/gen_cert.py 8 5 odd 100 /tmp/t85.pkl .         # writes Cert85.lean, a few minutes
    python3 search/verify_examples.py                             # the example sets, by brute force

Checking `Cert85.lean` takes Lean about two minutes and 3 GB of memory.
