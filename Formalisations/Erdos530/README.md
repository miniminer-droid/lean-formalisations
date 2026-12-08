# Erdős Problem 530: partial results

**The problem is open, and nothing in this folder settles it.** What is here: the exact value of
the function in the problem for the first seventeen cases, and a description of the worst sets in
three of them, computer-checked in Lean 4 with Mathlib (no `sorry`, only Lean's three standard
axioms).

## The problem in plain words

Take a set of numbers and add up two of its members in every possible way. The set is called a
*Sidon set* if all these sums are different. For example `{0, 1, 4, 6}` is a Sidon set, but
`{0, 1, 2, 3}` is not, because `0 + 3 = 1 + 2`. Sidon sets are the same thing as *Golomb rulers*:
rulers whose marks are placed so that no two pairs of marks are the same distance apart.

How large a Sidon set can you always find? There are two natural ways to ask.

* `f(N)`: the size of the largest Sidon set inside the particular set `{1, 2, …, N}`. This is a
  famous and well-studied function ([OEIS A143824](https://oeis.org/A143824)), and it grows like
  `√N`.
* `ℓ(N)`: the size of the Sidon set you are *guaranteed* to find whichever `N` real numbers you
  are handed. Since `{1, …, N}` is one of the sets you might be handed, `ℓ(N) ≤ f(N)`.

> **Erdős Problem 530.** Determine the order of `ℓ(N)`. In particular, is it true that
> `ℓ(N) ~ √N`?

In other words: is the evenly spaced set `{1, …, N}` essentially the worst case? The problem is
[number 530 on erdosproblems.com](https://www.erdosproblems.com/530). It goes back to Riddell
(1969). When this was written (December 2026) the problem page had one comment and no proof
claims. The Lean statement of the problem in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/530.lean`) is the definition used here.

## What is proved here

The first row of this table is proved in Lean. The second row is the known sequence `f(N)`, shown
for comparison.

| `N`    | 1 | 2, 3 | 4, 5, 6 | 7 to 11 | 12 to 17 | 18 to 25 |
|--------|---|------|---------|---------|----------|----------|
| `ℓ(N)` | 1 | 2    | 3       | 4       | 5        | 5 or 6   |
| `f(N)` | 1 | 2    | 3       | 4       | 5        | 6        |

So for every `N` up to 17 the evenly spaced set is a worst case: `ℓ(N) = f(N)`. For example,
**among any 12 real numbers there are always 5 forming a Sidon set**, and among the 17 numbers
`0, 1, …, 16` there are never 6.

For three values of `N` the worst sets are completely described. These are `N = 3, 6, 11`, the
last `N` before the guarantee goes up:

* **Six real numbers contain four forming a Sidon set, unless the six are evenly spaced.**
* **Eleven real numbers contain five forming a Sidon set, unless the eleven are evenly spaced.**
* (Three real numbers form a Sidon set unless they are evenly spaced. This one is easy to see by
  hand.)

"Evenly spaced" means an arithmetic progression `a, a + δ, a + 2δ, …`. So for these `N` the evenly
spaced sets are not just a worst case, they are the only one.

### The Lean statements ([`Main.lean`](Main.lean))

| Lean name | Statement |
| --- | --- |
| `Erdos530.ell` (in [`Defs.lean`](Defs.lean)) | the definition of `ℓ(N)`, the same as in formal-conjectures |
| `Erdos530.le_ell_iff` | the definition in words: for `k ≤ N`, `k ≤ ell N` exactly when every set of `N` real numbers contains a Sidon subset with `k` elements |
| `Erdos530.ell_values` | **`ℓ(N) = 1, 2, 2, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 5, 5, 5` for `N = 1, …, 17`** (also available as `ell_one`, `ell_eq_two`, `ell_eq_three`, `ell_eq_four`, `ell_eq_five`) |
| `Erdos530.ell_bounds_18_25` | `5 ≤ ℓ(N) ≤ 6` for `18 ≤ N ≤ 25` |
| `Erdos530.intervalSidon` | the definition of `f(N)`: the largest size of a Sidon subset of `{0, 1, …, N - 1}` |
| `Erdos530.ell_le_intervalSidon` | `ℓ(N) ≤ f(N)` for every `N` |
| `Erdos530.ell_eq_intervalSidon` | `ℓ(N) = f(N)` for `N ≤ 17` |
| `Erdos530.intervalSidon_eq_six` | `f(N) = 6` for `18 ≤ N ≤ 25` |
| `Erdos530.hasSidon_four_iff` | a set of six real numbers contains a Sidon set of four elements if and only if it is not an arithmetic progression |
| `Erdos530.hasSidon_five_iff` | a set of eleven real numbers contains a Sidon set of five elements if and only if it is not an arithmetic progression |
| `Erdos530.hasSidon_three_iff` | the same for three numbers and Sidon sets of three elements |
| `Erdos530.ell_mono` | `ℓ` never decreases as `N` grows |

The second row of the table above is the published sequence. What Lean proves about it here is
`intervalSidon_eq_six` and the values contained in `ell_values` together with
`ell_eq_intervalSidon`.

The lower bounds are proved for more than real numbers: `exists_sidon_of_validAt` in
[`Lower.lean`](Lower.lean) applies to whole numbers as well, so the table is the same for sets of
whole numbers.

## How the proofs work

Each value needs two things: a bad set showing that the guarantee cannot be larger, and a proof
that the guarantee always holds.

**Bad sets (upper bounds).** The bad sets are `{0, 1, …, N - 1}` for `N = 1, 3, 6, 11, 17, 25`.
One has to know, for instance, that no 6 of the numbers `0, …, 16` form a Sidon set. A small search
program written in Lean, `canExt`, goes through the possibilities, and it is proved to be correct
(`card_lt_of_canExt` in [`Upper.lean`](Upper.lean)). Lean's kernel then runs it. These are the
well-known lengths of the shortest Golomb rulers with 2 to 7 marks.

**Guarantees (lower bounds).** Here one must handle *all* sets of `N` numbers at once, and there
are infinitely many. The method is a case analysis. The smallest interesting example is "among
any 4 numbers `a < b < c < d` there are 3 forming a Sidon set". Three numbers form a Sidon set
unless the middle one is exactly halfway between the other two.

1. Try `a, b, c`. If `b` is not halfway between `a` and `c`, done.
2. Otherwise `b` is exactly halfway between `a` and `c`. Now try `a, b, d`. Here `b` cannot be
   halfway as well, because that would put `d` where `c` is.

That is a case tree with two cases. The same idea proves every entry of the table, with bigger
trees. With four or more chosen numbers there is a second kind of coincidence to rule out besides
"halfway": two different pairs with the same sum, such as `a + d = b + c`.

| statement | cases in the tree |
|-----------|-------------------|
| among any 4 numbers there are 3 forming a Sidon set | 2 |
| among any 7 there are 4 | 17 |
| among any 12 there are 5 | 1,167 |
| 6 numbers contain 4 forming a Sidon set, or are evenly spaced | 21 |
| 11 numbers contain 5 forming a Sidon set, or are evenly spaced | 804 |

At each case the tree names a choice of `k` positions. Every possible coincidence among the chosen
numbers either *cannot* happen given what has been assumed so far, or it gets its own sub-case in
which it is assumed to happen. A case tree is complete when every branch ends in a choice with no
possible coincidence. In the last two rows of the table one branch is allowed to end differently:
with the conclusion that the assumptions made so far force the numbers to be evenly spaced. Since
nothing is assumed about the numbers except their order, the argument works for real numbers, not
only whole numbers.

The trees were found by a search program written in C++
([`search/tree_search.cpp`](search/tree_search.cpp)). **The search program is not trusted.**
Its output is only a proposal, which is checked as follows.

* [`Checker.lean`](Checker.lean) defines a checking program in Lean. For every case it works out
  which configurations of numbers are still possible (as a cone, described by finitely many
  extreme rays) and tests each possible coincidence against it.
* [`Soundness.lean`](Soundness.lean) (with [`Cone.lean`](Cone.lean) and
  [`Packed.lean`](Packed.lean)) proves that the checker is right: if it accepts a tree, then every
  increasing list of `N` real numbers really contains `k` forming a Sidon set, or is evenly spaced
  where that ending is allowed (`validAt_of_checkAt`).
* The files in [`Trees/`](Trees) hold the trees, cut into 35 pieces. Lean's kernel runs the checker
  on each piece (`decide +kernel`, so the compiler is not trusted either), and
  `Trees/Assembly.lean` joins the pieces.
* [`Lower.lean`](Lower.lean) turns "every increasing list of `N` reals" into the statements about
  finite sets (`exists_sidon_of_validAt`, `exists_sidon_or_isAPOfLength`).

Checking everything in this folder takes about a minute on a four-core machine once Mathlib is
built.

The method is the one used for three-term progressions in the folder for Erdős Problem 201 (a
separate pull request in this repository). This folder is self-contained.

## Earlier work, and what seems to be new

* The question goes back to Riddell (J. Riddell, *On sets of numbers containing no `l` terms in
  arithmetic progression*, Nieuw Arch. Wisk. (3), 1969). I have not been able to read that paper.
* **Known before, in general:** `ℓ(N) ≤ f(N) = (1 + o(1)) √N`, since `{1, …, N}` is one of the
  sets; a lower bound of order `N^(1/3)`; the theorem of Komlós, Sulyok and Szemerédi (1975) that
  `ℓ(N)` is at least a constant times `√N`; Abbott's explicit constant (1990),
  `ℓ(N) > 0.0805 √N` for large `N`; and the current record of Bailleul and Riblet (2026,
  [arXiv:2605.03181](https://arxiv.org/abs/2605.03181)), `ℓ(N) ≥ (0.19… + o(1)) √N`. Bailleul and
  Riblet also show that the function is the same for whole numbers, for real numbers and for
  points in space. All of these are statements about large `N`.
* **New as far as I can tell:** the exact values of `ℓ(N)` for `N` up to 17 (beyond the first few,
  which are easy by hand), and the fact that evenly spaced sets are the only worst sets of 6 and of
  11 numbers. I found no source for small values of this function: the papers of Abbott and of
  Bailleul and Riblet contain none, and the community database behind erdosproblems.com marks
  problem 530 as one whose sequence could still be added to the OEIS. This is an honest "could not
  find it", not a guarantee: Riddell's paper, which I could not read, may contain some small
  values.

No claim is made that this is the first formalisation of anything; see the note on novelty in the
top-level README.

## What is not done

* **The problem itself.** The question is about what happens as `N` grows without bound.
  Seventeen exact values say nothing about that. They do agree with the expected answer, in the
  strongest possible way: so far the evenly spaced set is always a worst case.
* **`ℓ(N)` for `18 ≤ N ≤ 25`.** It is 5 or 6. It is 6 exactly if among any 18 real numbers there
  are 6 forming a Sidon set. A case tree for that statement would be far larger than the ones
  above. A rough estimate by random sampling
  ([`search/tree_search_excl.cpp`](search/tree_search_excl.cpp)) puts it at hundreds of millions
  of cases for the method used here, and at a few million for a sharper variant of the method
  which the Lean checker does not support yet. Lean's kernel checks about 20 cases per second, so
  this is out of reach for now.
* **Is the evenly spaced set always a worst case?** That is, is `ℓ(N) = f(N)` for every `N`?
  This would be much stronger than what the problem asks, and I know of no reason to expect it
  for large `N`. For the analogous question about three-term progressions (Problem 201) the
  answer is no already for 5 numbers.

## Computer searches that are evidence only

[`search/window_search.cpp`](search/window_search.cpp) looks for bad sets of whole numbers inside
a window `{0, …, W}`. Nothing in the Lean proofs depends on it, and it says nothing about sets
which do not fit in the window.

| question | window | result |
|----------|--------|--------|
| 18 whole numbers with no 6 forming a Sidon set | `{0, …, 60}` | none exists |
| 26 whole numbers with no 7 forming a Sidon set | `{0, …, 38}` | none exists |
| 17 whole numbers with no 6 forming a Sidon set | `{0, …, 28}` | only `{0, 1, …, 16}` |

The first line suggests that `ℓ(18) = 6`, the second that `ℓ(26) = 7`, and the last that the
evenly spaced sets may again be the only worst sets of 17 numbers. None of this is proved.

## Reproducing the searches

```
cd Formalisations/Erdos530/search
g++ -O2 -o tree_search tree_search.cpp
./tree_search 1 1 0 1 0 trees/d_1_1.txt
./tree_search 2 2 0 1 0 trees/d_2_2.txt
./tree_search 4 3 0 1 0 trees/d_4_3.txt
./tree_search 7 4 0 1 0 trees/d_7_4.txt
./tree_search 12 5 4 8 0 trees/d_12_5.txt       # about 10 seconds
./tree_search 3 3 0 1 0 trees/a_3_3.txt 1
./tree_search 6 4 0 1 0 trees/a_6_4.txt 1
./tree_search 11 5 4 8 0 trees/a_11_5.txt 1     # about 5 seconds
python3 gen_lean.py ../Trees 150 4 1:1:trees/d_1_1.txt 2:2:trees/d_2_2.txt \
  4:3:trees/d_4_3.txt 7:4:trees/d_7_4.txt 12:5:trees/d_12_5.txt \
  3:3:trees/a_3_3.txt:ap 6:4:trees/a_6_4.txt:ap 11:5:trees/a_11_5.txt:ap

g++ -O2 -o window_search window_search.cpp
./window_search 18 6 60      # about 20 seconds
./window_search 26 7 38      # about 18 minutes
./window_search 17 6 28
```

The searches are deterministic, so they reproduce the files in [`search/trees/`](search/trees)
exactly.
