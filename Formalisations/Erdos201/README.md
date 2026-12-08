# Erdős Problem 201: partial results

**The problem is open, and nothing in this folder settles it.** What is here: the exact value of
the function in the problem for the first thirteen cases, computer-checked in Lean 4 with Mathlib
(no `sorry`, only Lean's three standard axioms).

## The problem in plain words

Three numbers are *equally spaced* when the middle one lies exactly halfway between the other two,
like 3, 7, 11. Mathematicians call this a three-term arithmetic progression. Call a set of numbers
*progression-free* if no three of its members are equally spaced.

There are two natural ways to ask how large a progression-free set can be.

* `R₃(N)`: the size of the largest progression-free set inside the particular set
  `{1, 2, …, N}`. For example `R₃(9) = 5`, because `{1, 2, 4, 8, 9}` is progression-free and no
  six numbers up to 9 are. This is a famous and well-studied function
  ([OEIS A003002](https://oeis.org/A003002)).
* `G₃(N)`: the number of progression-free elements you are *guaranteed* to find whichever `N`
  whole numbers you are handed. This is **Riddell's function**. Since `{1, …, N}` is one of the
  sets you might be handed, `G₃(N) ≤ R₃(N)`.

> **Erdős Problem 201.** Determine `G_k(N)` (the same with `k` equally spaced numbers instead of
> three). How does it relate to `R_k(N)`? Is it true that `R₃(N) / G₃(N) → 1` as `N` grows?

In other words: is the set `{1, …, N}` essentially the worst case? The problem is
[number 201 on erdosproblems.com](https://www.erdosproblems.com/201). It was first studied by
Riddell in 1969 and appears in several of Erdős's problem papers. When this was written
(December 2026) the problem page had no comments and no proof claims, and there was no Lean
statement of the problem in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures).

## What is proved here

The first row of this table is proved in Lean. The second row is the known sequence `R₃(N)`, shown
for comparison.

| `N`     | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---------|---|---|---|---|---|---|---|---|---|----|----|----|----|----|----|----|
| `G₃(N)` | 1 | 2 | 2 | 3 | **3** | 4 | 4 | 4 | 5 | 5 | **5** | 6 | **6** | 6 or 7 | 6 or 7 | 6 or 7 |
| `R₃(N)` | 1 | 2 | 2 | 3 | 4 | 4 | 4 | 4 | 5 | 5 | 6 | 6 | 7 | 8 | 8 | 8 |

Bold entries are where Riddell's function is strictly smaller than `R₃`. So `{1, …, N}` is *not*
always the worst case: for `N = 5, 11, 13, 14, 15, 16` some other set of `N` numbers is worse.
Here are worst sets for those `N`:

| `N` | a set of `N` numbers | largest progression-free subset |
|-----|----------------------|---------------------------------|
| 5  | `{0, 1, 2, 3, 6}` | 3 |
| 11 | `{0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18}` | 5 |
| 13 | `{0, 2, 3, 4, 5, 6, 7, 8, 9, 10, 14, 16, 18}` | 6 |
| 14 | `{0, 1, 2, …, 12, 15}` | 7 |
| 15 | `{0, 3, 5, 6, 7, …, 16, 18}` | 7 |
| 16 | `{0, 3, 5, 6, 7, …, 16, 18, 21}` | 7 |

For the other `N ≤ 12` the set `{0, 1, …, N - 1}` is already a worst case.

The same table holds when "whole numbers" is replaced by "real numbers" (decimals allowed), which
is how Riddell originally defined the function.

### The Lean statements ([`Main.lean`](Main.lean))

| Lean name | Statement |
| --- | --- |
| `Erdos201.G` | the definition of `G₃(N)`: the smallest value of Mathlib's `addRothNumber A` (the size of the largest progression-free subset of `A`) over all sets `A` of `N` integers |
| `Erdos201.le_G_iff` | the definition in words: `k ≤ G N` exactly when every set of `N` integers contains `k` elements with no three in arithmetic progression |
| `Erdos201.G_values` | **`G₃(N) = 1, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6` for `N = 1, …, 13`** (also available one at a time as `G_one`, …, `G_thirteen`) |
| `Erdos201.G_bounds_14_16` | `6 ≤ G₃(N) ≤ 7` for `N = 14, 15, 16` |
| `Erdos201.G_le_rothNumberNat` | `G₃(N) ≤ R₃(N)` for every `N` |
| `Erdos201.G_eq_rothNumberNat` | `G₃(N) = R₃(N)` for `N = 1, 2, 3, 4, 6, 7, 8, 9, 10, 12` |
| `Erdos201.G_lt_rothNumberNat` | `G₃(N) < R₃(N)` for `N = 5, 11, 13, 14, 15, 16` |
| `Erdos201.G_mono` | `G₃` never decreases as `N` grows |
| `Erdos201.GReal`, `GReal_values`, `GReal_bounds_14_16` | the same definition and the same values for sets of real numbers |
| `Erdos201.GReal_eq_G` | for `N ≤ 13` the real-number version and the integer version agree |
| `Erdos201.maxFree_riddell_5`, `maxFree_riddell_14` | Riddell's own two example sets (see "Earlier work" below), re-checked |

`R₃(N)` is Mathlib's `rothNumberNat N`. The second row of the table above is the published
sequence; what Lean proves about it here is exactly the three comparison theorems.

The hardest single fact is `G₃(12) ≥ 6`: **among any 12 numbers there are always 6 with no three
equally spaced** (`Erdos201.validAt_12_6`, used by `G_twelve`).

## How the proofs work

Each value needs two things: a bad set showing the guarantee cannot be larger, and a proof that the
guarantee always holds.

**Bad sets (upper bounds).** For a set such as `{0, 2, 4, 6, 8, 9, 10, 12, 14, 16, 18}` one has to
know that *every* choice of 6 elements contains three equally spaced ones. A small search program
written in Lean, `maxFree`, goes through the possibilities, and it is proved to be correct
(`addRothNumber_le_maxFree` in [`Upper.lean`](Upper.lean)). Lean's kernel then runs it on each
set.

**Guarantees (lower bounds).** Here one must handle *all* sets of `N` numbers at once, and there
are infinitely many. The method is a case analysis. The smallest interesting example is "among
any 4 numbers `a < b < c < d` there are 3 with no three equally spaced":

1. Try `a, b, d`. If they are not equally spaced, done.
2. Otherwise `b` is exactly halfway between `a` and `d`. Now try `a, b, c`. They cannot be equally
   spaced as well, because that would put `c` where `d` is.

That is a case tree with two cases. The same idea proves every entry of the table, with bigger
trees:

| statement | cases in the tree |
|-----------|-------------------|
| among any 4 numbers there are 3 with no three equally spaced | 2 |
| among any 6 there are 4 | 13 |
| among any 9 there are 5 | 434 |
| among any 12 there are 6 | 6,186 (plus their mirror images) |

At each case the tree names a choice of `k` positions. Every triple among them either *cannot* be
equally spaced given what has been assumed so far, or it gets its own sub-case in which it is
assumed to be equally spaced. A case tree is complete when every branch ends in a choice that
cannot contain equally spaced triples. Since nothing is assumed about the numbers except their
order, the argument works for real numbers, not only whole numbers.

The trees were found by a search program written in C++
([`search/tree_search.cpp`](search/tree_search.cpp)). **The search program is not trusted.**
Its output is only a proposal, which is checked as follows.

* [`Checker.lean`](Checker.lean) defines a checking program in Lean. For every case it works out
  which configurations of numbers are still possible (as a cone, described by finitely many
  extreme rays) and tests each triple against it.
* [`Soundness.lean`](Soundness.lean) (with [`Cone.lean`](Cone.lean) and
  [`Packed.lean`](Packed.lean)) proves that the checker is right: if it accepts a tree, then every
  increasing list of `N` real numbers really contains `k` with no three equally spaced
  (`validAt_of_checkAt`).
* The files in [`Trees/`](Trees) hold the trees, cut into 88 pieces. Lean's kernel runs the checker
  on each piece (`decide +kernel`, so the compiler is not trusted either), and
  `Trees/Assembly.lean` joins the pieces.
* [`Lower.lean`](Lower.lean) turns "every increasing list of `N` reals" into the statement about
  finite sets of integers or reals (`exists_threeAPFree_of_validAt`). It also proves the mirror
  trick: reading the numbers from right to left turns a valid case analysis into another valid
  one, which halves the work for 12 numbers.

Checking everything in this folder takes about two minutes on a four-core machine once
Mathlib is built.

## Earlier work, and what seems to be new

* Riddell introduced the function in 1969 (J. Riddell, *On sets of numbers containing no `l` terms
  in arithmetic progression*, Nieuw Arch. Wisk. (3), 1969, pages 204 to 209). I have not been able
  to read that paper. What follows about it is taken from Erdős's 1973 survey
  ([*Problems and results on combinatorial number theory*](https://static.renyi.hu/~p_erdos/1973-21.pdf))
  and from the problem page.
* **Known before:** `G₃(5) = 3`, shown by the set `{1, 3, 4, 5, 7}`, and `G₃(14) ≤ 7`, found by
  Riddell by computer with the set `{0, 2, 3, 4, 6, 7, 8, 10, 11, 12, 14, 15, 16, 18}`. Erdős
  reports that Riddell "feels" that `G₃(14) = 7`. These are the two examples quoted on the problem
  page. Both sets are re-checked here.
* **Known before, in general:** `G₃(N) ≤ R₃(N)`; Riddell's lower bound of order `√N`; and the
  theorem of Komlós, Sulyok and Szemerédi (1975) that `G_k(N)` is at least a fixed fraction of
  `R_k(N)`.
* **New as far as I can tell:** the exact values for `N = 6` to `13`, in particular
  `G₃(12) = 6`; the further cases `N = 11` and `N = 13` where Riddell's function is smaller than
  `R₃`; and the lower bound `G₃(14) ≥ 6`. I found no source for these, and the community database
  behind erdosproblems.com marks problem 201 as one whose sequence could still be added to the
  OEIS. This is an honest "could not find it", not a guarantee: Riddell's paper, which I could not
  read, may contain some of these small values.

No claim is made that this is the first formalisation of anything; see the note on novelty in the
top-level README.

## What is not done

* **The problem itself.** The question is about what happens as `N` grows without bound. Thirteen
  exact values say nothing about that. In the table the ratio `R₃(N) / G₃(N)` is sometimes 1 and
  sometimes larger, with no visible trend.
* **`G₃(14)`, `G₃(15)`, `G₃(16)`.** Each is 6 or 7. Riddell believed `G₃(14) = 7`, and the search
  program [`search/upper_search.cpp`](search/upper_search.cpp) found no set of 14 whole numbers
  spanning at most 50 whose progression-free subsets all have at most 6 elements (that search is
  not checked in Lean). A proof that the value is 7 would need a case tree for "7 among any 14",
  which is expected to be much larger than the one for 12.
* **Longer progressions** (`k ≥ 4`). The method would apply, but nothing was computed.

## Files

| File | Contents |
| --- | --- |
| [`Main.lean`](Main.lean) | the definitions and the final theorems |
| [`Upper.lean`](Upper.lean) | the verified exhaustive search for bad sets |
| [`Checker.lean`](Checker.lean) | the case-tree checker (plain functions on natural numbers, built to run fast in Lean's kernel) |
| [`TreeSyntax.lean`](TreeSyntax.lean) | reads a tree written as a string of numbers |
| [`Cone.lean`](Cone.lean), [`Packed.lean`](Packed.lean), [`Soundness.lean`](Soundness.lean) | the proof that the checker is correct |
| [`Lower.lean`](Lower.lean) | from case trees to statements about finite sets; the mirror symmetry |
| [`Trees/`](Trees) | the case trees (generated files) and their assembly |
| [`search/`](search) | the search programs, the script that writes `Trees/`, and the raw tree data |

## Regenerating the case trees

The files in `Trees/` are produced from the tree data in `search/trees/`, which in turn comes from
the search program. From this folder:

    g++ -O2 -o tree_search search/tree_search.cpp
    ./tree_search 4 3 0 1 0 search/trees/d_4_3.txt
    ./tree_search 6 4 0 1 0 search/trees/d_6_4.txt
    ./tree_search 9 5 0 1 0 search/trees/d_9_5.txt
    ./tree_search 12 6 1 1 1 search/trees/d_12_6.txt
    python3 search/gen_lean.py Trees 150 4 1:1:search/trees/d_1_1.txt 2:2:search/trees/d_2_2.txt \
        4:3:search/trees/d_4_3.txt 6:4:search/trees/d_6_4.txt 9:5:search/trees/d_9_5.txt \
        12:6:search/trees/d_12_6.txt

(The trees for 1 and 2 numbers are made the same way with `1 1` and `2 2`.) The search is
deterministic, so this reproduces the files exactly.
