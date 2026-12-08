# Erdős Problem 885 (open problem, partial results)

**The problem is open and is not solved here.** This folder is an honest record of an attempt on
its first open case, with what was found on the way.

## The problem

Write a whole number `N` as a product `a · b` in every possible way and note the differences
`|a - b|`. For `N = 12` the products are `1 · 12`, `2 · 6`, `3 · 4`, so the *factor differences*
of 12 are 11, 4 and 1. Two numbers can share factor differences: 12 and 42 share 1 and 11
(`42 = 6 · 7 = 3 · 14`).

Erdős and Rosenfeld asked (1997): for every `k`, are there `k` whole numbers that share at
least `k` factor differences? See [erdosproblems.com/885](https://www.erdosproblems.com/885).

* `k = 2`: Erdős and Rosenfeld (1997). `k = 3`: Jiménez-Urroz (1999). `k = 4`: Bremner (2019).
* **`k = 5` is open**, as far as we could find (sources read in December 2026: the
  formal-conjectures statement, two arXiv papers from November 2026, and the Jig problem page;
  we could not read erdosproblems.com itself from our environment).

Below, "`m` by `r`" means: `m` numbers sharing `r` factor differences. The problem asks for
`5` by `5`.

## The reformulation (proved in Lean)

`d` is a factor difference of `N` exactly when `4N + d²` is a perfect square
(`N = a · b` gives `4N + (a - b)² = (a + b)²`). So "`m` by `r`" is a table with the numbers down
the side, the differences across the top, and **every entry `4N + d²` a perfect square**.

### The same problem under another name

Such a table says: here are two sets of whole numbers, `A` (the `r` squares `d²`) and `B` (zero
and the `m` numbers `4N`), such that **every sum `a + b` is a perfect square**. Conversely, any
two sets with all sums square give such a table. So

> `m` numbers sharing `r` factor differences exist if and only if there are a set of `r`
> numbers and a set of `m + 1` numbers with all sums square.

Finding such pairs of sets is a question in its own right, with recent papers by Choudhry and
Levinstein (listed at the end; Levinstein points to problem D14 of Guy's *Unsolved Problems in
Number Theory*). Those two papers do not mention Erdős's problem (we could not read Bremner's
paper to see whether it mentions theirs), and the dictionary is useful in both directions:

* Choudhry (2025) asks for a set of five and a set of four with all 20 sums square. In the
  other language that is the case `k = 4` of this problem, which Bremner settled in 2019.
* Choudhry's second question, two sets of five with all 25 sums square, is exactly "4 by 5":
  four numbers sharing five factor differences. It is open, and the case `k = 5` needs it first.
* Levinstein's set of six and set of four (2026) is "3 by 6", one step beyond the case `k = 4`.
* The open case `k = 5` asks for a set of five and a set of six with all 30 sums square.

### A symmetry

The two sets can be swapped, and this gives a symmetry of the problem that we have not seen
stated for it:

> `m` by `r` exists if and only if `(r - 1)` by `(m + 1)` exists.

So the open case `5` by `5` is the same question as `4` by `6`, and "4 by 5" is its own mirror
image.

## What is proved in Lean

No `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

| Lean name | Statement |
| --- | --- |
| `Erdos885.mem_factorDifferenceSet_iff` | `d` is a factor difference of `n` if and only if `4n + d²` is a perfect square |
| `Erdos885.hasCommon_iff_squares` | "`m` by `r`" is equivalent to: `m` numbers `N` and `r` numbers `d` with every `4N + d²` a perfect square |
| `Erdos885.hasCommon_iff_squareSumsets` | "`m` by `r`" exists if and only if there are a set of `r` numbers and a set of `m + 1` numbers with every sum a perfect square (`m ≥ 1`) |
| `Erdos885.hasCommon_iff_dual` | "`m` by `r`" exists if and only if "`(r - 1)` by `(m + 1)`" exists (`m ≥ 1`, `r ≥ 2`) |
| `Erdos885.erdos885For_iff_dual`, `Erdos885.erdos885For_five_iff` | the case `k` of the problem is equivalent to "`(k - 1)` by `(k + 1)`"; the open case `k = 5` is equivalent to a set of five and a set of six numbers with all 30 sums square |
| `Erdos885.squareSumsets_five_five_iff` | "two sets of five numbers with all 25 sums square" is equivalent to "4 by 5" |
| `Erdos885.HasCommon.mono` | fewer numbers, or fewer differences, is easier |
| `Erdos885.squareSumsets_five_five_of_erdos885For_five` | a solution of the case `k = 5` would contain two sets of five numbers with all 25 sums square, so "4 by 5" has to come first |
| `Erdos885.hasCommon_three_six` | **3 by 6**: the numbers 4148640, 34418880, 300736800 share the six factor differences 2988, 4356, 5787, 11164, 17046, 23948 |
| `Erdos885.hasCommon_five_four` | **5 by 4**: the numbers 10046592, 24561225, 115706752, 281637972, 564578560 share the four factor differences 5976, 10104, 24216, 69624 |
| `Erdos885.erdos885For_four`, `Erdos885.erdos885For_three` | the known cases `k = 4` and `k = 3`, as consequences |
| `Erdos885.table1` … `Erdos885.table29` | 29 explicit "3 by 6" examples: in each, three numbers share six factor differences (the tables of the searches below) |

`Erdos885.factorDifferenceSet` and `Erdos885.Erdos885For` are word for word the definition and
the statement used in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(`FormalConjectures/ErdosProblems/885.lean`), where the full problem is `∀ k ≥ 1, Erdos885For k`.

**Whose results these are.** The "3 by 6" and "5 by 4" statements come from one table of squares
found by Salem Levinstein (Zenodo, 27 November 2026,
[doi:10.5281/zenodo.24581044](https://doi.org/10.5281/zenodo.24581044)): six squares and four
numbers whose 24 sums are all squares. That note is about sums of squares and does not mention
this problem; reading the table as factor differences is our (small) contribution, and it gives
one more factor difference, or one more number, than the known case `k = 4` has. Our searches
below find the same table independently, and 28 more like it.

## The computer search (not checked in Lean)

Scale a table so that it reads: rows `X₁ < X₂ < …`, columns `0 < b₁ < b₂ < …`, with every
`Xᵢ² + bⱼ` a perfect square. Then the numbers `bⱼ` share the factor differences `2 Xᵢ`
(`Erdos885.two_mul_mem_factorDifferenceSet`). In this picture

* `r` rows and `m` columns is "`m` by `r`";
* the known case `k = 4` is 5 rows and 3 columns (the same as 4 rows and 4 columns, by the symmetry);
* Levinstein's table is 6 rows and 3 columns;
* the problem itself (`k = 5`) needs 5 rows and 5 columns, or equally 6 rows and 4 columns;
* **before that it needs 5 rows and 4 columns ("4 by 5"), which is not known either.**

[`search/grid_search.c`](search/grid_search.c) is exhaustive in this sense: for a bound `Xmax`
it finds **every** table with at least 5 rows and 3 columns in which **three of the rows are at
most `Xmax`** and the columns are below `9 · 10^18`. The other rows may be of any size. This
works because two rows determine all their possible columns (they come from the factorisations
of `X₂² - X₁²`), and three columns determine all their possible rows (from the factorisations
of one column). Tables that differ only by a common factor are counted once.

The program can also limit the smallest row. The third and largest run did that, to reach
further in the part of the range where tables are most frequent: it finds every such table
(columns below `9 · 10^18`, as before) whose **smallest row is at most 100,000 and which has two
more rows up to 1,000,000**.

| range searched | tables with exactly 5 rows (and 3 columns) | with exactly 6 rows (and 3 columns) | with 4 columns | with 7 rows |
| --- | --- | --- | --- | --- |
| three rows up to 100,000 | 850 | 6 | none | none |
| three rows up to 300,000 | 2,386 | 19 | none | none |
| smallest row up to 100,000 and two more rows up to 1,000,000 | 4,463 | 28 | none | none |
| the last two ranges together | 4,546 | 29 | none | none |

(For the bound 100,000 the limit on the columns is automatically satisfied. A table is counted
with all the rows that fit its three columns, so the five-row tables inside a six-row table
are not counted again.)

So, in the ranges searched, **there is no "4 by 5" and therefore no solution of the case `k = 5`.**
That is a statement about a finite range, established by a program, not a proof of anything
about the problem. The third run was made in the hope of finding a "4 by 5"; by the rough count
below its chance of success was between one in ten and one in five, and it did not find one.

The six-row tables found (`X` are the rows, `b` the columns; each one gives "3 by 6" and
"5 by 4" again):

| # | rows `X` | columns `b` |
| --- | --- | --- |
| 1 | 2988, 4356, 5787, 11164, 17046, 23948 | 16594560, 137675520, 1202947200 |
| 2 | 6720, 15855, 26880, 45440, 69510, 129290 | 1396410624, 4138344000, 19532448000 |
| 3 | 14280, 26760, 31640, 67368, 100065, 136920 | 1524978000, 4471358976, 126048384000 |
| 4 | 6587, 22715, 56645, 133595, 199205, 272915 | 670142375, 9814718375, 35568830375 |
| 5 | 3264, 68736, 122739, 135264, 223840, 493239 | 1992803904, 29559587904, 91834709904 |
| 6 | 6765, 58355, 168685, 225555, 233547, 494835 | 3836023191, 6379860375, 295716180375 |
| 7 | 47898, 60390, 113498, 197190, 381402, 508410 | 3642792300, 18579385125, 36981093996 |
| 8 | 14616, 39384, 89784, 228375, 391384, 611784 | 5127058944, 15920452944, 137145556944 |
| 9 | 78579, 130308, 179940, 212790, 326790, 625410 | 12709872000, 371532688000, 718998508800 |
| 10 | 63360, 107205, 243180, 296604, 448896, 658560 | 5772259584, 51606016000, 390530294784 |
| 11 | 35468, 91360, 119160, 176040, 450740, 794592 | 1178134425, 58506624000, 581723136000 |
| 12 | 151326, 189630, 273870, 299670, 474453, 817530 | 15193332000, 177290467200, 476138135200 |
| 13 | 86240, 116585, 283338, 436590, 548640, 949536 | 11430432000, 63616896000, 341749108800 |
| 14 | 15400, 231000, 299145, 548520, 835395, 951384 | 153536619600, 264329049600, 873314769600 |
| 15 | 1899, 17613, 59373, 69837, 80109, 1279251 | 1773522135, 19844695255, 223729177815 |
| 16 | 26112, 160480, 261120, 294240, 606135, 1966560 | 51521273856, 164063232000, 664175754000 |
| 17 | 20152, 132209, 279224, 425656, 638792, 2412487 | 16464789440, 245403604160, 660836093120 |
| 18 | 87780, 156180, 239880, 263508, 1088472, 2955480 | 31237747200, 152482726825, 519632064000 |
| 19 | 13937, 24864, 139678, 588192, 938631, 4161696 | 15385043520, 34975886400, 1733301884160 |
| 20 | 11160, 375720, 473401, 659835, 928440, 1752120 | 226958201424, 1763565696000, 5544770112000 |
| 21 | 74640, 193200, 414925, 459760, 865200, 2092944 | 59270400000, 278189637264, 7576962120000 |
| 22 | 41400, 242480, 579600, 1202040, 1506600, 2123100 | 123442790625, 863141400576, 1874638080000 |
| 23 | 3128, 270453, 351645, 494872, 819672, 2893128 | 74530136016, 1081007894016, 5256096680016 |
| 24 | 20235, 112011, 303411, 549195, 600115, 3782539 | 12651606000, 117962323479, 1131797203479 |
| 25 | 68145, 218505, 813330, 1108030, 3899742, 4026582 | 511318332000, 16078784731200, 73105807975200 |
| 26 | 88212, 324240, 335860, 1248240, 2078916, 4468940 | 245693635425, 1309635936000, 29908611532800 |
| 27 | 39564, 374976, 600768, 1214208, 1800356, 7912107 | 43207557120, 54700427520, 2492042031360 |
| 28 | 46800, 155376, 788560, 1496560, 1971450, 11439935 | 79130548224, 524014920000, 19323329126400 |
| 29 | 32067, 661500, 870660, 4550875, 27703620, 41773500 | 651727440000, 141539174910000, 1010153801790000 |

Tables 1 to 19 come from the run with three rows up to 300,000. The third run found 18 of them
again (table 12 lies outside its range) and the ten new tables 20 to 29.

The first is Levinstein's. We could not find the others in the literature we could read, but we
have no way of being sure they are new.

**None of these tables can be enlarged.** For a given table the possible further columns come
from the factorisations of `X₂² - X₁²` and the possible further rows from the factorisations of
`b₁`, so both lists are finite; [`search/maximal_check.py`](search/maximal_check.py) computes
them exactly and finds them empty for every six-row table above. So none of these tables is
part of a solution of the case `k = 5`.

The full list of tables is in [`search/results/`](search/results).

**Checks on the program.** On a small range it agrees with an independent, slow enumeration.
It reproduces the published examples and the counts in Levinstein's note: exactly five tables
with all rows up to 10,000, and exactly one six-row table with all rows up to 40,000. The
first two long runs were made with two versions of the program, and the tables of the larger
of them that have three rows up to 100,000 are exactly the 856 tables of the smaller. The
third run overlaps the second: 2,321 tables have their smallest row up to 100,000 and three
rows up to 300,000, and the two runs found exactly the same 2,321. The 60 jobs of the third run
cover the whole range of the smallest row without a gap, and all of them finished.

### The special case with a zero difference

A number has the factor difference 0 exactly when it is a perfect square, and the known example
for `k = 3` uses it. In the search this is the row `X = 0`, and then everything is a statement
about right-angled triangles: two sets of numbers `P` and `Q` with every `p² + q²` a perfect
square. Three by three exists. Four by three (which the case `k = 4` with a zero difference
would need) does **not** exist with two of the four numbers up to 1,000,000.

## Why this does not settle the problem, and what we think is true

* **Near misses.** A table with 5 rows and 3 columns is a solution of the known case `k = 4`,
  and the searches found 4,546 of them. In 225 cases (135 in the run up to 300,000, 222 in the
  third run, most of them in both) such a table has a fourth column that works for four of its
  five rows: 24 of the 25 numbers are squares and one is not. These near misses are listed in
  [`search/results/`](search/results). In no case does the fourth column work for all five
  rows.
* **Is that surprising?** The same count can be made for six-row tables. In all the tables
  found there are 16,139 cases of a five-row table with an extra row that fits two of its three
  columns but not the third, and the 29 six-row tables correspond to 522 cases in which it
  fitted the third as well: the last entry was a square about 3 times in 100. One level further
  down (three rows up to 10,000 and four columns, plus a row that fits three of the columns)
  the last entry was a square 5.5 times in 100. If the last entry of a "4 by 5" near miss were
  a square about as often, say 3 to 5 times in 100, we should have expected only about 0.3 to
  0.6 "4 by 5" tables in everything searched so far (one such table accounts for 20 to 25
  successes in this way of counting). So finding none is still not surprising, and a "4 by 5"
  may well exist beyond the ranges searched. The count also shows how slowly the chances grow:
  the third run took more than two and a half times the computing of the second and added 90
  near misses to its 135, so a search with an even chance of success would probably have to be
  several times larger again. This is a rough count, not a theorem.
* The problem itself needs more than that: a sixth row and a fourth column in the same table.
  By the same kind of count this is far rarer, and we do not expect a search of this kind to
  reach it.
* Almost all the tables found have extra structure. With a column of zeros added, take any
  three columns `x₁, x₂, x₃`: each row gives a point `t = X²` with rational coordinates on the
  curve `y² = (t + x₁)(t + x₂)(t + x₃)` (an elliptic curve), and in 91% of the 5-row
  tables some three rows give three points on one straight line. The tables look like
  coincidences among small points of such curves, not like members of one family.
* The common factor differences of three fixed numbers are points with rational coordinates on
  a curve of genus 5. If the Bombieri–Lang conjecture is true, such a curve has at most `B`
  rational points for one absolute constant `B` (Caporaso, Harris and Mazur), so no three
  numbers would share more than `B` factor differences, and the answer to the problem would be
  **no** for every `k > B`. This is a standard kind of argument; we have not checked whether it
  has been written down for this problem, and it says nothing about `k = 5`.

## Files

| File | Contents |
| --- | --- |
| [`Basic.lean`](Basic.lean) | definition, the reformulation, `HasCommon` |
| [`Sumsets.lean`](Sumsets.lean) | the dictionary between this problem and "two sets with all sums square" |
| [`Duality.lean`](Duality.lean) | the symmetry "`m` by `r`" ⟷ "`(r - 1)` by `(m + 1)`" |
| [`Grids.lean`](Grids.lean) | the explicit "3 by 6" and "5 by 4" examples, and the known cases 3 and 4 |
| [`Tables.lean`](Tables.lean) | the six-row tables of the search, each checked entry by entry (generated file) |
| [`search/grid_search.c`](search/grid_search.c) | the exhaustive search |
| [`search/chunk.py`](search/chunk.py), [`search/run.env`](search/run.env) | how the search range is split into jobs |
| [`search/make_outputs.py`](search/make_outputs.py) | turns the raw output into the list of tables and `Tables.lean` |
| [`search/maximal_check.py`](search/maximal_check.py) | exact check that a table cannot be enlarged |
| [`search/near_misses.py`](search/near_misses.py) | counts and lists the tables with exactly one entry that is not a square |
| [`search/results/`](search/results) | the tables found, and the near misses |

To repeat a search on one machine (about 20 seconds for this bound on four cores):

```
gcc -O2 -fopenmp -o grid_search search/grid_search.c -lm
./grid_search 0 10000 10000
```

The three arguments are the range of the smallest row and the bound for three rows, so the
third run is `./grid_search 0 100000 1000000`, split into 60 pieces by `search/chunk.py`.

The long runs were done on GitHub, by the workflow `.github/workflows/erdos885-search.yml` on
the branches `erdos-885-search` (40 jobs on four-core machines, about 16 hours of computing in
all for the bound 300,000) and `erdos-885-search-2` (60 jobs, about 42 hours of computing in
all for the third run).

## Earlier work this builds on

* P. Erdős and M. Rosenfeld, *The factor-difference set of integers*, Acta Arith. 79 (1997).
* J. Jiménez-Urroz, *A note on a conjecture of Erdős and Rosenfeld*, J. Number Theory 78 (1999).
* A. Bremner, *On a problem of Erdős related to common factor differences*, Int. J. Number
  Theory (2019). We could not read this paper (paywall); we rebuilt its published example.
* A. Choudhry, *Two sets of integers such that all elements of the sumset of the two sets are
  perfect squares*, INTEGERS 26 (2026), #A66, [arXiv:2508.07806](https://arxiv.org/abs/2508.07806):
  families of pairs of sets of sizes (3, 3), (5, 3) and (4, 4), and the two questions quoted
  above. (In that notation the set `B` includes the zero, so our table with 5 rows and 3 columns
  is a pair of sizes (5, 4).)
* S. Levinstein, *Explicit (5, 4) and (6, 4) Integer Sumsets of Perfect Squares*, Zenodo,
  27 November 2026, [doi:10.5281/zenodo.24581044](https://doi.org/10.5281/zenodo.24581044):
  the first table with six rows (found by a search with all rows up to 40,000; the note says
  its examples were checked in Lean 4).
* The Lean statement of the problem: google-deepmind/formal-conjectures.

Nothing here has been sent to the Erdős problems site, to formal-conjectures, or to any of
these authors.
