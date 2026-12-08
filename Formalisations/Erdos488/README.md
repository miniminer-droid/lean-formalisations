# Erdős Problem 488: partial results

**The problem is open, and this folder does not solve it.** It contains new partial results,
all checked by Lean with no `sorry`, plus a record of what was tried.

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

Everything below is in [`Basic.lean`](Basic.lean). `cnt A x` is `f(x)`.

| Lean name | What it says |
| --- | --- |
| `Erdos488.erdos_iff_sharp` | The conjecture (for all `A`) is **equivalent** to the cleaner statement `f(m) · (n + 1) ≤ 2 · m · f(n)` (for all `A`). The left side is exactly the official `formal-conjectures` statement. |
| `Erdos488.sharp_singleton_eq` | That cleaner inequality is an **equality** for `A = {a}`, `n = 2a − 1`, `m = 2a`, so it cannot be improved. |
| `Erdos488.erdos_488_of_lt_four_mul` | **The conjecture is true whenever `n < 4 · min A`** (stated in exactly the official form, with that one extra hypothesis). |
| `Erdos488.erdos_488_of_lcm` | The conjecture is true whenever no two elements of `A` have a common multiple in `[1, n]`. |
| `Erdos488.sharp_of_sharp_filter` | **Reduction:** to prove the inequality for `(A, n, m)` you may delete every element `a` of `A` with `n < 4a`. So only the elements `a ≤ n/4` matter. |
| `Erdos488.sharp_of_sharp_sdiff` | A more general reduction: you may also delete every `a` for which more than half of its multiples up to `n` are multiples of no other element of `A`. |
| `Erdos488.Sharp.insert`, `Erdos488.priv_ineq` | The "peeling lemma" behind both reductions. |

All of these depend only on Lean's three standard axioms.

**How strong is this?** Modest. The case `n < 4 · min A` is a genuine but narrow slice of the
problem, and the reduction does not make the remaining case easy. The equivalence with the
`(n + 1)` form is, I think, the most useful piece: it replaces a strict inequality with a clean
one that has exact equality cases, which is what an induction needs.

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

## Computer experiments

Programs are in [`explore/`](explore). They are evidence, not proof.

* `search1.c`: every set `A ⊆ [1, 24]` with no element dividing another (59,264 sets), every
  `n` from `max A` to `12 · max A`, every `m ≤ 2048`. No counterexample. The ratio
  `f(m)(n + 1) / (2 m f(n))` reaches 1 only for one-element sets. With `q = ⌊n / max A⌋`, the
  largest ratios found were 3/4 (`q = 2`), 2/3 (`q = 3`), 5/8 (`q = 4`), and then
  `A = {q, q + 1}`, `n = q² + 2q − 1`, `m = q(2q + 1)` for `q = 5, ..., 11` (0.6045, 0.5897, ...).
* In the same search, in every case at least one element of `A` could be peeled (0 exceptions).
* `window.c`: the window conjecture below, for all such sets inside `[2, 22]` with
  `lcm(A) ≤ 100000`, `n` up to `6 · max A`, every window position: 978,549 cases, 0 failures.
* `rand1.c`, `search2.c`, `search3.c`, `check_peel.py`: random tests on larger sets and checks
  of individual lemmas.

## Three stronger conjectures the experiments suggest

Each would imply Erdős's conjecture, or most of it. None is proved; none failed any test.

1. **A peelable element always exists.** For every `A` and `m > n ≥ max A` some `a ∈ A`
   satisfies `P_a(m)(n + 1) ≤ 2 m P_a(n)`, where `P_a` counts multiples of `a` that are
   multiples of no other element. This gives the conjecture by induction on `|A|`.
2. **The "exactly one" version.** Let `U(x)` count the numbers up to `x` that are multiples of
   exactly one element of `A`. Then `U(m)(n + 1) ≤ 2 m U(n)`. This implies conjecture 1.
3. **The window conjecture.** For `n ≥ max A`, *every* run of `n + 1` consecutive integers
   contains at most `2 f(n)` marked numbers. This gives the sharp form whenever `n + 1` divides
   `m`, the limiting statement "density of `B` is at most `2 f(n)/(n + 1)`", and Erdős's
   inequality with 3 in place of 2 for all `m`.

## What was tried and did not work

These are hand arguments and are not machine-checked.

* Peeling in a fixed order. "Smallest first" and "largest first" fail on small examples found
  by the search. "The element with most private multiples first" passed every computer test,
  but a hand estimate shows it fails when `A` is all primes up to 1000 and `m` is very large.
* Sending each marked number to its largest marked proper divisor, or splitting credit equally
  among the elements dividing it. Neither gives the constant 2.
* Inclusion–exclusion and Bonferroni bounds: too lossy when `A` is large.
* Induction on a prime dividing some elements, `f_A(x) = f_{A₀}(x) − f_{A₀}(x/p) + f_{A'}(x/p)`:
  needs a "relative" inequality that is false.
* Proving the window conjecture for arbitrary shifts of each residue class. That generalisation
  is false (take `g · {primes ≤ 1000}` with distinct shifts mod `g`), so a proof has to use the
  fact that all classes pass through 0.

## What others have done

The problem has a discussion thread on erdosproblems.com with about 31 posts. I could not open
the site directly and read the thread only through a stored summary, so this account is
incomplete. According to that summary, people there have proved the conjecture when `2 ∈ A`,
for the three-element family `A = {2u, 3v, uv}`, and for some further special families (partly
checked in Lean), have tested tens of thousands of sets by computer without finding a
counterexample, and regard even weakened versions of the problem as hard. The community
database at [teorth/erdosproblems](https://github.com/teorth/erdosproblems) lists the problem as
open ("falsifiable"), last updated 29 March 2026.

## Caveats

* I did not see the `(n + 1)` form, the case `n < 4 · min A` or the reduction in what I could
  read of that thread or on the problem page, but I have not done a thorough literature
  search. They may be known. Please read "new" as "not found by me".
* Lean guarantees the proofs. A human should still check that the *statements* say what is
  claimed above; `Erdos488Statement` in `Basic.lean` is a copy of the official statement.
* Nothing here has been posted to erdosproblems.com, Mathlib, or arXiv.

## Reproducing

    lake build Formalisations.Erdos488.Basic

    cd Formalisations/Erdos488/explore
    gcc -O2 -o search1 search1.c && ./search1 24 2048 12
    gcc -O2 -o window window.c && ./window 22
