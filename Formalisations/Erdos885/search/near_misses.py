#!/usr/bin/env python3
"""Near misses: tables in which every entry but one is a perfect square.

A table is: rows X_1 < X_2 < ... and columns b_1 < b_2 < ... with every X_i^2 + b_j a perfect
square.  This script reads a list of tables (search/results/tables_*.txt) and counts, exactly:

 (a) for every five-row table, the extra rows that fit two of its three columns but not the
     third (a six-row table with one bad entry);
 (b) for every five-row table, the extra columns that fit four of its five rows but not the
     fifth (a table with five rows and four columns, "4 by 5", with one bad entry).

Both lists are finite: the rows that fit a column b come from the factorisations of b, and the
columns that fit two rows come from the factorisations of the difference of their squares.

With a second argument it also writes the near misses of kind (b) to that file.

usage: near_misses.py tables_file [output_file]
       near_misses.py --calibrate raw_output_of_grid_search_with_arguments_4_3
"""
import itertools
import re
import sys
from math import isqrt


def is_sq(n):
    return n >= 0 and isqrt(n) ** 2 == n


_cache = {}


def factor(n):
    if n in _cache:
        return _cache[n]
    m, f, p = n, {}, 2
    while p * p <= m:
        while m % p == 0:
            f[p] = f.get(p, 0) + 1
            m //= p
        p += 1 if p == 2 else 2
    if m > 1:
        f[m] = f.get(m, 0) + 1
    _cache[n] = f
    return f


def divisors_of_product(u, v):
    f = dict(factor(u))
    for p, e in factor(v).items():
        f[p] = f.get(p, 0) + e
    ds = [1]
    for p, e in f.items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def rows_for_column(b, x0):
    """All X >= 0 with X^2 + b a square, given one such row x0 (so b = (Y - x0)(Y + x0))."""
    y = isqrt(x0 * x0 + b)
    out = set()
    for g in divisors_of_product(y - x0, y + x0):
        u = b // g
        if g <= u and (u - g) % 2 == 0:
            out.add((u - g) // 2)
    return out


def cols_for_rows(xa, xb):
    """All b != 0 with b + xa^2 and b + xb^2 squares (xa < xb)."""
    n = xb * xb - xa * xa
    out = set()
    for g in divisors_of_product(xb - xa, xb + xa):
        u = n // g
        if g < u and (u - g) % 2 == 0:
            y = (u - g) // 2
            out.add(y * y - xa * xa)
    out.discard(0)
    return out


def near_misses(tables_file, out_file=None):
    tabs = []
    for line in open(tables_file):
        m = re.match(r'(\d+) rows, (\d+) columns: X = ([\d ]+) \| b = ([\d ]+)', line)
        if m:
            tabs.append((sorted(map(int, m.group(3).split())), sorted(map(int, m.group(4).split()))))
    five = [(X, b) for X, b in tabs if len(X) == 5 and len(b) == 3]
    six = [(X, b) for X, b in tabs if len(X) == 6 and len(b) == 3]
    rows_miss = 0
    cols_miss = []
    for X, b in five:
        R = {c: rows_for_column(c, X[0]) for c in b}
        for c1, c2 in itertools.combinations(b, 2):
            c3 = [c for c in b if c not in (c1, c2)][0]
            for x in (R[c1] & R[c2]) - set(X):
                assert not is_sq(x * x + c3)      # otherwise the table would have six rows
                rows_miss += 1
        for rows4 in itertools.combinations(X, 4):
            x5 = [x for x in X if x not in rows4][0]
            for c in cols_for_rows(rows4[0], rows4[1]):
                if c in b or not (is_sq(rows4[2] ** 2 + c) and is_sq(rows4[3] ** 2 + c)):
                    continue
                assert not is_sq(x5 * x5 + c)     # otherwise the table would have four columns
                if x5 * x5 + c > 0:               # (a negative entry can never be repaired)
                    cols_miss.append((X, b, c, x5))
    print(f"five-row tables: {len(five)}, six-row tables: {len(six)}")
    print(f"(a) six-row tables with one bad entry: {rows_miss}")
    print(f"    six-row tables: {len(six)}; each can be reached in 18 ways, so the last entry was a")
    print(f"    square in {18 * len(six)} of {18 * len(six) + rows_miss} cases"
          f" ({100 * 18 * len(six) / max(1, 18 * len(six) + rows_miss):.1f}%)")
    print(f"(b) tables with five rows and four columns with one bad entry: {len(cols_miss)}")
    if out_file:
        with open(out_file, "w") as f:
            f.write("# Near misses for \"4 by 5\": five rows X and four columns (b and c) with 24 of the 25\n")
            f.write("# numbers X^2 + column perfect squares.  The only exception is: (bad row)^2 + c.\n")
            f.write("# A negative c is allowed: adding -c to everything gives a table of the usual kind.\n")
            for X, b, c, x5 in sorted(cols_miss, key=lambda t: (t[0][-1], t[0], t[2])):
                f.write(f"X = {' '.join(map(str, X))} | b = {' '.join(map(str, b))} | c = {c} | bad row {x5}\n")


def calibrate(raw_file):
    """The same count one level down: three rows and four columns, plus a row that fits three of
    the four columns; how often does it fit the fourth?  Input: output of
    `grid_search 0 Xmax Xmax 4 3` (every set of four columns with at least three rows)."""
    seeds, full = set(), set()
    for line in open(raw_file):
        m = re.match(r'EXT nb=(\d+) nx=(\d+) X: ([\d ]+) \| b: ([\d ]+)', line)
        if not m or int(m.group(1)) != 4:
            continue
        X = tuple(sorted(map(int, m.group(3).split())))
        b = tuple(sorted(map(int, m.group(4).split())))
        (seeds if len(X) == 3 else full).add((X, b))
    miss = 0
    for X, b in seeds:
        R = {c: rows_for_column(c, X[0]) for c in b}
        for trip in itertools.combinations(b, 3):
            miss += len((R[trip[0]] & R[trip[1]] & R[trip[2]]) - set(X))
    hits = sum(16 for X, b in full if len(X) == 4)   # 4 choices of three rows, 4 of three columns
    print(f"tables with three rows and four columns: {len(seeds)}; with four rows and four columns:"
          f" {sum(len(X) == 4 for X, b in full)}; larger: {sum(len(X) > 4 for X, b in full)}")
    print(f"an extra row fitting three of the four columns also fitted the fourth in {hits} of"
          f" {hits + miss} cases ({100 * hits / max(1, hits + miss):.1f}%)")


if __name__ == "__main__":
    if sys.argv[1] == "--calibrate":
        calibrate(sys.argv[2])
    else:
        near_misses(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else None)
