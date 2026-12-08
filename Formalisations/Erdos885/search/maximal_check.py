#!/usr/bin/env python3
"""For each table with at least six rows (or four columns) in a results file, compute ALL rows and
ALL columns that could be added to it, exactly (the lists are finite), and report them.

A table is: rows X_1 < X_2 < ... (whole numbers) and columns b_1 < b_2 < ... (non-zero whole
numbers) with every X_i^2 + b_j a perfect square.

* A further column b needs b + X_1^2 = Y_1^2 and b + X_2^2 = Y_2^2, so
  (Y_2 - Y_1)(Y_2 + Y_1) = X_2^2 - X_1^2: one candidate for each way of writing X_2^2 - X_1^2 as
  a product of two numbers of the same parity.  Negative b are included.
* A further row X needs X^2 + b_1 = Y^2, so (Y - X)(Y + X) = b_1: one candidate for each way of
  writing b_1 as a product of two numbers of the same parity.

usage: maximal_check.py tables_three_rows_up_to_N.txt
"""
import re
import sys
from math import isqrt


def is_square(n):
    return n >= 0 and isqrt(n) ** 2 == n


def factor(n):
    f = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return ds


def extra_columns(X, b):
    n = X[1] ** 2 - X[0] ** 2
    out = set()
    for g in divisors(n):
        u = n // g
        if g < u and (u - g) % 2 == 0:
            y1 = (u - g) // 2
            c = y1 * y1 - X[0] ** 2
            if c != 0 and c not in b and all(is_square(x * x + c) for x in X):
                out.add(c)
    return sorted(out)


def extra_rows(X, b):
    n = min(b)
    out = set()
    for g in divisors(n):
        u = n // g
        if g <= u and (u - g) % 2 == 0:
            x = (u - g) // 2
            if x not in X and all(is_square(x * x + c) for c in b):
                out.add(x)
    return sorted(out)


count = 0
for line in open(sys.argv[1]):
    m = re.match(r'(\d+) rows, (\d+) columns: X = ([\d ]+) \| b = ([\d ]+)', line)
    if not m or (int(m.group(1)) < 6 and int(m.group(2)) < 4):
        continue
    X = sorted(map(int, m.group(3).split()))
    b = sorted(map(int, m.group(4).split()))
    assert all(is_square(x * x + c) for x in X for c in b)
    count += 1
    print(f"X = {X} | b = {b}: further rows {extra_rows(X, b)}, further columns {extra_columns(X, b)}")
print(f"{count} tables checked")
