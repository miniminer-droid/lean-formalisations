#!/usr/bin/env python3
"""Split the range of the smallest row X1 into chunks of roughly equal work.

Measured work for one X1 is roughly proportional to (Xmax - X1)^2, so the chunk edges are
Xmax * (1 - (1 - j / n)^(1/3)).  Prints "lo hi" for chunk i of n.
"""
import sys

xmax, n, i = (int(t) for t in sys.argv[1:4])


def edge(j):
    return xmax if j >= n else int(xmax * (1 - (1 - j / n) ** (1 / 3)))


lo = 0 if i == 0 else edge(i) + 1
hi = edge(i + 1)
print(lo, hi)
