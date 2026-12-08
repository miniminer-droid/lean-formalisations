#!/usr/bin/env python3
"""Split the range of the smallest row X1 into chunks of roughly equal work.

The work for one X1 is roughly proportional to Xmax - X1, so the chunk edges are
Xmax * (1 - sqrt(1 - j / n)).  Prints "lo hi" for chunk i of n.
"""
import math
import sys

xmax, n, i = (int(t) for t in sys.argv[1:4])


def edge(j):
    return xmax if j >= n else int(xmax * (1 - math.sqrt(1 - j / n)))


lo = 0 if i == 0 else edge(i) + 1
hi = edge(i + 1)
print(lo, hi)
