#!/usr/bin/env python3
"""Split the range of the smallest row X1 into chunks of roughly equal work.

Measured work for one X1 is roughly proportional to (Xmax - X1)^2, so the chunk edges are
Xmax * (1 - (1 - f * j / n)^(1/3)), where f is the share of the work that lies below X1max
(f = 1 when the whole range 0..Xmax is searched).  Prints "lo hi" for chunk i of n.

usage: chunk.py Xmax n i [X1max]
"""
import sys

xmax, n, i = (int(t) for t in sys.argv[1:4])
x1max = int(sys.argv[4]) if len(sys.argv) > 4 else xmax
share = 1 - (1 - x1max / xmax) ** 3


def edge(j):
    return x1max if j >= n else int(xmax * (1 - (1 - share * j / n) ** (1 / 3)))


lo = 0 if i == 0 else edge(i) + 1
hi = edge(i + 1)
print(lo, hi)
