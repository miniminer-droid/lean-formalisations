# Independent check of the interval-family numbers: A = all integers in (x/5, x].
import numpy as np, sys
def run(x, c, M, nmax):
    lo = int(x // c)
    marked = np.zeros(M + 1, dtype=bool)
    for a in range(lo + 1, x + 1):
        marked[a::a] = True
    marked[0] = False
    f = np.cumsum(marked).astype(np.int64)
    idx = np.arange(M + 1, dtype=np.int64)
    # suffix max of f(m)/m over m > n
    dens = f[1:] / idx[1:]
    suf = np.maximum.accumulate(dens[::-1])[::-1]  # suf[i] = max_{m >= i+1} f(m)/m
    best = 0; arg = None
    for n in range(4 * x, nmax + 1):
        r = suf[n] * (n + 1) / (2 * f[n])   # suf[n] = max over m >= n+1
        if r > best:
            best = r; arg = n
    return best, arg, f[arg]
for x, M, nmax in [(100, 3_000_000, 20000), (200, 6_000_000, 70000), (400, 30_000_000, 230000)]:
    print(x, run(x, 5, M, nmax))
