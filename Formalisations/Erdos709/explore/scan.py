#!/usr/bin/env python3
"""Erdős 709 exploration: run ./gadget (compile gadget.c first: gcc -O2 -o gadget gadget.c -lm)
on every profile of slice sizes in a range, in parallel, and keep the best configuration found
for each profile in scan_r{r}.json.

usage: python3 scan.py r lo hi iters seeds V1,V2,... [maxratio]
  r        number of time steps
  lo, hi   slice sizes between lo and hi
  iters    annealing steps per run
  seeds    runs per profile and per range
  V1,...   positions are searched in [0, V)
  maxratio skip profiles whose largest slice is more than maxratio times the smallest

This is a heuristic search: it finds configurations, it proves nothing about the best possible.
"""
import subprocess, itertools, sys, json, os
from multiprocessing import Pool
r = int(sys.argv[1]); lo = int(sys.argv[2]); hi = int(sys.argv[3]); iters = sys.argv[4]; seeds = int(sys.argv[5])
Vs = [int(v) for v in sys.argv[6].split(",")]
maxratio = float(sys.argv[7]) if len(sys.argv) > 7 else 99
def run(sz):
    best = None
    for V in Vs:
        for seed in range(1, seeds + 1):
            res = subprocess.run(["./gadget", str(r), str(V), iters, str(seed)] + [str(s) for s in sz],
                                 capture_output=True, text=True).stdout.strip()
            g = int(res.split()[0])
            if best is None or g > best[0]: best = (g, res)
    return sz, best
profiles = []
for sz in itertools.product(range(lo, hi + 1), repeat=r):
    if sz > sz[::-1]: continue
    if max(sz) > maxratio * min(sz): continue
    profiles.append(sz)
fn = f"scan_r{r}.json"
out = json.load(open(fn)) if os.path.exists(fn) else {}
with Pool(4) as pool:
    for sz, best in pool.imap_unordered(run, profiles, chunksize=4):
        key = ",".join(map(str, sz))
        if key not in out or out[key][0] < best[0]:
            out[key] = list(best)
json.dump(out, open(fn, "w"))
print("profiles", len(profiles), "stored", len(out))
