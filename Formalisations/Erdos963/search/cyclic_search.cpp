// Erdos Problem 963, the "clock" variant: residues modulo b, where x and -x count as the same
// residue and 0 is excluded.  Search for n residues which contain NO k+1 residues free of signed
// relations modulo b (no dissociated (k+1)-subset of Z/b).
//
//   g++ -O2 -o cyclic_search cyclic_search.cpp
//   ./cyclic_search b n k [maxprint]          (2 <= b <= 128, k <= 6)
//
// Examples (results quoted in the README; none of this is checked in Lean):
//   ./cyclic_search 15 7 3     finds the 7 residues 1,...,7: all of Z/15, which has no 4
//                              independent residues because 16 subset sums do not fit in 15
//   ./cyclic_search 40 15 4    finds 15 residues modulo 40 with no 5 independent ones
//   for b in $(seq 16 128); do ./cyclic_search $b 8 3; done      finds nothing
//   for b in $(seq 32 128); do ./cyclic_search $b 16 4; done     finds nothing (a few minutes)
//   for b in $(seq 64 83); do ./cyclic_search $b 32 5; done      finds nothing (slower)
//
// Depth-first search over increasing sequences of residues 1 <= x <= b/2.  For the current prefix
// the program keeps every dissociated subset with at most k elements together with the set of
// all its signed sums modulo b (a bit mask); a new residue x extends such a subset exactly when
// x is not one of its signed sums.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned __int128 u128;
int b, n, K;
long long found = 0, maxprint = 5, nodes = 0;
u128 MASK;
static inline u128 rotl(u128 p, int x) {
    x %= b;
    if (x == 0) return p;
    return ((p << x) | (p >> (b - x))) & MASK;
}
struct Level { vector<u128> spans[8]; };
vector<Level> lev;
vector<int> cur;
void rec(int depth, int lo) {
    nodes++;
    if (depth == n) {
        found++;
        if (found <= maxprint) {
            printf("FOUND b=%d:", b);
            for (int x : cur) printf(" %d", x);
            printf("\n");
            fflush(stdout);
        }
        return;
    }
    int H = b / 2;
    for (int x = lo; x <= H - (n - 1 - depth); x++) {
        Level &L = lev[depth], &N = lev[depth + 1];
        bool bad = false;
        // a dissociated k-subset whose signed sums miss x would give a dissociated (k+1)-subset
        for (auto &p : L.spans[K]) if (!((p >> x) & 1)) { bad = true; break; }
        if (bad) continue;
        for (int t = 0; t <= K; t++) N.spans[t] = L.spans[t];
        for (int t = K - 1; t >= 0; t--)
            for (auto &p : L.spans[t])
                if (!((p >> x) & 1)) N.spans[t + 1].push_back(p | rotl(p, x) | rotl(p, b - x));
        cur.push_back(x);
        rec(depth + 1, x + 1);
        cur.pop_back();
        if (found >= maxprint) return;
    }
}
int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s b n k [maxprint]\n", argv[0]); return 1; }
    b = atoi(argv[1]); n = atoi(argv[2]); K = atoi(argv[3]);
    if (argc > 4) maxprint = atoll(argv[4]);
    if (b < 2 || b > 128 || K < 1 || K > 6) { fprintf(stderr, "need 2 <= b <= 128 and 1 <= k <= 6\n"); return 1; }
    MASK = (b == 128) ? ~(u128)0 : (((u128)1 << b) - 1);
    lev.assign(n + 2, Level());
    lev[0].spans[0].push_back((u128)1);
    rec(0, 1);
    printf("b=%d n=%d k=%d: found %lld%s (nodes %lld)\n", b, n, K, found, found >= maxprint ? "+" : "", nodes);
}
