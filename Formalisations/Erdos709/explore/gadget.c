// Erdős 709 exploration: for fixed slice sizes s_1..s_r, look for slices S_1..S_r inside [0,V)
// with as many distinct common differences d as possible, where d counts if some x has
// x + (t-1)*d in S_t for every t.  Each such d gives one line; the lines have distinct slopes.
// Simulated annealing; prints the best configuration found.
// usage: ./gadget r V iters seed s_1 ... s_r
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define MAXR 10
#define MAXV 256
static int r, V, sz[MAXR], el[MAXR][64], in[MAXR][MAXV];
static unsigned long long rs;
static inline unsigned long long rnd(void){ rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static int seen[4*MAXV], stamp = 0;
static int eval(void){
    stamp++; int g = 0;
    for (int i = 0; i < sz[0]; i++) for (int j = 0; j < sz[r-1]; j++){
        int x0 = el[0][i], diff = el[r-1][j] - x0;
        if (diff % (r-1)) continue;
        int d = diff / (r-1), ok = 1;
        for (int t = 1; t < r-1 && ok; t++) ok = in[t][x0 + t*d];
        if (ok && seen[d + 2*MAXV] != stamp){ seen[d + 2*MAXV] = stamp; g++; }
    }
    return g;
}
int main(int argc, char **argv){
    if (argc < 5) return 1;
    r = atoi(argv[1]); V = atoi(argv[2]); long iters = atol(argv[3]); rs = 88172645463325252ULL ^ (atoll(argv[4]) * 0x9E3779B97F4A7C15ULL);
    for (int t = 0; t < r; t++) sz[t] = atoi(argv[5+t]);
    for (int t = 0; t < r; t++){
        int c = 0;
        while (c < sz[t]){ int v = rnd() % V; if (!in[t][v]){ in[t][v] = 1; el[t][c++] = v; } }
    }
    int cur = eval(), best = cur; int bel[MAXR][64]; memcpy(bel, el, sizeof(el));
    double T0 = 1.5, T1 = 0.05;
    for (long it = 0; it < iters; it++){
        double T = T0 * pow(T1/T0, (double)it/iters);
        int t = rnd() % r, i = rnd() % sz[t], v;
        do { v = rnd() % V; } while (in[t][v]);
        int old = el[t][i];
        in[t][old] = 0; in[t][v] = 1; el[t][i] = v;
        int g = eval();
        if (g >= cur || (double)(rnd() % 1000000) / 1e6 < exp((g - cur)/T)){
            cur = g;
            if (cur > best){ best = cur; memcpy(bel, el, sizeof(el)); }
        } else { in[t][v] = 0; in[t][old] = 1; el[t][i] = old; }
    }
    printf("%d", best);
    for (int t = 0; t < r; t++){ printf(" |"); for (int i = 0; i < sz[t]; i++) printf(" %d", bel[t][i]); }
    printf("\n");
    return 0;
}
