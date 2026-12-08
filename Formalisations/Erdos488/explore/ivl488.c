// ivl488.c -- Erdos 488 sharp ratio for A = all integers in (lo, x]  (B = integers with a divisor in (lo,x]).
// Computes  max over n in [NMINF*x, NMAX], m in (n, MMAX] of  f(m)(n+1) / (2 m f(n))   (a rigorous LOWER bound for the true sup,
// since m is truncated at MMAX).  Memory: MMAX/8 bytes.   usage: ivl488 lo x NMINF NMAX MMAX
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long long ll;
int main(int c,char**v){
    ll lo=atoll(v[1]), x=atoll(v[2]); ll nminf=atoll(v[3]); ll NMAX=atoll(v[4]), MMAX=atoll(v[5]);
    uint8_t *bits=calloc(MMAX/8+2,1);
    // primitive generators suffice: a in (lo,x] with no proper divisor in (lo,x]; simply skip a if already marked
    for(ll a=lo+1;a<=x;a++){ if(bits[a>>3]>>(a&7)&1) continue; for(ll t=a;t<=MMAX;t+=a) bits[t>>3]|=(uint8_t)(1u<<(t&7)); }
    ll total=0; for(ll t=1;t<=MMAX;t++) total+=bits[t>>3]>>(t&7)&1;
    // backward pass: f = f(t); suffix max of f(m)/m over m in [t, MMAX] kept as (sf, sm)
    ll f=total; ll sf=total, sm=MMAX; double best=0; ll bn=0,bm=0,bfn=0,bfm=0; double mindens=1e9; ll mdn=0;
    for(ll t=MMAX; t>=1; t--){
        // here f = f(t), and (sf,sm) = argmax over m in [t+1, MMAX]  (for t = MMAX: m = MMAX itself, harmless)
        if(t<=NMAX && t>=nminf*x && f>0){
            double r=(double)sf*(double)(t+1)/(2.0*(double)sm*(double)f);
            if(r>best){ best=r; bn=t; bm=sm; bfn=f; bfm=sf; }
        }
        // update suffix max to include m = t
        if((__int128)f*sm >= (__int128)sf*t){ sf=f; sm=t; }
        f -= bits[t>>3]>>(t&7)&1;
    }
    printf("lo=%lld x=%lld  n in [%lld*x, %lld], m <= %lld:  density~f(MMAX)/MMAX=%.6f   max sharp ratio=%.6f at n=%lld (n/x^2=%.3f, f(n)=%lld, f(n)/n=%.6f) m=%lld (f(m)=%lld, f(m)/m=%.6f)\n",
        lo,x,nminf,NMAX,MMAX,(double)total/MMAX,best,bn,(double)bn/((double)x*x),bfn,(double)bfn/bn,bm,bfm,(double)bfm/bm);
    return 0; }
