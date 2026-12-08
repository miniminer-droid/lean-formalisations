// limit_model_ld.c -- the same model as limit_model.c in extended precision (long double), for very small u.
// Here N is fixed to 2 + u (the dip), and points smaller than u * 1e-4 are dropped.
// In units of log y, the prime factors of a random integer t ~ y^N have sizes N * PD(1) (Poisson-Dirichlet),
// and t has a divisor in (y, y^(1+u)] iff some subset of the sizes sums into (1, 1+u].
// For t -> infinity only prime factors up to y^(1+u) matter: a Poisson process of intensity dx/x on (0, 1+u].
//   mode 0:  P_inf(u)  = P( PPP(dx/x) on (0,1+u] has a subset sum in (1, 1+u] )      -- the limiting density of B
//   mode 1:  g_u(N)    = P( N*PD(1) has a subset sum in (1, 1+u] )                    -- the limiting f(n)/n at n = y^N
// usage: limit_model_ld mode u ignored samples seed      e.g.  limit_model_ld 1 1e-12 0 100000000 7
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nxt(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static inline double unif(void){return ((nxt()>>11)+0.5)*(1.0/9007199254740992.0);}
static inline long double unifl(void){return ((long double)nxt()+0.5L)*(1.0L/18446744073709551616.0L);}
static void seed(uint64_t x){for(int i=0;i<4;i++){x+=0x9e3779b97f4a7c15ULL;uint64_t z=x;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;s[i]=z^(z>>31);}}
static long double x[512], suf[513]; static int k; static long double lo, hi;
static int cmp(const void*a,const void*b){long double d=*(const long double*)b-*(const long double*)a;return d>0?1:(d<0?-1:0);}
static int hit(int i,long double sum){
    if(sum>hi) return 0;
    if(sum>lo) return 1;
    if(i==k) return 0;
    if(sum+suf[i]<=lo) return 0;
    if(x[i]<=hi-lo) return 1;           // all remaining steps are shorter than the window: greedy must land inside
    if(hit(i+1,sum+x[i])) return 1;
    return hit(i+1,sum);
}
int main(int c,char**v){
    int mode=atoi(v[1]); long double u=strtold(v[2],0); long double N=2.0L+u; (void)v[3]; long double cut=u*1e-4L; long long S=atoll(v[4]); seed(strtoull(v[5],0,10));
    lo=1.0L; hi=1.0L+u; long long hits=0;
    for(long long it=0;it<S;it++){
        k=0;
        if(mode==0){ long double p=1.0L+u; while(k<500){ p*=unifl(); if(p<cut) break; x[k++]=p; } }   // PPP(dx/x): successive ratios uniform
        else { long double rem=N; while(k<500){ long double U=unifl(); long double part=rem*U; rem-=part; x[k++]=part; if(rem<cut) break; } qsort(x,k,sizeof(long double),cmp); }
        suf[k]=0; for(int i=k-1;i>=0;i--) suf[i]=suf[i+1]+x[i];
        hits+=hit(0,0.0L);
    }
    double p=(double)hits/S; printf("mode=%d u=%Lg samples=%lld  P=%.8f +- %.8f\n",mode,u,S,p,sqrt(p*(1-p)/S));
    return 0; }
