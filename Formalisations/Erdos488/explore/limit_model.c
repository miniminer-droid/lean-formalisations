// limit_model.c -- scale-free limit model for the interval family A = all integers in (y, y^(1+u)], y -> infinity.
// Random sampling (Monte Carlo): evidence, not proof.  See the README, section "A limit model".
// In units of log y, the prime factors of a random integer t ~ y^N have sizes N * PD(1) (Poisson-Dirichlet),
// and t has a divisor in (y, y^(1+u)] iff some subset of the sizes sums into (1, 1+u].
// For t -> infinity only prime factors up to y^(1+u) matter: a Poisson process of intensity dx/x on (0, 1+u].
//   mode 0:  P_inf(u)  = P( PPP(dx/x) on (0,1+u] has a subset sum in (1, 1+u] )      -- the limiting density of B
//   mode 1:  g_u(N)    = P( N*PD(1) has a subset sum in (1, 1+u] )                    -- the limiting f(n)/n at n = y^N
// usage: limit_model mode u N samples seed        (N is ignored in mode 0)
// checks against exact values:  limit_model 0 1 0 100000000 1  -> 1 - exp(-gamma)/2 = 0.719270
//                               limit_model 1 1 3 100000000 1  -> 1 - log(3/2)     = 0.594535
//                               limit_model 1 1 2.5 100000000 1 -> 1 - log(5/4)    = 0.776856
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <stdint.h>
static uint64_t s[4];
static inline uint64_t rotl(uint64_t x,int k){return (x<<k)|(x>>(64-k));}
static inline uint64_t nxt(void){uint64_t r=rotl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rotl(s[3],45);return r;}
static inline double unif(void){return ((nxt()>>11)+0.5)*(1.0/9007199254740992.0);}
static void seed(uint64_t x){for(int i=0;i<4;i++){x+=0x9e3779b97f4a7c15ULL;uint64_t z=x;z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;z=(z^(z>>27))*0x94d049bb133111ebULL;s[i]=z^(z>>31);}}
static double x[512], suf[513]; static int k; static double lo, hi;
static int cmp(const void*a,const void*b){double d=*(const double*)b-*(const double*)a;return d>0?1:(d<0?-1:0);}
static int hit(int i,double sum){
    if(sum>hi) return 0;
    if(sum>lo) return 1;
    if(i==k) return 0;
    if(sum+suf[i]<=lo) return 0;
    if(x[i]<=hi-lo) return 1;           // all remaining steps are shorter than the window: greedy must land inside
    if(hit(i+1,sum+x[i])) return 1;
    return hit(i+1,sum);
}
int main(int c,char**v){
    int mode=atoi(v[1]); double u=atof(v[2]); double N=atof(v[3]); long long S=atoll(v[4]); seed(strtoull(v[5],0,10));
    lo=1.0; hi=1.0+u; long long hits=0;
    for(long long it=0;it<S;it++){
        k=0;
        if(mode==0){ double p=1.0+u; while(k<500){ p*=unif(); if(p<1e-13) break; x[k++]=p; } }   // PPP(dx/x): successive ratios uniform
        else { double rem=N; while(k<500){ double U=unif(); double part=rem*U; rem-=part; x[k++]=part; if(rem<1e-13) break; } qsort(x,k,sizeof(double),cmp); }
        suf[k]=0; for(int i=k-1;i>=0;i--) suf[i]=suf[i+1]+x[i];
        hits+=hit(0,0.0);
    }
    double p=(double)hits/S; printf("mode=%d u=%g N=%g samples=%lld  P=%.6f +- %.6f\n",mode,u,N,S,p,sqrt(p*(1-p)/S));
    return 0; }
