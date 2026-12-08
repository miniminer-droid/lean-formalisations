// limit_two_windows.c -- scale-free limit model, two symmetric windows.  Monte Carlo: evidence, not proof.
// Units: log n = 1.  A = integers with log d / log n in I1 = (alpha, alpha+w]  or  I2 = [1-alpha-w, 1-alpha).
//   mode 0: generic integer: PPP(dx/x) on (0, 1-alpha]; report P(hit I1), P(hit I2), P(hit I1 or I2)   -> density D
//   mode 1: integer of size n: unit-mass PD(1); report P(hit I1), P(hit I1 or I2) (equal by symmetry)   -> f(n)/n
// usage: limit_two_windows mode alpha w samples seed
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
    if(x[i]<=hi-lo) return 1;
    if(hit(i+1,sum+x[i])) return 1;
    return hit(i+1,sum);
}
int main(int c,char**v){
    int mode=atoi(v[1]); double al=atof(v[2]); double w=atof(v[3]); long long S=atoll(v[4]); seed(strtoull(v[5],0,10));
    long long h1=0,h2=0,hu=0;
    for(long long it=0;it<S;it++){
        k=0;
        if(mode==0){ double p=1.0-al; while(k<500){ p*=unif(); if(p<1e-14) break; x[k++]=p; } }
        else { double rem=1.0; while(k<500){ double U=unif(); double part=rem*U; rem-=part; x[k++]=part; if(rem<1e-14) break; } qsort(x,k,sizeof(double),cmp); }
        suf[k]=0; for(int i=k-1;i>=0;i--) suf[i]=suf[i+1]+x[i];
        lo=al; hi=al+w; int a=hit(0,0.0);
        lo=1.0-al-w; hi=1.0-al; int b=hit(0,0.0);
        h1+=a; h2+=b; hu+=(a|b);
    }
    double p1=(double)h1/S,p2=(double)h2/S,pu=(double)hu/S;
    printf("mode=%d alpha=%g w=%g samples=%lld  P1=%.6f P2=%.6f Punion=%.6f +- %.6f\n",mode,al,w,S,p1,p2,pu,sqrt(pu*(1-pu)/S));
    return 0; }
