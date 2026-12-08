// wc_exhaust.c -- exhaustive exact test of the Window Conjecture:
//   for every primitive A in [2,N] with L = lcm(A) <= LCAP, every n in [max A, NF*max A], every t >= 0:
//        #( B(A) in (t, t+n+1] ) <= 2 f(n).           (periodicity: t in [0, L) suffices)
// usage: wc_exhaust N LCAP NF
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static int N, NF; static ll LCAP; static int A[64], k; static int *F;
static ll sets=0, cases=0, fails=0, eq=0, eq_nonsingle=0; static int shown=0;
static ll gcdl(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
static void evaluate(void){
    ll L=1; for(int i=0;i<k;i++){ L=L/gcdl(L,A[i])*A[i]; if(L>LCAP) return; }
    sets++; int M=A[k-1]; int nmax=NF*M; int len=(int)L+nmax+2;
    F[0]=0; for(int x=1;x<=len;x++){ int in=0; for(int i=0;i<k;i++) if(x%A[i]==0){in=1;break;} F[x]=F[x-1]+in; }
    for(int n=M;n<=nmax;n++){ cases++; int best=0, bt=0; for(int t=0;t<(int)L;t++){ int w=F[t+n+1]-F[t]; if(w>best){best=w;bt=t;} }
        if(best>2*F[n]){ fails++; if(fails<=10){ printf("WC FAIL n=%d t=%d window=%d 2f(n)=%d A={",n,bt,best,2*F[n]); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); } }
        if(best==2*F[n]){ eq++; if(k>1){ eq_nonsingle++; if(shown<12){ shown++; printf("WC equality (non-singleton): n=%d t=%d count=%d A={",n,bt,best); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); } } }
    }
}
static void dfs(int next){ if(k>0) evaluate(); for(int a=next;a<=N;a++){ int ok=1; for(int i=0;i<k;i++) if(a%A[i]==0){ok=0;break;} if(!ok) continue; A[k++]=a; dfs(a+1); k--; } }
int main(int c,char**v){ N=atoi(v[1]); LCAP=atoll(v[2]); NF=atoi(v[3]); F=malloc(sizeof(int)*(LCAP+(ll)NF*N+10)); k=0; dfs(2);
    printf("N=%d LCAP=%lld NF=%d: sets=%lld cases=%lld  WC failures=%lld  equality cases=%lld (non-singleton: %lld)\n",N,LCAP,NF,sets,cases,fails,eq,eq_nonsingle); return 0; }
