// Test the "window" strengthening: every window of L consecutive integers contains at most 2 f(n) elements of B,
// for L = n+1 (and report the largest L(n) for which it holds), n >= max A.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXM 400000
static int N; static int A[64],k; static unsigned char *inB; static int *pref;
static long long cases=0, fails=0; static double worst=0;
static long gcdl(long a,long b){while(b){long t=a%b;a=b;b=t;}return a;}
static void evaluate(void){
    int M=A[k-1]; long P=1; for(int i=0;i<k;i++){ P=P/gcdl(P,A[i])*A[i]; if(P>100000) return; }
    int nmax=6*M; int len=P+nmax+5; if(len>MAXM) return;
    memset(inB,0,len+1);
    for(int i=0;i<k;i++) for(int x=A[i];x<=len;x+=A[i]) inB[x]=1;
    pref[0]=0; for(int x=1;x<=len;x++) pref[x]=pref[x-1]+inB[x];
    for(int n=M;n<=nmax;n++){
        cases++;
        int L=n+1; int mx=0,arg=0;
        for(int t=0;t<P;t++){ int c=pref[t+L]-pref[t]; if(c>mx){mx=c;arg=t;} }
        double r=(double)mx/(2.0*pref[n]);
        if(r>worst+1e-9){ worst=r; printf("worst r=%.5f n=%d f(n)=%d window(t=%d)=%d A={",r,n,pref[n],arg,mx); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); }
        if(mx>2*pref[n]) fails++;
    }
}
static void dfs(int next){ if(k>0) evaluate(); for(int a=next;a<=N;a++){ int ok=1; for(int i=0;i<k;i++) if(a%A[i]==0){ok=0;break;} if(!ok) continue; A[k++]=a; dfs(a+1); k--; } }
int main(int c,char**v){ N=atoi(v[1]); inB=malloc(MAXM+2); pref=malloc(sizeof(int)*(MAXM+2)); k=0; dfs(2); printf("N=%d cases=%lld fails=%lld worst=%.5f\n",N,cases,fails,worst); return 0; }
