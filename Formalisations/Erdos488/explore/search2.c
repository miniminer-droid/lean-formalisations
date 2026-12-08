// Peelability statistics: which element is (uniformly) peelable?
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXM 4096
static int N, MMAX, NMAXF;
static int A[64], k;
static unsigned char cnt[MAXM+1];
static long long nsets=0, ncases=0, fail_min=0, fail_max=0, fail_any=0, fail_maxfrac=0, fail_maxabs=0, fail_U=0, fail_half=0, fail_topmult=0;
static int shown_min=0, shown_max=0, shown_frac=0, shown_U=0;
static void pr(const char*tag,int n,int m){
    printf("%s A={",tag); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("} n=%d m=%d\n",n,m);
}
static void evaluate(void){
    nsets++;
    int M=A[k-1];
    static int P[64][MAXM+1]; static int psm[64][MAXM+2]; static int U[MAXM+1]; static int usm[MAXM+2];
    U[0]=0; for(int x=1;x<=MMAX;x++) U[x]=U[x-1]+(cnt[x]==1);
    usm[MMAX]=MMAX; for(int x=MMAX-1;x>=1;x--){int j=usm[x+1]; usm[x]=((long long)U[x]*j>=(long long)U[j]*x)?x:j;}
    for(int i=0;i<k;i++){
        int a=A[i]; P[i][0]=0;
        for(int x=1;x<=MMAX;x++) P[i][x]=P[i][x-1]+((x%a==0)&&cnt[x]==1);
        psm[i][MMAX]=MMAX;
        for(int x=MMAX-1;x>=1;x--){int j=psm[i][x+1]; psm[i][x]=((long long)P[i][x]*j>=(long long)P[i][j]*x)?x:j;}
    }
    int nmax=NMAXF*M; if(nmax>MMAX/2) nmax=MMAX/2;
    for(int n=M;n<=nmax;n++){
        ncases++;
        int peel[64]; int any=0;
        for(int i=0;i<k;i++){int m=psm[i][n+1]; peel[i]=((long long)P[i][m]*(n+1)<=2LL*m*P[i][n]); any|=peel[i];}
        if(!any) fail_any++;
        if(!peel[0]){fail_min++; if(shown_min<5){shown_min++; pr("MIN not peelable:",n,psm[0][n+1]);}}
        if(!peel[k-1]){fail_max++; if(shown_max<5){shown_max++; pr("MAX not peelable:",n,psm[k-1][n+1]);}}
        // argmax of P_a(n)/q_a (fraction private)
        int bi=0; for(int i=1;i<k;i++){ if((long long)P[i][n]*(n/A[bi]) > (long long)P[bi][n]*(n/A[i])) bi=i; }
        if(!peel[bi]){fail_maxfrac++; if(shown_frac<5){shown_frac++; pr("MAXFRAC not peelable:",n,psm[bi][n+1]);}}
        int bj=0; for(int i=1;i<k;i++){ if(P[i][n]>P[bj][n]) bj=i; }
        if(!peel[bj]) fail_maxabs++;
        // exists a with 2*P_a(n) >= q_a+1 ?
        int half=0; for(int i=0;i<k;i++) if(2*P[i][n]>=n/A[i]+1) half=1;
        if(!half) fail_half++;
        // U version
        {int m=usm[n+1]; if((long long)U[m]*(n+1)>2LL*m*U[n]){fail_U++; if(shown_U<5){shown_U++; pr("U fails:",n,m);}}}
    }
}
static void dfs(int next){
    if(k>0) evaluate();
    for(int a=next;a<=N;a++){
        int ok=1; for(int i=0;i<k;i++) if(a%A[i]==0){ok=0;break;}
        if(!ok) continue;
        A[k++]=a; for(int x=a;x<=MMAX;x+=a) cnt[x]++;
        dfs(a+1);
        for(int x=a;x<=MMAX;x+=a) cnt[x]--; k--;
    }
}
int main(int argc,char**argv){
    N=atoi(argv[1]); MMAX=atoi(argv[2]); NMAXF=atoi(argv[3]); int minA=argc>4?atoi(argv[4]):2;
    for(int a=minA;a<=N;a++){ A[0]=a;k=1; for(int x=a;x<=MMAX;x+=a) cnt[x]++; dfs(a+1); for(int x=a;x<=MMAX;x+=a) cnt[x]--; k=0; }
    printf("N=%d sets=%lld cases=%lld fail_any=%lld fail_min=%lld fail_max=%lld fail_maxfrac=%lld fail_maxabs=%lld fail_half=%lld fail_U=%lld\n",N,nsets,ncases,fail_any,fail_min,fail_max,fail_maxfrac,fail_maxabs,fail_half,fail_U);
    return 0;
}
