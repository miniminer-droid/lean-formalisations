// For reduced case n >= QMIN*max(A): worst (largest) value over (A,n) of
//  (i) min_a peelratio(a), (ii) peelratio(argmax p_a), where peelratio(a)=sup_{m>n} P_a(m)(n+1)/(2 m P_a(n))
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXM 8192
static int N, MMAX, NMAXF, QMIN;
static int A[64], k;
static unsigned char cnt[MAXM+1];
static double worst_min=0, worst_maxp=0; static long long cases=0;
static void pr(const char*tag,int n,double r){ printf("%s r=%.5f n=%d A={",tag,r,n); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); }
static void evaluate(void){
    int M=A[k-1];
    static int P[64][MAXM+1]; static int psm[64][MAXM+2];
    for(int i=0;i<k;i++){
        int a=A[i]; P[i][0]=0;
        for(int x=1;x<=MMAX;x++) P[i][x]=P[i][x-1]+((x%a==0)&&cnt[x]==1);
        psm[i][MMAX]=MMAX;
        for(int x=MMAX-1;x>=1;x--){int j=psm[i][x+1]; psm[i][x]=((long long)P[i][x]*j>=(long long)P[i][j]*x)?x:j;}
    }
    int nmax=NMAXF*M; if(nmax>MMAX/4) nmax=MMAX/4;
    for(int n=QMIN*M;n<=nmax;n++){
        cases++;
        double mn=1e9; int bj=0; double rb=0;
        for(int i=0;i<k;i++){ int m=psm[i][n+1]; double r=(double)P[i][m]*(n+1)/(2.0*m*P[i][n]); if(r<mn) mn=r; if(P[i][n]>P[bj][n]||i==0){ if(i==0||P[i][n]>P[bj][n]){bj=i; rb=r;} } }
        if(mn>worst_min+1e-9){worst_min=mn; pr("WORST min-peel",n,mn);}
        if(rb>worst_maxp+1e-9){worst_maxp=rb; pr("WORST maxpriv-peel",n,rb);}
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
    N=atoi(argv[1]); MMAX=atoi(argv[2]); NMAXF=atoi(argv[3]); QMIN=atoi(argv[4]);
    k=0; dfs(2);
    printf("N=%d QMIN=%d cases=%lld worst_min=%.5f worst_maxp=%.5f\n",N,QMIN,cases,worst_min,worst_maxp);
    return 0;
}
