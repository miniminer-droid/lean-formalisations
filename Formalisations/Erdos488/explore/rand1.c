// Randomised tests of: (1) sharp Erdos-488 ratio, (2) existence of a peelable generator,
// (3) max-private generator peelable, (4) U-version.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXM 40000
#define MAXK 200
static int MMAX;
static int A[MAXK], k;
static unsigned char cnt[MAXM+1];
static int f[MAXM+1], U[MAXM+1], sm[MAXM+2], usm[MAXM+2];
static int *P[MAXK], *psm[MAXK];
static uint64_t s=88172645463325252ULL;
static inline uint64_t rnd(void){ s^=s<<13; s^=s>>7; s^=s<<17; return s; }
static long long ncases=0, fail_any=0, fail_maxabs=0, fail_U=0, fail_any_pair=0;
static double best=0, best4=0, bestU=0; 
static int issmooth(int x,int y){ for(int p=2;p<=y;p++) while(x%p==0) x/=p; return x==1; }
static void prA(const char*tag,int n,int m,double r){
    printf("%s r=%.5f n=%d m=%d k=%d A={",tag,r,n,m,k); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); fflush(stdout);
}
static int cmpi(const void*a,const void*b){return *(int*)a-*(int*)b;}
static void evaluate(int NF){
    qsort(A,k,sizeof(int),cmpi);
    int M=A[k-1];
    memset(cnt,0,MMAX+1);
    for(int i=0;i<k;i++) for(int x=A[i];x<=MMAX;x+=A[i]) cnt[x]++;
    f[0]=0;U[0]=0;
    for(int x=1;x<=MMAX;x++){ f[x]=f[x-1]+(cnt[x]>0); U[x]=U[x-1]+(cnt[x]==1); }
    sm[MMAX]=MMAX; usm[MMAX]=MMAX;
    for(int x=MMAX-1;x>=1;x--){ int j=sm[x+1]; sm[x]=((long long)f[x]*j>=(long long)f[j]*x)?x:j; j=usm[x+1]; usm[x]=((long long)U[x]*j>=(long long)U[j]*x)?x:j; }
    for(int i=0;i<k;i++){
        int a=A[i]; P[i][0]=0;
        for(int x=1;x<=MMAX;x++) P[i][x]=P[i][x-1]+((x%a==0)&&cnt[x]==1);
        psm[i][MMAX]=MMAX;
        for(int x=MMAX-1;x>=1;x--){int j=psm[i][x+1]; psm[i][x]=((long long)P[i][x]*j>=(long long)P[i][j]*x)?x:j;}
    }
    int nmax=NF*M; if(nmax>MMAX/3) nmax=MMAX/3;
    for(int n=M;n<=nmax;n++){
        ncases++;
        int m=sm[n+1];
        double r=(double)f[m]*(n+1)/(2.0*m*f[n]);
        if(r>best+1e-9){best=r; prA("BEST",n,m,r);}
        if(n>=4*M && r>best4+1e-9){best4=r; prA("BEST4",n,m,r);}
        int mu=usm[n+1];
        double ru=(double)U[mu]*(n+1)/(2.0*mu*U[n]);
        if(ru>bestU+1e-9 && k>1){bestU=ru; prA("BESTU",n,mu,ru);}
        if(ru>1+1e-12){fail_U++; if(fail_U<10) prA("U FAILS",n,mu,ru);}
        int any=0, bj=0;
        for(int i=0;i<k;i++){ int mm=psm[i][n+1]; int ok=((long long)P[i][mm]*(n+1)<=2LL*mm*P[i][n]); any|=ok; if(P[i][n]>P[bj][n]) bj=i; }
        { int mm=psm[bj][n+1]; if(!((long long)P[bj][mm]*(n+1)<=2LL*mm*P[bj][n])){ fail_maxabs++; if(fail_maxabs<10) prA("MAXPRIV not peelable",n,mm,0);} }
        if(!any){ fail_any++; if(fail_any<10) prA("NO UNIFORM PEELABLE",n,0,0);
            for(int mm=n+1;mm<=MMAX;mm++){ int ok2=0; for(int i=0;i<k&&!ok2;i++) if((long long)P[i][mm]*(n+1)<=2LL*mm*P[i][n]) ok2=1;
                if(!ok2){ fail_any_pair++; if(fail_any_pair<10) prA("NO PEELABLE AT PAIR",n,mm,0); break; } }
        }
    }
}
static void add(int a){ if(a<2) return; for(int i=0;i<k;i++){ if(a%A[i]==0) return; } // drop multiples of a
    int j=0; for(int i=0;i<k;i++) if(A[i]%a!=0) A[j++]=A[i]; k=j; if(k<MAXK-1) A[k++]=a; }
int main(int argc,char**argv){
    MMAX=atoi(argv[1]); long iters=atol(argv[2]); int mode=atoi(argv[3]); int H=atoi(argv[4]); s^=(uint64_t)atol(argv[5])*0x9E3779B97F4A7C15ULL; int NF=argc>6?atoi(argv[6]):8;
    for(int i=0;i<MAXK;i++){P[i]=malloc(sizeof(int)*(MAXM+2)); psm[i]=malloc(sizeof(int)*(MAXM+2));}
    for(long it=0;it<iters;it++){
        k=0;
        int target=2+rnd()%12;
        if(mode==0){ // random in [L,H]
            int L=2+rnd()%(H/2); for(int t=0;t<target*3 && k<target;t++) add(L+rnd()%(H-L+1));
        } else if(mode==1){ // smooth numbers
            int y=3+rnd()%8; int L=2+rnd()%(H/2);
            for(int t=0;t<target*40 && k<target;t++){ int a=L+rnd()%(H-L+1); if(issmooth(a,y)) add(a); }
        } else if(mode==2){ // killer construction around base a
            int a=12*(1+rnd()%(H/12)); add(a);
            for(int t=0;t<target*10 && k<target;t++){ int base=A[rnd()%k]; int ss=2+rnd()%6; if(base%ss) continue; int r=2+rnd()%9; int g=base/ss; long e=(long)g*r; if(e<=H*2 && e>=2) add((int)e); }
        } else { // narrow window
            int L=H/2+rnd()%(H/2); int W=1+L/(2+rnd()%6);
            for(int t=0;t<target*3 && k<target;t++) add(L+rnd()%W);
        }
        if(k>=1) evaluate(NF);
    }
    printf("mode=%d H=%d cases=%lld fail_any=%lld fail_any_pair=%lld fail_maxabs=%lld fail_U=%lld best=%.5f best4=%.5f bestU=%.5f\n",mode,H,ncases,fail_any,fail_any_pair,fail_maxabs,fail_U,best,best4,bestU);
    return 0;
}
