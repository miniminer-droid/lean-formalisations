// Exhaustive search over primitive sets A in [1,N] for Erdos 488 sharp ratio
//   R(A,n,m) = f(m)(n+1) / (2 m f(n)),  m > n >= max A
// and "peelability": exists a in A with P_a(m)(n+1) <= 2 m P_a(n) for all m>n (uniform),
// where P_a(x) = # multiples of a up to x divisible by no other element of A.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXM 4096
static int N, MMAX, NMAXF; // elements <= N, m up to MMAX, n up to NMAXF*max(A)
static int A[64], k;
static unsigned char cnt[MAXM+1]; // number of generators dividing x (x<=MMAX)
static double best_by_q[64];
static int bestA[64][64], bestk[64], bestn[64], bestm[64];
static long long nsets=0, nonpeel_uniform=0, nonpeel_pair=0;
static double worst_unpeel = 0;

static void evaluate(void){
    nsets++;
    int M = A[k-1];
    static int f[MAXM+1];
    static int P[64][MAXM+1];
    f[0]=0;
    for(int x=1;x<=MMAX;x++) f[x]=f[x-1]+(cnt[x]>0);
    // suffix max of f(m)/m as fraction: store index of argmax
    static int sm[MAXM+2];
    sm[MMAX]=MMAX;
    for(int x=MMAX-1;x>=1;x--){
        // compare f[x]/x with f[sm[x+1]]/sm[x+1]
        int j=sm[x+1];
        if((long long)f[x]*j >= (long long)f[j]*x) sm[x]=x; else sm[x]=j;
    }
    int nmax = NMAXF*M; if(nmax>MMAX/2) nmax=MMAX/2;
    for(int n=M;n<=nmax;n++){
        int m=sm[n+1];
        double r = (double)f[m]*(n+1)/(2.0*m*f[n]);
        int q=n/M; if(q>40) q=40;
        if(r>best_by_q[q]+1e-12){
            best_by_q[q]=r; bestk[q]=k; memcpy(bestA[q],A,sizeof(int)*k); bestn[q]=n; bestm[q]=m;
        }
    }
    // peelability
    for(int i=0;i<k;i++){
        int a=A[i]; P[i][0]=0;
        for(int x=1;x<=MMAX;x++) P[i][x]=P[i][x-1]+((x%a==0)&&cnt[x]==1);
    }
    static int psm[64][MAXM+2];
    for(int i=0;i<k;i++){
        psm[i][MMAX]=MMAX;
        for(int x=MMAX-1;x>=1;x--){
            int j=psm[i][x+1];
            if((long long)P[i][x]*j >= (long long)P[i][j]*x) psm[i][x]=x; else psm[i][x]=j;
        }
    }
    for(int n=M;n<=nmax;n++){
        int ok=0;
        for(int i=0;i<k && !ok;i++){
            int m=psm[i][n+1];
            if((long long)P[i][m]*(n+1) <= 2LL*m*P[i][n]) ok=1;
        }
        if(!ok){
            nonpeel_uniform++;
            // pairwise check
            for(int m=n+1;m<=MMAX;m++){
                int ok2=0;
                for(int i=0;i<k && !ok2;i++)
                    if((long long)P[i][m]*(n+1) <= 2LL*m*P[i][n]) ok2=1;
                if(!ok2){
                    nonpeel_pair++;
                    if(nonpeel_pair<=20){
                        printf("NON-PEELABLE: A={");
                        for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":"");
                        printf("} n=%d m=%d f(n)=%d f(m)=%d\n",n,m,f[n],f[m]);
                    }
                    break;
                }
            }
        }
    }
}

static void dfs(int next){
    if(k>0) evaluate();
    for(int a=next;a<=N;a++){
        // primitive check: a not multiple of existing, (existing not multiple of a automatically since a larger)
        int ok=1;
        for(int i=0;i<k;i++) if(a%A[i]==0){ok=0;break;}
        if(!ok) continue;
        A[k++]=a;
        for(int x=a;x<=MMAX;x+=a) cnt[x]++;
        dfs(a+1);
        for(int x=a;x<=MMAX;x+=a) cnt[x]--;
        k--;
    }
}

int main(int argc,char**argv){
    N=atoi(argv[1]); MMAX=atoi(argv[2]); NMAXF=atoi(argv[3]);
    int minA = argc>4?atoi(argv[4]):1;
    if(MMAX>MAXM) MMAX=MAXM;
    for(int a=minA;a<=N;a++){
        // sets whose minimum is a
        A[0]=a;k=1;
        for(int x=a;x<=MMAX;x+=a) cnt[x]++;
        // dfs handles evaluate of current
        dfs(a+1);
        for(int x=a;x<=MMAX;x+=a) cnt[x]--;
        k=0;
    }
    printf("N=%d MMAX=%d sets=%lld nonpeel_uniform=%lld nonpeel_pair=%lld\n",N,MMAX,nsets,nonpeel_uniform,nonpeel_pair);
    for(int q=1;q<=40;q++) if(best_by_q[q]>0){
        printf("q=%d best=%.6f n=%d m=%d A={",q,best_by_q[q],bestn[q],bestm[q]);
        for(int i=0;i<bestk[q];i++) printf("%d%s",bestA[q][i],i<bestk[q]-1?",":"");
        printf("}\n");
    }
    return 0;
}
