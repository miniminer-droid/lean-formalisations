// mult_cover.c -- how often does the multiplicity criterion of Multiplicity.lean apply?
// For every set A inside [2, X] with no element dividing another, and every n with max A <= n <= C * max A:
//   A' = {a in A : 4a <= n},  tot = sum_{a in A'} floor(n/a),  cnt = #{t <= n : some a in A' divides t}.
//   criterion 1 (sharp_of_mean_mult_filter):   5 * tot <= 8 * cnt
//   criterion 2 (sharp_of_tot_add_card_le on A', with the reduction theorem):   tot + |A'| <= 2 * cnt
// usage: mult_cover X C
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int X, C, A[64], k;
static long long nsets=0, cases=0, ok1=0, ok2=0, trivial=0, shown=0;
static unsigned char mark[100000];
static void check(void){
    nsets++;
    int M=A[k-1];
    for(int n=M;n<=C*M;n++){
        cases++;
        int kp=0; while(kp<k && 4*A[kp]<=n) kp++;      // A is increasing, so A' is a prefix
        if(kp==0){ trivial++; ok1++; ok2++; continue; }
        long long tot=0, cnt=0;
        memset(mark,0,n+1);
        for(int i=0;i<kp;i++){ int a=A[i]; tot+=n/a; for(int t=a;t<=n;t+=a) mark[t]=1; }
        for(int t=1;t<=n;t++) cnt+=mark[t];
        if(5*tot<=8*cnt) ok1++;
        if(tot+kp<=2*cnt) ok2++;
        else if(shown<8){ shown++; printf("  criterion 2 fails: n=%d tot=%lld cnt=%lld |A'|=%d  A = {",n,tot,cnt,kp); for(int i=0;i<k;i++) printf("%d%s",A[i],i+1<k?",":""); printf("}\n"); }
    }
}
static void rec(int e){
    if(e>X){ if(k) check(); return; }
    rec(e+1);
    for(int i=0;i<k;i++) if(e%A[i]==0) return;
    A[k++]=e; rec(e+1); k--;
}
int main(int c,char**v){
    X=atoi(v[1]); C=atoi(v[2]);
    rec(2);
    printf("sets inside [2,%d]: %lld; cases (A,n) with max A <= n <= %d max A: %lld\n",X,nsets,C,cases);
    printf("already covered by n < 4 min A: %lld (%.2f%%)\n",trivial,100.0*trivial/cases);
    printf("criterion 1 (average multiplicity <= 8/5): %lld (%.3f%%)\n",ok1,100.0*ok1/cases);
    printf("criterion 2 (tot + |A'| <= 2 cnt):          %lld (%.4f%%), failures %lld\n",ok2,100.0*ok2/cases,cases-ok2);
    return 0; }
