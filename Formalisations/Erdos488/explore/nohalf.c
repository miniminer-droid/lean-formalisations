// print small examples where no generator is half-private
#include <stdio.h>
#include <stdlib.h>
static int N,MMAX=1024; static int A[64],k; static unsigned char cnt[2048]; static int shown=0;
static void evaluate(void){ int M=A[k-1];
  for(int n=M;n<=8*M && n<=500;n++){ int half=0; int maxp=0;
    for(int i=0;i<k;i++){int p=0; for(int x=A[i];x<=n;x+=A[i]) if(cnt[x]==1) p++; if(2*p>=n/A[i]+1) half=1; if(p>maxp) maxp=p;}
    if(!half && shown<12 && k<=5){shown++; printf("A=");for(int i=0;i<k;i++)printf("%d%s",A[i],i<k-1?",":""); printf(" n=%d maxp=%d\n",n,maxp);} } }
static void dfs(int next){ if(k>0) evaluate(); for(int a=next;a<=N;a++){ int ok=1; for(int i=0;i<k;i++) if(a%A[i]==0){ok=0;break;} if(!ok) continue; A[k++]=a; for(int x=a;x<=MMAX;x+=a) cnt[x]++; dfs(a+1); for(int x=a;x<=MMAX;x+=a) cnt[x]--; k--; } }
int main(int c,char**v){ N=atoi(v[1]); k=0; dfs(2); return 0; }
