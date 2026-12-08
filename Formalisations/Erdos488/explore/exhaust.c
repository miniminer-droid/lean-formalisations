// exhaust.c -- exhaustive check over all primitive A in [2,N] (lcm <= LCAP so that everything is exact by periodicity)
// of: (1) some generator uniformly peelable at n (all m>n, exact); (2) rule "min or max generator uniformly peelable";
//     (3) rule "max private fraction"; for all n in [max A, NF*max A].
// usage: exhaust N LCAP NF
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll; typedef __int128 i128;
static int N; static ll LCAP; static int NF;
static int A[64], k;
static ll sets=0, cases=0, f_any=0, f_minmax=0, f_frac=0, f_any_sparse=0, f_minmax_sparse=0, skipped=0;
static double worst=1e30; static int wA[64], wk, wn;
static double r4max=0; static int r4A[64], r4k, r4n, r4m; static ll r4over=0, r4eq=0, cases4=0;
static ll c_min10=0, f_min10=0, c_min11=0, f_min11=0;
static ll gcdl(ll a,ll b){while(b){ll t=a%b;a=b;b=t;}return a;}
static unsigned char *cnt; static unsigned char *own; static int *F; static int *Pp; // Pp[i*(len+1)+x]
static void evaluate(void){
    ll L=1; for(int i=0;i<k;i++){ L=L/gcdl(L,A[i])*A[i]; if(L>LCAP){ skipped++; return; } }
    sets++;
    int M=A[k-1]; int nmax=NF*M; int len=nmax+(int)L+1;
    memset(cnt,0,len+1); memset(own,0,len+1);
    for(int i=0;i<k;i++) for(int x=A[i];x<=len;x+=A[i]){ cnt[x]++; own[x]^=(unsigned char)i; }
    F[0]=0; for(int i=0;i<k;i++) Pp[i*(len+1)]=0;
    for(int x=1;x<=len;x++){ F[x]=F[x-1]+(cnt[x]>0); for(int i=0;i<k;i++) Pp[i*(len+1)+x]=Pp[i*(len+1)+x-1]; if(cnt[x]==1) Pp[own[x]*(len+1)+x]++; }
    // suffix argmax of P_i(m)/m over m in [x, len]  -- but we need sup over (n, n+L] only; using (n,len] is a superset of legit m's
    static int *sa=NULL; static int salen=0; if(salen<k*(len+2)){ free(sa); salen=k*(len+2); sa=malloc(sizeof(int)*salen); }
    for(int i=0;i<k;i++){ int *P=Pp+i*(len+1); int *s=sa+i*(len+2); s[len]=len; for(int x=len-1;x>=1;x--){ int j=s[x+1]; s[x]=((ll)P[x]*j >= (ll)P[j]*x)?x:j; } }
    static int *sF=NULL; static int sFlen=0; if(sFlen<len+2){ free(sF); sFlen=len+2; sF=malloc(sizeof(int)*sFlen); }
    sF[len]=len; for(int x=len-1;x>=1;x--){ int j=sF[x+1]; sF[x]=((ll)F[x]*j >= (ll)F[j]*x)?x:j; }
    for(int n=M;n<=nmax;n++){
        cases++;
        if(n>=4*M){ cases4++; int m=sF[n+1]; if((i128)F[L]*m > (i128)F[m]*L) m=(int)L*((n/(int)L)+1);  /* density beats range: use m = multiple of L */
            ll lhs=(ll)F[m]*(n+1)*8, rhs=(ll)10*m*F[n]; double rr=(double)F[m]*(n+1)/(2.0*m*F[n]);
            if(lhs>rhs){ r4over++; if(r4over<=10){ printf("RATIO4 > 5/8: n=%d m=%d ratio=%.6f A={",n,m,rr); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); } }
            if(lhs==rhs) r4eq++;
            if(rr>r4max){ r4max=rr; r4k=k; r4n=n; r4m=m; memcpy(r4A,A,sizeof(int)*k); } }
        int ok[64]; int any=0;
        int bf=0;
        for(int i=0;i<k;i++){
            int *P=Pp+i*(len+1); int m=sa[i*(len+2)+n+1];
            int okr = ((ll)P[m]*(n+1) <= 2LL*m*P[n]);
            int okt = ((i128)P[L]*(n+1) <= (i128)2*L*P[n]);   // density P_i(L)/L
            ok[i]=okr&&okt; if(ok[i]) any=1;
            if(i>0){ int *Pb=Pp+bf*(len+1); if((ll)P[n]*(n/A[bf]) > (ll)Pb[n]*(n/A[i])) bf=i; }
        }
        if(n < 10*A[0]){ c_min10++; if(!ok[0]){ f_min10++; printf("MIN FAILS WITH n<10 min: n=%d A0=%d\n",n,A[0]); } }
        if(n >= 10*A[0] && n < 11*A[0]){ c_min11++; if(!ok[0]){ f_min11++; if(f_min11<=3){ printf("min fails with 10min<=n<11min: n=%d A={",n); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); } } }
        int dense = (2*F[n] >= n+1);
        if(!any){ f_any++; if(!dense) f_any_sparse++; if(f_any<=10){ printf("NO UNIFORM PEELABLE: n=%d dense=%d A={",n,dense); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); } }
        if(!ok[0] && !ok[k-1]){ f_minmax++; if(!dense) f_minmax_sparse++; if(f_minmax<=10){ printf("MIN-AND-MAX FAIL: n=%d dense=%d A={",n,dense); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); } }
        if(!ok[bf]){ f_frac++; if(f_frac<=10){ printf("MAXFRAC FAIL: n=%d dense=%d a=%d A={",n,dense,A[bf]); for(int i=0;i<k;i++) printf("%d%s",A[i],i<k-1?",":""); printf("}\n"); } }
    }
}
static void dfs(int next){ if(k>0) evaluate(); for(int a=next;a<=N;a++){ int ok=1; for(int i=0;i<k;i++) if(a%A[i]==0){ok=0;break;} if(!ok) continue; A[k++]=a; dfs(a+1); k--; } }
int main(int c,char**v){ N=atoi(v[1]); LCAP=atoll(v[2]); NF=atoi(v[3]);
    int maxlen=NF*N+(int)LCAP+2; cnt=malloc(maxlen+1); own=malloc(maxlen+1); F=malloc(sizeof(int)*(maxlen+1)); Pp=malloc(sizeof(int)*(size_t)(maxlen+1)*N);
    k=0; dfs(2);
    printf("N=%d LCAP=%lld NF=%d sets=%lld (skipped for lcm: %lld) cases=%lld | no uniformly peelable: %lld (sparse %lld) | min-and-max both fail: %lld (sparse %lld) | maxfrac fails: %lld\n",N,LCAP,NF,sets,skipped,cases,f_any,f_any_sparse,f_minmax,f_minmax_sparse,f_frac);
    printf("sharp ratio with n>=4maxA: cases=%lld max=%.6f at n=%d m=%d A={",cases4,r4max,r4n,r4m); for(int i=0;i<r4k;i++) printf("%d%s",r4A[i],i<r4k-1?",":""); printf("}  cases > 5/8: %lld  cases == 5/8: %lld\n",r4over,r4eq);
    printf("min-generator rule: cases with n<10*minA: %lld, failures: %lld ; cases with 10*minA<=n<11*minA: %lld, failures: %lld\n",c_min10,f_min10,c_min11,f_min11);
    return 0; }
