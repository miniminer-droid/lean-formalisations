// Erdős problem 885: exhaustive search for "grids of squares".
//
// A grid is a set of rows X_1 < X_2 < ... (integers >= 0) and columns 0 < b_1 < b_2 < ...
// such that X_i^2 + b_j is a perfect square for every i and j.  (Together with the column 0
// this is a rectangle of squares with (number of X) rows and (number of b) + 1 columns.)
// In the language of problem 885: the integers N_j = b_j have the common factor differences
// 2 * X_i, because b_j = (Y - X_i)(Y + X_i).
//
// What the program does, for every X_1 in [X1lo, X1hi]:
//   1. For every X_2 in (X_1, Xmax] it lists ALL b > 0 with X_1^2 + b and X_2^2 + b both square
//      (they come from the factorisations of X_2^2 - X_1^2).  No bound on b except b < 9e18.
//   2. It finds every set of 3 columns b that share X_1 and at least two further rows X_2, X_3 <= Xmax.
//   3. For such a set it lists ALL rows X of ANY size (X^2 + b = Y^2 forces (Y-X)(Y+X) = b, so the
//      rows come from the factorisations of one b).  If there are at least 5 rows it prints a line
//          EXT nb=3 nx=<rows> X: ... | b: ...
//   4. The same for every set of 4 columns sharing X_1, X_2, X_3:  a printed line "EXT nb=4 nx>=5"
//      would be a 5 by 5 grid (four integers with five common factor differences), and
//      "nb=4 nx>=6" or "nb=5 nx>=5" would settle the case k = 5 of problem 885.
//
// So the search is complete for grids having three rows <= Xmax (the remaining rows and all
// columns are unrestricted, apart from b < 9e18).
//
// Build: gcc -O2 -fopenmp -o grid_search grid_search.c -lm
// Usage: ./grid_search X1lo X1hi Xmax [MINP MINB EXTMIN]   (defaults 2 3 5)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef unsigned long long u64; typedef unsigned int u32; typedef unsigned __int128 u128;
typedef struct { u64 b; u32 x; u32 pad; } rec;
static u32 *spf; static u32 Xmax; static int MINP=2, MINB=3, EXTMIN=5; static const u64 YMAX=3000000000ULL;
static u32 *primes; static int nprimes;
#define HB 24
static inline u32 hsh(u64 b){ return (u32)((b*0x9E3779B97F4A7C15ULL)>>(64-HB)); }
static const u64 SQ64=0x0202021202030213ULL; // bit i set iff i is a square mod 64
static inline int issq128(u128 n){ if(!((SQ64>>(unsigned)(n&63))&1)) return 0;
  long double r=sqrtl((long double)n); u64 y=(u64)r;
  while((u128)y*y>n) y--;
  while((u128)(y+1)*(y+1)<=n) y++;
  return (u128)y*y==n; }
static int fact(u32 n, u32 *p, int *e, int k){ // append the factorisation of n (smallest-prime-factor table)
  while(n>1){ u32 q=spf[n]; int j; for(j=0;j<k;j++) if(p[j]==q) break;
    if(j==k){ p[k]=q; e[k]=0; k++; }
    while(n%q==0){ n/=q; e[j]++; } }
  return k; }
static int tdfact(u64 n, u64 *p, int *e, int k){ // append the factorisation of n (trial division)
  for(int i=0;i<nprimes;i++){ u64 q=primes[i]; if(q*q>n) break;
    if(n%q==0){ int j; for(j=0;j<k;j++) if(p[j]==q) break; if(j==k){ p[k]=q; e[k]=0; k++; }
      while(n%q==0){ n/=q; e[j]++; } } }
  if(n>1){ int j; for(j=0;j<k;j++) if(p[j]==n) break; if(j==k){ p[k]=n; e[k]=0; k++; } e[j]++; }
  return k; }
// All X >= 0 with X^2 + b[j] a square for every j.  X1 is a known row.  Returns the count.
static int extend(u64 X1, const u64 *b, int nb, u64 *dv, u64 *out, int maxout){
  int m=0; for(int j=1;j<nb;j++) if(b[j]<b[m]) m=j;
  u128 t=(u128)b[m]+(u128)X1*X1; long double r=sqrtl((long double)t); u64 Y1=(u64)r;
  while((u128)Y1*Y1>t) Y1--;
  while((u128)(Y1+1)*(Y1+1)<=t) Y1++;                               // b[m] = (Y1-X1)(Y1+X1)
  u64 p[64]; int e[64]; int k=tdfact(Y1-X1,p,e,0); k=tdfact(Y1+X1,p,e,k);
  size_t nd=1; dv[0]=1; u64 B=b[m];
  for(int i=0;i<k;i++){ size_t mm=nd; u64 pw=1; for(int j=0;j<e[i];j++){ pw*=p[i]; for(size_t s=0;s<mm;s++) dv[nd++]=dv[s]*pw; } }
  int cnt=0;
  for(size_t s=0;s<nd;s++){ u64 g=dv[s]; u64 h=B/g; if(g>h) continue; if((h-g)&1) continue; u64 X=(h-g)/2;
    int ok=1; for(int j=0;j<nb && ok;j++){ if(j==m) continue; if(!issq128((u128)X*X+b[j])) ok=0; }
    if(ok){ if(cnt<maxout) out[cnt]=X; cnt++; } }
  return cnt; }
static void radix(rec *a, rec *t, size_t n){ // sort by b, 4 passes of 16 bits; result ends in a
  for(int pass=0;pass<4;pass++){ static __thread size_t c[65537]; memset(c,0,sizeof(c)); int sh=16*pass;
    for(size_t i=0;i<n;i++) c[((a[i].b>>sh)&0xFFFF)+1]++;
    for(int i=0;i<65536;i++) c[i+1]+=c[i];
    for(size_t i=0;i<n;i++) t[c[(a[i].b>>sh)&0xFFFF]++]=a[i];
    rec *s=a; a=t; t=s; }
}
int main(int argc,char**argv){
  if(argc<4){ fprintf(stderr,"usage: grid_search X1lo X1hi Xmax [MINP MINB EXTMIN]\n"); return 1; }
  u32 lo=atoi(argv[1]), hi=atoi(argv[2]); Xmax=atoi(argv[3]);
  if(argc>4) MINP=atoi(argv[4]);
  if(argc>5) MINB=atoi(argv[5]);
  if(argc>6) EXTMIN=atoi(argv[6]);
  if(hi>Xmax) hi=Xmax;
  u32 S=2*Xmax+2; spf=calloc(S+1,sizeof(u32));
  for(u32 i=2;i<=S;i++) if(!spf[i]) for(u32 j=i;j<=S;j+=i) if(!spf[j]) spf[j]=i;
  { u32 PL=80000; char *c=calloc(PL+1,1); primes=malloc(sizeof(u32)*PL); nprimes=0;
    for(u32 i=2;i<=PL;i++){ if(!c[i]){ primes[nprimes++]=i; for(u64 j=(u64)i*i;j<=PL;j+=i) c[j]=1; } } free(c); }
  u64 total_rec=0, total_heavy=0, total_ext=0, total_ext4=0;
  #pragma omp parallel reduction(+:total_rec,total_heavy,total_ext,total_ext4)
  {
    size_t cap=1<<22; rec *R=malloc(cap*sizeof(rec)); size_t tcap=1<<20; rec *T=malloc(2*tcap*sizeof(rec));
    unsigned char *cntb=malloc((size_t)1<<HB); u64 *divs=malloc(sizeof(u64)*(1<<20)); u64 *edv=malloc(sizeof(u64)*(1<<21));
    u32 *Lhead=malloc(sizeof(u32)*(Xmax+3)); u32 *pos=malloc(sizeof(u32)*(Xmax+3)); size_t Lcap=1<<20; u32 *Litems=malloc(sizeof(u32)*Lcap);
    #pragma omp for schedule(dynamic,1)
    for(u32 X1=lo;X1<=hi;X1++){
      size_t n=0; memset(cntb,0,(size_t)1<<HB);
      for(u32 X2=X1+1;X2<=Xmax;X2++){
        u32 u=X2-X1, v=X2+X1; u32 p[32]; int e[32]; int k=0; u64 limit; int scale; u64 Dp;
        // X2^2 - X1^2 = u*v = G*H with G < H of equal parity, G = Y2-Y1, H = Y2+Y1, and G < u (so that Y1 > X1)
        if((u&1)==0){ k=fact(u/2,p,e,0); k=fact(v/2,p,e,k); limit=u/2; scale=2; Dp=(u64)(u/2)*(v/2); }
        else { k=fact(u,p,e,0); k=fact(v,p,e,k); limit=u; scale=1; Dp=(u64)u*v; }
        u64 *d=divs; size_t nd=1; d[0]=1;   // divisors of Dp below limit
        for(int i=0;i<k;i++){ size_t m=nd; u64 pw=1;
          for(int j=0;j<e[i];j++){ pw*=p[i]; if(pw>=limit) break;
            for(size_t t=0;t<m;t++){ u64 val=d[t]*pw; if(val<limit) d[nd++]=val; } } }
        if(n+nd>cap){ cap=2*(n+nd); R=realloc(R,cap*sizeof(rec)); }
        for(size_t t=0;t<nd;t++){ u64 g=d[t]; u64 h=Dp/g;
          u64 Y1=(scale==2)?(h-g):((h-g)/2);
          if(Y1>YMAX) continue;                 // keeps b below 9e18
          u64 b=Y1*Y1-(u64)X1*X1;
          R[n].b=b; R[n].x=X2; n++; unsigned char *c=&cntb[hsh(b)]; if(*c<255) (*c)++; }
      }
      total_rec+=n;
      size_t m=0;                               // keep the b's that can have >= MINP partners
      for(size_t i=0;i<n;i++) if(cntb[hsh(R[i].b)]>=MINP) R[m++]=R[i];
      if(m>tcap){ tcap=2*m; T=realloc(T,2*tcap*sizeof(rec)); }
      rec *A=T, *Bf=T+tcap; memcpy(A,R,m*sizeof(rec)); radix(A,Bf,m);
      size_t nh=0; size_t *hs=NULL,*hl=NULL; size_t hcap=0;   // "heavy" b: a run of >= MINP records
      for(size_t i=0;i<m;){ size_t j=i; while(j<m && A[j].b==A[i].b) j++;
        if(j-i>=(size_t)MINP){ if(nh==hcap){ hcap=hcap?2*hcap:1024; hs=realloc(hs,hcap*sizeof(size_t)); hl=realloc(hl,hcap*sizeof(size_t)); }
          hs[nh]=i; hl[nh]=j-i; nh++; }
        i=j; }
      total_heavy+=nh;
      if(nh>=(size_t)MINB){
        memset(Lhead,0,sizeof(u32)*(Xmax+3));   // partner -> list of heavy b's
        size_t I=0; for(size_t h=0;h<nh;h++){ I+=hl[h]; for(size_t t=0;t<hl[h];t++) Lhead[A[hs[h]+t].x+1]++; }
        for(u32 x=0;x<=Xmax+1;x++) Lhead[x+1]+=Lhead[x];
        if(I>Lcap){ Lcap=2*I; Litems=realloc(Litems,sizeof(u32)*Lcap); }
        memcpy(pos,Lhead,sizeof(u32)*(Xmax+3));
        for(size_t h=0;h<nh;h++) for(size_t t=0;t<hl[h];t++){ u32 x=A[hs[h]+t].x; Litems[pos[x]++]=(u32)h; }
        int *cnt=calloc(nh,sizeof(int)); u32 *touched=malloc(sizeof(u32)*nh); u32 *J=malloc(sizeof(u32)*nh);
        for(size_t i=0;i<nh;i++){ size_t nt=0;
          for(size_t t=0;t<hl[i];t++){ u32 x=A[hs[i]+t].x;
            for(u32 q=Lhead[x];q<Lhead[x+1];q++){ u32 j=Litems[q]; if(j>i){ if(cnt[j]++==0) touched[nt++]=j; } } }
          size_t nj=0; for(size_t t=0;t<nt;t++){ if(cnt[touched[t]]>=MINP) J[nj++]=touched[t]; cnt[touched[t]]=0; }
          if(nj+1<(size_t)MINB) continue;
          // depth-first search over sets of heavy b's containing i with >= MINP common partners
          static __thread u32 com[8][4096]; size_t nc[8]; u32 sel[8];
          size_t li=hl[i]; if(li>4096) li=4096; for(size_t t=0;t<li;t++) com[0][t]=A[hs[i]+t].x; nc[0]=li; sel[0]=(u32)i;
          for(size_t a=1;a<nj;a++){ u32 key=J[a]; size_t b2=a; while(b2>0 && J[b2-1]>key){ J[b2]=J[b2-1]; b2--; } J[b2]=key; }
          int depth=0; size_t idx[8]; idx[0]=0;
          while(depth>=0){
            if(idx[depth]>=nj){ depth--; continue; }
            u32 j=J[idx[depth]++];
            size_t a=0,b2=0,c=0;
            while(a<nc[depth] && b2<hl[j]){ u32 xa=com[depth][a], xb=A[hs[j]+b2].x;
              if(xa==xb){ com[depth+1][c++]=xa; a++; b2++; } else if(xa<xb) a++; else b2++; }
            if(c<(size_t)MINP) continue;
            nc[depth+1]=c; sel[depth+1]=j;
            int nbs=depth+2;
            if(nbs>=MINB){ u64 bl[8]; for(int s=0;s<nbs;s++) bl[s]=A[hs[sel[s]]].b; u64 out[64];
              int cx=extend(X1,bl,nbs,edv,out,64); if(nbs==MINB) total_ext++; else total_ext4++;
              if(cx>=EXTMIN){
                #pragma omp critical
                { printf("EXT nb=%d nx=%d X:",nbs,cx); for(int t=0;t<cx && t<64;t++) printf(" %llu",out[t]);
                  printf(" | b:"); for(int s=0;s<nbs;s++) printf(" %llu",bl[s]); printf("\n"); fflush(stdout); } }
              if(cx<EXTMIN) continue;            // a larger set of columns has no more rows
            }
            if(depth+1<6){ idx[depth+1]=idx[depth]; depth++; }
          }
        }
        free(cnt); free(touched); free(J);
      }
      free(hs); free(hl);
      if(X1%1000==0){
        #pragma omp critical
        { fprintf(stderr,"X1=%u records=%zu kept=%zu heavy=%zu\n",X1,n,m,nh); fflush(stderr); }
      }
    }
  }
  fprintf(stderr,"done X1=%u..%u Xmax=%u records=%llu heavy=%llu sets_of_%d_columns=%llu larger_sets=%llu\n",
          lo,hi,Xmax,total_rec,total_heavy,MINB,total_ext,total_ext4);
  return 0;
}
