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
//      rows come from the factorisations of one b; see extend()).  If there are at least 5 rows it prints a line
//          EXT nb=3 nx=<rows> X: ... | b: ...
//   4. The same for every set of 4 columns sharing X_1, X_2, X_3:  a printed line "EXT nb=4 nx>=5"
//      would be a 5 by 5 grid (four integers with five common factor differences), and
//      "nb=4 nx>=6" or "nb=5 nx>=5" would settle the case k = 5 of problem 885.
//
// So the search is complete for grids having three rows <= Xmax (the remaining rows and all
// columns are unrestricted, apart from b < 9e18).
//
// Build: gcc -O2 -fopenmp -o grid_search grid_search.c -lm
// Usage: ./grid_search X1lo X1hi Xmax [MINB EXTMIN]   (defaults 3 5: sets of >= 3 columns, >= 5 rows)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <omp.h>
typedef unsigned long long u64; typedef unsigned int u32; typedef unsigned __int128 u128;
typedef struct { u64 b; u32 x; u32 hk; } rec;   // hk: 32-bit hash of b, the sort key
typedef struct { u32 p, end, h; } pe;           // one (partner, heavy b) incidence
static u32 *spf; static u32 Xmax; static int MINB=3, EXTMIN=5; static const u64 YMAX=3000000000ULL;
#define MINP 2      /* rows in the box besides X1 */
#define KMAX 4096   /* columns of one row triple */
#define HB 24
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
static inline u64 isqrt64(u64 n){ long double r=sqrtl((long double)n); u64 y=(u64)r;
  while(y*y>n) y--;
  while((y+1)*(y+1)<=n && (y+1)*(y+1)>y*y) y++;
  return y; }
static inline u64 gcd64(u64 a, u64 b){ while(b){ u64 t=a%b; a=b; b=t; } return a; }
// All X >= 0 with X^2 + b[j] a square for every j.  X1 < X2 are two known rows with X2 <= Xmax.
// Each b is factored through the identity (g = Y2-Y1 = g1*g2 with g1 | X2-X1, g2 | X2+X1,
// u' = (X2-X1)/g1, v' = (X2+X1)/g2):   4b = (u'-g2)(v'+g1)(u'+g2)(v'-g1),  all four factors <= 2*Xmax.
// The rows are then read off the factorisations of the b with the fewest divisors.  Returns the count.
static int extend(u64 X1, u64 X2, const u64 *b, int nb, u64 *dv, u64 *out, int maxout){
  u32 bp[8][40]; int be[8][40]; int bk[8]; int m=0; u64 bestd=~0ULL;
  for(int j=0;j<nb;j++){
    u64 Y1=isqrt64(b[j]+X1*X1), Y2=isqrt64(b[j]+X2*X2); u64 g=Y2-Y1, u=X2-X1, v=X2+X1;
    u64 g1=gcd64(g,u), g2=g/g1, up=u/g1, vp=v/g2;
    u32 F[4]={(u32)(up-g2),(u32)(vp+g1),(u32)(up+g2),(u32)(vp-g1)};
    int k=0; for(int f=0;f<4;f++) k=fact(F[f],bp[j],be[j],k);
    u64 nd=1; for(int i=0;i<k;i++){ if(bp[j][i]==2) be[j][i]-=2; nd*=(u64)(be[j][i]+1); }
    bk[j]=k; if(nd<bestd){ bestd=nd; m=j; } }
  size_t nd=1; dv[0]=1; u64 B=b[m];
  for(int i=0;i<bk[m];i++){ size_t mm=nd; u64 pw=1; for(int j=0;j<be[m][i];j++){ pw*=bp[m][i]; for(size_t s=0;s<mm;s++) dv[nd++]=dv[s]*pw; } }
  int cnt=0;
  for(size_t s=0;s<nd;s++){ u64 g=dv[s]; u64 h=B/g; if(g>h) continue; if((h-g)&1) continue; u64 X=(h-g)/2;
    int ok=1; for(int j=0;j<nb && ok;j++){ if(j==m) continue; if(!issq128((u128)X*X+b[j])) ok=0; }
    if(ok){ if(cnt<maxout) out[cnt]=X; cnt++; } }
  return cnt; }
// Stable sort by the hash hk (3 passes of 11 bits), then equal b's are made adjacent.
// Returns the array (a or t) that holds the result.
static rec *sort_by_b(rec *a, rec *t, size_t n){
  for(int pass=0;pass<3;pass++){ size_t c[2049]; memset(c,0,sizeof(c)); int sh=11*pass;
    for(size_t i=0;i<n;i++) c[((a[i].hk>>sh)&0x7FF)+1]++;
    for(int i=0;i<2048;i++) c[i+1]+=c[i];
    for(size_t i=0;i<n;i++) t[c[(a[i].hk>>sh)&0x7FF]++]=a[i];
    rec *s=a; a=t; t=s; }
  for(size_t i=0;i<n;){ size_t j=i+1; int mixed=0;
    while(j<n && a[j].hk==a[i].hk){ if(a[j].b!=a[i].b) mixed=1; j++; }
    if(mixed) for(size_t p=i+1;p<j;p++){ rec key=a[p]; size_t q=p;     // stable insertion sort by b
      while(q>i && a[q-1].b>key.b){ a[q]=a[q-1]; q--; } a[q]=key; }
    i=j; }
  return a; }
int main(int argc,char**argv){
  if(argc<4){ fprintf(stderr,"usage: grid_search X1lo X1hi Xmax [MINB EXTMIN]\n"); return 1; }
  u32 lo=atoi(argv[1]), hi=atoi(argv[2]); Xmax=atoi(argv[3]);
  if(argc>4) MINB=atoi(argv[4]);
  if(argc>5) EXTMIN=atoi(argv[5]);
  if(hi>Xmax) hi=Xmax;
  u32 S=2*Xmax+2; spf=calloc(S+1,sizeof(u32));
  for(u32 i=2;i<=S;i++) if(!spf[i]) for(u32 j=i;j<=S;j+=i) if(!spf[j]) spf[j]=i;
  u64 total_rec=0, total_heavy=0, total_ext=0, total_ext4=0;
  #pragma omp parallel reduction(+:total_rec,total_heavy,total_ext,total_ext4)
  {
    size_t cap=1<<22; rec *R=malloc(cap*sizeof(rec)); size_t tcap=1<<20; rec *T=malloc(tcap*sizeof(rec));
    unsigned char *cntb=malloc((size_t)1<<HB); u64 *divs=malloc(sizeof(u64)*(1<<20)); u64 *edv=malloc(sizeof(u64)*(1<<21));
    u32 *Lhead=malloc(sizeof(u32)*(Xmax+3)); u32 *pos=malloc(sizeof(u32)*(Xmax+3)); size_t Lcap=1<<20; pe *Litems=malloc(sizeof(pe)*Lcap);
    u32 *PL=malloc(sizeof(u32)*Lcap); size_t ocap=1<<18; u32 *off=malloc(sizeof(u32)*ocap);
    unsigned short *cy=calloc(Xmax+3,sizeof(unsigned short)); u32 *touched=malloc(sizeof(u32)*(Xmax+3)); u64 *grp=malloc(sizeof(u64)*KMAX);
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
          u64 hb=b*0x9E3779B97F4A7C15ULL; R[n].b=b; R[n].x=X2; R[n].hk=(u32)(hb>>32); n++;
          unsigned char *c=&cntb[hb>>(64-HB)]; if(*c<255) (*c)++; }
      }
      total_rec+=n;
      size_t m=0;                               // keep the b's that can have >= MINP partners
      for(size_t i=0;i<n;i++) if(cntb[R[i].hk>>(32-HB)]>=MINP) R[m++]=R[i];
      if(m>tcap){ tcap=2*m; T=realloc(T,tcap*sizeof(rec)); }
      rec *A=sort_by_b(R,T,m);
      size_t nh=0; size_t *hs=NULL,*hl=NULL; size_t hcap=0;   // "heavy" b: a run of >= MINP records
      for(size_t i=0;i<m;){ size_t j=i; while(j<m && A[j].b==A[i].b) j++;
        if(j-i>=(size_t)MINP){ if(nh==hcap){ hcap=hcap?2*hcap:1024; hs=realloc(hs,hcap*sizeof(size_t)); hl=realloc(hl,hcap*sizeof(size_t)); }
          hs[nh]=i; hl[nh]=j-i; nh++; }
        i=j; }
      total_heavy+=nh;
      if(nh>=(size_t)MINB){
        // Compact copy of the partner lists: PL[off[h] .. off[h+1]) are the partners of heavy b number h.
        size_t I=0; for(size_t h=0;h<nh;h++) I+=hl[h];
        if(I+1>Lcap){ Lcap=2*(I+1); Litems=realloc(Litems,sizeof(pe)*Lcap); PL=realloc(PL,sizeof(u32)*Lcap); }
        if(nh+1>ocap){ ocap=2*(nh+1); off=realloc(off,sizeof(u32)*ocap); }
        memset(Lhead,0,sizeof(u32)*(Xmax+3));   // partner -> list of (heavy b, position of the partner in its list)
        { size_t o=0; for(size_t h=0;h<nh;h++){ off[h]=(u32)o; for(size_t t=0;t<hl[h];t++){ u32 x=A[hs[h]+t].x; PL[o++]=x; Lhead[x+1]++; } } off[nh]=(u32)o; }
        for(u32 x=0;x<=Xmax+1;x++) Lhead[x+1]+=Lhead[x];
        memcpy(pos,Lhead,sizeof(u32)*(Xmax+3));
        for(size_t h=0;h<nh;h++) for(u32 o=off[h];o<off[h+1];o++){ pe *e=&Litems[pos[PL[o]]++]; e->p=o; e->end=off[h+1]; e->h=(u32)h; }
        // Row triples (X1, x, y) with >= MINB common columns: for every partner x count, for every
        // larger partner y, the heavy b's that contain both.
        for(u32 x=X1+1;x<=Xmax;x++){ u32 q0=Lhead[x], q1=Lhead[x+1]; if(q1-q0<(u32)MINB) continue;
          size_t nt=0;
          for(u32 q=q0;q<q1;q++){ u32 e=Litems[q].end;
            for(u32 o=Litems[q].p+1;o<e;o++){ u32 y=PL[o]; if(cy[y]++==0) touched[nt++]=y; } }
          for(size_t tt=0;tt<nt;tt++){ u32 y=touched[tt]; u32 k=cy[y]; cy[y]=0; if(k<(u32)MINB) continue;
            // the k common columns of the rows X1, x, y
            size_t kk=0;
            for(u32 q=q0;q<q1 && kk<KMAX;q++){ u32 e=Litems[q].end;
              for(u32 o=Litems[q].p+1;o<e;o++){ u32 z=PL[o]; if(z>y) break; if(z==y){ grp[kk++]=A[hs[Litems[q].h]].b; break; } } }
            // every set of MINB columns of this group, then larger sets while there are >= EXTMIN rows
            int sel[8]; u64 bl[8]; u64 out[64]; int depth=0; sel[0]=-1;
            while(depth>=0){
              sel[depth]++;
              if((size_t)sel[depth]>=kk){ depth--; continue; }
              bl[depth]=grp[sel[depth]];
              int nbs=depth+1;
              if(nbs<MINB){ sel[depth+1]=sel[depth]; depth++; continue; }
              int cx=extend(X1,x,bl,nbs,edv,out,64); if(nbs==MINB) total_ext++; else total_ext4++;
              if(cx>=EXTMIN){
                #pragma omp critical
                { printf("EXT nb=%d nx=%d X:",nbs,cx); for(int q=0;q<cx && q<64;q++) printf(" %llu",out[q]);
                  printf(" | b:"); for(int q=0;q<nbs;q++) printf(" %llu",bl[q]); printf("\n"); fflush(stdout); }
                if(nbs<7){ sel[depth+1]=sel[depth]; depth++; }   // try one more column
              }
            }
          }
        }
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
