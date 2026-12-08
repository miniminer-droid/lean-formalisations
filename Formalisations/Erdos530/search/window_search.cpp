// Erdos Problem 530: search for sets of N integers 0 = x_0 < x_1 < ... < x_{N-1} <= W which
// contain NO Sidon subset of size K.
//
//   g++ -O2 -o window_search window_search.cpp
//   ./window_search N K W [maxprint]
//
// The sets are built from left to right; for each partial set all its Sidon subsets are kept
// (with the bit set of their pairwise sums), and a new largest element is rejected as soon as it
// completes a Sidon subset of size K.  This is evidence only: nothing in the Lean proofs depends
// on this program, and it says nothing about sets outside the window {0, ..., W}.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int N,K,W; long long found=0,maxprint=5,nodes=0;
const int NW=4; // bits for sums up to 2W < 256
struct BS{ u64 w[NW]; };
static inline bool inter(const BS&a,const BS&b){ for(int i=0;i<NW;i++) if(a.w[i]&b.w[i]) return true; return false; }
struct Sub{ BS elems; BS sums; };   // elems: bitset of elements (values), sums: bitset of pairwise sums incl doubles
static inline BS shiftl(const BS&a,int x){ BS r; int ws=x>>6,bs=x&63; for(int i=NW-1;i>=0;i--){ u64 v=0; if(i-ws>=0){ v=a.w[i-ws]<<bs; if(bs&&i-ws-1>=0) v|=a.w[i-ws-1]>>(64-bs);} r.w[i]=v;} return r; }
vector<vector<vector<Sub>>> lev; vector<int> cur;
void rec(int depth,int lo){
    nodes++;
    if(depth==N){ found++; if(found<=maxprint){ printf("FOUND:"); for(int x:cur)printf(" %d",x); printf("\n"); fflush(stdout);} return; }
    for(int x=lo;x<=W-(N-1-depth);x++){
        auto &L=lev[depth]; auto &Nx=lev[depth+1];
        bool bad=false;
        for(auto &s:L[K-1]){ BS sh=shiftl(s.elems,x); if(!inter(sh,s.sums)){bad=true;break;} }
        if(bad) continue;
        for(int t=0;t<K;t++) Nx[t]=L[t];
        for(int t=K-2;t>=0;t--) for(auto &s:L[t]){
            BS sh=shiftl(s.elems,x);
            if(!inter(sh,s.sums)){ Sub n=s; n.elems.w[x>>6]|=1ULL<<(x&63); for(int i=0;i<NW;i++) n.sums.w[i]|=sh.w[i]; int d=2*x; n.sums.w[d>>6]|=1ULL<<(d&63); Nx[t+1].push_back(n);} }
        cur.push_back(x); rec(depth+1,x+1); cur.pop_back();
        if(found>=maxprint) return;
    }
}
int main(int argc,char**argv){
    N=atoi(argv[1]);K=atoi(argv[2]);W=atoi(argv[3]); if(argc>4)maxprint=atoll(argv[4]);
    if(2*W>=64*NW){fprintf(stderr,"W too large\n");return 1;}
    lev.assign(N+2,vector<vector<Sub>>(K+1));
    Sub e; memset(&e,0,sizeof e); lev[0][0].push_back(e);
    // first element fixed to 0
    {
        auto &L=lev[0]; auto &Nx=lev[1]; for(int t=0;t<K;t++) Nx[t]=L[t];
        Sub n=e; n.elems.w[0]|=1; n.sums.w[0]|=1; Nx[1].push_back(n);
        cur.push_back(0); rec(1,1); cur.pop_back();
    }
    printf("N=%d K=%d W=%d: found %lld%s (nodes %lld)\n",N,K,W,found,found>=maxprint?"+":"",nodes);
}
