// Erdos Problem 963: search for sets of n positive integers (optionally all odd), with largest
// element at most W, which contain NO k+1 numbers free of signed relations (no dissociated
// (k+1)-subset).
//
//   g++ -O2 -o extremal_search extremal_search.cpp
//   ./extremal_search n k W odd [maxprint]
//
// Examples (results quoted in the README; none of this is checked in Lean):
//   ./extremal_search 13 4 20 0   finds only {1,...,10,12,13,15}
//   ./extremal_search 14 5 45 1   finds only {1,3,...,23,27,29}
//   ./extremal_search 15 5 75 1   finds nothing: among any 15 odd numbers up to 75 there are 6
//                                 with no relation (about 7 minutes)
//
// Depth-first search over increasing sequences.  For the current prefix the program keeps every
// dissociated subset with at most k elements together with the set of all its signed sums (a
// bitset); a new element x extends such a subset exactly when x is not one of its signed sums.
// A prefix is abandoned as soon as it contains a dissociated (k+1)-subset.
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long u64;
int n,K,W,ODD,S,NW; long long found=0, maxprint=20, nodes=0;
struct BS{ vector<u64> w; };
static inline bool testbit(const u64* w,int i){return (w[i>>6]>>(i&63))&1ULL;}
// level storage: for each depth, lists of dissociated t-subsets (t=1..K) as span bitsets
struct Level{ vector<vector<u64>> spans[8]; };
vector<Level> lev; vector<int> cur;
void shl(const u64* a,u64* out,int x){ // out |= a << x
    int ws=x>>6, bs=x&63;
    for(int i=NW-1;i>=ws;i--){ u64 v=a[i-ws]<<bs; if(bs&&i-ws-1>=0) v|=a[i-ws-1]>>(64-bs); out[i]|=v; }
}
void shr(const u64* a,u64* out,int x){
    int ws=x>>6, bs=x&63;
    for(int i=0;i+ws<NW;i++){ u64 v=a[i+ws]>>bs; if(bs&&i+ws+1<NW) v|=a[i+ws+1]<<(64-bs); out[i]|=v; }
}
int best=0;
void rec(int depth,int lo){
    nodes++;
    if(depth==n){ found++; if(found<=maxprint){ printf("FOUND:"); for(int x:cur)printf(" %d",x); printf("\n"); fflush(stdout);} return; }
    int step=ODD?2:1;
    for(int x=lo;x<=W-(n-1-depth)*step;x+=step){
        // build level depth+1 from level depth by adding x
        Level& L=lev[depth]; Level& M=lev[depth+1];
        bool bad=false;
        for(int t=1;t<=K;t++) M.spans[t]=L.spans[t];
        // singleton {x}
        { vector<u64> sp(NW,0); sp[(S)>>6]|=1ULL<<((S)&63); sp[(S+x)>>6]|=1ULL<<((S+x)&63); sp[(S-x)>>6]|=1ULL<<((S-x)&63); M.spans[1].push_back(sp); }
        for(int t=1;t<=K && !bad;t++){
            for(auto& sp:L.spans[t]){
                if(testbit(sp.data(),S+x)) continue; // x in span: not dissociated
                if(t==K){ bad=true; break; }
                vector<u64> ns(sp); shl(sp.data(),ns.data(),x); shr(sp.data(),ns.data(),x);
                M.spans[t+1].push_back(ns);
            }
        }
        if(bad) continue;
        cur.push_back(x);
        if(depth+1>best){best=depth+1; fprintf(stderr,"depth %d:",best); for(int y:cur)fprintf(stderr," %d",y); fprintf(stderr,"\n");}
        rec(depth+1,x+step);
        cur.pop_back();
    }
}
int main(int argc,char**argv){
    n=atoi(argv[1]);K=atoi(argv[2]);W=atoi(argv[3]);ODD=atoi(argv[4]); if(argc>5)maxprint=atoll(argv[5]);
    int minfirst=1, maxfirst=W; if(argc>6)minfirst=atoi(argv[6]); if(argc>7)maxfirst=atoi(argv[7]);
    S=(K+1)*W+1; NW=(2*S+1+63)/64;
    lev.resize(n+2);
    int step=ODD?2:1;
    // first element loop handled by rec with lo=minfirst, but restrict first element <= maxfirst
    // (do it manually)
    for(int x=minfirst;x<=maxfirst && x<=W-(n-1)*step;x+=step){
        if(ODD && x%2==0) continue;
        Level& M=lev[1]; for(int t=1;t<=K;t++) M.spans[t].clear();
        vector<u64> sp(NW,0); sp[(S)>>6]|=1ULL<<((S)&63); sp[(S+x)>>6]|=1ULL<<((S+x)&63); sp[(S-x)>>6]|=1ULL<<((S-x)&63); M.spans[1].push_back(sp);
        cur.assign(1,x); rec(1,x+step);
    }
    printf("n=%d k=%d W=%d odd=%d: found %lld (nodes %lld)\n",n,K,W,ODD,found,nodes);
}
