// Erdos Problem 201: search for a case tree proving that every strictly increasing configuration
// x_0 < x_1 < ... < x_{N-1} of real numbers contains k points with no three in arithmetic
// progression.
//
//   g++ -O2 -o tree_search tree_search.cpp
//   ./tree_search N k L c symroot out.txt
//
// A node of the tree is a k-subset of the indices.  For each triple (a, b, c) of the subset which
// can be an arithmetic progression in the configurations still possible (x_a + x_c = 2 x_b), the
// node has a child in which that equation is assumed.  The configurations satisfying the equations
// so far form a cone; it is kept by its extreme rays, in the coordinates given by the gaps
// x_{t+1} - x_t.  A triple needs no child when its form is of one sign on the cone.
//
// The subset at a node is the one with the fewest triples needing a child, ties broken by a
// one-step lookahead; results are memoised by cone.
//   L, c     : on the top L levels, c candidate subsets are tried and the smallest tree is kept
//              (0 1 = plain heuristic)
//   symroot=1: all mirror-symmetric root subsets are tried, and for each pair of root triples
//              exchanged by the mirror map (a, b, c) -> (N-1-c, N-1-b, N-1-a) only the smaller
//              of the two subtrees is kept
//
// Output with symroot=0: the line "TREE", then the nodes in preorder, one line "mask cmask" per
// node: mask is the bit mask of the subset, and bit j of cmask says whether the j-th triple of the
// subset (in lexicographic order) has a child.  Output with symroot=1: "ROOT mask", then for each
// kept root triple a line "CHILD a b c" followed by its subtree in the same format.
// The search is deterministic.  The output is turned into Lean by gen_lean.py, and it is the Lean
// kernel, not this program, that checks the tree.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int N,K,D; int LEV=0,CAND=1,SYMROOT=0;
typedef vector<ll> Vec;
struct Rel{ vector<int> pts; Vec v; };
vector<Rel> rels; vector<vector<int>> subsets; vector<vector<int>> subrel; map<vector<int>,int> relid3;
ll gcdll(ll a,ll b){a=llabs(a);b=llabs(b);while(b){ll t=a%b;a=b;b=t;}return a;}
void norm(Vec&v){ll g=0;for(ll x:v)g=gcdll(g,x);if(g>1)for(ll&x:v)x/=g;}
ll dot(const Vec&a,const Vec&b){ll s=0;for(int i=0;i<D;i++)s+=a[i]*b[i];return s;}
typedef vector<Vec> Cone;
Cone cut(const Cone&gens,const Vec&h){
    int n=gens.size(); vector<ll> val(n); vector<unsigned> zs(n);
    for(int i=0;i<n;i++){val[i]=dot(gens[i],h);unsigned m=0;for(int t=0;t<D;t++)if(gens[i][t]==0)m|=1u<<t;zs[i]=m;}
    set<Vec> out;
    for(int i=0;i<n;i++)if(val[i]==0)out.insert(gens[i]);
    for(int p=0;p<n;p++)if(val[p]>0)for(int q=0;q<n;q++)if(val[q]<0){
        unsigned common=zs[p]&zs[q]; bool adj=true;
        for(int r=0;r<n;r++){if(r==p||r==q)continue; if((common&~zs[r])==0){adj=false;break;}}
        if(adj){Vec w(D);for(int t=0;t<D;t++)w[t]=(-val[q])*gens[p][t]+val[p]*gens[q][t];norm(w);out.insert(w);}
    }
    return Cone(out.begin(),out.end());
}
int status(const Cone&gens,const Vec&h){
    bool pos=false,neg=false;
    for(auto&g:gens){ll v=dot(g,h);if(v>0)pos=true;else if(v<0)neg=true;if(pos&&neg)return 1;}
    if(!pos&&!neg)return 2; return 0;
}
struct Node{int subset; vector<int> ch; long cmask=0; vector<int> chrel;};
vector<Node> pool;                 // nodes of trees under the default policy (memoised by cone)
map<Cone,pair<int,ll>> memo;       // cone -> (node id, tree size)
mt19937 rng(12345);
// candidate subsets for a cone, best first: (f, lookahead score)
vector<int> candidates(const Cone&gens,vector<char>&st,int want){
    int R=rels.size(); st.assign(R,0);
    for(int r=0;r<R;r++)st[r]=status(gens,rels[r].v);
    vector<pair<int,int>> fs;
    int bestf=1<<30;
    for(int s=0;s<(int)subsets.size();s++){
        int f=0;bool sat=false;
        for(int r:subrel[s]){if(st[r]==2){sat=true;break;}if(st[r]==1)f++;}
        if(sat)continue; fs.push_back({f,s}); bestf=min(bestf,f);
    }
    if(fs.empty()){fprintf(stderr,"SAT\n");exit(1);}
    vector<int> cands;
    if(bestf==0){for(auto&p:fs)if(p.first==0){cands.push_back(p.second);break;}return cands;}
    for(auto&p:fs)if(p.first==bestf)cands.push_back(p.second);
    if(cands.size()>40){shuffle(cands.begin(),cands.end(),rng);cands.resize(40);}
    if(want>1&&(int)cands.size()<want){vector<int> more;for(auto&p:fs)if(p.first==bestf+1)more.push_back(p.second);
        shuffle(more.begin(),more.end(),rng);for(int s:more){if((int)cands.size()>=want)break;cands.push_back(s);}}
    vector<pair<ll,int>> sc;
    for(int s:cands){
        ll v=0;
        for(int r:subrel[s])if(st[r]==1){Cone c=cut(gens,rels[r].v);
            int cnt=0;for(int q=0;q<R;q++)if(st[q]==1&&status(c,rels[q].v)==1)cnt++;
            v+=cnt;}
        sc.push_back({v,s});
    }
    stable_sort(sc.begin(),sc.end());
    vector<int> res;for(auto&p:sc){res.push_back(p.second);if((int)res.size()>=want)break;}
    return res;
}
// default policy, memoised; returns (node id, size)
pair<int,ll> solve0(const Cone&gens){
    auto it=memo.find(gens); if(it!=memo.end())return it->second;
    vector<char> st; vector<int> c=candidates(gens,st,1); int best=c[0];
    Node nd; nd.subset=best; ll size=1;
    for(int j=0;j<(int)subrel[best].size();j++){int r=subrel[best][j];if(st[r]==1){auto pr=solve0(cut(gens,rels[r].v));nd.ch.push_back(pr.first);nd.cmask|=1L<<j;size+=pr.second;}}
    pool.push_back(nd); int id=pool.size()-1; memo[gens]={id,size}; return {id,size};
}
bool symmetric(int s){long m=0;for(int p:subsets[s])m|=1L<<p;long mm=0;for(int p:subsets[s])mm|=1L<<(N-1-p);return m==mm;}
int mirrorrel(int r){vector<int> p=rels[r].pts;vector<int> q={N-1-p[2],N-1-p[1],N-1-p[0]};return relid3[q];}
// optimised policy for the top levels; returns (node id, size); skip marks children omitted by symmetry
pair<int,ll> solveopt(const Cone&gens,int depth){
    if(depth>=LEV)return solve0(gens);
    vector<char> st; vector<int> cands;
    if(depth==0&&SYMROOT){int R=rels.size();st.assign(R,0);for(int r=0;r<R;r++)st[r]=status(gens,rels[r].v);
        for(int s=0;s<(int)subsets.size();s++)if(symmetric(s))cands.push_back(s);}
    else cands=candidates(gens,st,CAND);
    ll bs=-1;int bc=-1;
    for(int s:cands){
        ll size=1;
        if(depth==0&&SYMROOT){
            for(int r:subrel[s]){int m=mirrorrel(r); if(m<r)continue; // handle pair (r,m) once
                ll a=solve0(cut(gens,rels[r].v)).second, b=solve0(cut(gens,rels[m].v)).second; size+=min(a,b);}
        } else for(int r:subrel[s])if(st[r]==1)size+=solve0(cut(gens,rels[r].v)).second;
        if(depth==0){fprintf(stderr,"root candidate");for(int p:subsets[s])fprintf(stderr," %d",p);fprintf(stderr," size %lld\n",size);}
        if(bs<0||size<bs){bs=size;bc=s;}
    }
    Node nd; nd.subset=bc; ll size=1;
    if(depth==0&&SYMROOT){
        for(int r:subrel[bc]){int m=mirrorrel(r); if(m<r){continue;}
            ll a=solve0(cut(gens,rels[r].v)).second, b=solve0(cut(gens,rels[m].v)).second;
            // keep the smaller of the pair in the slot of r (the first of the pair); record which one by sign trick
            if(a<=b){auto pr=solveopt(cut(gens,rels[r].v),1);nd.ch.push_back(pr.first);nd.chrel.push_back(r);size+=pr.second;fprintf(stderr,"pair rel %d/%d: keep first, size %lld\n",r,m,pr.second);}
            else{auto pr=solveopt(cut(gens,rels[m].v),1);nd.ch.push_back(pr.first);nd.chrel.push_back(m);size+=pr.second;fprintf(stderr,"pair rel %d/%d: keep mirror, size %lld\n",r,m,pr.second);}
        }
    } else for(int j=0;j<(int)subrel[bc].size();j++){int r=subrel[bc][j];if(st[r]==1){auto pr=solveopt(cut(gens,rels[r].v),depth+1);nd.ch.push_back(pr.first);nd.cmask|=1L<<j;size+=pr.second;}}
    pool.push_back(nd); return {(int)pool.size()-1,size};
}
FILE*out; ll written=0;
void emit(int id){
    Node&nd=pool[id]; long m=0;for(int p:subsets[nd.subset])m|=1L<<p;
    fprintf(out,"%ld %ld\n",m,nd.cmask); written++;
    for(int c:nd.ch)emit(c);
}
void emitroot(int id){
    Node&nd=pool[id];
    if(!SYMROOT){fprintf(out,"TREE\n");emit(id);return;}
    long m=0;for(int p:subsets[nd.subset])m|=1L<<p;
    fprintf(out,"ROOT %ld\n",m); written++;
    for(size_t i=0;i<nd.ch.size();i++){auto&p=rels[nd.chrel[i]].pts;fprintf(out,"CHILD %d %d %d\n",p[0],p[1],p[2]);emit(nd.ch[i]);}
}
int main(int argc,char**argv){
    N=atoi(argv[1]);K=atoi(argv[2]);D=N-1; LEV=atoi(argv[3]); CAND=atoi(argv[4]); SYMROOT=atoi(argv[5]);
    for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b+1;c<N;c++){
        Rel r;r.pts={a,b,c};r.v.assign(D,0);for(int t=a;t<b;t++)r.v[t]=-1;for(int t=b;t<c;t++)r.v[t]=1;
        relid3[r.pts]=rels.size();rels.push_back(r);}
    vector<int> idx(K);iota(idx.begin(),idx.end(),0);
    while(true){
        subsets.push_back(idx);
        vector<int> rl;
        for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)for(int l=j+1;l<K;l++)rl.push_back(relid3[{idx[i],idx[j],idx[l]}]);
        subrel.push_back(rl);
        int i=K-1;while(i>=0&&idx[i]==N-K+i)i--; if(i<0)break; idx[i]++;for(int j=i+1;j<K;j++)idx[j]=idx[j-1]+1;
    }
    Cone gens;for(int t=0;t<D;t++){Vec v(D,0);v[t]=1;gens.push_back(v);}
    sort(gens.begin(),gens.end());
    auto pr=solveopt(gens,0);
    fprintf(stderr,"DONE N=%d K=%d L=%d c=%d symroot=%d: tree size %lld (memo cones %zu)\n",N,K,LEV,CAND,SYMROOT,pr.second,memo.size());
    if(argc>6){out=fopen(argv[6],"w");emitroot(pr.first);fclose(out);fprintf(stderr,"written %lld nodes\n",written);}
}
