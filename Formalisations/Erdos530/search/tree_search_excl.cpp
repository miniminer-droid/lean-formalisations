// Erdos Problem 530: EXPERIMENTAL variant of tree_search.cpp.  Nothing in the Lean proofs depends
// on this program, and the checker in Checker.lean cannot check the trees it writes.
//
//   g++ -O2 -o tree_search_excl tree_search_excl.cpp
//   ./tree_search_excl N k L c out.txt ap [probes [plain [seed]]]
//
// It was written to find out how large a case tree for "among any 18 real numbers there are 6
// forming a Sidon set" would be.  Two things are different from tree_search.cpp.
//
// 1. Exclusion sets.  A node with subset S has one child for each quad of S whose equation can
//    still hold.  Here the child of the j-th such quad may also assume that the equations of the
//    earlier ones do NOT hold (those cases are covered by the earlier children), and everything
//    below that child inherits this.  A quad whose equation is known not to hold needs no child.
//    A child is a "dead leaf" when its equations force an excluded equation to hold: then there is
//    nothing left to prove.
//
// 2. Size estimates without building the tree (probes > 0): Knuth's method.  Walk from the root
//    to a leaf, choosing a child at random at every node; the product of the numbers of children
//    met on the way (summed up level by level) is an unbiased estimate of the size of the tree.
//    The average over many walks is printed.  The estimates have a very heavy tail, so they are
//    only good for the order of magnitude, and they tend to come out too low: for N = 12, k = 5
//    the average of 2000 walks is about 1,100 where the true size is 1,701.  With plain = 1 the
//    exclusion sets are switched off, which estimates the size of the tree that tree_search.cpp
//    would build with L = 0.
//
// Results (December 2026), for N = 18, k = 6, 6000 walks each:
//   ./tree_search_excl 18 6 0 1 /dev/null 0 6000 0     about 1.3 million cases (+- 0.4 million)
//   ./tree_search_excl 18 6 0 1 /dev/null 0 6000 1     about 300 million cases (+- 250 million)
//
// L, c, ap are as in tree_search.cpp.  Output format (when a tree is written): as in
// tree_search.cpp, with the additional leaf "DEAD a b c d" naming an excluded quad whose equation
// is forced.
#include <bits/stdc++.h>
using namespace std;
typedef long long ll;
int N,K,D; int LEV=0,CAND=1,APMODE=0,NOEXCL=0; long PROBES=0;
typedef vector<ll> Vec;
struct Rel{ vector<int> pts; Vec v; };
vector<Rel> rels; vector<vector<int>> subsets; vector<vector<int>> subrel; map<vector<int>,int> relid3;
const int MAXR=4096;
typedef bitset<MAXR> Bits;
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
// node: subset>=0 normal; -1 AP leaf; -2 dead leaf (deadrel)
struct Node{int subset; vector<int> ch; long cmask=0; int deadrel=-1;};
vector<Node> pool;
struct Key{Cone c; vector<int> ex; bool operator<(const Key&o)const{ if(c!=o.c)return c<o.c; return ex<o.ex; }};
map<Key,pair<int,ll>> memo;
mt19937 rng(12345);
ll nodes_explored=0;
// effective statuses: 0 = no child needed, 1 = open, 2 = vanishes identically
void statuses(const Cone&gens,const Bits&excl,vector<char>&st){
    int R=rels.size(); st.assign(R,0);
    for(int r=0;r<R;r++){int s=status(gens,rels[r].v); if(s==1&&excl[r])s=0; st[r]=s;}
}
vector<int> candidates(const Cone&gens,const Bits&excl,vector<char>&st,int want,bool&apleaf){
    int R=rels.size(); apleaf=false;
    statuses(gens,excl,st);
    vector<pair<int,int>> fs;
    int bestf=1<<30;
    for(int s=0;s<(int)subsets.size();s++){
        int f=0;bool sat=false;
        for(int r:subrel[s]){if(st[r]==2){sat=true;break;}if(st[r]==1)f++;}
        if(sat)continue; fs.push_back({f,s}); bestf=min(bestf,f);
    }
    if(fs.empty()){
        if(APMODE&&gens.size()==1){bool ap=true;for(int t=1;t<D;t++)if(gens[0][t]!=gens[0][0])ap=false; if(ap&&gens[0][0]>0){apleaf=true;return vector<int>();}}
        fprintf(stderr,"SAT (cone with %zu generators)\n",gens.size());
        for(auto&g:gens){for(ll x:g)fprintf(stderr," %lld",x);fprintf(stderr,"\n");}
        exit(1);}
    vector<int> cands;
    if(bestf==0){for(auto&p:fs)if(p.first==0){cands.push_back(p.second);break;}return cands;}
    for(auto&p:fs)if(p.first==bestf)cands.push_back(p.second);
    if(cands.size()>40){shuffle(cands.begin(),cands.end(),rng);cands.resize(40);}
    if(want>1&&(int)cands.size()<want){vector<int> more;for(auto&p:fs)if(p.first==bestf+1)more.push_back(p.second);
        shuffle(more.begin(),more.end(),rng);for(int s:more){if((int)cands.size()>=want)break;cands.push_back(s);}}
    if(cands.size()==1)return cands;
    vector<pair<ll,int>> sc;
    for(int s:cands){
        ll v=0; Bits e2=excl;
        for(int r:subrel[s])if(st[r]==1){Cone c=cut(gens,rels[r].v);
            // dead child?
            bool dead=false; for(int q=0;q<R&&!dead;q++)if(e2[q]&&status(c,rels[q].v)==2)dead=true;
            if(!dead){int cnt=0;for(int q=0;q<R;q++)if(st[q]==1&&!e2[q]&&status(c,rels[q].v)==1)cnt++; v+=cnt+1;}
            e2[r]=1;}
        sc.push_back({v,s});
    }
    stable_sort(sc.begin(),sc.end());
    vector<int> res;for(auto&p:sc){res.push_back(p.second);if((int)res.size()>=want)break;}
    return res;
}
int deadrel(const Cone&c,const Bits&excl){int R=rels.size();for(int q=0;q<R;q++)if(excl[q]&&status(c,rels[q].v)==2)return q;return -1;}
pair<int,ll> solve0(const Cone&gens,const Bits&excl);
pair<int,ll> expand(const Cone&gens,const Bits&excl,const vector<char>&st,int best,int depth);
pair<int,ll> solveopt(const Cone&gens,const Bits&excl,int depth);
pair<int,ll> child(const Cone&gens,const Bits&e2,int r,int depth){
    Cone c=cut(gens,rels[r].v);
    int d=deadrel(c,e2);
    if(d>=0){Node nd;nd.subset=-2;nd.deadrel=d;pool.push_back(nd);return {(int)pool.size()-1,1};}
    return depth<LEV?solveopt(c,e2,depth):solve0(c,e2);
}
pair<int,ll> expand(const Cone&gens,const Bits&excl,const vector<char>&st,int best,int depth){
    Node nd; nd.subset=best; ll size=1; Bits e2=excl;
    for(int j=0;j<(int)subrel[best].size();j++){int r=subrel[best][j];if(st[r]==1){
        auto pr=child(gens,e2,r,depth+1);nd.ch.push_back(pr.first);nd.cmask|=1L<<j;size+=pr.second; e2[r]=1;}}
    pool.push_back(nd); return {(int)pool.size()-1,size};
}
pair<int,ll> solve0(const Cone&gens,const Bits&excl){
    vector<char> st; bool apleaf;
    vector<int> c=candidates(gens,excl,st,1,apleaf);
    Key key; key.c=gens; for(int r=0;r<(int)rels.size();r++)if(excl[r]&&status(gens,rels[r].v)==1)key.ex.push_back(r);
    auto it=memo.find(key); if(it!=memo.end())return it->second;
    nodes_explored++;
    if(nodes_explored%20000==0)fprintf(stderr,"explored %lld memo %zu\n",nodes_explored,memo.size());
    if(apleaf){Node nd; nd.subset=-1; pool.push_back(nd); int id=pool.size()-1; memo[key]={id,1}; return {id,1};}
    auto pr=expand(gens,excl,st,c[0],1<<20);
    memo[key]=pr; return pr;
}
pair<int,ll> solveopt(const Cone&gens,const Bits&excl,int depth){
    if(depth>=LEV)return solve0(gens,excl);
    vector<char> st; bool apleaf; vector<int> cands=candidates(gens,excl,st,CAND,apleaf);
    if(cands.empty()||cands.size()==1)return solve0(gens,excl);
    ll bs=-1;int bc=-1;
    for(int s:cands){
        ll size=1; Bits e2=excl;
        for(int r:subrel[s])if(st[r]==1){Cone c=cut(gens,rels[r].v); if(deadrel(c,e2)>=0)size+=1; else size+=solve0(c,e2).second; e2[r]=1;}
        if(depth==0){fprintf(stderr,"root candidate");for(int p:subsets[s])fprintf(stderr," %d",p);fprintf(stderr," size %lld\n",size);}
        if(bs<0||size<bs){bs=size;bc=s;}
    }
    return expand(gens,excl,st,bc,depth);
}

// Knuth's estimator of the tree size: random descents
struct Choice{bool leaf; vector<int> open;};
map<Key,Choice> choicememo;
double probe(const Cone&gens,const Bits&excl,int&depth){
    Key key; key.c=gens; for(int r=0;r<(int)rels.size();r++)if(excl[r]&&status(gens,rels[r].v)==1)key.ex.push_back(r);
    auto it=choicememo.find(key);
    if(it==choicememo.end()){
        vector<char> st; bool apleaf;
        vector<int> c=candidates(gens,excl,st,1,apleaf);
        Choice ch; ch.leaf=apleaf;
        if(!apleaf){int best=c[0]; for(int r:subrel[best])if(st[r]==1)ch.open.push_back(r);}
        if(ch.open.empty())ch.leaf=true;
        it=choicememo.insert({key,ch}).first;
    }
    const Choice&ch=it->second;
    if(ch.leaf)return 1;
    int m=ch.open.size(); int j=rng()%m;
    Bits e2=excl; if(!NOEXCL)for(int i=0;i<j;i++)e2[ch.open[i]]=1;
    Cone cc=cut(gens,rels[ch.open[j]].v);
    if(deadrel(cc,e2)>=0)return 1+m*1.0;
    depth++;
    return 1+m*probe(cc,e2,depth);
}
FILE*out; ll written=0, ndead=0, nap=0;
void emit(int id){
    Node&nd=pool[id];
    if(nd.subset==-1){fprintf(out,"AP\n");written++;nap++;return;}
    if(nd.subset==-2){auto&p=rels[nd.deadrel].pts;fprintf(out,"DEAD %d %d %d %d\n",p[0],p[1],p[2],p[3]);written++;ndead++;return;}
    long m=0;for(int p:subsets[nd.subset])m|=1L<<p;
    fprintf(out,"%ld %ld\n",m,nd.cmask); written++;
    for(int c:nd.ch)emit(c);
}
int main(int argc,char**argv){
    N=atoi(argv[1]);K=atoi(argv[2]);D=N-1; LEV=atoi(argv[3]); CAND=atoi(argv[4]);
    if(argc>6)APMODE=atoi(argv[6]);
    if(argc>7)PROBES=atol(argv[7]);
    if(argc>8)NOEXCL=atoi(argv[8]);
    for(int a=0;a<N;a++)for(int b=a+1;b<N;b++)for(int c=b;c<N;c++)for(int d=c+1;d<N;d++){
        Rel r;r.pts={a,b,c,d};r.v.assign(D,0);for(int t=a;t<b;t++)r.v[t]=-1;for(int t=c;t<d;t++)r.v[t]=1;
        relid3[r.pts]=rels.size();rels.push_back(r);}
    if((int)rels.size()>MAXR){fprintf(stderr,"too many rels\n");return 1;}
    vector<int> idx(K);iota(idx.begin(),idx.end(),0);
    while(true){
        subsets.push_back(idx);
        vector<int> rl;
        for(int i=0;i<K;i++)for(int j=i+1;j<K;j++)for(int l=j;l<K;l++)for(int m=l+1;m<K;m++)rl.push_back(relid3[{idx[i],idx[j],idx[l],idx[m]}]);
        subrel.push_back(rl);
        int i=K-1;while(i>=0&&idx[i]==N-K+i)i--; if(i<0)break; idx[i]++;for(int j=i+1;j<K;j++)idx[j]=idx[j-1]+1;
    }
    Cone gens;for(int t=0;t<D;t++){Vec v(D,0);v[t]=1;gens.push_back(v);}
    sort(gens.begin(),gens.end());
    Bits excl;
    if(PROBES>0){
        rng.seed(argc>9?atoi(argv[9]):777);
        double sum=0,sumsq=0,mx=0; int maxd=0; vector<double> v;
        for(long i=0;i<PROBES;i++){int d=0;double e=probe(gens,excl,d);sum+=e;sumsq+=e*e;mx=max(mx,e);maxd=max(maxd,d);v.push_back(e);
            if((i+1)%200==0){double mean=sum/(i+1);double sd=sqrt(max(0.0,sumsq/(i+1)-mean*mean)/(i+1));fprintf(stderr,"probes %ld: mean %.0f +- %.0f, max %.0f, maxdepth %d\n",i+1,mean,sd,mx,maxd);}}
        return 0;
    }
    auto pr=solveopt(gens,excl,0);
    fprintf(stderr,"DONE N=%d K=%d L=%d c=%d: tree size %lld (memo %zu, explored %lld)\n",N,K,LEV,CAND,pr.second,memo.size(),nodes_explored);
    if(argc>5){out=fopen(argv[5],"w");fprintf(out,"TREE\n");emit(pr.first);fclose(out);fprintf(stderr,"written %lld nodes (%lld dead leaves, %lld AP leaves)\n",written,ndead,nap);}
}
