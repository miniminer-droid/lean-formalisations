# Erdos Problem 963: search for a case tree.
#
#   python3 tree_search.py m k all|odd  [out.pkl]
#
# Claim to refute: there are m positive integers (mode "all") or m positive odd integers (mode
# "odd"), x_0 < ... < x_{m-1}, such that every k of them satisfy a relation sum eps_i x_i = 0
# with eps_i in {-1,0,1}, not all zero.  The search repeatedly picks a k-subset and branches on
# which relation it satisfies; a branch is closed when (a) the equations collected so far have no
# solution in the open cone 0 < x_0 < ... < x_{m-1} (checked exactly, with generators of the cone),
# or (b) in mode "odd", they have no solution in odd integers.  If every branch closes, the claim
# is refuted and the tree is written to a file, from which gen_cert.py produces a certificate
# that Lean checks.  Nothing in this script needs to be trusted.
import itertools,sys,pickle
from math import gcd
from functools import reduce
sys.setrecursionlimit(100000)
m=int(sys.argv[1]); k=int(sys.argv[2]); MODE=sys.argv[3] if len(sys.argv)>3 else 'all'   # 'all' | 'odd'
def relations(k):
    rels=[]
    for c in itertools.product((-1,0,1),repeat=k):
        nz=[i for i in range(k) if c[i]]
        if not nz or c[nz[-1]]!=1: continue
        S=[i for i in range(k) if c[i]==1]; T=[i for i in range(k) if c[i]==-1]
        if not T: continue
        Sd=sorted(S,reverse=True); Td=sorted(T,reverse=True)
        if len(Td)<=len(Sd) and all(Td[i]<Sd[i] for i in range(len(Td))): continue
        if MODE=='odd' and len(nz)%2==1: continue
        rels.append(c)
    return rels
R=relations(k)
subsets=list(itertools.combinations(range(m),k))
def to_x(avec):
    out=[0]*m; s=0
    for j in range(m-1,-1,-1):
        s+=avec[j]; out[j]=s
    return tuple(out)
allrel=[]
for si,sub in enumerate(subsets):
    for ri,c in enumerate(R):
        av=[0]*m
        for j in range(k): av[sub[j]]=c[j]
        allrel.append((si,ri,tuple(av),to_x(av)))
relby=[[] for _ in subsets]
for idx,(si,ri,av,xv) in enumerate(allrel): relby[si].append(idx)
def norm(v):
    g=reduce(gcd,[abs(t) for t in v]) or 1
    return tuple(t//g for t in v)
def dot(u,v): return sum(a*b for a,b in zip(u,v))
def cut(gens,h):
    vals=[dot(g,h) for g in gens]
    zero=[g for g,v in zip(gens,vals) if v==0]
    pos=[(g,v) for g,v in zip(gens,vals) if v>0]; neg=[(g,v) for g,v in zip(gens,vals) if v<0]
    new=set(zero)
    zs={g:frozenset(i for i in range(m) if g[i]==0) for g in gens}
    for p,vp in pos:
        for n,vn in neg:
            common=zs[p]&zs[n]
            adj=True
            for g in gens:
                if g is p or g is n: continue
                if common<=zs[g]: adj=False;break
            if adj:
                new.add(norm(tuple((-vn)*a+vp*b for a,b in zip(p,n))))
    return list(new)
def interior_ok(gens):
    return all(any(g[i]>0 for g in gens) for i in range(m))
def int_kernel(rows):
    """Z-basis of {a in Z^m : r.a=0 for r in rows} via column operations."""
    W=[[1 if i==j else 0 for j in range(m)] for i in range(m)]  # columns are current basis vectors
    A=[list(r) for r in rows]   # t x m ; we apply the same column ops
    col=0
    for r in range(len(A)):
        # make A[r][col+1..] zero using gcd column ops among columns >= col
        while True:
            nzc=[j for j in range(col,m) if A[r][j]!=0]
            if len(nzc)<=1: break
            j0=min(nzc,key=lambda j:abs(A[r][j]))
            for j in nzc:
                if j==j0: continue
                q=A[r][j]//A[r][j0]
                if q:
                    for i in range(len(A)): A[i][j]-=q*A[i][j0]
                    for i in range(m): W[i][j]-=q*W[i][j0]
        nzc=[j for j in range(col,m) if A[r][j]!=0]
        if nzc:
            j0=nzc[0]
            if j0!=col:
                for i in range(len(A)): A[i][j0],A[i][col]=A[i][col],A[i][j0]
                for i in range(m): W[i][j0],W[i][col]=W[i][col],W[i][j0]
            col+=1
    return [[W[i][j] for i in range(m)] for j in range(col,m)]   # kernel basis vectors
def parity_ok(eq_avecs):
    """is there an integer solution with all coordinates odd?"""
    if MODE!='odd': return True
    K=int_kernel(eq_avecs)
    # is all-ones in F2-span of K mod 2 ?
    vecs=[sum(((v[i]&1)<<i) for i in range(m)) for v in K]
    target=(1<<m)-1
    basis=[]
    for v in vecs:
        for b in basis: v=min(v,v^b)
        if v: basis.append(v)
    for b in basis: target=min(target,target^b)
    return target==0
stats={'nodes':0,'leaves':0,'maxdepth':0,'parity_dead':0}
def status(gens,xv):
    pos=neg=False
    for g in gens:
        v=dot(g,xv)
        if v>0: pos=True
        elif v<0: neg=True
        if pos and neg: return 'feasible'
    if not pos and not neg: return 'implied'
    return 'infeasible'
def solve(gens,eqs,depth):
    stats['nodes']+=1; stats['maxdepth']=max(stats['maxdepth'],depth)
    if stats['nodes']%2000==0: print(stats,depth,file=sys.stderr,flush=True)
    best=None
    for si in range(len(subsets)):
        feas=[]; sat=False
        for idx in relby[si]:
            st=status(gens,allrel[idx][3])
            if st=='implied': sat=True;break
            if st=='feasible': feas.append(idx)
        if sat: continue
        if best is None or len(feas)<len(best[1]):
            best=(si,feas)
            if not feas: break
    if best is None:
        raise Exception('SAT: counterexample cone '+str(gens[:3])+str([allrel[i][2] for i in eqs]))
    si,feas=best
    if not feas:
        stats['leaves']+=1
        return ('leaf',si)
    children=[]
    for idx in relby[si]:
        if idx in feas:
            neweqs=eqs+[idx]
            if not parity_ok([allrel[i][2] for i in neweqs]):
                stats['parity_dead']+=1
                children.append((allrel[idx][1],'parity'))
                continue
            g2=cut(gens,allrel[idx][3])
            children.append((allrel[idx][1],solve(g2,neweqs,depth+1)))
        else:
            children.append((allrel[idx][1],None))
    return ('split',si,children)
gens=[tuple(1 if i==j else 0 for i in range(m)) for j in range(m)]
tree=solve(gens,[],0)
print(m,k,MODE,stats, file=sys.stderr)
OUTFILE=sys.argv[4] if len(sys.argv)>4 else 'tree_%d_%d_%s.pkl'%(m,k,MODE)
pickle.dump((m,k,MODE,R,subsets,tree),open(OUTFILE,'wb'))
