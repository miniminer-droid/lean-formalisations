# Erdos Problem 963: turn a case tree found by tree_search.py into a certificate for Lean.
#
#   python3 gen_cert.py m k all|odd [limit] [tree.pkl] [outdir]
#
# For every leaf of the tree an explicit certificate is computed with the z3 solver: either
# integer multipliers showing that a combination of the equations and of the order constraints is
# a negative constant (Farkas certificate), or multipliers and a modulus q showing that the
# equations are contradictory modulo q.  The result is written as Cert<m><k>.lean; Lean's kernel
# then re-checks every leaf (Checker.lean), so neither this script nor z3 needs to be trusted.
# Subtrees with more than `limit` inner nodes are cut into pieces that Lean checks separately.
import pickle, sys, itertools, os
from fractions import Fraction
from math import gcd
from functools import reduce
import z3
sys.setrecursionlimit(100000)
HEADER='''/-
Copyright (c) 2026 James (miniminer-droid). All rights reserved.
Written with Claude (Anthropic); see README.md.
Released under Apache 2.0 license as described in the file LICENSE.
-/
'''

def lcm(a,b): return a*b//gcd(a,b)

class Gen:
    def __init__(self,m,k,mode,R,subsets,tree):
        self.m=m; self.k=k; self.mode=mode; self.R=R; self.subsets=subsets; self.tree=tree
        # patterns: (const, coeffs over k positions)
        self.pats=[]
        for c in R:
            if mode=='odd':
                assert sum(c)%2==0
                self.pats.append((sum(c)//2, list(c)))
            else:
                self.pats.append((0, list(c)))
        # order forms over m variables: (const, coeffs)
        self.ineqs=[]
        first=[0]*m; first[0]=1
        self.ineqs.append((0 if mode=='odd' else -1, first))
        for i in range(m-1):
            v=[0]*m; v[i+1]=1; v[i]=-1
            self.ineqs.append((-1,v))
        self.stats={'nodes':0,'farkas':0,'modular':0}
        self.cache={}
    def inst(self,pi,sub):
        const,c=self.pats[pi]
        v=[0]*self.m
        for j in range(self.k): v[sub[j]]+=c[j]
        return (const,v)
    def farkas(self,eqs):
        """eqs: list of (const,coeffs), newest first. returns (mu,lam) integers or None"""
        key=tuple((c,tuple(v)) for c,v in eqs)
        if key in self.cache: return self.cache[key]
        s=z3.Solver()
        mu=[z3.Real('mu%d'%i) for i in range(len(eqs))]
        lam=[z3.Real('lam%d'%i) for i in range(len(self.ineqs))]
        for l in lam: s.add(l>=0)
        for j in range(self.m):
            s.add(z3.Sum([mu[i]*eqs[i][1][j] for i in range(len(eqs))]+[lam[i]*self.ineqs[i][1][j] for i in range(len(self.ineqs))])==0)
        s.add(z3.Sum([mu[i]*eqs[i][0] for i in range(len(eqs))]+[lam[i]*self.ineqs[i][0] for i in range(len(self.ineqs))])==-1)
        if s.check()!=z3.sat:
            self.cache[key]=None
            return None
        mdl=s.model()
        def val(v):
            r=mdl.eval(v,model_completion=True)
            return Fraction(r.numerator_as_long(),r.denominator_as_long())
        muv=[val(v) for v in mu]; lamv=[val(v) for v in lam]
        L=reduce(lcm,[f.denominator for f in muv+lamv],1)
        mui=[int(f*L) for f in muv]; lami=[int(f*L) for f in lamv]
        # verify
        tot_const=sum(mui[i]*eqs[i][0] for i in range(len(eqs)))+sum(lami[i]*self.ineqs[i][0] for i in range(len(self.ineqs)))
        assert tot_const<0
        for j in range(self.m):
            assert sum(mui[i]*eqs[i][1][j] for i in range(len(eqs)))+sum(lami[i]*self.ineqs[i][1][j] for i in range(len(self.ineqs)))==0
        assert all(l>=0 for l in lami)
        # trim trailing zeros
        while mui and mui[-1]==0: mui.pop()
        while lami and lami[-1]==0: lami.pop()
        self.cache[key]=(mui,lami)
        return (mui,lami)
    def modular(self,eqs):
        for q in [2,4,8,16,32,3,6,12,24,5,10,7,9]:
            s=z3.Solver()
            mu=[z3.Int('mu%d'%i) for i in range(len(eqs))]
            r=[z3.Int('r%d'%j) for j in range(self.m)]
            sv=z3.Int('s'); t=z3.Int('t')
            for i in range(len(eqs)): s.add(mu[i]>=0, mu[i]<q)
            for j in range(self.m):
                s.add(z3.Sum([mu[i]*eqs[i][1][j] for i in range(len(eqs))])==q*r[j])
            s.add(z3.Sum([mu[i]*eqs[i][0] for i in range(len(eqs))])==q*sv+t, t>=1, t<=q-1)
            if s.check()==z3.sat:
                mdl=s.model()
                mui=[mdl.eval(v,model_completion=True).as_long() for v in mu]
                tot=sum(mui[i]*eqs[i][0] for i in range(len(eqs)))
                assert tot%q!=0
                for j in range(self.m):
                    assert sum(mui[i]*eqs[i][1][j] for i in range(len(eqs)))%q==0
                while mui and mui[-1]==0: mui.pop()
                return (q,mui)
        return None
    def leaf(self,eqs,prefer):
        """return a leaf node refuting eqs"""
        order=['farkas','modular'] if prefer=='farkas' else ['modular','farkas']
        for kind in order:
            if kind=='farkas':
                c=self.farkas(eqs)
                if c is not None:
                    self.stats['farkas']+=1
                    return ('F',c[0],c[1])
            else:
                c=self.modular(eqs)
                if c is not None:
                    self.stats['modular']+=1
                    return ('M',c[0],c[1])
        raise Exception('no certificate '+str(eqs))
    def build(self,t,eqs):
        """returns the certified tree for node t, where eqs (newest first) hold"""
        self.stats['nodes']+=1
        if self.stats['nodes']%500==0: print(self.stats,file=sys.stderr,flush=True)
        if t[0]=='leaf':
            sub=self.subsets[t[1]]
            ch=[self.leaf([self.inst(pi,sub)]+eqs,'farkas') for pi in range(len(self.pats))]
            return ('N',list(sub),ch)
        _,si,children=t
        sub=self.subsets[si]
        assert [ri for ri,_ in children]==list(range(len(self.pats)))
        ch=[]
        for ri,c in children:
            neweqs=[self.inst(ri,sub)]+eqs
            if c is None: ch.append(self.leaf(neweqs,'farkas'))
            elif c=='parity': ch.append(self.leaf(neweqs,'modular'))
            else: ch.append(self.build(c,neweqs))
        return ('N',list(sub),ch)
def lst(v): return '['+', '.join(str(a) for a in v)+']'
def form(f): return '⟨%d, %s⟩'%(f[0],lst(f[1]))
def nnodes(t):
    if t[0]!='N': return 0
    return 1+sum(nnodes(c) for c in t[2])
def encode(t,out):
    if t[0]=='F':
        out.append(0); out.append(len(t[1])); out.extend(t[1]); out.append(len(t[2])); out.extend(t[2])
    elif t[0]=='M':
        out.append(1); out.append(t[1]); out.append(len(t[2])); out.extend(t[2])
    else:
        out.append(2); out.append(len(t[1])); out.extend(t[1]); out.append(len(t[2]))
        for c in t[2]: encode(c,out)
    return out

class Emitter:
    def __init__(self,g,name,limit):
        self.g=g; self.name=name; self.limit=limit; self.count=0; self.text=[]
    def fresh(self):
        self.count+=1
        return 'c%d'%self.count
    def piece(self,t,eqs,nm=None):
        """emit definitions for tree t (valid under the instantiated patterns eqs = list of (pattern index, subset), newest first); returns name"""
        g=self.g
        nm=nm or self.fresh()
        eqtxt='['+', '.join('Form.inst %s %s'%(form(g.pats[pi]),lst(sub)) for pi,sub in eqs)+']'
        if t[0]=='N' and nnodes(t)>self.limit:
            names=[self.piece(c,[(pi,t[1])]+eqs) for pi,c in enumerate(t[2])]
            forest='.nil'
            for n in reversed(names): forest='(.cons %s %s)'%(n,forest)
            self.text.append('noncomputable def %s : Tree := .node %s %s\n'%(nm,lst(t[1]),forest))
            proof='Tree.check_node_of _ _ _ _ (by decide) <|\n'+''.join('    Forest.check_cons_of _ _ _ _ _ _ _ %s_check <|\n'%n for n in names)+'    Forest.check_nil _ _ _'
            self.text.append('theorem %s_check : %s.check problem%s %s = true :=\n  %s\n'%(nm,nm,self.name,eqtxt,proof))
        else:
            data=' '.join(str(a) for a in encode(t,[]))
            # wrap the string over lines of bounded length using Lean's string gaps
            lines=[]; cur=''
            for tok in data.split(' '):
                if len(cur)+len(tok)+1>96:
                    lines.append(cur); cur=tok
                else:
                    cur=(cur+' '+tok) if cur else tok
            lines.append(cur)
            body=' \\\n    '.join(lines)
            self.text.append('noncomputable def %s : Tree := cert_tree%% "\\\n    %s"\n'%(nm,body))
            self.text.append('theorem %s_check : %s.check problem%s %s = true := by\n  decide +kernel\n'%(nm,nm,self.name,eqtxt))
        return nm

if __name__=='__main__':
    m,k,mode=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
    limit=int(sys.argv[4]) if len(sys.argv)>4 else 100
    treefile=sys.argv[5] if len(sys.argv)>5 else 'tree_%d_%d_%s.pkl'%(m,k,mode)
    OUT=sys.argv[6] if len(sys.argv)>6 else '..'
    _,_,_,R,subsets,tree=pickle.load(open(treefile,'rb'))
    g=Gen(m,k,mode,R,subsets,tree)
    name='%d%d'%(m,k)
    ct=g.build(tree,[])
    em=Emitter(g,name,limit)
    em.piece(ct,[],nm='cert')
    rel=('RelY%d' if mode=='odd' else 'Rel%d')%k
    what='positive odd integers' if mode=='odd' else 'positive integers'
    st=g.stats
    txt=HEADER+"""import Formalisations.Erdos963.CertSyntax

/-!
# Erdős Problem 963: certificate for %d %s, %d-subsets (machine generated)

This file is generated by a script.  It contains a case tree `Cert%s.cert` in the format of
`Formalisations/Erdos963/Checker.lean` (written in the compact syntax of
`Formalisations/Erdos963/CertSyntax.lean`) and the kernel-checked fact that the checker accepts it.
The tree has %d inner nodes and %d leaves (%d Farkas certificates, %d modular certificates).  To
keep the memory use of the kernel small, the tree is cut into pieces which are checked separately.
-/

namespace Erdos963

/-- The patterns of `%s`, as linear forms in %d variables. -/
def pats%s : List Form :=
  [%s]

/-- The case analysis problem for %d %s and %d-subsets. -/
def problem%s : Problem := ⟨%d, %d, pats%s, orderForms %d %d⟩

namespace Cert%s

%s
end Cert%s

/-- The checker accepts the certificate (evaluated by the kernel). -/
theorem cert%s_check : Cert%s.cert.check problem%s [] = true :=
  Cert%s.cert_check

end Erdos963
""" % (m,what,k,name,st['nodes'],st['farkas']+st['modular'],st['farkas'],st['modular'],
       rel,k,name,',\n   '.join(form(p) for p in g.pats),
       m,what,k,name,m,k,name,(0 if mode=='odd' else 1),m,
       name,'\n'.join(em.text),name,name,name,name,name)
    open(OUT+'/Cert%s.lean'%name,'w').write(txt)
    print(name,g.stats,'pieces',em.count+1,'bytes',len(txt))
