import sys, itertools
from math import gcd
def analyse(A, n, mmax=None, verbose=True):
    A = sorted(A); M = A[-1]
    if mmax is None: mmax = 40*n
    cnt = [0]*(mmax+1)
    for a in A:
        for x in range(a, mmax+1, a): cnt[x]+=1
    out=[]
    for a in A:
        q = n//a
        S = [k for k in range(1, q+1) if cnt[k*a]==1]
        p = len(S)
        # sup over m>n of P_a(m)/m
        best=(0,1,0); c=p
        P=p
        # count P up to each m
        Pm=[0]*(mmax+1)
        run=0
        for x in range(1,mmax+1):
            if x%a==0 and cnt[x]==1: run+=1
            Pm[x]=run
        bestm=None;bestv=-1
        for m in range(n+1,mmax+1):
            v=Pm[m]/m
            if v>bestv: bestv=v;bestm=m
        ratio = bestv*(n+1)/(2*p)
        R = sorted(set(e//gcd(e,a) for e in A if e!=a))
        out.append((a,q,p,S,R,bestm,Pm[bestm],ratio))
        if verbose: print(f" a={a} q={q} p={p} S∩[1,q]={S} R={R} worst m={bestm} P(m)={Pm[bestm]} peel-ratio={ratio:.4f} half={'Y' if 2*p>=q+1 else 'n'}")
    return out
if __name__=="__main__":
    A=[int(x) for x in sys.argv[1].split(',')]; n=int(sys.argv[2])
    analyse(A,n)
