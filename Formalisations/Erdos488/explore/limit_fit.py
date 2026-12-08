# limit_fit.py -- the simulated values of the limit model (limit_model.c, limit_model_ld.c) and their extrapolation.
#   P = D(u): limiting density of the multiples of A = all integers in (y, y^(1+u)]
#   g = g_u(2+u): limiting value of f(n)/n at n = y^(2+u)
#   R = P / (2 g): limiting value of the ratio that Erdos's conjecture says is at most 1
# Fits R = Rinf - a * F(log(1/u) + c) for several shapes F.  Evidence, not proof.
import math, itertools
# (u, P, dP, g, dg)
data = [
(0.5,0.622204,0.000171,0.485924,0.000177),(0.3,0.554334,0.000176,0.416775,0.000174),(0.2,0.504294,0.000177,0.369206,0.000171),
(0.1,0.428131,0.000175,0.301407,0.000162),(0.05,0.364026,0.000170,0.248400,0.000153),(0.02,0.296127,0.000161,0.195611,0.000140),
(0.01,0.254611,0.000154,0.165194,0.000131),(0.005,0.220283,0.000147,0.140694,0.000123),(0.002,0.183363,0.000137,0.115123,0.000113),
(0.001,0.160378,0.000130,0.099604,0.000106),(0.0005,0.140725,0.000123,0.086632,0.000099),(0.0002,0.119112,0.000115,0.072629,0.000092),
(1e-4,0.105325,0.000031,0.063917,0.000024),(3e-5,0.085715,0.000028,0.051509,0.000022),(1e-5,0.071476,0.000026,0.042644,0.000020),
(1e-6,0.04966751,0.00002173,0.02925473,0.00001685),(1e-8,0.02523790,0.00001568,0.01464125,0.00001201),
(1e-10,0.01346712,0.00001153,0.00773671,0.00000876),
(1e-12,(0.00741939+2*0.00742226)/3,0.00000495,(0.00422528+2*0.00423259)/3,0.00000375),
(1e-14,0.00419409,0.00000457,0.00237917,0.00000344)]
pts=[]
for u,P,dP,g,dg in data:
    L=math.log(1/u); R=P/(2*g); dR=R*math.hypot(dP/P,dg/g); pts.append((L,R,dR))
    print(f"u={u:<8g} L={L:6.2f} R={R:.4f} +- {dR:.4f}")
def fit(form, pts):
    # linear least squares in (Rinf, a) for a grid of c
    best=None
    for ci in range(0,4001):
        c=ci*0.01
        xs=[form(L,c) for L,_,_ in pts]
        w=[1/d**2 for _,_,d in pts]
        Sw=sum(w); Sx=sum(wi*x for wi,x in zip(w,xs)); Sy=sum(wi*R for wi,(_,R,_) in zip(w,pts))
        Sxx=sum(wi*x*x for wi,x in zip(w,xs)); Sxy=sum(wi*x*R for wi,x,(_,R,_) in zip(w,xs,pts))
        den=Sw*Sxx-Sx*Sx
        a=(Sw*Sxy-Sx*Sy)/den; b=(Sy-a*Sx)/Sw
        chi=sum(wi*(R-(b+a*x))**2 for wi,x,(_,R,_) in zip(w,xs,pts))
        if best is None or chi<best[0]: best=(chi,c,b,a)
    return best
for Lmin in (2.0,4.0,6.0,9.0):
    sub=[p for p in pts if p[0]>=Lmin]
    print(f"--- points with L >= {Lmin}: {len(sub)}")
    for name,form in (("1/(L+c)",lambda L,c:-1/(L+c)),("1/sqrt(L+c)",lambda L,c:-1/math.sqrt(L+c)),("1/(L+c)^2",lambda L,c:-1/(L+c)**2),("1/ln(L+c)",lambda L,c:-1/math.log(L+c+1.0001)),("1/(L+c)^1.5",lambda L,c:-1/(L+c)**1.5)):
        chi,c,b,a=fit(form,sub)
        print(f"   {name:14s} Rinf={b:.4f} a={a:.3f} c={c:.2f} chi2={chi:.1f} (dof {len(sub)-3})")
