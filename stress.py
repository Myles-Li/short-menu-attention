"""Independent rational checks of the proof, including heterogeneous heads."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
rng=Random(39087)
def dot(w,y):return sum(a*b for a,b in zip(w,y))
def plus(x,y):return [a+b for a,b in zip(x,y)]
def det(T):
    if len(T)==1:return T[0][0]
    return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in T[1:]]) for j,v in enumerate(T[0]))
def design(W,H):
    # All maximal minors, including when the ambient dimension exceeds the rank.
    for d in reversed(range(1,H+2)):
        for I in combinations(range(H+1),d):
            def project(V):return [V[i] for i in I]
            def delta(B):return det([project(W[j]) for j in B])
            val,B=max((abs(delta(B)),B) for B in combinations(range(len(W)),d))
            if val:
                for j,v in enumerate(W):
                    coef=[delta(B[:i]+(j,)+B[i+1:])/delta(B) for i in range(d)]
                    assert max(map(abs,coef))<=1
                    assert all(dot(coef,[W[b][i] for b in B])==v[i] for i in range(H+1))
                return set(B)
    raise AssertionError
def law(w,pi):
    totals=list(map(sum,zip(*w)))
    def share(row):
        return [x/y for x,y in zip(row,totals)]
    return [dot(pi,share(v)[:-1]) for v in w],[share(v)[-1] for v in w]
def tv(w,pi):
    a,b=law(w,pi)
    # One-sided form, independent of absolute-sum formula.
    return sum(max(u-v,0) for u,v in zip(a,b))
def check(h,mode):
    pi=[F(10)**(-8*i if mode%3==0 else 0) for i in range(h)]
    pi=[x/sum(pi) for x in pi]
    def value():return F(rng.randrange(1,10))*F(10)**rng.randrange(-8,9)
    def make():
        v=[value() for _ in range(h+1)]
        if mode==0:v=[v[0]]*(h+1)
        if mode==1:v[1]=v[0]
        if mode==2:v[1]=v[0]*(1+F(rng.randrange(3),10**20))
        if mode==3:v=[v[0]*(1+F(rng.randrange(3),10**10)) for _ in v]
        return v
    leaders=[make() for _ in range(2)]
    W=[make() for _ in range(h+4)]
    B=design(W,h)
    core=leaders+[W[j] for j in sorted(B)]
    t=[w for j,w in enumerate(W) if j not in B]
    c=list(map(sum,zip(*core)))
    e=tv(core,pi)
    for v in t:
        e=max(e,tv(core+[v],pi),tv(core[1:]+[v],pi))
    if not mode:assert e==0
    a=[x/y for x,y in zip(leaders[0],c)]
    d=[x-a[-1] for x in a[:-1]]
    assert abs(dot(pi,d))<=e
    T=[F(0)]*(1+h)
    for v in t:
        u=[x/y for x,y in zip(v,c)]
        assert max(u)<=1
        D=[x-u[-1] for x in u[:-1]]
        assert abs(dot(pi,D))<=2*e
        assert dot(pi,[x*x for x in D])<=12*e
        assert abs(dot(pi,[x*y for x,y in zip(d,u)]))<=17*e
        assert dot(pi,[x*x*y for x,y in zip(d,u)])<=200*e
        T=plus(T,u)
    G=dot(pi,[x/(1+y) for x,y in zip(d,T)])
    # Square a positive part to avoid a floating point square root.
    J=len(t)
    assert max(0,abs(G)-(1+17*J)*e)**2<=625*J**3*e**2
    P,Q=law(core+t,pi)
    assert G==P[0]-a[-1]*sum(P[:len(core)])
    return len(B)
def reciprocal():
    # All pairwise choices agree exactly despite a hidden full winner.
    scores=[F(1),F(2),F(4)]
    W=[[x,1/x,F(1)] for x in scores]
    pi=[F(1,2)]*2
    assert all(tv(list(m),pi)==0 for m in combinations(W,2))
    P,_=law(W,pi)
    assert max(P)-P[1]==F(1,14)
    print("Pair-only failure, loss",max(P)-P[1])
def enumerate_short():
    # Direct enumeration at the original lower size threshold for H=3.
    M=9
    V=[[F(3),F(6),F(2),F(3)],[F(7),F(4),F(6),F(4)]]
    W=V+[[F(10)**(j-4),F(j+1,16),F(10)**(4-j),F(j+2,16)] for j in range(M)]
    pi=[F(1,3)]*3
    e=max(tv(list(J),pi) for k in range(1,11) for J in combinations(W,k))
    P,Q=law(W,pi)
    R=max(P)-P[Q.index(max(Q))]
    assert 0<=R<=2*tv(W,pi)
    print("Heterogeneous n=11 m=10: max TV %.9g loss %.9g"%(e,R))
if __name__=="__main__":
    reciprocal()
    enumerate_short()
    for h in (2,3,4):
        val=[check(h,i) for i in range(8)]
        print("heads",h,"pivot ranks",val)
    print("All moment checks passed.")
