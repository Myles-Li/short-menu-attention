"""Exact checks using only the Python standard library."""
from fractions import Fraction as F
from itertools import combinations,product
from math import log2,isqrt
from random import Random
def probabilities(W):
    return  [[F(x,sum(row)) for x in row] for row in W]
def score(W):
    *P,q=probabilities(W)
    p=[sum(col)/len(P) for col in zip(*P)]
    return sum(max(x-y,0) for x,y in zip(p,q)),p,q
def measure(W,M,m,k):
    K=len(W[0])-1
    assert all(len(row)==K+1 and min(row)>0 for row in W)
    def at(A,r):
        return score([[w[j] for j in A]+[w[-1]*r] for w in W])
    worst=max((at(A,r)[0],A,r) for mask in product((0,1),repeat=K)
              for A in [tuple(j for j,b in enumerate(mask) if b)]
              for r in range(0,min(m-len(A),M)+1) if r+len(A)>0)
    _,p,q=at(range(K),M)
    assert min(p[:-1])>p[-1]/M and min(q[:-1])>q[-1]/M
    T=sorted(range(K),key=lambda j:-p[j])[:k]
    Z=sorted(range(K),key=lambda j:-q[j])[:k]
    return worst,sum(p[i] for i in T)-sum(p[i] for i in Z)
def start():
    M=32768
    a,b=measure([[3*M,M,1],[M,3*M,15],[16352,16416,2]],M,65,1)
    assert a[0]==F(2832369,417149485) and b==F(14,95)
    c,d=measure([[278528,245760,1],[229376,294912,32],[278528,245760,63],[32767,32769,4]],M,65,1)
    assert c[0]==F(1736888507830319,56317350695900938083) and d==F(961,96696)
    print('original',a,b,c,d)
    M=1000
    w=[[5000,3000,8],[2000,6000,16],[5000,3000,24],[499999,500001,2000]]
    # Integer rows above correspond to M=1000.
    frozen=max(score([[i,j,r*z] for i,j,z in w])[0] for r in range(9))
    assert frozen==F(125,3072384)
    allsets,loss=measure(w,M,10,1)
    assert loss==F(1,144) and allsets[0]>100*frozen
    print('base',frozen,allsets,loss)
def family(mode,k,m,D):
    K=k+1
    M=m*D**(3 if mode=='rotate' else 2)
    d=F(1,D**2 if mode=='rotate' else D)
    if mode=='four':
        assert k==2
        a=3*d-F(4,5)*d*d-7*d**3
        b=-2*d+F(19,5)*d*d
        w=[[1+a,1,1,F(13,10*M)],[1+b,1,1,F(17,10*M)],
           [1+d,1+3*d,1,F(5,10*M)],[1+d,1,1+3*d,F(5,10*M)]]
    elif mode=='rotate':
        v=[1,2]+[0]*(K-2)+[-3]
        def R(i,j):return int(i==j)-F(v[i]*v[j],7)
        w=[]
        for i in range(K+1):
            row=[R(i,j)-sum(R(i,l) for l in range(K))/K for j in range(K)]
            t=2+(sum(R(i,l) for l in range(K))-K*R(i,K))/(2*K)
            w.append([1+d*a for a in row]+[t/M])
    elif mode=='double':
        w=[[1+d*(j==r) for j in range(K)]+[F(2+sgn*(r==K-1),M)]
           for r in range(K) for sgn in (-1,1)]
    elif mode=='linear':
        w=[[1+int(j==r) for j in range(K)]+[F(1+(r!=K-1),M)] for r in range(K)]
    else:raise ValueError(mode)
    _,p,_=score([r[:-1]+[r[-1]*M] for r in w]+[[1]*K+[2]])
    Q=[1+(i==p.index(min(p[:-1])))*d**7 for i in range(K)]+[sum(r[-1] for r in w)/len(w)]
    if mode=='four':Q[-1]*=1-F(3,8)*d
    if mode=='double':Q[-1]/=1+d/K
    Q[p.index(max(p[:-1]))]-=2*d**7
    return w+[Q],M
def scales():
    for mode,k in [('linear',2),('four',2),('double',3),('rotate',3),('rotate',4)]:
        m=40
        prev=None
        for D in [16,64,256,1024]:
            W,M=family(mode,k,m,D)
            assert m>=4*k+2*(len(W)-1)
            (e,A,r),R=measure(W,M,m,k)
            assert R>0
            z=R/e
            print(mode,k,D,'max',A,r,'TV %.6g R %.6g ratio %.6g'%(e,R,z),
                  'slope %.5f'%(log2(z/prev)/log2(64 if mode=='rotate' else 16)) if prev else '')
            prev=z
    for L in [16,256,4096]:
        m=14
        M=m*L
        for power in [1,2,3,4,5]:
            e=F(1,L**power)
            a=min(F(1),F(L,L**(power//2)*(isqrt(L) if power%2 else 1)))/64
            target=min(F(1),L*e/a)
            d=F(isqrt(target.numerator),isqrt(target.denominator))/64
            assert (64*d)**2==target
            assert d*d<=L*e/a/4096
            W=[[F(1,2)+d*v,F(1,2)-d*v,a*t/M] for v,t in zip((1,-2,1),(1,2,3))]
            (err,_,_),loss=measure(W+[[F(1,2)-e/128,F(1,2)+e/128,2*a/M]],M,m,1)
            assert err<=e and loss>=d*a*a/18
            assert loss==4*d*a*a/(3*(1+a)*(1+2*a)*(1+3*a))
        print("joint parameters checked",L)
def independent():
    # Count every original item, no category compression.
    W=[[2,6]+[1]*9,[6,2]+[2]*9,[3,5]+[3]*9,[9,11]+[4]*9]
    brute=max(score([[r[i] for i in J] for r in W])[0]
              for l in range(1,11) for J in combinations(range(11),l))
    assert brute==measure([r[:3] for r in W],9,10,1)[0][0]
    rng=Random(665)
    for trial in range(70):
        h=2+trial%5
        n=8
        W=[[F(rng.randint(1,10))*F(10)**rng.randint(-9,9) for _ in range(n)] for j in range(h+1)]
        if trial%2:W[1]=[a*(1+F(1,10**18)*(j==0)) for j,a in enumerate(W[0])]
        U={0,1}
        def f(J):
            return sum((r[0]*W[-1][1]-r[1]*W[-1][0])/
                sum(r[i] for i in J) for r in W[:-1])
        # Mixed differences vanish above H-1 after clearing denominators.
        def poly(J):
            r=f(J)
            for row in W[:-1]:r*=sum(row[i] for i in J)
            return r
        assert sum((-1)**l*poly(U|set(J)) for l in range(h+1)
                   for J in combinations(range(2,h+2),l))==0
        # Dual identity, independent of the size of a deleted probability.
        for yrow in probabilities(W):
            for y,q in zip(yrow,probabilities(W)[-1]):
                assert y*(1-q)*(y-q)/(1-y)==(y-q)**2/(1-y)+q*(y-q)
    print('individual enumeration, mixed differences and deletion tests OK')
if __name__=="__main__":
    start()
    independent()
    scales()
