"""Exact identities and all menu masks for the paired construction.
Work in Q[s]/(s^2-3/2) and compare signs using rational arithmetic.
"""
from fractions import Fraction as F
from itertools import product
from math import log2
R=F(3,2)
class Quad:
    __slots__=("a","b")
    def __init__(self,a=0,b=0):
        self.a,self.b=(a.a,a.b) if isinstance(a,Quad) else (F(a),F(b))
    def __add__(self,y):
        y=Quad(y)
        return Quad(self.a+y.a,self.b+y.b)
    __radd__=__add__
    def __neg__(self):return Quad(-self.a,-self.b)
    def __sub__(self,y):return self+-Quad(y)
    def __rsub__(self,y):return -self+y
    def __mul__(self,y):
        y=Quad(y)
        return Quad(self.a*y.a+R*self.b*y.b,self.a*y.b+self.b*y.a)
    __rmul__=__mul__
    def inv(self):
        n=self.a**2-R*self.b**2
        return Quad(self.a/n,-self.b/n)
    def __truediv__(self,y):return self*Quad(y).inv()
    def __rtruediv__(self,y):return self.inv()*y
    def __eq__(self,y):
        z=self-y
        return z.a==z.b==0
    def __lt__(self,y):
        z=self-y
        if z.a*z.b>=0:return z.a<0 or z.b<0
        return (z.a<0)==(z.a**2>R*z.b**2)
    def __gt__(self,y):return Quad(y)<self
    def __float__(self):
        a,b=self.a,self.b
        if a*b>=0:return float(a)+float(b)*float(R)**.5
        return float(a*a-R*b*b)/(float(a)-float(b)*float(R)**.5)
s=Quad(0,1)
a=1/s
def design(K):
    w=[1]*(2*(K//2))+[F(4,3)]*(K%2)
    H=3*(K//2)+2*(K%2)
    D=[[Quad() for _ in range(K)] for _ in range(H)]
    for i in range(K//2):
        for j,z in enumerate([1,-1,0]):
            D[3*i+j][2*i:2*i+2]=[(a+z)/2,(a-z)/2]
    if K%2:D[-2][-1]=D[-1][-1]=s/2
    t=[1,1,4]+[2]*(H-3)
    for i,j,k in product(range(K),repeat=3):
        assert sum(r[i] for r in D)==s
        assert sum(v*r[i] for v,r in zip(t,D))==2*s
        assert sum(r[i]*r[j] for r in D)*w[i]==int(i==j)
        assert sum(r[i]*r[j]*r[k] for r in D)*w[i]*w[i]==a*int(i==j==k)
    return w,D,t
def run(K,N,m=40):
    w,D,t=design(K)
    d=F(1,N)
    M=m*N**2
    H=len(t)
    assert m>=4*(K-1)+2*H
    W=[[v*(1+d*x) for v,x in zip(w,r)]+[Quad(u)/M] for r,u in zip(D,t)]
    W+=[[Quad(x-d**7*(i==0)) for i,x in enumerate(w)]+[2*(1-d*s/H)/M]]
    assert min(min(r) for r in W)>0
    def at(J,r):
        W0=[[row[j] for j in J]+[row[-1]*r] for row in W]
        A=[sum(row).inv() for row in W0]
        p=[sum(x*y for x,y in zip(col[:-1],A))/H for col in zip(*W0)]
        q=[x*A[-1] for x in W0[-1]]
        return sum((max(x-y,Quad()) for x,y in zip(p,q)),Quad()),p,q
    # Pair two is representative of any unmodified pair. Exchangeability
    # of rows within a pair lets us use its count except at the tilt.
    peak=Quad()
    for x,y in product(range(2),repeat=2):
        for counts in product(range(3),repeat=K//2-1):
            for single in range(1+K%2):
                J=[0]*x+[1]*y+[2*j+2+l for j,c in enumerate(counts) for l in range(c)]+[K-1]*single
                if not J:continue
                for r in range(m-len(J)+1):
                    u=at(J,r)[0]
                    peak=max(peak,u)
    _,p,q=at(range(K),M)
    assert min(p[:-1])>p[-1]/M and min(q[:-1])>q[-1]/M
    assert min(q[:-1])==q[0] and min(p[:-1])==p[2]
    loss=p[0]-p[2]
    assert loss>0 and peak>0
    return float(peak),float(loss)
if __name__=="__main__":
    for K in range(4,10):design(K)
    print("Exact moments K=4 through 9")
    for K in [4,5]:
        prev=None
        for N in [32,128,512]:
            e,r=run(K,N,4*(K-1)+2*((3*K+1)//2))
            print(K,N,"TV %.9g regret %.9g"%(e,r),"slope %.6g"%(log2((r/e)/prev)/4) if prev else "",flush=True)
            prev=r/e
