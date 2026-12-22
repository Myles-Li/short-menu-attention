"""Rational tensor audit for the seven-head example.

Only the symmetric contrasts involve radicals. Sum the two signs first,
so their squared factors are the only data needed through degree three.
"""
from fractions import Fraction as F
from itertools import product
K=5
scale=F(21,10)
def center(x):
    return [F(v)-F(sum(x),K) for v in x]
def diff(x,y):
    return [a-b for a,b in zip(x,y)]
def add(x,y):
    return [a+b for a,b in zip(x,y)]
def correct(x):
    return center([0,0,0,0,x[4]/24])
def rows(x):
    z=-x[4]/4
    r=(x[0]+x[1]-x[2]-x[3])/4
    a=(x[0]-x[1])/2
    b=(x[2]-x[3])/2
    # Each triple gives base, coefficient of a square root, and radicand.
    return [(z+F(4,3)*r,a,scale),(z-F(4,3)*r,b,scale),(z,r,F(29,45)),(-6*z,0,0)]
def moment(*vecs,weighted=False,full=False):
    T=[1,1,4,2]
    total=F(0)
    for h,group in enumerate(zip(*(rows(x) for x in vecs))):
        p,q=F(1),F(0)
        for x,y,c in group:p,q=p*x+q*y*c,p*y+q*x
        total+=p*(1 if h==3 else 2)*(T[h] if weighted else F(1,5+T[h]) if full else 1)
    return total
def e(i):return center([int(j==i) for j in range(K)])
for i in range(K):
    x=e(i)
    assert moment(x)==moment(x,weighted=True)==0
    for j in range(K):
        y=e(j)
        assert moment(x,y)==scale*sum(a*b for a,b in zip(x,y))
        for l in range(K):
            v=e(l)
            w=add(add(x,y),v)
            assert moment(w,w,w)==scale*(F(4,3)*sum(a**3 for a in w)+w[4]/4*sum(a*a for a in w))
            # Verify the polarized form on a full spanning set.
            assert moment(x,y,v)==scale*(F(4,3)*sum(a*b*c for a,b,c in zip(x,y,v))
                +sum((x[4]*b*c+y[4]*a*c+v[4]*a*b)/12 for a,b,c in zip(x,y,v)))
count=0
for mask in product(range(2),repeat=K):
    s=sum(mask)
    if not s:continue
    x=center(mask)
    for i,j in product(range(K),repeat=2):
        if mask[i]*mask[j]==0:continue
        u=diff(e(i),e(j))
        assert moment(u)==moment(correct(u))==moment(u,weighted=True)==0
        assert moment(u,x)==0
        assert moment(u,x,x)==s*(moment(correct(u),x)+moment(u,correct(x)))
        count+=1
for i in range(4):assert moment(diff(e(i),e(4)),full=True)/7==F(1,882)
print("Masks 31, ordered comparisons",count,"full slope 1/882")
