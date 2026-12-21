"""Exact arithmetic for the biquadratic example in Relative_BSD.pdf, §17.

Python 3.9 or later. No third-party dependencies. The modular-symbol
calculation determines zero versus nonzero. Its scale is immaterial.
"""
from fractions import Fraction
from math import isqrt

def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))

def legendre(a,p):
    r = pow(a,(p-1)//2,p)
    return -1 if r == p-1 else r

for d,x,y in [(401,Fraction(5),Fraction(1)),(617,Fraction(2,9),Fraction(1,27))]:
    assert prime(d) and d % 8 == 1 and d % 3 == 2
    assert legendre(d,7) == legendre(d,11) == 1
    assert d*y*y == 4*x**3-4*x**2+1
    print('point on',d,'at',x,y)

for d,points,roots,expected in [
    (401,[Fraction(5),Fraction(-94,225)],[36,44,321],[321,36]),
    (617,[Fraction(2,9),Fraction(113,121)],[19,285,313],[313,285])]:
    x=points[1]
    y=Fraction(17,3375) if d==401 else Fraction(47,1331)
    assert d*y*y==4*x**3-4*x**2+1
    assert roots==[z for z in range(d) if (z**3-4*z+4)%d==0]
    invs=[t.denominator*pow(t.numerator,-1,d)%d for t in points]
    assert invs==expected and len(set(invs))==2 and set(invs)<=set(roots)
    print('second point on',d,'at',x,y,'split roots',roots,'inverse coordinates',invs)
for p,target in [(2,5),(3,5),(7,10)]:
    count=1+sum((y*y+y-x**3+x*x)%p==0 for x in range(p) for y in range(p))
    assert count==target
    print('E mod',p,'has',count,'points')

# Primitive plus-symbol coordinates of the level 11 cusp form.
symbol=(-2,0,-10,-5,5,10,10,5,-5,-10,0,2)
inv=[0]+[pow(i,-1,11) for i in range(1,11)]
def index(c,d):
    return c*inv[d%11]%11 if d%11 else 11

def path(a,b):
    """Plus-symbol decomposition of the path from infinity to a/b."""
    u,v=1,0
    while b:
        h,r=divmod(a,b)
        a,b=b,r
        u,v=v,(u+h*v)%11
        yield index(v,u)

def row(positive, negative=()):
    z=[0]*12
    for i in positive:z[i]+=1
    for i in negative:z[i]-=1
    assert sum(a*b for a,b in zip(z,symbol)) == 0
    return list(map(Fraction,z))

equations=[]
for i in range(12):
    c,d=(i,1) if i<11 else (1,0)
    equations.append(row([i,index(d,-c)]))
    equations.append(row([i,index(d,-c-d),index(-c-d,c)]))
    equations.append(row([i],[index(-c,d)]))
# T_2 on {0,infinity}, with eigenvalue -2.
equations.append(row([0]*4,path(1,2)))
basis={}
for z in equations:
    for i,w in sorted(basis.items()):
        z=[x-z[i]*y for x,y in zip(z,w)]
    if any(z):
        k=next(i for i,t in enumerate(z) if t)
        basis[k]=[t/z[k] for t in z]
assert len(basis)==11
print('rational row rank',len(basis),'of 12 columns')
print('primitive vector',symbol)
for primes, target in [((401,),0),((617,),0),((401,617),3200)]:
    d=1
    for p in primes:d*=p
    total=0
    for a in range(1,d):
        sign=1
        for p in primes:sign*=legendre(a,p)
        total+=sign*sum(symbol[i] for i in path(a,d))
    print('signed sum for',d,'=',total)
    assert total==target
