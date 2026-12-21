"""Exact finite checks for Rank growth across cubic fields, Python 3.10+.
No Selmer groups or ranks of elliptic curves are computed here.
"""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import prod

def det(g):
    a,b,c,d=g
    return (a*d-b*c)%3

def mul(g,h):
    a,b,c,d=g
    e,f,k,l=h
    return tuple(x%3 for x in (a*e+b*k,a*f+b*l,c*e+d*k,c*f+d*l))

I=(1,0,0,1)
neg=(2,0,0,2)
Mat=set(product(range(3), repeat=4))
GL={g for g in Mat if det(g)}
assert len(GL)==48
def closure(h,g):
    gens=list(h)+[g]
    out=set(h)
    todo=[g]
    while todo:
        x=todo.pop()
        if x not in out:
            out.add(x)
            for y in gens:
                xy=mul(x,y)
                if xy not in out:
                    todo.append(xy)
    return frozenset(out)

triv=frozenset([I])
seen={triv}
pending=[triv]
while pending:
    h=pending.pop()
    for g in GL-h:
        larger=closure(h,g)
        if larger not in seen:
            pending.append(larger)
            seen.add(larger)
def fixes_line(g,v):
    a,b,c,d=g
    x,y=v
    return ((a*x+b*y)*y-(c*x+d*y)*x)%3==0

def width(g):
    if g==I: return 2
    a,b,c,d=g
    return int(det((a-1,b,c,d-1))==0)

def centralizer(h):
    return {x for x in Mat if all(mul(x,g)==mul(g,x) for g in h)}

types=Counter()
for g in seen:
    if not any(det(x)==2 and mul(x,x)==I for x in g): continue
    if any(all(fixes_line(x,v) for x in g) for v in ((0,1),(1,0),(1,1),(1,2))):continue
    h={x for x in g if det(x)==1}
    assert len(centralizer(g))==3 and neg in h
    assert any(width(x)==0 for x in h)
    if len(g)==16:
        assert all(mul(x,x)==neg for x in h-{I,neg}) and len(h)==8
        assert len({x for x in h if x in centralizer(h)})==2
    if len(g)==8:
        A=next(iter(h-{I,neg}))
        assert mul(A,A)==neg
        assert all(mul(x,A)==mul(mul(neg,A),x) for x in g-h)
    types[(len(g),*(sum(width(x)==i for x in g) for i in range(3)),len(centralizer(h)))]+=1
assert set(types)=={(48,27,20,1,3),(16,11,4,1,3),(8,3,4,1,9)}
print('Subgroups in GL2(F3):',len(seen))
for k,v in sorted(types.items()):
    print('Order, three widths, size of commutant over determinant kernel:', k, 'subgroups:', v)
assert F(9,16)**3*4<1
def masses(p):
    return tuple(F(m,p*p+p+1) for m in (F(p*p,6),F(p*p,2),F(p*p,3),p,1))
for p in (2,3,5,11,13,17,19,23,29):
    u=masses(p)
    assert sum(u)==1
    assert 2*(u[0]+u[2])-1==F(-p-1,p*p+p+1)>=F(-3,7)
assert F(1,2)-F(3,7)/4==F(11,28)
p11=masses(11)
positive=p11[0]+p11[2]+p11[4]
r=positive*F(3,4)+(1-positive)*F(1,4)
assert positive==F(123,266) and r==F(64,133)
print('11 local + mass, odd rank parity share under [O]:',positive,r)
for S,expected in [([2],F(1,14)),([2,3,5],F(25,5642))]:
    value=F(3,8)*prod(masses(p)[2] for p in S)
    assert value==expected
    print('2-isogeny lower proportion, primes',S,':',value)
x,y=4,36
assert y*y==x*(x+32)*(x+5)
lam=F(3*x*x+2*37*x+160,2*y)
assert lam==7 and lam**2-37-2*x==x
assert (-10)%3==2 and 16*(37**2-3*160)%3!=0
assert 16*(32*5*27)**2==2**14*3**6*5**2
assert 1+sum((y*y+y-x**3+x*x)%3==0 for x,y in product(range(3),repeat=2))==5
print('Base point, discriminant, and small reduction checks passed.')
for q in (31,43,61,67,73):
    assert all(q%p for p in range(2,1+int(q**0.5)))
    assert q%3==1 and pow(-10,(q-1)//2,q)==q-1

# a1,a2,a3,a4,a6, model discriminant, specified 2-torsion point
models=[
    (0,-1,1,0,0,-11,None),
    (1,0,1,-1,0,-28,(-1,0)),
    (1,1,1,0,0,-15,(-1,0)),
    (0,1,0,-1,0,80,(0,0)),
    (0,-1,0,1,0,-48,(0,0))]
for a,b,c,d,e,delta,pt in models:
    b2,b4,b6=a*a+4*b,2*d+a*c,c*c+4*e
    b8=a*a*e+4*b*e-a*c*d+b*c*c-d*d
    assert -b2*b2*b8-8*b4**3-27*b6**2+9*b2*b4*b6==delta
    c4=b2*b2-24*b4
    for p in (3,5,7,11):
        if not delta%p: assert c4%p
    if pt:
        x,y=pt
        assert y*y+a*x*y+c*y==x**3+b*x*x+d*x+e
        assert 2*y+a*x+c==0

def one(p):
    a=masses(p)
    return a[2]+a[4]
def odd(p):
    return one(p)+masses(p)[0]
share=F(3,4)*(masses(2)[0]+masses(2)[2])*prod(odd(p) for p in (3,5,7,11))
second=F(3,8)*masses(2)[2]*prod(one(p) for p in (3,5,7))*odd(11)
assert F(3,8)*one(2)*one(7)==F(13,342)
assert share>F(816,100000) and second==F(656,705033)
print('Auxiliary primes and five modular models checked.')
print('Simultaneous parity sufficient share:', share, float(share))
print('Four exact gains and one odd, lower bound:', second)
