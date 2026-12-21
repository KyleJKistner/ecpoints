#!/usr/bin/env python3
"""Direct test on three genuine pairs, using integer local coordinates throughout.

The smallest example is the fixed seed. The next realizes the reversed
off-diagonal symbols. The last specializes family.tex at m=34,n=65.
No assumption that the asymptotic estimates are effective is necessary.
Run beside referee_check.py, with assertions enabled. Requires SymPy.
"""
from math import gcd, prod
from functools import lru_cache
from itertools import combinations
import sympy as S
import referee_check as h

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

@lru_cache(None)
def certify(N):
    """Verify primality by the complete factorization of N-1 and Lucas' criterion."""
    assert N>=2
    if N==2:
        return
    fac = {int(q):int(e) for q,e in S.factorint(N-1).items()}
    assert prod(q**e for q,e in fac.items())==N-1
    for q in fac:
        certify(q)
        assert any(pow(a,N-1,N)==1 and gcd(pow(a,(N-1)//q,N)-1,N)==1
                   for a in range(2,150))

def verify(u,v,family=False):
    if family:
        assert (u%840,v%840)==(1,0)
        roots = [int(t.subs(h.seed)) for t in h.r]
        e = [int(t.subs(h.seed)) for t in h.e]
        primes = [u-t*v for t in roots]
        outer = h.ref
        masks = [sum(h.unitbit(t,p)<<i for i,t in enumerate(primes)) for p in outer]
        assert masks==h.templates[4][1]
        assert all(v%p==1 for p in outer)
        assert [u%p for p in outer]==[2,6,2,1,12,14,1]
        points = [[min(e)],[e[0],e[1],e[0]+4],[e[0],81],[e[0],25],[e[0],e[1]]]
    else:
        assert (u%840,v%840)==(17,6) and v<u<6*v
        e = [-36,-225,-8100]
        primes = [15*v-u,15*v+u,6*v-u,6*v+u,u-v,u+v]
        outer = []
        points = [[-225],[-36,-225,3],[-36,9],[-225,-2],[-36,-225]]
        ref = [73,107,19,53,11,23]
        flips = {h.unitbit(primes[i],primes[j])^h.unitbit(ref[i],ref[j])
                 for i,j in combinations(range(6),2)}
        assert flips=={int(u!=17)}
        print("Fixed off-diagonal reversal bit",flips)
    places = h.small+outer+primes
    assert len(places)==len(set(places)) and all(q>7 for q in primes)
    for p in places[1:]:
        certify(p)
    d=prod(primes)
    E=[d*j for j in e]
    rows=[]
    for i,p in enumerate(places):
        if i<5:
            assert h.local(d,p)==0
            xs=[d*x for x in points[i]]
        elif p in outer[:6]:
            def v_at(j,k):
                return h.split(E[j]-E[k],p)[0]
            j,k=max(combinations(range(3),2),key=lambda edge:v_at(*edge))
            l=3-j-k
            f=v_at(j,l)
            assert f%2==0 and f<v_at(j,k) and v_at(j,k)%2==1
            z=next(z for z in range(1,p) if h.unitbit(z,p)==1
                   and h.local(z+(E[j]-E[l])//p**f,p)==0
                   and (z+(E[j]-E[l])//p**f)%p)
            xs=[E[j],E[j]+p**f*z]
        else:
            xs=E[:2]
        basis,_=h.integer_basis(E,p,xs)
        rows.extend(h.local_test(p,basis,[h.local(x,p) for x in places]))
    nullity=2*len(places)-h.rank(rows)
    assert nullity==5
    print("Family" if family else "Fixed","pair",(u,v))
    print("Certified six primes",primes)
    print("d =",d,"rank =",h.rank(rows),"nullity =",nullity)
    if not family:
        fifth=h.to_mask(6*primes[0]*primes[-1],places)+(h.to_mask(15*primes[0]*primes[2],places)<<11)
        assert all((r&fifth).bit_count()%2==0 for r in rows)

if __name__=="__main__":
    verify(17,6)
    verify(34457,17646)
    verify(417134039234129642041,361413154735920,True)
