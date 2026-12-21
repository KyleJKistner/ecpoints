"""Finite checks for the nonabelian Selmer drafts. Python 3.10+, standard library.
These are tests of the finite algebra and lift formulas, not proof of a limit.
"""
from collections import Counter
from itertools import product, combinations
from math import prod, isqrt
from fractions import Fraction

def vectors(p, n):
    return list(product(range(p), repeat=n))

def line(v,p):
    a,b=v
    return (b*pow(a,-1,p))%p if a else p if b else None

def bracket(h,f,p,star):
    if star:
        return tuple((h[0]*v-u*f[0])%p for u,v in zip(h[1:],f[1:]))
    return tuple((h[i]*f[j]-f[i]*h[j])%p for i,j in combinations(range(len(h)),2))

def masses(p,n,star):
    # Enumerate every compatible (h,f). Exactly (p-1)|C|/p central
    # labels give nonzero projected central inertia at rho(h)=0.
    A=vectors(p,n)
    c=p**(n-1 if star else n*(n-1)//2)
    N,Z=Counter(),Counter()
    triples=0
    for h in A:
        d=line(h[:2],p)
        for f in A:
            if any(bracket(h,f,p,star)):
                continue
            triples+=c-int(not any(h))
            if d is not None:
                N[d]+=c
            elif (k:=line(f[:2],p)) is not None:
                Z[k]+=(p-1)*(c//p)
    assert triples % ((p-1)*len(A))==0
    assert len(N)==p+1 and N.keys()==Z.keys()
    for k in N:
        assert Z[k]*p*p==(p-1)*N[k]
    balanced = 2*max(N.values())<=sum(N.values())
    assert balanced==(not star or n<=3)
    if star:
        assert N[p]==p**(n-2)*N[0]
    else:
        assert len(set(N.values()))==1
    drift=Fraction(0)
    if star:
        other=sum(N.values())-N[p]
        width1=Fraction(1,p)
        width2=Fraction(1,p*(p*p-1))
        drift=((width1+2*width2)*(N[p]-other)
               +2*width2*(Z[p]-sum(Z[l] for l in range(p)))
               -width1*sum(Z[l] for l in range(p)))/((p-1)*len(A))
        assert (drift>0)==(n>=4)
    print("p",p,"dim A",n,"star" if star else "free",
          "b",triples//((p-1)*len(A)), "balance",balanced,
          "Nmax/Nmin",Fraction(max(N.values()),min(N.values())),
          "star excess per T",drift if star else "-")

def det(x,y):
    return (x[0]*y[1]-x[1]*y[0])%3

def symbols(q):
    # A fixed choice of the two markings for every prime.
    if q==3:
        return lambda r: next(i%3 for i in range(6) if pow(2,i,9)==r%9)
    z=next(pow(i,(q-1)//3,q) for i in range(2,q) if pow(i,(q-1)//3,q)!=1)
    table={1:0,z:1,z*z%q:2}
    return lambda r:table[pow(r,(q-1)//3,q)]

def heisenberg_counts(Y):
    # Direct finite implementation for the p=3 regular height X=Y^18.
    # Quotient by GL2 by fixing the first independent columns.
    primes=[i for i in range(7,Y+1,6) if all(i%d for d in range(2,isqrt(i)+1))]
    table={q:symbols(q) for q in [3]+primes}
    A=vectors(3,2)
    counts=Counter()
    def supports(prefix,start,n):
        yield prefix,n
        for i in range(start,len(primes)):
            q=primes[i]
            if q*n>Y:
                break
            yield from supports(prefix+[q],i+1,n*q)
    for qs,n in supports([],0,1):
        if not qs: continue
        if len(qs)==1 and (n**18 * 3**48 > Y**18):
            # A single tame prime requires h_3 independent, and
            # χ_q(3) nonzero for wild noncommutation. Commuting
            # is possible too, so use the weaker bound 36.
            if n*9>Y: continue
        I=[3]+qs
        for i,j in combinations(range(len(I)),2):
            for mid in product(range(3),repeat=j-i-1):
                for end in product(A,repeat=len(I)-1-j):
                    h=[(0,0)]*i+[(1,0)]+[(a,0) for a in mid]+[(0,1)]+list(end)
                    def row(u):
                        return sum(det(h[u],h[v])*table[r](I[u])
                                   for v,r in enumerate(I) if u!=v)%3
                    if any(row(u) for u in range(1,len(I))):continue
                    tame=prod(2 if x==(0,0) else 3 for x in h[1:])
                    wild={0:1,36:2} if h[0]==(0,0) else {48 if row(0) else 36:3}
                    for e,m in wild.items():
                        assert (m*tame)%9==0
                        if n**18*3**e<=Y**18:counts[e]+=m*tame//9
    print("H3 lift-formula count at X =",Y,"^18 by wild exponent",sorted(counts.items()),"total",sum(counts.values()))

if __name__=="__main__":
    for p in (3,5,7):
        for n in (2,3):
            masses(p,n,False)
        for n in (3,4):
            masses(p,n,True)
    for Y in (100,1000,10000):
        heisenberg_counts(Y)
