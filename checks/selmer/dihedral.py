"""Exact rational lower certificates from §6 of Dihedral Layers.
The §7 tests check dimensions of restrictions of alternating forms in the
coordinate normal forms for pairs of subspaces. No Selmer groups are evaluated.
"""
from fractions import Fraction as Q
from math import comb
from itertools import combinations


def verify_restrictions(p,d):
    for u in range(2,d+1):
        for k in range(max(0,2*u-d),u+1):
            # L=<e(0),...,e(u-1)>, R=<e(u-k),...,e(2u-k-1)>.
            P=range(u)
            R=range(u-k,2*u-k)
            # Alternating basis forms restrict to disjoint sets of entries.
            # Each nonzero restriction has at least one unit coefficient.
            restrictions=[]
            for a,b in combinations(range(d),2):
                r={}
                if a in P and b in R:
                    r[(a,b)]=1
                if b in P and a in R:
                    r[(b,a)]=p-1
                if r:
                    restrictions.append(r)
            assert sum(map(len,restrictions))==len({x for r in restrictions for x in r})
            assert len(restrictions)==u*u-comb(k+1,2)
            assert len(restrictions)>=comb(u,2)


def lower(p,h,n=18):
    weights=[Q(1)]
    for j in range(1,n+1):
        weights.append(weights[-1]*Q(p,p**j-1))
    norms=[]
    for bit in [0,1]:
        w=weights[bit::2]
        # The omitted two-step ratios are already less than 1/2.
        last=bit+2*(len(w)-1)
        assert Q(p*p,(p**(last+1)-1)*(p**(last+2)-1))<Q(1,2)
        norms.append(sum(w)+w[-1])
    m=[v/norms[j%2] for j,v in enumerate(weights)]
    out=Q(0)
    for r,wr in enumerate(m):
        for s,ws in enumerate(m):
            if abs(r-s)==h:
                prod=Q(1)
                for j in range(min(r,s)):
                    prod*=1-Q(1,p**(max(r,s)-j))
                out+=wr*ws*prod/2
    return out


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for p,even,odd in [(3,5491,9315),(5,7244,9850),(7,8000,9944),(11,8702,9985)]:
        verify_restrictions(p,12)
        lo=[lower(p,h) for h in (0,1)]
        assert all(10000*x>y for x,y in zip(lo,[even,odd]))
        print(p,[f"{int(x*10**8)//10**6}.{int(x*10**8)%10**6:06d}%" for x in lo])
