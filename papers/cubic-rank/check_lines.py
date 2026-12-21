"""Verify the two incidence moments used in Cubic_Heights.
Tests the standard model of y^2=x^3-x and y^2=x^3-x+1.
The first has CM, the second does not. This is a finite check only.
"""
from itertools import product
from math import isqrt
if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")
def primality(n):
    return n >= 2 and not any(n % p == 0 for p in range(2, isqrt(n)+1))
for a, b in [(-1,0),(-1,1)]:
    tested=0
    for p in range(5,102):
        if not primality(p) or (4*a**3+27*b**2)%p==0:
            continue
        pts=[(x,y) for x,y in product(range(p),repeat=2) if (y*y-x**3-a*x-b)%p==0]
        n=1+len(pts)
        # p^2 lines y=m*x+c, p vertical x=c, and line at infinity.
        npts=[0]*(p*p)+[1]*p+[1]
        for x,y in pts:
            for m in range(p):
                npts[m*p+(y-m*x)%p]+=1
            npts[p*p+x]+=1
        assert sum(npts)==n*(p+1)
        assert sum(v*(v-1) for v in npts)==n*(n-1)
        assert max(npts)<=3
        tangents={p*p+p}
        for x,y in pts:
            if y==0:
                tangents.add(p*p+x)
            else:
                slope=(3*x*x+a)*pow(2*y,-1,p)%p
                tangents.add(slope*p+(y-slope*x)%p)
        assert len(tangents)==n
        assert all(v in (0,1,3) for i,v in enumerate(npts) if i not in tangents)
        tested+=1
    print("a =",a,"b =",b,"matched both local moments and all tangent lines for",tested,"good primes")
