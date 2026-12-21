"""Finite checks for BSD_Orientation §§3,5,8,9 using standard Python only.

No Iwasawa or global Selmer theorem is verified here. Modular-symbol rows
are reconstructed directly and lifted to exact primitive integer vectors.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import gcd, isqrt
import unittest


def edge(c,d):
    return c*pow(d,-1,563) % 563 if d % 563 else 563


def path(a,b,parity):
    """List signed indices of edges on the path from infinity to a/b."""
    pp,q = 1,0
    sign = parity
    while b:
        u,r = divmod(a,b)
        pp,q = q,pp+u*q
        yield edge(q,pp),sign
        a,b = b,r
        sign *= parity


def relations(parity):
    for c,d in [(i,1) for i in range(563)] + [(1,0)]:
        p = edge(c,d)
        yield [(p,1),(edge(d,-c),1)]
        yield [(p,1),(edge(d,-c-d),1),(edge(-c-d,c),1)]
        yield [(p,1),(edge(-c,d),-parity)]
    for j in range(101):
        a,b = (1,j) if j else (0,1)
        yield sum((list(path(c,d,parity)) for c,d in
                   [(a,b),(2*a,b),(a,2*b),(a+b,2*b)]),[])


def manin(parity):
    """Sparse Gaussian elimination modulo 101 followed by an exact lift."""
    rows = list(relations(parity))
    pivots = {}
    p = 101
    for row in rows:
        v = {}
        for j,k in row:
            v[j] = (v.get(j,0)+k) % p
        v = {j:k for j,k in v.items() if k}
        while v:
            i = min(v)
            if i not in pivots:
                inv = pow(v[i],-1,p)
                pivots[i] = {j:(k*inv) % p for j,k in v.items()}
                break
            a = v[i]
            for j,k in pivots[i].items():
                c = (v.get(j,0)-a*k) % p
                if c:
                    v[j] = c
                else:
                    v.pop(j,None)
    assert len(pivots)==563
    z = [1]*564
    for i in sorted(pivots,reverse=True):
        z[i] = -sum(k*z[j] for j,k in pivots[i].items() if j!=i) % p
    for k in range(1,51):
        y = [((k*x+50) % 101)-50 for x in z]
        if all(sum(a*y[j] for j,a in row)==0 for row in rows):
            g = gcd(*y)
            return [x//g for x in y]
    raise AssertionError('failed to lift primitive vector')


def value(y,a,b,parity=1):
    return sum(y[j]*s for j,s in path(a,b,parity))


def group_count(p):
    # Count using the discriminant (x+1)^2+4(x^3+x^2-15x+16).
    if p==2:
        return 1+sum((y*y+x*y+y-x**3-x*x+15*x-16) % 2==0
                     for x,y in product((0,1), repeat=2))
    squares = {x*x % p for x in range(1,p)}
    return p+1+sum(0 if r==0 else (1 if r in squares else -1)
                   for r in ((4*x**3+5*x*x-58*x+65) % p for x in range(p)))


def trace_coeffs():
    a = [0,1]
    for n in range(2,251):
        p = next((d for d in range(2,isqrt(n)+1) if n%d==0),n)
        if p==n:
            a.append(n+1-group_count(n))
        else:
            m = n//p
            a.append(a[p]*a[m]-(p*a[m//p] if m%p==0 else 0))
    return a


def bounds(x):
    # Bounds on exp(-x) for x>0 via rational interval repeated squaring.
    S = 10**16
    h = 2**32
    den = h*x.denominator
    u = x.numerator
    assert 0<u<den
    lo = (den-u)*S//den
    hi = -((-S*den)//(den+u))
    for _ in range(32):
        lo = lo*lo//S
        hi = -((-hi*hi)//S)
    return F(lo,S),F(hi,S)


def verify_sign(a,even):
    # Exact exponential tails under Archimedean bounds for pi and sqrt(563).
    assert 237276**2<563*10**8<237277**2
    c = 7 if even else 11
    t1 = F(2*333*10**4,106*c*237277)
    t2 = F(2*355*10**4,113*c*237276)
    N = 140 if even else 250
    total = 0
    for n in range(1,N+1):
        if even:
            j = min(n % 7,7-(n%7))
            s = [F(2),F(40096,100000),F(-112349,100000),F(-27748,100000)][j]
            # Each approximation is within 1/10000. Proved below.
            s -= F(1,10000) if a[n]>0 else -F(1,10000)
        else:
            s = 0 if n%11==0 else (1 if (n%11) in {1,3,4,5,9} else -1)
        b = a[n]*s
        q = bounds(n*t2)[0] if b>=0 else bounds(n*t1)[1]
        total += b*q/n
    q = bounds(t1)[1]
    return total,(4 if even else 2)*bounds((N+1)*t1)[1]/(1-q)


def division_square(m,point,p):
    # For the three integral points, y=x. Use the usual division-polynomial
    # recurrences; no rational-coordinate growth is involved.
    x,y=point
    b2,b4,b6,b8 = 5,-29,65,-129
    psi2 = (2*y+x+1) % p
    @lru_cache(None)
    def psi(i):
        if i<2:
            return i
        if i==2:
            return psi2
        if i==3:
            return (3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8) % p
        if i==4:
            return psi2*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+10*b8*x*x
                         +(b2*b8-b4*b6)*x+b4*b8-b6*b6) % p
        n=i//2
        if i%2:
            return (psi(n+2)*psi(n)**3-psi(n-1)*psi(n+1)**3) % p
        return psi(n)*pow(psi2,-1,p)*(psi(n+2)*psi(n-1)**2-psi(n-2)*psi(n+1)**2) % p
    assert psi(m)==0
    return -pow(psi(m-1)*psi(m+1),-1,p) % p


def labels(p,seed,q):
    # The specified marking is evaluated by a table on powers of one unit.
    assert (p-1)%q==0
    tab = [None]*p
    t = 1
    for i in range(p-1):
        if tab[t] is not None:
            assert tab[t]==i%q
        tab[t]=i%q
        t=t*seed % p
    # Extend to every element by prime-to-q cosets if necessary.
    for j in range(1,p):
        if tab[j] is not None:
            continue
        t=j
        d=1
        while tab[t] is None:
            t=t*j % p
            d+=1
        assert gcd(d,q)==1
        v=tab[t]*pow(d,-1,q)%q
        known=[(a,b) for a,b in enumerate(tab) if b is not None]
        for i in range(1,d):
            for a,b in known:
                tab[a*pow(j,i,p)%p]=(b+i*v)%q
    return tab


def modular_block(v,p,q,h):
    # Group bins for product characters of two distinct conductors.
    ans = [[0]*h for _ in range(h)]
    lp = labels(p,3 if p==7 else 2,h) if p!=1 else [0]
    lq = labels(q,2,h) if q!=1 else [0]
    f=p*q
    # Only half the symbols are needed in even parity.
    for a in range(1,1+f//2):
        i,j=lp[a%p],lq[a%q]
        if i is not None and j is not None:
            ans[i][j]+=2*value(v,a,f)
    return ans


def projection(block,i,j,h):
    v=[0]*h
    for a,row in enumerate(block):
        for b,x in enumerate(row):
            v[(i*a+j*b)%h]+=x
    return v


class OrientationChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.even = manin(1)
        cls.odd = manin(-1)
        if value(cls.even,1,7)<0:
            cls.even = [-n for n in cls.even]
        if value(cls.odd,4,11,-1)<0:
            cls.odd = [-n for n in cls.odd]

    def test_sign_bounds(self):
        a=trace_coeffs()
        self.assertEqual([group_count(p) for p in (2,3,7,13,17)],[4,5,13,12,21])
        # c_i=cos(2*pi*i/7), i=1,2,3. Their polynomial has one root in
        # each indicated interval by sign change; monotonicity orders them.
        poly=lambda x: 8*x**3+4*x**2-4*x-1
        c = [62349,-22252,-90097]
        for x in c:
            self.assertLess(poly(F(x-1,100000))*poly(F(x+1,100000)),0)
        for j,t in enumerate((40096,-112349,-27748)):
            self.assertLessEqual(abs(c[j]+c[(j+1)%3]-t)+2,10)
        lo,tail=verify_sign(a,True)
        self.assertGreater(lo,F(5,2))
        self.assertLess(tail,F(53,100))
        lo,tail=verify_sign(a,False)
        self.assertGreater(lo,F(7,10))
        self.assertLess(tail,F(21,100))
        z=F(77,100)
        self.assertLess(bounds(F(2*333*10**4,106*237277))[1],z)
        total=0
        for n in range(2,41):
            total+=(n-1)*a[n]*z**(n-2)
            self.assertLessEqual(total,-1)
        self.assertLess(2*40*41*z**39/(1-42*z/40),F(65,100))

    def test_modular_symbols(self):
        self.assertEqual([value(self.even,0,1),value(self.even,1,3)],[0,0])
        for b,w in [(7,[1,2,3]),(9,[1,2,4])]:
            self.assertEqual([value(self.even,a,b) for a in w],[1,1,-2])
        self.assertEqual([value(self.odd,a,11,-1) for a in range(1,6)],[0,0,0,4,0])

    def test_tame_units(self):
        tests={7:(13,[2,4,1]),37:(44,[10,26,33]),19:(23,[6,4,5]),
               73:(68,[8,36,65]),541:(529,[222,211,418]),
               1297:(1300,[987,691,368])}
        for p,(m,units) in tests.items():
            self.assertEqual(group_count(p),m)
            self.assertEqual([division_square(m,S,p) for S in ((1,1),(4,4),(-4,7))],units)

    def test_primitive_evaluations(self):
        for p,q,k in [(7,37,1),(19,73,2),(541,1297,3)]:
            h=3**k
            a,b,c=(modular_block(self.even,x,y,h) for x,y in ((p,1),(1,q),(p,q)))
            count=0
            for t in range(1,k+1):
                r=3**t
                for i,j in [(1,j) for j in range(r)]+[(i,1) for i in range(0,r,3)]:
                    v=projection(a if j==0 else b if i==0 else c,i,j,r)
                    # Evaluate in the uniformizer pi=zeta_r-1. For r>=9
                    # the first coefficients modulo 3 detect valuation 2.
                    if r==3:
                        norm=sum(x*x for x in v)-v[0]*v[1]-v[1]*v[2]-v[2]*v[0]
                        self.assertEqual(norm%9,0)
                        self.assertNotEqual(norm%27,0)
                        if k==1:
                            self.assertEqual(v,[2,-4,2] if j==0 else [-8,4,4] if i==0 else [-2,4,-2])
                    else:
                        self.assertEqual(sum(v)%3,0)
                        self.assertEqual(sum(i*x for i,x in enumerate(v))%3,0)
                        self.assertNotEqual(sum(i*(i-1)*x for i,x in enumerate(v))%3,0)
                    count+=1
            self.assertEqual(count,2*(h-1))

    def test_pencil_law(self):
        for p in (3,5):
            matrices=list(product(range(p),repeat=3))
            count=Counter()
            for (a,b,c),(d,e,f) in product(matrices,repeat=2):
                j=(d*f-e*e)%p==0
                j+=sum(((a+t*d)*(c+t*f)-(b+t*e)**2)%p==0 for t in range(p))
                count[j]+=1
            self.assertEqual(F(count[0],p**6),F((p-1)**2*(p*p-1),2*p**4))
            if p==3:
                self.assertEqual([count[j] for j in range(5)],[144,264,288,0,33])


if __name__=='__main__':
    unittest.main()
