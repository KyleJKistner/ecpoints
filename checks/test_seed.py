"""Exact checks, including analytic ranks, for Relative_BSD 17.7.

This script uses integers and rational numbers only. The final check bounds a
Mellin integral on geometrically spaced intervals. It relies mathematically on
modularity, the functional equation, the sign and the rank-zero implication
described in the accompanying audit.
"""
from fractions import Fraction as F
from math import isqrt
import unittest


def square_symbols(p):
    s = [-1]*p
    s[0] = 0
    for n in range(1, p):
        s[(n*n) % p] = 1
    return s


def rank(rows):
    a = [[F(x) for x in row] for row in rows]
    r = 0
    for j in range(len(a[0])):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        a[i], a[r] = a[r], a[i]
        row = [x/a[r][j] for x in a[r]]
        for i in range(r+1, len(a)):
            a[i] = [x-a[i][j]*y for x, y in zip(a[i], row)]
        r += 1
    return r


def proj(c, d):
    return (c * pow(d, -1, 11)) % 11 if d % 11 else 11


def manin_relations():
    rows = []
    for c, d in [(i, 1) for i in range(11)] + [(1, 0)]:
        p = proj(c, d)
        r = [0]*12
        r[p] += 1
        r[proj(d, -c)] += 1
        rows.append(r)
        r = [0]*12
        r[p] += 1
        r[proj(d, -c-d)] += 1
        r[proj(-c-d, c)] += 1
        rows.append(r)
        r = [0]*12
        r[p] += 1
        r[proj(-c, d)] -= 1
        rows.append(r)
    r = [0]*12
    r[0] = 4
    r[11] = r[2] = -1
    rows.append(r)
    return rows


def quadratic_twist_sum(v):
    # Reduce {infinity, a/D} using the successive continued-fraction paths.
    s, t = square_symbols(401), square_symbols(617)
    table = [[v[proj(i, j)] if i or j else None for j in range(11)]
             for i in range(11)]
    D = 401*617
    total = 0
    for a in range(1, D):
        sign = s[a % 401]*t[a % 617]
        if not sign:
            continue
        h, k, old, curr = D, a, 0, 1
        subtotal = v[11]
        while k:
            b, r = divmod(h, k)
            old, curr = curr, (b*curr+old) % 11
            subtotal += table[curr][old]
            h, k = k, r
        total += sign*subtotal
    return total


def coefficients(N):
    # q prod (1-q^n)^2 (1-q^(11n))^2 via Euler's pentagonal theorem
    def multiply(v, u):
        result = [0]*(N+1)
        for k in range(-isqrt(N)-1, isqrt(N)+2):
            e = u*k*(3*k-1)//2
            sign = 1 if k % 2 == 0 else -1
            for i in range(N+1-e):
                result[i+e] += sign*v[i]
        return result
    a = [0, 1] + [0]*(N-1)
    for u in (1, 1, 11, 11):
        a = multiply(a, u)
    return a


N = 12000
J = 1100
SCALE = 10**22
H = 2**40


def ceildiv(a, b):
    return -(-a//b)


def q_bounds(d):
    # 333/106 < pi < 355/113, certified separately by Machin's identity.
    # 33166247/10^7 < sqrt(11) < 33166248/10^7
    assert 33166247**2 < 11*10**14 < 33166248**2
    cmin = (F(2*333*10**7, 106*33166248*d)*SCALE).__floor__()
    cmax = (F(2*355*10**7, 113*33166247*d)*SCALE).__ceil__()
    assert cmin >= 3*SCALE//1000
    for j in range(J+1):
        # q_j = exp(-c*(101/100)^j).
        # Use (1-x/H)^H <= exp(-x) <= (1+x/H)^(-H).
        assert 0 < cmin <= cmax < H*SCALE
        lo = SCALE-ceildiv(cmax,H)
        hi = ceildiv(SCALE*SCALE*H, SCALE*H+cmin)
        for _ in range(40):
            lo = lo*lo//SCALE
            hi = ceildiv(hi*hi,SCALE)
        yield lo,hi
        cmin = 101*cmin//100
        cmax = ceildiv(101*cmax,100)


def mellin_lower(a, d):
    """Return a certified integer lower bound for c I_2 / log(101/100)^2."""
    signs = square_symbols(d)
    b = [signs[n % d]*an for n,an in enumerate(a)]
    total = 0
    for j,(lo,hi) in enumerate(q_bounds(d)):
        L,U = SCALE,SCALE
        pos = neg = 0
        for n in range(1,N+1):
            L = L*lo//SCALE
            U = ceildiv(U*hi,SCALE)
            an = b[n]
            if an > 0:
                pos += an*L//n
            elif an < 0:
                neg += an*U//n
            if U < 10**7:
                # Every true subsequent power is <= U / SCALE.
                neg -= 2*(N-n)*U
                break
        total += max(0,2*j-1)*pos+(2*j+1)*neg
    # Bound both omitted negative tails together by 1 scaled integral unit.
    base = F(1000,1003)
    r = F(100000,100003)**(N+1)
    assert r < F(3,4)
    assert 2*base**(N+1)/(1-base) * 28 < F(1,2)
    # j>=J+1. At j=J, c t_j>100, and subsequent increments exceed 1.
    assert 3*101**J > 100000*100**J
    assert 4*F(1,2)**100 * ((2*J+1)*2+4) < F(1,2)
    return total//SCALE-1


class SeedChecks(unittest.TestCase):
    def test_seed_arithmetic(self):
        data = {
            401: ([36, 44, 321], [(F(5), F(1)), (F(-94,225), F(17,3375))]),
            617: ([19, 285, 313], [(F(2,9),F(1,27)),(F(113,121),F(47,1331))])
        }
        for p in (2,3,7):
            self.assertEqual(1+sum((y*y+y-x**3+x*x) % p == 0
                                  for x in range(p) for y in range(p)), 10 if p==7 else 5)
        for p,(roots,points) in data.items():
            self.assertTrue(all(p % d for d in range(2,isqrt(p)+1)))
            self.assertEqual(p % 8,1)
            self.assertEqual(square_symbols(3)[p % 3],-1)
            for v in (7,11):
                self.assertEqual(square_symbols(v)[p % v],1)
            self.assertEqual([z for z in range(p) if (z**3-4*z+4) % p==0], roots)
            inv=[]
            for x,y in points:
                self.assertEqual(p*y*y,4*x**3-4*x*x+1)
                inv.append(x.denominator*pow(x.numerator,-1,p) % p)
            self.assertEqual(inv,[321,36] if p==401 else [313,285])

    def test_manin(self):
        v = [-2,0,-10,-5,5,10,10,5,-5,-10,0,2]
        rows = manin_relations()
        self.assertEqual(rank(rows),11)
        for row in rows:
            self.assertEqual(sum(a*b for a,b in zip(row,v)),0)
        self.assertEqual(quadratic_twist_sum(v),3200)

    def test_mellin(self):
        def machin(n):
            return 16*sum(F((-1)**j,(2*j+1)*5**(2*j+1)) for j in range(n)) \
                 - 4*sum(F((-1)**j,(2*j+1)*239**(2*j+1)) for j in range(n+1))
        self.assertTrue(F(333,106)<machin(8)<machin(9)<F(355,113))
        a = coefficients(N)
        self.assertEqual(a[1:12],[1,-2,-1,2,1,2,-2,0,-2,-2,1])
        self.assertTrue(all(abs(an)<=2*n for n,an in enumerate(a)))
        for d in (401,617):
            n = mellin_lower(a,d)
            print('d',d,'certified scaled second moment lower bound',n)
            self.assertGreater(n,0)


if __name__ == '__main__':
    unittest.main()
