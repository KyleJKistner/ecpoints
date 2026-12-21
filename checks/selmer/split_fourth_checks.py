"""Finite algebra checks for review-split.md and split-fourth.md.

These calculations concern the explicit example, coefficients of crossed
classes, and finite affine sampling. They cannot check global duality,
Kummer identifications, analytic estimates, or any asymptotic theorem.
"""
from fractions import Fraction
from itertools import product
from math import comb
from unittest import TestCase, main

F = range(5)
U = range(1, 5)

def numer(x):
    return x**4 + 20*x*x + 158*x + 21

def denom(x):
    return 4*x**3 - 4*x*x - 40*x - 79

def evaluate_second(f):
    """Polynomial evaluation at the formal root of 5X^2 + 5X - 29."""
    # Recover coefficients by finite differences in binomial basis.
    values = [Fraction(f(i)) for i in range(5)]
    diffs = []
    while values:
        diffs.append(values[0])
        values = [x-y for x,y in zip(values[1:], values)]
    c, d = Fraction(), Fraction()
    a, b = Fraction(1), Fraction()
    for i, v in enumerate(diffs):
        c += v*a
        d += v*b
        a, b = (Fraction(29, 5)*b-i*a)/(i+1), (a-b-i*b)/(i+1)
    return c, d

def crossing(chi, B):
    """Reduce 5B*zeta^(-chi)/pi modulo pi^4 in Z5[zeta_5].

    Here pi = zeta_5 - 1, and 5/pi = -10 - 10*pi - 5*pi^2 - pi^3.
    """
    unit = [-10, -10, -5, -1]
    k = (-chi) % 5
    return tuple(sum(unit[i]*comb(k, n-i)*B for i in range(n+1))%5
                 for n in range(4))

def beta(g):
    return (g[1] // 5 * pow(g[3], -1, 5)) % 5

def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return tuple(i % 25 for i in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))

class Fourth(TestCase):
    def test_example(self):
        self.assertEqual((numer(5),numer(16)),(16*denom(5),5*denom(16)))
        self.assertEqual(evaluate_second(lambda x:numer(x)+(1+x)*denom(x)),(0,0))
        self.assertEqual(evaluate_second(denom),(-Fraction(627,5),-Fraction(44,5)))
        for f in [lambda x:(x-5)*(x-16),lambda x:5*x*x+5*x-29]:
            self.assertEqual([x for x in range(11) if f(x)%11==0],[5])
        for x in range(4):
            X = 5*x-2
            self.assertEqual(125*denom(x),4*X**3+4*X**2-1032*X-11923)
        self.assertEqual(sum((y*y+y-x**3+x*x+10*x+20)%5==0
                             for x,y in product(F,repeat=2))+1,5)

    def test_cocycle(self):
        lifts = [(w*w%5, 5*b, 5*c, w**3%5) for w in U for b,c in product(F,repeat=2)]
        for x,y in product(lifts,repeat=2):
            det = (x[0]*x[3])%5
            self.assertEqual(beta(mul(x,y)), (beta(x)+det**3*beta(y))%5)
        # Every nonzero rank-one nilpotent over F5 whose image differs
        # from <e_M> has a nonzero upper-right coordinate.
        for a,b,c,d in product(F,repeat=4):
            if (a+d)%5==0 and (a*d-b*c)%5==0 and (a or b):
                self.assertNotEqual(b,0)

    def test_fourth_layer(self):
        for c,b,a in product(F,repeat=3):
            self.assertEqual(crossing(c,-a*b),(0,0,0,(a*b)%5))

    def test_last_graph(self):
        # A normalized relaxed class z0 + c*y. Its old contribution
        # is some quadratic in c. The new scalar equals b0+c*y(F).
        for b0,w,A,B,C in product(F,U,F,F,F):
            counts = [0]*5
            for graph,t in product(F,repeat=2):
                c = ((graph-b0)*pow(w,-1,5))%5
                counts[(A*c*c+B*c+C+t)%5] += 1
            self.assertEqual(counts, [5]*5)

    def test_distribution(self):
        p = 5
        g = [Fraction(1)]
        for j in range(1,13):
            g.append(g[-1]*(1-Fraction(1,p**j)))
        for k in range(10):
            prob = Fraction(1,p**(k*(k+2)))/g[k]/g[k+2]*(1-Fraction(1,p**(k+2)))
            if k:
                prob += Fraction(1,p**((k-1)*(k+1)+k+1))/g[k-1]/g[k+1]
            self.assertEqual(prob,Fraction(1,p**(k*(k+1)))/g[k]/g[k+1])
        self.assertEqual(Fraction(11,75)+Fraction(64,75)*Fraction(5,4)*Fraction(4,5)**2,
                         Fraction(311,375))
        self.assertEqual(Fraction(11,75)+Fraction(64,75)*Fraction(5,4)*Fraction(4,5),1)

if __name__ == "__main__":
    main()
