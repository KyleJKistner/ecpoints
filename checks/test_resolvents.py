"""Check finite image, covariance, and width-two bounds in the report.

All computations are over F3 or the rationals and concern the Galois
images only. They do not establish the arithmetic equidistribution input.
"""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main

I, minus = (1, 0, 0, 1), (2, 0, 0, 2)
def det(x):
    a, b, c, d = x
    return (a*d-b*c) % 3

def mult(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return tuple(i % 3 for i in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))

def width(x):
    a, b, c, d = x
    return int(det((a-1, b, c, d-1)) == 0) + int(x == I)

def generated(S, x):
    result, pending = set(S), [x]
    while pending:
        y = pending.pop()
        if y in result:
            continue
        result.add(y)
        pending.extend(mult(y, a) for a in S)
        pending.append(mult(y, x))
    return frozenset(result)

GL = frozenset(g for g in product(range(3), repeat=4) if det(g))
def subgroups():
    seen, pending = set(), [frozenset([I])]
    while pending:
        G = pending.pop()
        if G in seen:
            continue
        seen.add(G)
        pending.extend(generated(G, x) for x in GL-G)
    return seen

def irreducible(G):
    for x, y in [(0, 1), (1, 0), (1, 1), (1, 2)]:
        if all((x*(c*x+d*y)-y*(a*x+b*y)) % 3 == 0 for a, b, c, d in G):
            return False
    return True

class Resolvents(TestCase):
    def test_images(self):
        all_H, rows = subgroups(), set()
        self.assertEqual(len(GL), 48)
        for G in all_H:
            if not irreducible(G) or not any(det(x) == 2 and mult(x, x) == I for x in G):
                continue
            self.assertTrue(any(mult(y, y) == minus for y in G))
            self.assertEqual({x for x in GL if all(mult(x, y) == mult(y, x) for y in G)},
                             {I, minus})
            self.assertEqual(len(G) % 2, 0)
            for H in all_H:
                if H.issubset(G) and len(H)*2 == len(G) and any(det(x) == 2 for x in H):
                    self.assertIn(minus, H)
                    rows.add((len(G), tuple(sum(width(x) == j for x in H) for j in range(3))))
        self.assertEqual(rows, {(8, (1, 2, 1)), (16, (3, 4, 1)), (16, (7, 0, 1))})

    def test_product_covariance(self):
        pairs = [(x, y) for x in GL for y in GL if det(x) == det(y)]
        self.assertEqual(F(sum(width(x)*width(y) for x,y in pairs), len(pairs)), F(61, 288))
        self.assertEqual(F(sum(width(x)**2 for x in GL), len(GL)), F(1, 2))

    def test_contraction(self):
        h = 5
        for w in [1, 2]:
            possible = 3**(w*h)
            surjections = 1
            for i in range(w):
                surjections *= 3**h - 3**i
            failure = F(possible-surjections, possible)
            self.assertLessEqual(failure, F(4, 3**h))
            self.assertLess(failure*2**w+(1-failure)/2**w, F(3, 5))
        self.assertLess((F(3, 5))**4 * 2, 1)

if __name__ == '__main__':
    main()
