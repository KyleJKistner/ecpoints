"""Finite inequalities supporting the proposed Twist_Quartets improvements.
No field distributions are tested. Only the standard library is needed.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb
from unittest import TestCase, main


def span(*vectors):
    vs = {0}
    for v in vectors:
        vs.update({v ^ w for w in vs})
    return frozenset(vs)


def dual(u):
    # Standard symplectic pairing in each coordinate plane.
    def swap(x):
        return ((x & 5) << 1) | ((x & 10) >> 1)
    return frozenset(x for x in range(16)
                     if all(bin(swap(x) & v).count('1') % 2 == 0 for v in u))


def axis(u):
    return sum(len(u & a) - 1 for a in (span(1, 2), span(4, 8)))


def successful(u):
    return sum(len(u & span(x, y)) == 1 for x, y in product((1, 2), (4, 8)))


def fraction(m, cut):
    weighted = sum(Q(comb(m, j)*3**(m-j), 4**m)*(j-cut)
                   for j in range(cut+1, m+1))
    return Q(3, 4)-4*weighted/(m-3*cut)


class FourPatterns(TestCase):
    def test_sum(self):
        spaces = {span(*vs) for d in range(5) for vs in combinations(range(1, 16), d)}
        self.assertEqual(len(spaces), 67)
        n = 0
        # If k or k' exceeds 1, the penalty alone makes the bound trivial.
        for k, j in product((0, 1), repeat=2):
            for u in spaces:
                if len(u) != (1 << (2-k+j)):
                    continue
                n += 1
                stable = successful(u) if k == 0 else 0
                a = (1 << k)*axis(u) + (1 << j)*axis(dual(u))
                self.assertGreaterEqual(4*stable+a+4*((1 << k)+(1 << j)-2), 6)
        self.assertEqual(n, 100)
        print("Distinct spaces and dimension-compatible cases", len(spaces), n)

    def test_inert_budget(self):
        self.assertGreater(fraction(13, 3), Q(1, 60))
        self.assertGreater(fraction(41, 12), Q(3, 8))
        print("m = 13, guaranteed conditional fraction", fraction(13, 3))
        print("m = 41, guaranteed conditional fraction", fraction(41, 12))


if __name__ == "__main__":
    main()
