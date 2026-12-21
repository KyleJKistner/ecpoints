"""Finite checks for the permutation-index arguments in AUDIT.md.

These tests do not prove any asymptotic estimate for number fields.
"""
from fractions import Fraction
from itertools import product
import unittest


def index(permutation):
    """Number of letters minus the number of cycles, including fixed points."""
    unseen = set(permutation)
    cycles = 0
    for x in permutation:
        if x not in unseen:
            continue
        cycles += 1
        while x in unseen:
            unseen.remove(x)
            x = permutation[x]
    return len(permutation) - cycles


def line(x):
    a, b = x
    if not (a or b):
        raise ValueError("zero has no projective line")
    return min(x, (-a % 3, -b % 3))


class CountingTests(unittest.TestCase):
    def test_prime_step_indices(self):
        for p in (5, 7, 11, 13, 17, 19, 23):
            for a in range(1, p):
                h0 = next(j for j in range(1, p) if pow(a, j, p) == 1)
                for b in range(p):
                    affine = {x: (a*x+b) % p for x in range(p)}
                    if a == 1:
                        self.assertEqual(index(affine), (p-1) if b else 0)
                        continue
                    for h in range(h0, p, h0):
                        if (p-1) % h:
                            continue
                        cyclic = {i: (i+h//h0) % h for i in range(h)}
                        self.assertEqual(h*index(affine), (p-1)*index(cyclic))
                        self.assertLessEqual(Fraction(4+h, 2*(p-1)), 1)

    def test_affine_degree_nine(self):
        # All 432 elements of AGL(2,3). The inverse transpose acts on
        # nonzero dual vectors and on their four projective lines.
        vectors = list(product(range(3), repeat=2))
        checked = 0
        for a, b, c, d in product(range(3), repeat=4):
            det = (a*d-b*c) % 3
            if not det:
                continue
            inv = pow(det, -1, 3)
            dual = {(x, y): ((d*x-c*y)*inv % 3, (-b*x+a*y)*inv % 3)
                    for x, y in vectors if x or y}
            projective = {line(v): line(w) for v, w in dual.items()}
            self.assertEqual(len(projective), 4)
            for u, v in vectors:
                affine = {(x, y): ((a*x+b*y+u) % 3, (c*x+d*y+v) % 3)
                          for x, y in vectors}
                i = index(affine)
                self.assertGreaterEqual(i, index(dual))
                self.assertGreaterEqual(index(dual), 2*index(projective))
                if i and not index(dual):
                    self.assertEqual(i, 6)
                if i and not index(projective):
                    self.assertGreaterEqual(i, 4)
                checked += 1
        self.assertEqual(checked, 432)

    def test_dyadic_exponents(self):
        # Worst exponents at the two ends of the dyadic ranges in degree 9.
        for t in (Fraction(0), Fraction(1, 2)):
            projective = Fraction(3, 2)*t + Fraction(1, 2) + (1-2*t)/4
            self.assertLessEqual(projective, Fraction(5, 4))
        for combined in (Fraction(0), Fraction(1)):
            two_orbits = combined + (1-combined)/6
            self.assertLessEqual(two_orbits, 1)


if __name__ == "__main__":
    unittest.main()
