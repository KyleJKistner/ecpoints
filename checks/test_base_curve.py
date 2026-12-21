"""Finite checks for Proposition 9.1 of text/bsd/Primitive_BSD.txt, pp. 28–30.

Run with python3 -B checks/test_base_curve.py -v from the repository root.
The equations and proposed integer vectors are transcribed from the draft.
These tests assume its modularity, period and Hecke identities, Mellin formula,
exponential-integral bounds and coefficient estimate. They check arithmetic
only. They do not establish a rank, a theorem about all characters, or the
Heegner point and Euler system inputs to Theorem 10.1.
"""

from fractions import Fraction
from math import factorial, gcd
import unittest


def trace_at(p):
    """Count affine points of y² + y = x³ − x. The point at infinity cancels."""
    affine = sum((y*y + y - x**3 + x) % p == 0
                 for x in range(p) for y in range(p))
    return p - affine


def column(c, d):
    """Index (c : d) in P¹(F₃₇), with infinity last."""
    if d % 37:
        return c * pow(d, -1, 37) % 37
    if c % 37:
        return 37
    raise ValueError("The zero pair has no projective class")


def relation(*terms):
    row = [0] * 38
    for c, d, coefficient in terms:
        row[column(c, d)] += coefficient
    return row


def symbol_equations(sign):
    # Lines 1578–1587. Include the extra Hecke equations for each parity.
    rows = []
    for c, d in [(i, 1) for i in range(37)] + [(1, 0)]:
        rows.append(relation((c, d, 1), (d, -c, 1)))
        rows.append(relation((c, d, 1), (d, -c-d, 1), (-c-d, c, 1)))
        rows.append(relation((-c, d, 1), (c, d, -sign)))
    if sign == 1:
        rows.extend([relation((0, 1, 1)), relation((2, 1, 1))])
    else:
        rows.append(relation((10, 1, 1), (5, 1, 2)))
    return rows


def rank_mod(rows, prime):
    """Gaussian elimination on a copy, retaining the integral input rows."""
    matrix = [row[:] for row in rows]
    rank = 0
    for j in range(len(matrix[0])):
        pivot = next((i for i in range(rank, len(matrix))
                      if matrix[i][j] % prime), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        scale = pow(matrix[rank][j], -1, prime)
        base = [x * scale % prime for x in matrix[rank]]
        for i in range(rank + 1, len(matrix)):
            factor = matrix[i][j] % prime
            if factor:
                matrix[i] = [(a - factor*b) % prime
                             for a, b in zip(matrix[i], base)]
        rank += 1
    return rank


def symbol_vector(sign):
    # Lines 1590–1596. These are candidates to check, in the stated scales.
    plus, minus = {
        1: ([14, 15, 16], [5, 7, 8]),
        -1: ([8, 9, 12, 13, 14], [3, 4, 17]),
    }[sign]
    vector = [0] * 38
    for t in plus + minus:
        vector[t] = 1 if t in plus else -1
        vector[37-t] = sign * vector[t]
    return vector


def cusp_value(vector, numerator, denominator):
    """Sum unimodular edges along the convergents, lines 1598–1600."""
    u, v, w, h = 0, 1, 1, 0
    total = 0
    while denominator:
        a, remainder = divmod(numerator, denominator)
        numerator, denominator = denominator, remainder
        u, v, w, h = w, h, a*w + u, a*h + v
        total += vector[column(h, (w*v - u*h)*v)]
    return total


class BaseCurveTests(unittest.TestCase):
    def test_curve_arithmetic(self):
        # Lines 1520–1526. The Weierstrass coefficients are 0, 0, 1, −1, 0.
        b2, b4, b6 = 0, -2, 1
        c4 = b2**2 - 24*b4
        c6 = -b2**3 + 36*b2*b4 - 216*b6
        self.assertEqual((c4, c6), (48, -216))
        self.assertEqual(c4**3 - c6**2, 1728*37)
        self.assertEqual(pow(-c6, 18, 37), 36)
        self.assertEqual(tuple(trace_at(p) for p in (2, 3, 5)), (-2, -3, -2))

    def test_first_term_and_tail(self):
        # Lines 1528–1546. Bound x = 2π/√37 using Archimedes' bounds on π.
        upper = Fraction(21, 20)
        self.assertGreater((2*Fraction(223, 71))**2, 37)
        self.assertLess((2*Fraction(22, 7))**2, 37*upper**2)
        # The degree-five alternating partial sum bounds exp(−upper) below.
        exp_lower = sum((-upper)**n / factorial(n) for n in range(6))
        first_lower = exp_lower / (1 + upper)
        self.assertGreater(first_lower, Fraction(1, 7))
        # x > 1, so exp(−x) < 1 / (sum of the first five terms of exp(1)).
        z = Fraction(3, 8)
        self.assertLess(1 / sum(Fraction(1, factorial(n)) for n in range(5)), z)
        # For n ≥ 4, |a_n| ≤ 2n and E₁(nx) ≤ zⁿ/n give 2zⁿ/n ≤ zⁿ/2.
        tail = sum(abs(trace_at(n))*z**n / n**2 for n in (2, 3))
        tail += z**4 / (2*(1-z))
        self.assertEqual(tail, Fraction(531, 5120))
        self.assertLess(tail, Fraction(1, 8))
        self.assertGreater(first_lower - tail, 0)

    def test_symbol_certificates(self):
        # Lines 1588–1596. A rank-37 minor mod 101 gives the lower bound
        # over Q. A nonzero integral kernel vector gives the upper bound.
        for sign in (1, -1):
            with self.subTest(parity=sign):
                rows = symbol_equations(sign)
                vector = symbol_vector(sign)
                self.assertEqual(rank_mod(rows, 101), 37)
                self.assertTrue(any(vector))
                for row in rows:
                    self.assertEqual(sum(x*y for x, y in zip(row, vector)), 0)

    def test_even_character_seeds(self):
        # Lines 1601–1611. Generate the cosets from 6 and the fourth roots.
        vector = symbol_vector(1)
        self.assertEqual(sum(cusp_value(vector, a, 5) for a in range(1, 5)), 0)
        roots = [a for a in range(25) if pow(a, 4, 25) == 1]
        cosets = [sorted(a * 6**j % 25 for a in roots) for j in range(5)]
        pairs = [tuple(a for a in coset if a < 13) for coset in cosets]
        self.assertEqual(pairs, [(1, 7), (6, 8), (2, 11), (9, 12), (3, 4)])
        values = [tuple(cusp_value(vector, a, 25) for a in pair) for pair in pairs]
        self.assertEqual(values, [(0, -1), (0, 0), (0, 1), (1, 0), (-1, 0)])
        coefficients = [sum(cusp_value(vector, a, 25) for a in c) for c in cosets]
        self.assertEqual(coefficients, [-2, 0, 2, 2, -2])

    def test_odd_character_seeds(self):
        # Lines 1628–1653. Evaluate the sums directly, including the quadratic
        # character of conductor 3 used in Theorem 10.1, lines 1723–1725.
        vector = symbol_vector(-1)
        sums = []
        for j in range(5):
            modulus = 3 * 5**j
            sums.append(sum((1 if a % 3 == 1 else -1)*cusp_value(vector, a, modulus)
                            for a in range(1, modulus) if gcd(a, modulus) == 1))
        self.assertEqual(sums[:3], [-2, 0, 8])
        for j in (3, 4):
            self.assertEqual(sums[j], trace_at(5)*sums[j-1] - 5*sums[j-2])


if __name__ == "__main__":
    unittest.main()
