"""Exact arithmetic for the paper corollary to Line.primitive_rank_gain."""
from itertools import product
import unittest


def coefficients(t):
    """Descending coefficients of (3x² - 3tx + c)² - 4(x³ - x)."""
    c = t*t + t - 1
    return [9, -18*t - 4, 9*t*t + 6*c, 4 - 6*t*c, c*c]


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**j * x * determinant([r[:j] + r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


def resultant(f):
    derivative = [a * (4-i) for i, a in enumerate(f[:-1])]
    return determinant([[0]*k + row + [0]*(7-len(row)-k)
                        for row in (f, derivative) for k in range(8-len(row))])


D = [27, 0, -459, 0, 1836, 0, -4608, 0, 6912, 0, -2816]


def value(f, t):
    y = 0
    for a in f:
        y = y*t + a
    return y


def remainder(f, g, p):
    f = [a % p for a in f]
    while f:
        if not f[0]:
            f.pop(0)
        elif len(f) < len(g):
            break
        else:
            q = f[0] * pow(g[0], -1, p)
            for i, a in enumerate(g):
                f[i] = (f[i] - q*a) % p
    return f


class QuarticFamily(unittest.TestCase):
    def test_discriminant_identity(self):
        # Seven factors of degree at most four in t per Sylvester determinant
        # term. Agreement at 29 points proves the polynomial identity.
        for t in range(-14, 15):
            self.assertEqual(resultant(coefficients(t)), 9 * 256 * value(D, t))

    def test_simple_roots(self):
        f = D
        g = [(10-i)*a % 5 for i, a in enumerate(f[:-1])]
        while g and g[0] == 0:
            g.pop(0)
        while g:
            f, g = g, remainder(f, g, 5)
        self.assertEqual(len(f), 1)
        self.assertNotEqual(f[0] % 5, 0)

    def test_cycle_types(self):
        f = coefficients(1)
        self.assertEqual(f, [9, -22, 15, -2, 1])
        self.assertEqual([i for i in range(11) if value(f, i) % 11 == 0], [9])
        self.assertNotEqual(value([36, -66, 30, -2], 9) % 11, 0)
        for n in (1, 2):
            for tail in product(range(13), repeat=n):
                self.assertTrue(remainder(f, [1, *tail], 13))

    def test_two_examples(self):
        self.assertEqual(value(D, 1), 4*223)
        self.assertEqual(value(D, 716) % 193, 0)
        self.assertNotEqual(value(D, 716) % 193**2, 0)
        self.assertNotEqual(value(D, 1) % 193, 0)
