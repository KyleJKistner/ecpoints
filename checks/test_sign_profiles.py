"""Exact finite checks for the sign-product corollaries.

Arithmetic inputs are external. In particular the wild total sign at 2
uses the local S3 parity identity and the inertia argument in the report.
Uses only the standard library and test_dyadic.py.
"""
from fractions import Fraction as Q
from itertools import product
from unittest import TestCase, main

if __package__:
    from .test_dyadic import h, U, twists
else:
    from test_dyadic import h, U, twists

W3 = (9, 9, 3, 1, 1, 1, 1, 1, 1)


def dyadic(A, B):
    """Return (unramified sign, six partial signs, total sign)
    for the specific wild potentially good short models tested here."""
    def strip(n):
        if not n:
            return 99, 1  # c6 = 0, constant branch in every twist
        v = (n & -n).bit_length() - 1
        return v, n >> v

    a, x = strip(-48*A)
    b, y = strip(-864*B)
    d, z = strip(-16*(4*A**3 + 27*B**2))
    assert d < 12 and d <= 3*a
    odd, even = twists((d, b, a, x, y, z))
    f = odd[0]*odd[1]
    assert f == -1 or d % 4  # each forces wild inertia here
    quadratic_signs = tuple([-odd[0]*r for r in odd[2:]] +
                            [odd[0]*h(u)*s for u, s in zip(U, even)])
    return f, quadratic_signs, f


def signed_parts(*profiles):
    def prod(xs):
        result = 1
        for x in xs:
            result *= x
        return result
    f = prod(x[0] for x in profiles)
    t = prod(x[2] for x in profiles)
    q = [prod(col) for col in zip(*(x[1] for x in profiles))]
    return 2*(1+f), Q(2*sum(q[:2])+sum(q[2:]), 4), t


class SignProfiles(TestCase):
    def test_table(self):
        self.assertEqual(sum(W3), 27)
        possible = set()
        for signs in product((-1, 1), repeat=9):
            total = sum(a*b for a, b in zip(signs, W3))
            possible.add(total)
            self.assertEqual(total % 2, 1)
            # The coefficients of cbrt(3)^2 and cbrt(3) in sextic
            # order cannot simultaneously vanish.
            c2 = 9 * (signs[0]+signs[1])
            c1 = 3 * (total - c2)
            self.assertTrue(c1 or c2)
        self.assertEqual(possible, set(range(-27, 28, 2)))

    def test_discriminants_three(self):
        # For x^3+a*x^2+b*x+c. The Eisenstein models in TT §6.2 are maximal.
        polys = [(0, 3, 3), (0, -3, 3), (3, 0, 3)]
        polys += [(-3, 0, 3*u) for u in (1, 4, 7)]
        polys += [(0, 0, 3*u) for u in (1, 4, 7)]
        for (a, b, c), d, aut, wt in zip(polys, (3, 3, 4, 4, 4, 4, 5, 5, 5),
                                          (1, 1, 1, 3, 3, 3, 1, 1, 1), W3):
            D = a*a*b*b-4*b**3-4*a**3*c-27*c*c+18*a*b*c
            self.assertEqual(D % 3**d, 0)
            self.assertNotEqual(D % 3**(d+1), 0)
            self.assertEqual(3**d*aut*wt, 3**5)
            self.assertEqual(2*d + d%2, {3: 7, 4: 8, 5: 11}[d])

    def test_sharp_and_joint(self):
        lower = dyadic(-1, 0)
        self.assertEqual(signed_parts(lower), (0, 0, -1))
        self.assertEqual(Q(1, 2)+Q(sum(signed_parts(lower)), 28), Q(13, 28))
        first, second = dyadic(-2, 1), dyadic(1, 0)
        self.assertEqual(first, (-1, (-1, -1, 1, 1, 1, 1), -1))
        self.assertEqual(second, (1, (-1, -1, 1, -1, -1, 1), 1))
        self.assertEqual(signed_parts(first, second), (0, 1, -1))
        self.assertEqual(sum(signed_parts(first, second)), 0)
        print("Joint cubic sign at 2", signed_parts(first, second))
        # Irrational lower bound exceeds 1/5, while T3 < 3.
        self.assertGreater(4, Q(3, 2)**3)
        b = Q(29, 20)
        self.assertGreater(b**3, 3)
        self.assertLess(2*b*b + b**4, 9)


if __name__ == "__main__":
    main()
