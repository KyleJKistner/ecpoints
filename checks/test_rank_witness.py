"""Lower-bound check for ICARM curve 4239, using rational x values.

Curve and witness points by Noam Elkies, Zev Klagsbrun and Samuel Li.
Source: https://elliptic-rank.icarm.cloud/curve/4239 (15 October 2026).
We acknowledge ICARM and NSF grant DMS 2425401 for the public data.

Complete the square in y^2 + xy = x^3 + Ax + B. At an odd prime where
the cubic polynomial has three distinct roots, each root r defines a
two-descent character x -> x-r modulo squares. We only evaluate away
from r and infinity. The result factors through the rational point
group modulo 2 by reduction at a good prime. No analytic upper bound
or source-package code is used.
"""
from fractions import Fraction
from math import isqrt
import unittest


A = -28623928991398919165500467001947502452240040593445344054331428726899413
B = 1636638097022027963025086119463360482368875730889253334875693440181143871885452358966522018914326964558817
XS = tuple(map(Fraction, (
    "-17285086047619198200275927219245378",
    "68215181559115791286912139413731752",
    "-1387344455679348370056438549185082782/9",
    "-15173111738907417143928794817757678",
    "63927798059157219113420682804111698",
    "-175920256516773927216987811704653998",
    "-93349800702048191841766577329428814",
    "573754124312442257185948307163664322",
    "180006952777798089015773645901232682",
    "160321396413246682065277325922567122",
    "187998867721967795592534802279222802",
    "66617012700760176909764459672180402",
    "20473830338934141513040567654006703/4",
    "-144242496519268397216179549818488068",
    "127127961818398385902253516853523682",
    "128297156333802580224247307136843998",
    "58654760853591405256596003080713082",
    "264668488801898558937265106101400402",
    "48875938435594063723701413074480706",
    "-46751488921809892782619440189415918",
    "63212355736975402066975330539562322",
    "149965180266399526372714179597820802",
    "-182854634263257276680050224594247678",
    "27279643140022388956147032953143322",
    "152646461785987818202823388078235682",
    "-155412007773607516887022658957572372",
    "-136511375279649473687107598119871134",
    "-22380805593714240644839255686446314",
    "60968847620036686567594611958700402",
    "7632386621288771404751045484484178",
    "23257921216948228220425920362648882",
    "-151470070563153081195648444471171118",
)))


def polynomial(x):
    return 4*x**3 + x*x + 4*A*x + 4*B


def check_rows():
    """Compute 2-descent character rows, discarding dependent rows."""
    pivots = {}
    no_root_prime = None
    for p in range(3, 500, 2):
        if any(p % d == 0 for d in range(2, isqrt(p)+1)):
            continue
        roots = [r for r in range(p) if polynomial(r) % p == 0]
        if not roots and no_root_prime is None:
            no_root_prime = p
        if len(roots) != 3 or any(x.denominator % p == 0 for x in XS):
            continue
        reduced = [x.numerator * pow(x.denominator, -1, p) % p for x in XS]
        for root in roots:
            if root in reduced:
                continue
            row = sum(1 << i for i, x in enumerate(reduced)
                      if pow(x-root, (p-1)//2, p) == p-1)
            while row:
                column = row.bit_length()-1
                if column not in pivots:
                    pivots[column] = (row, p, root)
                    break
                row ^= pivots[column][0]
    return no_root_prime, pivots


class RankWitnessTests(unittest.TestCase):
    def test_rational_points(self):
        self.assertEqual(len(set(XS)), 32)
        for x in XS:
            value = polynomial(x)
            self.assertGreater(value, 0)
            y = (Fraction(isqrt(value.numerator), isqrt(value.denominator))-x)/2
            self.assertEqual(y*y + x*y, x**3 + A*x + B)

    def test_independence(self):
        prime, pivots = check_rows()
        # No root modulo this odd prime excludes rational 2-torsion,
        # since the leading coefficient is a unit there.
        self.assertIsNotNone(prime)
        self.assertEqual(len(pivots), 32)


if __name__ == "__main__":
    unittest.main()
