"""Finite checks for the arithmetic and examples in SYNTHESIS.md.

Run with Python 3. No number-field count, distribution theorem or
Mordell-Weil rank calculation is certified by these tests.
"""
from fractions import Fraction
from math import gcd, isclose, isqrt, lcm
from pathlib import Path
import unittest


def cubic_discriminant(a, b, c, d):
    return (b*b*c*c - 4*a*c**3 - 4*b**3*d
            - 27*a*a*d*d + 18*a*b*c*d)


def odds_at_eleven(z):
    # (local mass, relative sign, sign invariant under all twists)
    types = [
        (Fraction(1, 6), 1, True),    # 111
        (Fraction(1, 2), -1, False),  # 12
        (Fraction(1, 3), 1, True),    # 3
        (Fraction(1, 11), -1, False), # partial
        (z, 1, True),                 # total
    ]
    signatures = [(Fraction(1, 4), 1), (Fraction(3, 4), -1)]
    total = sum(mass for mass, _, _ in types)
    odd = universal = 0
    for weight, infinity_sign in signatures:
        for mass, sign, invariant in types:
            if infinity_sign * sign == -1:
                odd += mass * weight
                if invariant:
                    universal += mass * weight
    return odd / total, universal / total


class SynthesisTests(unittest.TestCase):
    def test_two_division_cubics(self):
        for coefs, disc in [((4, 0, -4, 1), 592), ((4, -4, 0, 1), -176)]:
            self.assertEqual(cubic_discriminant(*coefs), disc)
            a, b, c, d = coefs
            for x in range(3):
                self.assertNotEqual((((a*x+b)*x+c)*x+d) % 3, 0)
        self.assertEqual(592, 16*37)
        self.assertEqual(gcd(48**3, 37), 1)

    def test_signed_field_discriminants(self):
        # A monic cubic with no rational root is irreducible. The two
        # discriminants are fundamental (4 times squarefree 2 mod 4), so
        # neither can be divided by a nontrivial square to a discriminant.
        for b, expected in [(10, -4360), (-10, 4360)]:
            for x in (-2, -1, 1, 2):
                self.assertNotEqual(x**3 - x**2 + b*x + 2, 0)
            disc = cubic_discriminant(1, -1, b, 2)
            self.assertEqual(disc, expected)
            self.assertEqual(disc % 4, 0)
            radicand = disc // 4
            self.assertEqual(radicand % 4, 2)
            for n in range(2, isqrt(abs(radicand)) + 1):
                self.assertNotEqual(radicand % (n*n), 0)

    def test_exceptional_cubic_model(self):
        # t=2x clears the original nonmonic equation. The second cubic is
        # Eisenstein at 2. The field index argument also uses tame inertia.
        for x in range(-3, 4):
            t = 2*x
            self.assertEqual(t**3 - 2*t*t + 2, 2*(4*x**3 - 4*x*x + 1))
        self.assertEqual(cubic_discriminant(1, -2, 0, 2), -44)
        self.assertEqual(44, 4*11)

    def test_common_degree(self):
        # Construct the common degree independently of the published rows.
        for requested in [(0,), (1, 2), (0, 1, 2, 3), (3, 6, 17), (9, 9, 14)]:
            base = lcm(*(2*r + 1 for r in requested))
            for m in [base, 2*base, 4*base]:
                for r in requested:
                    d = 2*r + 1
                    q, remainder = divmod(2*m, d)
                    self.assertEqual(remainder, 0)
                    self.assertEqual(q % 2, 0)
                    self.assertGreaterEqual(q, 2)

    def test_table_and_character_orbits(self):
        paper = Path(__file__).resolve().parents[1] / "SYNTHESIS.md"
        rows = [line for line in paper.read_text().splitlines()
                if line.startswith("| ") and line.split("|")[1].strip().isdigit()
                and line.count("|") == 5 and "," in line.split("|")[3]]
        self.assertEqual(len(rows), 5)
        for row in rows:
            degree, m, divisors, ranks = [field.strip() for field in row.split("|")[1:-1]]
            m = int(m)
            self.assertEqual(int(degree), 2*m)
            ds = [d for d in range(1, m+1, 2) if m % d == 0]
            self.assertEqual(ds, [int(x) for x in divisors.split(",")])
            # Nontrivial characters of C_d are paired by inversion.
            orbit_counts = [len({min(x, d-x) for x in range(1, d)}) for d in ds]
            self.assertEqual(orbit_counts, [int(x) for x in ranks.split(",")])

    def test_probabilities(self):
        self.assertEqual(odds_at_eleven(Fraction(1, 121)),
                         (Fraction(64, 133), Fraction(369, 1064)))
        z = 11**(-4/3)
        odd, all_twists = odds_at_eleven(z)
        self.assertTrue(isclose(odd, 0.4889483652476379, rel_tol=1e-13))
        self.assertTrue(isclose(odd, 0.5 + (z-1/11)/(4*(1+1/11+z))))
        self.assertTrue(isclose(all_twists, 0.75*(0.5+z)/(1+1/11+z)))
        self.assertEqual(round(100*all_twists, 2), 35.84)
        self.assertEqual(round(100*(1-all_twists), 2), 64.16)
        self.assertEqual(1 - odds_at_eleven(Fraction(1, 121))[1], Fraction(695, 1064))

    def test_cubic_local_bound(self):
        # Only the completely split and unramified inert signs are fixed.
        # The local masses and these two signs are mathematical inputs.
        for p in (2, 3, 5, 7, 11, 37):
            masses = [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2),
                      Fraction(1, p), Fraction(1, p*p)]
            means = []
            for signs in range(8):
                negative = sum(masses[2+i] for i in range(3) if signs & (1 << i))
                means.append(1 - 2*negative/sum(masses))
            self.assertEqual(min(means), -Fraction(p+1, p*p+p+1))
            self.assertGreaterEqual(min(means), -Fraction(3, 7))
            self.assertEqual(max(means), 1)
            if p == 2:
                self.assertEqual(Fraction(1, 2) + min(means)/4, Fraction(11, 28))

    def test_all_twists_example(self):
        # x^3 - x - 3 has a complex pair and is inert at 11.
        self.assertEqual(cubic_discriminant(1, 0, -1, -3), -239)
        self.assertTrue(all((x**3 - x - 3) % 11 for x in range(11)))
        guaranteed = Fraction(3, 4) * Fraction(11**2, 2*(11**2+11+1))
        total_ramification = Fraction(3, 4) * Fraction(1, 11**2+11+1)
        self.assertEqual(guaranteed + total_ramification, Fraction(369, 1064))

    def test_semistable_parity(self):
        # Counts of places and residue degrees for the five local types.
        degrees = [(1, 1, 1), (1, 2), (3,), (1, 1), (1,)]
        for p in (2, 3, 5, 11, 37, 101):
            weights = (Fraction(p*p, 6), Fraction(p*p, 2), Fraction(p*p, 3), p, 1)
            for split in (True, False):
                def local_sign(f):
                    return -1 if split or f % 2 == 0 else 1

                relative = []
                for factors in degrees:
                    sign = local_sign(1)
                    for f in factors:
                        sign *= local_sign(f)
                    relative.append(sign)
                mean = sum(w*s for w, s in zip(weights, relative)) / sum(weights)
                self.assertEqual(mean, Fraction(1-p if split else 1+p, p*p+p+1))
                if p == 11 and split:
                    self.assertEqual(Fraction(1, 2) + mean/4, Fraction(64, 133))

    def test_degree_101_orbits(self):
        # The arithmetic claim that every orbit contributes once is an input.
        p = 101
        scalars = {x*x % p for x in range(1, p)}
        self.assertEqual(len(scalars), 50)
        vectors = {(x, y) for x in range(p) for y in range(p)} - {(0, 0)}
        directions = {}
        while vectors:
            x, y = next(iter(vectors))
            orbit = {(a*x % p, a*y % p) for a in scalars}
            self.assertTrue(orbit <= vectors)
            vectors.difference_update(orbit)
            slope = y * pow(x, -1, p) % p if x else None
            directions[slope] = directions.get(slope, 0) + 1
        self.assertEqual(len(directions), 102)
        self.assertEqual(set(directions.values()), {2})
        self.assertEqual(sum(directions.values()), 204)
        self.assertEqual(sum(n for s, n in directions.items() if s not in (None, 0)), 200)


if __name__ == "__main__":
    unittest.main()
