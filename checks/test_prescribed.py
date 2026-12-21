"""Finite arithmetic for the prescribed-rank audit, with no third-party packages.

The Legendre-symbol sums in Primitive_BSD §8 are recomputed by counting the
possible y values for each x on X0(11). The remaining tests exercise finite
ingredients of the proposed composite-degree counting argument. They do not
construct a number field or evaluate a Heegner point.
"""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm, prod
import unittest


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def affine_trace(v, coeffs):
    """Trace for y^2+y = x^3 + A*x^2 + B*x + C over a prime field."""
    A, B, C = coeffs
    y_count = bytearray(v)
    for y in range(v):
        y_count[y*(y+1) % v] += 1
    affine = sum(y_count[(((x+A)*x + B)*x + C) % v] for x in range(v))
    return v - affine


def cyclic_product(dims):
    return product(*(range(d) for d in dims))


def additive_order(x, dims):
    return lcm(*(d // gcd(i, d) for i, d in zip(x, dims)))


def times(n, x, dims):
    return tuple(n*i % d for i, d in zip(x, dims))


def add(x, y, dims):
    return tuple((i+j) % d for i, j, d in zip(x, y, dims))


def v3(n):
    e = 0
    while n % 3 == 0:
        e += 1
        n //= 3
    return e


class PrescribedRankChecks(unittest.TestCase):
    def test_primitive_bsd_8(self):
        curve = (-1, -10, -20)
        self.assertEqual(3 - affine_trace(2, curve), 5)
        for ell, aell, p, q, aq in (
            (157, -7, 151, 1811, 12),
            (2003021, 647, 2003669, 12022013, 1634),
        ):
            with self.subTest(p=p):
                self.assertEqual(len({ell, p, q}), 3)
                for v in (ell, p, q):
                    self.assertTrue(is_prime(v))
                    self.assertGreater(v, 11)
                for v in (ell, q):
                    self.assertEqual(pow(-7, (v-1)//2, v), v-1)
                self.assertNotIn((-3375) % ell, (0, 1728 % ell))
                self.assertEqual(affine_trace(ell, curve), aell)
                self.assertEqual(affine_trace(q, curve), aq)
                self.assertEqual(ell+1+aell, p)
                self.assertEqual((q+1) % p, 0)
                self.assertNotEqual(aq % p, 0)

    def test_inert_density_matrix_fiber(self):
        for p in (3, 5, 7, 11, 13, 17, 19):
            total, excluded = 0, 0
            for a, b, c, d in product(range(p), repeat=4):
                if (a*d - b*c + 1) % p == 0:
                    total += 1
                    excluded += (a+d) % p == 0
            self.assertEqual(total, p*(p**2-1))
            self.assertEqual(excluded, p*(p+1))
            good_share = Fraction(total-excluded, total)
            self.assertEqual(good_share, Fraction(p-2, p-1))
            inert_congruence = Fraction(1, 2) if p == 3 else Fraction(1, 2*(p-1))
            density = good_share * inert_congruence
            self.assertEqual(density, Fraction(1, 4) if p == 3
                             else Fraction(p-2, 2*(p-1)**2))

    def test_split_density_and_old_orders(self):
        # Trace 2, determinant 1 includes the identity matrix.
        for p in (3, 5, 7, 11, 13, 17, 19):
            total, excluded = 0, 0
            for a, b, c, d in product(range(p), repeat=4):
                if (a*d - b*c - 1) % p == 0:
                    total += 1
                    excluded += (a+d-2) % p == 0
            self.assertEqual(total, p*(p**2-1))
            self.assertEqual(excluded, p**2)
            split_or_inert = Fraction(1, 2) if p == 3 else Fraction(1, 2*(p-1))
            density = split_or_inert * (Fraction(p-2, p-1) + Fraction(total-excluded, total))
            expected = (Fraction(9, 16) if p == 3
                        else Fraction(2*p*p-2*p-3, 2*(p-1)**2*(p+1)))
            self.assertEqual(density, expected)
            for r in range(p+1, 300):
                if is_prime(r):
                    self.assertEqual(gcd(p**2-1, r), 1)

    def test_split_group_ring_unit(self):
        # In the cyclic group ring F3[C9], the factors
        # a-[g]-[g^-1] are units whenever a is not 2 mod 3.
        n = 9
        for a in range(-5, 6):
            matrix = [[(a*(i == j) - ((i-j) % n in (1, n-1))) % 3
                       for j in range(n)] for i in range(n)]
            r = 0
            for j in range(n):
                k = next((k for k in range(r, n) if matrix[k][j]), None)
                if k is None:
                    continue
                matrix[k], matrix[r] = matrix[r], matrix[k]
                inv = pow(matrix[r][j], -1, 3)
                for k in range(r+1, n):
                    c = matrix[k][j]*inv
                    matrix[k] = [(u-c*v) % 3 for u, v in zip(matrix[k], matrix[r])]
                r += 1
            self.assertEqual(r == n, (a-2) % 3 != 0)

    def test_unit_corrections_at_three(self):
        # Fix P = C3 x C9 x C27. In a cyclic local quotient of order q+1
        # a generator of the diagonal unit group has coordinate ±(q+1)/3.
        # Choose a generator at each place so the sign is +.
        dims = (3, 9, 27)
        zero = tuple(0 for _ in dims)
        unit_targets = {x for x in cyclic_product(dims) if times(3, x, dims) == zero}
        chosen = {}
        for q in range(5, 5000, 6):
            if not is_prime(q) or q == 37 or v3(q+1) not in (1, 2, 3):
                continue
            e = v3(q+1)
            if e not in chosen and affine_trace(q, (0, -1, 0)) % 3:
                chosen[e] = q
        self.assertEqual(set(chosen), {1, 2, 3})
        reachable = set()
        for w in product(range(3), repeat=3):
            total = zero
            for i, a in enumerate(w):
                q = chosen[i+1]
                x = tuple(a if j == i else 0 for j in range(len(dims)))
                self.assertEqual(times(q+1, x, dims), zero)
                total = add(total, times((q+1)//3, x, dims), dims)
            reachable.add(total)
        self.assertEqual(reachable, unit_targets)
        for x in unit_targets:
            self.assertIn(times(-1, x, dims), reachable)
        # If 9 | q+1, an order-three image alone cannot change the unit.
        self.assertEqual({times((chosen[2]+1)//3, x, dims)
                          for x in unit_targets}, {zero})

    def test_minimal_translation_index(self):
        for dims in ((3,), (9,), (3, 9), (5, 5), (3, 5), (9, 25), (3, 3, 5)):
            H = list(cyclic_product(dims))
            m = prod(dims)
            p = min(i for i in range(2, m+1) if m % i == 0)
            rank = sum(d % p == 0 for d in dims)
            count = 0
            for x in H[1:]:
                visited = set()
                cycles = 0
                for y in H:
                    if y in visited:
                        continue
                    cycles += 1
                    while y not in visited:
                        visited.add(y)
                        y = add(y, x, dims)
                self.assertEqual(cycles * additive_order(x, dims), m)
                self.assertGreaterEqual(m-cycles, m-m//p)
                count += m-cycles == m-m//p
            self.assertEqual(count, p**rank-1)

    def test_mixed_order_character_support(self):
        # The maximal cyclic subgroup lemma of Primitive_BSD §7 is specific
        # to a p-group. In C3 x C3 x C5 it can fail for a mixed character.
        def odd_supports(dims, correct=False):
            H = list(cyclic_product(dims))
            all_cyclic = {
                frozenset(times(j, x, dims) for j in range(additive_order(x, dims))): x
                for x in H[1:]
            }
            generators = [x for C, x in all_cyclic.items() if not any(C < D for D in all_cyclic)]
            if correct:
                # Select C by descending order exactly when an even number
                # of previously selected cyclic groups contain C.
                selected = []
                for C in sorted(all_cyclic, key=len, reverse=True):
                    if sum(C < D for D in selected) % 2 == 0:
                        selected.append(C)
                generators = [all_cyclic[C] for C in selected]
            e = lcm(*dims)
            for a in H[1:]:
                hits = sum(sum(i*j*(e//d) for i, j, d in zip(a, x, dims)) % e != 0
                           for x in generators)
                if hits % 2 == 0:
                    return False
            return True

        for dims in ((3,), (3, 9), (3, 3, 3), (5, 5), (9, 9)):
            self.assertTrue(odd_supports(dims))
        self.assertFalse(odd_supports((3, 3, 5)))
        for dims in ((3, 3, 5), (3, 9, 5), (3, 5, 5), (3, 3, 5, 5), (9, 5, 7)):
            self.assertTrue(odd_supports(dims, correct=True))


if __name__ == "__main__":
    unittest.main()
