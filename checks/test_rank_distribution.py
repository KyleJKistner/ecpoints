"""Exact arithmetic behind the examples in the rank distribution note.

These checks assume the field-counting measures, local root numbers
and parity results cited there. They do not sample number fields.
"""
from fractions import Fraction as Q
from math import factorial
import unittest


def real_mean(n):
    """Average relative sign at the real place, weighting by 1/#Aut."""
    weights = [Q(1, factorial(n-2*i)*2**i*factorial(i)) for i in range(n//2+1)]
    return sum((-1)**(n-i-1)*w for i, w in enumerate(weights))/sum(weights)


def multiplicative_mean(n, p, split=True):
    """Expand the mass products, truncated after degree n.

    The unsigned factor is geometric, and the signed one linear.
    Descending order in the latter prevents repeated use of its term.
    """
    eta = 1 if split else -1
    unsigned = [Q(1)] + [Q(0)]*n
    signed = unsigned.copy()
    for e in range(1, n+1):
        a = Q(1, p**(e-1))
        for j in range(e, n+1):
            unsigned[j] += a*unsigned[j-e]
        for j in range(n, e-1, -1):
            signed[j] -= eta*a*signed[j-e]
    return -eta*signed[n]/unsigned[n]


def odd_gain(n):
    return (1-real_mean(n)*multiplicative_mean(n, 11))/2


class RankDistributionTests(unittest.TestCase):
    def test_sign_at_infinity(self):
        self.assertEqual([real_mean(n) for n in range(2, 6)],
                         [0, Q(-1, 2), Q(1, 5), Q(3, 13)])

    def test_multiplicative_cubic(self):
        for p in (2, 3, 5, 11, 37):
            den = p*p+p+1
            self.assertEqual(multiplicative_mean(3, p), Q(1-p, den))
            self.assertEqual(multiplicative_mean(3, p, False), Q(1+p, den))

    def test_x1_11(self):
        self.assertEqual(odd_gain(3), Q(64, 133))
        self.assertEqual(odd_gain(5), Q(105572, 211081))
        # A complex cubic and no quadratic factor at 11.
        self.assertEqual(Q(3, 4)*(Q(1, 2)+Q(1, 121))/(1+Q(1, 11)+Q(1, 121)),
                         Q(369, 1064))

    def test_elementary_cubic_bound(self):
        # Inert and completely split give +1. The remaining types are
        # assigned -1 for the worst case, attained in this bound at p=2.
        worst = 2*Q(2**2, 2*(2**2+2+1)) - 1
        self.assertEqual((1-real_mean(3)*worst)/2, Q(11, 28))

    def test_refined_cubic_constants(self):
        # Inputs from Local Signs and the conditional analytic draft.
        mean_ceiling = Q(5, 2)
        min_simple_share = (3 - mean_ceiling) / (3 - 1)
        self.assertEqual(min_simple_share, Q(1, 4))
        for local, odd, exact_lower in [
            (Q(-2, 13), Q(6, 13), Q(33, 416)),
            (Q(-10, 133), Q(64, 133), Q(369, 4256)),
            (Q(1), Q(3, 4), Q(3, 16)),
        ]:
            complex_odd = Q(3, 4) * (1 + local) / 2
            real_odd = Q(1, 4) * (1 - local) / 2
            self.assertEqual(complex_odd + real_odd, odd)
            self.assertEqual(complex_odd * min_simple_share, exact_lower)

    def test_cubic_tail_identity(self):
        # Check all histograms on gains 0 to 4 with counts 0 to 2.
        from itertools import product
        for counts in product(range(3), repeat=5):
            total = sum(counts)
            if not total:
                continue
            distribution = [Q(n, total) for n in counts]
            odd = sum(distribution[1::2])
            parity = [1 - odd, odd, 0, 0, 0]
            distance = sum(abs(a-b) for a, b in zip(distribution, parity)) / 2
            self.assertEqual(distance, sum(distribution[2:]))

    def test_projected_height_cutoff(self):
        # Lattice lower bound 3*mu^2/4 evaluated at mu = log(X)/9.
        self.assertEqual(Q(3, 4) * Q(1, 9)**2, Q(1, 108))

    def test_cubic_stability_constant(self):
        # Positive partial sum for zeta(3) and pi < 22/7 give a lower bound.
        zeta3 = sum(Q(1, n**3) for n in range(1, 31))
        value = (3*zeta3/(2*13**2) * 3/Q(22, 7)**2
                 * Q(1, 3)*Q(3, 8)*Q(19, 40)*Q(13, 28))
        self.assertGreater(value, Q(89, 10**6))

    def test_degree_101_example(self):
        # Orbit arithmetic conditional on the proposed character multiplicities.
        p = 101
        self.assertEqual((p-1)//2, 50)
        scalars = {x*x % p for x in range(1, p)}
        self.assertEqual(len(scalars), 50)
        vectors = {(x, y) for x in range(p) for y in range(p)} - {(0, 0)}
        slopes = {}
        while vectors:
            x, y = next(iter(vectors))
            orbit = {(u*x % p, u*y % p) for u in scalars}
            self.assertTrue(orbit <= vectors)
            vectors.difference_update(orbit)
            slope = y * pow(x, -1, p) % p if x else None
            slopes[slope] = slopes.get(slope, 0) + 1
        self.assertEqual(len(slopes), 102)
        self.assertEqual(set(slopes.values()), {2})
        self.assertEqual(sum(slopes.values()), 204)
        self.assertEqual(sum(n for s, n in slopes.items() if s not in (None, 0)), 200)


if __name__ == "__main__":
    unittest.main()
