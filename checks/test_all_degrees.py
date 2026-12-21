"""Exact checks of the local mass calculation in reviews/Parity.md.

These checks take the root-number rules, the single-field mass formula
and the joint law of local algebras as inputs. No field counts are tested.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod
from random import Random
from unittest import TestCase, main


def arch(n):
    """Mean relative sign at a real place in odd dimension."""
    counts = [factorial(n) // (factorial(n - 2*i) * 2**i * factorial(i))
              for i in range(n//2 + 1)]
    return Q(sum((-1)**(n-i-1) * c for i, c in enumerate(counts)), sum(counts))


def exponential(a):
    """Exponential of a series with zero constant, by logarithmic derivative."""
    if a[0] != 0:
        raise ValueError("Expected zero constant term")
    out = [Q(1)]
    for i in range(1, len(a)):
        out.append(sum(k*a[k]*out[i-k] for k in range(1, i+1))/i)
    return out


def single(n, q, sign):
    """Group single-field masses by ramification and residue degrees."""
    a = [Q(0)] * (n+1)
    for e in range(1, n+1):
        for f in range(1, n//e+1):
            a[e*f] += Q(sign(e, f), f*q**((e-1)*f))
    return a


def partitions(n, q, delta, eta):
    """Expand the Euler product independently of the exponential formula."""
    out = [1] + [0]*n
    for e in range(1, n+1):
        u = Q(eta, q**(e-1))
        if delta == -1:
            for j in range(n, e-1, -1):
                out[j] -= u * out[j-e]
        else:
            for j in range(e, n+1):
                out[j] += u * out[j-e]
    return out


def curve_row(d):
    """The conductor-11 example in the symmetric degree-d family."""
    unsigned = partitions(d, 11, 1, 1)[d]
    local = -partitions(d, 11, -1, 1)[d] / unsigned
    return arch(d), local, (1-arch(d)*local)/2


class ParityMass(TestCase):
    sizes = (2, 3, 4, 5, 7, 8, 9, 11, 13, 19, 23, 25)

    def test_involutions(self):
        h0, h1 = 1, 1
        for d in range(2, 501):
            h0, h1 = h1, h1-(d-1)*h0
            self.assertEqual(h1, sum((-1)**k * comb(d, 2*k)*prod(range(1, 2*k, 2))
                                     for k in range(d//2+1)))
            if d == 2:
                self.assertEqual(h1, 0)
                continue
            m = d if d%2 else d-1
            p = next(i for i in range(2, m+1) if m%i == 0)
            self.assertEqual(h1%p, 1)

    def test_semistable(self):
        n = 30
        for q in self.sizes:
            for delta, eta in product([-1, 1], repeat=2):
                series = exponential(single(n, q, lambda e, f: delta*eta**f))
                self.assertEqual(series, partitions(n, q, delta, eta))
                for d in range(1, n+1):
                    v = series[d]*q**(d-1)
                    self.assertEqual(v.denominator, 1)
                    self.assertEqual(v.numerator%q, (delta*eta)%q)

    def test_even_conductor(self):
        rng = Random(10241)
        n = 30
        for q in self.sizes:
            # All ramified single-field signs negative after normalization.
            row = [Q(1)]*(n+1)
            for e in range(2, n+1):
                for j in range(n, e-1, -1):
                    row[j] -= row[j-e] * Q(1, q**(e-1))
                self.assertGreaterEqual(min(row), Q(1, q**(e-1)))
                self.assertLessEqual(max(row), 1)
            lo = single(n, q, lambda e, f: 1 if e == 1 else -1)
            self.assertEqual(row, exponential(lo))
            # Sample conditional means, including intermediate rational values.
            for _ in range(16):
                s = single(n, q, lambda e, f: 1 if e == 1 else Q(rng.randrange(-8, 9), 8))
                extra = exponential([i-j for i, j in zip(s, lo)])
                signed = exponential(s)
                self.assertTrue(all(y >= x for x, y in zip(row, signed)))
                self.assertGreaterEqual(min(extra), 0)
                self.assertEqual([sum(row[i-k]*extra[k] for k in range(i+1))
                                  for i in range(n+1)], signed)

    def test_quintic_at_three(self):
        for a, b, c, d, e in product([-1, 1], repeat=5):
            u = Q(a, 81)+Q(b+c, 54)+Q(d+e, 36)
            self.assertEqual((u*324).denominator, 1)
            self.assertEqual((u*324).numerator%3, (4*a)%3)
            self.assertNotEqual(u, 0)

    def test_conductor_eleven(self):
        expected = [
            (Q(-1, 2), Q(-10, 133), Q(64, 133)),
            (Q(1, 5), Q(-2, 295), Q(1477, 2950)),
            (Q(3, 13), Q(-21, 16237), Q(105572, 211081)),
            (Q(-4, 19), Q(100, 178751), Q(3396669, 6792538)),
        ]
        self.assertEqual([curve_row(d) for d in range(3, 7)], expected)
        for d in range(3, 11):
            self.assertNotEqual(curve_row(d)[2], Q(1, 2))


if __name__ == "__main__":
    for d in range(3, 11):
        a, local, probability = curve_row(d)
        print(f"d={d:2}   A={str(a):>10}   L={str(local):>24}   P(odd)={probability}")
    main()
