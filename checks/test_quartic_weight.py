"""Bound the share of quartic fields containing Q(sqrt(-3)).

The inputs are field-counting formulas, ordered by absolute discriminant.
For the S4 constant see Bhargava, Annals of Mathematics 162 (2005),
Theorems 1 and 4. For D4 see Cohen, Diaz y Diaz and Olivier, "Enumerating
quartic dihedral extensions of Q", and the relative quadratic count in
Bhargava, Shankar and Wang, arXiv:1512.03035, Theorem 2.

For each fundamental discriminant d the coefficient is
    w(d) = L(1, chi_d) / (2^(1+[d<0]) d^2 zeta(2) L(2, chi_d)).
The factor 1/2 forgets the embedding of the unique quadratic subfield.
This test checks the numerical inequality only. It assumes the counting
theorems and makes no assertion about the rank of a particular curve.
"""
from itertools import cycle
from math import isqrt
from operator import mul
import unittest


SCALE = 10**12  # All bounds are integer multiples of 1/SCALE.
LIMIT = 2500
TERMS = 8192


def ceil_div(a, b):
    return -(-a // b)


def discriminants():
    for m in range(-LIMIT, LIMIT + 1):
        d = m if m % 4 == 1 else 4*m
        if m in (0, 1) or abs(d) > LIMIT:
            continue
        if all(m % (j*j) for j in range(2, isqrt(abs(m)) + 1)):
            yield d


def prime_divisors():
    factors = list(range(TERMS + 1))
    for p in range(2, isqrt(TERMS) + 1):
        if factors[p] == p:
            for n in range(p*p, TERMS + 1, p):
                factors[n] = p
    return factors


def character(d, factors):
    """One full period of the Kronecker symbol (d/n), starting at n=1."""
    values = [0, 1, (0, 1, 0, -1, 0, -1, 0, 1)[d % 8]]
    for n in range(3, abs(d) + 1):
        p = factors[n]
        if p == n:
            symbol = pow(d, (p-1)//2, p)
            values.append(-1 if symbol == p-1 else symbol)
        else:
            values.append(values[p] * values[n//p])
    return values[1:]


def weight_bounds():
    """Return a lower bound for w(-3) and upper bounds for W_D and W_S."""
    factors = prime_divisors()
    first = [SCALE // n for n in range(1, TERMS + 1)]
    second = [SCALE // (n*n) for n in range(1, TERMS + 1)]
    # Each truncated sum incurs at most TERMS units of rounding error.
    # The absolute tail for s=2 is at most 1/TERMS. For s=1 each full
    # period sums to zero, so partial summation bounds the tail by |d|/TERMS.
    error2 = TERMS + ceil_div(SCALE, TERMS)
    zeta_lo = sum(second)
    zeta_hi = zeta_lo + error2
    target = dihedral = 0
    for d in discriminants():
        chi = character(d, factors)
        l1 = sum(map(mul, cycle(chi), first))
        l2 = sum(map(mul, cycle(chi), second))
        error1 = TERMS + ceil_div(abs(d)*SCALE, TERMS)
        factor = (4 if d < 0 else 2) * d*d
        if l2 <= error2:
            raise ArithmeticError("Need a positive lower bound on L(2)")
        dihedral += ceil_div((l1+error1)*SCALE**2, factor*zeta_lo*(l2-error2))
        if d == -3:
            target = (l1-error1)*SCALE**2 // (factor*zeta_hi*(l2+error2))

    # L(1) <= 2+log|d| by truncating at |d|, and zeta_K(2) >= 1.
    # Sum both signs with weights 1/2 and 1/4. The integral from LIMIT to
    # infinity of (2+log x)/x^2 is (3+log LIMIT)/LIMIT < 11/LIMIT,
    # since e > 65/24 and (65/24)^8 > 2500.
    dihedral += ceil_div(3*11*SCALE, 4*LIMIT)

    symmetric = ceil_div(5*SCALE, 24)
    for p in range(2, TERMS + 1):
        if factors[p] == p:
            symmetric = ceil_div(symmetric*(p**4+p*p-p-1), p**4)
    # Remaining product <= exp(sum_{n>TERMS} 1/n^2) <= TERMS/(TERMS-1).
    symmetric = ceil_div(symmetric*TERMS, TERMS-1)
    return target, dihedral, symmetric


class QuarticWeightTests(unittest.TestCase):
    def test_subfield_share(self):
        target, dihedral, symmetric = weight_bounds()
        self.assertGreater(1000*target, 42*(dihedral+symmetric))


if __name__ == "__main__":
    unittest.main()
