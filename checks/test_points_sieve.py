"""Exact rational lower bounds from the -163 nested conductor argument.

The Selmer comparisons, local norm properties, ray exact sequence, fixed
profile means and limiting densities are mathematical inputs, not tested.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from unittest import TestCase, main


def silent_primes(n):
    return [q for q in range(7, n+1, 3)
            if all(q % r for r in range(2, isqrt(q)+1))
            and pow(-163, (q-1)//2, q) == q-1]


def conditional(candidates, units):
    # States map j to the weighted expected 1/f_j^2 after j inclusions.
    states, total = [Q(1)], Q(0)
    for cost, prob in sorted(candidates):
        partial = [Q(0)] * (len(states)+1)
        for j, mass in enumerate(states):
            partial[j] += mass*(1-prob)
            included = mass*prob/(cost*cost)
            partial[j+1] += included
            if j >= units:
                total += included*3**(j-units)
        states = partial
    return total


def direct(candidates, units):
    total = Q(0)
    for bits in product((0, 1), repeat=len(candidates)):
        prob, costs = Q(1), []
        for (c, p), b in zip(candidates, bits):
            prob *= p if b else 1-p
            if b:
                costs.append(c)
        m = 1
        for j, c in enumerate(sorted(costs)):
            m *= c
            if j >= units:
                total += prob*3**(j-units)/(m*m)
    return total


def lower(qs, units, func=conditional):
    scale = Q(9*1202*49, 1000*484)
    qtests = [(q, Q(q, 2*q+2)) for q in qs]
    # 3 inert, split, ramified noncyclotomic, ramified cyclotomic.
    weights = [(Q(3, 8), []), (Q(3, 8), [9]), (Q(1, 8), [3]), (Q(1, 8), [3, 3])]
    return scale*sum(p*func(qtests + [(c, Q(1)) for c in costs], units)
                     for p, costs in weights)


class PointsSieve(TestCase):
    def test_samples(self):
        qs = silent_primes(73)
        for u in [0, 1]:
            self.assertEqual(lower(qs, u), lower(qs, u, direct))

    def test_bounds(self):
        for cutoff in (13, 97, 503):
            qs = silent_primes(cutoff)
            c, r = (lower(qs, u) for u in (0, 1))
            stable = (Q(19, 40)*c + Q(21, 40)*r)/2
            odd = Q(5, 6)*(Q(21, 40)*c + Q(19, 40)*r)
            print('q <=', cutoff, 'count', len(qs), 'stable, corank one, total',
                  *(f"{float(x):.10f}" for x in (stable, odd, stable+odd)))
        self.assertEqual(qs[:2], [7, 13])
        self.assertGreater(stable, Q(1178, 100000))
        self.assertGreater(odd, Q(2152, 100000))


if __name__ == '__main__':
    main()
