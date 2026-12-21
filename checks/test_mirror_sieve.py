"""Check the strengthened mirror-family lower bounds by exact arithmetic.

External inputs: fixed-profile local masses, quadratic class-group means,
the reflection and Selmer comparisons in the report. No class numbers or
actual Selmer groups are computed. Run with python3 -B test_mirror_sieve.py.
"""
from fractions import Fraction as Q
from math import comb, isqrt
from unittest import TestCase, main


def prime_list(n):
    return [q for q in range(2, n+1) if q % 9 in (2, 5)
            and all(q % r for r in range(2, isqrt(q)+1))]


def min_real_count(s):
    """Allocate mass 1/2 to the smallest admissible success counts."""
    remain, weighted = Q(1, 2), 0
    for j in range(s+1):
        # Upper bound for the good fields with precisely j successes.
        capacity = Q(3, 2)*comb(s, j)*Q(2**(s-j), 3**s)
        take = min(remain, capacity)
        weighted += j*take
        remain -= take
        if not remain:
            return weighted
    raise AssertionError(s)


def lower(qs):
    scale = Q(9*1202*49, 1000*484)  # use pi < 22/7 and zeta(3) > 1.202
    profile = [Q(1)]
    real, complex_one, complex_stable = 0, 0, 0
    for i, q in enumerate(qs):
        p = Q(q, 2*q+2)
        profile = [(1-p)*a+p*b for a, b in zip(profile+[0], [0]+profile)]
        assert sum(profile) == 1
        # |d| in (X/(3 q_next^2), X/(3 q^2)], with lower end 0 on last.
        width = Q(1, q*q) - (Q(1, qs[i+1]**2) if i+1 < len(qs) else 0)
        factor = scale * Q(3, 8) * width / 3
        for s, wt in enumerate(profile):
            if s:
                real += factor * wt * min_real_count(s)
                complex_one += factor * wt * (Q(5, 6) + Q(s-1, 2))
                complex_stable += factor * wt * Q(s, 2)
    return real, complex_one, complex_stable, scale*Q(3, 4)*Q(1, 2)/27


class MirrorSieve(TestCase):
    def test_arithmetic(self):
        self.assertGreater(sum(Q(1, n**3) for n in range(1, 101))+Q(1, 2*101**2),
                           Q(1202, 1000))
        self.assertEqual(min_real_count(3), Q(1, 18))
        for bound in (11, 131, 503):
            qs = prime_list(bound)
            r, c, t, orig = lower(qs)
            print("q <=", bound, "n =", len(qs),
                  "real, complex-one, complex-stable, combined-stable",
                  *(f"{float(x):.10f}" for x in (r, c, t, t+orig)))
        self.assertGreater(r, Q(236, 10_000_000))
        self.assertGreater(c, Q(1166, 100_000))
        self.assertGreater(t+orig, Q(2248, 100_000))


if __name__ == "__main__":
    main()
