"""Finite checks for the split residual note. Python 3.10+, standard library.

Run from the directory containing plane_weights.py, with assertions enabled.
No analytic or arithmetic independence assumption is being verified here.
"""
from fractions import Fraction
from itertools import combinations, product
from math import prod

from plane_weights import matrix, rank, subspaces


def standard(n, i):
    return tuple(int(i == j) for j in range(n))


def dot(p, x, y):
    return sum(a * b for a, b in zip(x, y, strict=True)) % p


def dual_rows(p, n, rows):
    # Input is reduced row echelon.
    pivots = [next(i for i, x in enumerate(row) if x) for row in rows]
    return tuple(tuple((-rows[pivots.index(j)][i] if j in pivots else int(j == i)) % p
                       for j in range(n)) for i in range(n) if i not in pivots)


def all_boundaries(p, n):
    for k in range(n + 1):
        for z in subspaces(p, n, k):
            pivots = [next(i for i, x in enumerate(row) if x) for row in z]
            for coeffs in product(range(p), repeat=k * (k - 1) // 2):
                a = matrix(p, k, coeffs)
                w = tuple(v + tuple(a[i][pivots.index(j)] if j in pivots else 0
                                    for j in range(n)) for i, v in enumerate(z))
                w += tuple((0,) * n + v for v in dual_rows(p, n, z))
                yield z, a, w


def alternating_rank(p, a, u):
    def value(x, y):
        return dot(p, x, tuple(dot(p, row, y) for row in a))
    return rank(p, [tuple(value(x, y) for y in u) for x in u])


def exhaustive_zero_probability(p=5, n=3):
    # Every maximal isotropic W, every subspace J of H. Check all t.
    counts = [0] * (n + 1)
    intersections = 0
    spaces = []
    for y in range(n + 1):
        for basis in subspaces(p, n, y):
            spaces.append((y, tuple(v + (0,) * n for v in basis) +
                           tuple((0,) * n + v for v in dual_rows(p, n, basis))))
    for z, a, w in all_boundaries(p, n):
        l = len(z)
        assert rank(p, w) == n
        assert all((dot(p, x[:n], y[n:]) + dot(p, x[n:], y[:n])) % p == 0
                   for x in w for y in w)
        counts[l] += 1
        zeros = [0] * (n + 1)
        for y, lifted in spaces:
            zeta = 2 * n - rank(p, w + lifted)
            if not zeta:
                zeros[n-y] += 1
            intersections += 1
        for t in range(n + 1):
            nondegenerate = sum(alternating_rank(p, a, u) == l-t
                                for u in subspaces(p, l, l-t)) if l >= t else 0
            assert zeros[t] == p**(t * (n-l)) * nondegenerate
            if t == 2:
                assert zeros[t] == (p**2 if l == t else 0)
    assert counts == [1, 31, 155, 125]
    print("Maximal isotropic counts by projection dimension", counts)
    print("Intersections checked", intersections)


def weight_checks(p=5):
    def g(n):
        return prod((1 - Fraction(1, p**i)) for i in range(1, n + 1))
    n = 3
    counts = [sum(1 for _ in subspaces(p, n, y)) for y in range(n + 1)]
    for t in range(n + 1):
        for r in range(7):
            lhs = sum(Fraction(counts[y], p**((r+t)*(r+y))) / g(r) / g(r+t-n+y)
                      for y in range(n + 1) if r+t-n+y >= 0)
            rhs = Fraction(1, p**(r*(r+t))) / g(r) / g(r+t)
            assert lhs == rhs
    # Infinite product is bracketed by the 30th partial product and the tail union bound.
    upper = g(30)
    lower = upper * (1 - Fraction(1, (p-1) * p**30))
    assert Fraction(11, 75) * lower > Fraction(1115, 10000)
    print("Zero probability given splitting at 11", float(lower), float(upper))
    print("Unconditional zero probability", float(11*lower/75), float(11*upper/75))


def character_checks():
    p = 5
    # Generator of the residual image obtained from the listed adelic generators.
    eigenvalues = (4, 3)
    det = prod(eigenvalues) % p
    assert det == 2 and eigenvalues == (det**2 % p, det**3 % p)
    characters = (1, det, *eigenvalues)
    assert len(set(characters)) == 4
    # Semisimple character projections for the direct sum of all four types.
    for i, c in enumerate(characters):
        projection = tuple(sum(pow(c, -k, p) * pow(d, k, p) for k in range(4))
                           * pow(4, -1, p) % p for d in characters)
        assert projection == standard(4, i)
    # Reciprocity reconstruction with arbitrary local scalar normalizations.
    for a, b in product(range(1, p), repeat=2):
        for reverse, forward in product(range(p), repeat=2):
            old_sum = (a*forward - b*reverse) % p
            assert (a*forward - old_sum) * pow(b, -1, p) % p == reverse
    assert 1 + sum((y*y+y-x**3+x*x+10*x+20) % p == 0
                   for x, y in product(range(p), repeat=2)) == 5
    print("Four distinct character projections and local scalar formulas passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks execute.")
    character_checks()
    exhaustive_zero_probability()
    weight_checks()
