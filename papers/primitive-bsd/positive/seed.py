#!/usr/bin/env python3
"""Finite checks for the 37a1 cyclotomic example. Python 3.9+, standard library.

Run with python3 positive/seed.py. We check the displayed integral solutions
over Z and certify uniqueness by row reduction modulo 101. All continued
fractions are evaluated with signed, determinant-one edges. The finite
recurrence checks supplement the proof for all levels in seed.tex.
"""

from fractions import Fraction as Q
from math import gcd


def require(truth, name):
    if not truth:
        raise ArithmeticError(name)


def elliptic_checks():
    # Weierstrass coefficients in the order a1,a2,a3,a4,a6.
    a1, a2, a3, a4, a6 = 0, 0, 1, -1, 0
    b2, b4, b6 = a1**2 + 4*a2, 2*a4 + a1*a3, a3**2 + 4*a6
    b8 = a1**2*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3**2 - a4**2
    c4, c6 = b2**2 - 24*b4, -b2**3 + 36*b2*b4 - 216*b6
    delta = -b2**2*b8 - 8*b4**3 - 27*b6**2 + 9*b2*b4*b6
    require((delta, c4, c6) == (37, 48, -216), "invariants")
    require(pow(-c6, 18, 37) == 36, "nonsplit reduction")
    require(pow(-3, 18, 37) == 1, "splitting in Q(sqrt(-3))")
    counts = [1 + sum((y*y+y-x**3+x) % ell == 0
                      for x in range(ell) for y in range(ell))
              for ell in (2, 3, 5)]
    require(counts == [5, 7, 8], "point counts")
    # 3.14 < pi < 22/7 and exp(1) > 8/3, exp(1) < 11/4.
    require((2*Q(314, 100))**2 > 37 and
            (2*Q(22, 7))**2 < 37*Q(21, 20)**2, "bounds on x")
    require(Q(11, 4)*Q(20, 19) < 3, "exponential upper bound")
    z = Q(3, 8)
    tail = z**2/2 + z**3/3 + z**4/(2*(1-z))
    require(tail < Q(1, 8) < Q(1, 7) < 1/(3*(1+Q(21, 20))), "tail bound")
    print("Delta, c4, c6 =", (delta, c4, c6), "  #E(F_ell) =", counts)
    print("Upper bound for absolute tail of L'(1)/2 =", tail)


def index(c, d):
    """Index (c:d) in P^1(F_37). Index 37 denotes infinity."""
    if d % 37:
        return (c * pow(d, -1, 37)) % 37
    require(c % 37 != 0, "invalid projective point")
    return 37


def row(*terms):
    r = [0]*38
    for coefficient, c, d in terms:
        r[index(c, d)] += coefficient
    return r


def relations(sign):
    for c, d in [(t, 1) for t in range(37)] + [(1, 0)]:
        yield row((1, c, d), (-sign, -c, d))
        yield row((1, c, d), (1, d, -c))
        yield row((1, c, d), (1, d, -c-d), (1, -c-d, c))
    if sign == 1:
        yield row((1, 0, 1))
        yield row((1, 2, 1))
    else:
        yield row((1, 10, 1), (2, 5, 1))


def rank_mod_101(rows):
    basis = {}
    for r in rows:
        r = [a % 101 for a in r]
        for j in range(len(r)):
            a = r[j]
            if not a:
                continue
            if j in basis:
                r = [(u-a*v) % 101 for u, v in zip(r, basis[j])]
            else:
                inv = pow(a, -1, 101)
                basis[j] = [(inv*u) % 101 for u in r]
                break
    return len(basis)


def symbols(sign, positive, negative):
    values = [0]*38
    for scale, support in ((1, positive), (-1, negative)):
        for t in support:
            values[t] = scale
            values[37-t] = sign*scale
    rows = list(relations(sign))
    require(all(sum(a*b for a, b in zip(r, values)) == 0 for r in rows),
            "integral solution")
    require(any(values) and rank_mod_101(rows) == 37, "one-dimensional kernel")
    print("Parity", sign, "  matrix rank mod 101 = 37, integral kernel checked")
    return values


def integral(values, a, b):
    """Sum along convergents from infinity to a/b.

    For consecutive convergents u/v, w/x, the path u/v -> w/x is the
    image of 0 -> infinity under a matrix with columns (w,x), (u,v).
    Negate the second column whenever necessary to make determinant +1.
    """
    require(b > 0, "denominator")
    u, v, w, x = 0, 1, 1, 0
    total = 0
    while b:
        q, rem = divmod(a, b)
        a, b = b, rem
        u, v, w, x = w, x, q*w+u, q*x+v
        det = w*v-u*x
        require(abs(det) == 1, "unimodular edge")
        total += values[index(x, det*v)]
    return total


def plus_bins(values, m):
    size, modulus = 5**m, 5**(m+1)
    # Fourth powers remove the order-four Teichmueller subgroup.
    labels = {pow(6, 4*j, modulus): j for j in range(size)}
    require(len(labels) == size, "cyclotomic generator")
    bins = [0]*size
    for a in range(1, modulus):
        if a % 5:
            bins[labels[pow(a, 4, modulus)]] += integral(values, a, modulus)
    return bins


def minus_sum(values, j):
    modulus = 3*5**j
    return sum((1 if a % 3 == 1 else -1)*integral(values, a, modulus)
               for a in range(1, modulus) if gcd(a, modulus) == 1)


def main():
    elliptic_checks()
    even = symbols(1, (14, 15, 16), (5, 7, 8))
    odd = symbols(-1, (8, 9, 12, 13, 14), (3, 4, 17))
    groups = [(1, 7), (6, 8), (2, 11), (9, 12), (3, 4)]
    pairs = [tuple(integral(even, a, 25) for a in pair) for pair in groups]
    require(pairs == [(0, -1), (0, 0), (0, 1), (1, 0), (-1, 0)], "pairs")
    plus = [plus_bins(even, m) for m in range(5)]
    require(plus[:2] == [[0], [-2, 0, 2, 2, -2]], "initial even sums")
    for m in range(2, len(plus)):
        size = 5**(m-1)
        for j in range(size):
            lhs = sum(plus[m][j::size])
            rhs = -2*plus[m-1][j]-plus[m-2][j % (size//5)]
            require(lhs == rhs, "even recurrence")
    print("Even pairs =", pairs, "  P_0, P_1 =", plus[:2])
    minus = [minus_sum(odd, j) for j in range(6)]
    require(minus[:3] == [-2, 0, 8], "initial odd sums")
    for j in range(3, len(minus)):
        require(minus[j] == -2*minus[j-1]-5*minus[j-2], "odd recurrence")
    print("Odd sums J_0 through J_5 =", minus)
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
