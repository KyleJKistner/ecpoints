"""Finite check for Local_Signs.tex, using only Python 3 integer arithmetic.

The only external input is the 2-adic local root-number table in
L. Cowland Kellock and V. Dokchitser, Root numbers and parity phenomena,
Appendix A (doi:10.1112/blms.12931). The code implements the rows for
possible additive odd conductor and their twists. Other rows have constant
sign on unramified twists, or potentially multiplicative reduction.
No sampling is used. Run with 'python3 local_sign_checks.py'.
"""
from fractions import Fraction
from itertools import product


def sign(test):
    return 1 if test else -1


def h(unit):
    return sign(unit % 4 == 1)


def local(triple, x, y, z):
    """x, y, z are the odd parts of c4, c6, Delta in this order."""
    d, b, a = triple
    if triple == (0, 3, 3):
        return sign(y % 8 in ((1, 7) if x % 4 == 1 else (1, 3)))
    if d == 0 and b >= 4 and a == 2:
        if x % 4 == 3:
            return sign(b == 4)
        t = (x + 4 * (2 ** (b - 4)) * y) % 16
        if b == 4:
            return sign(t in (9, 13))
        return sign(t in (5, 9)) * sign(b >= 6)
    if triple == (1, 3, 2):
        return sign((x + 4 * y) % 16 == 3 or x % 16 == 11)
    if triple == (2, 3, 2):
        return h(z * y)
    if triple == (2, 4, 3):
        return sign((x + y) % 8 in (0, 6))
    if d == 2 and b == 4 and a >= 4:
        return h(y)
    if triple == (3, 3, 2):
        return -h(z)
    if d >= 4 and (b, a) == (3, 2):
        return -h(y)
    if triple == (4, 5, 4):
        return sign(x % 4 == 1 and (y % 4 == 1 or x * y % 8 == 3))
    if triple == (4, 5, 5):
        return sign(y % 4 == 3 or y % 8 == 5)
    if triple == (6, 6, 5):
        return -h(x)
    if d == 6 and b >= 7 and a == 4:
        if x % 4 == 1:
            return sign(b == 7)
        return sign((x - 4 * (2 ** (b - 7)) * y) % 16 in (7, 11))
    if triple == (7, 6, 4):
        return sign(y % 8 in (5, (5 * x) % 8))
    if triple == (8, 6, 4):
        t = x + 2 * y
        return sign(t % 16 == 3 or t % 32 == 23)
    if triple == (8, 7, 5):
        return sign((2 * x + y) % 8 == 7 or y % 8 == 3)
    if triple == (8, 7, 6):
        return sign(y % 4 == 3 or (2 * x + y) % 8 == 3)
    if triple == (9, 6, 4):
        return sign((2 * y + x) % 32 == 11 or y % 8 == 7)
    if triple == (10, 6, 4):
        return sign(y % 4 == 1 or (x - 2 * y) % 64 in (3, 19))
    if triple == (10, 8, 6):
        return -h(x * y)
    if d == 10 and b == 8 and a >= 7:
        return h(y)
    if triple == (11, 6, 4):
        return sign(y % 8 != 7)
    raise ValueError(triple)


def check(triple, group):
    d, b, a = triple
    # The triple for a twist by twice a unit, after renormalization.
    shift = 1 if d < 6 else -1
    other = (d + 6 * shift, b + 3 * shift, a + 2 * shift)
    valid = odd = 0
    for x, y in product(range(1, 64, 2), repeat=2):
        # c4^3 - c6^2 = 1728 Delta. Delta's odd part is needed only
        # when the valuation of the difference loses <=3 bits.
        diff = (2 ** (3 * a)) * x**3 - (2 ** (2 * b)) * y**2
        if diff % (2 ** (7 + d)) != 2 ** (6 + d):
            continue
        z = 3 * (diff // (2 ** (6 + d))) % 4  # 27 inverse mod 4
        valid += 1

        def root(u, twice=False):
            return local(other if twice else triple, x * u**2, y * u**3, z)

        if root(5) == root(1):
            continue
        odd += 1
        r = [root(-1), root(-5)]
        s = [h(u) * root(u, True) for u in (1, 5, -1, -5)]
        if group == 'A':
            good = sum(r) == 0 and sum(s) == 0
            if d in (1, 2, 7, 8):
                good = good and s[0] == -s[1] and s[2] == -s[3]
            else:
                good = good and s == [s[0], s[0], -s[0], -s[0]]
        else:
            good = len(set(r + s)) == 1
            if triple != (8, 6, 4):
                good = good and r[0] == 1
        if not good or -2 * sum(r) + sum(s) != 0:
            raise ArithmeticError((triple, x, y, z, r, s))
    if not odd:
        raise ArithmeticError(('no odd case', triple))
    print(f'{group}    {str(triple):12s}   {valid:>5d}     {odd:>5d}        0')
    return odd


if __name__ == '__main__':
    # b=6 represents b>=6 when a=2, b=9 represents b>=9 when a=4.
    groups = {
        'A': [(0,3,3), (0,4,2), (0,5,2), (0,6,2), (1,3,2), (2,4,3),
              (6,7,4), (6,8,4), (6,9,4), (7,6,4), (8,7,5), (9,6,4)],
        'B': [(4,5,4), (4,5,5), (8,6,4), (8,7,6), (10,6,4), (11,6,4)]}
    print('2-adic residue pairs modulo 64. Counts are not probabilities.')
    print('grp  (Delta,6,4)    valid       odd    failures')
    count = sum(check(t, g) for g, rows in groups.items() for t in rows)
    print('Odd-conductor residue cases checked:', count)
    a1, a3 = 182, 27 * 91**2
    disc = a3**3 * (a1**3 - 27*a3)
    c4 = a1 * (a1**3 - 24*a3)
    if disc != -(3**9) * 91**8 or c4 % 3 == 0 or a1 % 3 == 0:
        raise ArithmeticError('example at 3')
    for p in (7, 13):
        if c4 % p**3 or c4 % p**4 == 0 or p % 3 != 1:
            raise ArithmeticError(('example at', p))
    mu3 = Fraction(1-3, 1+3+9)
    print('Example discriminant:', disc)
    print('Local mean at 3:', mu3)
    print('Negative relative sign density:', (1+mu3)/2)
