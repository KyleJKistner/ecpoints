#!/usr/bin/env python3
"""Integer and rational checks at conductor 18097. Python >= 3.9, no packages.

The coefficient bounds and identification of the periods and Selmer groups
are explained in the accompanying proof. No numerical or curve tables enter.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, factorial, isqrt

N = 18097
POINTS = ((-4, 2), (-1, -4), (0, 2))
SUMS = ((6, 11), (3, -6), (42, -297))
S = 10**14  # denominator for outward rounding


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def prime(p):
    return p > 1 and all(p % i for i in range(2, isqrt(p)+1))


def f(x, y):
    return y*y + x*y + y - x**3 - x*x + 10*x - 6


@lru_cache(None)
def a(n):
    """Hecke coefficient by multiplication and direct point counting."""
    check(1 <= n < N, "coefficient range")
    if n == 1:
        return 1
    for d in range(2, isqrt(n)+1):
        if n % d == 0:
            return a(d)*a(n//d) - (d*a(n//(d*d)) if n % (d*d) == 0 else 0)
    if n == 2:
        return 2 - sum(f(x, y) % 2 == 0 for x, y in product(range(2), repeat=2))
    character = [-1]*n
    character[0] = 0
    for y in range(1, (n+1)//2):
        character[(y*y) % n] = 1
    return -sum(character[(4*x**3+5*x*x-38*x+25) % n] for x in range(n))


def add(P, R, p):
    if P is None:
        return R
    x, y = P
    u, v = R
    if x == u:
        if (y+v+x+1) % p == 0:
            return None
        m = (3*x*x+2*x-10-y)*pow(2*y+x+1, -1, p) % p
    else:
        m = (v-y)*pow(u-x, -1, p) % p
    X = (m*m+m-1-x-u) % p
    Y = (m*(x-X)-y-X-1) % p
    check(f(X, Y) % p == 0, "sum modulo a prime")
    return X, Y


def arithmetic():
    b2, b4, b6 = 1+4, -20+1, 1+24
    b8 = (b2*b6-b4*b4)//4
    c4, c6 = b2*b2-24*b4, -b2**3+36*b2*b4-216*b6
    delta = -b2**2*b8-8*b4**3-27*b6**2+9*b2*b4*b6
    check(prime(N) and (c4, c6, delta) == (481, -8945, N), "invariants")
    check(pow(-c6, (N-1)//2, N) == N-1 and (N+1) % 3, "nonsplit reduction")
    check((a(2), a(3)) == (-1, -1), "small traces")
    for p, l in ((2, 3), (3, 2), (5, 2), (7, 3), (11, 5)):
        check(all((x*x-a(l)*x+l) % p for x in range(p)), "Frobenius")
    for P in POINTS+SUMS:
        check(f(*P) == 0, "integral point")
    for ((x, y), (u, v)), (X, Y) in zip(combinations(POINTS, 2), SUMS):
        m = Q(v-y, u-x)
        check((X, Y) == (m*m+m-1-x-u, m*(x-X)-y-X-1), "pairwise sum")
    rows = []
    for p, k, W in ((7, 3, (2, 6)), (11, 6, (9, 0)), (19, 8, (13, 5))):
        check(prime(p) and p+1-a(p) == 3*k, "reduction order")
        x, y = W
        check(add(add(W, W, p), W, p) is None, "order three")
        row = []
        for u, v in POINTS:
            R = None
            for _ in range(k):
                R = add(R, (u % p, v % p), p)
            row.append([None, W, (x, (-x-y-1) % p)].index(R))
        rows.append(row)
    check(rows == [[1, 1, 1], [1, 2, 1], [1, 1, 2]], "independent images")
    print("Invariants, Frobenius tests and reductions verified. Rows", rows)


def elementary_bounds():
    def atan(r, k):
        return sum((-1)**i*r**(2*i+1)/(2*i+1) for i in range(k+1))

    pi = Q(3141592653589793, 10**15)
    top = pi + Q(1, 10**15)
    check(pi < 16*atan(Q(1, 5), 13)-4*atan(Q(1, 239), 4), "lower pi")
    check(top > 16*atan(Q(1, 5), 14)-4*atan(Q(1, 239), 5), "upper pi")
    root = Q(isqrt(N*S*S), S)
    hi = root + Q(1, S)
    check(root*root < N < hi*hi, "square root")
    return pi, top, root, hi


def q_bounds(h):
    def series(t, k):
        return sum((-t)**i/factorial(i) for i in range(k+1))

    pi, top, root, hi = elementary_bounds()
    return series(2*top/(h*root), 11), series(2*pi/(h*hi), 12)


def floor(x):
    return x.numerator//x.denominator


def cosine(j):
    """Return integer lower and upper bounds scaled by S."""
    pi, top, _, _ = elementary_bounds()
    t = 2*pi*min(j, 27-j)/27
    y = sum((-1)**k*t**(2*k)/factorial(2*k) for k in range(17))
    err = t**34/factorial(34) + top-pi
    return floor(S*(y-err)), -floor(-S*(y+err))


def symbols():
    # The largest and smallest roots of this cubic differ by < 7.
    def cubic(x):
        return 4*x**3+5*x*x-38*x+25

    check(cubic(-5) < 0 < cubic(0) and cubic(1) < 0 < cubic(2), "roots")
    pi = elementary_bounds()[0]
    check(pi*pi > 7, "period greater than one")
    nmax = 6500
    lo, hi = q_bounds(27)
    ql, qh = floor(lo*S), -floor(-hi*S)
    # Accumulate by n mod 27 before inserting the cosine factors.
    low = [0]*27
    high = [0]*27
    l = u = S
    for n in range(1, nmax+1):
        l, u = l*ql//S, -((-u*qh)//S)
        v, w = sorted((a(n)*l, a(n)*u))
        low[n % 27] += v//n
        high[n % 27] -= (-w)//n
    check(4*u*qh*25 < S*(S-qh), "tail below 1/25")
    cos = [cosine(i) for i in range(27)]
    target = [-1, 1, -1, -1, 1, 0, -1, 1, 1]
    for j, value in enumerate(target):
        r = pow(4, j, 27)
        c = -pow(N*r, -1, 27) % 27
        check((1+N*r*c) % 27 == 0, "Fricke matrix")
        lower = upper = 0
        for i in range(27):
            v, w = cos[i*r % 27]
            x, y = cos[i*c % 27]
            terms = [s*t for s in (v-y, w-x) for t in (low[i], high[i])]
            lower += min(terms)
            upper += max(terms)
        lower = Q(lower, S*S) - Q(1, 25)
        upper = Q(upper, S*S) + Q(1, 25)
        if value:
            left, right = sorted((value*lower, value*upper))
            check(Q(9, 5) < left <= right < Q(19, 10), "signed period interval")
        else:
            check(-1 < lower <= upper < 1, "zero symbol")
    coeff = [sum(comb(j, k)*v for j, v in enumerate(target)) % 3 for k in range(6)]
    check(coeff == [0, 0, 0, 2, 1, 2], "cyclotomic projection")
    print("Denominator 27 symbols", target, "coefficients through degree five", coeff)



if __name__ == "__main__":
    arithmetic()
    symbols()
