"""Independent rational bounds for Quadratic Layers section 3 plus more bases.

The only assumed arithmetic is in the accompanying report. Default output
lists every successful field with a lower bound or rational x witness.
No optional packages. Run with Python 3.9+ and assertions enabled.
"""
from fractions import Fraction as Q
from math import gcd, isqrt, factorial
from functools import lru_cache

scale = 10**20
limit = 256


def arctan_inv(x, n):
    return sum(Q((-1)**k, (2*k+1)*x**(2*k+1)) for k in range(n))


# Machin's identity. The odd and even partial sums enclose arctan(1/x).
pi_lo = 16*arctan_inv(5, 20) - 4*arctan_inv(239, 21)
pi_hi = 16*arctan_inv(5, 21) - 4*arctan_inv(239, 20)
assert 3 < pi_lo < pi_hi < Q(31415927, 10**7)
sqrtlo = Q(isqrt(11*scale*scale), scale)
sqrthi = sqrtlo + Q(1, scale)
assert sqrtlo**2 < 11 < sqrthi**2


def squarefree(x):
    return x and all(x % (p*p) for p in range(2, isqrt(abs(x))+1))


def fundamental(D):
    return (D % 4 == 1 and squarefree(D)) or (
        D % 4 == 0 and (D//4) % 4 in (2,3) and squarefree(D//4))


def chi(D, n):
    """Kronecker symbol (D/n), positive n."""
    assert n > 0
    a = 1
    while n % 2 == 0:
        n //= 2
        if D % 2 == 0:
            return 0
        if D % 8 in (3, 5):
            a = -a
    x = D % n
    while x:
        while x % 2 == 0:
            x //= 2
            if n % 8 in (3, 5):
                a = -a
        if n % 4 == x % 4 == 3:
            a = -a
        n, x = x, n % x
    return a if n == 1 else 0


@lru_cache(None)
def period(D):
    d = abs(D)
    v = tuple(chi(D, i) for i in range(1, d+1))
    assert D == 1 or sum(v) == 0
    return v


def coefficients(n):
    # q * product (1-q^m)^2 (1-q^(11m))^2, using Euler's pentagonal identity.
    c = {k*(3*k-1)//2: (1 if k%2 == 0 else -1)
         for k in range(-isqrt(n), isqrt(n)+1) if k*(3*k-1)//2 <= n}
    b = [0]*(n+1)
    b[1] = 1
    for d in (1, 1, 11, 11):
        w = [0]*(n+1)
        for i, z in c.items():
            shift = d*i
            for j in range(1, n+1-shift):
                w[j+shift] += b[j]*z
        b = w
    return b


def check_coefficients(b):
    """Compare with all prime traces and Hecke recurrences through this precision."""
    n = len(b)-1
    divisor = [0]*(n+1)
    for p in range(2,n+1):
        if divisor[p]:
            continue
        for m in range(p,n+1,p):
            divisor[m] = p
        if p == 2:
            trace = -2
        elif p == 11:
            trace = 1
        else:
            legendre = [-1]*p
            legendre[0] = 0
            for x in range(1,p):
                legendre[(x*x)%p] = 1
            trace = -sum(legendre[(4*x*x*(x-1)+1)%p] for x in range(p))
        assert b[p] == trace
    for m in range(2,n+1):
        p = divisor[m]
        r = m//p
        old = 0 if p == 11 or r%p else p*b[r//p]
        assert b[m] == b[p]*b[r]-old


def exp_minus(x, n):
    return sum((-x)**k / factorial(k) for k in range(n+1))


def ell_value(D, coeffs):
    d = abs(D)
    # Taylor remainders have alternating signs for positive input.
    zlo = exp_minus(2*pi_hi/(d*sqrtlo), 29)
    zhi = exp_minus(2*pi_lo/(d*sqrthi), 30)
    l, u = int(zlo*scale), int(zhi*scale)+1
    assert 0 < l <= u < scale
    lo = hi = scale
    total = 0
    N = 16*d
    v = period(D)
    for i in range(1, N+1):
        lo, hi = lo*l//scale, (hi*u+scale-1)//scale
        c = 2*coeffs[i]*v[(i-1)%d]
        total += (c*(lo if c >= 0 else hi))//i
    tail = Q(4*hi*u, scale*(scale-u))
    return Q(total, scale)-tail


def weight(D, rounds):
    """Long Dirichlet partial sums with explicit periodic remainder bounds."""
    d, v = abs(D), period(D)
    T = d*rounds
    l1 = l2 = 0
    for n in range(1, T+1):
        z = scale*v[(n-1)%d]
        l1 += z//n
        l2 -= (-z)//(n*n)
    A, B = Q(l1,scale)-Q(d,T), Q(l2,scale)+Q(d,T*T)
    assert A > 0 and B > 0
    return A/(2**(1+(D<0))*d*d*(pi_hi*pi_hi/6)*B)


def witnesses(base, height):
    """Find one explicit noncuspidal point for each successful quadratic base."""
    seen = {}
    for h in range(1, height+1):
        for a, b in [(u,h) for u in range(-h,h+1)] + [
                     (u,v) for v in range(1,h) for u in (h,-h)]:
            if gcd(abs(a),b) != 1 or a in (0, b):
                continue
            y = b*(4*a**3 - 4*a*a*b + b**3)
            for D in base:
                if D not in seen and y % D == 0 and y//D > 0:
                    z = isqrt(y//D)
                    if D*z*z == y:
                        seen[D] = (a,b,z)
                        break
    return seen


def decimal_down(x, digits):
    assert x >= 0
    m = int(x*10**digits)
    return f"{m//10**digits}.{m%10**digits:0{digits}d}"


def report(A, B, weights):
    no_points = sum(weights[D]*(Q(1,2) if D>0 else Q(121,244)) for D in A)
    infinitely_many = sum(weights[D] for D in B)
    for q in (no_points, infinitely_many):
        print("mass", decimal_down(q,10), "all %", decimal_down(100*q/Q(306,1000),5),
              "D4 %", decimal_down(100*q/Q(524,10000),5))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    base = sorted((D for D in range(-limit,limit+1) if D != 1 and fundamental(D)),
                  key=lambda d: (abs(d),d))
    coeffs = coefficients(16*limit)
    assert coeffs[:12] == [0,1,-2,-1,2,1,2,-2,0,-2,-2,1]
    check_coefficients(coeffs)
    A = {}
    for D in [1]+base:
        if D % 11 and chi(D,11)*(1 if D>0 else -1) == 1:
            L = ell_value(D, coeffs)
            if L > 0:
                A[D] = L
    print("base L(1) >", decimal_down(A.pop(1),10))
    B = witnesses(base, 160)
    assert set(A).isdisjoint(B)
    oldA = [-3,-4,5,12,-15,-20,-23]
    oldB = [-7,8,-8,13,17]
    assert set(oldA) <= set(A) and set(oldB) <= set(B)
    allD = sorted(set(A)|set(B), key=lambda d:(abs(d),d))
    # For larger discriminants the shorter cutoff still proves strict lower bounds.
    weights = {D:weight(D, 5000 if abs(D) <= 30 else 500) for D in allD}
    old_bounds = [130628,81425,74067,16895,8450,4731,4023,31965,33919,24767,14148,9485]
    for D, bound in zip(oldA+oldB, old_bounds):
        assert weights[D]*10**7 > bound
    print("Original sets")
    report(oldA, oldB, weights)
    print("Enlarged sets", len(A), len(B))
    report(A, B, weights)
    print("D,weight lower bound,twist L(1) lower bound or (a,b,z) witness")
    for D in allD:
        proof = decimal_down(A[D],10) if D in A else str(B[D])
        print(D, decimal_down(weights[D],12), proof, sep=",")
