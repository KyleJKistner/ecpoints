#!/usr/bin/env python3
"""Exact finite checks for E of conductor 563 and its twist by -11.

Run with Python 3.9 or later. Uses only the standard library. No curve
tables, modular-symbol tables or floating-point approximations are inputs.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt

N = 563
E = (1, 1, 1, -15, 16)
TWIST = (1, -14, 1, -1755, -21629)


def check(ok, message):
    if not ok:
        raise ArithmeticError(message)


def invariants(curve):
    a1, a2, a3, a4, a6 = curve
    b2 = a1*a1 + 4*a2
    b4 = 2*a4 + a1*a3
    b6 = a3*a3 + 4*a6
    b8 = (b2*b6 - b4*b4)//4
    return (b2*b2 - 24*b4, -b2**3 + 36*b2*b4 - 216*b6,
            -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6)


def equation(x, y):
    return y*y + x*y + y - x**3 - x*x + 15*x - 16


@lru_cache(None)
def a(n):
    """Hecke coefficients for 1 <= n < 563, via point counting."""
    check(1 <= n < N, "coefficient out of bounds")
    if n == 1:
        return 1
    for p in range(2, isqrt(n)+1):
        if n % p == 0:
            return a(p)*a(n//p) - (p*a(n//(p*p)) if n % (p*p) == 0 else 0)
    return n - sum(equation(x, y) % n == 0 for x in range(n) for y in range(n))


def add(P, R, p):
    """Chord and tangent law for the specified equation over F_p."""
    if P is None:
        return R
    if R is None:
        return P
    x, y = P
    u, v = R
    if x == u:
        if (y+v+x+1) % p == 0:
            return None
        m = (3*x*x+2*x-15-y)*pow(2*y+x+1, -1, p) % p
    else:
        m = (v-y)*pow(u-x, -1, p) % p
    X = (m*m+m-1-x-u) % p
    Y = (m*(x-X)-y-X-1) % p
    check(equation(X, Y) % p == 0, "point addition")
    return X, Y


def multiple(k, P, p):
    R = None
    for _ in range(k):
        R = add(R, P, p)
    return R


def rational_add(P, R):
    if P is None:
        return R
    if R is None:
        return P
    x,y = map(Q,P)
    u,v = map(Q,R)
    if x == u and y+v+x+1 == 0:
        return None
    t = (v-y)/(u-x) if x != u else (3*x*x+2*x-15-y)/(2*y+x+1)
    X = t*t+t-1-x-u
    Y = t*(x-X)-y-X-1
    check(equation(X,Y) == 0, "rational addition")
    return X,Y


def tame_regulator():
    """Compute the rigidified [O]-section on the three 13-fold multiples."""
    P,R = (1,1),(4,4)
    result = []
    for S in (P,R,rational_add(P,R)):
        W = None
        for _ in range(13):
            W = rational_add(W,S)
        x,y = W
        d = isqrt(x.denominator)
        check(d*d == x.denominator and d%7 == 0, "denominator at 7")
        u = (-x/y)/d
        result.append(u.numerator * pow(u.denominator,-1,7) % 7)
    check(result == [3,2,6], "tame units")
    logs = [next(i for i in range(3) if x in (3**i%7, -3**i%7)) for x in result]
    a,b,c = logs
    off = (c-a-b)*2 % 3
    det = (a*b-off**2) % 3
    check(det == 2, "tame height determinant")
    print("Units at 7:", result, "exponents modulo sign:",logs,"determinant:",det)


def arithmetic():
    check(all(N % p for p in range(2, isqrt(N)+1)), "conductor prime")
    check(invariants(E) == (721, -19385, -N), "invariants")
    check(pow(19385, 281, N) == 1 and (N-1) % 3 == 1, "split at 563")
    primes = (2, 3, 7, 13, 17)
    counts = tuple(p+1-a(p) for p in primes)
    check(counts == (4, 5, 13, 12, 21), "point counts")
    for ell, p in ((2, 3), (3, 2), (5, 2), (7, 3)):
        check(all((x*x-a(p)*x+p) % ell for x in range(ell)),
              "irreducible Frobenius polynomial")
    P, R = (1, 1), (4, 4)
    check(equation(*P) == equation(*R) == 0, "rational points")
    for p, k, expected in ((13, 4, (P, None)), (17, 7, ((13, 13), (13, 13)))):
        check(tuple(multiple(k, T, p) for T in (P, R)) == expected,
              "independence mod 3")
    d = -11
    check(d % 4 == d % 3 == 1 and pow(d, 281, N) == N-1, "twist splitting")
    check(TWIST == (1, (5*d-1)//4, 1, (-58*d*d-2)//4, (65*d**3-1)//4),
          "twist equation")
    check(invariants(TWIST) == (721*d*d, -19385*d**3, -N*d**6),
          "twist invariants")
    # After completing the square and negating the variable, the I0*
    # cubic at 11 has these roots, up to a nonzero scalar factor.
    check([x for x in range(11) if (4*x**3+5*x*x-58*x+65) % 11 == 0]
          == [3, 7, 8], "I0* cubic")
    print("Point counts at", primes, "are", counts)
    print("Invariants, Frobenius tests, independent reductions and twist verified.")


def index(c, d):
    """Index c/d in P^1(F_563), with 563 denoting infinity."""
    if d % N:
        return c*pow(d, -1, N) % N
    check(c % N != 0, "invalid projective point")
    return N


def edges(b, h):
    """Indices along the continued-fraction path from infinity to b/h."""
    u, v, w, x = 0, 1, 1, 0
    while h:
        q, r = divmod(b, h)
        b, h = h, r
        u, v, w, x = w, x, q*w+u, q*x+v
        det = w*v-u*x
        check(abs(det) == 1, "unimodular edge")
        # The path u/v -> w/x is g(0) -> g(infinity), with second
        # column multiplied by det to make the determinant positive.
        yield index(x, det*v)


def relations(sign):
    """Rows are sparse dictionaries of integer coefficients."""
    for c, d in [(t, 1) for t in range(N)] + [(1, 0)]:
        i = index(c, d)
        row = Counter([i])
        row[index(-c, d)] -= sign
        yield row
        yield Counter([i, index(d, -c)])
        yield Counter([i, index(d, -c-d), index(-c-d, c)])
    # a_2 = -1. Evaluate I(t)+I(2t)+I(t/2)+I((t+1)/2)=0.
    for b, h in [(0, 1)] + [(1, j) for j in range(1, 101)]:
        row = Counter()
        for r, s in ((b, h), (2*b, h), (b, 2*h), (b+h, 2*h)):
            row.update(edges(r, s))
        yield row


def kernel(rows):
    """Row reduction mod 101. Return one generator of a line."""
    pivots = {}
    for original in rows:
        row = original.copy()
        while row:
            j = min(row)
            t = row[j] % 101
            if not t:
                del row[j]
            elif j not in pivots:
                inv = pow(t, -1, 101)
                pivots[j] = {k: inv*s % 101 for k, s in row.items() if s % 101}
                break
            else:
                for k, s in pivots[j].items():
                    row[k] -= t*s
    check(len(pivots) == N, "rank mod 101")
    values = [1]*(N+1)
    for j in sorted(pivots, reverse=True):
        values[j] = -sum(t*values[k] for k, t in pivots[j].items() if k != j) % 101
    return values


def integral(m, b, h):
    return sum(m[j] for j in edges(b, h))


def symbols(sign):
    rows = list(relations(sign))
    v = kernel(rows)
    b, h, value = (1, 7, 1) if sign == 1 else (4, 11, 4)
    scale = value*pow(integral(v, b, h), -1, 101) % 101
    # The lift is verified over the integers, so no height bound is needed.
    m = [(scale*t+50) % 101-50 for t in v]
    check(all(sum(t*m[j] for j, t in row.items()) == 0 for row in rows),
          "integral kernel")
    check(1 in m and integral(m, b, h) == value, "primitive and normalized")
    check(integral(m, 0, 1) == 0, "central value")
    print("Parity", sign, ":", len(rows), "rows, rank 563 mod 101, primitive lift checked.")
    return m


def times(k,P):
    R=None
    while k:
        if k%2: R=rational_add(R,P)
        k//=2
        if k: P=rational_add(P,P)
    return R
def units(l):
    P,R=(1,1),(4,4)
    result=[]
    k=l+1-a(l)
    for S in (P,R,rational_add(P,R)):
        x,y=times(k,S)
        d=isqrt(x.denominator)
        check(d*d==x.denominator and d%l==0,"denominator")
        u=(-x/y)/d
        result.append(u.numerator*pow(u.denominator,-1,l)%l)
    g=next(i for i in range(2,l) if pow(i,(l-1)//3,l)!=1)
    logs=[next(j for j in range(3) if pow(x*pow(g,-j,l),(l-1)//3,l)==1) for x in result]
    b,c,z=logs
    v=(z-b-c)*2%3
    pencil=[(b*c-v*v)%3]+[((1+i*b)*(2+i*c)-(i*v)**2)%3 for i in range(3)]
    print('l,k,units,gen,exps,matrix,dets',l,k,result,g,logs,(b,v,c),pencil,flush=True)
    check((l,k,result,g,logs,pencil)==(37,44,[11,27,25],2,[0,0,1],[2,2,1,1]),
          "nonsingular pencil at 7 and 37")

def mark(x,l,g):
    return next(i for i in range(3) if pow(x*pow(g,-i,l),(l-1)//3,l)==1)

def bicyclic(m):
    units(37)
    product=1
    for h,i,j,expected in [(7,1,0,[2,-4,2]),(37,0,1,[-8,4,4]),
                           (259,1,1,[-2,4,-2]),(259,1,2,[-2,4,-2])]:
        vec=[0]*3
        for x in range(1,h):
            if (h%7==0 and x%7==0) or (h%37==0 and x%37==0):
                continue
            z=(i*mark(x,7,3) if i else 0)+(j*mark(x,37,2) if j else 0)
            vec[z%3]+=integral(m,x,h)
        check(vec==expected and sum(vec)==0, "primitive projections")
        norm=Q(3,8)*sum(t*t for t in vec)
        print("Conductor",h,"direction",(i,j),"doubled coefficients",vec,"norm",norm)
        product*=norm
    check(product==4*3**8,"bicyclic analytic ratio")
    print("Normalized analytic ratio:",product)


def chi(n):
    return {0: 0, 1: 1, 10: -1}[pow(n, 5, 11)]


def modular_symbols():
    plus, minus = symbols(1), symbols(-1)
    bicyclic(plus)
    check(integral(plus, 1, 3) == 0, "level 3")
    for h, g, reps in ((7, 3, (1, 2, 3)), (9, 4, (1, 2, 4))):
        check([integral(plus, b, h) for b in reps] == [1, 1, -2],
              "even symbols")
        bins = [sum(integral(plus, (s*g**j) % h, h) for s in (1, -1))
                for j in range(3)]
        check(bins == [2, -4, 2], "projected group ring coefficients")
        print("Denominator", h, "generator", g, "coefficients", bins)
    odd = [integral(minus, b, 11) for b in range(1, 6)]
    check(odd == [0, 0, 0, 4, 0], "odd symbols")
    check(sum(chi(b)*integral(minus, b, 11) for b in range(1, 11)) == 8,
          "Gauss sum transform")
    print("Odd symbols for a/11, 1 <= a <= 5:", odd)


def exp_index(t, k):
    """Truncated Taylor sum for exp(-t), an upper bound for even k."""
    return sum((-t)**n/factorial(n) for n in range(k+1))


def analytic_rank():
    # For G(q) = f(q)/q, Abel summation gives G'_{<=40}(q) <= -1
    # throughout [0,z]. The remaining terms are bounded geometrically.
    z = Q(77, 100)
    check(exp_index(2*Q(314, 100)/24, 4) < z, "q cutoff")
    total = 0
    for m in range(2, 41):
        total += (m-1)*a(m)*z**(m-2)
        check(total <= -1, "Abel summation")
    tail = 2*40*41*z**39/(1-42*z/40)
    check(tail < Q(65, 100), "derivative tail")
    print("All 39 derivative partial sums <= -1, derivative tail < 0.65.")


def signs():
    # 3.14159 < pi < 3.14160. A rational check using Machin's identity.
    def atan(r, k):
        return sum((-1)**n*r**(2*n+1)/(2*n+1) for n in range(k+1))
    pi_lo, pi_hi = Q(314159, 100000), Q(314160, 100000)
    check(pi_lo < 16*atan(Q(1, 5), 5)-4*atan(Q(1, 239), 2), "lower pi")
    check(pi_hi > 16*atan(Q(1, 5), 6)-4*atan(Q(1, 239), 1), "upper pi")
    s_lo, s_hi = Q(2372762, 100000), Q(2372763, 100000)
    check(s_lo**2 < N < s_hi**2, "square root")
    # cos(2*pi*j/7) for j=1,2,3 are the three roots in descending order.
    def poly(x):
        return 8*x**3+4*x*x-4*x-1
    unit = Q(1, 10**6)
    cosines = [(Q(1), Q(1))]
    for n in (623489, -222521, -900969):
        lo, hi = n*unit, (n+1)*unit
        check(poly(lo)*poly(hi) < 0, "cosine brackets")
        cosines.append((lo, hi))

    def cosine(n):
        j = n % 7
        return cosines[min(j, 7-j)]

    for h, q0, terms in ((7, 962877, 140), (11, 976214, 250)):
        # q0 / 10^6 < exp(-2 pi/(h sqrt(N))) < (q0+1) / 10^6.
        lo, hi = q0*unit, (q0+1)*unit
        check(lo < exp_index(2*pi_hi/(h*s_lo), 5), "q lower")
        check(hi > exp_index(2*pi_lo/(h*s_hi), 6), "q upper")
        lower = Q(0)
        for n in range(1, terms+1):
            if h == 7:
                # C=2 satisfies N*C = -1 mod 7 in the Fricke transform.
                weight = [u+v for u, v in zip(cosine(n), cosine(2*n))]
            else:
                weight = [chi(n)]
            lower += min(Q(a(n), n)*w*q**n for w in weight for q in (lo, hi))
        # Deligne gives |a_n| <= d(n)*sqrt(n) <= 2n.
        tail = (4 if h == 7 else 2)*hi**(terms+1)/(1-hi)
        if h == 7:
            check(lower > Q(5, 2) and tail < Q(53, 100), "even sign")
            print("Re I(1/7): partial sum > 2.5 and tail < 0.53.")
        else:
            check(lower > Q(7, 10) and tail < Q(21, 100), "twist sign")
            print("L(E^(-11),1)/2: partial sum > 0.7 and tail < 0.21.")


if __name__ == "__main__":
    arithmetic()
    modular_symbols()
    tame_regulator()
    analytic_rank()
    signs()
    print("All exact finite checks passed.")
