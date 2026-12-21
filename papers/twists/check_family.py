"""Finite certificate for infinitely many j with exact rank-three twists.

Use ordinary Python 3.9+ with assertions enabled. The proof in family.tex
explains how the formal symbols here arise. The calculations are over F_2.
Generators are (-1,2,3,5,7), seven signed outer primes (last positive),
then six positive inner primes. At odd primes the low bit is valuation
parity and the next bit is the Legendre bit. At 2 use (2,-1,5) in order.
"""
from itertools import combinations, product
from math import isqrt, prod

FIXED = (-1, 2, 3, 5, 7)
FORMS = ((1, 0), (0, 1), (-1, 1), (1, 1), (1, 2), (2, 1))
DIV = (2, 5, 1, 9, 4, 7)
OUT = (17, 13, 31, 11, 41, 19, 7591)
SEED = FIXED + OUT
N = 18
# One row per open real sector. Columns are masks of the Legendre bits
# of the six inner primes at each of the seven outer primes in order.
MASKS = {
    (-5, 2): (0, 4, 48, 47, 0, 45, 38),
    (-3, 2): (0, 8, 58, 31, 43, 51, 25),
    (-3, 4): (1, 12, 15, 63, 43, 30, 63),
    (-1, 4): (2, 59, 63, 32, 0, 33, 25),
    (1, 2): (2, 51, 10, 32, 63, 63, 63),
    (3, 2): (3, 59, 15, 16, 3, 18, 38),
    (5, -2): (0, 4, 15, 48, 23, 12, 38),
    (3, -2): (1, 8, 63, 16, 40, 45, 38),
    (3, -4): (60, 0, 5, 0, 43, 30, 38),
    (1, -4): (1, 55, 53, 0, 3, 63, 63),
    (-1, -2): (61, 55, 0, 31, 40, 33, 0),
    (-3, -2): (0, 8, 0, 15, 3, 51, 38),
}


def branches(m, n):
    a, b, c = n*(m+n)*(m+2*n), m*(m+n)*(2*m+n), m*n*(n-m)
    return (-a, a, -b, b, -c, c), (-(b*c)**2, -(a*c)**2, -(a*b)**2)


R, E = branches(34, 65)


def check_polynomials():
    # Both sides are homogeneous in m,n, so n = 1 suffices.
    # The cleared identities have degree <= 54 in m and <= 6 in z.
    for m in range(55):
        n = 1
        r, e = branches(m, n)
        a, b, c = r[1::2]
        q = m*m + m*n + n*n
        assert (a-b, a+b) == (2*(n-m)*(m+n)**2, 2*(m+n)*q)
        assert (a-c, a+c) == (2*n*q, 2*n*n*(2*m+n))
        assert (b-c, b+c) == (2*m*m*(m+2*n), 2*m*q)
        k = m*n*(n-m)*(m+n)*(m+2*n)*(2*m+n)
        h = m*n*(m+n)
        w = 8*m**4*n**4*(m-n)**2*(m+n)**4*(m+2*n)**2*(2*m+n)**2
        assert prod(-k*k - ei for ei in e) == w*w
        for z in range(7):
            f = prod(z-y for y in r)
            assert prod(-(a*b*c)**2 - ei*z*z for ei in e) == (a*b*c)**4*f
            for ei, (u, v) in zip(e, ((b,c), (-c,a), (-a,-b))):
                assert (-k*k*(z-h)**2 - ei*(z+3*h)**2
                        == (-k*k-ei)*(z-u)*(z-v))


def bits(n):
    """Squareclass exponents for a product supported on the seed."""
    assert n
    a, n = int(n < 0), abs(n)
    for j, p in enumerate(SEED[1:], 1):
        while n % p == 0:
            n //= p
            a ^= 1 << j
    assert n == 1
    return a


def val(n, p):
    assert n
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def local(n, p):
    if p == -1:
        return int(n < 0)
    v = val(n, p)
    u = n // p**v
    if p == 2:
        return (v & 1) ^ {1: 0, 7: 2, 5: 4, 3: 6}[u % 8]
    return (v & 1) ^ (2*int(pow(u, (p-1)//2, p) != 1))


def add_bits(row, a):
    """Evaluate a product with exponent mask a in the indicated local row."""
    z = 0
    for j, v in enumerate(row):
        if (a >> j) & 1:
            z ^= v
    assert not (a >> len(row))
    return z


def independent(xs):
    piv = {}
    for z in xs:
        while z and z.bit_length() in piv:
            z ^= piv[z.bit_length()]
        if z:
            piv[z.bit_length()] = z
    return list(piv.values())


def sign_data(rep):
    m, n = rep
    forms = [a*m+b*n for a,b in FORMS]
    assert all(forms)
    return [int(x < 0) for x in forms] + [0]


def symbol_table(rep, outer, inner):
    # Rows are places. Columns are the signed generators.
    s = sign_data(rep)
    masks = MASKS[rep]
    rows = [[0]*N for _ in range(N)]
    rows[0] = [1,0,0,0,0] + s + [0]*6
    for j in range(1, 5):
        rows[j][:12] = [local(q, SEED[j]) for q in SEED]
    eta = []
    for i, p0 in enumerate(OUT):
        # |P_i| is congruent to (-1)^s_i times its seed at fixed places.
        mod = (-1)**s[i] * p0
        h = int(mod % 4 == 3)
        eta.append(h)
        row = rows[5+i]
        row[0] = 2*h
        row[1] = 2*int(mod % 8 in (3,5))
        for j in range(2,5):
            q = SEED[j]
            row[j] = local(mod,q) ^ (2*(h & int(q % 4 == 3)))
        row[5+i] = 1 ^ (2*(s[i] & h))
        for j in range(6):
            assert all(((masks[i] >> j) ^ (masks[i] >> k)) & 1 == 0
                       for k in range(j) if (R[j]-R[k]) % p0 == 0)
            row[12+j] = rows[12+j][5+i] = 2*((masks[i] >> j) & 1)

    def recipro(i,j):
        return 2*((eta[i]&eta[j]) ^ (s[i]&eta[j]) ^ (s[j]&eta[i]))

    def detbit(i,j):
        x,y = FORMS[i]
        z,w = FORMS[j]
        return add_bits(rows[5+i][:5], bits((x*w-y*z)*DIV[j]))

    omega = [2*outer] + [2*outer ^ detbit(0,j) ^ detbit(j,0) ^ recipro(0,j)
                          for j in range(1,6)]
    for i,(x,y) in enumerate(FORMS):
        for j in range(6):
            if i != j:
                rows[5+i][5+j] = omega[i] ^ detbit(i,j)
        rows[5+i][11] = add_bits(rows[5+i][:5], bits(x*x-x*y+y*y))
        rows[11][5+i] = rows[5+i][11] ^ recipro(i,6)
    for i,j in combinations(range(7),2):
        assert rows[5+i][5+j] ^ rows[5+j][5+i] == recipro(i,j)
    # Each inner prime is 1 mod 840. The sign of v modulo the first
    # prime is free, and reciprocity determines the other five bits.
    def diffbit(i,j):
        return add_bits(rows[12+i][:12], bits(R[i]-R[j]))

    theta = [2*inner] + [2*inner ^ diffbit(0,j) ^ diffbit(j,0)
                         for j in range(1,6)]
    for i,j in product(range(6),repeat=2):
        rows[12+i][12+j] = 1 if i == j else theta[i] ^ diffbit(i,j)
    for i,j in combinations(range(6),2):
        assert rows[12+i][12+j] == rows[12+j][12+i]
    # All nonarchimedean valuation-parity bits must be diagonal.
    for i in range(1,N):
        assert all(v % 2 == int(i == j) for j,v in enumerate(rows[i]))
    return rows


def generators(rep, i, row, width):
    def pair(a,b):
        return a | (b << width)

    if i == 0:
        _, e = branches(*rep)
        assert len(set(e)) == 3
        return [pair(int(e[0] != min(e)),int(e[1] != min(e)))]
    if i < 5:
        p = FIXED[i]
        xs = {2: (E[0],E[1],E[0]+4), 3: (E[0],81),
              5: (E[0],25), 7: (E[0],E[1])}[p]
        out = []
        for x in xs:
            z = [x-e for e in E]
            if 0 in z:
                z[z.index(0)] = prod(v for v in z if v)
            assert all(val(v,p)+3 < 32 for v in z)
            a,b,c = [local(v,p) for v in z]
            assert a ^ b ^ c == 0
            out.append(pair(a,b))
        return out

    d = 63 << 12

    def torsion(j):
        z = [add_bits(row, bits(E[j]-e) ^ d) for e in E if e != E[j]]
        z.insert(j,z[0]^z[1])
        return pair(z[0],z[1])

    if 5 <= i <= 10:
        gaps = {(j,k):val(E[j]-E[k],SEED[i])
                for j,k in combinations(range(3),2)}
        j,k = max(gaps, key=gaps.get)
        h,h1,g = sorted(gaps.values())
        assert h == h1 and h % 2 == 0 and g > h and g % 2 == 1
        unit = pair(2*int(0 in (j,k)),2*int(1 in (j,k)))
        return [torsion(j),unit]
    if i == 11:
        assert all(val(x-y,SEED[i]) == 1 for x,y in combinations(E,2))
    return [torsion(0),torsion(1)]


def check_case(rep, outer, inner):
    rows = symbol_table(rep,outer,inner)
    eqs = []
    for i,row in enumerate(rows):
        w = 1 if i == 0 else (3 if i == 1 else 2)
        gen = generators(rep,i,row,w)
        assert len(independent(gen)) == w
        cols = row + [z << w for z in row]

        def dot(a,b):
            return bin(a & b).count("1") % 2

        ann = independent(a for a in range(1 << (2*w))
                          if all(not dot(a,b) for b in gen))
        assert len(ann) == w
        for h in ann:
            eqs.append(sum(dot(h,c) << j for j,c in enumerate(cols)))
    assert len(eqs) == 36
    rank = len(independent(eqs))
    assert rank == 31
    return rank


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active")
    check_polynomials()
    assert len(set(OUT)) == 7
    assert all(p>7 and all(p % j for j in range(2,isqrt(p)+1)) for p in OUT)
    assert all(a*34+b*65 == d*p
               for (a,b),d,p in zip(FORMS,DIV,OUT))
    assert 34**2 + 34*65 + 65**2 == OUT[-1]
    assert len({tuple(sign_data(rep)) for rep in MASKS}) == 12
    # Each bit is one of the two local valuations at six inner primes.
    assert len(independent([63, 63 << 6, 60 | (51 << 6), 23 | (45 << 6)])) == 4
    for rep in MASKS:
        ranks = [check_case(rep,a,b) for a,b in product((0,1),repeat=2)]
        print("sector",rep,"matrix ranks",ranks)
    print("All 48 matrices have 36 columns and nullity 5.")
