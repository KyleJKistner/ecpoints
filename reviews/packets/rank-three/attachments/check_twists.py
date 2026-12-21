"""Exact finite checks for the rank-three construction. Run with Python 3.9+.

The two bits of the squareclass of a nonzero odd-local number are the
valuation parity and the Legendre bit of its unit part, in that order.
At 2 use generators (2, -1, 5). At infinity use the sign bit.
This verifies the finite calculations. The infinite-family argument and the
theorems it invokes are given in the accompanying manuscript.
"""
from math import prod, isqrt
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O so all checks are active")

E = (-36, -225, -8100)
F = (15, -15, 6, -6, 1, -1)
P = tuple(abs(17 - r * 6) for r in F)
D = prod(P)
fixed = (-1, 2, 3, 5, 7)  # -1 indexes the real place
basis = fixed + P
assert D == 1990016281 and len(set(P)) == 6
assert all(p > 7 and all(p % j for j in range(2, isqrt(p)+1)) for p in P)
assert all(D % p == 1 or pow(D, (p-1)//2, p) == 1 for p in (3,5,7))
assert D % 8 == 1
for a,b in combinations(F,2):
    c = abs(a-b)
    for p in fixed[1:]:
        while c % p == 0:
            c //= p
    assert c == 1

# Cleared section identities have degree <= 6, hence seven inputs suffice.
for t in range(7):
    f = prod(t-a for a in F)
    assert prod(-8100 - e*t*t for e in E) == 8100**2 * f
    assert prod(-900*(t-3)**2 - e*(t+9)**2 for e in E) == 64800**2 * f
    assert -900*(t-3)**2+36*(t+9)**2 == -864*(t-1)*(t-6)
    assert -900*(t-3)**2+225*(t+9)**2 == -675*(t+1)*(t-15)
    assert -900*(t-3)**2+8100*(t+9)**2 == 7200*(t+6)*(t+15)

def squareclass(x, p):
    assert x
    if p == -1:
        return int(x < 0)
    parity = 0
    while x % p == 0:
        parity ^= 1
        x //= p
    if p == 2:
        return parity + {1:0, 7:2, 5:4, 3:6}[x % 8]
    return parity + 2*int(pow(x, (p-1)//2, p) != 1)

def width(p):
    return 1 if p == -1 else (3 if p == 2 else 2)

def pack(a,b,p):
    return a | (b << width(p))

def basis_rows(vectors):
    pivots = {}
    for x in vectors:
        for i in sorted(pivots, reverse=True):
            if (x >> i) & 1:
                x ^= pivots[i]
        if x:
            pivots[x.bit_length()-1] = x
    return pivots

def local_basis(p, flip):
    # The fixed places see D as a square. Use the untwisted coordinates.
    if p in fixed:
        xs = {-1:[-225], 2:[-36,-225,3], 3:[-36,9],
              5:[-225,-2], 7:[-36,-225]}[p]
        out = []
        for x in xs:
            dif = [x-e for e in E]
            if 0 in dif:
                dif[dif.index(0)] = prod(a for a in dif if a)
            a,b,c = [squareclass(z,p) for z in dif]
            assert a ^ b ^ c == 0
            out.append(pack(a,b,p))
    else:
        # At this prime the other five symbols flip, hence so does the
        # unit bit of D. Take the torsion generators at the first two roots.
        ds = squareclass(D,p) ^ (2*flip)
        out = []
        for i in (0,1):
            z = [ds ^ squareclass(E[i]-e,p) for e in E if e != E[i]]
            z.insert(i,z[0]^z[1])
            out.append(pack(z[0],z[1],p))
    assert len(basis_rows(out)) == width(p)
    return out

def equations(p, flip):
    # Pull every annihilating linear functional back to global squareclasses.
    k = width(p)
    vec = local_basis(p,flip)
    cols = [squareclass(a,p) ^ (2 if flip and p in P and a in P and a!=p else 0)
            for a in basis]
    cols += [x << k for x in cols]
    def dot(u,v):
        return bin(u & v).count("1") % 2
    annihilator = basis_rows(z for z in range(1 << (2*k))
                             if all(dot(z,v)==0 for v in vec))
    assert len(annihilator) == k
    return [sum(dot(z,v) << i for i,v in enumerate(cols))
            for z in annihilator.values()]

def solve(flip):
    eq = []
    ranks = []
    for p in basis:
        eq.extend(equations(p,flip))
        ranks.append(len(basis_rows(eq)))
    assert len(eq) == 22 and ranks[-1] == 17
    # Constant torsion valuation columns, then the two visible sections.
    z = [0]*6
    o = [1]*6
    def val(a,b):
        return sum(v << j for j,v in enumerate(a+b))
    def pattern(roots1,roots2):
        return val([int(x not in roots1) for x in F],
                   [int(x not in roots2) for x in F])
    known = [val(o,z), val(z,o), pattern([15,-15],[6,-6]),
             pattern([1,6],[-1,15])]
    assert len(basis_rows(known)) == 4
    # Use the same 17 x 17 minor for each matrix. Index from zero.
    rows = eq[:16] + [eq[17]]
    cols = [3,4] + list(range(7,22))
    mask = sum(1 << i for i in cols)
    assert len(basis_rows(r & mask for r in rows)) == 17
    # The fifth class is (6 p1 p6, 15 p1 p3).
    def encode(gens):
        return sum(1 << basis.index(g) for g in gens)
    a = encode([2,3,P[0],P[5]])
    b = encode([3,5,P[0],P[2]])
    assert all(bin(r & (a | b << 11)).count("1") % 2 == 0 for r in eq)
    fifth = (a >> 5) | ((b >> 5) << 6)
    assert (a >> 5, b >> 5) == (33,5)
    assert len(basis_rows(known + [fifth])) == 5
    print("Nonsingular minor and fifth class verified")
    print("flip =",flip," ranks by place =",ranks," Selmer dimension =",22-ranks[-1])
    print("Rows in hex:", " ".join(f"{r:06x}" for r in eq))

if __name__ == "__main__":
    print("Primes:", P, "product:",D)
    solve(0)
    solve(1)
