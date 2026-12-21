#!/usr/bin/env python3
"""Exact modular-symbol experiment for y^2+y=x^3-x, p=7. Python 3.9+.

Run  python3 check_twists.py  (no third-party packages or data needed).

We use the primitive integral plus symbol on Gamma_0(37) with Fricke
eigenvalue +1. This fixes the scale independently of the twists tested.
The output V_sym uses that normalization. Its identification with V in
the text uses that the real period differs from the primitive modular
symbol period by a 7-unit. Indeed, for the optimal quotient the map on
integral homology is onto, and projection to the real part costs at most
a factor of two. The two cusps have equal image since Fricke acts by
+1 on the differential. The semistable Manin constant theorem gives
a unit and the number of real components is a power of two. Passage to
an isogenous curve introduces no factor of 7 here: the characteristic
polynomial at 2 is irreducible mod 7, so a primitive isogeny has degree
prime to 7. We do not compute periods or use floating point L-values.

For an even primitive character, the sum of chi^{-1}(a) times the
plus integrals from infinity to a/f equals tau(chi^{-1}) L(E,chi,1)
by the Gauss sum identity, taking the differential 2 pi i f_E(z) dz.
The sign of our primitive generator does not affect its valuation.

The rank-one prediction takes Sel_7(E/Q) to be spanned by the Kummer
class of (0,0). This script neither computes a Selmer group nor verifies
all hypotheses on sufficiently large primes in the paper. It tests a
finite sample of consequences, independently of the presentation matrix.
For a single critical prime, a nonzero localization kills the strict
Selmer group. By duality the relaxed group then still has dimension
one, so replacing its ordinary line by the transverse line gives zero.
A zero localization instead leaves the original class in that group.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, gcd, inf, isqrt, lcm, prod

N, P = 37, 7
POINT = (0, 0)
# Projective row (c:d) has index c/d, with N reserved for infinity.
INV = [0] + [pow(t, -1, N) for t in range(1, N)]


def index(c, d):
    if d % N:
        return c * INV[d % N] % N
    assert c % N
    return N


def path(a, b):
    """Indices for infinity -> a/b. The plus relation removes sign flips."""
    u, v = 1, 0
    while b:
        h, r = divmod(a, b)
        a, b = b, r
        u, v = v, (u + h*v) % N
        yield index(v, u)


def primitive_solution(equations):
    """Primitive integer generator of a rational line by elimination."""
    rows = {}
    for equation in equations:
        v = list(map(Fraction, equation))
        for j, row in sorted(rows.items()):
            t = v[j]
            if t:
                v = [x - t*y for x, y in zip(v, row)]
        if any(v):
            j = next(i for i, t in enumerate(v) if t)
            rows[j] = [t/v[j] for t in v]
    assert len(rows) == N
    w = [Fraction(1)] * (N+1)
    for j, row in sorted(rows.items(), reverse=True):
        w[j] = -sum(t*x for t, x in zip(row[j+1:], w[j+1:]))
    den = lcm(*(t.denominator for t in w))
    z = [int(t*den) for t in w]
    assert gcd(*z) == 1
    assert all(sum(x*y for x, y in zip(z, row)) == 0 for row in equations)
    return z


def manin_symbol():
    """An SL2(Z) matrix g represents {g(0),g(infinity)} by its bottom row."""
    equations = []

    def relation(lhs, rhs=()):
        row = [0] * (N+1)
        for i in lhs:
            row[i] += 1
        for i in rhs:
            row[i] -= 1
        equations.append(row)

    for i in range(N+1):
        c, d = (i, 1) if i < N else (1, 0)
        relation([i, index(d, -c)])                         # S
        relation([i, index(d, -c-d), index(-c-d, c)])       # U and U^2
        relation([i], [index(-c, d)])                       # plus
    for t in range(N):
        # Lift (t:1) by [[1,0],[t,1]]. W_37 carries {0,1/t} to
        # {infinity,-t/37}. The missing row (1:0) follows by S.
        relation([t], path(-t, N))
    m = primitive_solution(equations)
    assert m[0] == m[N] == 0

    def value(a, b):
        return sum(m[i] for i in path(a, b))

    for p in (2, 3, 5, 7):
        ap = p + 1 - point_count(p)
        for t in range(N):
            # T_p applied to {0,1/t}, including {0,infinity} at t=0.
            rhs = value(p, t) + sum(value(1+j*t, p*t) - value(j, p)
                                     for j in range(p))
            assert rhs == ap*m[t], (p, t, ap, rhs, m[t])
    return m


def point_count(q):
    count = [0] * q
    for y in range(q):
        count[y*(y+1) % q] += 1
    return 1 + sum(count[(x*x-1)*x % q] for x in range(q))


def add(A, B, q):
    if A is None:
        return B
    if B is None:
        return A
    x, y = A
    s, t = B
    if x == s:
        if (y+t+1) % q == 0:
            return None
        slope = (3*x*x-1)*pow(2*y+1, -1, q) % q
    else:
        slope = (t-y)*pow(s-x, -1, q) % q
    u = (slope*slope-x-s) % q
    return u, (slope*(x-u)-y-1) % q


def multiple(k, A, q):
    B = None
    while k:
        if k & 1:
            B = add(B, A, q)
        A = add(A, A, q)
        k //= 2
    return B


@lru_cache(None)
def reduction(q):
    """Return d_q and whether (0,0) is nonzero in E(F_q)/7."""
    assert q % P == 1
    n = point_count(q)
    assert multiple(n, POINT, q) is None
    if n % P:
        return 0, False
    if n % (P*P):
        return 1, multiple(n//P, POINT, q) is not None
    # When 49 | n, the group order alone need not determine the answer.
    roots = defaultdict(list)
    for y in range(q):
        roots[y*(y+1) % q].append(y)
    kernel, divisible = 1, False  # include the identity
    for x in range(q):
        for y in roots[(x*x-1)*x % q]:
            Q = multiple(P, (x, y), q)
            kernel += Q is None
            divisible |= Q == POINT
    assert kernel in (7, 49)
    return (1 if kernel == 7 else 2), not divisible


def conductors(limit):
    """All possible factorizations for exact order 7 or 49 up to limit."""
    prime = bytearray([1]) * (limit+1)
    for i in range(2, isqrt(limit)+1):
        if prime[i]:
            for k in range(i*i, limit+1, i):
                prime[k] = 0
    # A nontrivial wild part has conductor 7^2 or 7^3. Away from 7
    # only squarefree primes congruent to 1 modulo 7 are possible.
    fs = {1: ()}
    for b in (49, 343):
        if b <= limit:
            fs[b] = (b,)
    for q in range(8, limit+1, 7):
        if prime[q]:
            fs.update({f*q: bs+(q,) for f, bs in fs.items() if f*q <= limit})
    del fs[1]
    return fs


def local_orders(b):
    if b in (49, 343):
        return (b//7,)
    return (7, 49) if b % 49 == 1 else (7,)


def character_table(b):
    """Exponents of a character of maximal allowed order on (Z/b)^*."""
    h = max(local_orders(b))
    phi = b*6//7 if b in (49, 343) else b-1
    # Project onto the h-th roots in the cyclic group of units.
    for g in range(2, b):
        if gcd(g, b) == 1:
            z = pow(g, phi//h, b)
            if pow(z, h//7, b) != 1:
                break
    exponents = {pow(z, j, b): j for j in range(h)}
    assert len(exponents) == h
    return [exponents.get(pow(x, phi//h, b), -1) for x in range(b)]


def coefficients(bs, m):
    """Aggregate by local character values. All characters are even."""
    f = prod(bs)
    tables = [character_table(b) for b in bs]
    sums = defaultdict(int)
    # The first continued fraction step gives m[infinity]=0. For
    # speed use the precomputed table for all following adjacent pairs.
    table = [[m[index(c, d)] if c or d else None for d in range(N)]
             for c in range(N)]
    for a in range(1, (f+1)//2):
        if gcd(a, f) != 1:
            continue
        u, v, x, y, s = 0, 1, f, a, 0
        while y:
            h, r = divmod(x, y)
            x, y = y, r
            u, v = v, (u + h*v) % N
            s += table[v][u]
        if a <= 20:
            assert s == sum(m[i] for i in path(a, f))
            assert s == sum(m[i] for i in path(-a, f))
        if s:
            key = tuple(t[a % b] for t, b in zip(tables, bs))
            sums[key] += 2*s
    assert sum(sums.values()) == 0  # untwisted central value vanishes
    return sums, tuple(t[N % b] for t, b in zip(tables, bs))


def orbit_representatives(orders):
    h = max(orders)
    pivot = orders.index(h)
    # Normalize the first local component of full order to exponent 1.
    # Every Galois orbit has exactly one such choice.
    factors = [(1,) if i == pivot else tuple(a for a in range(r) if a % 7)
               for i, r in enumerate(orders)]
    for units in product(*factors):
        yield tuple(u*(h//r) for u, r in zip(units, orders))


def cyclotomic_remainder(poly):
    h = len(poly)
    e = h*6//7
    # Reduce modulo Phi_h(X) = sum_{j=0}^6 X^(jh/7).
    p = poly[:e]
    for i in range(e, h):
        for j in range(i-e, e, h//7):
            p[j] -= poly[i]
    return p


def valuation(poly):
    """Exact valuation including infinity, in the full cyclotomic DVR."""
    p = cyclotomic_remainder(poly)
    e = len(p)
    # Substitute X=1+pi. The e possible terms have distinct valuations
    # modulo e, so their minimum is exact, even above the first e digits.
    result = inf
    for i in range(e):
        c = sum(comb(j, i)*p[j] for j in range(i, e))
        if c:
            v = i
            while c % 7 == 0:
                c //= 7
                v += e
            result = min(result, v)
    return result


def twist_valuations(bs, m):
    sums, key_N = coefficients(bs, m)
    for orders in product(*(local_orders(b) for b in bs)):
        h = max(orders)
        for rep in orbit_representatives(orders):
            poly = [0]*h
            for key, a in sums.items():
                exp = sum(i*j for i, j in zip(key, rep))
                poly[-exp % h] += a  # chi^{-1}
            # Check the twist functional equation exactly. The real
            # coefficients and sign -1 give A = -chi(N) conjugate(A).
            t = sum(i*j for i, j in zip(key_N, rep))
            test = [poly[j] + poly[(t-j) % h] for j in range(h)]
            assert not any(cyclotomic_remainder(test))
            yield orders, rep, valuation(poly)


def check_sample(samples, m, verbose):
    by_order, strata = defaultdict(Counter), defaultdict(Counter)
    widths, zeros, records = {}, [], {}
    for f, bs in sorted(samples.items()):
        assert prod(bs) == f
        local = {b: reduction(b) for b in bs if b not in (49, 343)}
        D = sum(d for d, im in local.values())
        b0 = 1 + D - int(any(im for d, im in local.values()))
        critical = tuple(q for q, (d, im) in local.items() if d == 1)
        two = any(d == 2 for d, im in local.values())
        total = 0
        for orders, rep, v in twist_valuations(bs, m):
            h = max(orders)
            orbit_size = h*6//7
            total += orbit_size
            inertia = dict(zip(bs, orders))
            full = all(inertia[q] == h for q in critical)
            case = (f, bs, orders, rep, D, v)
            if verbose:
                print("f, factors, orders, exponents, D, V_sym =", case)
            if v == inf:
                zeros.append(case)
            else:
                assert v % 2 == 1 and v >= max(1, D, b0), case
            if not two:
                assert v != D or full, case
                if full:
                    # With fixed critical set and full inertia the truth
                    # of V=D must be independent of the remaining data.
                    assert widths.setdefault(critical, v == D) == (v == D), case
            if D == 1:
                im = local[critical[0]][1]
                assert (v == 1) == (full and im), case
                desc = "D=1, %s, P %s" % (
                    "full" if full else "partial",
                    "nonzero" if im else "zero")
            elif two:
                desc = "D=%d, some d_q=2" % D
            else:
                desc = "D=%d" % D
            by_order[h][v] += 1
            strata[h, desc][v] += 1
            records.setdefault((h, v), (f, bs, orders, rep))
        # Independent count before passage to Galois orbits.
        expected = prod(sum(r*6//7 for r in local_orders(b)) for b in bs)
        assert total == expected, (f, total, expected)

    def histogram(row):
        return "  ".join("%s=%d" % (v, row[v]) for v in sorted(row))

    kinds = Counter()
    for f, bs in samples.items():
        if f % 7 == 0:
            kinds["wild only" if len(bs) == 1 else "mixed"] += 1
        else:
            kinds["prime" if len(bs) == 1 else "tame composite"] += 1
    print("Conductors", len(samples), dict(sorted(kinds.items())))
    print("Histograms by V_sym in Galois orbits (inf denotes exact zero)")
    for h, row in sorted(by_order.items()):
        n = sum(row.values())
        print("Order %d, %d orbits, %d characters" % (h, n, n*h*6//7))
        print("  %-29s %s" % ("all", histogram(row)))
        for (k, desc), subrow in sorted(strata.items()):
            if h == k:
                print("  %-29s %s" % (desc, histogram(subrow)))
    print("Examples as (order, V_sym) -> (conductor, factors, local orders, exponents)")
    for key, witness in sorted(records.items()):
        print(" ", key, "->", witness)
    if len(zeros) > 1:
        print("All zero orbits as (f, factors, orders, exponents, D, V_sym)")
        for case in zeros:
            print(" ", case)
    print("All tests passed, including the functional equation for every orbit.")


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--limit", type=int, default=30000,
                        help="inclusive conductor bound, default 30000")
    parser.add_argument("--list", action="store_true", help="print every orbit")
    parser.add_argument("--no-extra", action="store_true",
                        help="omit the separate selected conductors")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("use a positive bound")
    m = manin_symbol()
    print("E = 37a1, y^2+y=x^3-x, p=7, #E(F_7) =", point_count(7))
    print("Primitive plus Manin symbol (0:1),...,(36:1),(1:0)")
    print(m)
    print("Fricke +1 and Hecke eigenvalues verified at 2, 3, 5, 7.")
    print("V_sym uses primitive integral normalization. See script for period assumptions.")
    print("Assume Sel_7(E/Q) is spanned by P=(0,0). P zero means P in 7E(F_q).")
    print("This finite experiment does not verify all global hypotheses or prove BSD.")
    print()
    print("All primitive characters of order 7 or 49 through conductor", args.limit)
    check_sample(conductors(args.limit), m, args.list)
    if not args.no_extra:
        extras = [(45767,), (29, 2647), (29, 8429), (343, 2647),
                  (343, 8429), (343, 43, 71), (43, 71, 701)]
        print()
        print("Separate selected examples (may overlap a custom bound)")
        print("Factors", extras)
        check_sample({prod(bs): bs for bs in extras}, m, args.list)


if __name__ == "__main__":
    main()
