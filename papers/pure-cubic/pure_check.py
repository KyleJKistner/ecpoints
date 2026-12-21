"""Finite checks for the pure cubic calculation. Run with Python 3.10+.

Only the standard library is needed. The matrix checks concern formal
finite spaces. The field count uses the stated discriminant formula.
These checks prove no Galois realization, Selmer law or limiting density.
"""
from collections import Counter
from itertools import product
from math import isqrt


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def det(g):
    a, b, c, d = g
    return (a*d - b*c) % 3


def mul(g, h):
    a, b, c, d = g
    e, f, k, l = h
    return ((a*e + b*k) % 3, (a*f + b*l) % 3,
            (c*e + d*k) % 3, (c*f + d*l) % 3)


def inv(g):
    a, b, c, d = g
    # Every nonzero scalar over F_3 is its own inverse.
    return tuple(det(g)*x % 3 for x in (d, -b, -c, a))


def width(g):
    a, b, c, d = g
    fixed = sum((a*x + b*y - x) % 3 == (c*x + d*y - y) % 3 == 0
                for x, y in product(range(3), repeat=2))
    return {1: 0, 3: 1, 9: 2}[fixed]


def check_gl2():
    group = {g for g in product(range(3), repeat=4) if det(g)}
    check(len(group) == 48, "GL2 order")
    counts = Counter()
    orbits = Counter()
    unseen = group.copy()
    while unseen:
        g = min(unseen)
        orbit = {mul(mul(h, g), inv(h)) for h in group}
        check(g in orbit and orbit <= unseen, "conjugacy partition")
        unseen -= orbit
        cell = (det(g), width(g))
        orbits[cell] += 1
        for h in orbit:
            check((det(h), width(h)) == cell, "inconsistent class")
            twist = tuple((det(h)*x) % 3 for x in h)
            check(width(h) == width(twist), f"twist failed for {h}")
            counts[cell] += 1
    print("GL2(F3) by width w = 0, 1, 2")
    for d, name, expected, classes in (
            (1, "split", (15, 8, 1), (3, 1, 1)),
            (2, "inert", (12, 12, 0), (2, 1, 0))):
        sizes = tuple(counts[d, w] for w in range(3))
        numbers = tuple(orbits[d, w] for w in range(3))
        check((sizes, numbers) == (expected, classes), name)
        print(f"  {name}  elements {sizes}  conjugacy classes {numbers}")


def rank_mod3(rows):
    """Incremental Gaussian elimination with one row per pivot."""
    pivots = {}
    for row in rows:
        for i, a in enumerate(row):
            if not a:
                continue
            if i not in pivots:
                pivots[i] = [(a*x) % 3 for x in row]
                break
            for k in range(i, len(row)):
                row[k] = (row[k] - a*pivots[i][k]) % 3
    return len(pivots)


J = (1, 1, -1, -1)


def star_sign(mask):
    # A mask encodes the squarefree monomial with the indicated variables.
    return (-1)**mask.bit_count()


def top_rows(j):
    """Top coefficients of Pi(H) on all pairs of F_3-basis vectors.

    An input X has four entries X_i in R^2. A basis vector has one
    monomial in one coordinate of one entry. Bilinearity over F_3
    suffices for testing the whole span.
    """
    top = (1 << (j-1)) - 1
    basis = list(product(range(4), range(2), range(top + 1)))
    for (i, a, u), (s, b, v) in product(basis, repeat=2):
        # Repeated variables vanish. Lower monomials cannot reach the top.
        if u & v or (u | v) != top:
            continue
        # [X_i,Y_s] = x_1 y_2^* - x_2 y_1^*.
        c = (b-a)*star_sign(v)
        eps = star_sign(u | v)
        h = [[0]*4 for _ in range(4)]
        h[i][s] -= c
        h[s][i] -= eps*c
        p = [[(h[r][k] - J[r]*eps*h[r][k]*J[k]) % 3
              for k in range(4)] for r in range(4)]
        for r, k in product(range(4), repeat=2):
            check((p[r][k] - eps*p[k][r]) % 3 == 0, "adjoint symmetry")
            check((1 + eps*J[r]*J[k])*p[r][k] % 3 == 0, "sign blocks")
        yield [x for row in p for x in row]


def check_spans():
    print("Projected commutator spans for sign multiplicities (2, 2)")
    for j in range(1, 6):
        rank = rank_mod3(top_rows(j))
        # Symmetric cross-block for odd j, two alternating blocks for even j.
        check(rank == (4 if j % 2 else 2), f"rank at level {j}")
        print(f"  j = {j}  dimension {rank}")


def field_counts(bound):
    """Count unordered coprime squarefree pairs a > b >= 1, m = a*b^2."""
    limit = isqrt(bound // 3)
    squarefree = bytearray([1])*(limit + 1)
    for q in range(2, isqrt(limit) + 1):
        squarefree[q*q::q*q] = bytes(limit // (q*q))
    total = divisible = 0
    for b in range(1, isqrt(limit) + 1):
        if not squarefree[b]:
            continue
        for a in range(b+1, limit // b + 1):
            n = a*b
            if not squarefree[n]:  # Also enforces coprimality.
                continue
            factor = 3 if a % 9 in (b % 9, (-b) % 9) else 27
            if factor*n*n <= bound:
                total += 1
                divisible += (n % 11 == 0)
    return divisible, total


def check_counts():
    check(field_counts(107) == (0, 0), "below first discriminant")
    check(field_counts(108) == (0, 1), "first discriminant")
    print(f"11 divides m, by absolute discriminant. Reference 2/13 = {2/13:.8f}")
    # Regression values cross-checked by counting prime assignments for each
    # squarefree n. When 3 does not divide n, exactly
    # 2^(omega(n)-k) (2^k + 2*(-1)^k)/3 ordered assignments have a = +/- b
    # modulo 9, where k counts prime divisors outside {+/-1} modulo 9.
    reference = {6: (42, 337), 8: (528, 4273),
                 10: (6748, 51829), 12: (81327, 607111)}
    for exponent, expected in reference.items():
        hits, total = field_counts(10**exponent)
        check((hits, total) == expected, f"field count at 10^{exponent}")
        print(f"  10^{exponent:<2}  {hits}/{total} = {hits/total:.8f}")
    print("Finite counts only. No convergence test is imposed.")


if __name__ == "__main__":
    check_gl2()
    check_spans()
    check_counts()
