"""Independent finite checks of the plane-weight extension. Python 3.10+, standard library."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def projective(p, n):
    """Represent each nonzero vector up to scale once."""
    for i in range(n):
        for tail in product(range(p), repeat=n-i-1):
            yield (0,) * i + (1,) + tail


def normalize(p, point):
    lead = next((x for x in point if x), 0)
    if not lead:
        return None
    a = pow(lead, -1, p)
    return tuple(a*x % p for x in point)


def subspaces(p, n, k):
    """All k-dimensional subspaces, as row-reduced matrices."""
    for pivots in combinations(range(n), k):
        template = [[int(i == q) for i in range(n)] for q in pivots]
        free = [(r, c) for r, q in enumerate(pivots) for c in range(q+1, n)
                if c not in pivots]
        for vals in product(range(p), repeat=len(free)):
            for (r, c), val in zip(free, vals):
                template[r][c] = val
            yield tuple(tuple(row) for row in template)


def matrix(p, n, coefficients):
    rows = [[0]*n for _ in range(n)]
    for (i, j), x in zip(combinations(range(n), 2), coefficients, strict=True):
        rows[i][j], rows[j][i] = x % p, -x % p
    return rows


def apply(p, mat, h):
    return tuple(sum(x*y for x, y in zip(row, h)) % p for row in mat)


def combine(p, coeff, vectors):
    return tuple(sum(x*y for x, y in zip(coeff, col)) % p for col in zip(*vectors))


def rank(p, vecs):
    basis = {}
    for v in vecs:
        row = list(v)
        for i in sorted(basis):
            if row[i]:
                row = [(a-row[i]*b) % p for a, b in zip(row, basis[i])]
        if any(row):
            pivot = next(i for i, a in enumerate(row) if a)
            basis[pivot] = normalize(p, row)
    return len(basis)


def projected_directions(p, points, form):
    """Partition the points outside the radical of a rank-two form into fibers."""
    if rank(p, form) != 2:
        return None
    lines = {}
    for i, h in enumerate(points):
        line = normalize(p, apply(p, form, h))
        if line is not None:
            lines.setdefault(line, []).append(i)
    assert len(lines) == p+1
    assert all(len(v) == p**(len(form)-2) for v in lines.values())
    return tuple(lines.values())


def star_spaces(p, n):
    """Each star is precisely the space of forms a∧x for one fixed projective a."""
    for a in projective(p, n):
        basis = [tuple(a[i]*int(j == r) - a[j]*int(i == r) for i, j in combinations(range(n), 2))
                 for r in range(n)]
        yield frozenset(normalize(p, combine(p, x, basis)) for x in projective(p, n)) - {None}


def exhaustive_order_seven():
    """Try every 3-plane of alternating forms on F3^4, without quotienting by GL4."""
    p, n = 3, 4
    points = list(projective(p, n))
    coeffs = list(projective(p, 3))
    stars = set(star_spaces(p, n))
    radicals, groups = {}, {}
    for form in projective(p, 6):
        m = matrix(p, n, form)
        radicals[form] = [i for i, h in enumerate(points) if not any(apply(p, m, h))]
        groups[form] = projected_directions(p, points, m)
    total = failures = projections = failing_projections = 0
    for rows in subspaces(p, 6, 3):
        forms = frozenset(normalize(p, combine(p, c, rows)) for c in coeffs)
        assert len(forms) == len(coeffs)
        # For three independent forms the annihilator has size p^(3-r(h)).
        # Count its projective points by the incidences where h is radical.
        wt = [1]*len(points)
        for form in forms:
            for i in radicals[form]:
                wt[i] += p-1
        if total % 853 == 0:   # recompute the weights directly on a deterministic subsample
            mats = [matrix(p, n, row) for row in rows]
            assert wt == [p**(3-rank(p, [apply(p, M, h) for M in mats])) for h in points]
        fails = False
        for form in forms:
            if groups[form] is None:
                continue
            projections += 1
            masses = [sum(wt[i] for i in fiber) for fiber in groups[form]]
            if 2*max(masses) > sum(masses):
                fails = True
                failing_projections += 1
                assert Fraction(max(masses), sum(masses)-max(masses)) == p
        assert fails == (forms in stars)
        failures += int(fails)
        total += 1
    assert total == 33880 and failures == len(stars) == 40
    print(f"p=3, d=4, e=3: {total} form spaces, {failures} fail, exactly the stars.")
    print(f"{projections} rank-two projections, {failing_projections} failures.")


def explicit_family(p, m):
    # Coordinates h,z,s,t,x_1,y_1,...,x_m,y_m
    n = 4 + 2*m
    coords = list(combinations(range(n), 2))
    forms = [[0] * len(coords) for _ in range(3)]
    for k, i, j in [(0, 0, 1), (1, 1, 2), (2, 1, 3)] + [
            (1, 4+2*i, 5+2*i) for i in range(m)]:
        forms[k][coords.index((i, j))] = 1
    mats = [matrix(p, n, form) for form in forms]
    points = list(projective(p, n))
    weights = [p**(3-rank(p, [apply(p, M, h) for M in mats])) for h in points]
    ratios = Counter()
    for tau in projective(p, 3):
        groups = projected_directions(p, points, matrix(p, n, combine(p, tau, forms)))
        if groups is None:
            assert tau[1] and rank(p, matrix(p, n, combine(p, tau, forms))) == 2*m+2
            continue
        assert not tau[1]
        masses = [sum(weights[i] for i in fiber) for fiber in groups]
        x, y = max(masses), sum(masses)-max(masses)
        ratios[Fraction(x, y)] += 1
        assert Fraction(x-y, y) == Fraction(p-1, p**(2*m))
        # Multiply the exact excess by the positive factor p^3(p²-1).
        a, b = p*p*(p*p+1) + 2*(p-1), (p-1)*(p*p-1)
        assert ((p-1)*a*(x-y) < 2*b*y) == (m >= 2)
        assert (a*(x-y) > b*y) == (m == 1)  # positive excess for J = K_L
    assert sum(ratios.values()) == p+1
    print(f"p={p}, symplectic part of rank {2*m}, |G|=p^{n+3}: "
          f"all {p+1} plane weights have ratio {next(iter(ratios))}. "
          + ("Positive excess at J=K_L." if m == 1 else "Relaxed test passes."))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O so all checks execute.")
    exhaustive_order_seven()
    for p, m in [(3, 1), (3, 2), (3, 3), (5, 1), (5, 2)]:
        explicit_family(p, m)
