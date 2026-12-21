"""Finite checks of two identities in Sections 2-3. Run with assertions enabled.

This tests local cochain algebra and a linear map on matrices. It does not
compute any global Galois cohomology or check a comparison quasi-isomorphism.
"""
from itertools import product


def local_sign():
    # Finite unramified quotient C6 acts by +/-I. A further C3 models
    # tame inertia. Here mu_3 is constant. Coordinates are sign, Frob, inertia.
    group = list(product((1, -1), range(3), range(3)))
    frob, inertia = (-1, 1, 0), (1, 0, 1)
    u = [(1, 0), (0, 1)]
    z = ((1, 2), (2, 1))  # unramified correction, including nonzero diagonal

    def compose(g, t):
        return g[0] * t[0], (g[1] + t[1]) % 3, (g[2] + t[2]) % 3

    def scale(c, v):
        return c * v[0] % 3, c * v[1] % 3

    def weil(v, w):
        return (v[0] * w[1] - v[1] * w[0]) % 3

    def x(i, g):
        return scale(g[0] - 1, u[i])

    def b(i, h, g):
        return (weil(u[i], x(h, g)) + z[i][h] * g[1]) % 3

    def local_remainder(i, h, g, t):
        # Constant lift of u_i. In the inverse twist the coefficient
        # of eps in g.u_i - u_i is -chi(g)g.u_i. The fibre negates it.
        homotopy = scale(g[2] * g[0], u[i])
        cup = weil(homotopy, scale(g[0], x(h, t)))
        return (cup - g[2] * b(i, h, t)) % 3

    for i, h in product(range(2), repeat=2):
        for g, t in product(group, repeat=2):
            db = b(i, h, t) - b(i, h, compose(g, t)) + b(i, h, g)
            assert db % 3 == weil(x(i, g), scale(g[0], x(h, t)))
            assert local_remainder(i, h, g, t) == -g[2] * t[1] * z[i][h] % 3
        # Evaluate on [inertia|Frob] - [Frob|inertia], a bar 2-cycle.
        value = (local_remainder(i, h, inertia, frob)
                 - local_remainder(i, h, frob, inertia))
        assert value % 3 == -z[i][h] % 3
    print("Local sign and cup identity passed on 324 ordered group pairs for each of 4 entries.")


def paired_error():
    # B=(Z/27)[x,y]/(x,y)^2, involution -1 on x,y. D = 0 + 3J + 9J.
    # Since D has scalar entries, test the three additive coordinates
    # independently. Conjugation acts on a coordinate by s = 1,-1,-1.
    p, modulus, precision = 3, 27, [3, 1, 1, 2, 2]
    coords = range(len(precision))
    pairs = [(1, 2), (3, 4)]
    indices = list(product(coords, repeat=2))

    def zero():
        return [[0 for _ in coords] for _ in coords]

    d = zero()
    for i, j in pairs:
        d[i][j], d[j][i] = p**precision[i], -p**precision[i]

    tested = 0
    for s in (1, -1, -1):
        for i, h in indices:
            if i > h or (i == h and s == -1):
                continue
            m = min(precision[i], precision[h])
            if m == 3:
                continue
            # One additive generator for this coordinate of the permitted error.
            error, y, c = zero(), zero(), zero()
            error[i][h] = p**m
            error[h][i] = s * p**m % modulus
            if i == h:
                y[i][i] = error[i][i] * pow(2, -1, modulus) % modulus
            else:
                r, k = (i, h) if precision[i] <= precision[h] else (h, i)
                y[r][k] = error[r][k]
            for r, k in indices:
                assert y[r][k] % (p**precision[r]) == 0
            for r, t in pairs:
                for k in coords:
                    c[t][k] = y[r][k] // d[r][t]
                    c[r][k] = y[t][k] // d[t][r]
            for r, k in indices:
                # Compute DC - C^dagger D directly, independently of Y.
                lhs = sum(d[r][a]*c[a][k] - s*c[a][r]*d[a][k] for a in coords)
                assert lhs % modulus == error[r][k]
            tested += 1
    assert tested == 34
    print("Paired correction passed on all 34 additive generators at precisions 1, 2, 3.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run the checks.")
    local_sign()
    paired_error()
