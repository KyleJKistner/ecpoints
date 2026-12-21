"""Finite tame cochain checks for the proposed nonsplit refinement.

At precision j+s <= e identify O/pi^(j+s) with F_p[t]/t^(j+s).
Model untwisted Frobenius by a Jordan block or identity, inertia by identity.
Scalar factors are powers of 1+t. Columns in cochain spaces are concatenated
coefficient vectors. No elliptic arithmetic, global duality or sampling here.
Run with assertions enabled and Python 3.9 or newer, no external packages.
"""
from collections import Counter
from math import comb


def combination(cols, coeffs, p):
    v = [0] * len(cols[0])
    for c, w in zip(coeffs, cols):
        if c:
            for i, x in enumerate(w):
                v[i] = (v[i] + c*x) % p
    return v


def decompose(cols, p):
    """Return column rank and basis of linear dependencies, with elimination."""
    pivots, kernel = {}, []
    for i, col in enumerate(cols):
        v = list(col)
        c = [int(i == j) for j in range(len(cols))]
        for k in range(len(v)):
            if not v[k]:
                continue
            if k not in pivots:
                z = pow(v[k], -1, p)
                pivots[k] = ([x*z % p for x in v], [x*z % p for x in c])
                break
            w, d = pivots[k]
            z = v[k]
            v = [(a-z*b) % p for a, b in zip(v, w)]
            c = [(a-z*b) % p for a, b in zip(c, d)]
        else:
            kernel.append(c)
    return len(pivots), kernel


def check(p, a, k, u, f, width, j):
    e, s = (p-1)*p**(a-1), p**(a-k)
    assert j+s <= e and u % p
    # Coordinates of (1+t)^f-1 and (1+t)^(s*u)-1, low powers first.
    A = [(comb(f, i) - (i == 0)) % p for i in range(j+s)]
    B = [(comb(s*u, i) - (i == 0)) % p for i in range(j+s)]
    b = min([i for i, z in enumerate(A[:s]) if z] + [s])
    effective = b == s
    assert B[s] and not any(B[:s])
    C = [int(i == 0) + z for i, z in enumerate(A)] if width == 1 else [0]*(j+s)

    def shift(v, r, n):
        return [v[i-r] if i >= r else 0 for i in range(n)]

    def dg(i, n):
        """Two-coordinate principal cocycle in coordinates (F1,F2,tau1,tau2)."""
        Z = [0] * n
        if i < n:
            return shift(A, i, n) + Z + shift(B, i, n) + Z
        h = i-n
        return shift(C, h, n)+shift(A, h, n)+Z+shift(B, h, n)

    def inj(v):
        return v[:j]+[0]*j+v[j:]+[0]*j

    def proj(v):
        return v[j:2*j]+v[3*j:]

    def rank(V):
        return decompose(V, p)[0]

    def sub(V, W):
        return rank(V+W) == rank(W)

    # Build actual W_j directly from all invariants modulo t^s, then divide.
    n = j+s
    lifts = [dg(i, n) for i in list(range(s)) + list(range(n, n+s))]
    cuts = [[x for h in range(4) for x in z[h*n:h*n+s]] for z in lifts]
    fixed = decompose(cuts, p)[1]
    W = []
    for z in fixed:
        v = combination(lifts, z, p)
        W.append([x for h in range(4) for x in v[h*n+s:(h+1)*n]])
    # Principal cocycles, scalar connecting space, and scalar cocycle equation.
    PV = [dg(i, j) for i in range(2*j)]
    PL = [shift(A, i, j)+shift(B, i, j) for i in range(j)]
    scalar = [shift(A[b:], i, j)+shift(B[b:], i, j) for i in range(b)]
    tame = [shift([(-x) % p for x in B], i, j) for i in range(j)]
    tame += [shift(A, i, j) for i in range(j)]
    ZL = decompose(tame, p)[1]
    r = min(j, b)
    assert rank(ZL) - rank(PL) == 2*r
    assert rank(scalar+PL) - rank(PL) == r
    assert sub(scalar+PL, ZL)
    assert sub([inj(z) for z in scalar], W+PV)
    assert sub([proj(z) for z in W], scalar+PL)
    # Pullback to H1 of the residue line from the auxiliary quotient.
    residue = [[A[b], B[b]]]
    first = [[int(i == k*j+j-1) for i in range(2*j)] for k in range(2)]
    assert sub([combination(first, residue[0], p)], scalar+PL)
    assert rank(first+scalar+PL) - rank(scalar+PL) == 1
    if effective and width == 1:
        assert rank(W+PV) - rank(PV) == min(j, s)
        assert sub([inj(z) for z in ZL], W+PV)
        assert sub([proj(z) for z in W], PL)
        if s < j:
            assert sub([[z[0], z[j]] for z in ZL], residue)

    # In every case except effective width one, the L preimage modulo t
    # must land in the scalar graph (effective) or unramified line.
    if not (effective and width == 1):
        P = [inj(z) for z in ZL]
        ker = decompose(P+W+PV, p)[1]
        for v in ker:
            z = combination(ZL, v[:len(P)], p)
            assert sub([[z[0], z[j]]], residue)
    return 'effective' if effective else 'ineffective'


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    for p, a in ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2)):
        counts = Counter()
        for k in range(1, a+1):
            s = p**(a-k)
            # Check all Frobenius values. Test two choices of inertia unit.
            for u in (1, p**k-1):
                for f in range(p**a):
                    for width in (1, 2):
                        for j in range(1, (p-2)*p**(a-1)+1):
                            counts[check(p, a, k, u, f, width, j)] += 1
        print(p, a, dict(counts), sum(counts.values()), flush=True)
