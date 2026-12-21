"""Audit of Local_Signs, Sections 3–5, from the Q2 table in Cowland
Kellock–Dokchitser, https://arxiv.org/pdf/2303.07883#page=26, Appendix A.

d,b,a are the normalized valuations of Delta,c6,c4, in that order.
x,y,z are the odd units of c4,c6,Delta. A tuple of residues satisfying
the necessary relation need not arise from a particular Weierstrass model.
No arithmetic root number theorem or field count is proved by these checks.
Uses only the Python standard library. Run with python3 -B test_dyadic.py -v
"""
from collections import Counter
from itertools import product
from unittest import TestCase, main

U = (1, 5, -1, -5)


def sign(positive):
    return 1 if positive else -1


def h(u):
    return sign(u % 4 == 1)


def root(d, b, a, x, y, z):
    """Encode all potentially good rows, independently of draft Lemma 3.1."""
    if b == a == 0 and d == 0:
        return -h(y)
    if d == 0:
        if b == 3 and a == 3:
            return sign(y % 8 in ((1, 7) if x % 4 == 1 else (1, 3)))
        if b == 3 and a >= 4:
            return h(y)
        if b >= 4 and a == 2:
            if x % 4 == 3:
                return sign(b == 4)
            if b == 4:
                return sign((x + 4*y) % 16 in (9, 13))
            return sign(b >= 6) * sign((x + (1 << (b-2))*y) % 16 in (5, 9))
    if b == 3 and a == 2:
        if d == 1:
            return sign((x + 4*y) % 16 == 3 or x % 16 == 11)
        if d == 2:
            return h(z*y)
        if d == 3:
            return -h(z)
        if d >= 4:
            return -h(y)
    if d == 2 and b == 4:
        if a == 3:
            return sign((x + y) % 8 in (0, 6))
        if a >= 4:
            return h(y)
    if d == 3 and a == 3:
        if b == 5:
            return sign((2*y + x) % 8 in (1, 3))
        if b >= 6:
            return sign(x % 8 in (5, 7))
    if d == 4 and b == 5:
        if a == 4:
            return sign(x % 4 == 1 and (y % 4 == 1 or x*y % 8 == 3))
        if a >= 5:
            return sign(a == 5 and (y % 4 == 3 or y % 8 == 5))
    if d == 6:
        if b == 6 and a == 5:
            return -h(x)
        if b == 6 and a >= 6:
            return h(y)
        if b >= 7 and a == 4:
            if x % 4 == 1:
                return sign(b == 7)
            return sign((x - (1 << (b-5))*y) % 16 in (7, 11))
    if (d, b, a) == (7, 6, 4):
        return sign(y % 8 in (5, (5*x) % 8))
    if (d, b, a) == (8, 6, 4):
        t = x + 2*y
        assert t % 16 in (3, 7, 11, 15)
        return sign(t % 16 == 3 or t % 32 == 23)
    if d == 8 and b == 7:
        if a == 5:
            return sign((2*x + y) % 8 == 7 or y % 8 == 3)
        if a >= 6:
            return sign(a == 6 and (y % 4 == 3 or (2*x + y) % 8 == 3))
    if (d, b, a) == (9, 6, 4):
        return sign((x + 2*y) % 32 == 11 or y % 8 == 7)
    if d == 9 and a == 5:
        if b == 8:
            return sign((2*y + x) % 8 in (1, 7))
        if b >= 9:
            return sign(x % 8 in (1, 3))
    if (d, b, a) == (10, 6, 4):
        return sign(y % 4 == 1 or (x - 2*y) % 64 in (3, 19))
    if d == 10 and b == 8:
        if a == 6:
            return -h(x*y)
        if a >= 7:
            return h(y)
    if (d, b, a) == (11, 6, 4):
        return sign(y % 4 == 1 or y % 8 == 3)
    raise AssertionError(("uncovered potentially good row", d, b, a))


def candidate_triples():
    """Potentially good gives d <= 3a. Normalization implies d <= 11.
    For a>=7, b>=9, respectively, the corresponding terms of (2) vanish
    mod 2^18, and both initial and twisted KD branches are constant in
    that tail. The caps include zero c4 or zero c6. For triples with equal
    3a=2b, the test is exact iff the cancellation uses at most five bits.
    """
    for d, b, a in product(range(12), range(10), range(8)):
        if d > 3*a:
            continue
        if 3*a == 2*b:
            if not (3*a + 1 <= 6 + d <= 3*a + 5):
                # Two boundary triples require six bits of cancellation. Their
                # sign -h(y) is unchanged by 5, so handle that case apart.
                if (d, b, a) not in ((0, 0, 0), (6, 3, 2)):
                    assert not (3*a < 6 + d and d <= 3*a), (d, b, a)
                continue
        elif min(3*a, 2*b) != 6 + d:
            continue
        yield d, b, a


def rows(bits=6):
    for d, b, a in candidate_triples():
        for x, y in product(range(1, 1 << bits, 2), repeat=2):
            num = (x**3 << (3*a)) - (y*y << (2*b))
            if num % (1 << (7+d)) != (1 << (6+d)):
                continue
            z = (num >> (6 + d)) * pow(27, -1, 4) % 4
            yield d, b, a, x, y, z


def twists(row):
    d, b, a, x, y, z = row
    shift = 1 if d < 6 else -1
    D, B, A = d + 6*shift, b + 3*shift, a + 2*shift
    odd = [root(d, b, a, x*u**2, y*u**3, z*u**6) for u in U]
    even = [root(D, B, A, x*u**2, y*u**3, z*u**6) for u in U]
    return odd, even


def manuscript_row(d, b, a):
    if d == 0 and b >= 6 and a == 2:
        b = 6
    if d == 6 and b >= 9 and a == 4:
        b = 9
    return d, b, a


FIRST = {(0, 3, 3), (0, 4, 2), (0, 5, 2), (0, 6, 2), (1, 3, 2),
         (2, 4, 3), (6, 7, 4), (6, 8, 4), (6, 9, 4), (7, 6, 4),
         (8, 7, 5), (9, 6, 4)}
LAST = {(4, 5, 4), (4, 5, 5), (8, 6, 4), (8, 7, 6), (10, 6, 4), (11, 6, 4)}


class Dyadic(TestCase):
    def test_every_triple(self):
        count = Counter()
        for row in rows():
            d, b, a, x, y, z = row
            t = manuscript_row(d, b, a)
            odd, even = twists(row)
            if odd[0] == odd[1]:
                continue
            if t == (0, 6, 2) and b > 6:
                self.assertEqual((odd, even), twists((d, 6, a, x, y, z)))
                continue
            count[t] += 1
            R = odd[2:]
            S = [h(u)*s for u, s in zip(U, even)]
            self.assertEqual(-2*sum(R) + sum(S), 0, (row, R, S))
            if t in FIRST:
                self.assertTrue(sum(R) == sum(S) == 0, (row, R, S))
            else:
                self.assertIn(t, LAST)
                self.assertEqual(len(set(R + S)), 1, (row, R, S))
        self.assertEqual(set(count), FIRST | LAST)
        print("Active rows in (d,b,a) order")
        for triple, n in sorted(count.items()):
            print(*triple, n)
        print("Total", sum(count.values()))
        self.assertEqual(sum(count.values()), 8688)

    def test_six_bit_edge(self):
        # d=b=a=0 and d=6,b=3,a=2 can require six bits.
        for x, y in product(range(1, 128, 2), repeat=2):
            for d, b, a in [(0, 0, 0), (6, 3, 2)]:
                for z in (1, 3):
                    self.assertEqual(root(d, b, a, x, y, z),
                                     root(d, b, a, 25*x, 125*y, 5**6*z))


if __name__ == "__main__":
    main()
