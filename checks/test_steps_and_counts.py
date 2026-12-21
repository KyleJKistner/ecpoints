"""Finite checks for the proposed stable-step and solvable-count extensions.

No class fields, cohomology groups, analytic estimates or asymptotics are
inferred from enumeration. Run with python3 -B -m unittest discover -s PATH.
"""
from collections import Counter
from fractions import Fraction
from itertools import product, combinations
from math import gcd, lcm
import unittest


def order(a, m):
    x = a % m
    e = 1
    while x != 1:
        e += 1
        x = x*a % m
    return e


def mod_rank(rows):
    pivots = {}
    for x in rows:
        while x:
            pivot = x.bit_length()-1
            if pivot in pivots:
                x ^= pivots[pivot]
            else:
                pivots[pivot] = x
                break
    return len(pivots)


def perm_type(S, f):
    seen = set()
    answer = []
    for x in S:
        if x not in seen:
            n = 0
            while x not in seen:
                seen.add(x)
                n += 1
                x = f(x)
            answer.append(n)
    return tuple(sorted(answer))


class StepsAndCounts(unittest.TestCase):
    def test_liftable_unit_classes(self):
        # For D=<a> fixing a subfield of Q(mu_m), H^1(D,mu_m)
        # vanishes iff the norm kernel has the size of (a-1)*Z/m.
        for p in (3, 5, 7):
            for n in range(1, 5):
                m = p**n
                for a in range(1, m):
                    if gcd(a, m) > 1:
                        continue
                    deg = order(a, m)
                    norm = 1 if a == 1 else (pow(a, deg, m*(a-1))-1)//(a-1)
                    self.assertEqual(gcd(norm, m), m//gcd(a-1, m))

    def test_oddstep_drift(self):
        for p in range(3, 100, 2):
            a, g = Fraction(1, p), Fraction(1, p*(p*p-1))
            slope = a*(Fraction(2,p)-1)+2*g
            self.assertLessEqual(slope, 0)
            if p == 3:
                self.assertEqual(slope, -Fraction(1,36))
            z = Fraction(101,100)
            M = 1-a-g+a*((1-Fraction(1,p))/z+z/p)+g*z*z
            self.assertLess(M, 1)

    def test_small_affine_inertia(self):
        for h in (5, 7, 11):
            for a, b in product(range(1, h), range(h)):
                idx = h-len(perm_type(range(h), lambda x:(a*x+b)%h))
                if a != 1:
                    d = order(a,h)
                    self.assertEqual(idx, h-1-(h-1)//d)
                    self.assertEqual(lcm(*perm_type(range(h), lambda x:(a*x+b)%h)), d)
                elif b != 0:
                    self.assertEqual(idx, h-1)

    def test_nine_letter_inertia(self):
        V = list(product(range(3),repeat=2))
        L = [(0,1),(1,0),(1,1),(1,2)]
        minimum = {}
        for a,b,c,d in product(range(3),repeat=4):
            if (a*d-b*c)%3 == 0:
                continue
            def act(x):
                return ((a*x[0]+b*x[1])%3,(c*x[0]+d*x[1])%3)
            def line(x):
                u,v = act(x)
                return (0,1) if u == 0 else (1,(u*v)%3)
            kind = perm_type(L,line)
            for i,j in V:
                def action(x):
                    u,v = act(x)
                    return ((u+i)%3,(v+j)%3)
                idx = 9-len(perm_type(V,action))
                if idx:
                    minimum[kind] = min(minimum.get(kind,9),idx)
        self.assertEqual(minimum, {
            (1,3):4,(1,1,2):3,(2,2):6,(4,):7,(1,1,1,1):4})

    def test_nonsingular_binary_forms(self):
        # All quadratic forms on F_2^4 with nonsingular polar pairing.
        forms = Counter()
        pairs = list(combinations(range(4),2))
        for cross in product((0,1),repeat=6):
            rows = [0]*4
            for bit,(i,j) in zip(cross,pairs):
                if bit:
                    rows[i] ^= 1<<j
                    rows[j] ^= 1<<i
            if mod_rank(rows) < 4:
                continue
            for linear in product((0,1),repeat=4):
                zeros = []
                for v in product((0,1),repeat=4):
                    form = sum(v[i]*v[j]*b for b,(i,j) in zip(cross,pairs))
                    form += sum(x*b for x,b in zip(v,linear))
                    if any(v) and form%2 == 0:
                        zeros.append(sum(x<<i for i,x in enumerate(v)))
                forms[len(zeros)] += 1
                self.assertEqual(mod_rank(zeros),4)
        self.assertEqual(set(forms),{5,9})

    def test_odd_group_character_matrix(self):
        # Invertibility mod 2 of the activation matrix on cyclic subgroups.
        for dims in ((3,), (3,3), (3,3,3), (5,5), (3,9), (9,9), (3,5,3)):
            H = list(product(*(range(d) for d in dims)))
            m = lcm(*dims)
            reps = {frozenset(tuple(j*x%d for x,d in zip(v,dims)) for j in range(m)):v
                    for v in H[1:]}
            rows = []
            for a in reps.values():
                rows.append(sum(1 << i for i,v in enumerate(reps.values())
                                if sum(x*y*(m//d) for x,y,d in zip(a,v,dims))%m))
            self.assertEqual(mod_rank(rows),len(rows))


if __name__ == "__main__":
    unittest.main()
