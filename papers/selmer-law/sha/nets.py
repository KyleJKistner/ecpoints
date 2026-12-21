#!/usr/bin/env python3
"""Exhaustive check of 3-planes in Sym_3(F_3), standard library only."""
from itertools import combinations, product
from collections import Counter
from fractions import Fraction

def planes():
    for piv in combinations(range(6), 3):
        free = [(i, c) for i in range(3) for c in range(piv[i]+1, 6) if c not in piv]
        A = [[int(c == p) for c in range(6)] for p in piv]
        for values in product(range(3), repeat=len(free)):
            for (i,c), v in zip(free, values):
                A[i][c] = v
            yield A

def mat(v):
    a,b,c,d,e,f = v
    return (a,d,e,d,b,f,e,f,c)

def det(M):
    a,b,c,d,e,f,g,h,i = M
    return (a*(e*i-h*f)+b*(f*g-d*i)+c*(d*h-e*g)) % 3

def inv(M):
    a,b,c,d,e,f,g,h,i = M
    adj = (e*i-f*h,c*h-b*i,b*f-c*e,f*g-d*i,a*i-c*g,c*d-a*f,d*h-e*g,b*g-a*h,a*e-b*d)
    return tuple(v*det(M)%3 for v in adj)

def mult(A,B):
    return tuple(sum(A[i*3+k]*B[k*3+j] for k in range(3))%3 for i in range(3) for j in range(3))

def plus(*args):
    return tuple(sum(u)%3 for u in zip(*args))

lines = [(1,b,c) for b,c in product(range(3),repeat=2)] + [(0,1,c) for c in range(3)] + [(0,0,1)]
def classify(rows):
    B,C,D = map(mat,rows)
    if not all(det(tuple(a*r+b*s+c*t for r,s,t in zip(B,C,D))) for a,b,c in lines):
        return 'singular direction'
    H,J = mult(inv(B),C),mult(inv(B),D)
    if mult(H,J) == mult(J,H):
        return 'commuting'
    K = plus(mult(mult(H,H),J), mult(mult(H,J),H), mult(mult(J,H),H))
    return 'invertible cubic coefficient' if det(K) else 'exception'

if __name__ == '__main__':
    counts = Counter(map(classify, planes()))
    print(counts)
    assert sum(counts.values()) == 33880 and not counts['exception']
    good = counts['commuting'] + counts['invertible cubic coefficient']
    print('Probability of nonsingularity in every direction', Fraction(good*26*24*18, 3**18))
    print('Conditional probabilities for 3-ranks 24,22,18:')
    print([str(Fraction(c, 27*good)) for c in (counts['commuting'],26*counts['commuting'],27*counts['invertible cubic coefficient'])])
