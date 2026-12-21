#!/usr/bin/env python3
"""Rational checks of the two determinant generating function recurrences."""
from fractions import Fraction as F
from math import prod

checks = 0
for p in (3, 5, 7, 11, 13):
    q = F(1, p)
    def s(n):
        return prod(1-q**i for i in range(1, n+1, 2))
    def subspaces(n, j):
        return prod(F(p**(n-a)-1, p**(j-a)-1) for a in range(j))
    def sym(n, j):
        return subspaces(n,j)*q**(n*(n+1)//2-(n-j)*(n-j+1)//2)*s(n-j)
    def alt(n, j):
        if (n-j) % 2:
            return F(0)
        return subspaces(n,j)*q**(n*(n-1)//2-(n-j)*(n-j-1)//2)*s(n-j)
    for t in (F(0), F(1,3), F(-2,5), F(1), F(3,2)):
        def herm(n):
            return prod((1-q**i)/(1-q**i*t*t) for i in range(1,n+1,2))
        def skew(n):
            return t**(n%2)*herm(n)
        for n in range(1,25):
            assert herm(n)==sum(sym(n,j)*t**j*skew(j) for j in range(n+1))
            assert skew(n)==sum(alt(n,j)*t**j*herm(j) for j in range(n+1))
            checks += 2
print(checks,'exact recurrence evaluations passed for p = 3, 5, 7, 11, 13 and sizes 1 to 24.')
