#!/usr/bin/env python3
"""Independent finite check of Section 7 using graded matrix multiplication.
No eigenlines, power series, or reduced row echelon enumeration of planes.
All vector spaces are over F_3.
"""
from itertools import product, combinations
from collections import Counter

def kernel(A):
    # Return a basis of the nullspace. All inputs have a positive row count.
    a = [list(row) for row in A]
    n = len(a[0])
    piv = []
    for j in range(n):
        k = len(piv)
        i = next((i for i in range(k,len(a)) if a[i][j]), None)
        if i is None:
            continue
        piv.append(j)
        a[i], a[k] = a[k], a[i]
        v = a[k] = [(x*a[k][j])%3 for x in a[k]]
        for l,row in enumerate(a):
            if l != k and row[j]:
                a[l] = [(x-row[j]*y)%3 for x,y in zip(row,v)]
    ans = []
    for j in range(n):
        if j in piv:
            continue
        v = [int(i==j) for i in range(n)]
        for k,p in enumerate(piv):
            v[p] = -a[k][j] % 3
        ans.append(v)
    return ans

def transpose(M):
    return list(zip(*M))

def rank(M):
    return len(M[0]) - len(kernel(M))

def multiply(A,B):
    return [[sum(x*y for x,y in zip(row,col))%3 for col in transpose(B)] for row in A]

def candidate_planes():
    # A matrix in a good plane is uniquely determined by its first row.
    vectors = list(product(range(3),repeat=3))
    for coeffs in product(vectors,repeat=3):
        def evaluate(row):
            x,y,z = row
            a,b,c = (sum(i*j for i,j in zip(row,v))%3 for v in coeffs)
            return [[x,y,z],[y,a,b],[z,b,c]]
        if all(rank(evaluate(v))==3 for v in vectors if v>(0,0,0)):
            yield [evaluate(v) for v in units]

units = [(1,0,0),(0,1,0),(0,0,1)]
mons = [[v for v in product(range(3), repeat=3) if sum(v)==d] for d in range(7)]

def multiplication(terms, d, delta):
    out = mons[d+delta]
    acc = [[0]*(3*len(mons[d])) for _ in range(3*len(out))]
    for e,M in terms:
        for j,v in enumerate(mons[d]):
            w = tuple(a+b for a,b in zip(e,v))
            if w not in out:
                continue
            k = out.index(w)
            for a,b in product(range(3), repeat=2):
                acc[3*k+a][3*j+b]=(acc[3*k+a][3*j+b]+M[a][b])%3
    return acc

def quadratics():
    for e in mons[2]:
        for i,j in combinations(range(3),2):
            Q = [[0]*3 for _ in range(3)]
            Q[i][j],Q[j][i]=1,2
            yield multiplication([(e,Q)],2,2)

quadratic_basis = list(quadratics())
counts = Counter()
for triple in candidate_planes():
    maps = [multiplication(list(zip(units,triple)),d,1) for d in range(6)]
    ranks = tuple(rank(A) for A in maps)
    counts[ranks] += 1
    if ranks == (3,9,18,18,9,3):
        # The first possible kernel is in degree 3. All targets from
        # degree 5 on are filled, so no higher term can change this rank.
        continue
    assert ranks == (3,9,15,15,9,3)
    # The only extra map is kernel(degree 2) -> cokernel(degree 4).
    K = transpose(kernel(maps[2]))
    L = kernel(transpose(maps[3]))
    span = {tuple([0]*9)}
    for Q in quadratic_basis:
        V = sum(multiply(L,multiply(Q,K)),[])
        span = {tuple((x+r*y)%3 for x,y in zip(a,V)) for a in span for r in range(3)}
    assert len(span) == 27
    assert Counter(rank([v[:3],v[3:6],v[6:]]) for v in span) == {0:1,2:26}
assert counts == {(3,9,18,18,9,3):144,(3,9,15,15,9,3):144}
print('Independent graded dimensions:', dict(counts))
print('All 144 planes of the second type have quadratic image ranks 0 and 2 with counts 1 and 26.')
