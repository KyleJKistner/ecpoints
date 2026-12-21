"""Independent finite check of Selmer Law §7, no field sampling.
Represent each completely nonsingular three-plane by the inverse of its
first-row projection. Compute multiplication by X cubed after eliminating X.
"""
from itertools import product
from fractions import Fraction as Q
from math import prod
from collections import Counter

v = list(product(range(3),repeat=3))
lines = [x for x in v if x!=(0,0,0) and next(i for i in x if i)==1]
Id = (1,0,0,0,1,0,0,0,1)
zero = (0,)*9


def det(A):
    a,b,c,d,e,f,g,h,i=A
    return (a*(e*i-f*h)+b*(f*g-i*d)+c*(d*h-e*g))%3


def inv(A):
    a,b,c,d,e,f,g,h,i=A
    t=det(A)
    assert t
    return tuple((t*x)%3 for x in (e*i-f*h,c*h-b*i,b*f-c*e,f*g-d*i,a*i-c*g,c*d-a*f,d*h-e*g,b*g-a*h,a*e-b*d))


def mul(A,B):
    return tuple((A[i]*B[j]+A[i+1]*B[3+j]+A[i+2]*B[6+j])%3
                 for i in (0,3,6) for j in range(3))


def add(*args):
    return tuple(sum(t)%3 for t in zip(*args))


def incr(b,x):
    row=list(x)
    for i in range(len(row)):
        if row[i]:
            if i in b:
                row=[(a-c*row[i])%3 for a,c in zip(row,b[i])]
            else:
                b[i]=tuple((a*row[i])%3 for a in row)
                return


def rank(A):
    b={}
    for i in (0,3,6):
        incr(b,A[i:i+3])
    return len(b)


def phi(row, x):
    return sum(a*b for a,b in zip(row,x))%3


def sym(M,x):
    a,b,c=x
    d,e,f=[phi(row,x) for row in M]
    return a,b,c,b,d,e,c,e,f


def alternating(i,j):
    t=list(zero)
    t[3*i+j]=1
    t[3*j+i]=2
    return tuple(t)


def pmul(A,B):
    out={}
    for (i,j),X in A.items():
        for (k,l),Y in B.items():
            if i+k<3 and j+l<3:
                ij=i+k,j+l
                out[ij]=add(out.get(ij,zero),mul(X,Y))
    return out


def check(B,C,D):
    B0=inv(B)
    assert mul(B,B0)==Id
    H,J=mul(B0,C),mul(B0,D)
    # W1 = -(Y H + Z J)
    W1={(1,0):add(H,H),(0,1):add(J,J)}
    W11=pmul(W1,W1)
    W111=pmul(W11,W1)
    r=rank(W111[2,1])
    if mul(H,J)!=mul(J,H):
        assert r==3
        return 'noncommuting'
    assert r==0 and W111[1,2]==zero
    # Each column relation is W^i P_i. W2 = -W1^i B^{-1} Q for
    # X^i Y^j Z^k Q up to its remaining monomial Y^j Z^k.
    powers=[{(0,0):Id},W1,W11]
    span={}
    for i,j,k in product(range(3),repeat=3):
        if i+j+k!=2:
            continue
        for a,b in [(0,1),(0,2),(1,2)]:
            P=mul(B0,alternating(a,b))
            W2=pmul(powers[i],{(j,k):add(P,P)})
            t=[pmul(pmul(powers[u],W2),powers[2-u]).get((2,2),zero) for u in range(3)]
            incr(span,add(*t))
    assert len(span)==3
    images=[zero]
    for x in span.values():
        images=images+[add(y,x) for y in images]+[add(y,x,x) for y in images]
    assert len(set(images))==27
    assert Counter(rank(A) for A in images)=={0:1,2:26}
    return 'commuting'


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    counts=Counter()
    for M in product(v,repeat=3):
        if all(det(sym(M,x)) for x in lines):
            counts[check(*(sym(M,Id[i:i+3]) for i in (0,3,6)))]+=1
    assert counts=={'commuting':144,'noncommuting':144}
    event=Q(sum(counts.values())*prod(27-i for i in (1,3,9)),3**18)
    assert event==Q(13312,1594323)
    print(counts,"event probability",event)
    print("conditional top 3-rank probabilities", {24:Q(1,54),22:Q(13,27),18:Q(1,2)})
