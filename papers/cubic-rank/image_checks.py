"""Finite consistency checks of image counts and lower-bound constants only."""
from itertools import product
from fractions import Fraction as R
from collections import Counter

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")
I=(1,0,0,1)
def det(A):
    a,b,c,d=A
    return (a*d-b*c)%3
def mul(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return ((a*e+b*g)%3,(a*f+b*h)%3,(c*e+d*g)%3,(c*f+d*h)%3)
def unipotent(A):
    return A!=I and mul(mul(A,A),A)==I
def fixed(A,v):
    a,b,c,d=A
    x,y=v
    return (x*(c*x+d*y)-y*(a*x+b*y))%3==0
def adjoin(G,A):
    H=set(G)
    stack=list(G)
    gens=list(G)+[A]
    while stack:
        q=stack.pop()
        for gen in gens:
            r=mul(q,gen)
            if r not in H:
                H.add(r)
                stack.append(r)
    return frozenset(H)
GL={A for A in product(range(3),repeat=4) if det(A)}
assert len(GL)==48
allgroups={frozenset({I})}
queue=list(allgroups)
while queue:
    G=queue.pop()
    for A in GL-G:
        H=adjoin(G,A)
        if H not in allgroups:
            allgroups.add(H)
            queue.append(H)
print("Subgroups of GL2(F3):",len(allgroups))
counts=Counter()
for G in allgroups:
    if not any(det(A)==2 for A in G):
        continue
    if any(all(fixed(A,v) for A in G) for v in [(0,1),(1,0),(1,1),(1,2)]):
        continue
    r=sum(det(A)==2 and mul(A,A)==I for A in G)
    if not r:  # Complex conjugation must occur on E[3].
        print("Ignored image without a reflection, order",len(G))
        continue
    u=sum(unipotent(A) for A in G)
    assert (2,0,0,2) in G and r+u>=4
    counts[len(G),r,u]+=1
for (g,r,u),multiplicity in sorted(counts.items()):
    gamma=((3**.25-1)*(r+u)-1)/g
    print(f"|G|={g:2}, reflections={r:2}, other active={u:2}, copies={multiplicity}, gamma={gamma:.9f}")
    if g==48:
        assert (r,u)==(12,8) and gamma>.11
assert (48,12,8) in counts
for f in range(2,1001):
    assert R(f+1,f*f+f+1)<=R(3,7)
    assert R(f-1,f*f+f+1)<=R(2,13)
for M in (R(-3,7),R(-2,13),R(-10,133)):
    lower=R(3,4)*R(1,4)*(1+M)/2
    print(f"M={M}, lower bound={lower}, {float(lower):.6%}")
assert R(3,32)*(1-R(10,133))==R(369,4256)

# Upper endpoint of the odd-corank probability.
from math import isqrt
p=4129
assert p%12==1 and all(p%i for i in range(2,isqrt(p)+1))
c4=1-24*(-172)
c6=-1+36*(-172)-216*908
assert (c4,c6,(c4**3-c6**2)//1728)==(p,-49*p,p**2)
assert c4**3-c6**2==1728*p**2
assert R(1,2)-R(2,13)/4==R(6,13)
assert R(3,4)*R(11,26)/4==R(33,416)
print("Upper endpoint invariants and both sharp parity constants checked.")
