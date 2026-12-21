"""Finite checks for Mirror_Cubics. Independent enumeration in (Z/9Z)[i] and exact rational estimates."""
from fractions import Fraction as R
from itertools import product
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
units={(a,b) for a,b in product(range(9),repeat=2) if a%3 or b%3}
def mul(x,y):
    a,b=x
    c,d=y
    return (a*c-b*d)%9,(a*d+b*c)%9
def power(x,k):
    a=(1,0)
    for _ in range(k):
        a=mul(a,x)
    return a
cubes={power(u,3) for u in units}
assert len(cubes)==8
allowed=set()
for a,b in units:
    x=(a,b)
    y=((a+1)%9,b)
    if y in units and mul(x,y) in cubes:
        allowed.add(power(x,8))
assert allowed=={(1,3),(1,6)}
allowed.add((1,0)) # the origin and the nonunit cases
assert allowed=={(1,0),(1,3),(1,6)}
print("Unit Kummer image, represented by eighth powers modulo nine:",sorted(allowed))
for q in (2,5,11):
    assert q%3==2 and power((q,0),8) not in allowed
print("The three prescribed rational primes are excluded locally.")
piupper=R(22,7)
zmin=R(1202,1000)
assert sum(R(1,j**3) for j in range(1,101))+R(1,2*101**2)>zmin
common=3*zmin*3/piupper**2*R(1,3)*R(3,8)
unit_success=R(1,2)-R(3,2)*R(2,3)**3
assert unit_success==R(1,18)
stable=common*R(5,12)*R(11,24)*unit_success/363
small=common*R(5,6)/12
assert stable>R(4,1000000) and small>R(95,10000)
print("Rational lower estimates for stability and small gain:",stable,small)
for n in (1,2):
    diff=(1,3*n)
    allowed={(1,0),power(diff,8),power(diff,16)}
    for a,b in units:
        x=(a,b)
        y=((a+1)%9,(b+3*n)%9)
        if y in units and mul(x,y) in cubes:
            allowed.add(power(x,8))
    assert len(allowed)==9 and power((4,0),8) in allowed
    print("Case with anti-invariant unit difference",diff,"has",len(allowed),"unit classes")
stable_complex=3*zmin*3/piupper**2*R(3,4)*R(1,2)/27
assert stable_complex>R(152,10000)
print("Rational lower estimate for complex stability:",stable_complex)
