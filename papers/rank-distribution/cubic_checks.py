"""Finite checks on §§8–12 of Cubic_Stability, no rank or density certification."""
from math import gcd, isqrt, pi
from sympy import Symbol, cancel, legendre_symbol, zeta
from fractions import Fraction as R
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
x=Symbol('x')
h=4*x**3+4*x*x+4*x+1
X=x+2/x+1/x**2
assert cancel(h*X.diff(x)**2-4*X**3-4*X**2+36*X+59)==0
for a4,a6,disc,cfour in [(1,0,-19,-32),(-9,-15,-19**3,448)]:
    b2,b4,b6,b8=4,2*a4,1+4*a6,4*a6+1-a4**2
    assert -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6==disc
    assert b2*b2-24*b4==cfour
print("Degree-three isogeny substitution and both discriminants verified.")
assert 2*R(3,2)**2==h.subs(x,R(1,2))
for q,n in [(3,2),(5,9),(13,10)]:
    assert 1+sum((4*t**3+4*t*t+4*t+1-2*z*z)%q==0 for t in range(q) for z in range(q))==n
    print("E over F_"+str(q)+" has",n,"points.")
assert [j for j in range(7) if (3*j**4+4*j**3+6*j*j+3*j)%7==0]==[0]
assert 3**2%7==2 and (1+3)**2%7!=1
assert all(legendre_symbol(8,p)==-1 for p in (3,13,19))
print("Critical 7 and splitting data at 3, 13 and 19 verified for m=8.")
D=-24
forms=[]
for a in range(1,isqrt(abs(D)//3)+1):
    for b in range(-a,a+1):
        c,r=divmod(b*b-D,4*a)
        if r==0 and c>=a and gcd(a,b,c)==1 and (b>=0 or (a<c and abs(b)<a)):
            forms.append((a,b,c))
assert forms==[(1,0,6),(2,0,3)]
print("Discriminant -24 reduced forms",forms)
lower=3*float(zeta(3))/(2*13**2)*3/pi**2/3*(3/8)*(19/40)*(13/28)
assert lower>0.000089
print("Section 12 coefficient %.12f"%lower)
