"""Finite checks only, with assertions enabled. Requires Python 3 and SymPy."""
from collections import Counter
from fractions import Fraction as R
from itertools import combinations_with_replacement, product
from math import factorial, prod
from sympy import Symbol, Poly, divisors

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
x = Symbol("x")
# Weierstrass coefficients of the curve in Section 6.
a1,a2,a3,a4,a6 = 0,-1,-1,0,0
b2,b4,b6 = a1**2+4*a2, 2*a4+a1*a3, a3*a3+4*a6
b8 = a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
delta = -b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
c4 = b2**2-24*b4
g = Poly(4*x**3+b2*x**2+2*b4*x+b6,x)
assert (delta,c4)==(-11,16) and g.is_irreducible and g.discriminant()==-176
print("Example curve    Delta =",delta,"c4 =",c4,"j =",R(c4**3,delta))
print("2-torsion cubic ", g.as_expr()," irreducible, discriminant",g.discriminant())
for f, disc in [(x**3-x-3,-239), (x**5-3*x-1,-59083)]:
    h = Poly(f,x)
    assert Poly(f,x,modulus=11).is_irreducible and h.discriminant()==disc
    assert h.count_roots()==h.degree()-2
    print("Example field   ",f," irreducible mod 11, disc =",disc,"real roots =",h.count_roots())

t = R(1,11)
def mass(n):
    return sum(t**(n-int(d))/int(d) for d in divisors(n))
# Degree, bit mask of quadratic subfields, local mass.
# Degree <= 5 means factors of degree >= 3 cannot repeat.
# Quartics with zero or one quadratic subfield all give mixed signs
# in partition 4+1. Group their masses in a single row.
biq = t*t/4
types = [(1,0,R(1)),(2,1,R(1,2)),(2,2,t/2),(2,4,t/2),
         (3,0,mass(3)), (4,7,biq), (4,0,mass(4)-biq), (5,0,mass(5))]
for quad in [0,1,2,4]:
    assert any((quad & d)==0 for d in [1,2,4])
def local(n):
    counts = Counter()
    for m in range(1,n+1):
        for row in combinations_with_replacement(range(len(types)),m):
            if sum(types[i][0] for i in row)!=n:
                continue
            weight = prod(types[i][2] for i in row)/prod(factorial(j) for j in Counter(row).values())
            bits = [(m-1)%2]+[sum(bool(types[i][1]&d) for i in row)%2 for d in (1,2,4)]
            counts[bits[0] if len(set(bits))==1 else "mixed"] += weight
    return counts

for n in (3,5):
    values = local(n)
    T = sum(values.values())
    P,B = values[0],values[1]
    w = [R(1,factorial(n-2*i)*2**i*factorial(i)) for i in range(n//2+1)]
    growth = sum(w[i]*values[1-i%2] for i in range(len(w)))/(sum(w)*T)
    stable_lower = (values["mixed"]+w[0]*P/sum(w))/T
    if n==3:
        assert T==1+t+t*t and P==R(1,2)+t*t and B==0
        assert growth==R(369,1064) and stable_lower==R(695,1064)
    else:
        assert T==1+t+2*t*t+2*t**3+t**4
        assert P==R(1,2)+3*t*t/4+t**4 and B==t*t/4
        assert growth==R(149213,844324) and stable_lower==R(944277,1688648)
    print("Degree",n," local masses at 11  +",P," -",B," mixed",values["mixed"]," total",T)
    print("  Archimedean weights",*[str(z/sum(w)) for z in w])
    print("  Conditional universal growth fraction",growth,"(%.6f%%)"%(100*growth))
    print("  Unconditional lower bound for positive share of stable twists",stable_lower,
          "(%.6f%%)"%(100*stable_lower))
    print("  Unconditional lower bound for density one of stable twists",w[0]*P/(sum(w)*T))

# Matrix counts used for the logarithmic exponent in OddStep.
for p in (3,5,7,11,13):
    N = fixed = 0
    for a,b,c,d in product(range(p), repeat=4):
        if (a*d-b*c)%p==1:
            N+=1
            fixed+=((a-1)*(d-1)-b*c)%p==0
    assert N==p*(p*p-1) and fixed==p*p
    print("p =",p," SL2 size",N," eigenvalue 1 count",fixed," silent fraction",R(N-fixed,N))
for order, group in [([5],5),([3,2],24),([3,3],81),([5,2],160),([5,3],1215),([5,3,2],39813120)]:
    degree, size = 1,1
    for p in order:
        size *= p**degree
        degree *= p
    assert size==group
    print("Step degrees",order," degree",degree," wreath order",size)
print("All finite checks passed.")
