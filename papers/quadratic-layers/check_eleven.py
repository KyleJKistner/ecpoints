"""Reproduce the two tables in the order-eleven argument. Python 3 stdlib.
Only integer and rational arithmetic enters any comparison. The field-count
upper bounds and structural arithmetic theorems are external inputs.
"""
from fractions import Fraction as F
from math import factorial, isqrt
if not __debug__:
    raise SystemExit("Use ordinary Python with assertions enabled.")
A = [-3, -4, 5, 12, -15, -20, -23]
B = [-7, 8, -8, 13, 17]
def chi(a, n):
    """Kronecker symbol for nonzero denominator."""
    assert n
    sign = -1 if n < 0 and a < 0 else 1
    n = abs(n)
    while n % 2 == 0:
        if a%2 == 0: return 0
        if a%8 in (3,5): sign = -sign
        n //= 2
    a %= n
    while a:
        while a%2 == 0:
            if n%8 in (3,5): sign = -sign
            a //= 2
        if a%4 == n%4 == 3: sign = -sign
        a,n = n%a,a
    return sign if n == 1 else 0

# Two ways to compute the first 80 coefficients
def points(p):
    return 1 + sum((y*y+y-x**3+x*x)%p == 0 for x in range(p) for y in range(p))
def coeffs(N):
    a = [0,1]
    for n in range(2,N+1):
        p = next((d for d in range(2,isqrt(n)+1) if n%d == 0),n)
        if n == p:
            a.append(1 if p==11 else p+1-points(p))
        else:
            a.append(a[p]*a[n//p] - (p*a[n//p**2] if n%p**2==0 and p!=11 else 0))
    return a
a = coeffs(80)
c = [0,1]+[0]*79
for step in [1,11]:
    for k in range(step,81,step):
        for _ in range(2):
            for j in range(80,k-1,-1):
                c[j] -= c[j-k]
assert c == a
assert points(2)==5 and 4+1-(a[2]**2-4)==5
def taylor(x, n):
    return sum((-x)**j/factorial(j) for j in range(n+1))
def atan_recip(n,k):
    return sum(F((-1)**j,(2*j+1)*n**(2*j+1)) for j in range(k+1))
plo,phi=F("3.1415926"),F("3.1415927")
slo,shi=F("3.3166247"),F("3.3166249")
assert slo**2<11<shi**2
assert plo < 16*atan_recip(5,9)-4*atan_recip(239,4)
assert phi > 16*atan_recip(5,10)-4*atan_recip(239,5)
for D,k,v in zip([1]+A,[1504,5318,6227,6846,8539,8813,9096,9209],
                 [253,1684,1458,2837,1831,751,630,541]):
    d=abs(D)
    assert chi(D,-11)==1 and d%11
    lo,hi=F(k,10000),F(k+1,10000)
    assert lo < taylor(2*phi/(d*slo),15) < taylor(2*plo/(d*shi),14) < hi
    m=[a[n]*chi(D,n) for n in range(1,81)]
    lower=sum(F(2*t,n)*(lo if t>=0 else hi)**n for n,t in enumerate(m,1))
    lower-=4*hi**81/(1-hi)
    print("twist",D,"central value exceeds",float(lower))
    assert lower > F(v,1000)
for D,x in zip(B,[-1,F(1,2),F(-1,2),F(1,4),2]):
    r=F(4*x**3-4*x*x+1,D)
    assert r>0 and isqrt(r.numerator)**2==r.numerator and isqrt(r.denominator)**2==r.denominator
def mass(D):
    Q=10**12
    d=abs(D)
    T=5000*d
    vals=[chi(D,i) for i in range(1,d+1)]
    assert sum(vals)==0
    l1=F(sum((Q*vals[(i-1)%d])//i for i in range(1,T+1)),Q)-F(d,T)
    l2=F(-sum((-Q*vals[(i-1)%d])//(i*i) for i in range(1,T+1)),Q)+F(d,T*T)
    assert l1>0 and l2>0
    return l1/(2**(1+int(D<0))*d*d*(phi**2/6)*l2)
lower_A=lower_B=F(0)
table=[130628,81425,74067,16895,8450,4731,4023,31965,33919,24767,14148,9485]
for D,t in zip(A+B,table):
    w=mass(D)
    print("D",D,"mass coefficient exceeds",float(w),"table",t)
    assert w > F(t,10**7)
    if D in A:
        if D<0: assert chi(D,11)==-1
        lower_A+= F(t,10**7)*(F(121,244) if D<0 else F(1,2))
    else:
        lower_B+=F(t,10**7)
print("Table lower bounds",lower_A,lower_B)
assert lower_A >= F(".0159169") and lower_B >= F(".0114283")
for C,p,q in [(".306",".052",".037"),(".0524",".303",".218")]:
    assert lower_A > F(C)*F(p) and lower_B > F(C)*F(q)
    print("Upper counting constant",C,"lower percentages",float(100*lower_A/F(C)),float(100*lower_B/F(C)))
print("All finite inequalities passed.")
