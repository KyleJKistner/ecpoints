"""Exact checks of the relative sign probabilities in Rank_Distribution, Section 6."""
from math import factorial
from fractions import Fraction as R

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

def arch(m):
    terms=[R(1,factorial(m-2*i)*2**i*factorial(i)) for i in range(m//2+1)]
    return sum((-1)**(m-1-i)*t for i,t in enumerate(terms))/sum(terms)

def mass(m,q,eta):
    # Enumerate multisets of (ramification index, residue degree).
    # Each pair may occur with multiplicity k, incurring a k! divisor.
    pairs=[(e,f) for e in range(1,m+1) for f in range(1,m//e+1)]
    def recurse(i,rem):
        if rem==0:
            return R(1),R(1)
        if i==len(pairs):
            return R(0),R(0)
        e,f=pairs[i]
        w=R(1,f*q**((e-1)*f))
        total=signed=R(0)
        for k in range(1+rem//(e*f)):
            t,s=recurse(i+1,rem-k*e*f)
            total+=t*w**k/factorial(k)
            signed+=s*(-eta**f*w)**k/factorial(k)
        return total,signed
    a,b=recurse(0,m)
    return (-eta)*b/a

assert 152%11 in {i*i%11 for i in range(11)}
assert [arch(m) for m in range(2,6)]==[0,R(-1,2),R(1,5),R(3,13)]
for m,local,prob in [(3,R(-10,133),R(64,133)),(5,R(-21,16237),R(105572,211081))]:
    assert local==mass(m,11,1)
    assert (1-arch(m)*local)/2==prob
    print(f"Degree {m}, real factor {arch(m)}, finite factor {local}, odd sign probability {prob}")
