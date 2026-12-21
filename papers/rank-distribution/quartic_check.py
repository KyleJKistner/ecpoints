"""Reproduce an elliptic-curve rank certificate and rigorous quartic weights.
Python 3 standard library. No internet or rank database required.
Curve coefficients and witness abscissae courtesy of ICARM, NSF DMS 2425401,
Elkies, Klagsbrun and Li, https://elliptic-rank.icarm.cloud/curve/4239 .
All rank claims verified here are lower bounds.
"""
from math import isqrt
from fractions import Fraction as Q

A=-28623928991398919165500467001947502452240040593445344054331428726899413
B=1636638097022027963025086119463360482368875730889253334875693440181143871885452358966522018914326964558817
X=list(map(Q,"""-17285086047619198200275927219245378
68215181559115791286912139413731752
-1387344455679348370056438549185082782/9
-15173111738907417143928794817757678
63927798059157219113420682804111698
-175920256516773927216987811704653998
-93349800702048191841766577329428814
573754124312442257185948307163664322
180006952777798089015773645901232682
160321396413246682065277325922567122
187998867721967795592534802279222802
66617012700760176909764459672180402
20473830338934141513040567654006703/4
-144242496519268397216179549818488068
127127961818398385902253516853523682
128297156333802580224247307136843998
58654760853591405256596003080713082
264668488801898558937265106101400402
48875938435594063723701413074480706
-46751488921809892782619440189415918
63212355736975402066975330539562322
149965180266399526372714179597820802
-182854634263257276680050224594247678
27279643140022388956147032953143322
152646461785987818202823388078235682
-155412007773607516887022658957572372
-136511375279649473687107598119871134
-22380805593714240644839255686446314
60968847620036686567594611958700402
7632386621288771404751045484484178
23257921216948228220425920362648882
-151470070563153081195648444471171118""".split()))
assert len(X)==32
def f(x):
    return 4*x**3+x*x+4*A*x+4*B
for x in X:
    z=f(x)
    y=(Q(isqrt(z.numerator),isqrt(z.denominator))-x)/2
    assert y*y+x*y==x**3+A*x+B

def primes(n):
    for p in range(3,n,2):
        if all(p%q for q in range(3,isqrt(p)+1,2)):
            yield p
basis={}
witness=[]
no_two=False
for p in primes(10000):
    roots=[r for r in range(p) if f(r)%p==0]
    if not roots:
        no_two=True
    if len(roots)!=3 or any(x.denominator%p==0 for x in X):
        continue
    for r in roots:
        values=[pow((x.numerator-r*x.denominator)*x.denominator,(p-1)//2,p) for x in X]
        if not all(values):
            continue
        v=sum((int(s==p-1)<<i) for i,s in enumerate(values))
        while v:
            j=v.bit_length()-1
            if j in basis:
                v^=basis[j]
            else:
                basis[j]=v
                witness.append((p,r))
                break
    if len(basis)==32 and no_two:
        break
assert no_two and len(basis)==32
print("Verified rank lower bound",len(basis))
print("Independent rows (prime, root)",witness)
# Bounds on constants by outward integer rounding, scaled by L.
L=10**12
H=5000
N=12000
def ceil(a,b):
    return -(-a//b)
def sf(n):
    return all(n%(i*i) for i in range(2,isqrt(n)+1))
def fund(d):
    return (d%4==1 and sf(abs(d))) or (d%4==0 and (d//4)%4 in (2,3) and sf(abs(d//4)))
def kronecker(d,n):
    # n positive, d a fundamental discriminant
    v=1
    while n%2==0:
        n//=2
        if not d%2:
            return 0
        if d%8 in (3,5):
            v=-v
    d%=n
    while d:
        while not d%2:
            d//=2
            if n%8 in (3,5):
                v=-v
        if d%4==n%4==3:
            v=-v
        d,n=n%d,d
    return v if n==1 else 0

vec1=[L//i for i in range(1,N+1)]
vec2=[L//(i*i) for i in range(1,N+1)]
zlo=sum(vec2)
zhi=zlo+N+ceil(L,N)
WD=0
for D in range(3,H+1):
    for d in (D,-D):
        if not fund(d):
            continue
        periodic=[kronecker(d,j) for j in range(1,D+1)]
        assert not sum(periodic)
        a=(periodic*ceil(N,D))[:N]
        s1=sum(v*w for v,w in zip(a,vec1))
        s2=sum(v*w for v,w in zip(a,vec2))
        e1=N+ceil(D*L,N)
        e2=N+ceil(L,N)
        assert s1+e1>0 and s2>e2
        den=(2 if d>0 else 4)*D*D
        WD+=ceil((s1+e1)*L**2,den*zlo*(s2-e2))
        if d==-3:
            lower=(s1-e1)*L**2//(den*zhi*(s2+e2))
# Tail <= integral from H of (2+log t)/t^2, using log 5000 < 9.
assert H==5000 and 27**9>H*10**9
WD+=ceil(12*L,H)
# For an upper bound use every odd prime and also 2.
WS=ceil(5*L,24)
for p in [2,*primes(H+1)]:
    WS=ceil(WS*(p**4+p*p-p-1),p**4)
# Tail <= exp(1/H) <= H/(H-1).
WS=ceil(WS*H,H-1)
print('Lower w_{-3}, upper W_D, upper W_S, denominator',lower,WD,WS,L)
print('Certified lower ratio',lower/(WD+WS))
assert 1000*lower>42*(WD+WS)
