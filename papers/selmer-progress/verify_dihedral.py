from fractions import Fraction as F
from math import prod
def weights(p, two=False):
    # Errors bounded by a geometric series in the omitted ratios.
    a=[F(1)]
    for i in range(1,27):
        a.append(a[-1]*F(1 if two else p,p**i-1))
    assert 2*a[-1] < F(1,10**70)
    if two: return a[0]/sum(a)
    return [x/sum(a[i%2::2]) for i,x in enumerate(a)]
def full(p,r,s):
    return prod(1-F(p**j,p**max(r,s)) for j in range(min(r,s)))
for p in [3,5,7,11,13]:
    law=weights(p)
    for h in (0,1):
        prob=sum(x*law[s]*full(p,r,s)/2 for r,x in enumerate(law)
                 for s in range(len(law)) if abs(r-s)==h)
        print(p,h,'first lift',f'{float(prob):.12f}')
print('two',float(weights(2,True)))

from itertools import combinations,product
for p in (3,5,7,11):
    for eta in (1,-1):
        ns=[0]*3
        for a,b,c,d in product(range(p),repeat=4):
            if (a*d-b*c-eta)%p: continue
            def width(s):
                if ((a-s)*(d-s)-b*c)%p: return 0
                return 2 if a==d==s%p and b==c==0 else 1
            assert width(1)==width(eta)
            ns[width(1)]+=1
        assert sum(ns)==p*(p**2-1)
        assert ns[1:]==([p*p-1,1] if eta==1 else [p*(p+1),0])
        print('p, determinant, widths',p,eta,ns)

def planes(d,p):
    # Enumerate all rank-two row spaces once by reduced row echelon form.
    for i,j in combinations(range(d),2):
        slots=[(0,k) for k in range(i+1,d) if k!=j]+[(1,k) for k in range(j+1,d)]
        for coords in product(range(p),repeat=len(slots)):
            z=[[0]*d for _ in range(2)]
            z[0][i]=z[1][j]=1
            for (row,col),value in zip(slots,coords): z[row][col]=value
            yield z
for d,p in ((3,3),(3,5),(4,3)):
    pl=list(planes(d,p))
    edges=list(combinations(range(d),2))
    tests=0
    for A,B in product(pl,repeat=2):
        nonzero=[(i,j) for i,j in edges if any((x[i]*y[j]-x[j]*y[i])%p for x in A for y in B)]
        for split in range(d+1):
            even=any((i<split)==(j<split) for i,j in nonzero)
            odd=any((i<split)!=(j<split) for i,j in nonzero)
            assert even or odd
            tests+=1
    print('two-digit tests d,p,planes,checks',d,p,len(pl),tests)
# Quartic and higher boundary for u=±i, compared with ±1.
# In Z[zeta]/(2*pi), the real reduction of (u-1)^2/2 mod pi
# is 1 exactly for u=±i. Verify directly using Gaussian integers.
for x,y in ((1,0),(-1,0),(0,1),(0,-1)):
    real=(x-1)**2-y*y
    imag=2*(x-1)*y
    assert real%2==imag%2==0
    assert ((real+imag)//2)%2==abs(y)
print('four boundary residues verified')
# Formal Markov weights for the last block in the two-power family.
r=F(1)
for i in range(30):
    s=r/F(2**(i+1)-1)
    assert r/F(2**(i+1))==s*(1-F(1,2**(i+1)))
    r=s
print('two-power detailed balance verified through 30')

# Work mod 4 in Z[zeta], zeta^e = -1. The ideals (pi^e)=(2)
# and pi^e/2 has residue 1 at pi. For an invariant lift z, compute
# the connecting cocycle by polynomial arithmetic, then divide by 2
# and evaluate at zeta = 1 mod 2. Enumeration includes all F mod 4
# lifting [[1,1],[0,1]] and all u of order dividing 4.
for a in (2,3,4,5):
    e=2**(a-1)
    def mon(k):
        return [int(i==k%e)*(-1)**(k//e) for i in range(e)]
    def scale(k,x): return [k*v%4 for v in x]
    def add(x,y): return [(b+c)%4 for b,c in zip(x,y)]
    def multiply(x,y):
        r=[0]*e
        for i,b in enumerate(x):
            for j,c in enumerate(y):
                k=i+j
                r[k%e]=(r[k%e]+(-1)**(k//e)*b*c)%4
        return r
    def reading(x):
        assert all(v%2==0 for v in x)
        return sum(x)//2%2
    for mask in product((0,2),repeat=4):
        f,g,h,j=mask
        f,g,j=f+1,g+1,j+1
        seen=[]
        for exponent in range(4):
            u=mon(e*exponent//2)
            uinv=mon(-e*exponent//2)
            z=[mon(0),add(u,mon(e))]
            frob=[add(scale(f,z[0]),scale(g,z[1])),
                  add(scale(h,z[0]),scale(j,z[1]))]
            fv=[reading(add(multiply(uinv,y),scale(-1,x))) for x,y in zip(z,frob)]
            iv=[reading(scale(-2,x)) for x in z]
            assert iv==[1,0]
            seen.append(fv[1])
        assert seen==[h//2,(h//2)^1,h//2,(h//2)^1]
    print('a, degree of ring, successful local tests',a,e,64)
