"""Exact finite stress test. No fields or analytic density claims are simulated.
Requires Python 3.10 or later and only the standard library.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

def mul(x,y):
    a,b,c,d = x
    e,f,g,h = y
    return ((a*e+b*g)%3,(a*f+b*h)%3,(c*e+d*g)%3,(c*f+d*h)%3)

def inv(x):
    a,b,c,d=x
    return (d,(-b)%3,(-c)%3,a)

def tr(x):
    return (x[0]+x[3])%3

def width(x):
    return 2 if x==identity else int(tr(x)==2)

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))%9

identity=(1,0,0,1)
special=(1,1,0,1)
M=[x for x in product(range(3),repeat=4) if (x[0]*x[3]-x[1]*x[2])%3==1]
label={x:min(mul(mul(u,x),inv(u)) for u in M) for x in M}
classes=sorted(set(label.values()))
assert len(M)==24 and len(classes)==7
# Quaternion subgroup and a quotient of order three.
kernel={x for x in M if tr(x)==0 or x in (identity,(2,0,0,2))}
assert len(kernel)==8
power=identity
t={}
for j in range(3):
    for x in kernel:
        t[mul(x,power)]=j
    power=mul(power,special)
assert all(t[mul(x,y)]==(t[x]+t[y])%3 for x in M for y in M)
G=list(product(M,range(9)))
def vec(g):
    x,z=g
    return z,3*t[x],(2*z+3*t[x])%9

vectors=sorted(set(map(vec,G)))
U=list(product(range(9),repeat=3))
assert (len(G),len(vectors),len(U))==(216,27,729)
# Test all vectors, including those outside the image.
def col(v):
    return Counter(dot(u,v) for u in U)

for v in U:
    counts=col(v)
    assert counts[0]-counts[3]==len(U)*int(v==(0,0,0))
assert col((3,0,0))[0]-col((3,0,0))[1]==243
# Empty B and the only possible value.
assert dot((),())==0
assert len(list(product(range(9),repeat=0)))==1
# S, H and n are the integral sizes used to make the count data nonvacuous.
# There are R identical marks per group element, with exactly one inactive.
T,m,r=6,2,4
S=2**(2**(T//m))
R=S**4
n=len(G)*R
top,bot=2*n,n
inactive=(special,0)
a=vec(inactive)
loss=1
E=F(9*len(classes)*loss,n)
D=len(M)
assert 3*E<=F(1,D*len(U))
assert S**4<=n and n==top-bot and loss**2<=n

# For each scalar quotient, check the two endpoints and the loss on
# every class against its size in that quotient. The same marked sample
# feeds every quotient. No independence between tests is used.
sizes=Counter()
for u in U:
    image=[(x,dot(u,vec((x,z)))) for x,z in G]
    H=set(image)
    sizes[len(H)]+=1
    assert len(H)<=9*D
    assert len(set(Counter(image).values()))==1
    hist=Counter((label[x],s) for x,s in H)
    active=Counter((label[x],s) for x,s in image)
    for pair in hist:
        prop=F(hist[pair],len(H))
        extra=int(pair==(label[inactive[0]],dot(u,a)))
        hi=prop*top
        lo=prop*bot
        assert hi.denominator==lo.denominator==1
        retained=active[pair]*R-extra
        assert hi==lo+retained+extra and extra<=loss
# All feasible nonempty width cuts, with explicit L1 discrepancy and
# a direct check of both signs. Filter after the endpoint counts.
tested=0
for mask in range(1,8):
    for b in vectors:
        cell=[g for g in G if vec(g)==b and (1<<width(g[0])) & mask]
        if not cell:
            continue
        tested+=1
        w=F(len(cell),len(G))
        assert w>=F(1,D*len(U))
        ideal=Counter(label[x] for x,z in cell)
        if mask==3:
            assert 2*sum(width(g[0])==0 for g in cell)>=len(cell)
        num={x:ideal[x]*R-int(inactive in cell and x==label[inactive[0]]) for x in classes}
        den=len(cell)*R
        diff={x:F(num[x],den)-F(ideal[x],len(cell)) for x in classes}
        distance=sum(map(abs,diff.values()))
        witness=sum(z*(1 if z>=0 else -1) for z in diff.values())
        assert distance==witness==F(int(inactive in cell),den)
        assert distance<=2*E/w
        for x in classes:
            if ideal[x]:
                assert F(num[x],den)>=F(1,2*D)
        if mask==3 and b==a:
            assert distance>0 and sum(num.values())==den-1
            assert 2**(2**(T//r))<=S*w
            print("inactive example", "mass", w, "L1", distance, "finite bound", 2*E/w)
# Foreknowledge changes the law even in a two-element experiment.
pairs=list(product(range(2),repeat=2))
assert F(sum(x==0 for x,y in pairs if y==0),2)==F(1,2)
assert F(sum(x==0 for x,y in pairs if y==0 and x!=y),1)==0
print(len(U),"vectors and probes.",tested,"feasible width and vector cells.")
print("Small quotient orders and multiplicities",dict(sorted(sizes.items())))
print("All exact checks passed.")

