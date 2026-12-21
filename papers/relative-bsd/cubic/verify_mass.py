"""Read the integer rows from mass.cpp, bounding all reported ratios outwards."""
from fractions import Fraction as F
from sys import stdin
B, Q = 100000, 10**17
P = 10**23
def down(x): return (x*P).__floor__()
def up(x): return (x*P).__ceil__()
wl=wu=jl=ju=sl=su=0
count=0
# Independently enumerate all fundamental discriminants in the range.
sf=[True]*(B+1)
for k in range(2,int(B**.5)+1):
    for i in range(k*k,B+1,k*k): sf[i]=False
expected={d for d in range(-B,B+1) if d not in (0,1) and
    ((d%4==1 and sf[abs(d)]) or (d%4==0 and d//4%4 in (2,3) and sf[abs(d)//4]))}
for data in stdin:
    d,k,split,s1,s2,m=map(int,data.split())
    expected.remove(d)
    n=abs(d)
    assert k==(B+n-1)//n
    assert split==((0,1,-1)[{0:0,1:1,10:2}[pow(d,5,11)]])
    c1=F(s1,Q)-F(m,n*n*k)
    c2=F(s2,Q)
    e1=F(k*n,Q)+F(1,2*k*k)
    e2=F(k*n,Q)+F(1,k*k*n)
    assert c2>e2
    u=F(1,(2 if d<0 else 1)*n*n)
    lo=max(0,c1-e1)*u/(c2+e2)
    hi=(c1+e1)*u/(c2-e2)
    wl+=down(lo); wu+=up(hi)
    if d<0:
        b=F(1,{-1:122,0:12,1:144}[split])
        jl+=down(lo*b); ju+=up(hi*b)
    elif split!=0:
        a=F(121,488 if split==-1 else 576)
        sl+=down(lo*a); su+=up(hi*a)
    count+=1
assert not expected
# At most 2 allowed residues per block of 4 in each sign.
# Sum (log n + 2) / n^2 for n>B is bounded by
# 1/2 times its integral starting at B-4. log B < 12.
bound=F(15,2*(B-4))
# 1/L(2,chi) <= zeta(2) < 5/3; negative discriminants have half weight.
wu+=up(F(5,3)*F(3,2)*bound)
ju+=up(F(5,3)*F(1,2)*bound/12)
su+=up(F(5,3)*bound/4)
def show(name,l,h):
    a,b=(l*10**9).__floor__(),(h*10**9).__ceil__()
    print(name, f'[{a//10**9}.{a%10**9:09}, {b//10**9}.{b%10**9:09}]')
print(count, 'fundamental discriminants')
show('scaled total W',F(wl,P),F(wu,P))
show('scaled bias numerator J',F(jl,P),F(ju,P))
lo=F(1,2)+F(jl,2*wu)
hi=F(1,2)+F(ju,2*wl)
show('rank growth',lo,hi)
show('selected simple-zero contribution',F(sl,wu),F(su,wl))
show('selected exact-rank coverage',1-hi+F(sl,wu),1-lo+F(su,wl))
