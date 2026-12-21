"""Finite checks. Run Python 3 with SymPy and assertions enabled."""
from itertools import permutations,product
from fractions import Fraction as Q
import sympy as s
if not __debug__: raise RuntimeError("Enable assertions.")
# Identify the plane with two-bit strings and its affine group with S4.
V=range(4)
A=list(permutations(V))
id4=tuple(V)
def mul(g,h): return tuple(g[i] for i in h)
def lin(g): return tuple(i^g[0] for i in g)
def extend(H,g):
    J=set(H)
    todo=[g]
    while todo:
        h=todo.pop()
        if h not in J:
            J.add(h)
            todo.extend(mul(h,t) for t in J)
            todo.extend(mul(t,h) for t in J)
    return frozenset(J)
groups={frozenset([id4])}
todo=list(groups)
while todo:
    H=todo.pop()
    for g in A:
        J=extend(H,g)
        if J not in groups:
            groups.add(J)
            todo.append(J)
assert len(groups)==30
def fixed(H): return sum(all(g[v]==v for g in H) for v in V)
for H in groups:
    L={lin(g) for g in H}
    h=fixed(L)
    r=len({frozenset(g[v] for g in L) for v in [1,2,3]})
    assert h==2**(r-1)
    if len(L)==6 and not fixed(H): assert len(H)==24
    if fixed(H):
        assert fixed(H)==h
        for g in H: assert fixed([g])==fixed([lin(g)])
    C=[g for g in A if all(mul(g,t)==mul(t,g) for t in H)]
    assert len(C)==h*len({lin(g) for g in C})
print("Checked affine fixed points and centralizer kernels for all 30 subgroups of S4.")

# Principal units in Z[sqrt(-3)] locally at three.
for m,a,b in [(3,3,3),(9,27,9)]:
    def times(u,v):
        x,y=u
        z,w=v
        return ((x*z-3*y*w)%m, (x*w+y*z)%m)
    U=[(x,y) for x,y in product(range(m),repeat=2) if x%3==1]
    minus=[(x,y) for x,y in U if times((x,y),(x,-y))==(1,0)]
    assert len(U)==a and len(minus)==b
    assert all(times(times(u,u),u)==(1,0) for u in U)
    print(f"Modulus {m}, principal units {a}, minus units {b}, exponent three.")
assert len({frozenset(((x,y),((-x)%3,(-y)%3))) for x,y in product(range(3),repeat=2) if x or y})==4

x,t=s.symbols("x t")
X=x+2/x+1/x**2
f=x**3+x**2+x+s.Rational(1,4)
g=x**3+x**2-9*x-15+s.Rational(1,4)
assert s.cancel(f*s.diff(X,x)**2-g.subs(x,X))==0
assert [16*s.discriminant(p,x) for p in [f,g]]==[-19,-19**3]
assert (-163)%8==5
for p in [3,5,7,13,19]: assert pow(-163,(p-1)//2,p)==p-1
assert pow(-8,9,19)==1
def count(d):
    return 1+sum((y*y-d*(z**3+z*z+z+1))%3==0 for z,y in product(range(3),repeat=2))
assert (count(1),count(-163))==(6,2)
print("Checked the quotient map, discriminants, residue tests and both reductions at three.")

def bounds(zeta,pi):
    gamma=3/(pi*pi)*Q(19,40)
    neg=gamma*Q(3,4)*Q(7,16)
    pos=neg*Q(13,28)
    first=neg/49+pos/91**2
    return (3*zeta*first/2,3*zeta*(first+gamma/36+gamma/162)/2)
# Exact rational lower bounds via pi < 22/7 and truncation of zeta(3).
lo=bounds(sum(Q(1,j**3) for j in range(1,101)),Q(22,7))
assert lo[0]>Q(17,10000) and lo[1]>Q(105,10000)
for name,b in zip(("Tame","Combined"),bounds(s.zeta(3),s.pi)):
    print(name,"bound as a fraction of all cubic fields",b.evalf(17))
a,b=Q(65,4),Q(65)
for A,B,j in [(a,b,17),(-2*a,a*a-4*b,257)]:
    delta=16*B**2*(A*A-4*B)
    assert delta==65**3 and (16*(A*A-3*B))**3/delta==j**3
assert Q(3,4)*Q(3,2)+Q(1,4)*Q(5,4)==Q(23,16)
assert Q(3,4)*2+Q(1,4)*Q(5,2)==Q(17,8)
assert Q(3,4)*Q(1,2)+Q(1,4)*Q(3,4)==Q(9,16)
print("Checked degree-two pair and cubic mixture constants.")
# Tangent at (0,1) on y^2=x^3-x+1.
disc=s.discriminant(x**3-x+1-(-x/2+t)**2,x)
assert disc.subs(t,1)==0 and s.diff(disc,t).subs(t,1)!=0
def order(word):
    d=g=1
    for e in word:
        g*=int(s.factorial(e))**d
        d*=e
    return g
assert list(map(order,[(2,2),(2,3),(3,2),(3,3)]))==[8,72,48,1296]
print("Checked a simple tangent example and four iterated wreath-product orders.")
print("These tests do not verify any asymptotic or general Selmer theorem.")
