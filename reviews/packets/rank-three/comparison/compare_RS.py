"""Check the comparison with Rubin and Silverberg, Corollary 3.5.
Separate from the independent referee's tests. Python 3 with SymPy.
Reference: https://arxiv.org/pdf/math/0010056#page=6
Run without -O.
"""
import sympy as S
if not __debug__:
    raise RuntimeError('Run without -O')

x,z,m,n,h,k,b,c,u = S.symbols('x z m n h k b c u')
def eq(lhs, rhs):
    # Equality of rational functions over Q.
    assert S.cancel(lhs-rhs) == 0

def f(x,h,k):
    return x*(x+k**2)**2+h**4*(9*x+k**2)**2
def F(z,h,k):
    return z**2*(z**2-9*h**2)**2 - (k/h)**2*(z**2-h**2)**2

# Both models in the manuscript, including the normalizations.
eq(f(x,3,S.Integer(30)), (x+36)*(x+225)*(x+8100))
eq(F(z,S.Integer(3),S.Integer(30)),(z**2-225)*(z**2-36)*(z**2-1))
a1,a2,a3=n*(m+n)*(m+2*n),m*(m+n)*(2*m+n),m*n*(n-m)
H=m*n*(m+n)
K=H*(n-m)*(m+2*n)*(2*m+n)
eq(a1*a2*a3,H*K)
eq(f(x,H,K), (x+(a1*a2)**2)*(x+(a1*a3)**2)*(x+(a2*a3)**2))
eq(F(z,H,K), (z**2-a1**2)*(z**2-a2**2)*(z**2-a3**2))
print('Fixed and varying models match')

x0=k**2/3
B=8*k**2*(k**2+27*h**4)/3
C=16*k**4*(k**2+27*h**4)/27
eq(f(x+x0,h,k), x**3+B**2/(4*C)*x**2+B*x+C)
eq(C/B,2*k**2/9)
eq(B**3/C**2-54,1458*h**4/k**2)
# In Corollary 3.5 the twist is g times the square of y.
g=-b*c*(2*u**6+(18*c**2-b**3)*u**4+(54*c**4+2*b**3*c**2)*u**2+54*c**6-b**3*c**4)
P1=(-(u**2+3*c**2)/(2*b*c), 1/(4*b**2*c**2))
P2=((c*g-b**4*u**2*(u**2-c**2)**2)/(4*b**2*c*u**2*(u**2+3*c**2)**2),
    (c*g+3*b**4*u**2*(u**2-c**2)**2)/(8*b**3*c*u**3*(u**2+3*c**2)**3))
for X,Y in (P1,P2):
    eq(X**3+b**2/(4*c)*X**2+b*X+c, g*Y**2)
eq(S.diff(P2[0],u)/P2[1], 3*c/u*S.diff(P1[0],u)/P1[1])
print('Corollary 3.5 and differential ratio verified')
def sub(expr):
    return S.factor(expr.subs({u:3*h*c/z}).subs({b:B,c:C}))
D=F(z,h,k)
lam=4*B**2*C**2*h**2*k**2/z**3
eq(sub(g),lam**2*D)
def transport(P):
    return (S.factor(sub(P[0])+x0),S.factor(lam*sub(P[1])))
Q=(-h**2*k**2/z**2,h**2*k**2/z**3)
R=(-k**2*(z-h)**2/(z+3*h)**2,8*h**2*k**2/(z+3*h)**3)
for X,Y in (Q,R):
    eq(f(X,h,k),D*Y**2)
for X,Y in zip(transport(P1),Q): eq(X,Y)
eq(S.diff(Q[0],z)/Q[1], 2)
eq(S.diff(R[0],z)/R[1], 1-z/h)
print('The two sextics differ by a square and the first point maps to Q')
# A direct group law check. On D y^2 = f(x) the sum of the three
# intersecting x coordinates is D*slope^2 minus the x^2 coefficient.
A=2*k**2+81*h**4
def add(P,T):
    x1,y1=P
    x2,y2=T
    if P==T:
        slope=S.factor(S.diff(f(x,h,k),x).subs(x,x1)/(2*D*y1))
    else:
        slope=S.factor((y2-y1)/(x2-x1))
    x3=S.factor(D*slope**2-A-x1-x2)
    y3=S.factor(-y1+slope*(x1-x3))
    return x3,y3
T=add(R,R)
for X,Y in zip(transport(P2),add(Q,(T[0],-T[1]))): eq(X,Y)
print('The second point maps to Q - 2R, exactly')
