#!/usr/bin/env python3
"""Compare the full family with Rubin--Silverberg (2001), Corollary 3.5.

Input is algebraic formulae only. Run with Python 3.11+ and SymPy 1.14,
with assertions enabled. The variable t in the last part is z/h and
K = k^2/h^4. The normalization requires h*k != 0.
"""
import sympy as S
from math import prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

m,n,z,x = S.symbols("m n z x")
a,b,c = n*(m+n)*(m+2*n), m*(m+n)*(2*m+n), m*n*(n-m)
h = m*n*(m+n)
k = h*(n-m)*(m+2*n)*(2*m+n)
w = 8*m**4*n**4*(m-n)**2*(m+n)**4*(m+2*n)**2*(2*m+n)**2
assert S.expand(a*b*c-h*k)==0
assert S.expand(w-8*h**2*k**2)==0
f = prod(x+j**2 for j in [a*b,b*c,c*a])
F = prod(z**2-j**2 for j in [a,b,c])
assert S.expand(f-x*(x+k**2)**2-h**4*(9*x+k**2)**2)==0
assert S.expand(h**2*F-h**2*z**2*(z**2-9*h**2)**2+k**2*(z**2-h**2)**2)==0
print("Family normal forms verified.")
fixed = {m:1,n:2}
assert [j.subs(fixed)/2 for j in [a,b,c,h]]==[15,6,1,3]
assert k.subs(fixed)/4==30
assert S.expand(f.subs(fixed).subs(x,16*x)/16**3-(x+36)*(x+225)*(x+8100))==0
assert S.expand(F.subs(fixed).subs(z,2*z)/2**6-(z**2-225)*(z**2-36)*(z**2-1))==0
print("Fixed curve is the (1,2) specialization after scaling.")

# Set z=h*t, x=h^4*X and y=h^3*Y in F(z)y^2=f(x).
K,t,X,U,T = S.symbols("K t X U T")
f = X*(X+K)**2+(9*X+K)**2
F = t**2*(t**2-9)**2-K*(t**2-1)**2
A = K/3
C = S.factor(f.subs(X,A))
B = S.factor(S.diff(f,X).subs(X,A))
assert S.cancel(f.subs(X,T+A)-(T**3+B**2*T**2/(4*C)+B*T+C))==0
assert S.cancel(B-9*C/(2*K))==0
assert S.factor(B**3-54*C**2)!=0
print("Translation and rational 3-isogeny model verified, with B =",B,"and C =",C)
g = -B*C*(2*U**6+(18*C**2-B**3)*U**4+(54*C**4+2*B**3*C**2)*U**2+54*C**6-B**3*C**4)
s = 4*B**2*C**2*K/t**3
u = 3*C/t
assert S.cancel(g.subs(U,u)-s**2*F)==0
Q = (-K/t**2,K/t**3)
R = (-K*(t-1)**2/(t+3)**2,8*K/(t+3)**3)
P1 = (A-(u**2+3*C**2)/(2*B*C),s/(4*B**2*C**2))
assert all(S.cancel(u-v)==0 for u,v in zip(P1,Q))
P2 = (S.factor(A+(C*s**2*F-B**4*u**2*(u**2-C**2)**2)/(4*B**2*C*u**2*(u**2+3*C**2)**2)),
      S.factor(s*(C*s**2*F+3*B**4*u**2*(u**2-C**2)**2)/(8*B**3*C*u**3*(u**2+3*C**2)**3)))
for X1,Y1 in (Q,R,P2):
    assert S.cancel(F*Y1**2-f.subs(X,X1))==0

def add(P,V):
    a,b = P
    c,d = V
    slope = S.diff(f,X).subs(X,a)/(2*F*b) if P==V else (d-b)/(c-a)
    m = S.factor(slope)
    x3 = S.factor(F*m**2-(2*K+81)-a-c)
    return x3,S.factor(m*(a-x3)-b)
Rminus = (R[0],-R[1])
Qminus2R = add(Q,add(Rminus,Rminus))
assert all(S.cancel(u-v)==0 for u,v in zip(P2,Qminus2R))
print("Rubin--Silverberg g(3C/t) = (4 B^2 C^2 K / t^3)^2 F.")
print("Their points map to Q and Q-2R. The displayed pair Q,R thus halves a difference.")
