"""Finite local test of the cup order, compact subtraction and transpose.
Python 3.10+. No arithmetic duality or global Galois realization is inferred.
"""
from itertools import product

P = 5
R = list(product(range(P), repeat=2))
zero, one, t = (0, 0), (1, 0), (0, 1)
def plus(a,b):
    return ((a[0]+b[0])%P, (a[1]+b[1])%P)
def neg(a):
    return (-a[0]%P,-a[1]%P)
def minus(a,b):
    return plus(a,neg(b))
def prod(a,b):
    return (a[0]*b[0]%P,(a[0]*b[1]+a[1]*b[0])%P)
def scale(n,a):
    return (n*a[0]%P,n*a[1]%P)
def star(a):
    return a[0],-a[1]%P
def pair(x,y):
    return minus(prod(x[0],star(y[1])),prod(x[1],star(y[0])))
G = list(product(range(20),range(P)))
F, I = (1,0),(0,1)
def op(g,h):
    return ((g[0]+h[0])%20,(g[1]+h[1])%P)
def act(g,x):
    return scale(pow(2,g[0],P),x[0]),scale(pow(3,g[0],P),x[1])
def sub(x,y):
    return minus(x[0],y[0]),minus(x[1],y[1])
def mul(n,x):
    return scale(n,x[0]),scale(n,x[1])
indices = list(product(range(2),repeat=2))
def mat(f):
    return tuple(tuple(f(i,j) for j in range(2)) for i in range(2))
def transpose(A):
    return mat(lambda i,j: A[j][i])
def adj(A):
    return mat(lambda i,j: star(A[j][i]))
def combine(f,A,B):
    return mat(lambda i,j: f(A[i][j],B[i][j]))
def mm(A,B):
    return mat(lambda i,j: plus(prod(A[i][0],B[0][j]),prod(A[i][1],B[1][j])))
def check(b):
    if not b:
        raise ValueError("A local identity failed")

# The test is normalized by the ordered two-cycle [F|I] - [I|F].
# It kills scalar coboundaries since G is abelian and the action is trivial.
def trace(z):
    return minus(z[F,I],z[I,F])
check(op(F,I)==op(I,F))
check(trace({(F,I):one,(I,F):zero})==one)
check(all(sub(act(F,w),w)!=(zero,zero) for w in product(R,R) if w!=(zero,zero)))
U = [((2,1),(3,1)),((1,4),(4,3))]
x = {(i,g):sub(act(g,U[i]),U[i]) for i in range(2) for g in G}
for g,h in product(G,G):
    for i in range(2):
        check(sub(x[i,op(g,h)],x[i,g])==act(g,x[i,h]))
Z0 = (((1,0),(1,2)),((1,3),(2,0)))
delta = ((zero,t),(neg(t),zero))
Z1 = combine(plus,Z0,delta)
answer = mat(lambda i,j:zero)
for e,Z in enumerate([Z0,Z1]):
    check(Z==adj(Z))
    sign = 2*e-1
    psi = {g:(2*g[0]+sign*g[1])%P for g in G}
    edge = {(g,h):scale(psi[g]*h[0],one) for g,h in product(G,G)}
    check(trace(edge)==scale(-sign,one))
    print("Mark",e,"has edge invariant",trace(edge),"in F5[t]/t^2")
    b = {(i,j,g):plus(pair(U[i],x[j,g]),scale(g[0],Z[i][j]))
         for i,j in indices for g in G}
    results = {}
    for i,j in indices:
        for g in G:
            check(star(b[j,i,g])==plus(b[i,j,g],pair(x[i,g],x[j,g])))
        rem = {}
        cap = {(g,h):scale(psi[g],b[i,j,h]) for g,h in product(G,G)}
        for g,h in product(G,G):
            gh = op(g,h)
            check((psi[g]+psi[h]-psi[gh])%5==0)
            check(plus(minus(b[i,j,h],b[i,j,gh]),b[i,j,g])==pair(x[i,g],act(g,x[j,h])))
            # Local variation from -d(u), paired with the second class.
            val = pair(mul(psi[g],act(g,U[i])),act(g,x[j,h]))
            rem[g,h] = minus(val,cap[g,h])
            check(rem[g,h]==scale(-psi[g]*h[0],Z[i][j]))
        # All g, h and the two generators in the third position.
        for g,h,k in product(G,G,(F,I)):
            lhs = pair(mul(-psi[g],act(g,x[i,h])),act(op(g,h),x[j,k]))
            rhs = plus(minus(cap[h,k],cap[op(g,h),k]),minus(cap[g,op(h,k)],cap[g,h]))
            check(lhs==rhs)
        results[i,j]=trace(rem)
    answer=combine(plus,answer,mat(lambda i,j:results[i,j]))
check(answer==delta and adj(answer)==answer)
M=transpose(answer)
check(M!=answer and M==transpose(combine(minus,Z1,Z0)))
print("Matrix in dual bases",M)
# Exhaust all 625 lifts of the identity to GL_2(R).
for a,b,c,d in product(range(P),repeat=4):
    V=(((1,a),(0,b)),((0,c),(1,d)))
    check(mm(mm(adj(V),M),V)==M)
V=(((1,1),zero),(zero,one))
check(mm(mm(adj(V),Z0),V)!=Z0)
print("Passed all 625 basis changes on the socle and a countertest off it.")

