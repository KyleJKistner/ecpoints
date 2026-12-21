"""Finite linear algebra for Nonabelian_Stability.tex, Python 3, no external packages."""
from itertools import product, combinations
from math import comb

def rref(M,p):
    B=[list(row) for row in M]
    piv=[]
    for c in range(len(B[0])):
        k=len(piv)
        i=next((i for i in range(k,len(B)) if B[i][c]%p),None)
        if i is None:continue
        B[k],B[i]=B[i],B[k]
        inv=pow(B[k][c],-1,p)
        B[k]=[(inv*x)%p for x in B[k]]
        for j in range(len(B)):
            if k!=j and B[j][c]:
                B[j]=[(x-B[j][c]*y)%p for x,y in zip(B[j],B[k])]
        piv.append(c)
    return B,piv

def transpose(M):
    return list(zip(*M))

def kernel(M,p):
    B,cols=rref(M,p)
    basis=[]
    for col in range(len(M[0])):
        if col in cols:continue
        v=[0]*len(M[0])
        v[col]=1
        for i,c in enumerate(cols):
            v[c]=(-B[i][col])%p
        basis.append(v)
    return basis

def line_reps(p,n):
    for i in range(n):
        for t in product(range(p),repeat=n-i-1):
            yield (0,)*i+(1,)+t

def op(v,mon,p,n):
    T=[[0]*len(mon) for _ in mon]
    for j,m in enumerate(mon):
        for i in range(n):
            u=list(m)
            if u[i]<p-1:
                u[i]+=1
                T[mon.index(tuple(u))][j]=v[i]
                u[i]-=1
            if u[i]:
                u[i]-=1
                T[mon.index(tuple(u))][j]=v[n+i]*m[i]*pow(2,-1,p)%p
    return T

def omega(x,y,p,n):
    return sum(x[n+i]*y[i]-x[i]*y[n+i] for i in range(n))%p

def verify(p,n):
    mon=list(product(range(p),repeat=n))
    d=len(mon)
    lines=list(line_reps(p,2*n))
    ops={v:op(v,mon,p,n) for v in lines}
    ker={v:kernel(B,p) for v,B in ops.items()}
    def rank(rows):
        return len(rref(rows,p)[1])
    for x in lines:
        assert len(ker[x])==d//p
        for parity in range(2):
            ix=[i for i,j in enumerate(mon) if sum(j)%2==parity]
            assert len(ix)==(d+(-1)**parity)//2
            dim=len(ix)-rank([list(transpose(ops[x]))[i] for i in ix])
            assert dim==(d//p+(-1)**parity)//2
    pairs=0
    for x,y in combinations(lines,2):
        if omega(x,y,p,n):
            assert rank(ker[x]+transpose(ops[y]))==d
            assert rank(ker[y]+transpose(ops[x]))==d
            pairs+=1
    # Check the local rank correction with v and z independent commuting shifts.
    if n>=2:
        x=(1,0)+(0,)*(2*n-2)
        y=(0,1)+(0,)*(2*n-2)
        e0=mon.index((0,)*n)
        j=transpose(ops[x])[e0]
        k=transpose(ops[y])[e0]
        assert rank(ker[x]+[j,k])==d//p+2
    print("p",p,"n",n,"dim D",d,"lines",len(lines),
          "ordered nonorthogonal pairs",pairs*2,"verified")

if __name__=="__main__":
    for p,n in [(3,1),(5,1),(7,1),(11,1),(3,2),(5,2)]:
        verify(p,n)
