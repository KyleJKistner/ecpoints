"""Exact modular symbol products for two cyclic fields with p=3."""
from verify563 import symbols, integral, check, N, isqrt


def norm(vec):
    """Norm of sum vec[j] * zeta**j for a primitive 3-power root."""
    q=len(vec)
    k=q//3
    n=2*k
    # Reduce X^(2k) + X^k + 1 to zero.
    rows=[[vec[(i-j)%q]-vec[(i+n-j)%q] if i<k else
           vec[(i-j)%q]-vec[(i+k-j)%q] for j in range(n)] for i in range(n)]
    # Bareiss determinant
    denom=1
    sign=1
    for b in range(n-1):
        i=next((i for i in range(b,n) if rows[i][b]),None)
        if i is None:
            return 0
        if i!=b:
            rows[i],rows[b]=rows[b],rows[i]
            sign*=-1
        d=rows[b][b]
        for i in range(b+1,n):
            for j in range(b+1,n):
                val=d*rows[i][j]-rows[i][b]*rows[b][j]
                check(val%denom==0,"exact division in determinant")
                rows[i][j]=val//denom
        denom=d
    return sign*rows[-1][-1]


def generator(l,q):
    check(l>2 and l!=N and all(l%d for d in range(2,isqrt(l)+1)), "prime")
    check((l-1)%q==0, "conductor")
    k=1+sum(1+((pow((x+1)**2+4*(x**3+x**2-15*x+16),(l-1)//2,l)+1)%l-1)
            for x in range(l))
    check(k%3, "local condition")
    g=3 if l==7 else next(j for j in range(2,l) if pow(j,(l-1)//3,l)!=1)
    exps={pow(g,j*(l-1)//q,l): j for j in range(q)}
    return g,[None]+[exps[pow(t,(l-1)//q,l)] for t in range(1,l)]


def projected(m,l,h,q):
    g,x=generator(l,q)
    g2,y=generator(h,q)
    print("Primes",l,h,"with markings",g,g2,"and q =",q)
    u=[0]*q
    v=[0]*q
    w=[[0]*q for _ in range(q)]
    for i in range(1,l):
        u[x[i]]+=integral(m,i,l)
    for i in range(1,h):
        v[y[i]]+=integral(m,i,h)
    for i in range(1,l*h):
        if i%l and i%h:
            w[x[i%l]][y[i%h]]+=integral(m,i,l*h)
    check(all(z%2==0 for z in u+v+sum(w,[])),"paired representatives")
    return u,v,w


def norms(m,l,h,q):
    u,v,w=projected(m,l,h,q)
    j=3
    full=1
    while j<=q:
        entries=[]
        for a,b in [(1,b) for b in range(j)]+[(a,1) for a in range(0,j,3)]:
            t=[0]*j
            if a*b:
                for x in range(q):
                    for y in range(q):
                        t[(x*a+y*b)%j]+=w[x][y]//2
            else:
                for x,z in enumerate(u if a else v):
                    t[x%j]+=z//2
            f=norm(t)
            entries.append(f)
            full*=f
        print("Order",j,"orbit norms:",entries if q<=9 else str(len(entries))+" orbits")
        check(all(f%9==0 and f%27 for f in entries), "minimal valuations")
        j*=3
    if q<=9: print("Relative product",full)
    return full


if __name__=="__main__":
    m=symbols(1)
    check(norms(m,7,37,3)==4*3**8,"first layer")
    for l,h,q,r in ((19,73,9,32),(541,1297,27,104)):
        product=norms(m,l,h,q)
        check(product%3**r==0 and product%3**(r+1)!=0,"valuation")
        print("Verified valuation",r)

