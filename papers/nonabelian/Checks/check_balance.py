"""Exact symplectic Hall tests in small examples. Pure Python 3.10+."""
from itertools import combinations, product
from collections import Counter
from check_tensor import omega, line_reps
from check_class_two import bracket

def isotropic_sets(p,n,vs):
    # n <= 2. Test all vector lines and all isotropic planes.
    lines=list(line_reps(p,2*n))
    def perp(x):
        return frozenset(i for i,v in enumerate(vs) if not omega(x,v,p,n))
    perps={x:perp(x) for x in lines}
    for x in lines:
        yield frozenset(vs.index(tuple(a*b%p for b in x)) for a in range(1,p)),perps[x]
    if n==2:
        spaces=set()
        for x,y in combinations(lines,2):
            if not omega(x,y,p,n):
                plane=perps[x]&perps[y]
                assert len(plane)==p*p-1
                spaces.add(plane)
        assert len(spaces)==(p+1)*(p*p+1)
        for plane in spaces:
            yield plane,plane

def test(name,p,n,d,project,commute):
    A=list(product(range(p),repeat=d))
    vs=list(product(range(p),repeat=2*n))[1:]
    U,Z=Counter(),Counter()
    for h in A:
        v=project(h)
        if not any(v): continue
        for f in A:
            if commute(h,f):
                assert not omega(v,project(f),p,n)
                U[v]+=1
                Z[v]+=int(not any(project(f)))
    wt=[p*(p*p+1)*U[v]+2*(p-1)*Z[v] for v in vs]
    assert min(wt)>0
    failed=0
    total=0
    for space,orth in isotropic_sets(p,n,vs):
        left=sum(wt[i] for i in space)
        right=sum(wt)-sum(wt[i] for i in orth)
        failed+=int(left>right)
        total+=1
    print(name,"p",p,"tested",total,"failed",failed)
    assert failed==int(name=="3-leaf")

if __name__=="__main__":
    for p in [3,5]:
        for k in (1,2,3):
            test(str(k)+"-leaf",p,1,k+1,lambda v:v[:2],
                 lambda h,f:not any(bracket(h,f,p,True)))
        full=lambda v:v
        test("Heisenberg of order p^5",p,2,4,full,
             lambda h,f:omega(h,f,p,2)==0)
        test("free on four, rank-four quotient",p,2,4,full,
             lambda h,f:not any(bracket(h,f,p,False)))
        test("two Heisenbergs, joint central character",p,2,4,full,
             lambda h,f:all((h[i]*f[2+i]-h[2+i]*f[i])%p==0 for i in (0,1)))
        test("two Heisenbergs, one central character",p,1,4,lambda h:(h[0],h[2]),
             lambda h,f:all((h[i]*f[2+i]-h[2+i]*f[i])%p==0 for i in (0,1)))
