"""Check the exact density formula against counts of pairs of symmetric forms."""
from fractions import Fraction as Q
from math import comb
from itertools import product
from collections import Counter
from verify563 import check


def formula(q,d):
    def series(q0, coefficient):
        # Product of 1/(1-coefficient*q^(-2i)*z^2), times 1/(1-q0*z).
        s=[Q(0)]*(d+1)
        b=Q(1)
        for j in range(d+1):
            if j>0 and j%2==0:
                b=b*coefficient/(1-Q(1,q**j))
            s[j]=(s[j-1]*q0 if j else 0)+(b if j%2==0 else 0)
        return s
    W=series(q,1)
    U=series(1,Q(1,q))
    R=W.copy()
    for _ in range(q):
        for i in range(1,d+1):
            R[i]-=sum(U[j]*R[i-j] for j in range(1,i+1))
    prob=Q(1)
    for j in range(1,d+1,2):
        prob*=1-Q(1,q**j)
    result=[]
    for j in range(q+1):
        result.append(Q(q+1,q+1-j)*prob*comb(q,j)*R[d]/W[d])
        R=[sum((U[k]*R[i-k] for k in range(1,i+1)),Q(0)) for i in range(d+1)]
    result.append(1-sum(result))
    return result


def brute(q,d):
    mats=list(product(range(q),repeat=d*(d+1)//2))
    def det(m):
        if d==1:
            return m[0]
        if d==2:
            a,b,c=m
            return a*c-b*b
        if d==3:
            a,b,c,x,y,z=m
            return a*x*z+2*b*c*y-a*y*y-x*c*c-z*b*b
        raise ValueError
    singular={m for m in mats if det(m)%q==0}
    counts=Counter()
    for A,B in product(mats,repeat=2):
        k=(A in singular)+(B in singular)
        for i in range(1,q):
            k+=tuple((a+i*b)%q for a,b in zip(A,B)) in singular
        counts[k]+=1
    return [Q(counts[i],len(mats)**2) for i in range(q+2)]


if __name__=="__main__":
    for q,d in ((3,1),(3,2),(5,2),(3,3)):
        v=formula(q,d)
        check(v==brute(q,d),"distribution check")
        print("q,d =",q,d,"probabilities",', '.join(map(str,v)))
    for q in (3,5,7,11):
        for d in range(1,13):
            v=formula(q,d)
            check(all(t>=0 and (t*q**(d*(d+1))).denominator==1 for t in v),
                  "nonnegative integer counts")
    print("Finite-field checks passed.")
