"""Tame height matrices without large rational multiples."""
from functools import lru_cache
from verify563 import check, equation, rational_add
from towers import generator


def section(P,l,m):
    x,y=P
    check(equation(x,y)==0,"point")
    b2,b4,b6,b8=5,-29,65,-129
    u=2*y+x+1
    @lru_cache(None)
    def w(i):
        if i<3: return [0,1,u][i]%l
        if i==3:
            return (3*x**4+b2*x**3+3*b4*x**2+3*b6*x+b8)%l
        if i==4:
            return u*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+10*b8*x*x+
                      (b2*b8-b4*b6)*x+b4*b8-b6*b6)%l
        j=i//2
        if i%2:
            return (w(j+2)*w(j)**3-w(j-1)*w(j+1)**3)%l
        return w(j)*pow(u,-1,l)*(w(j+2)*w(j-1)**2-w(j-2)*w(j+1)**2)%l
    check(w(m)==0,"reduction of multiple")
    return pow(-w(m-1)*w(m+1),-1,l)


def matrix(l):
    g,exps=generator(l,3)
    m=1+sum(1+((pow((x+1)**2+4*(x**3+x**2-15*x+16),(l-1)//2,l)+1)%l-1)
            for x in range(l))
    P,Q=(1,1),(4,4)
    check(rational_add(P,Q)==(-4,7),"sum")
    vals=[section(S,l,m) for S in (P,Q,(-4,7))]
    a,b,c=[(2*exps[x])%3 for x in vals]
    mat=(a,2*(c-a-b)%3,b)
    print("l, marking, point count, squared residues, matrix:",l,g,m,vals,mat)
    return mat


def verify(l,h):
    a,b,c=matrix(l)
    d,e,f=matrix(h)
    dets=[((x*a+y*d)*(x*c+y*f)-(x*b+y*e)**2)%3
          for x,y in ((1,0),(1,1),(1,2),(0,1))]
    check(all(dets),"singular direction")
    print("Pencil determinants:",dets)


if __name__=='__main__':
    for l,h in [(7,37),(19,73),(541,1297)]:
        verify(l,h)
