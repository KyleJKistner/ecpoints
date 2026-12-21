"""Independent exact finite checks of selected inputs in the revised paper.

This script tests finite computations only. It does not sample number
fields and does not test the analytic sampling theorem.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod

def multiply(a, b):
    x, y, z, t = a
    u, v, w, s = b
    return tuple(i % 3 for i in (x*u+y*w, x*v+y*s, z*u+t*w, z*v+t*s))

def determinant(a):
    x, y, z, t = a
    return (x*t-y*z) % 3

def width(a):
    x, y, z, t = a
    return 2 if a == (1,0,0,1) else int(((x-1)*(t-1)-y*z) % 3 == 0)

def cubic():
    for p, expected in [(3,4),(5,8)]:
        assert 1+sum((y*y-x**3+x) % p == 0 for x,y in product(range(p),repeat=2)) == expected
    G=[a for a in product(range(3), repeat=4) if determinant(a)]
    I=(0,2,1,0)
    N=[a for a in G if multiply(a,I) in (multiply(I,a),multiply((0,1,2,0),a))]
    U=[a for a in G if (a[0],a[2])==(1,0)]
    for group, counts in [(G,(15,8,1)),(N,(7,0,1)),(U,(0,2,1))]:
        assert all(multiply(a,b) in group for a,b in product(group, repeat=2))
        K=[a for a in group if determinant(a)==1]
        z=tuple(sum(width(a)==j for a in K) for j in range(3))
        assert z==counts
        print('Image order',len(group),'determinant kernel',len(K),'counts at widths 0, 1, 2',z)
    f=(0,1,1,1)
    def power(a,n):
        x=(1,0,0,1)
        for _ in range(n):
            x=multiply(a,x)
        return x
    assert power(f,4)==(2,0,0,2) and power(f,8)==(1,0,0,1)

def split():
    states=0
    for p in [3,5,7]:
        def g(j):
            return prod(1-Q(1,p**i) for i in range(1,j+1))
        def gaussian(n,y):
            return prod(Q(p**(n-i)-1,p**(y-i)-1) for i in range(y))
        def a(j):
            return Q(1,p)**j
        for n,t in product(range(6),range(5)):
            def weight(r,y):
                s=r+t-n+y
                return a((r+t)*(r+y))/(g(r)*g(s))
            for r in range(8):
                total=0
                for y in range(n+1):
                    s=r+t-n+y
                    if s<0: continue
                    states+=1
                    w=weight(r,y)
                    total+=gaussian(n,y)*w
                    x=(1-a(r))*(1-a(s))
                    z=a(r+s+n+1)
                    h=(p-1)*a(r+y)*(1-a(s))
                    u=(p-1)*a(s+n-y)*(1-a(r))
                    k=(p-1)*z
                    hy=(p**y-1)//(p-1)
                    en=(p**(n-y)-1)//(p-1)
                    exchange=hy*en*(p-1)**2*a(r+s+n)
                    assert x+u*en==(1-a(r))*(1-a(r+t))
                    assert z+k*hy==a(2*r+t+1)
                    assert x+z+(h+k)*hy+(u+k)*en+exchange<=1
                    if r and s:
                        assert w*x==weight(r-1,y)*a(r+s+n-1)
                    if y and s:
                        assert w*h==weight(r,y-1)*(p-1)*a(r+s+n)
                    if en and r:
                        assert w*u==weight(r-1,y+1)*(p-1)*a(r+s+n)
                assert total==a(r*(r+t))/(g(r)*g(r+t))
    print('Split chain states checked with exact fractions',states)

if __name__=='__main__':
    cubic()
    split()

