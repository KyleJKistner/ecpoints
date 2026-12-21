"""Finite arithmetic and matrix checks for the three-direction extension.

Uses only standard Python. All transcendental comparisons have rational
error bounds. The external theorems and Selmer identifications are separate
mathematical inputs, discussed in the accompanying note.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, factorial, isqrt
import unittest

N=18097
P,Q,R=(-4,2),(-1,4),(0,2)
b2,b4,b6=5,-19,25
b8=(b2*b6-b4**2)//4


def prime(p):
    return p>1 and all(p%k for k in range(2,isqrt(p)+1))


def curve(x,y):
    return y*y+x*y+y-x**3-x*x+10*x-6


def trace(p):
    if p==2:
        return 2-sum(curve(x,y)%2==0 for x,y in product((0,1),repeat=2))
    arr=[-1]*p
    arr[0]=0
    for i in range(1,(p+1)//2):
        arr[(i*i)%p]=1
    return -sum(arr[((4*i+b2)*i*i+2*b4*i+b6)%p] for i in range(p))


def add(A,B,p=None):
    if A is None:return B
    if B is None:return A
    x,y=A
    u,v=B
    mod=lambda x:x%p if p else x
    if x==u:
        if mod(y+v+x+1)==0:return None
        a,b=3*x*x+2*x-10-y,2*y+x+1
    else:
        a,b=v-y,u-x
    assert p or a%b==0
    slope=mod(a*pow(b,-1,p)) if p else a//b
    t=mod(slope*slope+slope-1-x-u)
    return t,mod(-t-1-slope*(t-x)-y)


def mul(A,n,p):
    A=A[0]%p,A[1]%p
    B=None
    while n:
        if n%2:
            B=add(B,A,p)
        A=add(A,A,p)
        n//=2
    return B


def coefficients(maximum):
    a=[0,1]
    for n in range(2,maximum+1):
        p=next((l for l in range(2,isqrt(n)+1) if n%l==0),n)
        if n==p:
            a.append(trace(n))
        else:
            m=n//p
            a.append(a[p]*a[m]-(p*a[m//p] if m%p==0 else 0))
    return a


S=10**20
pi1,pi2=F(31415926535,10**10),F(31415926536,10**10)


def fl(x):
    return x.numerator//x.denominator


def ce(x):
    return -fl(-x)


def trig(u):
    j=min(u%27,(-u)%27)
    x1,x2=2*pi1*j/27,2*pi2*j/27
    def partial(x,m):
        return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(m+1))
    return fl(S*partial(x2,13)),ce(S*partial(x1,14))


def c_bounds():
    D=10**10
    k=isqrt(N*D*D)
    return 2*pi1*D/(k+1), 2*pi2*D/k


def exp_bounds(x1,x2):
    assert 0<x1<x2<1
    def poly(x,n):return sum((-x)**i/factorial(i) for i in range(n+1))
    return fl(S*poly(x2,7)),ce(S*poly(x1,8))


def intervals(a):
    c1,c2=c_bounds()
    lo,hi=exp_bounds(c1/27,c2/27)
    q1,q2=S,S
    rows=[[0,0] for _ in range(27)]
    for n,b in enumerate(a[1:],1):
        q1=q1*lo//S
        q2=-((-q2*hi)//S)
        l,r=sorted((b*q1,b*q2))
        rows[n%27][0]+=l//n
        rows[n%27][1]+=-((-r)//n)
    # Error at most 4 q^(N+1)/(1-q) on F(z)-F(z').
    tail=4*F(q2,S)*F(hi,S-hi)
    cosine=[trig(i) for i in range(27)]
    for i in range(9):
        t=pow(4,i,27)
        u=-pow(t*N,-1,27)
        L,U=0,0
        for j,row in enumerate(rows):
            c,d=cosine[j*t%27],cosine[j*u%27]
            products=[x*y for x,y in product(row,(c[0]-d[1],c[1]-d[0]))]
            L+=min(products)
            U+=max(products)
        yield F(L,S*S)-tail,F(U,S*S)+tail


def third_moment(a,h=200):
    """Lower bound for c/log(1+1/h)^3 times the order-three Mellin integral."""
    c1,c2=c_bounds()
    left,right=fl(c1*S),ce(c2*S)
    j,total=0,0
    H=2**40
    while left<200*S:
        lo=S-((right+H-1)//H)
        hi=-((-S*S*H)//(S*H+left))
        for _ in range(40):
            lo=lo*lo//S
            hi=-((-hi*hi)//S)
        L=U=S
        for n,b in enumerate(a[1:],1):
            L=L*lo//S
            U=-((-U*hi)//S)
            if b>0 and j:
                total+=(3*j*j-3*j+1)*(b*L//n)
            elif b<0:
                total+=(3*j*j+3*j+1)*(b*U//n)
        left=(h+1)*left//h
        right=-((-(h+1)*right)//h)
        j+=1
    assert j<10000 and left>=200*S
    # c>0.046. For n>1000 we use q_0<1/1.046,
    # q_j/q_0 <= (1+0.046/h)^-j. For j past the cutoff,
    # c t_j >=200 and the next increments are >=1.
    assert c1>F(46,1000) and h==200 and len(a)>1000
    r=F(1000*h,1000*h+46)**1001
    assert r<F(4,5)
    # sum_{j>=0} (3j^2+3j+1) r^j=(1+4r+r^2)/(1-r)^3.
    assert 2*F(1000,1046)**1001 * F(1046,46)*6*125<F(1,2)
    assert 4*F(1,2)**200 * 3*(10001**2)*12<F(1,2)
    return total//S-1


def tame_value(m,point,p):
    x,y=point
    @lru_cache(None)
    def psi(i):
        if i<2:return i
        if i==2:return (2*y+x+1)%p
        if i==3:return (3*x**4+b2*x**3+3*b4*x*x+3*b6*x+b8)%p
        if i==4:return psi(2)*(2*x**6+b2*x**5+5*b4*x**4+10*b6*x**3+10*b8*x*x
                         +(b2*b8-b4*b6)*x+b4*b8-b6*b6)%p
        n=i//2
        if i%2:
            return (psi(n+2)*psi(n)**3-psi(n-1)*psi(n+1)**3)%p
        return psi(n)*pow(psi(2),-1,p)*(psi(n+2)*psi(n-1)**2-psi(n-2)*psi(n+1)**2)%p
    assert psi(m)==0
    return -pow(psi(m-1)*psi(m+1),-1,p)%p


def matrix(p):
    m=p+1-trace(p)
    assert p%3==1 and m%3
    pts=[P,Q,R,add(P,(-1,-4)),add(P,R),add(Q,R)]
    assert all(curve(*X)==0 for X in pts)
    vals=[tame_value(m,X,p) for X in pts]
    eps=next(t for t in range(2,p) if t**3%p==1)
    chars={1:0,eps:1,eps*eps%p:2}
    x,y,z,s,t,u=[chars[pow(v,(p-1)//3,p)] for v in vals]
    A=[[x,(s-x-y)%3,(x+z-t)%3],[(s-x-y)%3,y,(y+z-u)%3],[(x+z-t)%3,(y+z-u)%3,z]]
    return A,vals


def mm(A,B):
    return [[sum(x*y for x,y in zip(r,c))%3 for c in zip(*B)] for r in A]


def plus(*matrices):
    return [[sum(v)%3 for v in zip(*rows)] for rows in zip(*matrices)]


def det(A):
    (a,b,c),(d,e,f),(g,h,i)=A
    return (a*e*i+b*f*g+c*d*h-a*f*h-b*d*i-c*e*g)%3


def inv(A):
    d=det(A)
    assert d!=0
    return [[d*(A[(j+1)%3][(i+1)%3]*A[(j+2)%3][(i+2)%3]-
                A[(j+1)%3][(i+2)%3]*A[(j+2)%3][(i+1)%3])%3 for j in range(3)] for i in range(3)]


I=[[1,0,0],[0,1,0],[0,0,1]]
B=[[0,0,1],[0,1,1],[1,1,0]]
C=[[0,1,0],[1,2,2],[0,2,2]]


def directions(A,B,C):
    for x,y,z in product(range(3),repeat=3):
        if next((s for s in (x,y,z) if s),0)!=1:
            continue
        yield det(plus(*([A]*x+[B]*y+[C]*z)))


def mixed(U,V):
    return plus(mm(U,mm(U,V)),mm(U,mm(V,U)),mm(V,mm(U,U)))


def matrix_cases():
    return [(I,B,C),(I,B,mm(B,B))]


class TripleChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.a=coefficients(10000)

    def test_curve(self):
        self.assertTrue(prime(N))
        self.assertEqual(-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6,N)
        self.assertEqual(-b2**3+36*b2*b4-216*b6,-8945)
        self.assertEqual(pow(8945,(N-1)//2,N),N-1)
        self.assertEqual(N%3,1)
        self.assertEqual((trace(2),trace(3)),(-1,-1))
        for p,q in [(2,3),(3,2),(5,2),(7,3)]:
            self.assertTrue(all((x*x-trace(q)*x+q)%p for x in range(p)))
        for X in (P,Q,R):
            self.assertEqual(curve(*X),0)
        for p,m,row in [(19,24,[(13,5),(13,0),(13,0)]),
                        (41,51,[None,None,(31,19)]),(43,42,[None,(22,38),(22,25)])]:
            self.assertEqual(p+1-trace(p),m)
            self.assertEqual([mul(X,m//3,p) for X in (P,Q,R)],row)

    def test_real_period(self):
        def machin(n):
            series=lambda x,l:sum(F((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(l))
            return 16*series(5,n)-4*series(239,n+1)
        self.assertTrue(pi1<machin(10)<machin(11)<pi2)
        self.assertTrue(all(abs(v)<=2*n for n,v in enumerate(self.a)))
        data=[-1,1,-1,-1,1,0,-1,1,1]
        for (L,U),x in zip(intervals(self.a),data):
            self.assertTrue(F(1854*x-1,1000)<L<=U<F(1854*x+1,1000))
        self.assertEqual([sum(comb(i,k)*x for i,x in enumerate(data)) for k in range(4)],[0,9,36,74])

    def test_order_three(self):
        bound=third_moment(self.a[:1001])
        print('scaled Mellin third moment lower bound',bound)
        self.assertGreater(bound,0)

    def test_pencils(self):
        for i,(A,T,V) in enumerate(matrix_cases()):
            self.assertEqual(len(list(directions(A,T,V))),13)
            self.assertTrue(all(directions(A,T,V)))
            if i==0:
                self.assertNotEqual(det(mixed(T,V)),0)
            else:
                self.assertEqual(mm(T,V),mm(V,T))


    def test_examples(self):
        data={
            61:(77,13,[14,34,60,52,20,47],[1,2,1,0,2,0]),
            139:(154,42,[96,57,49,49,11,112],[2,0,2,0,2,2]),
            337:(352,128,[316,158,4,79,253,295],[2,0,0,1,0,2]),
            73:(74,8,[70,8,16,25,50,16],[0,2,1,0,0,2]),
            109:(127,45,[89,102,108,84,66,100],[2,0,2,2,1,0]),
            223:(236,39,[146,2,127,19,217,36],[1,1,1,0,1,2])
        }
        self.assertEqual([add(P,(-1,-4)),add(P,R),add(Q,R)],[(6,11),(3,-6),(2,-1)])
        for p,(m,eps,units,row) in data.items():
            self.assertTrue(prime(p))
            self.assertEqual(p+1-trace(p),m)
            self.assertEqual(next(t for t in range(2,p) if pow(t,3,p)==1),eps)
            M,v=matrix(p)
            self.assertEqual(v,units)
            self.assertEqual([M[i][j] for i in range(3) for j in range(i,3)],row)
        for k,triple in enumerate(((61,139,337),(73,109,223))):
            D,E,F0=(matrix(l)[0] for l in triple)
            self.assertTrue(all(directions(D,E,F0)))
            self.assertEqual(mm(inv(D),D),I)
            U,V=mm(E,inv(D)),mm(F0,inv(D))
            if k==0:
                self.assertEqual(mixed(U,V),[[1,1,0],[0,1,0],[0,1,1]])
            else:
                self.assertEqual(mm(U,V),mm(V,U))

    def test_exhaustive_ternary(self):
        sym=[[[a,b,c],[b,d,e],[c,e,f]] for a,b,c,d,e,f in product(range(3),repeat=6)]
        self.assertEqual(sum(bool(det(T)) for T in sym),468)
        candidates=[T for T in sym if det(T) and det(plus(T,I)) and det(plus(T,I,I))]
        self.assertEqual(len(candidates),192)
        counts=[0,0]
        for T,V in product(candidates,repeat=2):
            if all(directions(I,T,V)):
                if mm(T,V)==mm(V,T):
                    counts[0]+=1
                else:
                    self.assertNotEqual(det(mixed(T,V)),0)
                    counts[1]+=1
        self.assertEqual(counts,[3456,3456])
        self.assertEqual(F(468*3456,729**3),F(6656,1594323))


if __name__=='__main__':
    unittest.main()
