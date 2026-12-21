#!/usr/bin/env python3
"""Independent verification of the finite descent in fixed.tex and family.tex.

Python 3.11+, SymPy 1.14. Run with python3 referee_check.py (without -O).
No external inputs. Do not import the manuscript's checkers. For every
local image, check isotropy under the crossed sum of Hilbert pairings.
Its codimension is then the number of independent generators. Use those
pairings, rather than ordinary annihilator bases, as local equations.
"""
from functools import reduce
from itertools import combinations, product
from math import prod
from operator import xor
import sympy as S

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")

def plus(items):
    return reduce(xor, items, 0)

def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in pivots:
                pivots[i] = v
                break
            v ^= pivots[i]
    return len(pivots)

def bit_at(a, i):
    return (a >> i) & 1

def evaluate(values, mask):
    return plus(a for i, a in enumerate(values) if bit_at(mask, i))

def split(a, p):
    assert a
    v = 0
    while a % p == 0:
        v += 1
        a //= p
    return v, a

def unitbit(a, p):
    c = pow(int(a), (p-1)//2, p)
    assert c == 1 or c == p-1
    return int(c != 1)

def local(a, p):
    # At odd p bits 0,1 are valuation and Legendre. At 2 bits 1,2
    # give the exponents of -1 and 5. Use p=-1 for infinity.
    if p == -1:
        return int(a < 0)
    v, u = split(int(a), p)
    if p == 2:
        return v % 2 + 2*[1,7,5,3].index(u % 8)
    return v % 2 + 2*unitbit(u, p)

def hilbert(a, b, p):
    if p == -1:
        return a*b
    if p == 2:
        return ((a & (b >> 2)) ^ ((a >> 1) & (b >> 1)) ^ ((a >> 2) & b)) & 1
    return ((a & (b >> 1)) ^ ((a >> 1) & b) ^ (int(p % 4 == 3) & a & b)) & 1

def pair(x, y, p):
    return hilbert(x[0], y[1], p) ^ hilbert(x[1], y[0], p)

def local_test(p, basis, cols):
    dim = {-1:1, 2:3}.get(p,2)
    assert len(basis) == dim == rank([a + 8*b for a,b in basis])
    assert all(not pair(x,y,p) for x in basis for y in basis)
    columns = [(x,0) for x in cols]+[(0,x) for x in cols]
    return [sum(pair(x,y,p) << j for j,y in enumerate(columns)) for x in basis]

def integer_basis(e, p, points):
    out = []
    mx = 0
    for x in points:
        differences = [x-y for y in e]
        if 0 in differences:
            differences[differences.index(0)] = prod(t for t in differences if t)
        assert local(prod(differences),p) == 0, (p,x,differences)
        out.append(tuple(local(x,p) for x in differences[:2]))
        if p > 0:
            mx = max(mx, *(split(y,p)[0] for y in differences))
    return out, mx

def torsion(i, diff, d):
    coords = [None if j==i else diff[i,j]^d for j in range(3)]
    coords[i] = plus(t for t in coords if t is not None)
    return tuple(coords[:2])

def to_mask(x, places):
    x = int(x)
    assert x != 0
    val = int(x < 0)
    x = abs(x)
    for j,p in enumerate(places[1:],1):
        v,x = split(x,p)
        val += (v%2)<<j
    assert x==1
    return val

def independent_in_kernel(rows, vectors, size):
    words = [a+(b<<size) for a,b in vectors]
    assert rank(words)==len(words)
    assert all((r & x).bit_count() % 2 == 0 for r in rows for x in words)
    block = [((a>>(size-6)) + ((b>>(size-6))<<6)) for a,b in vectors]
    assert rank(block)==len(block)
    return [(int(w%64),int(w//64)) for w in block]

def fixed():
    e = [-36, -225, -8100]
    small = [-1,2,3,5,7]
    u,v = 17,6
    slopes = [15,-15,6,-6,1,-1]
    signs = [-1,1,-1,1,1,1]
    primes = [(u-v*r)*s for r,s in zip(slopes,signs)]
    assert primes == [73,107,19,53,11,23] and all(S.isprime(x) for x in primes)
    places = small + primes
    d = prod(primes)
    assert d==1990016281 and all(local(d,p)==0 for p in small)
    t = S.Symbol("t")
    f = prod(t-r for r in slopes)
    sections = [(-8100,t,8100),(-900*(t-3)**2,t+9,64800)]
    qrm = []
    for num, den, y in sections:
        terms = [S.expand(num-den**2*r) for r in e]
        assert S.expand(prod(terms)-f*y**2)==0
        qrm.append(tuple(to_mask(d*int(term.subs(t,S.Rational(u,v))*v**2),places)
                         for term in terms[:2]))
    points = [[-225],[-36,-225,3],[-36,9],[-225,-2],[-36,-225]]
    base = []
    for p,xs in zip(small,points):
        basis, _ = integer_basis(e,p,xs)
        base += local_test(p, basis,[local(a,p) for a in places])
    for flip in (0,1):
        rows = list(base)
        cumulative = [rank(rows[:k]) for k in (1,4,6,8,10)]
        for i,p in enumerate(primes):
            cols = [local(a,p)^ (2*flip if a in primes and a!=p else 0) for a in places]
            # Check the direct integer root images for the seed.
            diff = {(j,k):local(e[j]-e[k],p) for j in range(3) for k in range(3) if j!=k}
            basis = [torsion(j,diff,plus(cols[5:])) for j in (0,1)]
            if not flip:
                assert basis==integer_basis([d*x for x in e],p,[d*e[0],d*e[1]])[0]
            rows += local_test(p,basis,cols)
            cumulative.append(rank(rows))
        dd = {(j,k):to_mask(e[j]-e[k],places) for j in range(3) for k in range(3) if j!=k}
        vectors = [torsion(j,dd,to_mask(d,places)) for j in (0,1)]+qrm
        fifth = (to_mask(6*primes[0]*primes[5],places),to_mask(15*primes[0]*primes[2],places))
        assert fifth==(1062,172)
        val = independent_in_kernel(rows,vectors+[fifth],11)
        assert val==[(0,63),(63,0),(60,51),(43,30),(33,5)]
        assert cumulative==[1,4,6,8,10,12,14,16,17,17,17]
        print("Fixed flip",flip, "rank sequence",cumulative,"fifth",fifth,"projections",val)

m,n,z = S.symbols("m n z")
q = m**2+m*n+n**2
a,b,c = n*(m+n)*(m+2*n), m*(m+n)*(2*m+n), m*n*(n-m)
e = [-b*b*c*c,-a*a*c*c,-a*a*b*b]
r = [-a,a,-b,b,-c,c]
numerators = [m,n,n-m,n+m,m+2*n,2*m+n,q]
denominators = [2,5,1,9,4,7,1]
small = [-1,2,3,5,7]
seed = {m:34,n:65}
ref = [int(g.subs(seed)/d) for g,d in zip(numerators,denominators)]
assert ref==[17,13,31,11,41,19,7591] and all(S.isprime(p) for p in ref)
templates = [
    ((-5,2),[0,4,48,47,0,45,38]),((-3,2),[0,8,58,31,43,51,25]),
    ((-3,4),[1,12,15,63,43,30,63]),((-1,4),[2,59,63,32,0,33,25]),
    ((1,2),[2,51,10,32,63,63,63]),((3,2),[3,59,15,16,3,18,38]),
    ((5,-2),[0,4,15,48,23,12,38]),((3,-2),[1,8,63,16,40,45,38]),
    ((3,-4),[60,0,5,0,43,30,38]),((1,-4),[1,55,53,0,3,63,63]),
    ((-1,-2),[61,55,0,31,40,33,0]),((-3,-2),[0,8,0,15,3,51,38])]

def symbolic_class(g):
    """Exact factorization into signed linear forms, norm and fixed primes."""
    mult, factors = S.factor_list(S.expand(g),m,n)
    powers = [0]*7
    for base, power in factors:
        for j,num in enumerate(numerators):
            if S.expand(base-num)==0 or S.expand(base+num)==0:
                powers[j] += int(power)
                mult *= (denominators[j] * (1 if S.expand(base-num)==0 else -1))**power
                break
        else:
            raise ValueError(base)
    total = to_mask(mult,small)+sum((p%2)<<(5+j) for j,p in enumerate(powers))
    assert total==to_mask(g.subs(seed),small+ref)
    return total,powers

def algebra():
    h = m*n*(m+n)
    k = h*(n-m)*(m+2*n)*(2*m+n)
    w = 8*m**4*n**4*(m-n)**2*(m+n)**4*(m+2*n)**2*(2*m+n)**2
    assert S.cancel((e[0]-e[1])/(e[0]-e[2])-(n-m)**3*(m+n)/(n*(2*m+n)**3))==0
    ds = {}
    powers = []
    for j,l in combinations(range(3),2):
        ds[j,l],fac= symbolic_class(e[j]-e[l])
        ds[l,j]=ds[j,l]^1
        powers.append(fac)
    triples = list(zip(*powers))
    assert triples==[(2,2,3),(2,3,2),(3,0,0),(3,2,2),(0,0,3),(0,3,0),(1,1,1)]
    dr, collisions = {},{}
    for j,l in combinations(range(6),2):
        dr[j,l],fac=symbolic_class(r[j]-r[l])
        dr[l,j]=dr[j,l]^1
        collisions[j,l] = [i for i,t in enumerate(fac) if t]
    vectors = [torsion(j,ds,63<<12) for j in (0,1)]
    sections = [(-(a*b*c)**2,z,(a*b*c)**2),(-k**2*(z-h)**2,z+3*h,w)]
    for num,den,ynum in sections:
        pairs = []
        leading = []
        for f in e:
            term = S.Poly(num-den**2*f,z)
            lead = term.LC()
            leading.append(lead)
            roots = [j for j,t in enumerate(r) if S.expand(term.eval(t))==0]
            assert len(roots)==2 and term.degree()==2
            pairs.append(symbolic_class(lead)[0]^((63-sum(1<<i for i in roots))<<12))
        assert S.factor(prod(leading)-ynum**2)==0
        assert plus(pairs)==0
        vectors.append(tuple(pairs[:2]))
    print("Family root valuations",triples)
    return ds,triples,dr,collisions,vectors

def complete_codes(rows, reciprocity):
    """Brute-force all choices of the six free row bits. Impose all pairs."""
    for choices in product((0,1),repeat=6):
        if all((rows[i][j]^rows[j][i]^choices[i]^choices[j])==reciprocity(i,j)
               for i,j in combinations(range(6),2)):
            yield [[rows[i][j]^choices[i] if i!=j else rows[i][j] for j in range(6)]
                   for i in range(6)]

def symbols(signs,masks,dr):
    # Only the positive prime classes modulo 840 are needed here.
    residues = [p*s % 840 for p,s in zip(ref,signs)]
    def const(g,i):
        # Equivalent positive prime representative in the same class.
        p = residues[i]+840
        while not S.isprime(p):
            p += 840
        to_mask(g,small)
        return unitbit(g,p)
    units = [[const(g,i) for g in small] for i in range(7)]
    def rec(i,j):
        x,y=units[i][0],units[j][0]
        return int((x*y+x*(signs[j]<0)+y*(signs[i]<0))%2)
    # Choose arbitrary primitive integer representatives of each line's kernel.
    kernels = [(0,1),(1,0),(1,1),(1,-1),(2,-1),(1,-2)]
    out = []
    for i,(x,y) in enumerate(kernels):
        vals = [int(g.subs({m:x,n:y}))*d for g,d in zip(numerators,denominators)]
        assert vals[i]==0 and vals.count(0)==1
        out.append([const(g,i) if i!=j else const(signs[i],i)
                    for j,g in enumerate(vals)])
    outerchoices = list(complete_codes(out,rec))
    # The quadratic has an even degree, so there is no extra unknown symbol.
    for grid in outerchoices:
        for i in range(6):
            grid[i].append(out[i][6])
        grid.append([grid[i][6]^rec(i,6) for i in range(6)]+[0])
    rows = []
    for i in range(6):
        known = [0]*5+[bit_at(w,i) for w in masks]
        rows.append([evaluate(known,dr[i,j]) if i!=j else 0 for j in range(6)])
    innerchoices = list(complete_codes(rows,lambda i,j:0))
    assert len(outerchoices)==len(innerchoices)==2
    for grid,inner in product(outerchoices,innerchoices):
        outercols = []
        for i in range(7):
            bits = units[i]+grid[i]+[bit_at(masks[i],j) for j in range(6)]
            cols = [2*b for b in bits]
            cols[5+i] += 1
            outercols.append((residues[i],cols))
        innercols = []
        for i in range(6):
            cols = [0]*5+[2*bit_at(w,i) for w in masks]+[2*b for b in inner[i]]
            cols[12+i] += 1
            innercols.append((1,cols)) # 1 is a mod-4 class, only used by hilbert.
        yield outercols+innercols

def family():
    ds,triples,dr,collisions,vectors = algebra()
    ee = [int(g.subs(seed)) for g in e]
    xs = [[ee[0],ee[1],ee[0]+4],[ee[0],81],[ee[0],25],[ee[0],ee[1]]]
    base = []
    maxval = []
    for p,lst in zip(small[1:],xs):
        basis,mx = integer_basis(ee,p,lst)
        assert mx+3<32
        maxval.append(mx)
        base.append((p,basis,[local(g,p) for g in small+ref]+[0]*6))
    print("Family maxima for root-convention Kummer differences at 2,3,5,7",maxval)
    sectors = set()
    for (x,y),masks in templates:
        signs = tuple(int(S.sign(t.subs({m:x,n:y}))) for t in numerators)
        assert 0 not in signs and signs[-1]==1
        sectors.add(signs)
        for (i,j),indices in collisions.items():
            assert all(bit_at(masks[k],i)==bit_at(masks[k],j) for k in indices)
        realE = [int(g.subs({m:x,n:y})) for g in e]
        loc = integer_basis(realE,-1,[min(realE)])[0]
        assert loc == [tuple(int(t!=min(realE)) for t in realE[:2])]
        realcols = [1,0,0,0,0]+[int(s<0) for s in signs]+[0]*6
        ranks = []
        for new in symbols(signs,masks,dr):
            allplaces = [(-1,loc,realcols)]+base
            for i,(p,cols) in enumerate(new):
                d = plus(cols[12:])
                ediff = {ij:evaluate(cols,mask) for ij,mask in ds.items()}
                if i<6:
                    edge = list(combinations(range(3),2))[triples[i].index(3)]
                    basis = [torsion(edge[0],ediff,d),
                             tuple(2*int(j in edge) for j in range(2))]
                else:
                    basis = [torsion(j,ediff,d) for j in (0,1)]
                allplaces.append((p,basis,cols))
            rows = []
            for p,basis,cols in allplaces:
                rows.extend(local_test(p,basis,cols))
            # Global Hilbert product formula on all ordered pairs of generators.
            assert all(not plus(hilbert(t[i],t[j],p) for p,_,t in allplaces)
                       for i in range(18) for j in range(i+1))
            assert len(rows)==36
            val = independent_in_kernel(rows,vectors,18)
            assert val==[(0,63),(63,0),(60,51),(23,45)]
            ranks.append(rank(rows))
        assert ranks == [31]*4
        print("Sector", (x,y), "matrix ranks",ranks)
    assert len(sectors)==12
    print("Family projections",val)
    print("All 50 descent cases passed.")

if __name__ == "__main__":
    fixed()
    family()
