"""Small exhaustive checks of finite assertions. They supplement the general proofs."""
from itertools import product
from math import gcd, isqrt

def require(test):
    if not test:
        raise ArithmeticError("failed check")

def elements(moduli):
    return product(*(range(m) for m in moduli))

def cyclic_generators(moduli, p):
    seen = set()
    for x in elements(moduli):
        if not any(a % p for a in x) or x in seen:
            continue
        seen.update(tuple(j*a % m for a,m in zip(x,moduli)) for j in range(max(moduli)))
        yield x

def check_support(moduli, p):
    h = max(moduli)
    labels = list(cyclic_generators(moduli, p))
    for dual in elements(moduli):
        if not any(dual):
            continue
        active = sum(bool(sum(a*b*(h//m) for a,b,m in zip(dual,x,moduli)) % h)
                     for x in labels)
        require(active % 2 == 1)
    print("Maximal cyclic subgroup parity", moduli, "labels", len(labels))

def check_graph():
    cases = 0
    for length in range(1,9):
        for signs in product((1,-1),repeat=length):
            for conditions in product((1,-1),repeat=length):
                # Propagate x_i=1 at the first vertex, then x_next = eps_i cond_i x_i.
                current = 1
                for sign,cond in zip(signs,conditions):
                    current = sign*cond*current % 5
                require((current == 1) == (signs.count(-1)%2 == conditions.count(-1)%2))
                cases += 1
    print("Signed circuits checked", cases)

def check_density(p):
    # Count bad matrices in one determinant fiber independently of eigenvalue splitting.
    # For each trace t and upper left entry a the product bc is a(t-a)-D.
    checked = 0
    for D in range(1,p):
        e,z = 1,D
        while z != 1:
            z = z*D%p
            e += 1
        if e%2 or not (e//2)%2:
            continue
        h = e//2
        bad = total = 0
        for t in range(p):
            count = sum((2*p-1 if (a*(t-a)-D)%p == 0 else p-1) for a in range(p))
            x,y = 2,t
            for _ in range(1,h):
                x,y = y,(t*y-D*x)%p
            total += count
            if not y:
                bad += count
        require(total == p*(p**2-1) and bad == h*p*(p+1))
        checked += 1
    print("Frobenius determinant fibers", p, checked)

def check_examples():
    for p,e,n,joint in [(101,50,2,204),(251,250,1,252),(4001,250,16,64032)]:
        require(all(p%v for v in range(2,isqrt(p)+1)))
        require(gcd(15,p)==1 and p-1==e*n and joint*e==p*p-1)
    print("Numerical examples for the affine construction passed")

if __name__ == "__main__":
    for p,moduli in [(3,(3,3,3)),(3,(9,3,3)),(3,(9,9)),(5,(25,5)),(7,(7,7,7)),(11,(11,11))]:
        check_support(moduli,p)
    check_graph()
    for p in (7,11,13,19,31,43,61,101):
        check_density(p)
    check_examples()
    print("All finite checks passed.")

