"""Integer verification for the X_0(11) example. Python 3, no imports beyond stdlib."""
from math import isqrt

def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n) + 1))

def trace(n):
    # The number of y solving y^2+y=x^3-x^2-10x-20 is
    # 1 plus the quadratic symbol of 4(x^3-x^2-10x-20)+1.
    roots = bytearray(n)
    for j in range(1, (n + 1)//2):
        roots[j*j % n] = 2
    roots[0] = 1
    counts = sum(roots[(4*x*(x*(x-1)-10)-79) % n] for x in range(n))
    return n - counts

def require(test):
    if not test:
        raise ArithmeticError("failed numerical check")

def check(ell, p, q, aell, aq):
    require(all(prime(r) and r > 11 for r in (ell,p,q)))
    require(len({ell, p, q}) == 3)
    for r in (ell, q):
        require(pow(-7, (r-1)//2, r) == r-1)
    require(pow(-7, 5, 11) == 1)
    require((-3375) % ell not in (0,1728 % ell))
    for r, a in ((ell,aell),(q,aq)):
        actual = trace(r)
        print(f"r = {r}, #E(F_r) = {r+1-actual}, a_r = {actual}")
        require(actual == a)
    require(ell+1+aell == p and (q+1)%p == 0 and aq%p != 0)
    print(f"anti-invariant order = {p}, ring class order = {(q+1)//p} * {p}")
    print(f"reflection degree = {p}, predicted rank by the theorem = {(p-1)//2}")

if __name__ == "__main__":
    check(157,151,1811,-7,12)
    check(2003021,2003669,12022013,647,1634)
    print("All numerical checks passed.")
