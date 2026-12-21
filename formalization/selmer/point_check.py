"""Small coordinate checks for the orientation and p-to-pi conversion.

This script has no Lean dependencies. It evaluates the integral polynomial
on genuine torsion tuples, then compares its twisted values to pullback
along translations. A reversed exponent must fail above the first layer.
"""

from itertools import product


def run(p: int, precision: int) -> None:
    modulus = p ** precision

    def rotate(x, n):
        return tuple(x[(i+n) % p] for i in range(p))

    def difference(x):
        return tuple((a-b) % modulus for a, b in zip(rotate(x, 1), x))

    def factor(x):
        # w = -sum_{0 <= j < i < p} u^j.
        return tuple(-sum(x[(a+j) % p] for i in range(p) for j in range(i)) % modulus
                     for a in range(p))

    def column(n):
        # j(t_n) is a spike minus its shift at a compatible division point.
        spike = (p ** (precision-n),) + (0,) * (p-1)
        v = tuple((-a) % modulus for a in difference(spike))
        for _ in range(n):
            v = factor(v)
        return v

    def action(point):
        a, b = point
        return ((a+b) % modulus, a)  # determinant -1

    def switch(v, exponent):
        return tuple(action(x) for x in rotate(v, exponent))

    previous = (0,) * p
    wrong = checked = 0
    for n in range(1, precision+1):
        v = column(n)
        assert sum(v) % modulus == 0 and any(v)
        assert difference(v) == previous
        assert difference(factor(v)) == tuple(p*a % modulus for a in v)
        if n == 1:
            assert v == (modulus // p,) * p
        previous = v
        for a, b in ((1, 0), (0, 1), (2, 3)):
            values = tuple((a*x % modulus, b*x % modulus) for x in v)
            for s, t in product(range(p), repeat=2):
                # Baseline 1 and direction values 1, 2. Use the product
                # of three separate permutations on the model side.
                move = (1 + s + 2*t) % p
                expected = tuple(action(values[(i-move) % p]) for i in range(p))
                actual = rotate(rotate(switch(values, -1), -s), -2*t)
                assert actual == expected
                checked += 1
                reversed_sign = switch(values, move)
                if n == 1 or move == 0:
                    assert reversed_sign == expected
                else:
                    assert reversed_sign != expected
                    wrong += 1
    assert wrong == (precision-1)*3*(p*p-p)
    print(f"p={p}, precision={precision}, {checked} comparisons, "
          f"{wrong} reversed signs detected above level one.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without Python optimization so that checks are enabled.")
    for prime in (3, 5, 7):
        run(prime, 5)
