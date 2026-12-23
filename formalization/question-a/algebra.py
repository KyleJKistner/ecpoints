from itertools import product

def points():
    b, t, P, sigmaP, Q = variables("b t P sigmaP Q")
    equal(b * (sigmaP - P), b * sigmaP - b * P)
    equal(t * (P - Q), t * P - t * Q)
    equal((P - Q) + Q, P)
    S, G, E, H, U, h = variables("S G E H U h")
    p = 1 + variable("p_minus_one")
    n = p * h
    f = n - h
    equal(f, h * (p - 1))
    N = S + G + E
    T, R = f * N, f * G
    equal(R * N, G * T)
    uncovered = T - f * S - R
    combine(uncovered, (f, E))
    combine(n * U - uncovered, (1, n * U - f * H), (f, H - E))

def window():
    loss, ell, r, B, excess = variables("loss ell r B excess")
    dual = loss + (ell + r + 1) + ell
    q = dual + (r + 1) + (B + 1) + excess
    nonnegative(q - (ell + r + 1))
    nonnegative(2 * q - (ell + dual))
    d = variable("d")
    gaps = 2 * (d + 1)
    nonnegative(2 * (gaps - d) - gaps)
    colors, low, u, v = variables("colors low u v")
    length = 2 * q + 2
    block = (colors + low + length + 6) * (1 + u)
    n = 8 * block
    k = n * (1 + v) + 2
    next_block = 16 * block
    nonnegative(n - (low + length + 4))
    nonnegative(k - (n + 2))
    nonnegative(next_block - (n + 2))
    positive(n - 2 * block - 2 * colors)
    depth = 4 * k + 10 * q + 20
    nonnegative(depth - (k + q))

def corner():
    pi, a, x, y = variables("pi a x y")
    V = ((1, 0), (1, pi))
    D = ((1, 0), (-1, 1))
    for i, j in product(range(2), repeat=2):
        entry = sum(D[i][k] * V[k][j] for k in range(2))
        equal(entry, (1, pi)[i] if i == j else 0)
    adjusted = y + a * x + pi * a * y
    equal(x + pi * adjusted, (1 + pi * a) * (x + pi * y))
    equal(adjusted - (y + a * x), pi * a * y)
    for contains_i, all_others in product((False, True), repeat=2):
        x_allowed = contains_i or all_others
        y_allowed = not contains_i
        survivor = not contains_i and all_others
        require((x_allowed and y_allowed) == survivor, "old local term")
    a0, t, z, s, q = variables("a0 t z s q")
    projected, old, unramified = variables("projected old unramified")
    pairing_rule = t * s * z * q - projected * (old + unramified)
    equal((a0 + t * z) * (s * q) - projected * old,
          a0 * (s * q) + projected * unramified + pairing_rule)

def readings():
    Y, Yh, Ygh, Xh, Zh, Zk = variables("Y Yh Ygh Xh Zh Zk")
    a, c, Bh, Bk = variables("a c Bh Bk")
    Zhk = Zh + Zk
    Bhk = Bh + Bk - Xh * Zk
    differential = ((Yh * Zk - c * Bk)
                    - (Ygh * Zk - (a + c) * Bk)
                    + (Y * Zhk - a * Bhk)
                    - (Y * Zh - a * Bh))
    equal(differential, (Yh - Ygh + Y + a * Xh) * Zk)
    A, D, bu, bv = variables("A D bu bv")
    for L, R in product((-1, 1), repeat=2):
        b_uv = bu + bv - R * A
        b_vu = bv + bu - L * D
        equal(b_uv - b_vu, -R * (A - L * R * D))
    equal((A - D) + (A + D), 2 * A)
    require((1 - 1) % 2 == (1 + 1) % 2 == 0, "characteristic two boundary")
    for target_left, test_left, same_label in product((False, True), repeat=3):
        left = (target_left == test_left) and (not test_left or same_label)
        right = ((not target_left) == (not test_left)) and (test_left or same_label)
        require((left and right) == (target_left == test_left and same_label),
                "slot isolation")

def conditioning():
    u, w, c = variables("u w c")
    equal(u * u - 2 * c * u * w + c * c,
          (u - c * w) * (u - c * w) + c * c * (1 - w * w))
    e, m, z, avg = variables("e m z avg")
    combine(2 * e - (z - avg), (1, m + e - z), (1, avg - m + e))
    h, power = variables("h power")
    combine(0 - h, (2, power - h), (2, z - avg - power),
            (2, 2 * e - (z - avg)), (1, h - 4 * e))

def support():
    for B, S, T, W in product((0, 1), repeat=4):
        if B <= T <= S:
            a, u, b = S * W, S * W * T, B * W
            require(b <= u, "event outside new support")
            require(a - u <= S - T, "incorrect support loss")
    S, T, a, u, b = variables("S T a u b")
    p = 1 + variable("p_minus_one")
    combine(S - T - (p - 1) * b,
            (1, S - T - (a - u)), (1, a - p * u), (p - 1, u - b))
    total = variable("total")
    before = 1 - S - (p - 1) * total
    after = 1 - T - (p - 1) * (total + b)
    combine(after, (1, before), (1, S - T - (p - 1) * b))

def endpoint():
    for left_grew, right_grew, win in product((0, 1), repeat=3):
        unchanged = (left_grew == 0 and right_grew == 0)
        if unchanged and not win:
            continue
        require(left_grew + right_grew + win >= 1, "unpaid scale")
    used, previous, L, H = variables("used previous L H")
    combine(H - (used + H - L), (1, previous - used), (1, L - previous))
    M, C, I, Z = variables("M C I Z")
    combine(Z - (M - C), (1, I + Z - M), (1, C - I))
    D, mass, E, eps = variables("D mass E eps")
    p = 1 + variable("p_minus_one")
    combine(4 - (p - 1) * eps * D,
            (4, 1 - (p - 1) * E),
            (4 * (p - 1), E - D * mass),
            ((p - 1) * D, 4 * mass - eps))
    s, j = variables("s j")
    equal(s * (j + 1) - 4, s - (4 - s * j))

def require(condition, message):
    if not condition:
        raise ArithmeticError(message)

class Polynomial:
    def __init__(self, terms):
        self.terms = {m: c for m, c in terms.items() if c != 0}

    def __add__(self, other):
        result = self.terms.copy()
        for m, c in polynomial(other).terms.items():
            result[m] = result.get(m, 0) + c
        return Polynomial(result)
    __radd__ = __add__

    def __mul__(self, other):
        result = {}
        for m, a in self.terms.items():
            for n, b in polynomial(other).terms.items():
                key = tuple(sorted(m + n))
                result[key] = result.get(key, 0) + a * b
        return Polynomial(result)
    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self

def polynomial(x):
    if isinstance(x, Polynomial):
        return x
    require(type(x) is int, "coefficients must be integers")
    return Polynomial({(): x})

def variable(name):
    return Polynomial({(name,): 1})

def variables(names):
    return tuple(variable(name) for name in names.split())

def equal(left, right):
    residual = polynomial(left - right).terms
    require(not residual, f"nonzero coefficients in difference: {residual}")

def nonnegative(expr):
    bad = {m: c for m, c in polynomial(expr).terms.items() if c < 0}
    require(not bad, f"negative coefficients: {bad}")

def positive(expr):
    nonnegative(expr)
    require(polynomial(expr).terms.get((), 0) > 0, "no positive constant term")

def combine(goal, *terms):
    total = 0
    for multiplier, known in terms:
        nonnegative(multiplier)
        total += multiplier * known
    equal(goal, total)

if __name__ == "__main__":
    for check in (points, window, corner, readings, conditioning, support, endpoint):
        check()
        print(check.__name__, "OK")
