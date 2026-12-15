"""Finite controls for moving.tex. Only the Python standard library is needed."""

if not __debug__:
    raise RuntimeError("Run the script without -O. These checks rely on assertions.")


from fractions import Fraction as R
from math import gcd, prod, ceil, floor
from itertools import product, combinations


def pf(n):
    k = 2
    s = []
    while k * k <= n:
        if n % k == 0:
            s.append(k)
            while n % k == 0:
                n //= k
        k += 1
    if n > 1:
        s.append(n)
    return set(s)


def kap(S):
    return prod((R(p - 1, p) for p in S), start=R(1))


def free(x, S):
    return all(x % p for p in S)


def formula(a, b, d, z, P):
    rd = pf(d) & P
    if not free(z, pf(abs(a) * b) & P):
        return R(0)
    return (
        d
        * kap(rd)
        * prod((1 - R(1, p - 1) if z % p else 1 for p in rd if a * b % p), start=R(1))
    )


def exact(a, b, d, z, P):
    Rb = P & pf(b * d)
    Ra = P & pf(abs(a) * d)
    t0 = (z * pow(a, -1, b)) % b
    return sum(free(t, Rb) and free((a * t - z) // b, Ra) for t in range(t0, b * d, b))


def randomL(a, b, d, z, P):
    rd = pf(d) & P
    R0 = pf(abs(a) * b) & P
    if not free(z, R0):
        return R(0)
    primes = sorted(rd - R0)
    ans = 0
    for choose in product([0, 1], repeat=len(primes)):
        m = 1
        L = 1
        for p, k in zip(primes, choose):
            m *= R(1, p - 1) if k else R(p - 2, p - 1)
            if k:
                L *= p
        if z % L == 0:
            ans += m
    return d * kap(rd) * ans


def data(d, a, b):
    S = pf(d * abs(a) * b)
    return (set(), S, S & {2}, S - {2})


def points():
    for d in range(1, 31):
        for b in range(1, 8):
            for a in range(-b, b + 1):
                if a and gcd(a, b) == 1:
                    for P in data(d, a, b):
                        yield a, b, d, P


cases = 0
for a, b, d, P in points():
    for z in range(-8, 9):
        assert exact(a, b, d, z, P) == formula(a, b, d, z, P) == randomL(a, b, d, z, P)
        cases += 1
for d in [2 * 3 * 5 * 7 * 11 * 13]:
    for a, b in [(1, 1), (-1, 1), (-5, 6), (5, 6), (3, 7), (-3, 7)]:
        for P in data(d, a, b):
            for z in [-(10**240) - 1, 0, 1, 2, d - 1, d, d + 1, 10**330]:
                assert (
                    exact(a, b, d, z, P)
                    == formula(a, b, d, z, P)
                    == randomL(a, b, d, z, P)
                )
                cases += 1
print("exact CRT, random divisor, primorial", cases)


def endpoints(c, d, P, theta, psi):
    lo = floor(min(0, c * d) - theta - psi) - 1
    hi = ceil(max(0, c * d) - theta + psi) + 1
    for pp in range(lo, hi + 1):
        if not free(pp, pf(abs(c) * d) & P):
            continue
        X, Y = sorted(((pp + theta - psi) / (c * d), (pp + theta + psi) / (c * d)))
        if min(Y, 1) > max(X, 0):
            yield max(X, 0), min(Y, 1)


def overlap(a, b, d, P, tb, ta, wb, wa):
    events = []
    for i, c, t, w in [(0, b, tb, wb), (1, a, ta, wa)]:
        for x, y in endpoints(c, d, P, t, w):
            events.extend([(x, i, 1), (y, i, -1)])
    answer = 0
    last = 0
    counts = [0, 0]
    for v, i, delta in sorted(events):
        answer += (v - last) * prod(counts)
        last = v
        counts[i] += delta
    center = b * ta - a * tb
    D = abs(a) * wb + b * wa
    l = wb / (b * d)
    r = wa / (abs(a) * d)
    via = 0
    for z in range(ceil(center - D), floor(center + D) + 1):
        sep = abs(center - z) / (abs(a) * b * d)
        via += formula(a, b, d, z, P) * max(0, min(2 * l, 2 * r, l + r - sep))
    assert answer == via, (a, b, d, P, tb, ta, wb, wa, answer, via)
    main = 4 * wb * kap(pf(b * d) & P) * wa * kap(pf(abs(a) * d) & P)
    discrepancy = 2 * min(l, r) * d * kap(pf(d) & P) * 2 ** len(pf(abs(a) * b) & P)
    assert abs(answer - main) <= discrepancy


cases = 0
for a, b, d, P in points():
    if d > 10 or b > 5:
        continue
    for tb, ta, eta1, eta2 in [
        (R(0), R(0), R(1), R(1)),
        (R(-7, 8), R(13, 20), R(15, 4), R(27, 11)),
        (R(2, 7), R(-3, 11), R(1, 31), R(1, 5)),
        (10**280 + R(2, 3), -(10**198) + R(1, 5), R(1), R(5, 6)),
        (R(1, 2), R(1, 2), R(1, 2), R(1, 2)),
    ]:
        overlap(
            a,
            b,
            d,
            P,
            tb,
            ta,
            eta1 / kap(pf(b * d) & P),
            eta2 / kap(pf(abs(a) * d) & P),
        )
        cases += 1
print("integrals by independent interval sweep", cases)
p = 2**127 - 1


def lifts(i, r):
    return p * (10**259 + i**3 - 3 * r * i * i + 17 * i)


def z(b, a, r):
    return b * lifts(a, r) - a * lifts(b, r)


cases = 0
signs = set()
for b, B in combinations(range(8, 16), 2):
    for a, A in product([i for i in range(-7, 8) if i], repeat=2):
        if a == A or gcd(abs(a * A), b * B) > 1:
            continue
        signs.add((a > 0, A > 0))
        for r in [1, 2]:
            assert (
                A * (B * z(b, a, r) - b * z(B, a, r))
                - a * (B * z(b, A, r) - b * z(B, A, r))
                == 0
            )
            assert (pow(a, -1, b) * z(b, a, r) - pow(A, -1, b) * z(b, A, r)) % (
                b // gcd(b, B)
            ) == 0
            cases += 1
assert len(signs) == 4
print("signed cycle coordinates", cases)

# The common-neighbour label bound can be attained.
b, B = 18, 22
labels = set()
for a, (x, y) in zip([-5, -1, 1, 5], product([R(0), R(1, 2)], repeat=2)):
    assert gcd(a, b * B) == 1
    assert (b * x).denominator == (B * y).denominator == 1
    labels.add(tuple(int(b * j) * pow(a, -1, b) % b for j in (x, y)))
assert labels == set(product((0, 9), repeat=2))
assert len(labels) == gcd(b, B) ** 2
print("distinct labels in the sharp two-row example", len(labels))


# Count scalar weights on the boundary of the square and compare the Euler product.
def shell(Q):
    for i in range(-Q, Q):
        yield (Q, i)
        yield (-Q, i + 1)
        yield (i, -Q)
        yield (i + 1, Q)


cases = 0
for Q in range(1, 121):
    points_Q = list(shell(Q))
    assert len(set(points_Q)) == len(points_Q) == 8 * Q
    for P in data(Q, 1, 1):
        mass = sum(kap(pf(gcd(x, y)) & P) for x, y in points_Q)
        assert mass == 8 * Q * prod((1 - R(1, p * p) for p in pf(Q) & P), start=R(1))
        cases += 1
print("two-dimensional shell weights", cases)

# The false shortcut of treating multiplicity as coverage.
for k in range(1, 5):
    events = []
    for x, y in endpoints(1, 6**k, {2, 3}, R(0), R(3, 2)):
        events.extend([(x, 1), (y, -1)])
    coverage = 0
    integral = 0
    last = 0
    count = 0
    for v, delta in sorted(events):
        integral += (v - last) * count
        coverage += (v - last) * (count > 0)
        count += delta
        last = v
    assert integral == 1 and coverage == R(5, 6)
print("multiplicity controls", 4)
