"""Exact affine integration, octagon containment and final rational comparisons."""
from fractions import Fraction as F
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Enable assertions")


def integrate(n, b, q, g, h):
    L = n + b + q
    H = L + g + h
    A = b + q + 2*g
    assert 2*b < H and g+h < L

    # Each intermediate affine function is stored by its two endpoint values.
    # Re-evaluate the expression after every interior crossing.
    class Crossing(Exception):
        pass

    def piece(left, right):
        def line(c, slope=0):
            return (c + slope*left, c + slope*right)

        def combine(u, v, weight=1):
            return (u[0]+weight*v[0], u[1]+weight*v[1])

        def low(u, v):
            a, z = combine(u, v, -1)
            if a*z < 0:
                raise Crossing(left+(right-left)*a/(a-z))
            return u if a+z <= 0 else v

        def high(u, v):
            return combine(combine(u, v), low(u, v), -1)

        def pos(u):
            return high(line(0), u)

        K = line(L, -1)
        if 2*right <= H:
            end = low(low(line(0, 1), K), line(A))
            start = high(line(b), line(H, -2))
            gain = pos(combine(combine(end, start, -1), line(-q)))
            return combine(line(2*n), gain, -1)
        J = line(H, -1)
        B = pos(combine(low(line(A), K), line(-b)))
        R = combine(combine(pos(K), pos(line(H-b, -1))), B, -1)
        S = combine(B, pos(combine(low(line(b), J), pos(K), -1)))
        return low(line(2*n), low(combine(line(n), R), combine(S, R, 2)))

    def parts(a, z):
        try:
            u, v = piece(a, z)
        except Crossing as exc:
            t, = exc.args
            assert a < t < z
            return parts(a, t) + parts(t, z)
        slope = (v-u)/(z-a)
        return [(a, z, u-a*slope, slope)]

    ranges = []
    for a, z, c, m in parts(F(0), F(H, 2)) + parts(F(H, 2), F(H)):
        if ranges and ranges[-1][2:] == (c, m):
            a = ranges.pop()[0]
        ranges.append((a, z, c, m))
    integral = F(0)
    for a, z, c, m in ranges:
        area = (z-a)*(c+m*(a+z)/2)
        print(f"  ({a},{z})  intercept={c} slope={m} area={area}")
        integral += area
    return integral, F((H-b)**2, 4)


def polygon():
    code = Path('energy.hpp').read_text()
    def coords(axis):
        match = re.search(r'L '+axis+r'\[\] = \{([^}]+)\}', code)
        return list(map(int, match[1].split(',')))
    vertices = list(zip(coords('x'), coords('y')))
    assert len(vertices) == 9 and vertices[0] == vertices[-1]
    assert 866**2 < 750000 < 867**2
    for (x,y),(u,v) in zip(vertices,vertices[1:]):
        assert y >= 400
        for a,b in vertices[:-1]+[(500,866),(500,867)]:
            if (a,b) not in [(x,y),(u,v)]:
                assert (u-x)*(b-y) > (v-y)*(a-x)
    print("PASS octagon and containment")


def decimal_floor(x):
    u = (x*10**12).__floor__()
    return f"{u//10**12}.{u%10**12:012d}"


polygon()
# Error in the log table in units 1/U, and in lg in units 1/F.
assert 20*161 + F(2*10**15, 3**41*41)*F(9,8) < 4000
assert 1 + 10**8*(F(1,65536) + F(127*4000,10**15)) < 1600
print("PASS logarithm error bounds")
loglo = sum(F(2, j*2**j) for j in range(1, 52, 2))
loghi = loglo + F(2, 53*2**53)*F(4,3)
assert loghi < F('1.098613')
for design, target, coeff, D, rho, limit in [
    ((28,5,1,2,3),5953,289,'2198.87046848','154.224','10.19997'),
    ((20,4,1,1,2),3085,144,'1136.396856','111.35','10.2232')]:
    n,b,q,g,h = design
    print("Design", design)
    values = Path(f'cert{n}.out').read_text()
    d_int, r_int = map(int, re.search(r'D\*1e8=(\d+) rho\*1e8=(\d+)', values).groups())
    assert (d_int,r_int) == (F(D)*10**8,F(rho)*10**8)
    A, C = integrate(*design)
    assert (A,C) == (F(target,4),coeff)
    def ratio(t):
        gap = F(D)-A-C*t
        assert gap > 0
        return (n-g)*F(rho)/gap
    assert ratio(F('1.098613')) < F(limit)
    assert decimal_floor(ratio(loglo)) == decimal_floor(ratio(loghi))
    print(f"PASS Lambda={A}+{C} log(3)  D={D} rho={rho}  ratio={decimal_floor(ratio(loglo))}... < {limit}")
