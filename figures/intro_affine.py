#!/usr/bin/env python3
"""Figures of lesson `affine_maps_mirrors_shears` (affine maps: mirrors, rotations, shears).

  affine_unit_square   the unit square with the letter F and its images under a rotation, a mirror, a scaling,
                       a shear and a projection, each with its determinant
  affine_three_orbits  the orbits of (1, 0) under three matrices with the traces 1, 2, 3: on an ellipse, on a line,
                       on a hyperbola, with the triangles 0, v, Av, all of the area 1/2

The script also checks every number of the lesson: the worked examples, the counterexamples, the three orbits, the
velocities and the answers of the exercises (matrices as nested tuples, fractions where the numbers are rational).

Usage: python3 figures/intro_affine.py <out_dir>
"""
import math
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24'


def rich(s, size):
    parts = re.split(r'([\^_])\{([^}]*)\}', s)
    out = parts[0]
    for k in range(1, len(parts), 3):
        d = 0.42 * size if parts[k] == '^' else -0.28 * size
        out += f'<tspan dy="{-d:.1f}" font-size="{0.72 * size:.1f}">{parts[k + 1]}</tspan>'
        out += f'<tspan dy="{d:.1f}">{parts[k + 2]}</tspan>'
    return out


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def poly(points, color, opacity, stroke=None, width=1.2, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    s = f' stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"' if stroke else ''
    s += f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}"{s}/>'


def polyline(points, color, width, opacity=None, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    o = (f' stroke-opacity="{opacity}"' if opacity else '') + (f' stroke-dasharray="{dash}"' if dash else '')
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def num(x, lang, digits):
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s


# matrices of order two, by rows; vectors as pairs
def ap(A, v):
    return (A[0][0] * v[0] + A[0][1] * v[1], A[1][0] * v[0] + A[1][1] * v[1])


def mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))) for i in range(len(A)))


def det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def tr(A):
    return A[0][0] + A[1][1]


def area(u, v):
    return u[0] * v[1] - u[1] * v[0]


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v))


def rot(t):
    return ((math.cos(t), -math.sin(t)), (math.sin(t), math.cos(t)))


def refl(a):
    return ((math.cos(2 * a), math.sin(2 * a)), (math.sin(2 * a), -math.cos(2 * a)))


def close(a, b, tol=1e-12):
    if isinstance(a, tuple):
        return all(close(x, y, tol) for x, y in zip(a, b))
    return abs(a - b) <= tol


SCALE = (1.5, 1.2)
FIVE = {'rot': rot(math.pi / 3), 'mir': refl(math.pi / 6), 'sca': ((SCALE[0], 0), (0, SCALE[1])),
        'she': ((1, 1), (0, 1)), 'pro': ((1, 0), (0, 0))}
ONE, TWO, THREE = ((0, -1), (1, 1)), ((2, -1), (1, 0)), ((2, 1), (1, 1))


ID, MINUS = ((1, 0), (0, 1)), ((-1, 0), (0, -1))


def dotp(u, v):
    return sum(a * b for a, b in zip(u, v))


def aff(A, b, x):
    return add(ap(A, x), b)


def tri(p, q, r):
    return Fr(area(sub(q, p), sub(r, p))) / 2


def polygon(points):
    return sum(Fr(area(p, q)) for p, q in zip(points, points[1:] + points[:1])) / 2


def inverse(A):
    d = Fr(det(A))
    return ((A[1][1] / d, -A[0][1] / d), (-A[1][0] / d, A[0][0] / d))


def shx(k):
    return ((1, k), (0, 1))


def shy(k):
    return ((1, 0), (k, 1))


def skew(a):
    return ((1, -2 * a), (0, -1))


def squeeze(k):
    k = Fr(k)
    return (((k + 1 / k) / 2, (k - 1 / k) / 2), ((k - 1 / k) / 2, (k + 1 / k) / 2))


def speed(k):
    return Fr(k * k - 1) / (k * k + 1)


def form(A, v):
    return area(v, ap(A, v))


def orbit(A, v, n):
    out = [v]
    while len(out) < n:
        out.append(ap(A, out[-1]))
    return out


def reflect(n, x):
    """The mirror x - 2 <x, n> n, for a vector n of length one."""
    return tuple(a - 2 * dotp(x, n) * b for a, b in zip(x, n))


def swap(p, q):
    """The mirror that exchanges the different points p and q."""
    d = sub(p, q)
    r = math.hypot(*d)
    n, m = (d[0] / r, d[1] / r), ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
    return lambda x: add(reflect(n, sub(x, m)), m)


def checks_linear():
    """Section 1: the five maps, the mirror, the factor of area, two mirrors."""
    dirs = [(0.3, 1.1, 0.7), (2.0, -0.4, 5.1), (math.pi / 3, math.pi / 6, 1.0)]
    for th, al, ph in dirs:
        u = (math.cos(ph), math.sin(ph))
        assert close(ap(rot(th), u), (math.cos(ph + th), math.sin(ph + th))) and close(det(rot(th)), 1)
        assert close(ap(refl(al), u), (math.cos(2 * al - ph), math.sin(2 * al - ph))) and close(det(refl(al)), -1)
        n = (-math.sin(al), math.cos(al))
        assert close(reflect(n, u), ap(refl(al), u))
        assert close(mul(refl(al), refl(th)), rot(2 * (al - th)))
    assert [f'{det(FIVE[k]):.1f}' for k in ('rot', 'mir', 'sca', 'she', 'pro')] == ['1.0', '-1.0', '1.8', '1.0', '0.0']
    assert ap(((3, 0), (0, 5)), (2, 7)) == (6, 35) and ap(shx(4), (2, 7)) == (30, 7)
    n = (Fr(3, 5), Fr(4, 5))
    for x, y in (((2, 7), (-3, 1)), ((5, -4), (1, 6))):
        assert reflect(n, reflect(n, x)) == x and dotp(reflect(n, x), reflect(n, y)) == dotp(x, y)
    assert reflect(n, n) == (-n[0], -n[1]) and reflect(n, (4, -3)) == (4, -3)
    assert det((reflect(n, (1, 0)), reflect(n, (0, 1)))) == -1
    assert reflect((2, 0), (1, 0)) == (-7, 0)
    # shear, scaling, shear; the mirror in y = x exchanges the rows
    for a, b, c, d in ((3, 1, 1, 2), (2, -5, 7, 3), (-4, 1, 0, 6)):
        m = mul(mul(((1, 0), (Fr(c, a), 1)), ((a, 0), (0, Fr(a * d - b * c, a)))), ((1, Fr(b, a)), (0, 1)))
        assert m == ((a, b), (c, d)) and mul(((0, 1), (1, 0)), ((a, b), (c, d))) == ((c, d), (a, b))
        for u, v in (((2, 1), (-1, 3)), ((5, 0), (1, 1))):
            assert area(ap(m, u), ap(m, v)) == det(m) * area(u, v) and area(u, add(v, (4 * u[0], 4 * u[1]))) == area(u, v)
    assert close(refl(math.pi / 4), ((0, 1), (1, 0))) and det(((0, 1), (1, 0))) == -1
    # the matrix with the rows (3, 1) and (1, 2)
    A = ((3, 1), (1, 2))
    assert det(A) == 5 and f'{5 * math.pi:.2f}' == '15.71'
    assert ap(A, (1, 0)) == (3, 1) and ap(A, (0, 1)) == (1, 2) and ap(A, (1, 1)) == (4, 3)
    assert polygon([(0, 0), (3, 1), (4, 3), (1, 2)]) == 5
    corners = [polygon(t) for t in ([(0, 0), (3, 0), (3, 1)], [(4, 3), (1, 3), (1, 2)], [(3, 1), (4, 1), (4, 3)],
                                    [(0, 0), (1, 2), (0, 2)])]
    assert corners == [Fr(3, 2), Fr(3, 2), 1, 1] and 4 * 3 - 2 * 1 - sum(corners) == 5
    # two mirrors at 30 degrees, in both orders
    h, r3 = 0.5, math.sqrt(3) / 2
    assert close(refl(math.pi / 6), ((h, r3), (r3, -h))) and close(refl(0), ((1, 0), (0, -1)))
    assert close(mul(refl(math.pi / 6), refl(0)), ((h, -r3), (r3, h))) and close(rot(math.pi / 3), ((h, -r3), (r3, h)))
    assert close(mul(refl(0), refl(math.pi / 6)), rot(-math.pi / 3))


def checks_affine():
    """Section 2: affine maps, three points, homogeneous coordinates, the centre."""
    J = ((0, -1), (1, 0))
    assert aff(ID, (1, 0), aff(J, (0, 0), (0, 0))) == (1, 0) and aff(J, (0, 0), aff(ID, (1, 0), (0, 0))) == (0, 1)
    A, b, A2, b2 = ((2, -1), (1, 1)), (0, 1), ((1, 3), (-2, 5)), (4, -7)
    for x in ((0, 0), (3, 1), (-2, 5)):
        assert aff(A2, b2, aff(A, b, x)) == aff(mul(A2, A), add(ap(A2, b), b2), x)
        y = aff(A, b, x)
        assert sub(ap(inverse(A), y), ap(inverse(A), b)) == x
        z = (7, -4)
        assert aff(A, b, add(x, z)) == sub(add(aff(A, b, x), aff(A, b, z)), b)
        assert sub(aff(A, b, x), aff(A, b, z)) == ap(A, sub(x, z))
    assert sub(aff(A, b, (1, 0)), aff(A, b, (0, 0))) == (2, 1) and sub(aff(A, b, (0, 1)), aff(A, b, (0, 0))) == (-1, 1)
    # the shear loses lengths and angles
    u, v = ap(shx(1), (1, 0)), ap(shx(1), (0, 1))
    assert (u, v) == ((1, 0), (1, 1)) and dotp(v, v) == 2
    assert close(math.degrees(math.acos(dotp(u, v) / math.sqrt(2))), 45)
    # medians; the centre of an equilateral triangle lies at a third of the height
    p, q, r = (Fr(0), Fr(1)), (Fr(7), Fr(-2)), (Fr(3), Fr(8))
    g = tuple((a + b + c) / 3 for a, b, c in zip(p, q, r))
    for a, b1, c in ((p, q, r), (q, r, p), (r, p, q)):
        mid = tuple((x + y) / 2 for x, y in zip(b1, c))
        assert g == tuple(x / 3 + 2 * y / 3 for x, y in zip(a, mid)) and tri(g, b1, c) == tri(p, q, r) / 3
    top = 2 * math.sin(math.pi / 3)
    assert close((0 + 0 + top) / 3, top / 3) and close(math.hypot(1, top), 2)
    # three points
    A, b = ((2, -1), (1, 1)), (0, 1)
    old, new = [(1, 0), (3, 1), (2, 2)], [(2, 2), (5, 5), (2, 5)]
    assert [aff(A, b, x) for x in old] == new
    assert sub(old[1], old[0]) == (2, 1) and sub(old[2], old[0]) == (1, 2)
    assert sub(new[1], new[0]) == (3, 3) and sub(new[2], new[0]) == (0, 3)
    assert mul(((3, 0), (3, 3)), inverse(((2, 1), (1, 2)))) == A and sub((2, 2), ap(A, (1, 0))) == b
    assert tri(*old) == Fr(3, 2) and tri(*new) == Fr(9, 2) and det(A) == 3
    # homogeneous coordinates: a translation slides the plane at the height z by z b
    T = ((1, 0, 5), (0, 1, -3), (0, 0, 1))
    for z in (0, 1, 2):
        assert tuple(sum(a * c for a, c in zip(row, (7, 4, z))) for row in T) == (7 + 5 * z, 4 - 3 * z, z)
    # the centre of a rotation
    f = lambda x: aff(J, (4, 2), x)
    assert f((6, 9)) == (4 - 9, 6 + 2) and f((1, 3)) == (1, 3) and f((0, 0)) == (4, 2)
    assert dotp((1, 3), (1, 3)) == 10 == dotp(sub((4, 2), (1, 3)), sub((4, 2), (1, 3)))
    assert ap(inverse(((1, 1), (-1, 1))), (4, 2)) == (1, 3)
    for th in (0.4, 2.5):
        R = rot(th)
        assert close((1 - R[0][0]) * (1 - R[1][1]) - R[0][1] * R[1][0], 2 - 2 * math.cos(th))


def checks_shears():
    """Section 3: skew mirrors, three shears, Galileo and Lorentz."""
    for a, b in ((0, 1), (2, 7), (-3, 1)):
        assert mul(skew(a), skew(a)) == ID and det(skew(a)) == -1
        assert ap(skew(a), (a, 1)) == (-a, -1) and ap(skew(a), (5, 0)) == (5, 0)
        assert mul(skew(b), skew(a)) == shx(2 * (b - a)) and 2 * b - (2 * a - 11) == 11 + 2 * (b - a)
    assert orbit(skew(0), (0, 1), 2)[1] == (0, -1) and ap(skew(1), (0, -1)) == (2, 1) == ap(shx(2), (0, 1))
    for th in (0.3, 1.7, -2.4):
        t, s = math.tan(th / 2), math.sin(th)
        m = mul(mul(shx(-t), shy(s)), shx(-t))
        assert close(m, rot(th)) and close(m, ((1 - t * s, -t * (2 - t * s)), (s, 1 - t * s)))
        assert close(t * s, 1 - math.cos(th)) and close(t * (1 + math.cos(th)), s)
    assert mul(mul(shx(-2), shy(1)), mul(shx(-2), shy(1))) == MINUS
    t = Fr(1, 2)
    s, c = 2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)
    assert (s, c) == (Fr(4, 5), Fr(3, 5)) and f'{math.degrees(2 * math.atan(0.5)):.2f}' == '53.13'
    assert mul(mul(shx(-t), shy(s)), shx(-t)) == ((c, -s), (s, c))
    one = ap(shx(-t), (1, 2))
    two = ap(shy(s), one)
    assert (one, two, ap(shx(-t), two)) == ((0, 2), (0, 2), (-1, 2)) and dotp((1, 2), (1, 2)) == 5 == dotp((-1, 2), (-1, 2))
    assert (Fr(3, 5) - Fr(8, 5), Fr(4, 5) + Fr(6, 5)) == (-1, 2) == ap(((c, -s), (s, c)), (1, 2))
    # frames
    assert ap(shy(3), (2, 5)) == (2, 5 + 3 * 2) and mul(shy(4), shy(3)) == shy(7)
    for k, l in ((Fr(3, 2), 3), (Fr(5, 7), Fr(9, 2))):
        L = squeeze(k)
        assert det(L) == 1 and ap(L, (1, 1)) == (k, k) and ap(L, (1, -1)) == (1 / Fr(k), -1 / Fr(k))
        assert mul(squeeze(l), L) == squeeze(k * l)
        v, w = speed(k), speed(l)
        x = ap(L, (1, 0))
        assert x[1] / x[0] == v and k * k == (1 + v) / (1 - v) and speed(k * l) == (v + w) / (1 + v * w)
    assert (speed(Fr(3, 2)), speed(3), speed(Fr(9, 2))) == (Fr(5, 13), Fr(4, 5), Fr(77, 85))
    assert Fr(5, 13) + Fr(4, 5) == Fr(77, 65) > 1
    v, w = Fr(30, 299792458), Fr(2, 299792458)
    rel = ((v + w) - (v + w) / (1 + v * w)) / (v + w)
    assert f'{float(rel):.1e}' == '6.7e-16' and 30 + 2 == 32


def checks_types():
    """Section 4: the traces, the form, the three orbits, the negative trace."""
    for A in (ONE, TWO, THREE, ((3, -1), (4, 5))):
        (a, b), (c, d) = A
        D = tr(A) ** 2 - 4 * det(A)
        assert D == (d - a) ** 2 + 4 * b * c
        for x, y in ((1, 0), (3, -2), (5, 7)):
            q = form(A, (x, y))
            assert q == c * x * x + (d - a) * x * y - b * y * y and form(A, ap(A, (x, y))) == det(A) * q
            assert 4 * c * q == (2 * c * x + (d - a) * y) ** 2 - D * y * y
            neg = tuple(tuple(-e for e in row) for row in A)
            assert form(neg, (x, y)) == -q and det(neg) == det(A) and tr(neg) == -tr(A)
    assert [(tr(A), det(A), A[1][0]) for A in (ONE, TWO, THREE)] == [(1, 1, 1), (2, 1, 1), (3, 1, 1)]
    for x, y in ((1, 0), (3, -2), (5, 7)):
        assert form(ONE, (x, y)) == x * x + x * y + y * y and form(TWO, (x, y)) == (x - y) ** 2
        assert form(THREE, (x, y)) == x * x - x * y - y * y
    assert orbit(ONE, (1, 0), 7) == [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1), (1, 0)]
    assert mul(mul(ONE, ONE), ONE) == MINUS and close(2 * math.cos(math.pi / 3), 1)
    assert orbit(TWO, (1, 0), 6) == [(n + 1, n) for n in range(6)]
    pts = orbit(THREE, (1, 0), 12)
    assert pts[:5] == [(1, 0), (2, 1), (5, 3), (13, 8), (34, 21)]
    fib = [0, 1]
    while len(fib) < 30:
        fib.append(fib[-1] + fib[-2])
    assert pts == [(fib[2 * n + 1], fib[2 * n]) for n in range(12)]
    assert 34 ** 2 == 1156 and 34 * 21 == 714 and 21 ** 2 == 441 and 1156 - 714 - 441 == 1
    k = (3 + math.sqrt(5)) / 2
    assert f'{k:.3f}' == '2.618' and close(k + 1 / k, 3)
    assert (f'{5 / 2:.1f}', f'{13 / 5:.1f}', f'{34 / 13:.3f}') == ('2.5', '2.6', '2.615')
    assert close(pts[-1][0] / pts[-2][0], k, 1e-8)
    for A in (ONE, TWO, THREE):
        assert all(tri((0, 0), p, q) == Fr(1, 2) for p, q in zip(orbit(A, (1, 0), 6), orbit(A, (1, 0), 6)[1:]))
    neg = ((-2, -1), (-1, -1))
    assert orbit(neg, (1, 0), 4) == [(1, 0), (-2, -1), (5, 3), (-13, -8)]
    assert all(form(THREE, p) == 1 for p in orbit(neg, (1, 0), 6))
    # determinant one is needed
    B = ((2, 0), (0, 1))
    assert tr(B) == 3 and all(form(B, ap(B, v)) == 2 * form(B, v) for v in ((1, 1), (3, -2))) and close(tr(refl(0.8)), 0)
    # the velocities at the identity: trace 0, determinants 1, 0, -1
    h = 1e-5
    for path, X, d in ((rot, ((0, -1), (1, 0)), 1), (shx, ((0, 1), (0, 0)), 0),
                       (lambda s: squeeze(math.exp(s)), ((0, 1), (1, 0)), -1)):
        assert close(path(0), ID) and tr(X) == 0 and det(X) == d
        assert close(tuple(tuple((p - m) / (2 * h) for p, m in zip(*rows)) for rows in zip(path(h), path(-h))), X, 1e-9)
    # the speed of the area along another path that starts at the identity is the trace of its velocity
    area_at = lambda s: det(((math.exp(2 * s), math.sin(s)), (3 * s, 1 + 5 * s)))
    assert close((area_at(h) - area_at(-h)) / (2 * h), 2 + 5, 1e-8)


def checks_motions():
    """Section 5: at most three mirrors, the glide, the edge of the half-plane."""
    # the proof of the text: three points, one mirror for each point that is not yet in place
    motions = [(rot(1.1), (2.0, -3.0)), (rot(0), (1.0, 4.0)), (refl(0.7), (0.5, 2.0)), (refl(0.2), (0.0, 0.0)),
               (rot(math.pi), (3.0, 3.0)), (rot(0), (0.0, 0.0))]
    used = []
    for A, b in motions:
        f = lambda x: aff(A, b, x)
        mirrors = []
        image = lambda x: x if not mirrors else run(mirrors, x)
        for p in ((0.0, 0.0), (1.0, 0.0), (0.0, 1.0)):
            q = image(p)
            if not close(q, f(p), 1e-9):
                mirrors.append(swap(q, f(p)))
        used.append(len(mirrors))
        for x in ((0.3, -2.0), (5.0, 1.7), (-4.0, 0.2)):
            assert close(image(x), f(x), 1e-9)
    assert max(used) <= 3 and used[-1] == 0 and used[2] == 3
    # (x, y) -> (y + 1, x + 3)
    S, b = ((0, 1), (1, 0)), (1, 3)
    f = lambda x: aff(S, b, x)
    t = tuple(Fr(p + q, 2) for p, q in zip(b, ap(S, b)))
    m = tuple(Fr(p - q, 4) for p, q in zip(b, ap(S, b)))
    assert f((7, 9)) == (10, 10) and t == (2, 2) and m == (Fr(-1, 2), Fr(1, 2)) and ap(S, t) == t
    assert m[1] == m[0] + 1 and f((0, 1)) == (2, 3) and f(f((7, 9))) == (11, 13)
    for x in ((0, 0), (4, -1)):
        assert f(x) == add(add(ap(S, sub(x, m)), m), t)
    # a real point x stays exactly when Q(x, 1) = 0: the two ends of the third matrix
    for x in ((1 + math.sqrt(5)) / 2, (1 - math.sqrt(5)) / 2):
        assert close(form(THREE, (x, 1)), 0) and close((2 * x + 1) / (x + 1), x)
    # one fixed point inside for the first matrix, one on the edge for the second
    z = complex(-0.5, math.sqrt(3) / 2)
    assert abs(-1 / (z + 1) - z) < 1e-12 and form(TWO, (1, 1)) == 0 and (2 * 1 - 1) / 1 == 1


def run(mirrors, x):
    for m in mirrors:
        x = m(x)
    return x


def checks_answers():
    """Section 9: the answers of the exercises."""
    M = ((Fr(-3, 5), Fr(4, 5)), (Fr(4, 5), Fr(3, 5)))
    n = (2 / math.sqrt(5), -1 / math.sqrt(5))
    for x in ((1, 0), (0, 1), (3, -2)):
        assert close(reflect(n, x), tuple(float(e) for e in ap(M, x)))
    assert ap(M, (1, 0)) == (Fr(-3, 5), Fr(4, 5)) and ap(M, (1, 2)) == (1, 2)
    J = ((0, -1), (1, 0))
    assert aff(J, (3, 1), (1, 2)) == (1, 2) and aff(J, (3, 1), (5, 7)) == (3 - 7, 5 + 1)
    assert mul(mul(shx(-1), shy(1)), shx(-1)) == J
    assert (ap(shx(-1), (1, 0)), ap(shy(1), (1, 0)), ap(shx(-1), (1, 1))) == ((1, 0), (1, 1), (0, 1))
    assert close(math.tan(math.pi / 4), 1)
    assert (speed(2), speed(Fr(3, 2)), speed(3)) == (Fr(3, 5), Fr(5, 13), Fr(4, 5)) and 2 * Fr(3, 2) == 3
    assert Fr(9 - 1, 9 + 1) == Fr(4, 5) and Fr(3, 5) + Fr(5, 13) == Fr(64, 65)
    A = ((5, -8), (2, -3))
    assert det(A) == 1 and tr(A) == 2 and all(form(A, (x, y)) == 2 * (x - 2 * y) ** 2 for x, y in ((1, 0), (3, 7), (-2, 5)))
    assert orbit(A, (1, 0), 3) == [(1, 0), (5, 2), (9, 4)] and all(x - 2 * y == 1 for x, y in orbit(A, (1, 0), 9))
    f = lambda x: aff(((1, 0), (0, -1)), (1, 4), x)
    assert f((6, 9)) == (7, 4 - 9) and f((6, 2)) == (7, 2) and f(f((6, 9))) == (8, 9)


def checks():
    checks_linear()
    checks_affine()
    checks_shears()
    checks_types()
    checks_motions()
    checks_answers()


def fig_square(lang):
    T = {'en': {'id': 'the square', 'rot': 'rotation by 60°', 'mir': 'mirror at 30°', 'sca': 'scaling', 'she': 'shear',
                'pro': 'projection'},
         'sr': {'id': 'квадрат', 'rot': 'ротација за 60°', 'mir': 'огледало, 30°', 'sca': 'скалирање',
                'she': 'смицање', 'pro': 'пројекција'}}[lang]
    u = 60
    # the origin of each panel inside its frame of 166 x 146
    cells = [('id', 0, 0, 56, 112), ('rot', 1, 0, 78, 112), ('mir', 2, 0, 48, 96),
             ('sca', 0, 1, 42, 116), ('she', 1, 1, 26, 112), ('pro', 2, 1, 56, 112)]
    square = [(0, 0), (1, 0), (1, 1), (0, 1)]
    letter = [[(0.27, 0.15), (0.27, 0.85), (0.78, 0.85)], [(0.27, 0.52), (0.62, 0.52)]]
    b = []
    for key, col, row, ox, oy in cells:
        x0, y0 = 11 + 176 * col, 9 + 154 * row
        A = FIVE.get(key, ((1, 0), (0, 1)))
        X = lambda v: (x0 + ox + u * v[0], y0 + oy - u * v[1])
        b.append(f'  <rect x="{x0}" y="{y0}" width="166" height="148" rx="10" fill="#38bdf8" fill-opacity="0.05" '
                 f'stroke="#94a3b8" stroke-opacity="0.25" stroke-width="1"/>')
        b.append(text(x0 + 10, y0 + 19, T[key], WHITE, 11.5, bold=True))
        d = det(A)
        lab = str(round(d)) if close(d, round(d)) else num(d, lang, 1)
        b.append(text(x0 + 156, y0 + 19, 'det = ' + lab.replace('-', '−'), GOLD, 11.5, 'end'))
        b.append(line((x0 + 8, y0 + oy), (x0 + 158, y0 + oy), GREY, 0.7, opacity=0.6))
        b.append(line((x0 + ox, y0 + 30), (x0 + ox, y0 + 142), GREY, 0.7, opacity=0.6))
        if key != 'id':
            b.append(poly([X(p) for p in square], GREY, 0.0, GREY, 1, '3 3'))
        if key == 'mir':
            e = (math.cos(math.pi / 6), math.sin(math.pi / 6))
            b.append(line(X((-0.55 * e[0], -0.55 * e[1])), X((1.98 * e[0], 1.98 * e[1])), GOLD, 1.4, '6 4'))
        if key == 'pro':
            for q in ((0.27, 0.85), (0.78, 0.85), (0, 1), (1, 1)):
                b.append(line(X(q), X((q[0], 0)), GREY, 0.8, '2 3', 0.8))
            for s in letter:
                b.append(polyline([X(q) for q in s], GREY, 2.4, 0.45))
            b.append(line(X((0, 0)), X((1, 0)), BLUE, 4))
            b.append(line(X((0.27, 0)), X((0.78, 0)), PINK, 4))
            continue
        img = [X(ap(A, q)) for q in square]
        b.append(poly(img, BLUE, 0.22, BLUE, 1.4))
        for s in letter:
            b.append(polyline([X(ap(A, q)) for q in s], PINK, 3))
    return b


def fig_orbits(lang):
    T = {'en': {1: 'an ellipse', 2: 'parallel lines', 3: 'a hyperbola', 'area': 'every triangle 0, v, Av has the area 1/2'},
         'sr': {1: 'елипса', 2: 'паралелне праве', 3: 'хипербола', 'area': 'сваки троугао 0, v, Av има површину 1/2'}}[lang]
    b = []
    forms = {1: 'x^{2} + xy + y^{2} = 1', 2: '(x − y)^{2} = 1', 3: 'x^{2} − xy − y^{2} = 1'}
    # panel: matrix, first power of the orbit, number of points, centre of the window, scale
    panels = {1: (ONE, 0, 7, (0, 0), 53), 2: (TWO, -2, 6, (1.35, 0.5), 22.5), 3: (THREE, -2, 5, (2.2, 0), 22.5)}
    for k, (A, first, n, mid, u) in panels.items():
        x0, y0, w, h = 9 + 176 * (k - 1), 56, 170, 208
        cx, cy = x0 + w / 2, y0 + h / 2
        X = lambda v: (cx + u * (v[0] - mid[0]), cy - u * (v[1] - mid[1]))
        inside = lambda v, m=4: (x0 + m <= X(v)[0] <= x0 + w - m) and (y0 + m <= X(v)[1] <= y0 + h - m)
        b.append(f'  <rect x="{x0}" y="{y0}" width="{w}" height="{h}" rx="10" fill="#38bdf8" fill-opacity="0.05" '
                 f'stroke="#94a3b8" stroke-opacity="0.25" stroke-width="1"/>')
        b.append(text(x0 + 12, y0 - 30, f'tr A = {k}', GOLD, 13, bold=True))
        b.append(text(x0 + w - 8, y0 - 30, T[k], WHITE, 11.5, 'end', True))
        b.append(text(x0 + 12, y0 - 10, forms[k], BLUE, 12))
        b.append(line((x0 + 4, X((0, 0))[1]), (x0 + w - 4, X((0, 0))[1]), GREY, 0.7, opacity=0.6))
        b.append(line((X((0, 0))[0], y0 + 4), (X((0, 0))[0], y0 + h - 4), GREY, 0.7, opacity=0.6))
        for i in range(-6, 8):
            for j in range(-6, 7):
                if inside((i, j)):
                    b.append(dot(X((i, j)), 1.1, '#475569'))
        # the orbit, computed with the matrix and its inverse
        inv = ((A[1][1], -A[0][1]), (-A[1][0], A[0][0]))
        v = (1, 0)
        for _ in range(-first):
            v = ap(inv, v)
        orbit = [v]
        while len(orbit) < n:
            orbit.append(ap(A, orbit[-1]))
        for i, (p, q) in enumerate(zip(orbit, orbit[1:])):
            assert area(p, q) == 1
            if inside(p) and inside(q):
                b.append(poly([X((0, 0)), X(p), X(q)], PURPLE if i % 2 else PINK, 0.26))
        # the curve Q = 1
        if k == 1:
            pts = []
            for i in range(121):
                t = 2 * math.pi * i / 120
                r = 1 / math.sqrt(1 + math.cos(t) * math.sin(t))
                pts.append(X((r * math.cos(t), r * math.sin(t))))
            b.append(polyline(pts, BLUE, 1.8))
        if k == 2:
            for s, op in ((1, None), (-1, 0.45)):
                ts = [t / 50 for t in range(-400, 401) if inside((t / 50, t / 50 - s))]
                b.append(line(X((ts[0], ts[0] - s)), X((ts[-1], ts[-1] - s)), BLUE, 1.8, opacity=op))
        if k == 3:
            for s, op in ((1, None), (-1, 0.45)):
                pts = []
                for i in range(-900, 901):
                    y = i / 200
                    x = (y + s * math.sqrt(5 * y * y + 4)) / 2
                    if inside((x, y)):
                        assert close(x * x - x * y - y * y, 1, 1e-9)
                        pts.append(X((x, y)))
                b.append(polyline(pts, BLUE, 1.8, op))
            for m in ((math.sqrt(5) - 1) / 2, -(math.sqrt(5) + 1) / 2):
                ts = [t / 100 for t in range(-900, 901) if inside((t / 100, m * t / 100))]
                b.append(line(X((ts[0], m * ts[0])), X((ts[-1], m * ts[-1])), GOLD, 1, '4 4', 0.8))
        for p in orbit:
            if inside(p):
                b.append(dot(X(p), 3.4, WHITE))
        off = {1: ((7, 13), (6, -7), (-7, -7)), 2: ((6, 12), (6, 12), (6, 12)), 3: ((4, 14), (6, 12), (1, 17))}[k]
        i0 = orbit.index((1, 0))
        for name, p, (dx, dy) in zip(('v', 'Av', 'A^{2}v'), orbit[i0:], off):
            b.append(text(X(p)[0] + dx, X(p)[1] + dy, name, WHITE, 11, 'end' if dx < -5 else 'start'))
    b.append(text(270, 296, T['area'], GREY, 12, 'middle'))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('affine_unit_square', lang, fig_square(lang))
        write('affine_three_orbits', lang, fig_orbits(lang))
    print('all checks passed')


if __name__ == '__main__':
    main()
