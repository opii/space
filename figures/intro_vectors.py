#!/usr/bin/env python3
"""Figures of lesson `vectors_lines_planes` (vectors, lines and planes: geometry in coordinates).

  two_systems         the point P = (5, 5) in two Cartesian systems: the new origin is O' = (2, 1), the new axes are
                      turned by the angle with the cosine 4/5 and the sine 3/5, and P gets the coordinates (4.8, 1.4)
  spherical_triangle  Belgrade, New York and the north pole on the sphere, seen from above Greenland (a parallel
                      projection): three arcs of great circles with their lengths as angles, and the three corners

The script also checks every number of the lesson, with exact fractions where it can: the change of axes, the
diagonals of the cube, the method of Gram and Schmidt, the products of vectors and what a mirror does to them, the
volumes and the distances in the unit cube, the way from Belgrade to New York, and the six exercises.

Usage: python3 figures/intro_vectors.py <out_dir>
"""
import math
import random
import re
import sys
from fractions import Fraction as Fr
from itertools import permutations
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


def text(x, y, s, color, size, anchor='start', bold=False, halo=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    h = ' stroke="#050811" stroke-width="4" stroke-linejoin="round" paint-order="stroke"' if halo else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}{h}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def ring(p, r, color, width, opacity=None):
    extra = f' stroke-opacity="{opacity}"' if opacity else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"{extra}/>')


def poly(points, color, opacity):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    return f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}"/>'


def polyline(points, color, width, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    o = f' stroke-opacity="{opacity}"' if opacity else ''
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def head(p, q, color, size=7):
    """The head of an arrow that ends at q and comes from p."""
    n = math.hypot(q[0] - p[0], q[1] - p[1])
    c, s = (q[0] - p[0]) / n, (q[1] - p[1]) / n
    left = (q[0] - size * c - 0.42 * size * s, q[1] - size * s + 0.42 * size * c)
    right = (q[0] - size * c + 0.42 * size * s, q[1] - size * s - 0.42 * size * c)
    return poly([q, left, right], color, 1)


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def num(x, lang, digits=1):
    s = f'{x:.{digits}f}'.replace('-', '−')
    return s.replace('.', ',') if lang == 'sr' else s


# ------------------------------------------------------------------ vectors as tuples, of any length and any numbers
def inner(x, y):
    return sum(a * b for a, b in zip(x, y))


def add(x, y, t=1):
    """x + t y"""
    return tuple(a + t * b for a, b in zip(x, y))


def times(t, x):
    return tuple(t * a for a in x)


def norm(x):
    return math.sqrt(inner(x, x))


def unit(x):
    return times(1 / norm(x), x)


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def mixed(u, v, w):
    return inner(cross(u, v), w)


def leibniz(rows):
    total = 0
    for p in permutations(range(3)):
        sign = (-1) ** sum(p[i] > p[j] for i in range(3) for j in range(i + 1, 3))
        total += sign * rows[0][p[0]] * rows[1][p[1]] * rows[2][p[2]]
    return total


def angle(x, y):
    """In degrees."""
    return math.degrees(math.acos(max(-1.0, min(1.0, inner(x, y) / (norm(x) * norm(y))))))


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


def same(x, y, tol=1e-9):
    return all(close(a, b, tol) for a, b in zip(x, y))


def tetrahedron(a, b, c, d):
    return abs(mixed(add(b, a, -1), add(c, a, -1), add(d, a, -1))) / 6


# ------------------------------------------------------------------------------------------------ the change of axes
ORIGIN, COS, SIN, POINT = (Fr(2), Fr(1)), Fr(4, 5), Fr(3, 5), (Fr(5), Fr(5))


def to_old(o, c, s, p):
    return (o[0] + p[0] * c - p[1] * s, o[1] + p[0] * s + p[1] * c)


def to_new(o, c, s, q):
    return ((q[0] - o[0]) * c + (q[1] - o[1]) * s, -(q[0] - o[0]) * s + (q[1] - o[1]) * c)


# ----------------------------------------------------------------------------------------------------- the sphere
def place(lat, lon):
    f, l = math.radians(lat), math.radians(lon)
    return (math.cos(f) * math.cos(l), math.cos(f) * math.sin(l), math.sin(f))


BELGRADE, NEW_YORK, POLE = place(44.8, 20.5), place(40.7, -74.0), (0.0, 0.0, 1.0)
EARTH = 6371


def corner(p, q, r):
    """The angle at the corner p of a spherical triangle, in degrees, by orthogonal splitting."""
    return angle(add(q, p, -inner(p, q)), add(r, p, -inner(p, r)))


def arc(p, q, n=80):
    """Points on the shortest great circle from p to q."""
    d = math.radians(angle(p, q))
    e = unit(add(q, p, -inner(p, q)))
    return [add(times(math.cos(d * k / n), p), e, math.sin(d * k / n)) for k in range(n + 1)]


def checks():
    rnd = random.Random(5)
    vec = lambda n=3: tuple(Fr(rnd.randint(-9, 9)) for _ in range(n))

    # 1. axes moved and turned
    assert COS ** 2 + SIN ** 2 == 1
    new = to_new(ORIGIN, COS, SIN, POINT)
    assert new == (Fr(24, 5), Fr(7, 5)) and [float(t) for t in new] == [4.8, 1.4]
    assert to_old(ORIGIN, COS, SIN, new) == POINT
    d = add(POINT, ORIGIN, -1)
    assert d == (3, 4) and inner(d, d) == 25 == inner(new, new)
    assert (new[0] ** 2, new[1] ** 2) == (Fr(2304, 100), Fr(196, 100))
    theta = math.degrees(math.asin(0.6))
    assert f'{theta:.2f}' == '36.87'
    old_angle, new_angle = math.degrees(math.atan2(4, 3)), math.degrees(math.atan2(1.4, 4.8))
    assert (f'{old_angle:.2f}', f'{new_angle:.2f}') == ('53.13', '16.26') and close(old_angle - new_angle, theta)
    assert to_new((0, 0), 0, 1, (1, 0)) == (0, -1) and to_old((0, 0), 0, 1, (1, 0)) == (0, 1)
    for _ in range(50):
        o, p, q = vec(2), vec(2), vec(2)
        assert to_new(o, COS, SIN, to_old(o, COS, SIN, p)) == p == to_old(o, COS, SIN, to_new(o, COS, SIN, p))
        diff = add(to_new(o, COS, SIN, p), to_new(o, COS, SIN, q), -1)
        assert inner(diff, diff) == inner(add(p, q, -1), add(p, q, -1))
        assert to_new((0, 0), COS, SIN, p) == to_old((0, 0), COS, -SIN, p)

    # 2. the scalar product
    assert inner((1, 1, 1), (1, 1, -1)) == 1 and inner((1, 1, 1), (1, -1, -1)) == -1 and inner((1, 1, 1), (1, 1, 1)) == 3
    assert (f'{angle((1, 1, 1), (1, 1, -1)):.2f}', f'{angle((1, 1, 1), (1, -1, -1)):.2f}') == ('70.53', '109.47')
    four = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    assert tuple(sum(c) for c in zip(*four)) == (0, 0, 0)
    assert all(inner(four[i], four[j]) == (3 if i == j else -1) for i in range(4) for j in range(4))
    for _ in range(50):
        x, y = vec(5), vec(5)
        plus, minus = add(x, y), add(x, y, -1)
        assert inner(minus, minus) == inner(x, x) + inner(y, y) - 2 * inner(x, y)
        assert inner(x, y) == (inner(plus, plus) - inner(minus, minus)) / 4
        assert inner(x, y) ** 2 <= inner(x, x) * inner(y, y)
    form = lambda x, y: x[0] * y[0] - x[1] * y[1]
    assert (form((2, 1), (3, 1)) ** 2, form((2, 1), (2, 1)), form((3, 1), (3, 1))) == (25, 3, 8)

    # the method of Gram and Schmidt
    u1, u2, u3 = ((Fr(1), Fr(1), Fr(0)), (Fr(1), Fr(0), Fr(1)), (Fr(0), Fr(1), Fr(1)))
    w1 = u1
    assert inner(w1, w1) == 2 and inner(w1, u2) == 1
    w2 = add(u2, w1, -Fr(1, 2))
    assert w2 == (Fr(1, 2), -Fr(1, 2), 1) and inner(w2, w2) == Fr(3, 2)
    assert inner(w1, u3) == 1 and inner(w2, u3) == Fr(1, 2) and Fr(1, 2) / Fr(3, 2) == Fr(1, 3)
    w3 = add(add(u3, w1, -Fr(1, 2)), w2, -Fr(1, 3))
    assert w3 == (-Fr(2, 3), Fr(2, 3), Fr(2, 3))
    assert inner(w1, w2) == inner(w1, w3) == inner(w2, w3) == 0
    assert [a * b for a, b in zip(w2, w3)] == [-Fr(1, 3), -Fr(1, 3), Fr(2, 3)]
    for w, n, e in ((w1, 2, (1, 1, 0)), (w2, 6, (1, -1, 2)), (w3, 3, (-1, 1, 1))):
        assert same(unit(w), times(1 / math.sqrt(n), e))

    # the Hermitian product: the first factor is conjugated
    herm = lambda x, y: sum(complex(a).conjugate() * b for a, b in zip(x, y))
    z = (1, 1j)
    assert sum(a * a for a in z) == 0 and herm(z, z) == 2
    c, y = 2 - 3j, (4j, 1 + 1j)
    assert herm(z, tuple(c * a for a in y)) == c * herm(z, y)
    assert herm(tuple(c * a for a in z), y) == c.conjugate() * herm(z, y) and herm(y, z) == herm(z, y).conjugate()

    # 3. the vector product, the mixed product and a mirror
    for _ in range(50):
        u, v, w = vec(), vec(), vec()
        n = cross(u, v)
        assert inner(n, u) == inner(n, v) == 0 and cross(v, u) == times(-1, n)
        assert inner(n, n) + inner(u, v) ** 2 == inner(u, u) * inner(v, v)
        assert cross(u, cross(v, w)) == add(times(inner(u, w), v), w, -inner(u, v))
        assert add(add(cross(u, cross(v, w)), cross(v, cross(w, u))), cross(w, cross(u, v))) == (0, 0, 0)
        six = (u[0] * v[1] * w[2] + u[1] * v[2] * w[0] + u[2] * v[0] * w[1]
               - u[2] * v[1] * w[0] - u[0] * v[2] * w[1] - u[1] * v[0] * w[2])
        assert mixed(u, v, w) == six == leibniz((u, v, w)) == mixed(v, w, u) == -mixed(v, u, w)
        assert mixed(u, v, n) == inner(n, n)
        if n != (0, 0, 0) and w != (0, 0, 0):
            assert close(abs(six), norm(n) * norm(w) * abs(math.cos(math.radians(angle(n, w)))), 1e-7)
        floor = lambda x: (x[0], x[1], -x[2])
        wall = lambda x: add(x, (Fr(3, 5), Fr(4, 5), 0), -2 * inner(x, (Fr(3, 5), Fr(4, 5), 0)))
        for S in (floor, wall):
            assert inner(S(u), S(v)) == inner(u, v) and cross(S(u), S(v)) == times(-1, S(n))
            assert mixed(S(u), S(v), S(w)) == -mixed(u, v, w)
        both = lambda x: wall(floor(x))
        assert cross(both(u), both(v)) == both(n) and mixed(both(u), both(v), both(w)) == mixed(u, v, w)
    e1, e2, e3 = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    assert mixed(e1, e2, e3) == 1 and cross(e1, cross(e1, e2)) == (0, -1, 0) and cross(cross(e1, e1), e2) == (0, 0, 0)
    T = [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    assert all(inner(add(p, q, -1), add(p, q, -1)) == 2 for p in T for q in T if p != q)
    assert cross(T[1], T[2]) == (1, -1, -1) and mixed(*T[1:]) == -2 and close(tetrahedron(*T), 1 / 3)
    cut = 0
    for a in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)):
        near = [p for p in T if inner(add(p, a, -1), add(p, a, -1)) == 1]
        assert len(near) == 3 and close(tetrahedron(a, *near), 1 / 6)
        cut += tetrahedron(a, *near)
    assert close(1 - cut, tetrahedron(*T))

    # 4. the distances in the unit cube
    u, v, ba = (Fr(1), Fr(1), Fr(1)), (Fr(-1), Fr(1), Fr(0)), (Fr(1), Fr(0), Fr(0))
    n = cross(u, v)
    assert n == (-1, -1, 2) and mixed(u, v, ba) == -1 and inner(n, n) == 6 and f'{1 / math.sqrt(6):.3f}' == '0.408'
    foot, foot2 = times(Fr(1, 3), u), add(ba, v, Fr(1, 2))
    assert foot == (Fr(1, 3),) * 3 and foot2 == (Fr(1, 2), Fr(1, 2), 0)
    gap = add(foot2, foot, -1)
    assert gap == (Fr(1, 6), Fr(1, 6), -Fr(1, 3)) == times(-Fr(1, 6), n) and inner(gap, gap) == Fr(1, 6)
    least = min(norm(add(add(ba, v, t / 40), u, -s / 40)) for s in range(-40, 81) for t in range(-40, 81))
    assert 1 / math.sqrt(6) <= least < 1 / math.sqrt(6) + 1e-3
    assert f'{1 / math.sqrt(3):.3f}' == '0.577' and inner(u, foot) == 1 and inner(foot, foot) == Fr(1, 3)
    assert cross(ba, u) == (0, -1, 1) and f'{math.sqrt(2) / math.sqrt(3):.3f}' == '0.816'
    assert inner(add(ba, foot, -1), add(ba, foot, -1)) == Fr(2, 3) and Fr(1, 3) + Fr(2, 3) == 1

    # 5. the sphere: Belgrade and New York
    sin, cos = lambda t: math.sin(math.radians(t)), lambda t: math.cos(math.radians(t))
    assert (f'{sin(44.8):.4f}', f'{sin(40.7):.4f}', f'{cos(44.8):.4f}', f'{cos(40.7):.4f}') == (
        '0.7046', '0.6521', '0.7096', '0.7581')
    assert close(20.5 + 74.0, 94.5) and f'{cos(94.5):.5f}' == '-0.07846'
    cosd = inner(BELGRADE, NEW_YORK)
    assert close(cosd, sin(44.8) * sin(40.7) + cos(44.8) * cos(40.7) * cos(94.5)) and f'{cosd:.4f}' == '0.4173'
    assert f'{0.7046 * 0.6521 + 0.7096 * 0.7581 * -0.07846:.4f}' == '0.4173'
    side = angle(BELGRADE, NEW_YORK)
    rad = math.radians(side)
    assert (f'{side:.2f}', f'{rad:.4f}', f'{EARTH * rad:.0f}', f'{6371 * 1.1403:.0f}') == ('65.34', '1.1403', '7265', '7265')
    chord = EARTH * norm(add(BELGRADE, NEW_YORK, -1))
    assert f'{chord:.0f}' == '6878' and close(chord, 2 * EARTH * math.sin(rad / 2), 1e-6)
    way = arc(BELGRADE, NEW_YORK, 4000)
    assert close(sum(norm(add(p, q, -1)) for p, q in zip(way, way[1:])), rad, 1e-7)
    # the triangle with the north pole
    assert close(90 - 44.8, 45.2) and close(90 - 40.7, 49.3)
    assert close(angle(POLE, BELGRADE), 45.2) and close(angle(POLE, NEW_YORK), 49.3)
    at_pole, at_belgrade, at_new_york = (corner(POLE, BELGRADE, NEW_YORK), corner(BELGRADE, POLE, NEW_YORK),
                                         corner(NEW_YORK, POLE, BELGRADE))
    assert close(at_pole, 94.5)
    assert f'{(cos(49.3) - cos(45.2) * cos(65.34)) / (sin(45.2) * sin(65.34)):.4f}' == '0.5553'
    assert f'{cos(at_belgrade):.4f}' == '0.5553' and f'{at_belgrade:.1f}' == '56.3' and f'{at_new_york:.1f}' == '51.1'
    assert f'{at_pole + at_belgrade + at_new_york:.1f}' == '201.9' and close(94.5 + 56.3 + 51.1, 201.9)
    assert close(at_belgrade, angle(cross(BELGRADE, POLE), cross(BELGRADE, NEW_YORK)))
    for _ in range(200):
        p, q, r = (unit([rnd.gauss(0, 1) for _ in range(3)]) for _ in range(3))
        a, b, c, al = angle(q, r), angle(p, r), angle(p, q), corner(p, q, r)
        assert close(cos(a), cos(b) * cos(c) + sin(b) * sin(c) * cos(al))
        assert close(norm(add(q, p, -inner(p, q))), sin(c)) and a <= b + c + 1e-9
    # small triangles: the plane law of cosines in the limit
    b, c, al = 1.1, 0.7, 2.0
    small = lambda e: math.acos(math.cos(e * b) * math.cos(e * c) + math.sin(e * b) * math.sin(e * c) * math.cos(al))
    assert close((small(1e-3) / 1e-3) ** 2, b * b + c * c - 2 * b * c * math.cos(al), 1e-5)

    # the exercises
    assert to_new((1, 2), 0, 1, (4, 3)) == (1, -3) and 3 ** 2 + 1 ** 2 == 10 == 1 ** 2 + 3 ** 2
    x, v = (3, 1, 2), (1, 1, 1)
    assert inner(v, x) == 6 and inner(v, v) == 3 and add(x, v, -2) == (1, -1, 0)
    assert (inner(x, x), inner((2, 2, 2), (2, 2, 2)), inner((1, -1, 0), (1, -1, 0))) == (14, 12, 2)
    iz = tuple(1j * a for a in z)
    both = tuple(a + b for a, b in zip(z, iz))
    assert herm(z, iz) == 2j and close(herm(both, both).real, 4) and herm(z, z) == herm(iz, iz) == 2
    A, B, C, O = (1, 0, 0), (0, 2, 0), (0, 0, 3), (0, 0, 0)
    n = cross(add(B, A, -1), add(C, A, -1))
    assert add(B, A, -1) == (-1, 2, 0) and add(C, A, -1) == (-1, 0, 3) and n == (6, 3, 2) and inner(n, n) == 49
    assert inner(n, A) == inner(n, B) == inner(n, C) == 6 and close(tetrahedron(O, A, B, C), 1)
    assert Fr(1, 3) * Fr(7, 2) * Fr(6, 7) == 1
    beta = math.degrees(math.asin(1 / math.sqrt(3)))
    assert f'{beta:.2f}' == '35.26' and close(2 * beta, angle((1, 1, 1), (1, 1, -1)))
    n = unit(cross(BELGRADE, NEW_YORK))
    top = max(way, key=lambda p: p[2])
    assert f'{n[2]:.3f}' == '-0.590' and f'{math.sqrt(1 - n[2] ** 2):.3f}' == '0.807'
    lat, lon = math.degrees(math.asin(top[2])), math.degrees(math.atan2(top[1], top[0]))
    assert f'{lat:.1f}' == '53.8' and close(top[2], math.sqrt(1 - n[2] ** 2), 1e-6) and f'{lat - 44.8:.0f}' == '9'
    assert -74 < lon < 20.5
    print('checks: axes, scalar product, Gram-Schmidt, vector and mixed product, mirrors, cube, sphere, exercises')


# ------------------------------------------------------------------------------------------------------ the figures
def fig_systems(lang):
    T = {'en': {'title': 'one point, two Cartesian systems', 'old': 'old axes', 'new': 'new axes',
                'turn': 'the turn', 'dist': 'distance from O′'},
         'sr': {'title': 'једна тачка, два Декартова система', 'old': 'старе осе', 'new': 'нове осе',
                'turn': 'окретање', 'dist': 'растојање од O′'}}[lang]
    U = 40
    X = lambda p: (62 + U * float(p[0]), 282 - U * float(p[1]))
    old = lambda s, t: X(to_old(ORIGIN, COS, SIN, (s, t)))           # the new coordinates (s, t) on the paper
    nx, ny = to_new(ORIGIN, COS, SIN, POINT)
    P, O2 = X(POINT), X(ORIGIN)
    b = [text(270, 30, T['title'], WHITE, 13, 'middle', True)]
    # the old axes with their steps
    for end, name, at in (((6.6, 0), 'x', (7, 4)), ((0, 5.75), 'y', (-14, 6))):
        b.append(line(X((0, 0)), X(end), GREY, 1.1))
        b.append(head(X((0, 0)), X(end), GREY))
        b.append(text(X(end)[0] + at[0], X(end)[1] + at[1], name, GREY, 13))
    for k in range(1, 7):
        x, y = X((k, 0)), X((0, k))
        b.append(line((x[0], x[1] - 2.5), (x[0], x[1] + 2.5), GREY, 1))
        if k < 6:
            b.append(line((y[0] - 2.5, y[1]), (y[0] + 2.5, y[1]), GREY, 1))
    # the new axes with their steps
    for end, name, at in (((5.9, 0), 'x′', (6, 0)), ((0, 2.75), 'y′', (-9, -7))):
        b.append(line(O2, old(*end), BLUE, 1.1))
        b.append(head(O2, old(*end), BLUE))
        b.append(text(old(*end)[0] + at[0], old(*end)[1] + at[1], name, BLUE, 13))
    for k in range(1, 6):
        b.append(line(old(k, -0.065), old(k, 0.065), BLUE, 1))
        if k < 3:
            b.append(line(old(-0.065, k), old(0.065, k), BLUE, 1))
    # the two pairs of coordinates
    b.append(line(P, X((5, 0)), GOLD, 1, '4 4'))
    b.append(line(P, X((0, 5)), GOLD, 1, '4 4'))
    b.append(line(X((0, 0)), X((5, 0)), GOLD, 2.6))
    b.append(line(X((0, 0)), X((0, 5)), GOLD, 2.6))
    b.append(line(P, old(nx, 0), PINK, 1, '4 4'))
    b.append(line(P, old(0, ny), PINK, 1, '4 4'))
    b.append(line(O2, old(nx, 0), PINK, 2.6))
    b.append(line(O2, old(0, ny), PINK, 2.6))
    b.append(text(X((2.5, 0))[0], X((0, 0))[1] + 19, 'x = 5', GOLD, 12, 'middle', True))
    b.append(text(X((0, 2.95))[0] - 9, X((0, 2.95))[1] + 4, 'y = 5', GOLD, 12, 'end', True))
    b.append(text(208, 214, 'x′ = ' + num(nx, lang), PINK, 12, 'start', True))
    b.append(text(111, 232, 'y′ = ' + num(ny, lang), PINK, 12, 'end', True))
    # the angle of the turn
    b.append(line(O2, X((4.1, 1)), GREY, 1, '3 4'))
    th = math.asin(0.6)
    b.append(polyline([(O2[0] + 44 * math.cos(th * k / 20), O2[1] - 44 * math.sin(th * k / 20)) for k in range(21)],
                      WHITE, 1.2))
    b.append(text(O2[0] + 53 * math.cos(0.42 * th), O2[1] - 53 * math.sin(0.42 * th) + 4, 'θ', WHITE, 12))
    b.append(dot(X((0, 0)), 2.8, GREY))
    b.append(text(X((0, 0))[0] - 8, X((0, 0))[1] + 15, 'O', GREY, 12, 'end'))
    b.append(dot(O2, 3.2, BLUE))
    b.append(text(O2[0] + 2, O2[1] + 18, 'O′ = (2, 1)', BLUE, 11, 'middle'))
    b.append(dot(P, 4, WHITE))
    b.append(text(P[0] + 5, P[1] - 9, 'P', WHITE, 13, 'middle', True))
    # the values
    x0 = 386
    n1 = lambda t: num(t, lang)
    rows = [(74, T['old'], GOLD, True), (92, 'x = 5,  y = 5', WHITE, False),
            (120, T['turn'], BLUE, True), (138, 'θ = ' + num(math.degrees(th), lang, 2) + '°', WHITE, False),
            (155, f'cos θ = {n1(0.8)},  sin θ = {n1(0.6)}' if lang == 'en' else f'cos θ = {n1(0.8)};  sin θ = {n1(0.6)}',
             WHITE, False),
            (183, T['new'], PINK, True),
            (201, f'x′ = 3 · {n1(0.8)} + 4 · {n1(0.6)} = {n1(nx)}', WHITE, False),
            (218, f'y′ = −3 · {n1(0.6)} + 4 · {n1(0.8)} = {n1(ny)}', WHITE, False),
            (246, T['dist'], PURPLE, True), (264, '3^{2} + 4^{2} = 25', WHITE, False),
            (281, f'{n1(nx)}^{{2}} + {n1(ny)}^{{2}} = 25', WHITE, False)]
    for y, s, color, bold in rows:
        b.append(text(x0, y, s, color, 11, 'start', bold))
    return b


def fig_sphere(lang):
    T = {'en': {'title': 'three great circles make a spherical triangle', 'p': 'Belgrade', 'q': 'New York',
                'n': 'north pole', 'side': 'the third side', 'way': 'the way on the Earth', 'sum': 'the sum of the angles',
                'km': 'km'},
         'sr': {'title': 'три велика круга чине сферни троугао', 'p': 'Београд', 'q': 'Њујорк',
                'n': 'северни пол', 'side': 'трећа страница', 'way': 'пут на Земљи', 'sum': 'збир углова',
                'km': 'km'}}[lang]
    cx, cy, R = 153, 180, 124
    lat, lon = 72, -27
    look = place(lat, lon)
    f, l = math.radians(lat), math.radians(lon)
    right = (-math.sin(l), math.cos(l), 0.0)
    up = (-math.sin(f) * math.cos(l), -math.sin(f) * math.sin(l), math.cos(f))
    assert same(cross(right, up), look)
    X = lambda x: (cx + R * inner(x, right), cy - R * inner(x, up))
    seen = lambda x: inner(x, look) > 0
    b = [text(270, 30, T['title'], WHITE, 13, 'middle', True)]

    def visible(points, color, width, opacity):
        run = []
        for p in points + [None]:
            if p is not None and seen(p):
                run.append(X(p))
            else:
                if len(run) > 1:
                    b.append(polyline(run, color, width, opacity))
                run = []
    for k in range(-60, 90, 15):
        visible([place(k, -180 + 3 * j) for j in range(121)], GREY, 0.7, 0.75 if k == 0 else 0.3)
    for k in range(0, 360, 15):
        visible([place(-90 + 3 * j, k) for j in range(60)], GREY, 0.7, 0.3)
    b.append(ring((cx, cy), R, GREY, 1.2, 0.9))
    # the triangle
    P, Q, N = BELGRADE, NEW_YORK, POLE
    sides = [(arc(N, P), BLUE), (arc(P, Q), GOLD), (arc(Q, N), PINK)]
    inside = [X(x) for pts, _ in sides for x in pts]
    b.append(poly(inside, '#050811', 1))
    b.append(poly(inside, PURPLE, 0.30))
    for pts, color in sides:
        assert all(seen(x) for x in pts)
        b.append(polyline([X(x) for x in pts], color, 2.4))

    def mark(p, q, r, size):
        """The arc of the angle at p: a small circle around p on the sphere, from the side pq to the side pr."""
        e = unit(add(q, p, -inner(p, q)))
        g = add(r, p, -inner(p, r))
        g = unit(add(g, e, -inner(e, g)))
        t = math.radians(corner(p, q, r))
        c, s = math.cos(math.radians(size)), math.sin(math.radians(size))
        ray = lambda a: add(times(math.cos(a), e), g, math.sin(a))
        b.append(polyline([X(add(times(c, p), ray(t * k / 24), s)) for k in range(25)], WHITE, 1.2))
    mark(N, P, Q, 9)
    mark(P, N, Q, 10)
    mark(Q, N, P, 10)
    for p in (P, Q, N):
        b.append(dot(X(p), 3.6, WHITE))
    b.append(text(X(P)[0] + 4, X(P)[1] + 18, T['p'], WHITE, 12, 'middle', True, True))
    b.append(text(X(Q)[0] - 4, X(Q)[1] + 18, T['q'], WHITE, 12, 'middle', True, True))
    b.append(text(X(N)[0], X(N)[1] - 10, T['n'], WHITE, 12, 'middle', True, True))
    d = angle(P, Q)
    mid = [X(pts[40]) for pts, _ in sides]
    deg = lambda t: num(t, lang) + '°'
    b.append(text(mid[0][0] + 9, mid[0][1] - 1, deg(angle(N, P)), BLUE, 12, 'start', True, True))
    b.append(text(mid[1][0], mid[1][1] + 18, deg(d), GOLD, 12, 'middle', True, True))
    b.append(text(mid[2][0] - 9, mid[2][1] - 1, deg(angle(Q, N)), PINK, 12, 'end', True, True))
    aN, aP, aQ = corner(N, P, Q), corner(P, N, Q), corner(Q, N, P)
    b.append(text(X(N)[0] + 1, X(N)[1] + 33, deg(aN), WHITE, 11, 'middle'))
    b.append(text(X(P)[0] - 24, X(P)[1] - 4, deg(aP), WHITE, 11, 'end'))
    b.append(text(X(Q)[0] + 24, X(Q)[1] - 4, deg(aQ), WHITE, 11))
    # the values
    x0 = 306
    rows = [(84, T['side'], GOLD, True),
            (103, f'cos d = cos {deg(45.2)} · cos {deg(49.3)}', WHITE, False),
            (120, f'+ sin {deg(45.2)} · sin {deg(49.3)} · cos {deg(94.5)}', WHITE, False),
            (137, '= ' + num(inner(P, Q), lang, 4), WHITE, False),
            (154, f'd = {deg(d)}', WHITE, False),
            (184, T['way'], BLUE, True),
            (203, f'{EARTH} {T["km"]} · {num(math.radians(d), lang, 4)} = {EARTH * math.radians(d):.0f} {T["km"]}', WHITE, False),
            (233, T['sum'], PURPLE, True),
            (252, f'{deg(aN)} + {deg(aP)} + {deg(aQ)} = {deg(aN + aP + aQ)}', WHITE, False)]
    for y, s, color, bold in rows:
        b.append(text(x0 + (34 if s.startswith(('+', '=')) else 0), y, s, color, 11, 'start', bold))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('two_systems', lang, fig_systems(lang))
        write('spherical_triangle', lang, fig_sphere(lang))
    print('all checks passed')


if __name__ == '__main__':
    main()
