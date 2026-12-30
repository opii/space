#!/usr/bin/env python3
"""Figures of lesson `line_surface_integrals_green_stokes` (line and surface integrals: Green, Gauss, Stokes).

  green_triangles     the pentagon (0, 0), (4, 0), (5, 3), (2, 5), (-1, 2) cut into three triangles: every inner side is
                      run twice, in opposite directions; at the outer sides stand the integrals of x dy - y dx
  stokes_half_sphere  the upper half of the unit sphere, drawn by a computed parallel projection, with the field
                      (-y, x, 0) along its rim, one normal and the curl (0, 0, 2) that passes the disc and the dome

The script also checks every number of the lesson: the line integrals by Simpson's rule, the surface integrals by a
product of two such rules, Schwarz's lantern, the flux of a point charge through several closed surfaces, and the
answers of the exercises.

Usage: python3 figures/intro_stokes.py <out_dir>
"""
import math
import re
import sys
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
W, H = 540, 320
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24'
PI = math.pi
LABELS = []  # (x, y, plain text, size, anchor) of every label, for the check of the viewBox


def rich(s, size):
    parts = re.split(r'([\^_])\{([^}]*)\}', s)
    out = parts[0]
    for k in range(1, len(parts), 3):
        d = 0.42 * size if parts[k] == '^' else -0.28 * size
        out += f'<tspan dy="{-d:.1f}" font-size="{0.72 * size:.1f}">{parts[k + 1]}</tspan>'
        out += f'<tspan dy="{d:.1f}">{parts[k + 2]}</tspan>'
    return out


def text(x, y, s, color, size, anchor='start', bold=False):
    LABELS.append((x, y, re.sub(r'[\^_]\{([^}]*)\}', r'\1', s), size, anchor))
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def polyline(points, color, width, opacity=None, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    o = (f' stroke-opacity="{opacity}"' if opacity else '') + (f' stroke-dasharray="{dash}"' if dash else '')
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def area(points, color, opacity):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    return f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}"/>'


def head(p, u, color, size, opacity=None):
    """an arrow head with its tip at p and the direction u"""
    n = math.hypot(*u)
    ux, uy = u[0] / n, u[1] / n
    a = (p[0] - size * ux + 0.5 * size * uy, p[1] - size * uy - 0.5 * size * ux)
    b = (p[0] - size * ux - 0.5 * size * uy, p[1] - size * uy + 0.5 * size * ux)
    o = f' fill-opacity="{opacity}"' if opacity else ''
    return f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {a[0]:.2f} {a[1]:.2f} L {b[0]:.2f} {b[1]:.2f} Z" fill="{color}"{o}/>'


def arrow(p, q, color, width, size=6.0, opacity=None, dash=None):
    """a segment from p to q with a computed arrow head at q"""
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    e = (q[0] - 0.6 * size * dx / n, q[1] - 0.6 * size * dy / n)
    return [line(p, e, color, width, dash, opacity), head(q, (dx, dy), color, size, opacity)]


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def labels_inside(name):
    """every label, with a generous estimate of its width, stays inside the viewBox"""
    for x, y, s, size, anchor in LABELS:
        w = size * (0.62 * len(s) - 0.3 * s.count(' '))
        x0 = x if anchor == 'start' else x - w if anchor == 'end' else x - w / 2
        assert 4 <= x0 and x0 + w <= W - 4, (name, s, x0, x0 + w)
        assert size <= y <= H - 4, (name, s, y)
    LABELS.clear()


def num(x, lang, digits):
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s


# ---------------------------------------------------------------- numbers

def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1, abs(b))


def shown(x, s):
    """The number x, rounded, is written s in the lesson."""
    d = len(s.split('.')[1]) if '.' in s else 0
    assert f'{x:.{d}f}' == s, (x, s)


def det2(u, v):
    return u[0] * v[1] - u[1] * v[0]


PENTAGON = [(0, 0), (4, 0), (5, 3), (2, 5), (-1, 2)]


def sides(points):
    """the numbers x_k y_{k+1} - x_{k+1} y_k of a polygon"""
    n = len(points)
    return [det2(points[k], points[(k + 1) % n]) for k in range(n)]


def simpson(f, a, b, n=600):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if k % 2 else 2) * f(a + k * h) for k in range(1, n)))


def double(f, a, b, c, d, n=48):
    """The integral of f(u, v) over the rectangle a <= u <= b, c <= v <= d."""
    return simpson(lambda u: simpson(lambda v: f(u, v), c, d, n), a, b, n)


def inner(u, v):
    return sum(x * y for x, y in zip(u, v))


def norm(u):
    return math.sqrt(inner(u, u))


def cross(u, v):
    return u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]


def partial(f, p, k, h=1e-5):
    """The derivative by the k-th variable at the point p, of a function or of a field, by a central difference."""
    a, b = f(*p[:k], p[k] + h, *p[k + 1:]), f(*p[:k], p[k] - h, *p[k + 1:])
    if isinstance(a, tuple):
        return tuple((x - y) / (2 * h) for x, y in zip(a, b))
    return (a - b) / (2 * h)


def first_kind(f, g, a, b, n=600):
    return simpson(lambda t: f(*g(t)) * norm(partial(g, (t,), 0)), a, b, n)


def second_kind(F, g, a, b, n=600):
    return simpson(lambda t: inner(F(*g(t)), partial(g, (t,), 0)), a, b, n)


def curl2(F, p):
    return partial(F, p, 0)[1] - partial(F, p, 1)[0]


def curl(F, p, h=1e-5):
    d = [partial(F, p, k, h) for k in range(3)]     # d[k][i] is the derivative of the i-th component by x_k
    return d[1][2] - d[2][1], d[2][0] - d[0][2], d[0][1] - d[1][0]


def divergence(F, p):
    return sum(partial(F, p, k)[k] for k in range(len(p)))


def coefficients(r, u, v):
    a, b = partial(r, (u, v), 0), partial(r, (u, v), 1)
    return inner(a, a), inner(a, b), inner(b, b)


def surface_first(f, r, box, n=48):
    def slice_(u, v):
        E, G0, G = coefficients(r, u, v)
        return f(*r(u, v)) * math.sqrt(max(0, E * G - G0 ** 2))
    return double(slice_, *box, n)


def flux(F, r, box, n=48):
    return double(lambda u, v: inner(F(*r(u, v)), cross(partial(r, (u, v), 0), partial(r, (u, v), 1))), *box, n)


def sphere(R):
    return lambda t, p: (R * math.sin(t) * math.cos(p), R * math.sin(t) * math.sin(p), R * math.cos(t))


def torus(R, r):
    return lambda u, v: ((R + r * math.cos(u)) * math.cos(v), (R + r * math.cos(u)) * math.sin(v), r * math.sin(u))


def outflow_box(F, p, a, b, c, n=16):
    """The flux of F out of the box at p with the edges a, b, c, where [a, b, c] > 0."""
    total = 0
    for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):     # the faces with the sides x, y, moved by z or not
        near = lambda u, v: tuple(p[i] + u * x[i] + v * y[i] for i in range(3))
        far = lambda u, v: tuple(p[i] + u * x[i] + v * y[i] + z[i] for i in range(3))
        m = cross(x, y)
        total += double(lambda u, v: inner(F(*far(u, v)), m) - inner(F(*near(u, v)), m), 0, 1, 0, 1, n)
    return total


def turn(x, y):
    return -y, x


def hole(x, y):
    q = x * x + y * y
    return -y / q, x / q


def turn3(x, y, z):
    return -y, x, 0.0


def position(x, y, z):
    return x, y, z


def source(x, y, z):
    q = (x * x + y * y + z * z) ** 1.5
    return x / q, y / q, z / q


def wild(x, y, z):
    """a field without any symmetry, for the general formulas"""
    return x * x * y + math.sin(z), math.exp(x) * z - y * z * z, x * y * z + math.cos(y)


SPHERE, UPPER = (0, PI, 0, 2 * PI), (0, PI / 2, 0, 2 * PI)


def checks_lines():
    """section 1"""
    one = lambda *p: 1.0
    for R in (1.0, 2.5):
        wire = lambda t: (R * math.cos(t), R * math.sin(t))
        length, moment = first_kind(one, wire, 0, PI), first_kind(lambda x, y: y, wire, 0, PI)
        assert close(length, PI * R, 1e-8) and close(moment, 2 * R * R, 1e-8)
        assert close(moment / length, 2 * R / PI, 1e-8)
    shown(2 / PI, '0.6366')
    polygons = [2 * n * math.sin(PI / (2 * n)) for n in (1, 2, 4, 8, 1024)]       # inscribed in the half-circle
    assert polygons == sorted(polygons) and 0 < PI - polygons[-1] < 1e-5
    # the work of (-y, x) along two ways from (1, 0) to (0, 1), and the areas that the radius sweeps
    quarter, segment = lambda t: (math.cos(t), math.sin(t)), lambda t: (1 - t, t)
    assert close(second_kind(turn, quarter, 0, PI / 2), PI / 2, 1e-8)
    assert close(second_kind(turn, segment, 0, 1), 1, 1e-8)
    shown(PI / 2, '1.5708')
    corners = [(0, 0)] + [quarter(PI / 2 * k / 2000) for k in range(2001)]
    assert close(sum(sides(corners)) / 2, PI / 4, 1e-6) and sum(sides([(0, 0), (1, 0), (0, 1)])) / 2 == 0.5
    # the second kind by the first, on a curve with a moment of rest (t = 0)
    F, g = (lambda x, y: (x * y + 1, x - y * y)), (lambda t: (t * t, t ** 3))
    for t in (-0.9, -0.3, 0.0, 0.4, 1.0):
        v = (2 * t, 3 * t * t)
        tangential = inner(F(*g(t)), v) / norm(v) if norm(v) else 0
        assert close(tangential * norm(v), inner(F(*g(t)), v))
    # another speed keeps both kinds, the way back changes the sign of the second kind only
    h = lambda x, y: 1 + x * y
    for change, sign in ((lambda s: s * s, 1), (lambda s: 1 - s * s, -1), (lambda s: 1 - s, -1)):
        new = lambda s: g(change(s))
        assert close(first_kind(h, new, 0, 1), first_kind(h, g, 0, 1), 1e-6)
        assert close(second_kind(F, new, 0, 1), sign * second_kind(F, g, 0, 1), 1e-6)


def checks_potentials():
    """section 2"""
    F, f = (lambda x, y: (2 * x * y, x * x + 3 * y * y)), (lambda x, y: x * x * y + y ** 3)
    for p in ((1.0, 2.0), (-0.7, 0.4), (2.3, -1.1)):
        assert close(partial(F, p, 0)[1], 2 * p[0], 1e-8) and close(partial(F, p, 1)[0], 2 * p[0], 1e-8)
        assert all(close(partial(f, p, k), F(*p)[k], 1e-8) for k in (0, 1))
        rays = simpson(lambda t: inner(F(t * p[0], t * p[1]), p), 0, 1)
        assert close(rays, f(*p), 1e-9)
    assert f(1, 2) - f(0, 0) == 10
    for way in (lambda t: (t, 2 * t), lambda t: (t, 2 * t * t), lambda t: (math.sin(PI / 2 * t), 2 * t ** 3)):
        assert close(second_kind(F, way, 0, 1), 10, 1e-8)
    for t in (0.0, 0.25, 0.8, 1.0):
        assert close(inner(F(t, 2 * t), (1, 2)), 4 * t * t + 2 * 13 * t * t) and 4 + 2 * 13 == 30
    # the hole
    for x, y in ((1.0, 2.0), (-0.6, 0.3), (0.2, -1.5)):
        value = (y * y - x * x) / (x * x + y * y) ** 2
        assert close(partial(hole, (x, y), 0)[1], value, 1e-7) and close(partial(hole, (x, y), 1)[0], value, 1e-7)
    for R in (0.1, 1.0, 7.0):
        assert close(second_kind(hole, lambda t: (R * math.cos(t), R * math.sin(t)), 0, 2 * PI), 2 * PI, 1e-7)
    for turns, x0 in ((1, 0.5), (3, 0.5), (0, 5.0)):      # closed curves: ellipses with a moved centre
        g = lambda t: (x0 + 2 * math.cos(t), 1.5 * math.sin(t))
        assert abs(second_kind(hole, g, 0, 2 * PI * max(turns, 1), 3000) - 2 * PI * turns) < 1e-6
    for p in ((1.0, 2.0), (0.3, -0.8)):                   # the angle on the half-plane x > 0
        assert all(close(partial(lambda x, y: math.atan(y / x), p, k), hole(*p)[k], 1e-7) for k in (0, 1))


def rim_of_box(F, a, b, c, d):
    lower, right = second_kind(F, lambda t: (t, c), a, b), second_kind(F, lambda t: (b, t), c, d)
    upper, left = second_kind(F, lambda t: (t, d), a, b), second_kind(F, lambda t: (a, t), c, d)
    return lower + right - upper - left


def checks_green():
    """section 3"""
    F = lambda x, y: (x * x * y - math.sin(y), x * math.exp(y) + y)
    box = (-0.5, 1.2, 0.3, 1.1)
    assert close(double(lambda x, y: curl2(F, (x, y)), *box), rim_of_box(F, *box), 1e-7)
    turned = lambda x, y: (-F(x, y)[1], F(x, y)[0])       # (-Q, P): the outflow of (P, Q)
    assert close(double(lambda x, y: divergence(F, (x, y)), *box), rim_of_box(turned, *box), 1e-7)
    # two patches: a quarter of a ring, and a triangle whose side u = 0 has shrunk to the corner A
    A, B, C = (0.2, -0.1), (1.7, 0.4), (0.9, 1.3)
    ring = lambda u, v: ((1 + u) * math.cos(PI / 2 * v), (1 + u) * math.sin(PI / 2 * v))
    triangle = lambda u, v: tuple(a + u * (1 - v) * (b - a) + u * v * (c - a) for a, b, c in zip(A, B, C))
    for r in (ring, triangle):
        inside = double(lambda u, v: curl2(F, r(u, v)) * det2(partial(r, (u, v), 0), partial(r, (u, v), 1)), 0, 1, 0, 1)
        rim = (second_kind(F, lambda t: r(t, 0), 0, 1) + second_kind(F, lambda t: r(1, t), 0, 1)
               - second_kind(F, lambda t: r(t, 1), 0, 1) - second_kind(F, lambda t: r(0, t), 0, 1))
        assert close(inside, rim, 1e-7)
        for u, v in ((0.3, 0.8), (0.9, 0.1)):             # the computation behind it
            a, b, p = partial(r, (u, v), 0), partial(r, (u, v), 1), r(u, v)
            d = [partial(F, p, k) for k in (0, 1)]
            along = lambda w: tuple(w[0] * d[0][i] + w[1] * d[1][i] for i in (0, 1))
            assert close(inner(along(a), b) - inner(along(b), a), curl2(F, p) * det2(a, b), 1e-7)
            assert det2(a, b) > 0
    # the ring between the circles of the radii 1 and 2, with the field of the hole
    outer = second_kind(hole, lambda t: (2 * math.cos(t), 2 * math.sin(t)), 0, 2 * PI)
    back = second_kind(hole, lambda t: (math.cos(t), -math.sin(t)), 0, 2 * PI)
    assert close(outer, 2 * PI, 1e-7) and close(back, -2 * PI, 1e-7)
    assert abs(double(lambda s, t: s * curl2(hole, (s * math.cos(t), s * math.sin(t))), 1, 2, 0, 2 * PI)) < 1e-7
    # the area from the rim
    assert close(curl2(turn, (0.4, -2.0)), 2, 1e-8)
    a, b = 3.0, 2.0
    for t in (0.1, 1.0, 4.0):
        assert close(inner(turn(a * math.cos(t), b * math.sin(t)), (-a * math.sin(t), b * math.cos(t))), a * b)
    assert close(second_kind(turn, lambda t: (a * math.cos(t), b * math.sin(t)), 0, 2 * PI) / 2, PI * a * b, 1e-8)
    assert sides(PENTAGON) == [0, 12, 19, 9, 0] and sum(sides(PENTAGON)) == 40 and 40 / 2 == 20
    for k, v in enumerate(sides(PENTAGON)):
        p, q = PENTAGON[k], PENTAGON[(k + 1) % 5]
        assert abs(second_kind(turn, lambda t: tuple(x + t * (y - x) for x, y in zip(p, q)), 0, 1) - v) < 1e-8
    parts = [sum(sides([PENTAGON[0], PENTAGON[k], PENTAGON[k + 1]])) / 2 for k in (1, 2, 3)]
    assert parts == [6, 9.5, 4.5] and sum(parts) == 20


def lantern(n, m):
    """The area of the 2mn triangles, from the corners of one of them, and its three sides."""
    c, s = math.cos(PI / n), math.sin(PI / n)
    a, b, top = (c, -s, 0.0), (c, s, 0.0), (1.0, 0.0, 1 / m)
    minus = lambda p, q: tuple(x - y for x, y in zip(p, q))
    normal = cross(minus(b, a), minus(top, a))
    return 2 * m * n * norm(normal) / 2, max(norm(minus(b, a)), norm(minus(top, a)), norm(minus(top, b))), normal


def checks_surfaces():
    """section 4"""
    for u, v in ((0.4, 1.1), (1.9, 5.0)):
        R, r = 2.0, 0.7
        for found, exact in ((coefficients(sphere(R), u, v), (R * R, 0, (R * math.sin(u)) ** 2)),
                             (coefficients(torus(R, r), u, v), (r * r, 0, (R + r * math.cos(u)) ** 2))):
            assert all(abs(x - y) < 1e-8 for x, y in zip(found, exact))
        # the speed of a curve on the surface: u = t, v = t^2
        a, b = partial(torus(R, r), (u, u * u), 0), partial(torus(R, r), (u, u * u), 1)
        E, G0, G = coefficients(torus(R, r), u, u * u)
        w = tuple(x + 2 * u * y for x, y in zip(a, b))
        assert close(norm(w), math.sqrt(E + 2 * G0 * 2 * u + G * (2 * u) ** 2), 1e-8)
        # Lagrange, on a surface whose coordinate lines are not perpendicular, and a graph
        h = lambda x, y: x * x * y + math.sin(y)
        graph = lambda x, y: (x, y, h(x, y))
        E, G0, G = coefficients(graph, u, v)
        assert abs(G0) > 0.1
        a, b = partial(graph, (u, v), 0), partial(graph, (u, v), 1)
        assert close(norm(cross(a, b)), math.sqrt(E * G - G0 ** 2), 1e-7)
        assert close(norm(cross(a, b)), math.sqrt(1 + partial(h, (u, v), 0) ** 2 + partial(h, (u, v), 1) ** 2), 1e-7)
    one = lambda *p: 1.0
    for R, r in ((1.0, 0.3), (2.0, 0.7), (1.0, 1.0)):
        ball, ring = (lambda s: 4 / 3 * PI * s ** 3), (lambda s: 2 * PI ** 2 * R * s * s)
        assert close(surface_first(one, sphere(R), SPHERE), 4 * PI * R * R, 1e-5)
        assert close(surface_first(one, torus(R, r), (0, 2 * PI, 0, 2 * PI)), 4 * PI ** 2 * R * r, 1e-5)
        assert close(partial(ball, (R,), 0), 4 * PI * R * R, 1e-8)
        assert close(partial(ring, (r,), 0), 4 * PI ** 2 * R * r, 1e-8)
    # Schwarz's lantern: radius 1, height 1
    assert abs(lantern(3000, 3000)[0] - 2 * PI) < 1e-5
    assert close(lantern(50, 70)[0], 2 * 50 * math.sin(PI / 50) * math.hypot(1, 70 * (1 - math.cos(PI / 50))), 1e-9)
    areas, longest, tilt = zip(*(lantern(n, n ** 3) for n in (5, 10, 100, 1000)))
    assert list(areas) == sorted(areas) and areas[-1] > 30000 and list(longest) == sorted(longest)[::-1]
    assert longest[-1] < 0.007 and abs(tilt[-1][2]) / norm(tilt[-1]) > 0.9999999      # almost horizontal
    # the half-shell and the belts
    for R in (1.0, 2.0):
        shell = surface_first(one, sphere(R), UPPER)
        assert close(shell, 2 * PI * R * R, 1e-6)
        assert close(surface_first(lambda x, y, z: z, sphere(R), UPPER) / shell, R / 2, 1e-6)
        for t in (0.2, 1.0, 2.5):
            belt = surface_first(one, sphere(R), (t, t + 0.3, 0, 2 * PI))
            assert close(belt, 2 * PI * R * (R * math.cos(t) - R * math.cos(t + 0.3)), 1e-6)
        assert close(flux(position, sphere(R), SPHERE), 4 * PI * R ** 3, 1e-5)
        assert close(4 * PI * R ** 3, 3 * (4 / 3 * PI * R ** 3))
    # new parameters: u and v exchanged (determinant -1) and u = s^2 (determinant 2s > 0)
    r = lambda u, v: (u, v, u * u - u * v)
    old, density = flux(wild, r, (0, 1, 0, 1)), surface_first(lambda x, y, z: 1 + z * z, r, (0, 1, 0, 1))
    for new, sign in ((lambda s, t: r(t, s), -1), (lambda s, t: r(s * s, t), 1)):
        assert close(flux(wild, new, (0, 1, 0, 1)), sign * old, 1e-5)
        assert close(surface_first(lambda x, y, z: 1 + z * z, new, (0, 1, 0, 1)), density, 1e-5)
    p = (0.3, 0.8)
    a, b, q = partial(r, p, 0), partial(r, p, 1), r(*p)
    m = cross(a, b)
    assert close(inner(wild(*q), m), inner(wild(*q), [x / norm(m) for x in m]) * norm(m))
    assert abs(inner(m, a)) < 1e-9 and abs(inner(m, b)) < 1e-9


def checks_gauss():
    """section 5, A and B"""
    # a slanted box: the integral of the divergence and the flux out of the six faces
    p, a, b, c = (0.1, -0.2, 0.3), (1.0, 0.2, 0.0), (-0.1, 0.9, 0.3), (0.2, 0.0, 1.1)
    volume = inner(cross(a, b), c)
    assert volume > 0
    place = lambda x, y, z: tuple(p[i] + x * a[i] + y * b[i] + z * c[i] for i in range(3))
    inside = simpson(lambda x: double(lambda y, z: divergence(wild, place(x, y, z)), 0, 1, 0, 1, 8), 0, 1, 8) * volume
    assert close(inside, outflow_box(wild, p, a, b, c), 1e-5)
    for h in (1e-1, 1e-2, 1e-3):                          # the outflow of a small box per volume
        small = [tuple(h * x for x in e) for e in (a, b, c)]
        assert abs(outflow_box(wild, p, *small, 4) / h ** 3 - divergence(wild, p) * volume) < 3 * h
    # the ball as one block
    R = 1.3
    density = lambda s, t, f: divergence(wild, sphere(s)(t, f)) * s * s * math.sin(t)
    inside = simpson(lambda s: double(lambda t, f: density(s, t, f), *SPHERE, 24), 0, R, 12)
    assert close(inside, flux(wild, sphere(R), SPHERE, 64), 1e-4)
    # three times the volume
    assert close(divergence(position, (0.3, -1.0, 2.0)), 3, 1e-8)
    assert close(flux(position, sphere(R), SPHERE) / 3, 4 / 3 * PI * R ** 3, 1e-5)
    assert close(outflow_box(position, p, a, b, c) / 3, volume, 1e-9)
    # the normal r_u x r_v of the torus points inwards, so the parameters are exchanged
    outwards = lambda v, u: torus(2.0, 0.7)(u, v)
    assert close(flux(position, outwards, (0, 2 * PI, 0, 2 * PI)) / 3, 2 * PI ** 2 * 2.0 * 0.7 ** 2, 1e-6)
    # the charge
    for q in ((0.4, -1.0, 2.0), (-0.2, 0.3, 0.1)):
        assert abs(divergence(source, q)) < 1e-4
    for R in (0.5, 1.0, 3.0):
        assert close(flux(source, sphere(R), SPHERE), 4 * PI, 1e-5)
    star = lambda t, f: tuple((1 + 0.4 * math.sin(t) ** 2 * math.cos(3 * f)) * x for x in sphere(1)(t, f))
    egg = lambda t, f: tuple(m + k * x for m, k, x in zip((0.5, -0.2, 0.3), (1.5, 1.0, 2.0), sphere(1)(t, f)))
    away = lambda t, f: tuple(m + x for m, x in zip((2.0, 0.0, 0.0), sphere(1)(t, f)))
    assert close(flux(source, star, SPHERE, 72), 4 * PI, 1e-4) and close(flux(source, egg, SPHERE, 72), 4 * PI, 1e-4)
    assert abs(flux(source, away, SPHERE, 72)) < 1e-4
    assert abs(flux(source, outwards, (0, 2 * PI, 0, 2 * PI), 72)) < 1e-6     # the origin lies in the hole of the torus
    axes = lambda x, y, z: ((x, 0, 0), (0, y, 0), (0, 0, z))
    assert close(outflow_box(source, (-1.0, -0.5, -0.8), *axes(2.0, 1.7, 1.5), 96), 4 * PI, 1e-5)
    assert abs(outflow_box(source, (0.5, 0.5, 0.5), *axes(1.0, 2.0, 1.0), 48)) < 1e-6
    # the flux through a piece is the area of its shadow
    piece = (0.4, 1.1, 0.2, 1.7)
    shadow = (math.cos(piece[0]) - math.cos(piece[1])) * (piece[3] - piece[2])
    assert close(flux(source, star, piece), shadow, 1e-6)


def checks_stokes():
    """section 5, C"""
    S, rim = sphere(1), lambda t: (math.cos(t), math.sin(t), 0.0)
    disc = lambda s, t: (s * math.cos(t), s * math.sin(t), 0.0)
    for F, value in ((turn3, 2 * PI), (wild, None)):
        rot = lambda x, y, z: curl(F, (x, y, z))
        around = second_kind(F, rim, 0, 2 * PI)
        value = around if value is None else value
        assert close(around, value, 1e-7) and close(flux(rot, S, UPPER), value, 1e-5)
        assert close(flux(rot, disc, (0, 1, 0, 2 * PI)), value, 1e-6)       # another surface with the same rim
        assert abs(flux(rot, S, SPHERE, 96)) < 1e-5                         # a surface without a rim
    assert close(surface_first(lambda x, y, z: 2 * z, S, UPPER), 2 * PI, 1e-6) and 2 * 0.5 * 2 * PI == 2 * PI
    p = (0.6, 0.0, 0.8)
    assert all(abs(x - y) < 1e-9 for x, y in zip(curl(turn3, p), (0, 0, 2)))
    # the computation behind the formula, for a patch in space
    r = lambda u, v: (u + v * v, u * v, math.sin(u) - v)
    for u, v in ((0.2, 0.9), (1.3, -0.4)):
        a, b, q = partial(r, (u, v), 0), partial(r, (u, v), 1), r(u, v)
        d = [partial(wild, q, k) for k in range(3)]
        along = lambda w: tuple(sum(w[k] * d[k][i] for k in range(3)) for i in range(3))
        assert close(inner(along(a), b) - inner(along(b), a), inner(curl(wild, q), cross(a, b)), 1e-7)
    # the whirl around the axis
    whirl = lambda x, y, z: (*hole(x, y), 0.0)
    for q in ((1.0, 2.0, -3.0), (-0.4, 0.7, 0.0)):
        assert norm(curl(whirl, q)) < 1e-7
    assert close(second_kind(whirl, rim, 0, 2 * PI), 2 * PI, 1e-7)


def checks_operators():
    """section 6"""
    for F, value in ((turn, 2), (lambda x, y: (y, 0.0), -1), (lambda x, y: (x, -y), 0)):
        assert abs(curl2(F, (0.7, -1.2)) - value) < 1e-9 and abs(divergence(F, (0.7, -1.2))) < 1e-9
    p, a, b = (0.3, -0.5, 0.8), (1.0, 0.2, -0.3), (0.1, 0.9, 0.4)
    exact = inner(curl(wild, p), cross(a, b))
    for h in (1e-1, 1e-2, 1e-3):                          # the circulation around a small parallelogram per area
        square = ((0, 0), (1, 0), (1, 1), (0, 1))
        corners = [tuple(x + h * (s * y + t * z) for x, y, z in zip(p, a, b)) for s, t in square]
        total = 0
        for k in range(4):
            q, e = corners[k], corners[(k + 1) % 4]
            way = tuple(y - x for x, y in zip(q, e))
            total += simpson(lambda t: inner(wild(*(x + t * w for x, w in zip(q, way))), way), 0, 1, 20)
        assert abs(total / h ** 2 - exact) < 3 * h
    # the mirror in the plane with the unit normal m
    m = (2 / 3, -1 / 3, 2 / 3)
    mirror = lambda *q: tuple(x - 2 * inner(q, m) * y for x, y in zip(q, m))
    seen = lambda *q: mirror(*wild(*mirror(*q)))
    assert close(divergence(seen, p), divergence(wild, mirror(*p)), 1e-7)
    assert all(abs(x + y) < 1e-7 for x, y in zip(curl(seen, p), mirror(*curl(wild, mirror(*p)))))
    # the two zeros
    f = lambda x, y, z: x * x * y * z + math.sin(x * y) + z ** 3
    gradient = lambda x, y, z: (2 * x * y * z + y * math.cos(x * y), x * x * z + x * math.cos(x * y),
                                x * x * y + 3 * z * z)
    assert all(close(partial(f, p, k), gradient(*p)[k], 1e-8) for k in range(3)) and norm(curl(gradient, p)) < 1e-8
    assert abs(sum(partial(lambda *q: curl(wild, q, 1e-3), p, k, 1e-3)[k] for k in range(3))) < 1e-8
    # the Laplacian in polar coordinates
    f = lambda x, y: math.exp(x) * math.sin(2 * y) + x * y ** 3
    laplacian = lambda x, y: -3 * math.exp(x) * math.sin(2 * y) + 6 * x * y
    polar, h = (lambda s, t: f(s * math.cos(t), s * math.sin(t))), 1e-3
    for s, t in ((1.0, 0.3), (0.6, 2.0), (2.0, 5.5)):
        first = partial(polar, (s, t), 0)
        second = (polar(s + h, t) - 2 * polar(s, t) + polar(s - h, t)) / h ** 2
        around = (polar(s, t + h) - 2 * polar(s, t) + polar(s, t - h)) / h ** 2
        exact = laplacian(s * math.cos(t), s * math.sin(t))
        assert abs(second + first / s + around / s ** 2 - exact) < 1e-4
        outflow = partial(lambda w, _: w * partial(polar, (w, t), 0, 1e-4), (s, t), 0, 1e-4) / s
        assert abs(outflow + around / s ** 2 - exact) < 1e-4
    assert all(n * (n - 1) + n - n * n == 0 for n in range(1, 50))
    assert close(1.7 ** 2 * math.cos(2 * 0.4), (1.7 * math.cos(0.4)) ** 2 - (1.7 * math.sin(0.4)) ** 2)


def checks_answers():
    """section 10"""
    helix = lambda t: (math.cos(t), math.sin(t), t)
    length = first_kind(lambda *p: 1.0, helix, 0, 2 * PI)
    mass = first_kind(lambda x, y, z: z, helix, 0, 2 * PI)
    assert close(length, 2 * math.sqrt(2) * PI, 1e-8) and close(mass, 2 * math.sqrt(2) * PI ** 2, 1e-8)
    assert close(mass, length * PI, 1e-8)
    shown(length, '8.8858')
    shown(mass, '27.915')
    F, f = (lambda x, y: (y * y, 2 * x * y + 1)), (lambda x, y: x * y * y + y)
    for p in ((0.4, 1.5), (-1.0, 0.2)):
        assert close(partial(F, p, 0)[1], 2 * p[1], 1e-8) and close(partial(F, p, 1)[0], 2 * p[1], 1e-8)
        assert all(close(partial(f, p, k), F(*p)[k], 1e-8) for k in (0, 1))
    assert f(1, 2) - f(0, 0) == 4 + 2 == 6
    assert close(second_kind(F, lambda t: (t ** 3, 2 * math.sin(PI / 2 * t)), 0, 1), 6, 1e-8)
    ugly = lambda x, y: (math.exp(x * x) - y, x + math.sin(y ** 3))
    around = second_kind(ugly, lambda t: (3 * math.cos(t), 2 * math.sin(t)), 0, 2 * PI, 6000)
    assert close(curl2(ugly, (0.8, 1.1)), 2, 1e-7) and close(around, 12 * PI, 1e-6)
    shown(around, '37.699')
    R, n = 1.5, 8                                         # a loaf cut into n slices
    for k in range(n):
        top, bottom = math.acos(1 - 2 * k / n), math.acos(1 - 2 * (k + 1) / n)
        crust = surface_first(lambda *p: 1.0, sphere(R), (top, bottom, 0, 2 * PI))
        assert close(crust, 4 * PI * R * R / n, 1e-3)
    face = lambda s: (lambda y, z: (s, y, z))
    centre, corner = flux(source, face(1.0), (-1, 1, -1, 1), 96), flux(source, face(1.0), (0, 1, 0, 1), 96)
    assert close(centre, 2 * PI / 3, 1e-6) and close(corner, PI / 6, 1e-6) and close(6 * centre, 4 * PI, 1e-6)
    assert close(3 * corner, 4 * PI / 8, 1e-6)
    assert flux(source, face(0.0), (0.1, 1, 0.1, 1), 12) == 0          # along a face through the charge
    shown(centre, '2.0944')
    shown(corner, '0.5236')
    mass, w, a = 0.8, 2.5, 0.3                            # a mass on a spring
    energy = mass * w * w * a * a / 2
    q, p = (lambda t: a * math.sin(w * t)), (lambda t: mass * a * w * math.cos(w * t))
    action = simpson(lambda t: p(t) * partial(q, (t,), 0), 0, 2 * PI / w)
    assert close(action, PI * mass * w * a * a, 1e-8) and close(action, 2 * PI * energy / w, 1e-8)
    assert close(p(0.3) ** 2 / (2 * mass) + mass * w * w * q(0.3) ** 2 / 2, energy)


def checks():
    checks_lines()
    checks_potentials()
    checks_green()
    checks_surfaces()
    checks_gauss()
    checks_stokes()
    checks_operators()
    checks_answers()


# ---------------------------------------------------------------- figures

def inset(tri, d):
    """the triangle whose sides lie at the distance d inside the sides of the anticlockwise triangle"""
    out = []
    for k in range(3):
        a, b, c = tri[k - 1], tri[k], tri[(k + 1) % 3]
        rows = []
        for p, q in ((a, b), (b, c)):
            ex, ey = q[0] - p[0], q[1] - p[1]
            n = math.hypot(ex, ey)
            nx, ny = -ey / n, ex / n               # the normal to the left, into the triangle
            rows.append((nx, ny, nx * p[0] + ny * p[1] + d))
        (a1, b1, c1), (a2, b2, c2) = rows
        m = a1 * b2 - a2 * b1
        out.append(((c1 * b2 - c2 * b1) / m, (a1 * c2 - a2 * c1) / m))
    return out


def fig_green(lang):
    en = lang == 'en'
    s, ox, oy = 41.0, 103.0, 272.0

    def P(p):
        return ox + s * p[0], oy - s * p[1]

    tris = [[PENTAGON[0], PENTAGON[k], PENTAGON[k + 1]] for k in (1, 2, 3)]
    colors = [BLUE, PINK, PURPLE]
    areas = [det2(t[1], t[2]) / 2 for t in tris]
    assert areas == [6, 9.5, 4.5] and sum(areas) == 20
    body = [text(20, 27, 'Green’s formula: the inner sides cancel' if en else
                 'Гринова формула: унутрашње странице се потиру', WHITE, 13.5, bold=True)]
    for t, c in zip(tris, colors):
        body.append(area([P(p) for p in t], c, 0.10))
    for k in (2, 3):                                # the two inner diagonals
        body.append(line(P(PENTAGON[0]), P(PENTAGON[k]), GREY, 1.0, '4 4', 0.8))
    for t, c in zip(tris, colors):                  # the small loops, anticlockwise
        q = inset(t, 0.17)
        body.append(polyline([P(p) for p in q + q[:1]], c, 1.7))
        for k in range(3):
            a, b = P(q[k]), P(q[(k + 1) % 3])
            f = 0.56
            tip = (a[0] + f * (b[0] - a[0]), a[1] + f * (b[1] - a[1]))
            body.append(head(tip, (b[0] - a[0], b[1] - a[1]), c, 8.5))
    rim = [P(p) for p in PENTAGON]
    body.append(polyline(rim + rim[:1], GOLD, 2.6))
    for k in range(5):
        a, b = rim[k], rim[(k + 1) % 5]
        tip = (a[0] + 0.83 * (b[0] - a[0]), a[1] + 0.83 * (b[1] - a[1]))
        body.append(head(tip, (b[0] - a[0], b[1] - a[1]), GOLD, 10))
    for p in rim:
        body.append(dot(p, 3.2, WHITE))
    names = ['(0, 0)', '(4, 0)', '(5, 3)', '(2, 5)', '(−1, 2)']
    place = [(-6, 19, 'middle'), (8, 19, 'middle'), (9, 5, 'start'), (0, -11, 'middle'), (-9, 5, 'end')]
    for p, n, (dx, dy, anchor) in zip(rim, names, place):
        body.append(text(p[0] + dx, p[1] + dy, n, GREY, 11, anchor))
    numbers = sides(PENTAGON)
    assert numbers == [0, 12, 19, 9, 0]
    for k, v in enumerate(numbers):                 # the integral of x dy - y dx, outside at the middle of the side
        a, b = PENTAGON[k], PENTAGON[(k + 1) % 5]
        ex, ey = b[0] - a[0], b[1] - a[1]
        n = math.hypot(ex, ey)
        m = P(((a[0] + b[0]) / 2 + 0.38 * ey / n, (a[1] + b[1]) / 2 - 0.38 * ex / n))
        body.append(text(m[0], m[1] + 5, str(v), GOLD, 14, 'middle', True))
    centre = [(3.05, 0.92), (2.30, 2.72), (0.22, 2.32)]
    for (x, y), t, c, v in zip(centre, tris, colors, areas):
        assert all(det2((t[(k + 1) % 3][0] - t[k][0], t[(k + 1) % 3][1] - t[k][1]), (x - t[k][0], y - t[k][1])) > 0
                   for k in range(3))
        p = P((x, y))
        body.append(text(p[0], p[1] + 5, num(v, lang, 0 if v == 6 else 1), c, 14, 'middle', True))
    x = 366
    body += [
        text(x, 78, 'at the sides, in gold:' if en else 'на страницама, златно:', GREY, 11.5),
        text(x, 98, 'x_{A}y_{B} − x_{B}y_{A}', GOLD, 14, bold=True),
        text(x, 124, '0 + 12 + 19 + 9 + 0 = 40', GOLD, 11.5),
        text(x, 154, 'area = 40/2 = 20' if en else 'површина = 40/2 = 20', WHITE, 12.5, bold=True),
        text(x, 196, 'inside, the triangles:' if en else 'унутра, троуглови:', GREY, 11.5),
        text(x, 215, '6 + 9.5 + 4.5 = 20' if en else '6 + 9,5 + 4,5 = 20', WHITE, 12.5),
        text(x, 254, 'along a dashed side' if en else 'дуж испрекидане странице', GREY, 11.5),
        text(x, 270, 'the two arrows cancel' if en else 'две стрелице се потиру', GREY, 11.5),
    ]
    write('green_triangles', lang, body)
    labels_inside('green_triangles')


def fig_sphere(lang):
    en = lang == 'en'
    eps, al = math.radians(24), math.radians(28)
    d = (math.cos(eps) * math.cos(al), math.cos(eps) * math.sin(al), math.sin(eps))
    e1 = (-math.sin(al), math.cos(al), 0.0)
    e2 = (-math.sin(eps) * math.cos(al), -math.sin(eps) * math.sin(al), math.cos(eps))
    dot3 = lambda a, b: sum(x * y for x, y in zip(a, b))
    for a, b, v in ((d, d, 1), (e1, e1, 1), (e2, e2, 1), (d, e1, 0), (d, e2, 0), (e1, e2, 0)):
        assert close(dot3(a, b), v)
    R, cx, cy = 118.0, 172.0, 206.0

    def P(p):
        return cx + R * dot3(p, e1), cy - R * dot3(p, e2)

    def sph(th, ph):
        return math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), math.cos(th)

    def pieces(points):
        """cut a curve on the sphere into its front parts and its back parts"""
        front, back, now, side = [], [], [points[0]], dot3(points[0], d) >= 0
        for p in points[1:]:
            s = dot3(p, d) >= 0
            if s != side:
                (front if side else back).append(now)
                now, side = [now[-1]], s
            now.append(p)
        (front if side else back).append(now)
        return front, back

    body = [text(20, 27, 'Stokes’s formula on the upper half-sphere' if en else
                 'Стоксова формула на горњој полусфери', WHITE, 13.5, bold=True)]
    disc = [P(sph(PI / 2, 2 * PI * k / 180)) for k in range(181)]
    outline = [(cx + R * math.cos(PI * k / 90), cy - R * math.sin(PI * k / 90)) for k in range(91)]
    front_rim = [P(sph(PI / 2, al - PI / 2 + PI * k / 90)) for k in range(91)]
    # the dome: the outline above and the front half of the rim below
    body.append(area(outline + front_rim, BLUE, 0.10))
    body.append(area(disc, GOLD, 0.10))
    for k in range(1, 6):                           # parallels
        th = PI / 2 * k / 6
        f, _ = pieces([sph(th, al + PI + 2 * PI * j / 180) for j in range(181)])
        body += [polyline([P(p) for p in c], BLUE, 0.9, 0.42) for c in f if len(c) > 1]
    for k in range(12):                             # meridians
        ph = al + PI / 12 + PI * k / 6
        f, _ = pieces([sph(PI / 2 * j / 60, ph) for j in range(61)])
        body += [polyline([P(p) for p in c], BLUE, 0.9, 0.42) for c in f if len(c) > 1]
    body.append(polyline(outline, BLUE, 1.6))
    back_rim = [P(sph(PI / 2, al + PI / 2 + PI * k / 90)) for k in range(91)]
    body.append(polyline(back_rim, GOLD, 1.4, 0.75, '4 4'))
    # the curl: vertical lines that pass the disc and the dome
    for x, y in ((0.0, 0.0), (0.45 * e1[0], 0.45 * e1[1]), (-0.45 * e1[0], -0.45 * e1[1])):
        top = math.sqrt(1 - x * x - y * y)
        body.append(line(P((x, y, 0)), P((x, y, top)), PURPLE, 1.5, '3 4', 0.9))
        body.append(dot(P((x, y, 0)), 2.2, PURPLE))
        body.append(dot(P((x, y, top)), 2.6, PURPLE))
        body += arrow(P((x, y, top)), P((x, y, top + 0.34)), PURPLE, 2.0, 8)
    body.append(polyline(front_rim, GOLD, 2.6))
    # the field (-y, x, 0) along the rim: tangent arrows
    for k in range(12):
        ph = al + PI / 12 + PI * k / 6
        p, v = sph(PI / 2, ph), (-math.sin(ph), math.cos(ph), 0.0)
        assert close(dot3(p, v), 0) and close(dot3(v, v), 1)
        q = tuple(a + 0.36 * b for a, b in zip(p, v))
        front = dot3(p, d) > 0
        body += arrow(P(p), P(q), PINK, 2.0 if front else 1.4, 7.5, None if front else 0.65)
        body.append(dot(P(p), 2.2, PINK))
    # one normal on the front
    p = sph(math.radians(56), al + math.radians(60))
    q = tuple(1.42 * a for a in p)
    body += arrow(P(p), P(q), WHITE, 2.0, 8)
    body.append(dot(P(p), 2.6, WHITE))
    n = P(q)
    body.append(text(n[0] + 7, n[1] + 3, 'n', WHITE, 14, bold=True))
    x = 338
    body += [
        text(x, 74, 'F = (−y, x, 0)', PINK, 14, bold=True),
        text(x, 92, 'arrows along the rim' if en else 'стрелице дуж руба', GREY, 11.5),
        text(x, 122, '∇ × F = (0, 0, 2)', PURPLE, 14, bold=True),
        text(x, 140, 'lines through both surfaces' if en else 'праве кроз обе површи', GREY, 11.5),
        text(x, 180, 'flux of the curl' if en else 'флукс ротора', GREY, 11.5),
        text(x, 199, 'half-sphere: 2π' if en else 'полусфера: 2π', BLUE, 13.5, bold=True),
        text(x, 218, 'flat disc: 2π' if en else 'раван диск: 2π', GOLD, 13.5, bold=True),
        text(x, 248, 'work of F along the rim' if en else 'рад поља F дуж руба', GREY, 11.5),
        text(x, 267, 'once around: 2π' if en else 'један обилазак: 2π', PINK, 13.5, bold=True),
        text(20, 303, 'seen from the tip of n, the rim runs anticlockwise' if en else
             'гледано са врха вектора n, руб се обилази супротно од казаљке на сату', GREY, 11.5),
    ]
    write('stokes_half_sphere', lang, body)
    labels_inside('stokes_half_sphere')


def main():
    checks()
    for lang in ('en', 'sr'):
        fig_green(lang)
        fig_sphere(lang)
    print('all checks passed')


if __name__ == '__main__':
    main()
