#!/usr/bin/env python3
"""Figures of lesson `multiple_integrals_change_of_variables` (multiple integrals and change of variables).

  polar_cell        left the plane of the numbers r and phi with a grid of equal rectangles, right the plane with the
                    polar grid; two rectangles of the area 0.5 * pi/6 become pieces with the areas 1.25 and 2.25 times
                    as large: the factor is the mean radius of the piece
  shell_potential   a spherical shell with the ring at the angle theta and the distances R, r, s; below, in the same
                    horizontal scale, the strength of its gravity (0 inside, GM/r^2 outside) and its potential
                    (-GM/R inside, -GM/r outside)

The script also checks every number of the lesson: the integrals by Simpson's rule or by the double exponential rule,
in the other order or in other coordinates where the lesson has them, the speed of an area on a polygon that is moved
by the pendulum with friction (Runge and Kutta), the theorem on parallel axes on a cloud of points, Newton's theorem by
the direct sum over all rings of all shells, and the answers of the exercises.

Usage: python3 figures/intro_multiple.py <out_dir>
"""
import math
import re
import sys
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24'
PI, E, G = math.pi, math.e, math.gamma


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


def poly(points, color, opacity, width=1.4):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    return (f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}" stroke="{color}" stroke-width="{width}" '
            f'stroke-linejoin="round"/>')


def polyline(points, color, width, opacity=None, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    o = (f' stroke-opacity="{opacity}"' if opacity else '') + (f' stroke-dasharray="{dash}"' if dash else '')
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def arrow(p, q, color, width, head=7):
    a = math.atan2(q[1] - p[1], q[0] - p[0])
    wings = [(q[0] - head * math.cos(a + s), q[1] - head * math.sin(a + s)) for s in (0.42, -0.42)]
    return line(p, q, color, width) + '\n' + polyline([wings[0], q, wings[1]], color, width)


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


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


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if k % 2 else 2) * f(a + k * h) for k in range(1, n)))


def double(f, a, b, lo, hi, n=240):
    """The iterated integral of f(x, y), first over y from lo(x) to hi(x), then over x from a to b."""
    return simpson(lambda x: simpson(lambda y: f(x, y), lo(x), hi(x), n), a, b, n)


def unit(f, h=1 / 64):
    """The integral over (0, 1) by the double exponential rule; f gets x and 1 - x, both without cancellation."""
    s = 0
    for k in range(-280, 281):
        u = PI / 2 * math.sinh(k * h)
        x, y = 1 / (1 + math.exp(-2 * u)), 1 / (1 + math.exp(2 * u))
        s += f(x, y) * 2 * x * y * PI / 2 * math.cosh(k * h)
    return s * h


def ray(f, h=1 / 64):
    """The integral over (0, oo) by the double exponential rule, x = exp(pi/2 sinh t)."""
    s = 0
    for k in range(-280, 281):
        x = math.exp(PI / 2 * math.sinh(k * h))
        s += f(x) * x * PI / 2 * math.cosh(k * h)
    return s * h


def exp(x):
    return math.exp(x) if x > -700 else 0.0


def slope(f, x, h=1e-5):
    return (f(x + h) - f(x - h)) / (2 * h)


def det3(m):
    (a, b, c), (d, e, f), (g, h, i) = m
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def jacobian(F, p):
    """The determinant of the partial derivatives of F, a map of the space, at p."""
    cols = [[slope(lambda t: F(*p[:j], t, *p[j + 1:])[i], p[j]) for i in range(3)] for j in range(3)]
    return det3(cols)


def polygon_area(q):
    return sum(a[0] * b[1] - b[0] * a[1] for a, b in zip(q, q[1:] + q[:1])) / 2


def flow(field, p, t, steps=400):
    """The place that p reaches in the time t, by the method of Runge and Kutta."""
    h = t / steps
    for _ in range(steps):
        a = field(p)
        b = field([x + h / 2 * k for x, k in zip(p, a)])
        c = field([x + h / 2 * k for x, k in zip(p, b)])
        d = field([x + h * k for x, k in zip(p, c)])
        p = [x + h / 6 * (k + 2 * l + 2 * m + n) for x, k, l, m, n in zip(p, a, b, c, d)]
    return p


def checks_slices():
    # the sums over a grid with unequal cells and arbitrary points come close to the integral
    xs = [(k / 160) ** 1.3 for k in range(161)]
    ys = [2 * (k / 160) ** 0.8 for k in range(161)]
    total = sum(math.sin(x0 + 0.37 * (x1 - x0)) * (y0 + 0.81 * (y1 - y0)) ** 2 * (x1 - x0) * (y1 - y0)
                for x0, x1 in zip(xs, xs[1:]) for y0, y1 in zip(ys, ys[1:]))
    exact = (1 - math.cos(1)) * 8 / 3
    assert close(double(lambda x, y: math.sin(x) * y * y, 0, 1, lambda x: 0, lambda x: 2), exact)
    assert abs(total - exact) < 0.03
    # possible in one order only
    v = (1 - 1 / E) / 2
    assert close(double(lambda x, y: exp(-y * y), 0, 1, lambda x: x, lambda x: 1), v, 1e-8)
    assert close(simpson(lambda y: y * exp(-y * y), 0, 1), v)
    shown(v, '0.31606')
    shown(1 / E, '0.368')
    shown(1 / (2 * E), '0.184')
    assert 1 / (2 * E) < v < 0.5

    # two orders, two values
    def f(x, y):
        return (x * x - y * y) / (x * x + y * y) ** 2
    for x in (0.2, 0.5, 1):
        for y in (0.1, 0.7):
            assert close(slope(lambda t: t / (x * x + t * t), y), f(x, y), 1e-6) and f(y, x) == -f(x, y)
        assert close(simpson(lambda y: f(x, y), 0, 1), 1 / (1 + x * x))
        assert close(simpson(lambda y: abs(f(x, y)), 0, x), 1 / (2 * x))
    assert close(simpson(lambda x: 1 / (1 + x * x), 0, 1), PI / 4)


def checks_variables():
    v = E - 1 / E                                          # the square on its corner, cut by vertical lines
    halves = [double(lambda x, y: exp(x + y), a, a + 1, lambda x: abs(x) - 1, lambda x: 1 - abs(x)) for a in (-1, 0)]
    assert close(sum(halves), v)
    shown(v, '2.3504')
    shown(v / 2, '1.1752')
    assert close(double(lambda u, w: exp(u) / 2, -1, 1, lambda u: -1, lambda u: 1), v)
    # the rectangle in the field (sin x, y): its sides at the time t are 2 arctan(e^t) and e^t
    for t in (0, 0.7):
        X, Y = 2 * math.atan(math.exp(t)), math.exp(t)
        assert close(slope(lambda s: 2 * math.atan(math.exp(s)), t), math.sin(X), 1e-8)
        speed = slope(lambda s: 2 * math.atan(math.exp(s)) * math.exp(s), t)
        assert close(speed, double(lambda x, y: math.cos(x) + 1, 0, X, lambda x: 0, lambda x: Y), 1e-7)
    shown(1 + PI / 2, '2.5708')
    # a curved example: a disc of states of the pendulum with friction c = 0.3 is moved for the time 2
    c, t = 0.3, 2.0

    def pendulum(p):
        return p[1], -math.sin(p[0]) - c * p[1]
    disc = [[1 + 0.8 * math.cos(2 * PI * k / 600), 0.5 + 0.8 * math.sin(2 * PI * k / 600)] for k in range(600)]
    moved = [flow(pendulum, p, t, 60) for p in disc]
    assert close(polygon_area(moved) / polygon_area(disc), exp(-c * t), 1e-4)
    back = flow(pendulum, flow(pendulum, [1.0, 0.5], t), -t)
    assert math.dist(back, [1.0, 0.5]) < 1e-8


def checks_coordinates():
    cell = 0.5 * PI / 6
    shown(cell, '0.2618')
    for r, s in ((1, '0.3272'), (2, '0.5890')):
        assert close(PI / 6 * simpson(lambda x: x, r, r + 0.5), (r + 0.25) * cell)
        shown((r + 0.25) * cell, s)
    assert close(2 * PI * simpson(lambda r: (1 - r * r) * r, 0, 1), PI / 2)
    assert close(simpson(lambda z: PI * z, 0, 1), PI / 2)

    def sph(r, a, f):
        return r * math.sin(a) * math.cos(f), r * math.sin(a) * math.sin(f), r * math.cos(a)

    def cyl(r, f, z):
        return r * math.cos(f), r * math.sin(f), z
    for p in ((1.3, 0.8, 2.1), (0.4, 2.5, -1)):
        assert close(jacobian(sph, p), p[0] ** 2 * math.sin(p[1]), 1e-8)
        assert close(jacobian(cyl, p), p[0], 1e-8)
    # Archimedes: a zone of the sphere has the area 2 pi R times its height
    R, a, b = 1.7, 0.4, 1.9
    assert close(simpson(lambda x: 2 * PI * R * math.sin(x) * R, a, b), 2 * PI * R * (R * math.cos(a) - R * math.cos(b)))
    assert close(simpson(lambda x: 2 * PI * R * math.sin(x) * R, 0, PI), 4 * PI * R * R)
    assert close(4 * PI * ray(lambda r: r * r * exp(-r * r)), PI ** 1.5)
    assert close(2 * PI * ray(lambda r: r * exp(-r * r)), PI)
    # the bodies as piles of horizontal discs
    ball = 4 / 3 * PI * R ** 3
    assert close(simpson(lambda z: PI * (R * R - z * z), -R, R), ball)
    assert close(4 * PI * simpson(lambda r: r * r, 0, R), ball)
    for al in (0.5, PI / 3):
        ca, h = R * math.cos(al), R * (1 - math.cos(al))
        cone = simpson(lambda z: PI * (z * math.tan(al)) ** 2, 0, ca)
        cap = simpson(lambda z: PI * (R * R - z * z), ca, R)
        assert close(cone, PI * (R * math.sin(al)) ** 2 * ca / 3)
        assert close(cap, PI * h * h * (3 * R - h) / 3)
        assert close(cone + cap, 2 / 3 * PI * R ** 3 * (1 - math.cos(al)))
    A, B, C = 1.2, 0.7, 2
    assert close(simpson(lambda z: PI * A * B * (1 - z * z / C ** 2), -C, C), 4 / 3 * PI * A * B * C)
    cone, cap = PI * (3 / 4) * (1 / 2) / 3, PI * (1 / 4) * (3 - 1 / 2) / 3
    assert close(cone, PI / 8) and close(cap, 5 * PI / 24) and close(cone + cap, PI / 3)
    assert close(PI / 3, 4 / 3 * PI / 4) and close(2 * PI * (1 / 2), 4 * PI / 4)


def checks_promises():
    assert close(ray(lambda x: 2 * exp(-x * x)) ** 2, PI)
    for p, q in ((0.5, 1.7), (2.3, 0.4), (3, 2)):
        gamma, beta = ray(lambda s: s ** (p + q - 1) * exp(-s)), unit(lambda u, w: u ** (p - 1) * w ** (q - 1))
        assert close(gamma * beta, G(p) * G(q))
    for s, u in ((2.0, 0.3), (0.7, 0.9)):
        assert close(u * -s - s * (1 - u), -s)
        x, y = s * u, s * (1 - u)
        assert close(x + y, s) and close(x / (x + y), u)
    for n in range(1, 12):
        w = PI ** (n / 2) / G(n / 2 + 1)
        assert close(n * w * ray(lambda r: r ** (n - 1) * exp(-r * r)), PI ** (n / 2))


SPEEDS = {}


def checks_mass():
    R = 1.6
    height = simpson(lambda z: z * PI * (R * R - z * z), 0, R) / (2 / 3 * PI * R ** 3)
    assert close(height, 3 * R / 8) and close(simpson(lambda z: z * PI * (R * R - z * z), 0, R), PI * R ** 4 / 4)
    ball = simpson(lambda z: PI * (R * R - z * z) ** 2 / 2, -R, R) / (4 / 3 * PI * R ** 3)      # discs about their axis
    assert close(ball, 2 / 5 * R * R)
    assert close(2 * 4 * PI * simpson(lambda r: r ** 4, 0, R) / (4 / 3 * PI * R ** 3), 6 / 5 * R * R)
    assert close(2 * PI * simpson(lambda r: r ** 3, 0, R) / (PI * R * R), R * R / 2)
    # parallel axes on a cloud of masses with the centre on the axis z
    cloud = [(1 + math.sin(7 * k), math.cos(3 * k) * k, math.sin(5 * k) + k / 9) for k in range(40)]
    M = sum(m for m, _, _ in cloud)
    cx, cy = sum(m * x for m, x, _ in cloud) / M, sum(m * y for m, _, y in cloud) / M
    cloud = [(m, x - cx, y - cy) for m, x, y in cloud]
    a, b = 2.3, -1.1
    assert close(sum(m * ((x - a) ** 2 + (y - b) ** 2) for m, x, y in cloud),
                 sum(m * (x * x + y * y) for m, x, y in cloud) + M * (a * a + b * b))
    # the race: g = 9.81, h = 1
    for name, k, s in (('slides', 0, '4.43'), ('ball', 2 / 5, '3.74'), ('cylinder', 1 / 2, '3.62'), ('hollow', 2 / 3, '3.43'),
                       ('ring', 1, '3.13')):
        v = SPEEDS[name] = math.sqrt(2 * 9.81 / (1 + k))
        assert close(9.81, v * v / 2 + k * v * v / 2)
        shown(v, s)
    assert 0.3308 < 2 / 5


GM, EARTH, MASS = 3.986004e14, 6.371e6, 5.9722e24          # m^3/s^2, m, kg: NASA, Earth Fact Sheet


def checks_newton():
    def dist(r, R, a):
        return math.sqrt(R * R + r * r - 2 * R * r * math.cos(a))
    for r, R in ((2, 1), (0.5, 1), (1.01, 1.4), (3, 0.2)):
        assert close(simpson(lambda a: math.sin(a) / dist(r, R, a), 0, PI) / 2, 1 / max(r, R), 1e-8)
        pull = simpson(lambda a: (r - R * math.cos(a)) / dist(r, R, a) ** 3 * math.sin(a), 0, PI) / 2
        assert close(pull, 1 / r ** 2 if r > R else 0, 1e-7)
        assert close(slope(lambda a: dist(r, R, a), 1.1), R * r * math.sin(1.1) / dist(r, R, 1.1), 1e-7)

    # a round cloud with the density e^(-s): shells and rings added directly, then by Newton's theorem
    def split(r):
        below = simpson(lambda s: s * s * math.exp(-s), 0, r) / r
        return 4 * PI * (below + simpson(lambda s: s * math.exp(-s), r, r + 45))
    for r in (0.8, 2.5):
        direct = sum(double(lambda s, a: 2 * PI * s * s * math.exp(-s) * math.sin(a) / dist(r, s, a), lo, hi,
                            lambda s: 0, lambda s: PI, 400) for lo, hi in ((0, r - 1e-3), (r + 1e-3, r + 30)))
        assert close(direct, split(r), 3e-3)
        mass = 4 * PI * simpson(lambda s: s * s * math.exp(-s), 0, r)
        assert close(slope(lambda x: -split(x), r, 1e-4), mass / r ** 2, 1e-6)
    # the homogeneous ball
    R = 1.5
    for r in (0.6, 1.5):
        inside = 3 / R ** 3 * (simpson(lambda s: s * s, 0, r) / r + simpson(lambda s: s, r, R))
        assert close(inside, (3 * R * R - r * r) / (2 * R ** 3))
        assert close(slope(lambda x: -(3 * R * R - x * x) / (2 * R ** 3), r), r / R ** 3, 1e-8)
    # the tunnel
    k = GM / EARTH ** 3
    half = PI / math.sqrt(k)
    shown(half, '2530')
    shown(half / 60, '42')
    shown(2 * half / 60, '84')
    end = flow(lambda p: (p[1], -k * p[0]), [EARTH, 0.0], half, 4000)
    assert close(end[0], -EARTH, 1e-6) and abs(end[1]) < 1e-3
    orbit = 2 * PI * math.sqrt((EARTH + 4e5) ** 3 / GM) / 60
    shown(orbit, '92')
    assert 90 <= orbit <= 93                                 # NASA, Space Station Orbit Tutorial


def checks_answers():
    v = 2 / 9 * (2 * math.sqrt(2) - 1)
    shown(v, '0.4063')
    assert close(simpson(lambda x: x * x * math.sqrt(1 + x ** 3), 0, 1), v)
    # the given order; y = t^2 makes the lower limit smooth
    assert close(double(lambda t, x: 2 * t * math.sqrt(1 + x ** 3), 0, 1, lambda t: t, lambda t: 1), v, 1e-8)
    shown(PI * math.sqrt(3), '5.4414')
    half = math.sqrt(2)                                    # the ellipse 2x^2 + 2xy + 2y^2 <= 3 cut by vertical lines
    width = unit(lambda x, y: 2 * half * math.sqrt(3 * (2 * half * x) * (2 * half * y)))
    assert close(width, PI * math.sqrt(3)) and close(PI / math.sqrt((2 / 3) ** 2 - (1 / 3) ** 2), PI * math.sqrt(3))
    for x, y in ((1 / math.sqrt(2), 1 / math.sqrt(2)), (math.sqrt(1.5), -math.sqrt(1.5))):       # the ends of the semi-axes
        assert close(2 * x * x + 2 * x * y + 2 * y * y, 3)
    assert close(math.hypot(1 / math.sqrt(2), 1 / math.sqrt(2)), 1)
    assert close(math.hypot(math.sqrt(1.5), math.sqrt(1.5)), math.sqrt(3))
    for R in (3, 5, 40):
        ring = simpson(lambda z: PI * (R * R - z * z) - PI * (R * R - 9), -3, 3)
        assert close(ring, PI * 6 ** 3 / 6, 1e-8)
    shown(PI * 6 ** 3 / 6, '113')
    assert close(simpson(lambda a: math.sin(a) ** 3, 0, PI) / 2, 2 / 3)
    assert SPEEDS['ball'] > SPEEDS['cylinder'] > SPEEDS['hollow'] > SPEEDS['ring']
    for x in (0.3, 0.9):
        low = math.sqrt(1 - x * x)
        assert close(ray(lambda y: 1 / (low + y) ** 2), 1 / low)
    assert close(unit(lambda x, y: 2 / math.sqrt(4 * x * y)), PI)

    # the mine: the slope of G M(r)/r^2 for a density that falls outwards
    def rho(s):
        return 2 + math.cos(s)

    def mass(r):
        return 4 * PI * simpson(lambda s: s * s * rho(s), 0, r, 400)
    for r in (0.5, 1.8):
        mean = mass(r) / (4 / 3 * PI * r ** 3)
        assert close(slope(lambda x: mass(x) / x ** 2, r, 1e-4), 4 * PI * (rho(r) - 2 / 3 * mean), 1e-6)
    mean = MASS / (4 / 3 * PI * EARTH ** 3) / 1000
    shown(mean, '5.51')
    assert 2.7 < 2 / 3 * mean


def checks():
    checks_slices()
    checks_variables()
    checks_coordinates()
    checks_promises()
    checks_mass()
    checks_newton()
    checks_answers()


# ---------------------------------------------------------------- figures

CELLS = ((1, 1.5, BLUE), (2, 2.5, PINK))                    # two pieces with the angles from 30 to 60 degrees


def fig_cell(lang):
    T = {'en': {'left': 'equal rectangles', 'right': 'factor: the mean radius'},
         'sr': {'left': 'једнаки правоугаоници', 'right': 'фактор: средњи полупречник'}}[lang]
    dr, dphi = 0.5, PI / 6
    b = []
    # left: the plane of the numbers r, phi
    x0, y0, ux, uy = 36, 262, 74, 196 / (PI / 2)

    def L(r, f):
        return x0 + ux * r, y0 - uy * f
    for k in range(6):
        b.append(line(L(k * dr, 0), L(k * dr, PI / 2), GREY, 1, opacity=0.9 if k == 0 else 0.45))
    for k in range(4):
        b.append(line(L(0, k * dphi), L(2.5, k * dphi), GREY, 1, opacity=0.9 if k == 0 else 0.45))
        if k:
            b.append(text(x0 - 6, L(0, k * dphi)[1] + 4, f'{30 * k}°', GREY, 10.5, 'end'))
    for r in (1, 2):
        b.append(text(L(r, 0)[0], y0 + 15, str(r), GREY, 11, 'middle'))
    b.append(text(L(2.5, 0)[0], y0 + 15, 'r', GREY, 12, 'middle'))
    b.append(text(x0 - 6, L(0, PI / 2)[1] - 10, 'φ', GREY, 12, 'end'))
    for r1, r2, c in CELLS:
        b.append(poly([L(r1, dphi), L(r2, dphi), L(r2, 2 * dphi), L(r1, 2 * dphi)], c, 0.35))
        p = L((r1 + r2) / 2, 1.5 * dphi)
        b.append(text(p[0], p[1] + 4, num(dr * dphi, lang, 4), WHITE, 10, 'middle'))
    # right: the plane with the polar grid
    c0, u = (316, 262), 81

    def P(r, f):
        return c0[0] + u * r * math.cos(f), c0[1] - u * r * math.sin(f)

    def arc(r, a, e, n=48):
        return [P(r, a + (e - a) * k / n) for k in range(n + 1)]
    for k in range(1, 6):
        b.append(polyline(arc(k * dr, 0, PI / 2), GREY, 1, 0.45))
    for k in range(4):
        b.append(line(c0, P(2.5, k * dphi), GREY, 1, opacity=0.9 if k in (0, 3) else 0.45))
    for r1, r2, c in CELLS:
        ring = arc(r1, dphi, 2 * dphi) + arc(r2, dphi, 2 * dphi)[::-1]
        b.append(poly(ring, c, 0.35))
        # the area of the drawn piece, from its outline, in units of the plane
        area = abs(sum(p[0] * q[1] - q[0] * p[1] for p, q in zip(ring, ring[1:] + ring[:1]))) / 2 / u ** 2
        assert abs(area - (r1 + r2) / 2 * dr * dphi) < 1e-3
        p = P((r1 + r2) / 2, 1.5 * dphi)
        b.append(text(p[0], p[1] + 4, num((r1 + r2) / 2 * dr * dphi, lang, 4), WHITE, 11, 'middle'))
    for r in (1, 2):
        b.append(text(P(r, 0)[0], y0 + 15, str(r), GREY, 11, 'middle'))
    b.append(text(P(2.5, 0)[0], y0 + 15, 'x', GREY, 12, 'middle'))
    b.append(text(c0[0] - 10, P(2.5, PI / 2)[1] + 4, 'y', GREY, 12, 'end'))
    # the map
    b.append(arrow((236, 164), (300, 164), GOLD, 1.8))
    b.append(text(268, 153, 'x = r cos φ', GOLD, 11, 'middle'))
    b.append(text(268, 182, 'y = r sin φ', GOLD, 11, 'middle'))
    b.append(text(L(1.25, 0)[0], 36, T['left'], WHITE, 12.5, 'middle'))
    b.append(text(P(1.25, 0)[0], 36, T['right'], WHITE, 12.5, 'middle'))
    # the two rows of numbers
    m, d = num(dr * dphi, lang, 4), '·'
    b.append(text(L(1.25, 0)[0], 302, f'Δr Δφ = {num(0.5, lang, 1)} {d} π/6', GREY, 12, 'middle'))
    a1, a2 = num(1.25, lang, 2), num(2.25, lang, 2)
    b.append(f'  <text x="{P(1.25, 0)[0]:.1f}" y="302" fill="{GREY}" {F} font-size="12" text-anchor="middle">'
             f'<tspan fill="{BLUE}">{a1}</tspan> {d} {m}<tspan dx="14" fill="{PINK}">{a2}</tspan> {d} {m}</text>')
    return b


def fig_shell(lang):
    T = {'en': {'force': 'strength of gravity', 'pot': 'potential', 'out': 'outside: as if the whole mass',
                'out2': 'were in the centre', 'in': 'inside: a constant potential,', 'in2': 'no force'},
         'sr': {'force': 'јачина гравитације', 'pot': 'потенцијал', 'out': 'споља: као да је сва маса',
                'out2': 'у центру', 'in': 'унутра: потенцијал је сталан,', 'in2': 'силе нема'}}[lang]
    b = []
    u, c = 64, (108, 82)                                     # one radius of the shell in pixels, the centre
    end = 6.3
    # the shell with the ring at the angle theta
    b.append(f'  <circle cx="{c[0]}" cy="{c[1]}" r="{u}" fill="{GOLD}" fill-opacity="0.08" stroke="{GOLD}" '
             f'stroke-width="2.4"/>')
    th, r = math.radians(52), 2.6
    q = (c[0] + u * math.cos(th), c[1] - u * math.sin(th))
    p = (c[0] + u * r, c[1])
    b.append(f'  <ellipse cx="{q[0]:.2f}" cy="{c[1]}" rx="9" ry="{u * math.sin(th):.2f}" fill="none" '
             f'stroke="{PURPLE}" stroke-width="2.4"/>')
    b += [line(c, p, GREY, 1.3), line(c, q, WHITE, 1.5), line(q, p, PURPLE, 1.5)]
    b.append(polyline([(c[0] + 17 * math.cos(th * k / 20), c[1] - 17 * math.sin(th * k / 20)) for k in range(21)],
                      WHITE, 1.1))
    b.append(text(c[0] + 21, c[1] - 7, 'θ', WHITE, 12))
    b.append(text((c[0] + q[0]) / 2 - 7, (c[1] + q[1]) / 2 - 3, 'R', WHITE, 13, 'end'))
    b.append(text((q[0] + p[0]) / 2 + 4, (q[1] + p[1]) / 2 - 7, 's', PURPLE, 14, bold=True))
    b.append(text(c[0] + 1.62 * u, c[1] + 15, 'r', GREY, 13, 'middle'))
    b += [dot(c, 2.6, WHITE), dot(p, 4, BLUE)]
    s = math.dist(p, q) / u
    assert abs(s * s - (1 + r * r - 2 * r * math.cos(th))) < 1e-9
    b.append(text(314, 32, 's² = R² + r² − 2Rr cos θ', PURPLE, 13))
    b.append(text(314, 62, T['out'], WHITE, 12))
    b.append(text(314, 78, T['out2'], WHITE, 12))
    b.append(text(314, 104, T['in'], WHITE, 12))
    b.append(text(314, 120, T['in2'], WHITE, 12))
    # the two graphs in the same horizontal scale
    y0, h1, h2 = 226, 50, 62

    def X(t, v):
        return c[0] + u * t, y0 - (h1 if v > 0 else h2) * v
    b.append(line(X(0, 0), X(end, 0), GREY, 1))
    b.append(line((c[0], y0 - h1 - 8), (c[0], y0 + h2 + 8), GREY, 1))
    b.append(line((X(1, 0)[0], c[1] + 4), (X(1, 0)[0], y0 + h2), GREY, 1, '2 4'))
    grid = [1 + (end - 1) * k / 120 for k in range(121)]
    b.append(polyline([X(0, 0), X(1, 0)], PINK, 2.8))
    b.append(polyline([X(t, 1 / t ** 2) for t in grid], PINK, 2.6))
    b.append(polyline([X(0, -1), X(1, -1)] + [X(t, -1 / t) for t in grid], BLUE, 2.6))
    b.append(text(c[0] - 7, y0 - h1 + 4, 'GM/R²', PINK, 11, 'end'))
    b.append(line((c[0] - 3, y0 - h1), (c[0] + 3, y0 - h1), GREY, 1))
    b.append(text(c[0] - 7, y0 + h2 + 4, '−GM/R', BLUE, 11, 'end'))
    b.append(text(c[0] - 7, y0 + 4, '0', GREY, 11, 'end'))
    for t, n in ((1, 'R'), (2, '2R'), (3, '3R')):
        b.append(line((X(t, 0)[0], y0 - 3), (X(t, 0)[0], y0 + 3), GREY, 1))
        b.append(text(X(t, 0)[0] + (9 if t == 1 else 0), y0 + 14, n, GREY, 11, 'middle'))
    b.append(text(X(end, 0)[0] + 5, y0 + 4, 'r', GREY, 12))
    b.append(text(X(1.62, 0)[0], y0 - 33, T['force'] + '  GM/r²', PINK, 12))
    b.append(text(X(2.1, 0)[0], y0 + 53, T['pot'] + '  −GM/r', BLUE, 12))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('polar_cell', lang, fig_cell(lang))
        write('shell_potential', lang, fig_shell(lang))
    print('all checks passed')


if __name__ == '__main__':
    main()
