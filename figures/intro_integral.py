#!/usr/bin/env python3
"""Figures of lesson `integral_rules_techniques` (the integral: rules and techniques).

  integral_kinds    four kinds of integral as areas under powers of x: the definite integral of 1/x^2 over [1, 2] with
                    one of Riemann's sums; the improper integral of the second kind of 1/sqrt(x) over (0, 1], a unit
                    square and a tail; the improper integral of the first kind of 1/x^2 over [1, oo), the image of this
                    tail in the mirror y = x, in the same scale; the integral of x^t over [0, 1] for t = 1/2, 1, 3
  separation_field  the slopes of y' = y(1 - y) and of y' = 2 sqrt|y| as short strokes, with solutions computed by the
                    method of Runge and Kutta: on the left the constants 0 and 1 and the solution from 1/10, which
                    reaches 1/2 at ln 9; on the right three of the solutions that leave 0

The script also checks every number of the lesson: Riemann's sums, the table of primitives (against quotients of small
differences), the worked examples, the counterexamples, the volumes, the numbers of the escape and of Kepler's third
law, the coffee, the growth and the answers of the exercises (Simpson's rule for the integrals).

Usage: python3 figures/intro_integral.py <out_dir>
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


def poly(points, color, opacity, stroke=None, width=1.2):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    s = f' stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"' if stroke else ''
    return f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}"{s}/>'


def polyline(points, color, width, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    e = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{e}/>')


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


# ---------------------------------------------------------------- the numbers
def near(x, shown):
    """x rounds to the number `shown`, given as a string with its decimals, for example '40.77' or '8.33e-8'."""
    m, _, e = shown.partition('e')
    unit = 10.0 ** (int(e or 0) - (len(m.split('.')[1]) if '.' in m else 0))
    return abs(x - float(shown)) <= unit / 2 * (1 + 1e-9)


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


def slope(f, x, h=1e-5):
    return (f(x + h) - f(x - h)) / (2 * h)


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + 4 * sum(f(a + h * k) for k in range(1, n, 2)) + 2 * sum(f(a + h * k) for k in range(2, n, 2)))


def riemann(f, a, b, n, where):
    """Riemann's sum with n equal pieces; `where` = 0 for the left ends, 1 for the right ones, 1/2 for the middles."""
    h = (b - a) / n
    return sum(f(a + h * (k + where)) for k in range(n)) * h


def rk4(f, x, y, end, n):
    """Solution of y' = f(x, y) from (x, y) to `end` in n steps of Runge and Kutta, as a list of points."""
    h, out = (end - x) / n, [(x, y)]
    for _ in range(n):
        k1 = f(x, y)
        k2 = f(x + h / 2, y + h / 2 * k1)
        k3 = f(x + h / 2, y + h / 2 * k2)
        k4 = f(x + h, y + h * k3)
        x, y = x + h, y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        out.append((x, y))
    return out


PI, E = math.pi, math.e


def check_kinds():
    # 1.A: the five examples
    assert close(simpson(lambda x: x ** -2, 1, 2), 1 / 2) and close(slope(lambda x: x ** 3 / 3, 1.3), 1.3 ** 2, 1e-7)
    for R in (10, 1e3, 1e6):                       # the definite integrals behind the two improper ones
        assert close(1 - 1 / R, 1, 1.001 / R) and close(2 - 2 / math.sqrt(R), 2, 2.001 / math.sqrt(R))
    assert close(simpson(lambda x: x ** -2, 1, 50, 20000), 1 - 1 / 50, 1e-7)
    assert close(simpson(lambda x: x ** -0.5, 0.01, 1, 20000), 2 - 2 * 0.1, 1e-7)
    for t, area in ((0.5, 2 / 3), (1, 1 / 2), (3, 1 / 4)):
        assert close(simpson(lambda x: x ** t, 0, 1, 200000), area, 1e-7) and close(1 / (t + 1), area)
    # 1.B: Riemann's sums of x^2
    for n, right, left in ((10, '0.385', '0.285'), (100, '0.33835', '0.32835')):
        r, l = riemann(lambda x: x * x, 0, 1, n, 1), riemann(lambda x: x * x, 0, 1, n, 0)
        assert close(r, (n + 1) * (2 * n + 1) / (6 * n * n)) and close(r, float(right)) and close(l, float(left)) and l < 1 / 3 < r
    # 1.D: the jump of an integral with a parameter
    for t in (0.5, 2):
        assert close(simpson(lambda x: t * math.exp(-t * x), 0, 40 / t, 20000), 1, 1e-7)
    # 2.B: the integral of the sign, the wild derivative, the pole
    sgn = lambda x: (x > 0) - (x < 0)
    for x in (-0.5, 0.0, 0.75):
        assert close(riemann(sgn, -1, x, 4000, 0.5), abs(x) - 1, 1e-3)
    wild = lambda x: 2 * x * math.sin(1 / x ** 2) - 2 / x * math.cos(1 / x ** 2)
    assert close(slope(lambda x: x * x * math.sin(1 / x ** 2), 0.4, 1e-6), wild(0.4), 1e-6)
    assert [abs(wild(1 / math.sqrt(2 * PI * n))) > 5 * math.sqrt(n) for n in (1, 100, 10000)] == [True] * 3
    assert -1 / 1 - -1 / -1 == -2


def check_table():
    k, a = 1.7, 1.3
    rows = [(lambda x: x ** 2.4 / 2.4, lambda x: x ** 1.4, (0.4, 2)), (lambda x: math.log(abs(x)), lambda x: 1 / x, (-0.7, 2)),
            (lambda x: math.exp(k * x) / k, lambda x: math.exp(k * x), (-1, 1)),
            (lambda x: -math.cos(k * x) / k, lambda x: math.sin(k * x), (-1, 1)),
            (lambda x: math.sin(k * x) / k, lambda x: math.cos(k * x), (-1, 1)),
            (math.tan, lambda x: 1 / math.cos(x) ** 2, (-1, 1)),
            (lambda x: math.atan(x / a) / a, lambda x: 1 / (a * a + x * x), (-1, 2)),
            (lambda x: math.log(abs((a + x) / (a - x))) / (2 * a), lambda x: 1 / (a * a - x * x), (-3, 0.5, 2)),
            (lambda x: math.asin(x / a), lambda x: 1 / math.sqrt(a * a - x * x), (-1, 0.5)),
            (lambda x: math.log(x + math.sqrt(x * x + a * a)), lambda x: 1 / math.sqrt(x * x + a * a), (-2, 1)),
            (lambda x: math.log(1 + x * x), lambda x: 2 * x / (1 + x * x), (-2, 1)),              # 3.E
            (lambda x: x * math.log(x) - x, math.log, (0.3, 3)),                                  # 3.B
            (lambda x: math.log(abs(x) / math.sqrt(x * x + 1)), lambda x: 1 / (x * (x * x + 1)), (-0.8, 1, 2))]
    for G, g, points in rows:
        for x in points:
            assert close(slope(G, x), g(x), 1e-7 * (1 + abs(g(x))))


def check_techniques():
    # 3.A
    assert close(simpson(lambda t: math.cos(t) ** 2, 0, PI / 2), PI / 4) and close(simpson(lambda t: math.sin(t) ** 2, 0, PI / 2), PI / 4)
    assert close(riemann(lambda x: math.sqrt(1 - x * x), 0, 1, 20000, 0.5), PI / 4, 1e-6)
    assert close(simpson(lambda x: 1 / (1 + x * x), -1, 1), PI / 2)
    for u in (-0.6, 0.3):
        assert close(1 / (1 + (1 / u) ** 2) * (-1 / u ** 2), -1 / (1 + u * u))
    # 3.B
    assert close(simpson(lambda x: x * math.exp(x), 0, 1), 1) and close(simpson(lambda x: x * (1 + x), 0, 1), 5 / 6)
    assert near(E / 2, '1.36') and 5 / 6 < 1 < E / 2 and all(1 + x <= math.exp(x) <= E for x in (0, 0.3, 0.8, 1))
    # 3.C
    for x in (-2, 0.5, 1, 3):
        assert close(1 / (x * (x * x + 1)), 1 / x - x / (x * x + 1))
    assert 1 / (1 * 2) == 1 - 1 / 2
    assert close(simpson(lambda t: 2 / (1 - t * t), 0, 0.5), math.log(3)) and near(math.log(3), '1.0986')
    assert close(2 / (1 - 0.5 ** 2), 8 / 3) and 1 < math.log(3) < 4 / 3
    # 3.D
    for x in (-2.5, 0.4, 2.9):
        t = math.tan(x / 2)
        assert close(t, math.sin(x) / (1 + math.cos(x))) and close(math.sin(x), 2 * t / (1 + t * t))
        assert close(math.cos(x), (1 - t * t) / (1 + t * t)) and close(slope(lambda s: math.tan(s / 2), x), (1 + t * t) / 2, 1e-5)
    G = lambda x: 2 / math.sqrt(3) * math.atan(math.tan(x / 2) / math.sqrt(3))
    full = 2 * PI / math.sqrt(3)
    assert close(G(2 * PI) - G(0), 0) and close(G(PI - 1e-7), PI / math.sqrt(3), 1e-6) and close(G(PI + 1e-7), -PI / math.sqrt(3), 1e-6)
    f = lambda x: 1 / (2 + math.cos(x))
    assert close(simpson(f, 0, 2 * PI), full) and close(simpson(f, 0, PI), full / 2) and near(full, '3.627599')
    assert close(riemann(f, 0, 2 * PI, 8, 0), 97 * PI / 84) and near(97 * PI / 84, '3.6278')
    for a, b in ((2, 1), (5, 4), (3, -1.2)):
        s = math.sqrt(a * a - b * b)
        H = lambda x: x / s - 2 / s * math.atan(b * math.sin(x) / (a + s + b * math.cos(x)))
        assert close(simpson(lambda x: 1 / (a + b * math.cos(x)), 0, 2 * PI, 4000), 2 * PI / s) and close(H(2 * PI) - H(0), 2 * PI / s)
        assert all(close(slope(H, x), 1 / (a + b * math.cos(x)), 1e-7) for x in (0.3, PI, 5))


def check_improper():
    # 4.A: the powers
    for p in (1.5, 2, 4):
        assert close((1e30 ** (1 - p) - 1) / (1 - p), 1 / (p - 1), 1e-9)
        assert close(simpson(lambda x: x ** -p, 1, 7, 20000), (7 ** (1 - p) - 1) / (1 - p), 1e-7)
    for p in (0.2, 0.5):
        assert close((1 - 1e-40 ** (1 - p)) / (1 - p), 1 / (1 - p), 1e-9)
    assert close(simpson(lambda x: 1 / x, 1, 7, 20000), math.log(7), 1e-8)
    # 4.B: the bell, sin x / x, the sum that must not be split
    bell = simpson(lambda x: math.exp(-x * x), 0, 9)
    assert close(bell, math.sqrt(PI) / 2) and near(bell, '0.8862') and 2 / 3 < bell < E / 2
    assert close(E * simpson(lambda x: math.exp(-2 * x), 0, 30, 20000), E / 2, 1e-7)
    assert all(x * x >= 2 * x - 1 and math.exp(-x * x) >= 1 - x * x for x in (0, 0.4, 1, 3))
    R = 25.0
    assert close(simpson(lambda x: math.sin(x) / x, 1, R, 20000),
                 math.cos(1) - math.cos(R) / R - simpson(lambda x: math.cos(x) / x ** 2, 1, R, 20000), 1e-7)
    for k in (1, 2, 9):
        arch = simpson(lambda x: abs(math.sin(x)) / x, k * PI, (k + 1) * PI)
        assert arch >= 2 / ((k + 1) * PI)
    for n in (1, 10, 1000):
        assert sum(1 / k for k in range(1, n + 1)) >= math.log(n + 1)
    assert near(math.log(2) / 2, '0.3466') and 1 / 4 < math.log(2) / 2 < 1 / 2
    part = lambda R: math.log(R / math.sqrt(R * R + 1)) + math.log(2) / 2
    assert close(simpson(lambda x: 1 / (x * (x * x + 1)), 1, 9, 20000), part(9), 1e-8) and close(part(1e7), math.log(2) / 2)
    # 4.C: the escape from the Earth
    GM, radius = 3.986004e14, 6.371e6
    work, g = GM / radius, GM / radius ** 2
    assert near(work, '6.2565e7') and near(math.sqrt(2 * work) / 1000, '11.19') and near(g, '9.82') and close(work, g * radius, 1e-3)


def check_measures():
    # 5.A: the chain, the ball, the torus
    assert near(math.sinh(1), '1.1752') and near(math.hypot(1, math.cosh(1) - 1), '1.138')
    assert close(simpson(lambda x: math.sqrt(1 + math.sinh(x) ** 2), 0, 1), math.sinh(1))
    chain = [(k / 1000, math.cosh(k / 1000)) for k in range(1001)]
    polygon = sum(math.dist(p, q) for p, q in zip(chain, chain[1:]))
    assert math.hypot(1, math.cosh(1) - 1) < polygon < math.sinh(1) and close(polygon, math.sinh(1), 1e-6)
    ball = simpson(lambda x: PI * (100 - x * x), -10, 10)
    assert close(ball, 4 * PI * 1000 / 3, 1e-7) and near(ball, '4189')
    assert near(100 * (1 - 0.9 ** 3), '27.1') and close(100 * 4 * PI * 100 / ball, 30, 1e-9)
    R, r = 4, 1.5
    torus = 4 * PI * R * r * r * simpson(lambda t: math.cos(t) ** 2, -PI / 2, PI / 2)            # z = r sin t
    assert close(torus, 2 * PI ** 2 * R * r * r, 1e-7) and close(torus, PI * r * r * 2 * PI * R, 1e-7)
    assert close(PI * ((R + 1) ** 2 - (R - 1) ** 2), 4 * PI * R)
    # 5.B: the law of areas, on r = 2 + sin(phi) with phi = t + t^2/5
    rho, phi = lambda f: 2 + math.sin(f), lambda t: t + t * t / 5
    area = lambda t: simpson(lambda f: rho(f) ** 2 / 2, 0, phi(t))
    assert close(slope(area, 1.1, 1e-4), rho(phi(1.1)) ** 2 * (1 + 2 * 1.1 / 5) / 2, 1e-6)
    x, y = lambda t: rho(phi(t)) * math.cos(phi(t)), lambda t: rho(phi(t)) * math.sin(phi(t))
    assert close(x(1.1) * slope(y, 1.1) - y(1.1) * slope(x, 1.1), rho(phi(1.1)) ** 2 * (1 + 2 * 1.1 / 5), 1e-6)
    # 5.C: the ellipse and Kepler's third law, with G M = 1
    for e in (0, 0.3, 0.8):
        p, L = 1.2, math.sqrt(1.2)
        a, b = p / (1 - e * e), p / math.sqrt(1 - e * e)
        ellipse = simpson(lambda f: (p / (1 + e * math.cos(f))) ** 2 / 2, 0, 2 * PI, 4000)
        assert close(ellipse, PI * a * b, 1e-7) and close(p, b * b / a)
        assert close((2 * ellipse / L) ** 2, 4 * PI ** 2 * a ** 3, 1e-5)
    year = 2 * PI * math.sqrt(1.495978707e11 ** 3 / 1.3271244e20) / 86400
    assert near(year, '365.257') and near(1.5237 ** 1.5, '1.8808') and near(686.98 / 365.26, '1.8808')
    assert near(1.52371034, '1.5237') and near(686.980 / 365.256, '1.8808')


def check_separation():
    # 6.B: the coffee
    k = math.log(7 / 5) / 10
    cup = lambda t: 20 + 70 * math.exp(-k * t)
    assert close(cup(0), 90) and close(cup(10), 70) and close((cup(23) - 20) / (cup(13) - 20), 5 / 7)
    time = 10 * math.log(7 / 2) / math.log(7 / 5)
    assert near(time, '37.2') and close(cup(time), 40) and near(cup(30) - 20, '25.5') and near(cup(40) - 20, '18.2')
    assert close(rk4(lambda t, y: -k * (y - 20), 0, 90, time, 400)[-1][1], 40, 1e-8)
    # circles
    for x, y in rk4(lambda x, y: -x / y, 0, 2, 1.5, 300)[::60]:
        assert close(x * x + y * y, 4, 1e-8)
    # growth with a limit
    grow = rk4(lambda t, y: y * (1 - y), 0, 0.1, math.log(9), 400)
    assert close(grow[-1][1], 1 / 2, 1e-9) and near(math.log(9), '2.197')
    assert all(close(y, 1 / (1 + 9 * math.exp(-t)), 1e-9) for t, y in grow)
    assert close(1 / (0.3 * 0.7), 1 / 0.3 + 1 / 0.7) and close(slope(lambda y: math.log(y / (1 - y)), 0.3), 1 / 0.21, 1e-6)
    # 6.C: many solutions, and the time to leave zero
    for c in (0, 0.8, 1.6):
        y = lambda x: max(x - c, 0) ** 2
        assert all(close(slope(y, x), 2 * math.sqrt(abs(y(x))), 2e-5) for x in (0.0, 0.4, c, c + 0.5, c + 2))
    for h in (0.25, 2.0):
        s = 1e-10
        assert close(math.sqrt(h) - math.sqrt(s), simpson(lambda u: 1, math.sqrt(s), math.sqrt(h)), 1e-9)     # eta = u^2
        assert math.log(h / s) > 20


def check_exercises():
    assert close(simpson(lambda x: x * math.sin(x), 0, PI), PI)
    assert close(simpson(lambda x: 1 / (5 + 4 * math.cos(x)), 0, 2 * PI, 4000), 2 * PI / 3)
    p = 0.4                                                        # x = u^(1/(1-p)) near 0, x = 1/u at infinity
    low = simpson(lambda u: 1 / (1 + u ** (1 / (1 - p))) / (1 - p), 0, 1, 20000)
    high = simpson(lambda u: 1 / (1 + u ** (1 / p)) / p, 0, 1, 20000)
    assert close(low + high, PI / math.sin(PI * p), 1e-6)
    assert close(simpson(lambda f: (1 + math.cos(f)) ** 2 / 2, 0, 2 * PI), 3 * PI / 2)
    assert close(2 * simpson(lambda f: math.sqrt((1 + math.cos(f)) ** 2 + math.sin(f) ** 2), 0, PI), 8)
    assert close(rk4(lambda x, y: 2 * x * y, 0, 1, 1.2, 400)[-1][1], math.exp(1.44), 1e-8)
    assert close(PI * (1 - 1e-12), PI) and math.log(1e12) > 27


def checks():
    check_kinds()
    check_table()
    check_techniques()
    check_improper()
    check_measures()
    check_separation()
    check_exercises()


# ---------------------------------------------------------------- the figures
def axes(P, x1, y1):
    return [line(P(0, 0), P(x1, 0), GREY, 1.1), line(P(0, 0), P(0, y1), GREY, 1.1)]


def integral_kinds(lang):
    T = {'en': {'d': 'definite', 'i1': 'improper, first kind', 'i2': ('improper,', 'second kind'), 'p': 'with a parameter',
                'a': 'area', 'dec': '.'},
         'sr': {'d': 'одређени', 'i1': 'несвојствени, прве врсте', 'i2': ('несвојствени,', 'друге врсте'), 'p': 'са параметром',
                'a': 'површина', 'dec': ','}}[lang]
    body = []
    # definite: 1/x^2 over [1, 2], with five pieces and the middle of each as the chosen point
    P = lambda x, y: (176 + 62 * x, 172 - 98 * y)
    body += [text(176, 28, T['d'], WHITE, 13, 'start', True), text(176, 46, f"y = 1/x^{{2}},  {T['a']} 1/2", BLUE, 12)]
    n = 5
    for k in range(n):
        x, m = 1 + k / n, 1 + (k + 0.5) / n
        body.append(poly([P(x, 0), P(x, m ** -2), P(x + 1 / n, m ** -2), P(x + 1 / n, 0)], BLUE, 0.28, BLUE, 1))
    body += axes(P, 2.62, 1.12)
    body.append(polyline([P(0.955 + 1.6 * k / 80, (0.955 + 1.6 * k / 80) ** -2) for k in range(81)], WHITE, 2.4))
    body += [dot(P(1 + (k + 0.5) / n, (1 + (k + 0.5) / n) ** -2), 2.6, GOLD) for k in range(n)]
    body += [text(P(1, 0)[0], 187, '1', GREY, 11, 'middle'), text(P(2, 0)[0], 187, '2', GREY, 11, 'middle')]
    # with a parameter: x^t over [0, 1]
    P = lambda x, y: (366 + 98 * x, 172 - 98 * y)
    body += [text(366, 28, T['p'], WHITE, 13, 'start', True), text(366, 46, f"y = x^{{t}},  {T['a']} 1/(t + 1)", WHITE, 12)]
    for t, color, opacity in ((0.5, PINK, 0.16), (1, GOLD, 0.2), (3, BLUE, 0.3)):
        curve = [P((k / 80) ** 2, (k / 80) ** (2 * t)) for k in range(81)]
        body += [poly(curve + [P(1, 0)], color, opacity), polyline(curve, color, 2.2)]
    body += axes(P, 1.12, 1.12)
    for k, (name, area, color) in enumerate((('½', '2/3', PINK), ('1', '1/2', GOLD), ('3', '1/4', BLUE))):
        body.append(text(478, 98 + 22 * k, f't = {name}', color, 11.5))
        body.append(text(529, 98 + 22 * k, area, color, 11.5, 'end', True))
    body += [text(P(1, 0)[0], 187, '1', GREY, 11, 'middle'), text(P(0, 0)[0], 187, '0', GREY, 11, 'middle')]
    # second kind: 1/sqrt(x) over (0, 1], a unit square and a tail; the same scale as the first kind below
    unit = 54
    Q = lambda x, y: (30 + unit * x, 296 - unit * y)
    top = 4.05
    body += [text(24, 28, T['i2'][0], WHITE, 13, 'start', True), text(24, 44, T['i2'][1], WHITE, 13, 'start', True),
             text(47, 84, 'y = 1/√x', PINK, 12), text(47, 101, f"{T['a']} 2", PINK, 12)]
    body.append(poly([Q(0, 0), Q(0, 1), Q(1, 1), Q(1, 0)], GOLD, 0.3))
    tail = [(1 / y ** 2, y) for y in (1 + (top - 1) * k / 80 for k in range(81))]
    body.append(poly([Q(0, 1)] + [Q(*p) for p in tail] + [Q(0, top)], PINK, 0.3))
    body += axes(Q, 1.95, top + 0.12)
    body += [polyline([Q(*p) for p in reversed(tail)] + [Q(1 + 0.8 * k / 40, (1 + 0.8 * k / 40) ** -0.5) for k in range(41)], WHITE, 2.4),
             line(Q(1, 0), Q(1, 1), WHITE, 1, '3 3'), line(Q(0, 1), Q(1, 1), WHITE, 1, '3 3'),
             text(Q(0.5, 0)[0], Q(0, 0.38)[1], '1', GOLD, 15, 'middle', True),
             text(Q(0.24, 0)[0], Q(0, 1.22)[1], '1', PINK, 15, 'middle', True),
             text(Q(1, 0)[0], 311, '1', GREY, 11, 'middle'), text(Q(0, 0)[0], 311, '0', GREY, 11, 'middle'),
             text(Q(0, 0)[0], 67, '∞', GREY, 13, 'middle')]
    # first kind: 1/x^2 over [1, oo)
    Q = lambda x, y: (176 + unit * x, 296 - unit * y)
    far = 6.2
    body += [text(300, 222, T['i1'], WHITE, 13, 'start', True), text(300, 240, f"y = 1/x^{{2}},  {T['a']} 1", PINK, 12)]
    tail = [(1 + (far - 1) * k / 100, (1 + (far - 1) * k / 100) ** -2) for k in range(101)]
    body.append(poly([Q(1, 0)] + [Q(*p) for p in tail] + [Q(far, 0)], PINK, 0.3))
    body += axes(Q, far + 0.12, 1.32)
    body += [polyline([Q(0.88 + 0.12 * k / 8, (0.88 + 0.12 * k / 8) ** -2) for k in range(8)] + [Q(*p) for p in tail], WHITE, 2.4),
             line(Q(1, 0), Q(1, 1), WHITE, 1, '3 3'),
             text(Q(1.3, 0)[0], Q(0, 0.14)[1], '1', PINK, 15, 'middle', True),
             text(Q(1, 0)[0], 311, '1', GREY, 11, 'middle'), text(Q(0, 0)[0], 311, '0', GREY, 11, 'middle'),
             text(Q(far + 0.12, 0)[0], 312, '∞', GREY, 13, 'middle')]
    write('integral_kinds', lang, body)


def strokes(P, f, xs, ys, length, color):
    """Short strokes of the slopes f(x, y), of the same length on the paper."""
    out = []
    for x in xs:
        for y in ys:
            p, q = P(x, y), P(x + 1e-3, y + 1e-3 * f(x, y))
            d = math.hypot(q[0] - p[0], q[1] - p[1])
            u = ((q[0] - p[0]) / d * length / 2, (q[1] - p[1]) / d * length / 2)
            out.append(line((p[0] - u[0], p[1] - u[1]), (p[0] + u[0], p[1] + u[1]), color, 1.1, opacity=0.6))
    return out


def separation_field(lang):
    dec = {'en': '.', 'sr': ','}[lang]
    body = []
    # y' = y (1 - y)
    P = lambda x, y: (46 + 35 * x, 254 - 158 * y)
    low, high = -0.2, 1.24
    f = lambda t, y: y * (1 - y)
    body += [text(42, 32, 'y′ = y(1 − y)', WHITE, 14, 'start', True)]
    body += strokes(P, f, [0.25 + 0.5 * k for k in range(12)], [-0.15 + 0.1 * k for k in range(14)], 11, BLUE)
    body += [line(P(0, 0), P(6, 0), GOLD, 2.6), line(P(0, 1), P(6, 1), GOLD, 2.6)]
    for y0, color, width in ((0.1, PINK, 2.8), (0.5, WHITE, 1.8), (0.015, WHITE, 1.8), (1.22, WHITE, 1.8), (-0.012, WHITE, 1.8)):
        path = [p for p in rk4(f, 0, y0, 6 if y0 > 0 else 3.4, 600) if low <= p[1] <= high]
        assert all(close(y, 1 / (1 + (1 / y0 - 1) * math.exp(-t)), 1e-7) for t, y in path)
        body.append(polyline([P(*p) for p in path[::6]], color, width))
    half = P(math.log(9), 0.5)
    body += [line(half, (half[0], 292), PINK, 1.2, '3 4'), line(half, (P(0, 0)[0] - 8, half[1]), PINK, 1.2, '3 4'),
             dot(half, 4.2, PINK), dot(P(0, 0.1), 3.4, PINK), text(half[0], 306, 'ln 9', PINK, 12, 'middle', True),
             text(P(0, 0)[0] - 12, half[1] + 4, '½', PINK, 13, 'end', True), text(P(0, 0)[0] - 8, P(0, 0.1)[1] + 4, '1/10', PINK, 12, 'end', True),
             text(P(6, 1)[0] + 6, P(0, 1)[1] + 4, '1', GOLD, 13, 'start', True), text(P(6, 0)[0] + 6, P(0, 0)[1] + 4, '0', GOLD, 13, 'start', True),
             text(P(6, 0)[0], 306, 't', GREY, 12, 'end'), text(P(0, 0)[0], 306, '0', GREY, 12, 'middle')]
    # y' = 2 sqrt|y|
    unit = 66
    P = lambda x, y: (304 + unit * x, 254 - unit * y)
    f = lambda x, y: 2 * math.sqrt(abs(y))
    body += [text(300, 32, 'y′ = 2√|y|', WHITE, 14, 'start', True)]
    body += strokes(P, f, [0.12 + 0.257 * k for k in range(13)], [-0.315 + 0.21 * k for k in range(15)], 11, BLUE)
    body.append(line(P(0, 0), P(3.27, 0), GOLD, 2.6))
    for c, name, color in ((0, '0', PINK), (0.7, '0.7', WHITE), (1.4, '1.4', PURPLE)):
        s = 0.02                                   # the solution that has just left zero, against the formula (x - c)^2
        path = rk4(f, c + s, s * s, c + math.sqrt(2.95), 1800)
        assert all(close(y, (x - c) ** 2, 1e-6) for x, y in path)
        body.append(polyline([P(c, 0)] + [P(*p) for p in path[::18]], color, 2.6))
        body += [dot(P(c, 0), 4, color), text(P(c + math.sqrt(2.95), 0)[0], P(0, 2.95)[1] - 7, 'c = ' + name.replace('.', dec), color, 12, 'middle', True)]
    body += [text(P(3.27, 0)[0] + 5, P(0, 0)[1] + 4, '0', GOLD, 13, 'start', True), text(P(3.27, 0)[0], 306, 'x', GREY, 12, 'end'),
             text(P(0, 0)[0], 306, '0', GREY, 12, 'middle')]
    write('separation_field', lang, body)


def main():
    checks()
    for lang in ('en', 'sr'):
        integral_kinds(lang)
        separation_field(lang)
    print('intro_integral: all checks passed, 2 figures written in 2 languages')


if __name__ == '__main__':
    main()
