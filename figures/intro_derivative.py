#!/usr/bin/env python3
"""Figures of lesson `derivative_taylor_kinematics`.

  parabola_circles     the parabola y = x^2 with its osculating circles at x = 0, 1/2 and 1 (radii 0.5, 1.41, 5.59),
                       their centres, the radii to the points of contact, and the curve (-4x^3, 3x^2 + 1/2) on which
                       the centres lie (dashed)
  projectile_split     a stone thrown with 20 m/s at 45 degrees: at the start, at the top and after 2.2 s the velocity,
                       the acceleration (0, -g), and its two parts, along the path and across it

The script also checks every number of the lesson: the falling stone, every line of the table of derivatives (against
quotients of small differences), the limits of L'Hopital's rule, the five expansions (the error divided by the power
of h must fall), sin 0.1 with its error, the small angle, the energy of a fast body, the first non-zero derivative, the
projectile, the Moon, the curvature as the limit of 2 eta/xi^2, the centres of the parabola, the two parts of the
acceleration and the six exercises.

Usage: python3 figures/intro_derivative.py <out_dir>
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


def circle(p, r, color, width):
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"/>')


def arrow(p, q, color, width, head=9):
    """A segment from p to q with a filled head whose tip is q."""
    d = math.hypot(q[0] - p[0], q[1] - p[1])
    u = ((q[0] - p[0]) / d, (q[1] - p[1]) / d)
    c = (q[0] - head * u[0], q[1] - head * u[1])
    a = (c[0] - 0.42 * head * u[1], c[1] + 0.42 * head * u[0])
    b = (c[0] + 0.42 * head * u[1], c[1] - 0.42 * head * u[0])
    return [line(p, c, color, width),
            f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {a[0]:.2f} {a[1]:.2f} L {b[0]:.2f} {b[1]:.2f} Z" fill="{color}"/>']


def polyline(points, color, width, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    e = f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"{e}/>'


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


def slope(f, x, h=1e-5):
    return (f(x + h) - f(x - h)) / (2 * h)


def curvature(u, w):
    """det(u, w) / |u|^3 for the velocity u and the acceleration w."""
    return (u[0] * w[1] - u[1] * w[0]) / math.hypot(*u) ** 3


def centre(p, u, w):
    """The centre of the osculating circle, p + N / kappa, with N the unit tangent turned to the left."""
    k, v = curvature(u, w), math.hypot(*u)
    return p[0] - u[1] / v / k, p[1] + u[0] / v / k


def split(u, w):
    """The parts of the acceleration w along T = u/|u| and along N = J T."""
    v = math.hypot(*u)
    return (u[0] * w[0] + u[1] * w[1]) / v, (u[0] * w[1] - u[1] * w[0]) / v


G = 9.81
V0, ALPHA = 20, math.pi / 4


def stone(t):
    """Position and velocity of the projectile."""
    c, s = V0 * math.cos(ALPHA), V0 * math.sin(ALPHA)
    return (c * t, s * t - G / 2 * t * t), (c, s - G * t)


def check_derivative():
    # 1.A: the falling stone
    s = lambda t: G / 2 * t * t
    assert near(G * 2, '19.62') and near((s(2.1) - s(2)) / 0.1, '20.11') and near((s(2.01) - s(2)) / 0.01, '19.67')
    # the best line: the tangent of x^2 at 1 against lines with other slopes
    for k in (1.9, 1.99, 2.01, 2.5):
        for h in (1e-3, -1e-3):
            assert abs((1 + h) ** 2 - (1 + 2 * h)) < abs((1 + h) ** 2 - (1 + k * h))
    assert near(0.06 * 100, '6')
    # 1.C: every line of the table, at several points
    third = 1 / 3
    table = [
        (lambda x: x ** 2.5, lambda x: 2.5 * x ** 1.5, (0.4, 1.7)), (math.exp, math.exp, (-1.2, 0.8)),
        (lambda x: 3 ** x, lambda x: 3 ** x * math.log(3), (-0.6, 1.1)), (math.log, lambda x: 1 / x, (0.3, 2.2)),
        (math.sin, math.cos, (-1, 0.7)), (math.cos, lambda x: -math.sin(x), (-1, 0.7)),
        (math.tan, lambda x: 1 / math.cos(x) ** 2, (-1, 0.7)), (math.sinh, math.cosh, (-1, 0.7)),
        (math.cosh, math.sinh, (-1, 0.7)), (math.tanh, lambda x: 1 / math.cosh(x) ** 2, (-1, 0.7)),
        (math.asin, lambda x: 1 / math.sqrt(1 - x * x), (-0.6, third)),
        (math.atan, lambda x: 1 / (1 + x * x), (-2, 0.7)), (math.asinh, lambda x: 1 / math.sqrt(1 + x * x), (-2, 0.7)),
        (math.atanh, lambda x: 1 / (1 - x * x), (-0.6, third))]
    for f, d, points in table:
        for x in points:
            assert abs(slope(f, x) - d(x)) < 1e-7 * (1 + abs(d(x)))
    for h in (0.5, 0.1, -0.1, -3):
        assert h <= math.exp(h) - 1 <= h / (1 - h) and 0 <= 1 - math.cos(h) <= h * h / 2
    # 2: the road, the three quotients of L'Hopital's rule
    assert near(12 / (6 / 60), '120') and near(6 / 60, '0.1')
    assert abs((1 - math.cos(1e-3)) / 1e-6 - 0.5) < 1e-6 and abs(math.sin(1e-3) / 2e-3 - 0.5) < 1e-6
    assert abs(math.cos(1e-6) / (1 + 1e-6) - 1) < 1e-5 and abs(-math.sin(1e-6)) < 1e-5
    for a in (0.5, 1, 2):
        values = [math.log(x) / x ** a for x in (1e5, 1e10, 1e20)]
        assert values[0] > values[1] > values[2] and values[2] < 1e-8
        assert (math.log(1e20) ** a) / 1e20 < 1e-15            # x^a / e^x for e^x = 10^20


def check_taylor():
    fac = math.factorial
    binom = lambda al, k: math.prod(al - j for j in range(k)) / fac(k)
    # the five expansions: error / h^(order) falls by the factor 10 when h does
    n = 3
    cases = [(math.exp, lambda h: sum(h ** k / fac(k) for k in range(n + 1)), n),
             (math.sin, lambda h: sum((-1) ** k * h ** (2 * k + 1) / fac(2 * k + 1) for k in range(2)), 4),
             (math.cos, lambda h: sum((-1) ** k * h ** (2 * k) / fac(2 * k) for k in range(2)), 3),
             (lambda h: math.log(1 + h), lambda h: sum((-1) ** (k - 1) * h ** k / k for k in range(1, n + 1)), n),
             (lambda h: (1 + h) ** -0.5, lambda h: sum(binom(-0.5, k) * h ** k for k in range(n + 1)), n)]
    for f, p, order in cases:
        q = [abs(f(h) - p(h)) / h ** order for h in (0.1, 0.01)]
        assert q[1] < q[0] / 8 and q[0] < 0.05
    # sin 0.1
    two = 0.1 - 0.001 / 6
    assert near(two, '0.0998333') and near(math.sin(0.1), '0.0998334166') and 0.1 ** 5 / 120 < 8.4e-8
    assert near(math.sin(0.1) - two, '8.33e-8')
    for x in (0.1, 1, 3, -5):
        assert abs(math.sin(x) - (x - x ** 3 / 6)) <= abs(x) ** 5 / 120
    ten = math.radians(10)
    assert near(100 * (ten - math.sin(ten)) / ten, '0.5')
    # the energy of a fast body
    b = 0.1
    assert near(1 + b ** 2 / 2 + 3 * b ** 4 / 8, '1.0050375') and near(1 / math.sqrt(1 - b * b), '1.0050378')
    assert near(100 * (3 * b ** 4 / 8) / (b * b / 2), '0.75') and binom(-0.5, 2) == 3 / 8 and binom(-0.5, 1) == -0.5
    # convexity and extrema
    for x in (-2, -0.1, 0.3, 4):
        assert math.exp(x) > 1 + x
    assert math.exp(-1 / 0.1 ** 2) < 0.1 ** 20 and math.exp(-1 / 0.1 ** 2) > 0


def check_kinematics():
    # the projectile
    reach, height, time = V0 ** 2 * math.sin(2 * ALPHA) / G, (V0 * math.sin(ALPHA)) ** 2 / (2 * G), 2 * V0 * math.sin(ALPHA) / G
    assert near(reach, '40.77') and near(height, '10.19') and near(time, '2.88')
    r, u = stone(time)
    assert abs(r[0] - reach) < 1e-9 and abs(r[1]) < 1e-9 and abs(stone(time / 2)[0][1] - height) < 1e-9
    assert near(u[0] ** 2 + u[1] ** 2, '400') and near(math.hypot(*stone(time / 2)[1]) ** 2, '200') and near(G * height, '100')
    for t in (0.3, 1.1, 2.5):
        (x, y), w = stone(t)
        assert abs(y - (x * math.tan(ALPHA) - G * x * x / (2 * V0 ** 2 * math.cos(ALPHA) ** 2))) < 1e-9
        assert abs((w[0] ** 2 + w[1] ** 2) / 2 + G * y - V0 ** 2 / 2) < 1e-9
    assert max(range(1, 90), key=lambda d: math.sin(2 * math.radians(d))) == 45
    # the Moon and the stone
    omega, moon, earth = 2 * math.pi / (27.3217 * 86400), 384400e3, 6371e3
    a = omega ** 2 * moon
    assert near(27.3217, '27.32') and near(a, '0.00272') and near(G / a, '3602')
    assert near(moon / earth, '60.34') and near((moon / earth) ** 2, '3640')
    assert near(100 * ((moon / earth) ** 2 / (G / a) - 1), '1')


def check_curvature():
    # the limit 2 eta / xi^2 for the parabola at x = 1, and for the projectile at the start
    for r, u, w in ((lambda t: (t, t * t), (1, 2), (0, 2)), (lambda t: stone(t - 1)[0], stone(0)[1], (0, -G))):
        v, p, h = math.hypot(*u), r(1), 1e-5
        q = r(1 + h)
        d = (q[0] - p[0], q[1] - p[1])
        xi, eta = (d[0] * u[0] + d[1] * u[1]) / v, (u[0] * d[1] - u[1] * d[0]) / v
        assert abs(2 * eta / xi ** 2 - curvature(u, w)) < 1e-4
    # the parabola: curvature, centres, radii; the distance from the centre is constant to the second order
    for x in (0, 0.5, 1, -0.6):
        k = curvature((1, 2 * x), (0, 2))
        c = centre((x, x * x), (1, 2 * x), (0, 2))
        assert abs(k - 2 / (1 + 4 * x * x) ** 1.5) < 1e-12
        assert abs(c[0] + 4 * x ** 3) < 1e-12 and abs(c[1] - 3 * x * x - 0.5) < 1e-12
        d2 = lambda h: (x + h - c[0]) ** 2 + ((x + h) ** 2 - c[1]) ** 2
        assert abs(d2(1e-3) - d2(0)) < 1e-2 * 1e-6 * (1 + 10 * abs(x))
    radius = lambda x: 1 / curvature((1, 2 * x), (0, 2))
    assert radius(0) == 0.5 and near(radius(1), '5.59') and near(math.sqrt(25 + 6.25), '5.59') and near(radius(0.5), '1.41')
    assert all(abs(p - q) < 1e-12 for p, q in zip(centre((1, 1), (1, 2), (0, 2)), (-4, 3.5)))
    # the two parts of the acceleration of the projectile
    top = V0 * math.sin(ALPHA) / G
    (along, across), u = split(stone(0)[1], (0, -G)), stone(top)[1]
    assert near(along, '-6.94') and near(across, '-6.94')
    assert near(1 / abs(curvature(stone(0)[1], (0, -G))), '57.7') and near(1 / abs(curvature(u, (0, -G))), '20.39')
    assert near(200 / G, '20.39') and near(2 * (V0 * math.sin(ALPHA)) ** 2 / (2 * G), '20.39')
    h = 1e-5
    for t in (0, 1, 2.2):                        # v' T + v^2 kappa N, with v' from differences
        u = stone(t)[1]
        v, dv = math.hypot(*u), (math.hypot(*stone(t + h)[1]) - math.hypot(*stone(t - h)[1])) / (2 * h)
        k = curvature(u, (0, -G))
        w = (dv * u[0] / v - v * k * u[1], dv * u[1] / v + v * k * u[0])
        assert abs(w[0]) < 1e-6 and abs(w[1] + G) < 1e-6


def check_exercises():
    for x in (0.7, -2.0):
        for h in (0.1, -0.01):
            assert abs(1 / (x + h) - (1 / x - h / x ** 2 + h * h / (x * x * (x + h)))) < 1e-12
    f = lambda x: x ** 5 + x
    assert f(0) == 0 and f(1) == 2 and 0.7 < next(x / 1000 for x in range(1000) if f(x / 1000) > 1) < 0.8
    f = lambda x: x ** 4 - 4 * x ** 3
    assert f(3) == -27 and 12 * 9 - 24 * 3 == 36 and min(f(x / 100) for x in range(-300, 600)) == -27
    assert f(-0.1) > 0 > f(0.1)
    assert near(1 + 0.05 - 0.01 / 8, '1.04875') and near(0.1 ** 3 / 16, '6.25e-5') and near(math.sqrt(1.1), '1.0488088')
    assert 0 < math.sqrt(1.1) - 1.04875 < 6.25e-5
    assert near(90 / 3.6, '25') and near(25 ** 2 / 125, '5') and near(math.sqrt(29), '5.39')
    kappa = lambda x: curvature((1, math.exp(x)), (0, math.exp(x)))
    best = max((x / 10000 for x in range(-10000, 10001)), key=kappa)
    assert abs(best + math.log(2) / 2) < 1e-4 and near(-math.log(2) / 2, '-0.347')
    assert near(kappa(-math.log(2) / 2), '0.385') and near(2 / (3 * math.sqrt(3)), '0.385')
    assert near(3 * math.sqrt(3) / 2, '2.60')


# ---------------------------------------------------------------- the figures
def parabola_circles(lang):
    T = {'en': {'t': 'Osculating circles of the parabola y = x^{2}', 'at': 'x = {}:  radius {}',
                'c': 'the centres:', 'dec': '.'},
         'sr': {'t': 'Оскулаторне кружнице параболе y = x^{2}', 'at': 'x = {}:  полупречник {}',
                'c': 'центри:', 'dec': ','}}[lang]
    unit = 46
    P = lambda x, y: (236 + unit * x, 285 - unit * y)
    body = [text(270, 30, T['t'], WHITE, 15, 'middle', True),
            line(P(-4.6, 0), P(2.3, 0), GREY, 0.9, opacity=0.6), line(P(0, -0.45), P(0, 4.9), GREY, 0.9, opacity=0.6)]
    body.append(polyline([P(x / 40, (x / 40) ** 2) for x in range(-87, 88)], WHITE, 2.8))
    body.append(polyline([P(-4 * (x / 40) ** 3, 3 * (x / 40) ** 2 + 0.5) for x in range(41)], PURPLE, 1.8, '5 5'))
    rows = []
    for x, name, color in ((0, '0', GOLD), (0.5, '½', BLUE), (1, '1', PINK)):
        c, r = centre((x, x * x), (1, 2 * x), (0, 2)), 1 / curvature((1, 2 * x), (0, 2))
        if x < 1:
            body.append(circle(P(*c), unit * r, color, 2))
        else:                                    # only the arc inside the frame, between the heights -0.5 and 5
            lo, hi = math.asin((-0.5 - c[1]) / r), math.asin((5 - c[1]) / r)
            body.append(polyline([P(c[0] + r * math.cos(lo + (hi - lo) * k / 60),
                                    c[1] + r * math.sin(lo + (hi - lo) * k / 60)) for k in range(61)], color, 2))
        body.append(line(P(*c), P(x, x * x), color, 1.2, '3 4'))
        body += [dot(P(*c), 3.6, color), dot(P(x, x * x), 4, color)]
        rows.append((T['at'].format(name, f'{r:.2f}'.replace('.', T['dec'])), color))
    rows[0] = (rows[0][0].replace(f"0{T['dec']}50", '½'), GOLD)
    for k, (s, color) in enumerate(rows):
        body.append(text(362, 118 + 26 * k, s, color, 13, 'start', True))
    body += [text(362, 208, T['c'], PURPLE, 13), text(362, 228, '(−4x^{3}, 3x^{2} + ½)', PURPLE, 13),
             text(P(-4, 0)[0] - 14, P(0, 3.5)[1] - 12, '(−4, 3½)', PINK, 12), text(P(1, 0)[0], 300, '1', GREY, 11, 'middle'),
             text(P(-4, 0)[0], 300, '−4', GREY, 11, 'middle')]
    write('parabola_circles', lang, body)


def projectile_split(lang):
    T = {'en': {'v': 'velocity', 'a': 'acceleration (0, −9.81)', 'p': 'its part along the path',
                'q': 'its part across the path', 'u': 'm/s^{2}', 'at': 't = {} s', 'dec': '.'},
         'sr': {'v': 'брзина', 'a': 'убрзање (0, −9,81)', 'p': 'његов део дуж путање',
                'q': 'његов део попреко на путању', 'u': 'm/s^{2}', 'at': 't = {} s', 'dec': ','}}[lang]
    num = lambda x: ('0' if abs(x) < 5e-3 else f'{x:+.2f}').replace('-', '−').replace('.', T['dec'])
    m, sv, sa = 10.2, 3.9, 5.6                    # pixels per metre, per m/s, per m/s^2
    P = lambda x, y: (62 + m * x, 238 - m * y)
    top, time = V0 * math.sin(ALPHA) / G, 2 * V0 * math.sin(ALPHA) / G
    body = [line((28, 238), (512, 238), GREY, 1.2),
            polyline([P(*stone(time * k / 80)[0]) for k in range(81)], WHITE, 1.8, '2 5')]
    cells = []
    for t in (0, top, 2.2):
        r, u = stone(t)
        p, v = P(*r), math.hypot(*u)
        along, across = split(u, (0, -G))
        tan, nor = (u[0] / v, u[1] / v), (-u[1] / v, u[0] / v)
        tip = lambda c, d, s: (p[0] + s * c * d[0], p[1] - s * c * d[1])
        a, b, g = tip(along, tan, sa), tip(across, nor, sa), (p[0], p[1] + sa * G)
        assert abs(a[0] + b[0] - p[0] - g[0]) < 1e-9 and abs(a[1] + b[1] - p[1] - g[1]) < 1e-9
        body += arrow(p, tip(v, tan, sv), WHITE, 1.8, 9)
        if abs(along) > 1e-9:
            body += [line(a, g, GREY, 1, '2 4'), line(b, g, GREY, 1, '2 4')]
            body += arrow(p, g, GOLD, 2.2, 9) + arrow(p, a, PINK, 4, 11) + arrow(p, b, BLUE, 4, 11)
        else:
            body += arrow(p, b, BLUE, 5, 11) + arrow(p, g, GOLD, 1.8, 9)
        body.append(dot(p, 4, WHITE))
        cells.append((t, along, across))
    assert [f'{x:.2f}' for c in cells for x in c[1:]] == ['-6.94', '-6.94', '0.00', '-9.81', '4.57', '-8.68'] or \
        [f'{abs(x):.2f}' for c in cells for x in c[1:]] == ['6.94', '6.94', '0.00', '9.81', '4.57', '8.68']
    label = [T['at'].format(s.replace('.', T['dec'])) for s in ('0', f'{top:.2f}', '2.2')]
    # legend on the left, the numbers on the right
    for k, (key, color, x) in enumerate((('v', WHITE, None), ('a', GOLD, None), ('p', PINK, 1), ('q', BLUE, 2))):
        y = 34 + 21 * k
        body += arrow((26, y - 4), (52, y - 4), color, 2 if x is None else 4, 9 if x is None else 11)
        body.append(text(60, y, T[key], color, 12.5))
        if x:
            for j, c in enumerate(cells):
                body.append(text(338 + 70 * j, y, num(c[x]), color, 12.5, 'middle', True))
    for j, s in enumerate(label):
        body.append(text(338 + 70 * j, 55, s, WHITE, 12, 'middle'))
    body.append(text(408, 34, T['u'], GREY, 11.5, 'middle'))
    at = [P(*stone(t)[0]) for t in (0, top, 2.2)]
    body += [text(at[0][0] - 17, at[0][1] - 9, label[0], GREY, 11.5, 'middle'),
             text(at[1][0], at[1][1] - 11, label[1], GREY, 11.5, 'middle'),
             text(at[2][0] + 10, at[2][1] - 9, label[2], GREY, 11.5)]
    write('projectile_split', lang, body)


if __name__ == '__main__':
    check_derivative()
    check_taylor()
    check_kinematics()
    check_curvature()
    check_exercises()
    for language in ('en', 'sr'):
        parabola_circles(language)
        projectile_split(language)
    print('intro_derivative: all checks passed, 2 figures written in 2 languages')
