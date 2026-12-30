#!/usr/bin/env python3
"""Figures of lesson `integral_shortcuts_gauss_gamma_beta` (shortcuts: Gauss, Gamma and Beta).

  gamma_factorials   the graph of Gamma on (0, 4.3) through the factorials 0!, 1!, 2!, 3!, with two steps of the rule
                     Gamma(p + 1) = p Gamma(p), the value sqrt(pi) at 1/2 and the lowest point (1.461632, 0.885603)
  unit_ball_volumes  the volume of the unit ball in the dimensions 1, ..., 16 as bars, on the curve
                     pi^(x/2)/Gamma(x/2 + 1); the balls of the dimensions 1, 2, 3 in their cubes (an orthogonal
                     projection, so the outline of the ball is a circle)

The script also checks every number of the lesson: the integrals by the double exponential rule or by Simpson's rule,
the constant sum of the Gaussian integral, the ten rows of the table, Wallis, Stirling and the coin, the volumes, the
pendulum (its first fall also by the method of Runge and Kutta) and the answers of the exercises.

Usage: python3 figures/intro_gamma.py <out_dir>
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
SP = math.sqrt(PI)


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


def disc(p, r, color, opacity):
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="{color}" fill-opacity="{opacity}" '
            f'stroke="{color}" stroke-width="1.4"/>')


def bar(x, y, w, h, color, opacity):
    return (f'  <rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" rx="2" fill="{color}" '
            f'fill-opacity="{opacity}" stroke="{color}" stroke-opacity="0.7" stroke-width="1"/>')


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


# ---------------------------------------------------------------- numbers

def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1, abs(b))


def shown(x, s):
    """The number x, rounded, is written s in the lesson."""
    d = len(s.split('.')[1]) if '.' in s else 0
    assert f'{x:.{d}f}' == s, (x, s)


def simpson(f, a, b, n=4000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if k % 2 else 2) * f(a + k * h) for k in range(1, n)))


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


def beta(p, q):
    return G(p) * G(q) / G(p + q)


def omega(n):
    return PI ** (n / 2) / G(n / 2 + 1)


def lowest():
    """The lowest point of Gamma on (0, oo), by the golden section."""
    a, b, r = 1.0, 2.0, (math.sqrt(5) - 1) / 2
    while b - a > 1e-9:
        c, d = b - r * (b - a), a + r * (b - a)
        a, b = (a, d) if G(c) < G(d) else (c, b)
    return (a + b) / 2, G((a + b) / 2)


def checks_mirror():
    for n in range(9):
        def f(x):
            return math.sin(x) ** n / (math.sin(x) ** n + math.cos(x) ** n)
        assert close(simpson(f, 0, PI / 2), PI / 4)
    v = simpson(lambda x: math.log(1 + math.tan(x)), 0, PI / 4)
    assert close(v, PI / 8 * math.log(2))
    shown(v, '0.2722')
    shown(PI / 4 * math.log(2), '0.5444')
    for x in (0, 0.2, 0.5, PI / 4):
        assert close(1 + math.tan(PI / 4 - x), 2 / (1 + math.tan(x)))
    for g in (math.sin, math.cos):
        assert close(simpson(lambda x: g(x) ** 2, 0, PI), PI / 2)
        assert close(simpson(lambda x: g(x) ** 2, 1.3, 1.3 + PI), PI / 2)
    shown(325 / math.sqrt(2), '230')


def checks_parameter():
    def sinc(x):
        return math.sin(x) / x if x else 1.0
    for t in (0.5, 1, 3):
        assert close(simpson(lambda x: exp(-t * x) * sinc(x), 0, 80 / t, 40000), PI / 2 - math.atan(t))
        assert close(simpson(lambda x: exp(-t * x) * math.sin(x), 0, 80 / t, 40000), 1 / (1 + t * t))
        assert close(ray(lambda x: t ** 3 * exp(-t * t * x)), t)
    for t in (0, 0.01, 0.3):
        for R, M in ((1, 5), (2, 40), (10, 90)):
            assert abs(simpson(lambda x: exp(-t * x) * sinc(x), R, M)) <= 2 / R
    si = simpson(sinc, 0, 10)
    shown(si, '1.65835')
    shown(PI / 2, '1.57080')
    shown(si - PI / 2, '0.08755')
    shown(3 * PI, '9.42')
    assert 0 < si - PI / 2 < 0.2 and 3 * PI < 10 < 4 * PI
    for x in (3, 10, 200):
        t = 1 / math.sqrt(x)
        assert close((3 * t * t - 2 * t ** 4 * x) * exp(-t * t * x), 1 / (E * x))


def checks_gauss():
    def first(t):
        return simpson(lambda x: exp(-x * x), 0, t)

    def second(t):
        return simpson(lambda x: exp(-t * t * (1 + x * x)) / (1 + x * x), 0, 1)
    for t in (0, 0.3, 1, 2.5):
        assert close(first(t) ** 2 + second(t), PI / 4)
        assert 0 <= second(t) <= exp(-t * t)
    shown(first(1), '0.746824')
    shown(first(1) ** 2, '0.557746')
    shown(second(1), '0.227652')
    shown(PI / 4, '0.785398')
    shown(SP, '1.772454')
    lattice = 1 + 2 * sum(exp(-n * n) for n in range(1, 30))
    shown(lattice, '1.772637')
    assert close(lattice, SP * (1 + 2 * exp(-PI ** 2) + 2 * exp(-4 * PI ** 2)), 1e-12)
    shown(2 * exp(-PI ** 2), '0.000103')

    def over_line(f, r=12):
        return simpson(f, -r, r, 6000)
    for a, b, c in ((1, 0, 0), (2, 4, 0.5), (0.7, -1, 0)):
        assert close(over_line(lambda x: exp(-a * x * x + b * x + c)), math.sqrt(PI / a) * exp(b * b / (4 * a) + c))
        for n, odd in ((0, 1), (1, 1), (2, 3), (3, 15)):
            assert close(over_line(lambda x: x ** (2 * n) * exp(-a * x * x)), odd / (2 * a) ** n * math.sqrt(PI / a))
        assert close(over_line(lambda x: exp(-a * x * x) * math.cos(b * x)), math.sqrt(PI / a) * exp(-b * b / (4 * a)))
        assert close(over_line(lambda x: x * exp(-a * x * x) * math.sin(b * x)),
                     b / (2 * a) * math.sqrt(PI / a) * exp(-b * b / (4 * a)))
    m, s = 1, 1.5

    def p(x):
        return exp(-(x - m) ** 2 / (2 * s * s)) / (s * math.sqrt(2 * PI))
    for k, v in ((0, 1), (1, 0), (2, s ** 2), (4, 3 * s ** 4)):
        assert close(over_line(lambda x: (x - m) ** k * p(x), 20), v)
    shown(simpson(p, m - s, m + s), '0.6827')


def checks_gamma_beta():
    for p in (0.5, 1.7, 3):
        assert close(ray(lambda x: x ** (p - 1) * exp(-x)), G(p))
        assert close(G(p + 1), p * G(p))
        for q in (0.4, 1, 2.5):
            assert close(unit(lambda x, y: x ** (p - 1) * y ** (q - 1)), beta(p, q))
            assert close(ray(lambda y: y ** (p - 1) / (1 + y) ** (p + q)), beta(p, q), 1e-8)
    for n in range(8):
        assert close(G(n + 1), math.factorial(n))
        assert close(ray(lambda x: x ** n * exp(-x)), math.factorial(n))
        for m in range(5):
            assert close(beta(m + 1, n + 1), math.factorial(m) * math.factorial(n) / math.factorial(m + n + 1))
    shown(lowest()[0], '1.461632')
    shown(lowest()[1], '0.885603')
    assert close(G(1.5), SP / 2) and close(G(2.5), 3 * SP / 4) and close(G(4.5), 105 * SP / 16)
    shown(G(4.5), '11.63')
    assert G(4) * G(5) == 144 and G(4.5) < 12
    for x in (1, 2.0, 6):                                  # the top of the hill x^n e^(-x)
        assert all(x ** x * exp(-x) >= y ** x * exp(-y) for y in (x - 0.1, x + 0.1))
    # the speeds in a gas: nitrogen at 300 K, CODATA's k and atomic mass unit
    s = math.sqrt(1.380649e-23 * 300 / (28.014 * 1.66053907e-27))
    shown(s, '298')

    def density(v):
        return math.sqrt(2 / PI) * v * v / s ** 3 * exp(-v * v / (2 * s * s))
    assert close(ray(density), 1)
    mean, square = ray(lambda v: v * density(v)), ray(lambda v: v * v * density(v))
    assert close(mean, math.sqrt(8 / PI) * s) and close(square, 3 * s * s)
    shown(mean, '476')
    shown(math.sqrt(square), '517')
    for p in (0.2, 0.5, 0.75):
        assert close(G(p) * G(1 - p), PI / math.sin(PI * p))
    v = simpson(lambda t: math.sin(t) ** 4 * math.cos(t) ** 2, 0, PI / 2)
    assert close(v, PI / 32) and close(v, G(2.5) * G(1.5) / (2 * G(4))) and close(v, 3 * PI / 8 / 12)
    assert close(simpson(lambda t: math.sin(t) ** 2 * math.cos(t) ** 2, 0, PI / 2), PI / 16)


def checks_table():
    third = simpson(lambda x: x ** 3 * math.cos(x), -1, 1)
    assert abs(third) < 1e-14
    line2 = simpson(lambda x: exp(-x * x + x), -12, 12)
    assert close(line2, SP * exp(1 / 4))
    assert close(simpson(lambda x: x ** 4 * exp(-x * x), -12, 12), 3 * SP / 4)
    assert close(ray(lambda x: x ** 3 * exp(-2 * x)), 3 / 8)
    assert close(ray(lambda x: exp(-x ** 4)), G(5 / 4)) and close(G(5 / 4), G(1 / 4) / 4)
    assert close(unit(lambda x, y: math.log(x) ** 2), 2)
    assert close(unit(lambda x, y: math.sqrt(x * y)), PI / 8)
    quartic = unit(lambda x, y: 1 / math.sqrt(y * (1 + x) * (1 + x * x)))
    shown(quartic, '1.311029')
    assert close(quartic, beta(1 / 4, 1 / 2) / 4)
    assert close(ray(lambda x: 1 / (1 + x ** 4)), PI / (2 * math.sqrt(2)))
    # the rows with a general exponent
    for m, s, r in ((3, 0.7, 1.5), (0.8, 0.5, 2)):
        assert close(ray(lambda x: x ** (s - 1) * exp(-x ** m)), G(s / m) / m)
        assert close(unit(lambda x, y: x ** (s - 1) * (-math.expm1(m * (math.log1p(-y) if y < 0.5 else math.log(x)))) ** r),
                     beta(s / m, r + 1) / m)
        assert close(ray(lambda x: x ** (s - 1) / (1 + x ** m) ** r), beta(s / m, r - s / m) / m, 1e-8)
        assert close(ray(lambda x: x ** (s - 1) / (1 + x ** 3)), PI / 3 / math.sin(PI * s / 3), 1e-8)
    for p, s in ((0.6, 2), (2.5, 0.8)):
        assert close(unit(lambda x, y: x ** (s - 1) * (-(math.log1p(-y) if y < 0.5 else math.log(x))) ** (p - 1)),
                     G(p) / s ** p)
    for a, b in ((-0.5, 0.3), (1.7, 2)):
        def g(x, y):                                       # theta = pi/2 x, so cos theta = sin (pi/2 y)
            return PI / 2 * math.sin(PI / 2 * x) ** a * math.sin(PI / 2 * y) ** b
        assert close(unit(g), beta((a + 1) / 2, (b + 1) / 2) / 2)
    # one number in four costumes
    four = (unit(lambda x, y: 1 / math.sqrt(x * y)), 2 * PI / 2, 2 * unit(lambda x, y: 1 / math.sqrt(y * (1 + x))),
            2 * ray(lambda x: 1 / (1 + x * x)), beta(1 / 2, 1 / 2))
    assert all(close(v, PI) for v in four)
    v = ray(lambda x: math.sqrt(x) * exp(-x ** 3))
    assert close(v, SP / 3) and close(v, 2 / 3 * SP / 2)
    shown(v, '0.5908')
    shown(PI / (2 * math.sqrt(2)), '1.1107')
    shown(PI / 2, '1.5708')
    assert PI / (2 * math.sqrt(2)) < quartic < PI / 2
    assert close(ray(lambda x: exp(-x) * -math.expm1(-2 * x) / x), math.log(3))
    zeta4 = sum(1 / n ** 4 for n in range(1, 20001)) + 1 / (3 * 20000.5 ** 3)
    assert close(zeta4, PI ** 4 / 90)
    assert close(ray(lambda x: x ** 3 * exp(-x) / -math.expm1(-x)), PI ** 4 / 15)


def checks_uses():
    S = [PI / 2, 1.0]
    for n in range(12):
        S.append((n + 1) / (n + 2) * S[n])
    for n, v in enumerate(S):
        assert close(simpson(lambda x: math.sin(x) ** n, 0, PI / 2), v)
    assert all(a > b for a, b in zip(S, S[1:]))
    w = 1.0
    for i in range(1, 5001):
        w *= 4 * i * i / ((2 * i - 1) * (2 * i + 1))
    assert PI / 2 * 10001 / 10002 <= w <= PI / 2

    def stirling(n):
        return math.sqrt(2 * PI * n) * (n / E) ** n
    assert math.factorial(10) == 3628800
    shown(stirling(10), '3598696')
    shown(100 * (1 - stirling(10) / 3628800), '0.83')
    shown(3628800 / stirling(10), '1.008365')
    shown(exp(1 / 120), '1.008368')
    for n in range(1, 60):
        assert 1 <= math.factorial(n) / stirling(n) <= exp(1 / (12 * n))
        r = math.sqrt(n)
        for k in range(1, 80):                             # the common bound of the integrand
            y = -r + k * (r + 12) / 80
            v = (1 + y / r) ** n * exp(-r * y)
            assert v <= (exp(-y * y / 2) if y <= 0 else exp((1 - y) / 2)) * (1 + 1e-12)
    for n in (1, 4, 10):
        r = math.sqrt(n)
        v = simpson(lambda y: (1 + y / r) ** n * exp(-r * y), -r, 60, 20000)
        assert close((n / E) ** n * r * v, math.factorial(n), 1e-8)
    coin = math.comb(100, 50) / 4 ** 50
    shown(coin, '0.0796')
    shown(1 / math.sqrt(50 * PI), '0.0798')
    assert close(1 / math.sqrt(50 * PI), 1 / (5 * math.sqrt(2 * PI)))
    assert close(sum((k - 50) ** 2 * math.comb(100, k) for k in range(101)) / 2 ** 100, 25)
    # the balls
    exact = (2, PI, 4 * PI / 3, PI ** 2 / 2, 8 * PI ** 2 / 15, PI ** 3 / 6, 16 * PI ** 3 / 105, PI ** 4 / 24)
    digits = ('2', '3.14159', '4.18879', '4.93480', '5.26379', '5.16771', '4.72477', '4.05871')
    for n, (v, d) in enumerate(zip(exact, digits), 1):
        assert close(omega(n), v)
        shown(v, d)
    for n in range(1, 60):
        assert close(omega(n + 2), 2 * PI / (n + 2) * omega(n)) and (n == 5 or omega(n) < omega(5))
        assert (2 * PI / (n + 2) < 1) == (n >= 5)
    assert omega(60) < 1e-10
    for n in range(2, 12):                                 # one slice: omega(n) from omega(n - 1)
        assert close(2 * omega(n - 1) * unit(lambda x, y: (y * (1 + x)) ** ((n - 1) / 2)), omega(n))
        assert close(ray(lambda r: n * r ** (n - 1) * exp(-r * r)), G(n / 2 + 1))
    shown(100 * (1 - 0.9 ** 3), '27.1')
    shown(100 * (1 - 0.9 ** 10), '65.1')
    # the pendulum
    b = beta(1 / 4, 1 / 2)
    shown(b, '5.244115')
    shown(PI * math.sqrt(2), '4.442883')
    shown(b / (PI * math.sqrt(2)), '1.180341')
    assert close(unit(lambda x, y: PI / 2 / math.sqrt(math.sin(PI / 2 * y))), b / 2)
    small = 2 * PI * math.sqrt(1 / 9.81)
    shown(small, '2.006')
    shown(small * b / (PI * math.sqrt(2)), '2.368')
    terms = [(math.comb(2 * k, k) / 4 ** k) ** 2 / 2 ** k for k in range(60)]
    assert terms[:4] == [1, 1 / 8, 9 / 256, 25 / 2048]
    shown(sum(terms[:4]), '1.1724')
    assert close(sum(terms), b / (PI * math.sqrt(2)))
    # the first fall by the method of Runge and Kutta
    k, h, t, th, v = 9.81, 1e-4, 0.0, PI / 2, 0.0

    def rate(th, v):
        return v, -k * math.sin(th)
    while th > 0:
        old = (t, th, v)
        a = rate(th, v)
        c = rate(th + h / 2 * a[0], v + h / 2 * a[1])
        d = rate(th + h / 2 * c[0], v + h / 2 * c[1])
        e = rate(th + h * d[0], v + h * d[1])
        th, v, t = (th + h / 6 * (a[0] + 2 * c[0] + 2 * d[0] + e[0]), v + h / 6 * (a[1] + 2 * c[1] + 2 * d[1] + e[1]), t + h)
        assert close(v * v, 2 * k * math.cos(th), 1e-8)
    fall = old[0] + h * old[1] / (old[1] - th)
    assert close(4 * fall, small * b / (PI * math.sqrt(2)), 1e-7)


def checks_answers():
    assert close(simpson(lambda x: x * x / (1 + math.exp(x)), -1, 1), 1 / 3)
    v = unit(lambda x, y: (x * x - 1) / math.log(x) if y > 1e-6 else 2.0)
    assert close(v, math.log(3), 1e-6)
    shown(math.log(3), '1.0986')
    v = simpson(lambda x: exp(-2 * x * x + 4 * x), -10, 12)
    assert close(v, E ** 2 * math.sqrt(PI / 2))
    shown(v, '9.2608')
    assert close(ray(lambda x: x ** 5 * exp(-x * x)), 1)
    v = unit(lambda x, y: PI / 2 * math.sqrt(math.sin(PI / 2 * x) / math.sin(PI / 2 * y)))
    assert close(v, PI / math.sqrt(2)) and close(v, beta(3 / 4, 1 / 4) / 2)
    shown(v, '2.2214')
    shown(omega(2) / 2 ** 2, '0.785')
    shown(omega(3) / 2 ** 3, '0.524')
    assert close(omega(10) / 2 ** 10, PI ** 5 / 122880) and omega(10) / 2 ** 10 < 1 / 400
    shown(omega(10) / 2 ** 10, '0.0025')


def checks():
    checks_mirror()
    checks_parameter()
    checks_gauss()
    checks_gamma_beta()
    checks_table()
    checks_uses()
    checks_answers()


# ---------------------------------------------------------------- figures

def fig_gamma(lang):
    T = {'en': {'low': 'lowest point', 'step': 'one step to the right multiplies the height by p'},
         'sr': {'low': 'најнижа тачка', 'step': 'корак за један удесно множи висину са p'}}[lang]
    x0, y0, ux, uy = 46, 262, 108, 33.5

    def X(p, v):
        return x0 + ux * p, y0 - uy * v
    top = 6.75
    b = [line((x0, y0), (X(4.4, 0)[0], y0), GREY, 1), line((x0, y0), (x0, X(0, 6.95)[1]), GREY, 1)]
    for p in range(1, 5):
        b.append(line((X(p, 0)[0], y0 - 3), (X(p, 0)[0], y0 + 3), GREY, 1))
        b.append(text(X(p, 0)[0], y0 + 17, str(p), GREY, 11, 'middle'))
    for v in (1, 2, 6):
        b.append(line((x0 - 3, X(0, v)[1]), (x0 + 3, X(0, v)[1]), GREY, 1))
        b.append(text(x0 - 8, X(0, v)[1] + 4, str(v), GREY, 11, 'end'))
    b.append(text(X(4.4, 0)[0] + 9, y0 + 4, 'p', GREY, 12))
    # two steps of the rule: one to the right, then the factor p
    for p in (2, 3):
        a, c, d = X(p, G(p)), X(p + 1, G(p)), X(p + 1, G(p + 1))
        assert close(G(p + 1), p * G(p))
        b += [line(a, c, GREY, 1.2, '4 4'), line(c, d, GREY, 1.2, '4 4')]
        b.append(text(d[0] + 8, (c[1] + d[1]) / 2 + 4, f'× {p}', WHITE, 12))
    pts, p = [], 0.1
    while p <= 4.12:
        if G(p) <= top:
            pts.append(X(p, G(p)))
        p += 0.01
    b.append(polyline(pts, BLUE, 2.6))
    b.append(text(X(0.27, 0)[0], X(0, 5.6)[1], 'Γ(p)', BLUE, 15, bold=True))
    # the lowest point
    px, pv = lowest()
    q = X(px, pv)
    b.append(line((q[0], q[1] - 6), (q[0], X(0, 2.62)[1]), PINK, 1, '2 3'))
    point = f'({num(px, lang, 4)}{"; " if lang == "sr" else ", "}{num(pv, lang, 4)})'
    b.append(text(q[0], X(0, 3.22)[1], T['low'], PINK, 11, 'middle'))
    b.append(text(q[0], X(0, 2.8)[1], point, PINK, 11, 'middle'))
    b.append(dot(q, 3.6, PINK))
    # one half
    h = X(0.5, SP)
    b += [dot(h, 4, PURPLE), text(h[0] + 9, h[1] - 5, 'Γ(½) = √π', PURPLE, 12)]
    # the factorials
    for p in range(1, 5):
        d = X(p, G(p))
        assert G(p) == math.factorial(p - 1)
        b.append(dot(d, 4.4, GOLD))
        s = f'Γ({p}) = {p - 1}! = {math.factorial(p - 1)}'
        if p < 3:
            b.append(text(d[0], d[1] + 21, s, GOLD, 11.5, 'middle'))
        else:
            b.append(text(d[0] - 10, d[1] - 6, s, GOLD, 11.5, 'end'))
    b.append(text(270, 303, T['step'] + ':  Γ(p + 1) = p Γ(p)', GREY, 12, 'middle'))
    return b


def turn(v, yaw=0.62, pitch=0.36):
    """An orthogonal projection: turn about the vertical axis, tilt, and forget the depth (returned as the third)."""
    x, y, z = v
    x, y = x * math.cos(yaw) - y * math.sin(yaw), x * math.sin(yaw) + y * math.cos(yaw)
    return x, z * math.cos(pitch) + y * math.sin(pitch), y * math.cos(pitch) - z * math.sin(pitch)


def fig_balls(lang):
    T = {'en': {'dim': 'dimension n', 'vol': 'volume of the unit ball', 'big': 'largest'},
         'sr': {'dim': 'димензија n', 'vol': 'запремина јединичне лопте', 'big': 'највећа'}}[lang]
    x0, y0, ux, uy = 34, 270, 29.4, 41

    def X(n, v):
        return x0 + ux * n, y0 - uy * v
    b = [line((x0, y0), (X(16.75, 0)[0], y0), GREY, 1), line((x0, y0), (x0, X(0, 5.7)[1]), GREY, 1)]
    for v in range(1, 6):
        b.append(line((x0 - 3, X(0, v)[1]), (x0 + 3, X(0, v)[1]), GREY, 1))
        b.append(text(x0 - 8, X(0, v)[1] + 4, str(v), GREY, 11, 'end'))
    for n in range(1, 17):
        x, y = X(n, omega(n))
        c = GOLD if n == 5 else BLUE
        b.append(bar(x - 9.5, y, 19, y0 - y, c, 0.55 if n == 5 else 0.28))
        b.append(text(x, y0 + 15, str(n), GOLD if n == 5 else GREY, 11, 'middle'))
    b.append(polyline([X(k / 20, omega(k / 20)) for k in range(0, 331)], PINK, 1.6))
    for n in range(1, 17):
        x, y = X(n, omega(n))                              # beside the curve, which rises to n = 5 and then falls
        shift, anchor = (2, 'end') if n < 5 else (0, 'middle') if n == 5 else (-2, 'start')
        b.append(text(x + shift, y - 7, num(omega(n), lang, 0 if n == 1 else 2), GOLD if n == 5 else WHITE, 10.5, anchor))
    b.append(text(X(5, 0)[0], X(0, omega(5))[1] - 21, T['big'], GOLD, 11.5, 'middle'))
    b.append(text(X(16.75, 0)[0], y0 + 34, T['dim'], GREY, 12, 'end'))
    b.append(text(520, 36, T['vol'] + '  ω_{n} = π^{n/2} / Γ(n/2 + 1)', WHITE, 12.5, 'end'))
    # the balls of the dimensions 1, 2, 3 in their cubes
    r = 21
    c1, c2, c3 = (356, 86), (418, 86), (486, 86)
    b.append(line((c1[0] - r, c1[1]), (c1[0] + r, c1[1]), BLUE, 3))
    for s in (-1, 1):
        b.append(line((c1[0] + s * r, c1[1] - 6), (c1[0] + s * r, c1[1] + 6), GREY, 1.4))
    square = [(c2[0] + r * x, c2[1] - r * y) for x, y in ((-1, -1), (1, -1), (1, 1), (-1, 1), (-1, -1))]
    b += [disc(c2, r, BLUE, 0.3), polyline(square, GREY, 1.4)]

    def Q(v):
        x, y, _ = turn(v)
        return c3[0] + r * x, c3[1] - r * y
    corners = [(i, j, k) for i in (-1, 1) for j in (-1, 1) for k in (-1, 1)]
    far = max(corners, key=lambda v: turn(v)[2])
    edges = [(u, v) for u in corners for v in corners if u < v and sum(a != c for a, c in zip(u, v)) == 1]
    assert len(edges) == 12
    b += [line(Q(u), Q(v), GREY, 1, opacity=0.45, dash='3 3') for u, v in edges if far in (u, v)]
    b.append(disc(c3, r, BLUE, 0.3))
    circle = [(math.cos(PI * k / 40), math.sin(PI * k / 40), 0) for k in range(81)]
    near = [v for v in circle if turn(v)[2] <= 1e-9]
    k = max(range(len(near)), key=lambda i: math.dist(near[i], near[i - 1]))
    b.append(polyline([Q(v) for v in near[k:] + near[:k]], BLUE, 1, 0.8))
    b += [line(Q(u), Q(v), GREY, 1.4) for u, v in edges if far not in (u, v)]
    for n, c in ((1, c1), (2, c2), (3, c3)):
        b.append(text(c[0], 128, f'n = {n}', GREY, 11, 'middle'))
        b.append(text(c[0], 143, ('2', 'π', '4π/3')[n - 1], WHITE, 12, 'middle'))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('gamma_factorials', lang, fig_gamma(lang))
        write('unit_ball_volumes', lang, fig_balls(lang))
    print('all checks passed')


if __name__ == '__main__':
    main()
