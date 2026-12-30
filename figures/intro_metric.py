#!/usr/bin/env python3
"""Figures of lesson `metric_spaces_compactness` (metric spaces and compactness).

  metric_balls    the unit balls of three metrics of the plane, one inside the other: the city block (a taxi),
                     Euclid (a bird) and the maximum (the king of chess), with the city-block ball of the radius 2
                     and the point P = (0.6, 0.8)
  cosine_cobweb   the iteration x -> cos x from x = 0: the cobweb between the curve and the diagonal, with the
                     computed iterates and their distances from the fixed point

The script also checks every number of the lesson: the chessboard, the iterates of the cosine and the three counts
of steps (with fifty decimals), the factor of one step, Heron's step, Picard's iterations as exact polynomials, the
parabolas under Picard's map, the winding number of a wandering circle, the constants between the norms, the
integrals of the powers, and the answers of the exercises.

Usage: python3 figures/intro_metric.py <out_dir>
"""
import cmath
import math
import re
import sys
from decimal import Decimal as Dec
from decimal import getcontext
from fractions import Fraction as Fr
from pathlib import Path

getcontext().prec = 60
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


def polyline(points, color, width, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    extra = f' stroke-opacity="{opacity}"' if opacity else ''
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
            f'stroke-linejoin="round"{extra}/>')


def poly(points, color, width, fill=None, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    f = f'fill="{color}" fill-opacity="{fill}"' if fill else 'fill="none"'
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <path d="{d}" {f} stroke="{color}" stroke-width="{width}" stroke-linejoin="round"{extra}/>'


def disc(p, r, color, width, fill):
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="{color}" fill-opacity="{fill}" '
            f'stroke="{color}" stroke-width="{width}"/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def near(x, shown):
    """x rounds to the number `shown`, given as a string with its decimals."""
    digits = len(shown.split('.')[1]) if '.' in shown else 0
    x = Dec(x.numerator) / Dec(x.denominator) if isinstance(x, Fr) else Dec(x)
    return abs(x - Dec(shown)) <= Dec(10) ** -digits / 2


# ---------------------------------------------------------------- the mathematics of the lesson
def dcos(x):
    s, t, k = Dec(0), Dec(1), 0
    while abs(t) > Dec(10) ** -55:
        s, k = s + t, k + 2
        t = -t * x * x / (k * (k - 1))
    return s


def dsin(x):
    s, t, k = Dec(0), Dec(x), 1
    while abs(t) > Dec(10) ** -55:
        s, k = s + t, k + 2
        t = -t * x * x / (k * (k - 1))
    return s


def norm1(v):
    return sum(abs(c) for c in v)


def norm2(v):
    return math.sqrt(sum(c * c for c in v))


def norm_max(v):
    return max(abs(c) for c in v)


def integrate(poly_, start):
    """start + the integral of the polynomial from 0 to x; coefficients by rising powers."""
    return [Fr(start)] + [Fr(c) / (k + 1) for k, c in enumerate(poly_)]


def trim(poly_):
    poly_ = list(poly_)
    while len(poly_) > 1 and poly_[-1] == 0:
        poly_.pop()
    return poly_


def checks():
    # 1.A: the chessboard; the king as a search over the board
    assert near(7 * Dec(2).sqrt(), '9.899') and norm1((7, 7)) == 14 and norm_max((7, 7)) == 7
    reached, frontier = {(0, 0): 0}, [(0, 0)]
    for n in range(1, 8):
        frontier = [(p + a, q + b) for p, q in frontier for a in (-1, 0, 1) for b in (-1, 0, 1)]
        frontier = [m for m in dict.fromkeys(frontier) if m not in reached]
        reached.update({m: n for m in frontier})
    assert all(n == norm_max(m) for m, n in reached.items()) and reached[(7, 7)] == 7 and len(reached) == 15 ** 2
    # 1.A: the arccosine satisfies the triangle inequality on a net of the sphere
    net = [(math.sin(a) * math.cos(b), math.sin(a) * math.sin(b), math.cos(a))
           for a in (0.0, 0.5, 1.1, 1.6, 2.3, math.pi) for b in (0.0, 0.7, 2.0, 3.5, 5.1)]
    arc = lambda p, q: math.acos(max(-1.0, min(1.0, sum(a * b for a, b in zip(p, q)))))
    assert all(arc(p, r) <= arc(p, q) + arc(q, r) + 1e-7 for p in net for q in net for r in net)
    # 1.B: the point P of the figure
    P = (Fr(3, 5), Fr(4, 5))
    assert norm1(P) == Fr(7, 5) and P[0] ** 2 + P[1] ** 2 == 1 and norm_max(P) == Fr(4, 5)

    # 2.B: the map of the city
    z = Fr(4, 5), Fr(2, 5)                                  # i/2 (x + iy) + 1 = 1 - y/2 + i x/2
    assert (1 - z[1] / 2, z[0] / 2) == z

    # 2.C: the cosine
    q = dsin(Dec(1))
    root = Dec('0.739')
    for _ in range(8):
        root -= (root - dcos(root)) / (1 + dsin(root))
    assert abs(dcos(root) - root) < Dec(10) ** -50
    xs = [Dec(0)]
    for _ in range(130):
        xs.append(dcos(xs[-1]))
    assert near(q, '0.8415') and near(root, '0.739085') and near(dcos(Dec('0.739085')), '0.739085')
    for n, shown in ((1, '1.000000'), (2, '0.540302'), (3, '0.857553'), (4, '0.654290'), (5, '0.793480'),
                     (10, '0.731404'), (20, '0.738938')):
        assert near(xs[n], shown)
    half = Dec('0.5e-6')
    first = [q ** n / (1 - q) for n in range(130)]
    second = [None] + [q / (1 - q) * abs(xs[n] - xs[n - 1]) for n in range(1, 130)]
    error = [abs(x - root) for x in xs]
    assert all(error[n] <= first[n] for n in range(130)) and all(error[n] <= second[n] for n in range(1, 130))
    assert [next(n for n in range(1, 130) if b[n] < half) for b in (first, second, error)] == [95, 41, 35]
    assert all(b[n] < half for b, m in ((first, 95), (second, 41), (error, 35)) for n in range(m, 130))
    assert near((xs[60] - root) / (xs[59] - root), '-0.6736') and near(-dsin(root), '-0.6736')
    assert all((xs[n] - root) * (xs[n + 1] - root) < 0 for n in range(60))
    for c in (2, 3, 10):                                    # Heron's step is flat at the root
        r, t = math.sqrt(c), 1e-4
        step = lambda x: (x + c / x) / 2
        assert abs(step(r) - r) < 1e-12 and abs((step(r + t) - step(r - t)) / (2 * t)) < 1e-6
    for x, y in ((1, 2), (1, 50), (3.5, 3.6), (100, 101)):
        assert 0 < abs((x + 1 / x) - (y + 1 / y)) < abs(x - y)
    assert abs((1000 + 1 / 1000) - (1001 + 1 / 1001)) > 0.999998   # no single factor q < 1

    # 2.D: Picard's iterations of y' = y as exact polynomials
    u, at_one = [Fr(1)], [Fr(1)]
    for n in range(1, 13):
        u = integrate(u, 1)
        assert u == [Fr(1, math.factorial(k)) for k in range(n + 1)]
        at_one.append(sum(u))
    assert at_one[:7] == [1, 2, Fr(5, 2), Fr(8, 3), Fr(65, 24), Fr(163, 60), Fr(1957, 720)]
    assert all(near(v, s) for v, s in zip(at_one[2:7], ('2.5', '2.6667', '2.7083', '2.7167', '2.7181')))
    assert near(Dec(1).exp(), '2.7183')
    # the error of the n-th iteration on the box |x| <= h, |y - 1| <= b, with L = 1, M = 1 + b, M h <= b
    for b in (Fr(1, 2), Fr(1), Fr(4)):
        h = b / (1 + b)
        for n in range(8):
            for k in range(1, 6):
                x = h * k / 5
                value = sum(x ** j / math.factorial(j) for j in range(n + 1))
                assert abs(float(value) - math.exp(float(x))) <= float(x ** n / math.factorial(n) * b) + 1e-12

    # 2.E: P on the parabolas c x^2, by Simpson's rule; the iterated root
    for c in (0.0, 0.01, 0.25, 1.0, 7.0):
        for x in (0.3, 1.0, 2.5):
            m, g = 40, (lambda t: 2 * math.sqrt(abs(c * t * t)))
            s = sum((1 if k in (0, m) else 4 if k % 2 else 2) * g(x * k / m) for k in range(m + 1)) * x / m / 3
            assert abs(s - math.sqrt(c) * x * x) < 1e-12
    c = 1e-12
    for _ in range(60):
        c = math.sqrt(c)
    assert abs(c - 1) < 1e-12

    # 3.B: the unit vectors of l2, the squeeze
    for m in range(4):
        for n in range(4):
            e = [(k == m) - (k == n) for k in range(4)]
            assert sum(v * v for v in e) == (0 if m == n else 2)

    # 4.B: the winding number of the wandering unit circle
    for centre, turns in ((0, 1), (0.6 - 0.5j, 1), (0.98j, 1), (1.03, 0), (3, 0), (-2 + 1j, 0)):
        N, total = 20000, 0
        for k in range(N):
            z = centre + cmath.exp(2j * math.pi * (k + 0.5) / N)
            total += 1j * cmath.exp(2j * math.pi * (k + 0.5) / N) / z * (2 * math.pi / N)
        assert abs(total / (2j * math.pi) - turns) < 1e-6

    # 5: the three norms
    for v in ((3, -4), (1, 0), (1, 1), (0.6, 0.8), (-2, 5), (1, 0, 0), (1, 1, 1), (2, -1, 7, 3)):
        n, tol = len(v), 1e-12
        assert norm_max(v) <= norm2(v) + tol <= norm1(v) + 2 * tol
        assert norm1(v) <= math.sqrt(n) * norm2(v) + tol <= n * norm_max(v) + 2 * tol
    assert (norm_max((3, -4)), norm2((3, -4)), norm1((3, -4))) == (4, 5, 7) and near(5 * Dec(2).sqrt(), '7.07')
    assert 2 * norm_max((3, -4)) == 8 and norm1((1, 1)) == 2 * norm_max((1, 1))
    assert all(sum(Fr(1, 1000) * Fr(2 * k + 1, 2000) ** n for k in range(1000)) - Fr(1, n + 1) < Fr(1, 10 ** 5)
               for n in range(1, 5))

    # 9: the exercises
    for i in range(-12, 25):
        for j in range(-12, 25):
            x, y = Fr(i, 4), Fr(j, 4)
            taxi = abs(x) + abs(y) == abs(x - 2) + abs(y - 2)
            bird = x * x + y * y == (x - 2) ** 2 + (y - 2) ** 2
            assert taxi == ((0 <= x <= 2 and x + y == 2) or (x <= 0 and y >= 2) or (x >= 2 and y <= 0))
            assert bird == (x + y == 2)
    assert abs(-1) + 3 == abs(-1 - 2) + abs(3 - 2) == 4
    fib, x = [1, 1], Fr(2)
    while len(fib) < 40:
        fib.append(fib[-1] + fib[-2])
    for n in range(20):
        assert x == Fr(fib[n + 2], fib[n + 1]) and Fr(3, 2) <= x <= 2
        x = 1 + 1 / x
    golden = (1 + Dec(5).sqrt()) / 2
    assert near(golden, '1.6180') and abs(1 + 1 / golden - golden) < Dec(10) ** -50
    bound = [Fr(4, 9) ** n / (1 - Fr(4, 9)) * Fr(1, 2) for n in range(12)]
    assert next(n for n, b in enumerate(bound) if b < Fr(1, 1000)) == 9
    pair, steps = ([Fr(1)], [Fr(0)]), []
    for _ in range(4):
        pair = (trim(integrate(pair[1], 1)), trim(integrate([-c for c in pair[0]], 0)))
        steps.append(pair)
    assert steps == [([1], [0, -1]), ([1, 0, Fr(-1, 2)], [0, -1]), ([1, 0, Fr(-1, 2)], [0, -1, 0, Fr(1, 6)]),
                     ([1, 0, Fr(-1, 2), 0, Fr(1, 24)], [0, -1, 0, Fr(1, 6)])]
    for x in range(-9, 10):
        for y in range(-9, 10):
            assert 2 * (x * x + x * y + y * y) == x * x + y * y + (x + y) ** 2
    assert abs(math.atan(10 ** 7) - math.atan(10 ** 8)) < 1e-6 and abs(math.atan(1e9) - math.pi / 2) < 1e-8
    return xs, root


# ---------------------------------------------------------------- the figures
def metric_balls(lang):
    L = {'en': {'title': 'Three unit balls in the plane', 'dec': '.', 'taxi': 'taxi', 'bird': 'bird',
                'king': 'king', 'dash': 'dashed', 'point': 'the point P = (0.6, 0.8)', 'two': '= 2'},
         'sr': {'title': 'Три јединичне лопте у равни', 'dec': ',', 'taxi': 'такси', 'bird': 'птица',
                'king': 'краљ', 'dash': 'испрекидано', 'point': 'тачка P = (0,6; 0,8)', 'two': '= 2'}}[lang]
    unit, O = 58, (160, 178)
    S = lambda x, y: (O[0] + unit * x, O[1] - unit * y)
    diamond = lambda r: [S(r, 0), S(0, r), S(-r, 0), S(0, -r)]
    square = [S(1, 1), S(-1, 1), S(-1, -1), S(1, -1)]
    # the corners of the square lie on the sides of the large diamond, the point P on the circle
    assert all(norm1((a, b)) == 2 for a in (1, -1) for b in (1, -1)) and abs(norm2((0.6, 0.8)) - 1) < 1e-12
    body = [text(270, 32, L['title'], WHITE, 15, 'middle', True),
            line(S(-2.15, 0), S(2.15, 0), GREY, 1.0, None, 0.6), line(S(0, -2.1), S(0, 2.1), GREY, 1.0, None, 0.6),
            poly(diamond(2), GOLD, 1.5, None, '5 5'),
            poly(square, PINK, 2.4, 0.10), disc(O, unit, BLUE, 2.4, 0.14), poly(diamond(1), GOLD, 2.4, 0.18),
            dot(S(0.6, 0.8), 4.2, WHITE), text(*S(0.70, 0.76), 'P', WHITE, 14, 'start', True),
            text(S(1, 0)[0] + 6, S(1, 0)[1] + 15, '1', GREY, 12), text(S(2, 0)[0] + 3, S(2, 0)[1] + 16, '2', GREY, 12),
            text(S(0, 0)[0] - 6, S(0, 0)[1] + 15, '0', GREY, 12, 'end')]
    x0, rows = 316, [(PINK, L['king'], 'max(|x_{1}|, |x_{2}|) < 1', '0.8'),
                     (BLUE, L['bird'], 'x_{1}² + x_{2}² < 1', '1'),
                     (GOLD, L['taxi'], '|x_{1}| + |x_{2}| < 1', '1.4')]
    y = 84
    for color, who, formula, _ in rows:
        body += [text(x0, y, who, color, 14, 'start', True), text(x0 + 58, y, formula, color, 14)]
        y += 28
    body += [line((x0, y - 5), (x0 + 28, y - 5), GOLD, 1.5, '5 5'), text(x0 + 58, y, f'|x_{{1}}| + |x_{{2}}| {L["two"]}', GOLD, 14)]
    y += 44
    body.append(text(x0, y, L['point'], WHITE, 13))
    for color, who, _, value in rows:
        y += 22
        body += [text(x0, y, who, color, 13), text(x0 + 58, y, value.replace('.', L['dec']), color, 13)]
    write('metric_balls', lang, body)


def cosine_cobweb(lang, xs, root):
    title, dec, dist = {'en': ('The iteration x → cos x from x = 0', '.', '|x_{n} − p|'),
                        'sr': ('Итерација x → cos x од x = 0', ',', '|x_{n} − p|')}[lang]
    num = lambda s: s.replace('.', dec)
    side, left, base = 246, 44, 296
    S = lambda x, y: (left + side * float(x), base - side * float(y))
    web = [(0, 0)]
    for n in range(24):
        web += [(xs[n], xs[n + 1]), (xs[n + 1], xs[n + 1])]
    body = [text(270, 30, title, WHITE, 15, 'middle', True),
            line(S(0, 0), S(1.03, 0), GREY, 1.1), line(S(0, 0), S(0, 1.03), GREY, 1.1),
            polyline([S(k / 80, math.cos(k / 80)) for k in range(81)], BLUE, 2.4), line(S(0, 0), S(1, 1), GOLD, 2.2),
            polyline([S(x, y) for x, y in web], PINK, 1.3), dot(S(root, root), 4, WHITE),
            text(S(0.07, 0)[0], S(0, 0.87)[1], 'y = cos x', BLUE, 13), text(S(0.30, 0)[0], S(0, 0.22)[1], 'y = x', GOLD, 13),
            text(S(0, 0)[0], base + 14, '0', GREY, 11, 'middle'), text(S(1, 0)[0], base + 14, '1', GREY, 11, 'middle'),
            text(S(0, 0)[0] - 8, S(0, 1)[1] + 4, '1', GREY, 11, 'end')]
    col = (346, 432, 512)
    y = 66
    body += [text(col[0], y, 'n', GREY, 13, 'end'), text(col[1], y, 'x_{n}', PINK, 13, 'end'),
             text(col[2], y, dist, GREY, 13, 'end')]
    for n in (0, 1, 2, 3, 4, 5, 6, 10, 20):
        y += 22
        body += [text(col[0], y, str(n), GREY, 13, 'end'), text(col[1], y, num(f'{xs[n]:.6f}'), PINK, 13, 'end'),
                 text(col[2], y, num(f'{abs(xs[n] - root):.6f}'), GREY, 13, 'end')]
    body.append(text(col[1], y + 26, num(f'p = {root:.6f}'), WHITE, 13, 'end', True))
    write('cosine_cobweb', lang, body)


if __name__ == '__main__':
    iterates, fixed = checks()
    for language in ('en', 'sr'):
        metric_balls(language)
        cosine_cobweb(language, iterates, fixed)
    print('intro_metric: all numbers of the lesson checked, 2 figures written in 2 languages')
