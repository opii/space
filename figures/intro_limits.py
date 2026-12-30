#!/usr/bin/env python3
"""Figures of lesson `real_numbers_limits_continuity`.

  means_semicircle   the numbers a = 1 and b = 4 as the two parts of a diameter: the radius is the arithmetic mean
                     A = 2.5, the half-chord above the point of division the geometric mean G = 2, its projection on
                     the radius to its upper end the harmonic mean H = 1.6
  bisection_cosine   above: y = cos x and y = x on [0, 1]; below: the interval [0, 1] and the seven intervals that
                     bisection leaves around the solution 0.739085... of cos x = x

The script also checks every number of the lesson: the steps on both sides of the hole in the fractions, Achilles and
the tortoise, the three means, the mean speed, the smoothing step, the powers (1 + 1/n)^n, Heron's iteration with its
errors, the tolerance of the square, sin x / x in radians and in degrees, the bisection for cos x = x with its twenty
steps, the counterexamples and the six exercises. Square roots and powers are computed with fractions or with fifty
decimals.

Usage: python3 figures/intro_limits.py <out_dir>
"""
import math
import re
import sys
from decimal import Decimal as Dec, getcontext
from fractions import Fraction as Fr
from pathlib import Path

getcontext().prec = 50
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


def ring(p, r, color, width):
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="#050811" stroke="{color}" '
            f'stroke-width="{width}"/>')


def polyline(points, color, width, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    e = f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"{e}/>'


def corner(p, u, v, size, color):
    """The mark of a right angle at p between the unit directions u and v."""
    a = (p[0] + size * u[0], p[1] + size * u[1])
    b = (a[0] + size * v[0], a[1] + size * v[1])
    c = (p[0] + size * v[0], p[1] + size * v[1])
    return polyline([a, b, c], color, 1.1)


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


# ---------------------------------------------------------------- the mathematics of the lesson
def heron(c, x):
    return (x + c / x) / 2


def halve(f, left, right):
    m = (left + right) / 2
    return (m, right) if f(m) <= 0 else (left, m)


def dcos(x):
    """cos x with fifty decimals, for a small rational or decimal x."""
    x, s, t, k = Dec(x) if not isinstance(x, Fr) else Dec(x.numerator) / Dec(x.denominator), Dec(0), Dec(1), 0
    while abs(t) > Dec(10) ** -48:
        s += t
        k += 2
        t = -t * x * x / (k * (k - 1))
    return s


def near(x, shown):
    """x rounds to the number `shown`, given as a string with its decimals."""
    digits = len(shown.split('.')[1].split('e')[0]) if '.' in shown else 0
    unit = Dec(10) ** (-digits + (int(shown.split('e')[1]) if 'e' in shown else 0))
    x = x if isinstance(x, Dec) else Dec(x.numerator) / Dec(x.denominator) if isinstance(x, Fr) else Dec(x)
    return abs(x - Dec(shown)) <= unit / 2


def fd(x):
    return Dec(x.numerator) / Dec(x.denominator)


def checks():
    # 1.B: the step on both sides of the hole
    g = lambda s: (2 * s + 2) / (s + 2)
    for p in range(1, 60):
        for q in range(1, 40):
            s = Fr(p, q)
            assert g(s) - s == (2 - s * s) / (s + 2) and g(s) ** 2 - 2 == 2 * (s * s - 2) / (s + 2) ** 2
            assert s * s != 2
    low, high = [Fr(1)], [Fr(2)]
    for _ in range(3):
        low.append(g(low[-1]))
        high.append(g(high[-1]))
    assert low[1:] == [Fr(4, 3), Fr(7, 5), Fr(24, 17)] and high[1:] == [Fr(3, 2), Fr(10, 7), Fr(17, 12)]
    assert near(low[3] ** 2, '1.993') and near(high[3] ** 2, '2.007') and low[3] ** 2 < 2 < high[3] ** 2

    # 2.A, 2.B: 1/n, Bernoulli, powers, Achilles
    for eps in (Fr(1, 7), Fr(3, 1000)):
        n0 = math.floor(1 / eps) + 1
        assert all(Fr(1, n) < eps for n in range(n0, n0 + 50))
    for h in (Fr(-1), Fr(-1, 2), Fr(1, 9), Fr(3)):
        assert all((1 + h) ** n >= 1 + n * h for n in range(40))
    x, place = Fr(0), [Fr(0)]
    for _ in range(12):
        x = 100 + x / 10
        place.append(x)
    assert place[1:4] == [100, 110, 111] and all(p == Fr(1000, 9) * (1 - Fr(1, 10) ** n) for n, p in enumerate(place))
    assert Fr(1000, 9) == 100 + Fr(1000, 9) / 10 and near(Fr(1000, 9), '111.1')
    assert [n for n, p in enumerate(place) if Fr(1000, 9) - p < Fr(1, 1000)][0] == 6

    # 2.C: small steps, no limit
    assert Dec(10001).sqrt() - Dec(10000).sqrt() < Dec('0.005') and Dec(10 ** 8).sqrt() == 10 ** 4

    # 3.A: the three means of 1 and 4 in the semicircle
    a, b = Fr(1), Fr(4)
    A, G, H = (a + b) / 2, Fr(2), 2 / (1 / a + 1 / b)
    assert G * G == a * b and (A, H) == (Fr(5, 2), Fr(8, 5)) and abs(a - b) / 2 == Fr(3, 2)
    assert A * A == G * G + Fr(3, 2) ** 2 and H == G * G / A
    for p in range(-9, 10):
        for q in range(-9, 10):
            assert (Fr(p + q, 2)) ** 2 - p * q == Fr(p - q, 2) ** 2
    assert 2 / (Fr(1, 40) + Fr(1, 60)) == 48 and (Fr(120, 40), Fr(120, 60)) == (3, 2) and Fr(240, 5) == 48

    # 3.B: smoothing reaches equal numbers, and the product grows
    for xs in ([1, 2, 6, 7], [3, 3, 3], [Fr(1, 2), 9, 4, 4, 1], [5, 1]):
        xs = [Fr(v) for v in xs]
        n, mean, steps, start = len(xs), sum(xs) / len(xs), 0, math.prod(xs)
        while any(v != mean for v in xs):
            i = next(k for k, v in enumerate(xs) if v < mean)
            j = next(k for k, v in enumerate(xs) if v > mean)
            u, v, before = xs[i], xs[j], math.prod(xs)
            assert mean * (u + v - mean) - u * v == (mean - u) * (v - mean) > 0
            xs[i], xs[j], steps = mean, u + v - mean, steps + 1
            assert sum(xs) == n * mean and math.prod(xs) > before
        assert steps <= n - 1 and start <= mean ** n and n / sum(1 / Fr(v) for v in xs) <= mean

    # 3.C: the number e
    e = Dec(1).exp()
    up, down = (lambda n: (1 + Fr(1, n)) ** n), (lambda n: (1 + Fr(1, n)) ** (n + 1))
    assert all(up(n) < up(n + 1) and down(n + 1) < down(n) for n in range(1, 60))
    assert all(fd(up(n)) < e < fd(down(n)) and down(n) - up(n) <= Fr(4, n) for n in range(1, 60))
    assert all((n * (1 + Fr(1, n)) + 1) / (n + 1) == 1 + Fr(1, n + 1) for n in range(1, 60))
    assert all(((n + 1) * Fr(n, n + 1) + 1) / (n + 2) == Fr(n + 1, n + 2) for n in range(1, 60))
    assert up(2) == Fr(9, 4) and near(up(10), '2.5937') and near(up(100), '2.7048') and near(up(1000), '2.71692')
    assert Fr(271692, 100000) < up(1000) and down(1000) < Fr(271965, 100000) and near(e, '2.71828')

    # 3.D: Heron's iteration for the root of 2
    r2, xs = Dec(2).sqrt(), [Fr(1)]
    for _ in range(4):
        xs.append(heron(2, xs[-1]))
    assert xs == [1, Fr(3, 2), Fr(17, 12), Fr(577, 408), Fr(665857, 470832)]
    assert near(xs[2], '1.416667') and near(xs[3], '1.414215686') and near(xs[4], '1.41421356237469')
    assert near(r2, '1.41421356237310')
    errors = [fd(x) - r2 for x in xs]
    assert near(errors[2], '2.5e-3') and near(errors[3], '2.1e-6') and near(errors[4], '1.6e-12')
    for x, u, v in zip(xs, errors, errors[1:]):
        assert abs(v - u * u / (2 * fd(x))) < Dec(10) ** -40
    assert near(Dec('2.1e-6') ** 2 / (2 * r2), '1.6e-12')
    for x in xs[1:]:
        y = heron(2, x)
        assert 2 / x <= 2 / y <= y <= x and y - 2 / y <= (x - 2 / x) / 2 and fd(2 / x) < r2 < fd(x)

    # 4.A: the square of side 3; sin(1/x)
    delta = min(Fr(1), Fr(1, 100) / 7)
    assert delta == Fr(1, 700) and near(1000 * delta, '1.4') and near(Fr(30014, 10000) ** 2, '9.0084')
    assert Fr(30014, 10000) ** 2 - 9 < Fr(1, 100) and Fr(30014, 10000) - 3 < delta
    for n in range(1, 9):
        assert abs(math.sin(2 * math.pi * n)) < 1e-12 and abs(math.sin(2 * math.pi * n + math.pi / 2) - 1) < 1e-12

    # 4.B: sin x / x
    for k in range(1, 157):
        x = k / 100
        assert math.cos(x) < math.sin(x) / x < 1 and math.sin(x) / 2 < x / 2 < math.tan(x) / 2
        thin = 2000 * math.sin(x / 2000) / 2                     # the sector as 2000 thin triangles
        assert abs(thin - x / 2) < 1e-6
    assert near(math.cos(0.1), '0.99500') and near(math.sin(0.1) / 0.1, '0.99833')
    assert near(math.pi / 180, '0.01745') and abs(math.sin(math.radians(1e-4)) / 1e-4 - math.pi / 180) < 1e-9
    assert abs((1 - math.cos(1e-3)) / 1e-6 - 0.5) < 1e-6

    # 5.A: bisection for cos x = x
    f = lambda x: fd(x) - dcos(x)
    I, middles, intervals = (Fr(0), Fr(1)), [], [(Fr(0), Fr(1))]
    for _ in range(20):
        middles.append(sum(I) / 2)
        I = halve(f, *I)
        intervals.append(I)
    assert middles[:7] == [Fr(1, 2), Fr(3, 4), Fr(5, 8), Fr(11, 16), Fr(23, 32), Fr(47, 64), Fr(95, 128)]
    assert intervals[7] == (Fr(47, 64), Fr(95, 128)) and near(intervals[7][0], '0.7344') and near(intervals[7][1], '0.7422')
    root = Dec('0.739')
    for _ in range(8):                                      # Newton's method, with the slope 1 + sin x
        root -= (root - dcos(root)) / (1 + (1 - dcos(root) ** 2).sqrt())
    assert abs(dcos(root) - root) < Dec(10) ** -45 and near(root, '0.739085') and near(dcos(Dec('0.739085')), '0.739085')
    assert all(abs(fd(sum(J) / 2) - root) <= fd(Fr(1, 2 ** (n + 1))) for n, J in enumerate(intervals))
    assert 2 ** 20 == 1048576 >= 10 ** 6 > 2 ** 19
    assert Fr(1, 2 ** 21) <= Fr(1, 2 * 10 ** 6) < Fr(1, 2 ** 20)

    # 5.C: the counterexamples
    for n in range(1, 50):
        assert 1 / Fr(1, n + 1) - 1 / Fr(1, n) == 1 and Fr(1, n) - Fr(1, n + 1) < Fr(1, n)
        assert (n + Fr(1, n)) ** 2 - n ** 2 == 2 + Fr(1, n ** 2)

    # 9: the exercises
    S = [Fr(n, n + 1) for n in range(1, 400)]
    assert min(S) == Fr(1, 2) and max(S) < 1 and 1 - max(S) < Fr(1, 300)
    assert near(Dec(10100).sqrt() - 100, '0.4988')
    n = Dec(10 ** 6)
    assert abs((n * n + n).sqrt() - n - Dec('0.5')) < Dec('1e-6')
    assert abs((n * n + n).sqrt() - n - 1 / ((1 + 1 / n).sqrt() + 1)) < Dec('1e-30')
    r720 = Dec(720).sqrt()
    assert 12 * (12 - 7) * (12 - 8) * (12 - 9) == 720 and heron(Fr(720), Fr(27)) == 26 + Fr(5, 6)
    assert (26 + Fr(5, 6)) ** 2 == 720 + Fr(1, 36) and near(fd(26 + Fr(5, 6)) - r720, '0.00052')
    assert abs((27 - r720) ** 2 / 54 - (fd(26 + Fr(5, 6)) - r720)) < Dec('1e-40')
    best = max(6 * (6 - Fr(p, 4)) * (6 - Fr(q, 4)) * (6 - (12 - Fr(p + q, 4)))
               for p in range(1, 25) for q in range(1, 25) if 24 <= p + q)
    assert best == 48 and near(Dec(48).sqrt(), '6.93') and abs(Dec(48).sqrt() - 4 * Dec(3).sqrt()) < Dec('1e-45')
    for p in range(0, 40):
        for q in range(0, 40):
            u, v = p / 7, q / 9
            assert abs(math.sqrt(u) - math.sqrt(v)) <= math.sqrt(abs(u - v)) + 1e-12
    return intervals, float(root)


# ---------------------------------------------------------------- the figures
def means_semicircle(lang):
    title, dec = {'en': ('The three means of a = 1 and b = 4', '.'),
                  'sr': ('Три средине бројева a = 1 и b = 4', ',')}[lang]
    num = lambda s: s.replace('.', dec)
    unit, y0, left = 80, 272, 64
    P = lambda x, y: (left + unit * x, y0 - unit * y)
    a, b = 1, 4
    r = (a + b) / 2
    g = math.sqrt(a * b)
    O, D, G, top = P(r, 0), P(a, 0), P(a, g), P(r, r)
    u = ((O[0] - G[0]) / (unit * r), (O[1] - G[1]) / (unit * r))          # from G towards the centre
    h = g * g / r
    E = (G[0] + unit * h * u[0], G[1] + unit * h * u[1])
    assert abs((D[0] - E[0]) * u[0] + (D[1] - E[1]) * u[1]) < 1e-9 and abs(h - 1.6) < 1e-12
    arc = [P(r + r * math.cos(math.pi * k / 120), r * math.sin(math.pi * k / 120)) for k in range(121)]
    body = [text(270, 36, title, WHITE, 15, 'middle', True),
            line(P(0, 0), P(a + b, 0), GREY, 1.6), polyline(arc, WHITE, 1.8),
            line(O, top, BLUE, 2.6), line(G, O, BLUE, 1.4, '5 4'), line(D, E, GREY, 1.1, '3 3'),
            line(D, G, GOLD, 2.8), line(G, E, PINK, 3.6),
            corner(D, (1, 0), (0, -1), 8, GREY), corner(E, (-u[0], -u[1]), (-u[1], u[0]), 7, GREY)]
    body += [dot(q, 3.2, WHITE) for q in (P(0, 0), P(a + b, 0), D, O, G, top)]
    body += [text(D[0] - 9, 208, 'G', GOLD, 15, 'end', True), text(O[0] + 9, 122, 'A', BLUE, 15, 'start', True),
             text((G[0] + E[0]) / 2 + 9, (G[1] + E[1]) / 2 - 1, 'H', PINK, 15, 'start', True),
             text((P(0, 0)[0] + D[0]) / 2, y0 + 22, 'a = 1', WHITE, 13, 'middle'),
             text((D[0] + P(a + b, 0)[0]) / 2, y0 + 22, 'b = 4', WHITE, 13, 'middle'),
             text((D[0] + O[0]) / 2 + 12, y0 - 7, num('1.5'), GREY, 12, 'middle')]
    x = O[0] + 32
    body += [text(x, 156, num('A = (a + b)/2 = 2.5'), BLUE, 13), text(x, 180, 'G = √(ab) = 2', GOLD, 13),
             text(x, 204, num('H = 2ab/(a + b) = 1.6'), PINK, 13),
             text(x, 236, num('A^{2} = G^{2} + 1.5^{2}'), WHITE, 13)]
    write('means_semicircle', lang, body)


def bisection_cosine(lang, intervals, root):
    title, dec = {'en': ('Seven halvings for cos x = x', '.'), 'sr': ('Седам половљења за cos x = x', ',')}[lang]
    X = lambda t: 62 + 420 * float(t)
    Y = lambda v: 152 - 100 * v
    body = [text(270, 30, title, WHITE, 15, 'middle', True),
            line((X(0), Y(0)), (X(1) + 14, Y(0)), GREY, 1.1), line((X(0), Y(0)), (X(0), Y(1) - 6), GREY, 1.1),
            polyline([(X(k / 60), Y(math.cos(k / 60))) for k in range(61)], BLUE, 2.4),
            line((X(0), Y(0)), (X(1), Y(1)), GOLD, 2.4),
            line((X(root), Y(root)), (X(root), 300), PINK, 1.2, '4 4'), dot((X(root), Y(root)), 4.2, PINK),
            text(X(0.36), Y(math.cos(0.36)) + 20, 'y = cos x', BLUE, 13, 'end'),
            text(X(0.42), Y(0.24), 'y = x', GOLD, 13), text(X(0), Y(0) + 14, '0', GREY, 11, 'middle'),
            text(X(1), Y(0) + 14, '1', GREY, 11, 'middle'),
            text(X(root) + 8, Y(root) + 26, f'{root:.6f}…'.replace('.', dec), PINK, 12)]
    row = lambda n: 184 + 16.5 * n
    show = lambda q: str(q) if q.denominator > 1 else str(q.numerator)
    for n, (p, q) in enumerate(intervals[:8]):
        y = row(n)
        body.append(line((X(p), y), (X(q), y), WHITE, 2.2))
        for t in (p, q):
            new = n > 0 and t not in intervals[n - 1]
            body.append(line((X(t), y - 4.5), (X(t), y + 4.5), PURPLE if new else WHITE, 2.6 if new else 1.6))
        if n == 0:
            body.append(text(X(0) - 12, y + 4, '0', GREY, 11, 'end'))
        else:
            body.append(text(X(0) - 12, y + 4, str(n), GREY, 11, 'end'))
            body.append(text(X(0) + 8, y + 4, f'[{show(p)}, {show(q)}]', GREY, 11))
    write('bisection_cosine', lang, body)


if __name__ == '__main__':
    found, zero = checks()
    for language in ('en', 'sr'):
        means_semicircle(language)
        bisection_cosine(language, found, zero)
    print('intro_limits: all numbers of the lesson checked, 2 figures written in 2 languages')
