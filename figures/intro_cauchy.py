#!/usr/bin/env python3
"""Figures of lesson `cauchy_theorem_formula_series`.

  cauchy_taylor_discs    the discs of convergence of the Taylor series of 1/(1 + z^2) about 0, 1 and 2: the circles have
                         the radii 1, sqrt 2, sqrt 5, and all three pass through the poles i and -i
  cauchy_laurent_rings   the two rings of 1/(z(z - 1)) around 0 with the poles 0 and 1, a circle in each of them, and the
                         two series of Laurent

The script also checks every number of the lesson: the integrals of z^2 and of conj z, the powers around a circle, the
source and the whirl, the Gaussian on a parallel line, Cauchy's formula and the mean value for e^z, the radii of
convergence by the root test, the bound for 10!, the solutions of e^(1/z) = w, the two rings and the six exercises.

Usage: python3 figures/intro_cauchy.py <out_dir>
"""
import cmath
import math
import random
import re
import sys
from fractions import Fraction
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


def circle(p, r, color, width, dash=None):
    e = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"{e}/>')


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
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
            f'stroke-linejoin="round"{e}/>')


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


# ---------------------------------------------------------------- checks of the lesson
def near(x, shown):
    """x rounds to the number `shown`, given as a string with its decimals, for example '1.0571'."""
    unit = 10.0 ** -(len(shown.split('.')[1]) if '.' in shown else 0)
    return abs(x - float(shown)) <= unit / 2 * (1 + 1e-9)


def along(f, gamma, a, b, n=4000):
    """The integral of f along the path gamma from the time a to the time b (rule of the midpoints of the chords)."""
    h, s = (b - a) / n, 0j
    for k in range(n):
        p, q = gamma(a + k * h), gamma(a + (k + 1) * h)
        s += f(gamma(a + (k + 0.5) * h)) * (q - p)
    return s


def round_circle(f, c, r, n=2000):
    """The integral over the circle, by equal steps of the angle; exact to rounding for a function analytic near it."""
    s = 0j
    for k in range(n):
        e = r * cmath.exp(2j * math.pi * k / n)
        s += f(c + e) * 1j * e
    return s * 2 * math.pi / n


def close(z, w, tol=1e-9):
    return abs(z - w) < tol


def bernoulli(n):
    """B_0, ..., B_n with B_1 = -1/2, as fractions."""
    b = [Fraction(1)]
    for m in range(1, n + 1):
        b.append(-sum(math.comb(m + 1, k) * b[k] for k in range(m)) / (m + 1))
    return b


def checks():
    pi = math.pi
    # part 1: the integral along a path
    end = (1 + 1j) ** 3 / 3
    assert close(end, (-2 + 2j) / 3)
    assert close(along(lambda z: z * z, lambda t: t * (1 + 1j), 0, 1), end, 1e-6)
    assert close(along(lambda z: z * z, lambda t: complex(t, t * t), 0, 1), end, 1e-6)
    conj = lambda z: z.conjugate()
    diagonal = along(conj, lambda t: t * (1 + 1j), 0, 1)
    sides = along(conj, lambda t: complex(t, 0), 0, 1) + along(conj, lambda t: complex(1, t), 0, 1)
    assert close(diagonal, 1) and close(sides, 1 + 1j) and close(sides - diagonal, 2j * 0.5)
    assert close(round_circle(conj, 0.3 + 1j, 1.7), 2j * pi * 1.7 ** 2)
    for n in range(-4, 5):
        assert close(round_circle(lambda z: (z - 2) ** n, 2, 0.8), 2j * pi if n == -1 else 0)
    assert close(round_circle(lambda z: -1j / z, 0, 3), 2 * pi)
    # part 2: the Gaussian on the line y = b, and the corner
    for b in (0.0, 0.5, 1.0, 1.5):
        h = 1 / 64
        s = sum(cmath.exp(-complex(k * h, b) ** 2) for k in range(-640, 641)) * h
        c = sum(math.exp(-(k * h) ** 2) * math.cos(2 * b * k * h) for k in range(-640, 641)) * h
        assert close(s, math.sqrt(pi)) and close(c, math.sqrt(pi) * math.exp(-b * b))
    for n in (1, 5, 50):
        for x in (-2.0, -0.1, 0.0, 0.03, 1.0):
            assert 0 <= math.sqrt(x * x + 1 / n ** 2) - abs(x) <= 1 / n + 1e-15
    # part 3: Cauchy's formula, the mean value, the radii of convergence
    assert close(round_circle(lambda z: cmath.exp(z) / (z - 1), 0, 2), 2j * pi * math.e)
    c = 0.4 - 0.2j
    assert close(round_circle(lambda z: cmath.exp(z) / (z - c), c, 1.3) / (2j * pi), cmath.exp(c))
    for x, r in ((0, 1), (1, math.sqrt(2)), (2, math.sqrt(5))):
        # 1/(1 + z^2) = (1/(z - i) - 1/(z + i))/(2i), so a_n = (-1)^n ((x - i)^-(n+1) - (x + i)^-(n+1))/(2i)
        a = [((-1) ** n * (complex(x, -1) ** -(n + 1) - complex(x, 1) ** -(n + 1)) / 2j).real for n in range(400)]
        root = max(abs(a[n]) ** (1 / n) for n in range(380, 400))
        assert abs(1 / root - r) < 0.01 and abs(abs(complex(x, -1)) - r) < 1e-12
    assert close((-1 + 1j) ** 2 + 2 * (-1 + 1j) + 2, 0) and abs(abs(-1 + 1j) - math.sqrt(2)) < 1e-12
    b = bernoulli(40)
    assert b[1] == Fraction(-1, 2) and b[2] == Fraction(1, 6)
    size = float(abs(b[40]) / math.factorial(40)) * (2 * pi) ** 40
    assert abs(size - 2) < 1e-9          # |B_2k|/(2k)! = 2 zeta(2k)/(2 pi)^2k, so the radius is 2 pi
    assert abs(cmath.exp(2j * pi) - 1) < 1e-12
    # part 4: the factorial, the zeros of sin(1/z), Schwarz's lemma on an example
    ten = (10 / math.e) ** 10
    assert near(ten, '453999') and math.factorial(10) == 3628800
    assert near(3628800 / ten, '7.99') and near(math.sqrt(20 * pi), '7.93')
    assert all(abs(math.sin(pi * k)) < 1e-12 for k in range(1, 9)) and math.sin(pi / 2) == 1
    random.seed(4)
    for _ in range(400):
        z = cmath.rect(math.sqrt(random.random()) * 0.999, random.uniform(0, 2 * pi))
        assert abs(z * (z - 0.5) / (1 - 0.5 * z)) <= abs(z) + 1e-12
    # part 5: singularities, Laurent's series
    for w in (1, 1j, -3 + 0.5j):
        for k in (50, 1000):
            z = 1 / (cmath.log(w) + 2j * pi * k)
            assert abs(z) < 1 / (2 * pi * (k - 1)) and close(cmath.exp(1 / z), w, 1e-8)
    f = lambda z: 1 / (z * (z - 1))
    z = 0.3 - 0.4j
    assert close(f(z), -1 / z - sum(z ** n for n in range(200)))
    z = -1.1 + 0.9j
    assert close(f(z), sum(z ** -n for n in range(2, 200)))
    assert close(round_circle(f, 0, 0.5), -2j * pi) and close(round_circle(f, 0, 1.5), 0)
    assert close(round_circle(lambda z: cmath.exp(1 / z), 0, 0.7), 2j * pi)
    # the exercises
    assert close(round_circle(lambda z: cmath.exp(z) / z ** 3, 0, 1), 1j * pi)
    assert abs(abs(1 + 1j) - math.sqrt(2)) < 1e-12 and abs(abs(3 - (1 + 1j)) - math.sqrt(5)) < 1e-12
    assert close((1 + 1j) ** 2 - 2 * (1 + 1j) + 2, 0)
    n = 400
    mean = sum(math.exp(math.cos(2 * pi * k / n)) * math.cos(math.sin(2 * pi * k / n)) for k in range(n)) / n
    assert abs(mean - 1) < 1e-12
    assert close(1j * 0.5, 0.5j)
    assert close(round_circle(f, 1, 0.5), 2j * pi)
    z = 1.2 + 0.3j
    assert close(f(z), 1 / (z - 1) + sum((-1) ** (n + 1) * (z - 1) ** n for n in range(200)))


def discs(lang):
    L = lambda en, sr: en if lang == 'en' else sr
    s, ox, oy = 58.0, 96.0, 160.0
    M = lambda x, y: (ox + s * x, oy - s * y)
    out = [line((14, oy), (372, oy), GREY, 1, None, 0.6), line((ox, 12), (ox, 308), GREY, 1, None, 0.35)]
    data = ((0, 1.0, BLUE), (1, math.sqrt(2), GOLD), (2, math.sqrt(5), PURPLE))
    for x, r, colour in data:
        assert abs(math.hypot(x, 1) - r) < 1e-12        # every circle passes through i and -i
        out.append(circle(M(x, 0), s * r, colour, 2.4))
        out.append(line(M(x, 0), M(0, 1), colour, 1.3, '4 4'))
    for x, r, colour in data:
        out.append(dot(M(x, 0), 4.5, colour))
        out.append(text(M(x, 0)[0] + 7, oy + 18, str(x), colour, 14, 'start', True))
    for y, name in ((1, 'i'), (-1, '−i')):
        p = M(0, y)
        out.append(dot(p, 6, PINK))
        out.append(text(p[0] - 12, p[1] + (-8 if y > 0 else 18), name, PINK, 16, 'end', True))
    x0 = 384
    out += [text(x0, 46, L('the function', 'функција'), GREY, 13), text(x0, 68, '1/(1 + z^{2})', WHITE, 16, 'start', True),
            text(x0, 104, L('is infinite only', 'бесконачна је само'), GREY, 13),
            text(x0, 122, L('at i and at −i', 'у i и у −i'), PINK, 13),
            text(x0, 164, L('radius about', 'полупречник око'), GREY, 13),
            text(x0, 190, L('0:  1', '0:  1'), BLUE, 15, 'start', True),
            text(x0, 214, '1:  √2 = 1.414' if lang == 'en' else '1:  √2 = 1,414', GOLD, 15, 'start', True),
            text(x0, 238, '2:  √5 = 2.236' if lang == 'en' else '2:  √5 = 2,236', PURPLE, 15, 'start', True),
            text(x0, 276, L('every circle passes', 'сваки круг пролази'), GREY, 13),
            text(x0, 294, L('through both points', 'кроз обе тачке'), GREY, 13)]
    assert near(math.sqrt(2), '1.414') and near(math.sqrt(5), '2.236')
    return out


def turning(c, r, colour, at):
    """An arrow head on the circle at the angle `at`, pointing anticlockwise."""
    e = lambda a: (c[0] + r * math.cos(a), c[1] - r * math.sin(a))
    q, p = e(at), e(at - 9 / r)
    d = math.hypot(q[0] - p[0], q[1] - p[1])
    u = ((q[0] - p[0]) / d, (q[1] - p[1]) / d)
    a = (p[0] - 4.6 * u[1], p[1] + 4.6 * u[0])
    b = (p[0] + 4.6 * u[1], p[1] - 4.6 * u[0])
    return f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {a[0]:.2f} {a[1]:.2f} L {b[0]:.2f} {b[1]:.2f} Z" fill="{colour}"/>'


def rings(lang):
    L = lambda en, sr: en if lang == 'en' else sr
    s, c = 66.0, (152.0, 160.0)
    M = lambda x, y: (c[0] + s * x, c[1] - s * y)
    out = [f'  <circle cx="{c[0]:.2f}" cy="{c[1]:.2f}" r="{2.1 * s:.2f}" fill="{PURPLE}" fill-opacity="0.13" stroke="none"/>',
           f'  <circle cx="{c[0]:.2f}" cy="{c[1]:.2f}" r="{s:.2f}" fill="#050811" stroke="none"/>',
           f'  <circle cx="{c[0]:.2f}" cy="{c[1]:.2f}" r="{s:.2f}" fill="{BLUE}" fill-opacity="0.16" stroke="none"/>',
           line((8, c[1]), (296, c[1]), GREY, 1, None, 0.5),
           circle(c, s, GREY, 1.4, '5 4'),
           circle(c, 0.5 * s, BLUE, 2.6), circle(c, 1.5 * s, PURPLE, 2.6)]
    out += [turning(c, 0.5 * s, BLUE, math.pi / 2 + 0.2), turning(c, 1.5 * s, PURPLE, math.pi / 2 + 0.1)]
    for x, name in ((0, '0'), (1, '1')):
        p = M(x, 0)
        out.append(dot(p, 5.5, PINK))
        out.append(text(p[0] + (0 if x == 0 else 8), p[1] + (20 if x == 0 else 18), name, PINK, 15,
                        'middle' if x == 0 else 'start', True))
    x0 = 312
    out += [text(x0, 40, '1/(z(z − 1))', WHITE, 17, 'start', True),
            text(x0, 62, L('poles 0 and 1', 'полови 0 и 1'), PINK, 13),
            text(x0, 104, '0 < |z| < 1', BLUE, 15, 'start', True),
            text(x0, 128, '−1/z − 1 − z − z^{2} − …', BLUE, 15),
            text(x0, 152, L('integral: −2πi', 'интеграл: −2πi'), WHITE, 13),
            text(x0, 200, '|z| > 1', PURPLE, 15, 'start', True),
            text(x0, 224, '1/z^{2} + 1/z^{3} + 1/z^{4} + …', PURPLE, 15),
            text(x0, 248, L('no term 1/z, integral: 0', 'нема члана 1/z, интеграл: 0'), WHITE, 13),
            text(x0, 290, L('dashed: |z| = 1', 'испрекидано: |z| = 1'), GREY, 12)]
    return out


checks()
for lang in ('en', 'sr'):
    write('cauchy_taylor_discs', lang, discs(lang))
    write('cauchy_laurent_rings', lang, rings(lang))
print('ok')
