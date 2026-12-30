#!/usr/bin/env python3
"""Figures of lesson `series_uniform_convergence`.

  series_two_orders       the first thirty partial sums of 1 - 1/2 + 1/3 - 1/4 + ... in the usual order and in the
                          order 1 + 1/3 - 1/2 + 1/5 + 1/7 - 1/4 + ..., with the two levels ln 2 and (3/2) ln 2
  series_powers_uniform   the powers x^n for n = 1, 2, 5, 11, 30 with the band of the width 0.1 about the limit: on
                          [0, 1] every curve leaves the band, on [0, 0.8] the curves from n = 11 on stay in it

The script also checks every number of the lesson: the bouncing ball, the ten terms of the sum of 1/k^2 with the two
integrals, the harmonic sums, the partial sums of ln 2 in both orders and in the order of p positive and q negative
terms, the greedy order of Riemann's proof, the waiting times of the powers, the moving bumps, Takagi's integers, the
first head, the binomial series, the exponential series with its remainder, Euler's formula, the errors of the
series of Leibniz and Machin and of the series of e, and the six exercises. Sums are computed with fractions or with
sixty decimals.

Usage: python3 figures/intro_series.py <out_dir>
"""
import cmath
import math
import re
import sys
from decimal import Decimal as Dec, getcontext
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


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def ring(p, r, color, width):
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="#050811" stroke="{color}" '
            f'stroke-width="{width}"/>')


def polyline(points, color, width, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    e = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
            f'stroke-linejoin="round"{e}/>')


def band(x0, y0, x1, y1, color, opacity):
    return (f'  <rect x="{x0:.2f}" y="{y0:.2f}" width="{x1 - x0:.2f}" height="{y1 - y0:.2f}" fill="{color}" '
            f'fill-opacity="{opacity}"/>')


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


# ---------------------------------------------------------------- the mathematics of the lesson
def fd(x):
    return x if isinstance(x, Dec) else Dec(x.numerator) / Dec(x.denominator)


def near(x, shown):
    """x rounds to the number `shown`, given as a string with its decimals."""
    digits = len(shown.split('.')[1].split('e')[0]) if '.' in shown else 0
    unit = Dec(10) ** (-digits + (int(shown.split('e')[1]) if 'e' in shown else 0))
    x = x if isinstance(x, Dec) else fd(x) if isinstance(x, (Fr, int)) else Dec(x)
    return abs(x - Dec(shown)) <= unit / 2


def dsum(term, eps=Dec(10) ** -55):
    """The sum of term(0) + term(1) + ... for terms that shrink at least geometrically."""
    s, k = Dec(0), 0
    while True:
        t = term(k)
        s += t
        k += 1
        if abs(t) < eps:
            return s


def arctan_inv(m):
    return dsum(lambda k: Dec((-1) ** k) / ((2 * k + 1) * Dec(m) ** (2 * k + 1)))


PI = 4 * (4 * arctan_inv(5) - arctan_inv(239))
LN2 = Dec(2).ln()
E = Dec(1).exp()
alt = lambda k: Fr((-1) ** k, k + 1)                              # the terms of 1 - 1/2 + 1/3 - ...


def in_blocks(p, q, count):
    """The first `count` terms in the order: p positive ones, q negative ones, and so on."""
    out, plus, minus = [], 0, 1
    while len(out) < count:
        for _ in range(p):
            out.append(alt(plus))
            plus += 2
        for _ in range(q):
            out.append(alt(minus))
            minus += 2
    return out[:count]


def partial(terms):
    s, out = Fr(0), []
    for t in terms:
        s += t
        out.append(s)
    return out


def H(n):
    return sum(Fr(1, k) for k in range(1, n + 1))


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + 4 * sum(f(a + (2 * k + 1) * h) for k in range(n // 2))
                    + 2 * sum(f(a + 2 * k * h) for k in range(1, n // 2)))


def check_series():
    # 1.A: the geometric series, the doll, the ball
    for q in (Fr(1, 2), Fr(-2, 3), Fr(3, 4), Fr(2)):
        for n in range(12):
            assert sum(q ** k for k in range(n)) == (1 - q ** n) / (1 - q)
    assert 1 / (1 - Fr(2)) == -1
    assert 1 + 2 * Fr(3, 4) / (1 - Fr(3, 4)) == 7
    r3 = Dec(3).sqrt()
    q, fall = r3 / 2, (Dec(2) / Dec('9.81')).sqrt()
    assert abs(1 + 2 * q / (1 - q) - (7 + 4 * r3)) < Dec('1e-50')
    whole = (7 + 4 * r3) * fall
    assert near(fall, '0.4515') and near(7 + 4 * r3, '13.93') and near(whole, '6.29') and Dec('6.288') < whole < Dec('6.289')
    times = [fall] + [2 * (2 * Dec('0.75') ** k / Dec('9.81')).sqrt() for k in range(1, 400)]
    assert abs(sum(times) - whole) < Dec('1e-20')
    assert near(times[0], '0.452') and near(times[1], '0.782') and near(q, '0.866')
    assert near(Dec('0.452') + Dec('0.782') / (1 - Dec('0.866')), '6.29')
    assert Fr(9, 10) / (1 - Fr(1, 10)) == 1 and 1 - sum(Fr(9, 10 ** k) for k in range(1, 9)) == Fr(1, 10 ** 8)

    # 1.B: positive terms
    for n in range(1, 60):
        assert math.log(n + 1) <= H(n) <= 1 + math.log(n)
    assert 99 / math.log(10) > 42                                  # H_n >= 100 needs ln n >= 99, that is n > 10^42
    ten = sum(Fr(1, k * k) for k in range(1, 11))
    assert near(ten, '1.5498') and near(ten + Fr(1, 11), '1.6407') and near(ten + Fr(1, 10), '1.6498')
    assert Dec('1.6406') < fd(ten + Fr(1, 11)) < PI ** 2 / 6 < fd(ten + Fr(1, 10)) < Dec('1.6498')
    assert near(PI ** 2 / 6, '1.6449') and near(PI, '3.14159265358979')
    for p in (0.5, 1.5, 2, 3):
        assert abs(simpson(lambda x: x ** -p, 1, 5) - (5 ** (1 - p) - 1) / (1 - p)) < 1e-9
    for k in (10 ** 3, 10 ** 6):
        assert abs(k / (k + 1) - 1) < 2e-3 and abs((k / (k + 1)) ** 2 - 1) < 3e-3

    # 1.C: alternating signs
    s = [Fr(0)] + partial(alt(k) for k in range(200))
    assert near(s[10], '0.6456') and near(s[11], '0.7365') and near(LN2, '0.6931')
    assert near(LN2 - fd(s[10]), '0.0475') and near(Fr(1, 11), '0.0909') and LN2 - fd(s[10]) < fd(Fr(1, 11))
    for n in range(1, 101):
        assert s[2 * n] == H(2 * n) - H(n) == sum(Fr(1, k) for k in range(n + 1, 2 * n + 1))
        assert Dec((2 * n + 1)) / (n + 1) <= fd(s[2 * n]).exp() <= 2
        assert 0 <= (-1) ** n * (LN2 - fd(s[n])) <= fd(Fr(1, n + 1))
    bad = partial(Fr(1, k // 2 + 1) if k % 2 == 0 else -Fr(1, 2 ** (k // 2 + 1)) for k in range(4000))
    assert [Fr(1), Fr(1, 2), Fr(1), Fr(3, 4), Fr(13, 12), Fr(23, 24)] == bad[:6] and bad[-1] > 7
    assert sum(Fr(1, 2 ** k) for k in range(1, 60)) < 1

    # 2.A: the square of 1 - 1/sqrt 2 + 1/sqrt 3 - ...
    for n in range(60):
        c = sum(1 / math.sqrt((k + 1) * (n - k + 1)) for k in range(n + 1))
        assert c >= 2 * (n + 1) / (n + 2) - 1e-12 >= 1 - 1e-12
        assert all(math.sqrt((k + 1) * (n - k + 1)) <= (n + 2) / 2 + 1e-12 for k in range(n + 1))

    # 2.B: another order
    other = in_blocks(2, 1, 3000)
    assert other[:6] == [Fr(1), Fr(1, 3), -Fr(1, 2), Fr(1, 5), Fr(1, 7), -Fr(1, 4)]
    row1 = [alt(k) for k in range(400)]
    row2 = [Fr(0) if k % 2 == 0 else alt(k // 2) / 2 for k in range(400)]
    row3 = [a + b for a, b in zip(row1, row2)]
    assert row3[:8] == [1, 0, Fr(1, 3), -Fr(1, 2), Fr(1, 5), 0, Fr(1, 7), -Fr(1, 4)]
    assert [t for t in row3 if t] == other[:300]
    usual, new = partial(row1), partial(other[:300])
    assert near(usual[29], '0.6768') and near(new[29], '1.0152') and near(3 * LN2 / 2, '1.0397')
    assert near(3 * LN2 / 2, '1.0397208') and abs(fd(new[299]) - 3 * LN2 / 2) < Dec('0.003')
    for p, q in ((2, 1), (1, 4), (3, 2), (1, 1), (5, 3)):
        limit = LN2 + (Dec(p) / Dec(q)).ln() / 2
        run = [Fr(0)] + partial(in_blocks(p, q, 60 * (p + q)))
        for n in (1, 2, 7, 60):
            assert run[n * (p + q)] == H(2 * n * p) - H(n * p) / 2 - H(n * q) / 2
        assert abs(fd(run[60 * (p + q)]) - limit) < Dec('0.01')

    # 2.C: the greedy order of Riemann's proof, for a few sums S
    for S in (Fr(0), Fr(2), Fr(-1), Fr(157, 50)):
        total, plus, minus, used = 0.0, 0, 1, []
        for _ in range(6000):
            if total <= S:
                total, plus, last = total + 1 / (plus + 1), plus + 2, 1 / (plus + 1)
            else:
                total, minus, last = total - 1 / (minus + 1), minus + 2, 1 / (minus + 1)
            used.append(last)
        assert abs(total - float(S)) < 0.02 and len(set(used)) == len(used)


def check_functions():
    # 3.A: the powers
    for x, n in ((Fr(8, 10), 11), (Fr(9, 10), 22), (Fr(99, 100), 230), (Fr(999, 1000), 2302)):
        assert x ** n < Fr(1, 10) <= x ** (n - 1)
    assert near(Fr(8, 10) ** 11, '0.086') and 2301 < math.log(10) / -math.log(0.999) < 2302
    for n in (1, 2, 5, 11, 30, 1000):
        assert abs((0.5 ** (1 / n)) ** n - 0.5) < 1e-12 and 0.5 ** (1 / n) < 1

    # 3.B: a kick, a flat bump, small waves
    for n in (1, 2, 5, 20):
        v = lambda t: 2 * n * t * (1 - t * t) ** (n - 1)
        assert abs(simpson(v, 0, 1) - 1) < 1e-9
    assert all(2 * n * t * (1 - t * t) ** (n - 1) < 1e-6 for t in (0.1, 0.5, 0.9) for n in (4000,))
    assert all(Fr(1, n) * n == 1 for n in range(1, 9))
    assert [round(math.cos(n * math.pi)) for n in range(5)] == [1, -1, 1, -1, 1]

    # 3.C: the rest of a geometric bound, Takagi's integers
    for C, q, n in ((1, Fr(1, 2), 5), (2, Fr(1, 3), 4)):
        assert abs(sum(C * q ** k for k in range(n, n + 200)) - C * q ** n / (1 - q)) < Fr(1, 10 ** 40)

    def takagi(x):                                             # exact at a dyadic x: the later terms are 0
        total, k = Fr(0), 0
        while x.denominator > 1:
            total += abs(x - round(x)) / 2 ** k
            x, k = 2 * x, k + 1
        return total

    assert takagi(Fr(1, 2)) == Fr(1, 2) and takagi(Fr(1, 4)) == Fr(1, 2)
    for n in range(8):
        for j in range(2 ** n):
            m = (takagi(Fr(j + 1, 2 ** n)) - takagi(Fr(j, 2 ** n))) * 2 ** n
            assert m.denominator == 1 and m.numerator % 2 == n % 2 and abs(m) <= n


def check_powers():
    # 4.A: three radii, and the radius e
    assert [Fr(math.factorial(k), math.factorial(k + 1)) for k in (9, 99)] == [Fr(1, 10), Fr(1, 100)]
    c = lambda k: Fr(math.factorial(k), k ** k)
    assert all(c(k) / c(k + 1) == (1 + Fr(1, k)) ** k for k in range(1, 60))
    root = lambda k: (Dec(k ** k) / Dec(math.factorial(k))) ** (Dec(1) / k)
    assert near(c(1000) / c(1001), '2.717') and near(root(1000), '2.706') and near(E, '2.718')
    assert root(10) < root(100) < root(1000) < E and c(100) / c(101) < c(1000) / c(1001) < E
    # 4.B: the first head, the logarithm, the arc tangent, the binomial series
    for q in (Fr(1, 2), Fr(-1, 3), Fr(3, 5)):
        assert abs(sum(k * q ** k for k in range(400)) - q / (1 - q) ** 2) < Fr(1, 10 ** 30)
    assert Fr(1, 2) / (1 - Fr(1, 2)) ** 2 == 2
    for x in (0.0, 0.3, 0.9, 1.0):
        for n in (1, 4, 25, 200):
            s = sum((-1) ** k * x ** (k + 1) / (k + 1) for k in range(n))
            assert abs(math.log(1 + x) - s) <= 1 / (n + 1) + 1e-15
    assert abs(sum((-1) ** k * 0.7 ** (2 * k + 1) / (2 * k + 1) for k in range(80)) - math.atan(0.7)) < 1e-12
    for a, x in ((0.5, 0.4), (-0.5, -0.5), (-1.3, 0.6)):
        c, s = 1.0, 0.0
        for k in range(200):
            s += c * x ** k
            c *= (a - k) / (k + 1)
        assert abs(s - (1 + x) ** a) < 1e-12
    assert abs(1 / (1 + 0.999999) - 0.5) < 1e-6

    # 4.C: the exponential function
    for z in (1 + 0j, 2j, -3 + 1j, 0.5 - 2j):
        for n in (1, 3, 8, 15):
            s = sum(z ** k / math.factorial(k) for k in range(n))
            assert abs(cmath.exp(z) - s) <= abs(z) ** n / math.factorial(n) * math.exp(abs(z)) + 1e-12
        w = 1.5 - 0.5j
        for n in range(9):
            c = sum(z ** k / math.factorial(k) * w ** (n - k) / math.factorial(n - k) for k in range(n + 1))
            assert abs(c - (z + w) ** n / math.factorial(n)) < 1e-9
    for phi in (0.3, 1.0, math.pi, -2.0):
        assert abs(cmath.exp(1j * phi) - complex(math.cos(phi), math.sin(phi))) < 1e-14
        even = sum((-1) ** m * phi ** (2 * m) / math.factorial(2 * m) for m in range(20))
        odd = sum((-1) ** m * phi ** (2 * m + 1) / math.factorial(2 * m + 1) for m in range(20))
        assert abs(even - math.cos(phi)) < 1e-12 and abs(odd - math.sin(phi)) < 1e-12
    # 4.D
    assert abs(sum((-1) ** k * 0.6 ** (2 * k) for k in range(200)) - 1 / 1.36) < 1e-12 and 1 + (1j) ** 2 == 0


def check_speed():
    # 5: Leibniz, Machin, e
    s = Dec(0)
    for k in range(1000):
        s += Dec(4 * (-1) ** k) / (2 * k + 1)
        n = k + 1
        if n % 2 == 0 and n >= 2:
            low = Dec(1) / n - Dec(1) / (4 * Dec(n) ** 3)
            assert low <= PI - s <= Dec(1) / n
        if n in (10, 100, 1000):
            assert near(PI - s, {10: '0.09975', 100: '0.0099998', 1000: '0.0009999998'}[n])
    assert (5 + 1j) ** 4 == 476 + 480j and (5 + 1j) ** 4 * (239 - 1j) == 114244 * (1 + 1j) and 239 ** 2 + 1 == 2 * 13 ** 4
    M = lambda n: (16 * sum(Fr((-1) ** k, (2 * k + 1) * 5 ** (2 * k + 1)) for k in range(n))
                   - 4 * sum(Fr((-1) ** k, (2 * k + 1) * 239 ** (2 * k + 1)) for k in range(n)))
    errors = {n: fd(M(n)) - PI for n in range(1, 7)}
    assert near(errors[1], '4.2e-2') and near(errors[2], '-1.0e-3')
    assert near(errors[3], '2.8e-5') and near(errors[4], '-8.8e-7') and near(errors[5], '2.9e-8')
    assert near(M(5), '3.14159268') and near(M(5), '3.1415927') and near(PI, '3.1415927')
    for k in range(12):                                        # every term at least 25 times smaller than the last
        assert Fr(1, (2 * k + 1) * 5 ** (2 * k + 1)) >= 25 * Fr(1, (2 * k + 3) * 5 ** (2 * k + 3))
    for n in range(1, 20):
        miss = E - fd(sum(Fr(1, math.factorial(k)) for k in range(n + 1)))
        assert 0 < miss < fd(Fr(1, n * math.factorial(n)))
    ten = fd(sum(Fr(1, math.factorial(k)) for k in range(10)))
    assert str(ten)[:9] == '2.7182815' and near(E - ten, '3.03e-7') and near(Fr(1, 9 * math.factorial(9)), '3.06e-7')
    assert near(E, '2.7182818') and near((1 + Fr(1, 1000)) ** 1000, '2.71692')


def check_exercises():
    for n in range(1, 60):
        assert sum(Fr(1, k * (k + 1)) for k in range(1, n + 1)) == 1 - Fr(1, n + 1)
    # the bell on [0, 1]
    bell = partial(Fr((-1) ** k, math.factorial(k) * (2 * k + 1)) for k in range(30))
    assert bell[0] == 1 and bell[1] == Fr(2, 3) and [math.factorial(k) * (2 * k + 1) for k in range(1, 7)] == [
        3, 10, 42, 216, 1320, 9360] and math.factorial(7) * 15 == 75600
    value = fd(bell[-1])
    assert near(bell[6], '0.74684') and near(value, '0.74682') and Dec('0.7468') < value < Dec('0.7469')
    assert abs(float(value) - simpson(lambda x: math.exp(-x * x), 0, 1)) < 1e-10
    assert abs(value - fd(bell[6])) < Dec(1) / 75600 < Dec('1.4e-5')
    # one positive, four negative
    assert abs(LN2 + (Dec(1) / 4).ln() / 2) < Dec('1e-50')
    # the moving bump
    f = lambda n, x: n * x / (1 + n * n * x * x)
    assert all(f(n, Fr(1, n)) == Fr(1, 2) for n in range(1, 50))
    assert all(f(n, 0.5 + 0.01 * k) <= 2 / n for n in range(1, 80) for k in range(51))
    # Pascal's middle numbers
    middle = [math.comb(2 * k, k) for k in range(400)]
    assert middle[:5] == [1, 2, 6, 20, 70] and all(
        Fr(middle[k + 1], middle[k]) == Fr(2 * (2 * k + 1), k + 1) for k in range(300))
    root2 = sum(Fr(middle[k], 8 ** k) for k in range(400))
    assert abs(fd(root2) - Dec(2).sqrt()) < Dec('1e-45')
    assert near(sum(Fr(middle[k], 8 ** k) for k in range(5)), '1.4') and abs((1 - 4 / 8) ** -0.5 - math.sqrt(2)) < 1e-15


def checks():
    check_series()
    check_functions()
    check_powers()
    check_speed()
    check_exercises()


# ---------------------------------------------------------------- the figures
def two_orders(lang):
    title, below, dec = {'en': ('The same terms in two orders', 'number of terms', '.'),
                         'sr': ('Исти сабирци у два редоследа', 'број сабирака', ',')}[lang]
    num = lambda s: s.replace('.', dec)
    X = lambda n: 52 + 15.4 * n
    Y = lambda v: 268 - 226 * (float(v) - 0.45)
    usual, new = partial(alt(k) for k in range(30)), partial(in_blocks(2, 1, 30))
    ln2 = float(LN2)
    body = [text(270, 32, title, WHITE, 15, 'middle', True),
            line((X(0), Y(0.45)), (X(30) + 8, Y(0.45)), GREY, 1.1), line((X(0), Y(0.45)), (X(0), Y(1.38)), GREY, 1.1)]
    for v in (0.5, 1.0):
        body += [line((X(0) - 4, Y(v)), (X(0), Y(v)), GREY, 1.1), text(X(0) - 8, Y(v) + 4, num(f'{v:.1f}'), GREY, 11, 'end')]
    for n in (1, 10, 20, 30):
        body += [line((X(n), Y(0.45)), (X(n), Y(0.45) + 4), GREY, 1.1),
                 text(X(n), Y(0.45) + 16, str(n), GREY, 11, 'middle')]
    body += [text(X(15), Y(0.45) + 36, below, GREY, 12, 'middle'),
             line((X(0), Y(ln2)), (X(30) + 8, Y(ln2)), BLUE, 1.2, '5 4'),
             line((X(0), Y(1.5 * ln2)), (X(30) + 8, Y(1.5 * ln2)), PINK, 1.2, '5 4')]
    for sums, color in ((usual, BLUE), (new, PINK)):
        points = [(X(k + 1), Y(s)) for k, s in enumerate(sums)]
        body.append(polyline(points, color, 1.6))
        body += [dot(p, 2.6, color) for p in points]
    body.append(dot((X(1), Y(1)), 3.4, WHITE))                      # both orders begin with 1
    right = X(30) + 8
    body += [text(right, Y(1.5 * ln2) - 50, '1 + 1/3 − 1/2 + 1/5 + 1/7 − 1/4 + …', PINK, 13, 'end'),
             text(right, Y(1.5 * ln2) - 31, num('(3/2) ln 2 = 1.0397'), PINK, 13, 'end', True),
             text(right, Y(ln2) + 34, '1 − 1/2 + 1/3 − 1/4 + 1/5 − 1/6 + …', BLUE, 13, 'end'),
             text(right, Y(ln2) - 18, num('ln 2 = 0.6931'), BLUE, 13, 'end', True)]
    write('series_two_orders', lang, body)


def powers_uniform(lang):
    title, left_note, right_note, dec = {
        'en': ('x^{n} on [0, 1] and on [0, 0.8]', 'every curve leaves the band', 'from n = 11 on: inside the band', '.'),
        'sr': ('x^{n} на [0; 1] и на [0; 0,8]', 'свака крива излази из траке', 'од n = 11: унутар траке', ',')}[lang]
    num = lambda s: s.replace('.', dec)
    unit, base, eps = 216, 262, 0.1
    colors = {1: GREY, 2: WHITE, 5: BLUE, 11: PINK, 30: PURPLE}
    body = [text(270, 32, title, WHITE, 15, 'middle', True)]
    for x0, end, note in ((48, 1.0, left_note), (322, 0.8, right_note)):
        X, Y = (lambda x, x0=x0: x0 + unit * x), (lambda y: base - 206 * y)
        body += [band(X(0), Y(eps), X(end), Y(0), GOLD, 0.22), line((X(0), Y(eps)), (X(end), Y(eps)), GOLD, 1.1),
                 line((X(0), Y(0)), (X(0), Y(1)), GREY, 1.1),
                 line((X(end), Y(0)), (X(end), Y(1)), GREY, 1.0, '3 4')]
        for n, color in colors.items():
            points = [(X(end * k / 160), Y((end * k / 160) ** n)) for k in range(161)]
            body.append(polyline(points, color, 2.4 if n == 11 else 1.7))
        body.append(line((X(0), Y(0)), (X(end) - (4 if end == 1 else 0), Y(0)), GOLD, 2.4))
        if end == 1:
            body += [ring((X(1), Y(0)), 3.6, GOLD, 1.8), dot((X(1), Y(1)), 4.0, GOLD)]
        body += [text(X(0), base + 17, '0', GREY, 11, 'middle'),
                 text(X(end), base + 17, num(f'{end:g}'), GREY, 11, 'middle'),
                 text(X(0) - 7, Y(eps) + 4, num('0.1'), GOLD, 11, 'end'),
                 text(X(0) - 7, Y(1) + 4, '1', GREY, 11, 'end'),
                 text(X(end / 2), base + 40, note, WHITE, 12.5, 'middle')]
        h = 0.142
        for n, color in colors.items():
            at = h ** (1 / n)
            if n == 1:
                body.append(text(X(0.5) - 10, Y(0.5), 'n = 1', color, 11, 'end', True))
            elif at < end:
                body.append(text(X(at) - 4.5, Y(h) + 1, str(n), color, 11, 'end', True))
            else:
                body.append(text(X(end) + 7, Y(end ** n) + 4, str(n), color, 11, 'start', True))
    write('series_powers_uniform', lang, body)


if __name__ == '__main__':
    checks()
    for language in ('en', 'sr'):
        two_orders(language)
        powers_uniform(language)
    print('intro_series: all numbers of the lesson checked, 2 figures written in 2 languages')
