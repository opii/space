#!/usr/bin/env python3
"""Figures of lesson `primes_logarithm_congruences` (primes, the logarithm and congruences).

  prime_staircase  the staircase π(x) up to 100 with the curves x/ln x and Li(x)
  prime_race       the race modulo 4: π(x; 4, 3) − π(x; 4, 1) up to 30000, which first goes
                      below zero at x = 26861

The script sieves the primes up to 10^8 and checks every number of the page: the table of π(10^k)
against x/ln x and Li(x), Chebyshev's θ and ψ, Mertens' sum, the n-th prime, the counts by residue
class, and the worked congruences.

Usage: python3 figures/primes.py <out_dir>
"""
import math
import re
import sys
from fractions import Fraction as Fr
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


def ring(p, r, color, width, dash=None):
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"{extra}/>')


def rect(x, y, w, h, color, opacity):
    return (f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="4" fill="{color}" '
            f'fill-opacity="{opacity}" stroke="{color}" stroke-opacity="0.55" stroke-width="1"/>')


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


def sieve(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(range(i * i, n + 1, i)))
    return s


def Li(x, n=200000):
    """∫_2^x dt/ln t by Simpson's rule in the variable u = ln t."""
    a, b = math.log(2), math.log(x)
    h = (b - a) / n
    f = lambda u: math.exp(u) / u
    return h / 3 * (f(a) + f(b) + 4 * sum(f(a + (2 * k - 1) * h) for k in range(1, n // 2 + 1))
                    + 2 * sum(f(a + 2 * k * h) for k in range(1, n // 2)))


N = 10 ** 8
S = sieve(N)
SMALL = [p for p in range(2, 10 ** 6 + 1) if S[p]]
PI = {k: S[:10 ** k + 1].count(1) for k in range(1, 9)}


def checks():
    assert [PI[k] for k in range(1, 9)] == [4, 25, 168, 1229, 9592, 78498, 664579, 5761455]
    print('k  pi(10^k)  x/ln x  Li(x)  pi/(x/ln x)  pi/Li')
    for k in range(1, 9):
        x = 10 ** k
        a, b = x / math.log(x), Li(x)
        print(k, PI[k], round(a), round(b), f'{PI[k] / a:.4f}', f'{PI[k] / b:.5f}')
    # Euclid's number
    assert 2 * 3 * 5 * 7 * 11 * 13 + 1 == 30031 == 59 * 509
    # density near a million
    c = sum(1 for p in range(10 ** 6, 10 ** 6 + 1001) if S[p])
    print('primes in [10^6, 10^6 + 1000]:', c, ' 1000/ln(10^6) =', round(1000 / math.log(10 ** 6), 2),
          ' ln(10^6) =', round(math.log(10 ** 6), 3))
    # the n-th prime
    for n in (100, 1000, 10000):
        print('p_n', n, SMALL[n - 1], round(n * math.log(n), 1), round(SMALL[n - 1] / (n * math.log(n)), 4))
    assert SMALL[999] == 7919
    # Chebyshev
    for x in (100, 1000, 10 ** 6):
        th = sum(math.log(p) for p in SMALL if p <= x)
        ps = 0.0
        for p in SMALL:
            if p > x:
                break
            q = p
            while q <= x:
                ps += math.log(p)
                q *= p
        print('theta, psi at', x, round(th, 2), round(ps, 2), round(th / x, 4), round(ps / x, 4))
    l = 1
    for k in range(1, 11):
        l = l * k // math.gcd(l, k)
    assert l == 2520 and close(math.log(2520), sum(math.log(p) * e for p, e in ((2, 3), (3, 2), (5, 1), (7, 1))))
    print('psi(10) = ln 2520 =', round(math.log(2520), 4), ' theta(10) = ln 210 =', round(math.log(210), 4))
    # Mertens
    for x in (100, 10 ** 4, 10 ** 6):
        s = sum(1 / p for p in SMALL if p <= x)
        print('sum 1/p up to', x, round(s, 4), ' ln ln x =', round(math.log(math.log(x)), 4),
              ' difference', round(s - math.log(math.log(x)), 4))
    # Mertens' product
    pr = 1.0
    for q in SMALL:
        pr *= 1 - 1 / q
    g = 0.5772156649015329
    assert f'{pr:.6f}' == '0.040638' and f'{math.exp(-g) / math.log(10 ** 6):.6f}' == '0.040640'
    assert f'{math.exp(-g):.4f}' == '0.5615' and f'{2 * math.exp(-g):.3f}' == '1.123'
    # congruences
    assert [pow(10, k, 7) for k in range(1, 7)] == [3, 2, 6, 4, 5, 1] and 10 ** 6 - 1 == 7 * 142857
    assert f'{1 / 7:.12f}' == '0.142857142857'
    assert pow(7, 100, 100) == 1 and pow(7, 4, 100) == 1 and pow(7, 40, 100) == 1
    assert 3 * 5 % 7 == 1 and 17 * 53 % 100 == 1
    assert 3 * 171 == 513 == 2 * 256 + 1 and 171 * 12 == 2052 == 8 * 256 + 4
    assert [x for x in range(105) if x % 3 == 2 and x % 5 == 3 and x % 7 == 2] == [23]
    assert [pow(3, k, 7) for k in range(1, 7)] == [3, 2, 6, 4, 5, 1]
    assert [pow(2, k, 7) for k in range(1, 7)] == [2, 4, 1, 2, 4, 1]
    assert pow(5, 4, 23) == 4 and pow(5, 3, 23) == 10 and pow(10, 4, 23) == 18 and pow(4, 3, 23) == 18
    assert pow(2, 10, 11) == 1 and pow(2, 340, 341) == 1 and 341 == 11 * 31
    phi = lambda n: sum(1 for a in range(1, n + 1) if math.gcd(a, n) == 1)
    assert (phi(10), phi(12), phi(7), phi(100), phi(4), phi(105)) == (4, 4, 6, 40, 2, 48)
    assert math.factorial(6) % 7 == 6 and math.factorial(5) % 6 == 0
    # residues
    for x in (100, 10 ** 4, 10 ** 6, 10 ** 8):
        print('mod 4 up to', x, {a: S[a:x + 1:4].count(1) for a in (1, 3)})
    for x in (100, 10 ** 6, 10 ** 8):
        print('mod 10 up to', x, {a: S[a:x + 1:10].count(1) for a in (1, 3, 7, 9)})
    assert S[1:101:4].count(1) == 11 and S[3:101:4].count(1) == 13
    d, first = 0, None
    for p in SMALL:
        if p % 4 == 3:
            d += 1
        elif p % 4 == 1:
            d -= 1
        if d < 0:
            first = p
            break
    assert first == 26861
    assert S[26863] and 26863 % 4 == 3 and not any(S[26862:26863])
    print('first x with pi(x;4,1) > pi(x;4,3):', first)
    print('all checks passed')


def polyline(points, color, width, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    o = f' stroke-opacity="{opacity}"' if opacity else ''
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def num(x, lang, digits=1):
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s


X0, X1, Y0, Y1 = 56, 500, 276, 62


def fig_staircase(lang):
    T = {'en': 'The primes up to 100 and the two curves', 'sr': 'Прости бројеви до 100 и две криве'}[lang]
    sx = lambda x: X0 + (X1 - X0) * x / 100
    sy = lambda y: Y0 + (Y1 - Y0) * y / 30
    b = [text(270, 32, T, WHITE, 15, 'middle', True)]
    b.append(line((X0, Y0), (X1 + 8, Y0), GREY, 1.2))
    b.append(line((X0, Y0), (X0, Y1 - 8), GREY, 1.2))
    for x in range(20, 101, 20):
        b.append(line((sx(x), Y0), (sx(x), Y0 + 4), GREY, 1))
        b.append(text(sx(x), Y0 + 18, str(x), GREY, 11, 'middle'))
    for y in range(5, 31, 5):
        b.append(line((X0 - 4, sy(y)), (X0, sy(y)), GREY, 1))
        b.append(line((X0, sy(y)), (X1, sy(y)), GREY, 0.5, '2 5', 0.5))
        b.append(text(X0 - 8, sy(y) + 4, str(y), GREY, 11, 'end'))
    b.append(text(X1 + 14, Y0 + 4, 'x', GREY, 12))
    xs = [2 + 98 * k / 300 for k in range(301)]
    b.append(polyline([(sx(x), sy(x / math.log(x))) for x in xs if x >= 4], PINK, 2))
    b.append(polyline([(sx(x), sy(Li(x, 400) if x > 2 else 0)) for x in xs], GOLD, 2))
    pts, c = [(sx(0), sy(0))], 0
    for p in [q for q in SMALL if q <= 100]:
        pts += [(sx(p), sy(c)), (sx(p), sy(c + 1))]
        c += 1
    pts.append((sx(100), sy(c)))
    assert c == 25
    b.append(polyline(pts, BLUE, 2.2))
    b.append(text(sx(100) + 5, sy(Li(100)) + 4, num(Li(100), lang), GOLD, 11))
    b.append(text(sx(100) + 5, sy(25) + 4, '25', BLUE, 11))
    b.append(text(sx(100) + 5, sy(100 / math.log(100)) + 4, num(100 / math.log(100), lang), PINK, 11))
    b.append(text(sx(60), sy(Li(60)) - 12, 'Li(x)', GOLD, 13, 'end', True))
    b.append(text(sx(37), sy(11) - 22, 'π(x)', BLUE, 13, 'end', True))
    b.append(text(sx(70), sy(70 / math.log(70)) + 22, 'x / ln x', PINK, 13, 'start', True))
    return b


def fig_race(lang):
    T = {'en': 'The race modulo 4: π(x; 4, 3) − π(x; 4, 1)', 'sr': 'Трка по модулу 4: π(x; 4, 3) − π(x; 4, 1)'}[lang]
    L = {'en': 'x = 26861: class 1 leads for the first time', 'sr': 'x = 26861: класа 1 први пут води'}[lang]
    M = 30000
    pts, d, lo, hi, cross = [(0, 0)], 0, 0, 0, None
    for p in SMALL:
        if p > M:
            break
        if p % 4 == 3:
            d += 1
        elif p % 4 == 1:
            d -= 1
        else:
            continue
        pts += [(p, pts[-1][1]), (p, d)]
        lo, hi = min(lo, d), max(hi, d)
        if d < 0 and cross is None:
            cross = p
    pts.append((M, d))
    assert cross == 26861 and lo == -1
    top = 5 * (hi // 5 + 1) + 10
    sx = lambda x: X0 + (X1 - X0) * x / M
    sy = lambda y: 250 + (Y1 - 250) * y / top
    b = [text(270, 32, T, WHITE, 15, 'middle', True)]
    b.append(line((X0, sy(0)), (X1 + 8, sy(0)), GREY, 1.2))
    b.append(line((X0, sy(-2.5)), (X0, Y1 - 8), GREY, 1.2))
    for x in range(5000, M + 1, 5000):
        b.append(line((sx(x), sy(0)), (sx(x), sy(0) + 4), GREY, 1))
        b.append(text(sx(x), 280, str(x), GREY, 11, 'middle'))
    for y in range(10, top - 4, 10):
        b.append(line((X0, sy(y)), (X1, sy(y)), GREY, 0.5, '2 5', 0.5))
        b.append(text(X0 - 8, sy(y) + 4, str(y), GREY, 11, 'end'))
    b.append(text(X0 - 8, sy(0) + 4, '0', GREY, 11, 'end'))
    b.append(text(X1 + 14, sy(0) + 4, 'x', GREY, 12))
    # one pixel column per bin: the first value, the lowest, the highest and the last one in it
    bins, nb = {}, 444
    for x, y in pts:
        bins.setdefault(min(nb - 1, x * nb // M), []).append(y)
    env = []
    for k in sorted(bins):
        v = bins[k]
        for y in (v[0], min(v), max(v), v[-1]):
            q = (round(sx((k + 0.5) * M / nb), 1), round(sy(y), 1))
            if not env or env[-1] != q:
                env.append(q)
    d = 'M ' + ' L '.join(f'{x:g} {y:g}' for x, y in env)
    b.append(f'  <path d="{d}" fill="none" stroke="{BLUE}" stroke-width="1.3" stroke-linejoin="round"/>')
    b.append(ring((sx(cross), sy(-1)), 6, PINK, 2))
    b.append(line((sx(cross), sy(-1) - 8), (sx(cross), sy(top - 6)), PINK, 1, '3 3'))
    b.append(text(sx(cross) + 30, sy(top - 6) - 6, L, PINK, 12, 'end', True))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('prime_staircase', lang, fig_staircase(lang))
        write('prime_race', lang, fig_race(lang))


if __name__ == '__main__':
    main()
