#!/usr/bin/env python3
"""Figures of lesson `string_theory_dimensions` (string theory and dimensions).

  tduality          the part of the squared mass that depends on the radius of a circle,
                       n²/ρ² + w²ρ² with ρ = R/√α′, against ln ρ: the picture is symmetric
  dimension_ladder  the dimensions 2, 4, 10, 11, 12, 26 as bars

The script also checks the numbers of the page: the regulated sum of 1 + 2 + 3 + …, the zero-point
energies and the critical dimensions, the states of the first level, the masses on a circle, the
Euler characteristics of the quartic and of the quintic, the Planck length.

Usage: python3 figures/strings.py <out_dir>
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


def checks():
    # the regulated sum: sum n e^{-eps n} = 1/eps^2 - 1/12 + eps^2/240 - ...
    for eps in (0.5, 0.1, 0.01):
        direct = sum(n * math.exp(-eps * n) for n in range(1, int(60 / eps)))
        closed_form = math.exp(-eps) / (1 - math.exp(-eps)) ** 2
        assert close(direct, closed_form, 1e-6 * closed_form)
        assert close(closed_form, 1 / (4 * math.sinh(eps / 2) ** 2), 1e-9 * closed_form)
        print('eps', eps, 'sum - 1/eps^2 =', round(closed_form - 1 / eps ** 2, 6),
              ' -1/12 + eps^2/240 =', round(-1 / 12 + eps ** 2 / 240, 6))
    assert close(math.exp(-0.1) / (1 - math.exp(-0.1)) ** 2 - 100, -0.08329, 1e-5)
    # zero-point energies and dimensions
    assert Fr(26 - 2, 2) * Fr(-1, 12) == -1
    assert (1 - 2) * Fr(-1, 12) / 2 == Fr(1, 24)
    assert (10 - 2) * (Fr(1, 2) * Fr(-1, 12) - Fr(1, 2) * Fr(1, 24)) == Fr(-1, 2)
    assert 26 - 26 == 0 and Fr(10) + Fr(10, 2) - 26 + 11 == 0
    # states of the first level
    assert 24 ** 2 == 576 == 299 + 276 + 1 and 24 * 25 // 2 - 1 == 299 and 24 * 23 // 2 == 276
    assert 8 ** 2 == 64 == 35 + 28 + 1 and 8 * 9 // 2 - 1 == 35 and 8 * 7 // 2 == 28
    assert (4 - 2) * (4 - 1) // 2 - 1 == 2
    assert 24 + 24 * 25 // 2 == 324 == 25 * 26 // 2 - 1
    # a circle
    m = lambda n, w, rho, N=1, Nb=1: n ** 2 / rho ** 2 + w ** 2 * rho ** 2 + 2 * (N + Nb - 2)
    assert close(m(1, 0, 2), 0.25) and close(m(0, 1, 2), 4) and close(m(1, 0, 0.5), 4) and close(m(0, 1, 0.5), 0.25)
    assert close(m(1, 1, 1, 1, 0), 0) and close(m(1, 1, 1), 2)
    for rho in (0.3, 0.7, 1.9):
        for n, w in ((1, 0), (2, 1), (3, -2)):
            assert close(m(n, w, rho), m(w, n, 1 / rho))
            assert m(n, w, rho) - 2 * n * w >= -1e-12
    # Chern classes: the quartic in CP^3 and the quintic in CP^4
    def chern(n, d, top):
        """coefficients of (1+h)^(n+1)/(1+d h) up to h^top"""
        num = [math.comb(n + 1, k) for k in range(top + 1)]
        inv = [(-d) ** k for k in range(top + 1)]
        return [sum(num[i] * inv[k - i] for i in range(k + 1)) for k in range(top + 1)]
    assert chern(3, 4, 2) == [1, 0, 6] and 6 * 4 == 24
    assert chern(4, 5, 3) == [1, 0, 10, -40] and -40 * 5 == -200 == 2 * (1 - 101)
    # the Planck length
    hbar, G, c = 1.054571817e-34, 6.67430e-11, 299792458.0
    lp = math.sqrt(hbar * G / c ** 3)
    print('Planck length', lp)
    assert close(lp, 1.616e-35, 1e-38)
    # a violin string: f1 = (1/2L) sqrt(T/mu)
    L, f1 = 0.325, 440.0
    print('speed of the wave on an A string of 0.325 m:', 2 * L * f1, 'm/s; overtones', [n * f1 for n in (2, 3)])
    cf = math.exp(-0.5) / (1 - math.exp(-0.5)) ** 2
    print('eps = 0.5: closed form', round(cf, 5), ' minus 4:', round(cf - 4, 5), ' -1/12 + 1/960 =', round(-1 / 12 + 0.25 / 240, 5))
    print('T-dual example (2,1) at rho = 3:', 4 / 9 + 9, ' (1,2) at 1/3:', 1 * 9 + 4 / 9)
    print('ratio proton radius / Planck length', 0.84e-15 / lp)
    mp = math.sqrt(hbar * c / G)
    assert close(mp, 2.18e-8, 1e-10) and close(mp / 23.4, 9.3e-10, 1e-11) and 5.5e17 < mp / 23.4 / 1.6726e-27 < 5.7e17
    print('all checks passed')


def polyline(points, color, width, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in points)
    o = f' stroke-opacity="{opacity}"' if opacity else ''
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def fig_tduality(lang):
    T = {'en': 'Momentum n and winding w on a circle', 'sr': 'Импулс n и намотаји w на кругу'}[lang]
    A = {'en': 'small circle', 'sr': 'мали круг'}[lang]
    B = {'en': 'large circle', 'sr': 'велики круг'}[lang]
    X0, X1, Y0, Y1, U, TOP = 60, 500, 268, 58, 1.7, 8.0
    sx = lambda u: X0 + (X1 - X0) * (u + U) / (2 * U)
    sy = lambda y: Y0 + (Y1 - Y0) * y / TOP
    b = [text(270, 32, T, WHITE, 15, 'middle', True)]
    b.append(line((X0, Y0), (X1, Y0), GREY, 1.2))
    b.append(line((X0, Y0), (X0, Y1 - 6), GREY, 1.2))
    for y in (2, 4, 6, 8):
        b.append(line((X0, sy(y)), (X1, sy(y)), GREY, 0.5, '2 5', 0.5))
        b.append(text(X0 - 8, sy(y) + 4, str(y), GREY, 11, 'end'))
    for u, lab in ((-math.log(4), '¼'), (-math.log(2), '½'), (0, '1'), (math.log(2), '2'), (math.log(4), '4')):
        b.append(line((sx(u), Y0), (sx(u), Y0 + 4), GREY, 1))
        b.append(text(sx(u), Y0 + 18, lab, GREY, 11, 'middle'))
    b.append(text(270, 308, 'R / √α′', GREY, 12, 'middle'))
    b.append(text(X0 + 4, Y0 + 34, A, GREY, 11))
    b.append(text(X1 - 4, Y0 + 34, B, GREY, 11, 'end'))
    b.append(line((sx(0), Y0), (sx(0), Y1), WHITE, 1, '4 4', 0.6))
    us = [-U + 2 * U * k / 240 for k in range(241)]
    for (n, w), col, wd in (((2, 0), GREY, 1.3), ((0, 2), GREY, 1.3), ((1, 1), GOLD, 2), ((1, 0), BLUE, 2.2), ((0, 1), PINK, 2.2)):
        pts = [(sx(u), sy(n * n * math.exp(-2 * u) + w * w * math.exp(2 * u))) for u in us]
        pts = [p for p in pts if p[1] >= Y1 - 2]
        b.append(polyline(pts, col, wd))
    b.append(text(sx(1.25), sy(1 * math.exp(-2.5)) - 14, '(n, w) = (1, 0)', BLUE, 12, 'middle', True))
    b.append(text(sx(-1.25), sy(1 * math.exp(-2.5)) - 14, '(0, 1)', PINK, 12, 'middle', True))
    b.append(text(sx(0), sy(2) - 8, '(1, 1)', GOLD, 12, 'middle', True))
    b.append(text(sx(0.52), sy(6.2), '(2, 0)', GREY, 11))
    b.append(text(sx(-0.52), sy(6.2), '(0, 2)', GREY, 11, 'end'))
    b.append(dot((sx(0), sy(2)), 3.5, GOLD))
    b.append(dot((sx(0), sy(1)), 3.5, WHITE))
    return b


def fig_ladder(lang):
    T = {'en': 'The dimensions that appear', 'sr': 'Димензије које се појављују'}[lang]
    rows = [(2, {'en': 'world sheet of a string', 'sr': 'светска површ струне'}, GREY),
            (4, {'en': 'the space-time we see', 'sr': 'простор-време које видимо'}, WHITE),
            (10, {'en': 'superstrings', 'sr': 'суперструне'}, BLUE),
            (11, {'en': 'M-theory', 'sr': 'М-теорија'}, PURPLE),
            (12, {'en': 'F-theory', 'sr': 'F-теорија'}, PINK),
            (26, {'en': 'bosonic string', 'sr': 'бозонска струна'}, GOLD)]
    b = [text(270, 32, T, WHITE, 15, 'middle', True)]
    x0, unit = 200, 11.0
    for k, (d, name, col) in enumerate(rows):
        y = 62 + 40 * k
        b.append(text(x0 - 12, y + 16, name[lang], col, 12.5, 'end'))
        b.append(rect(x0, y, unit * d, 22, col, 0.28))
        b.append(text(x0 + unit * d + 8, y + 16, str(d), col, 14, 'start', True))
    for d in (2, 4, 10, 26):
        b.append(line((x0 + unit * d, 56), (x0 + unit * d, 290), GREY, 0.5, '2 5', 0.5))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('tduality', lang, fig_tduality(lang))
        write('dimension_ladder', lang, fig_ladder(lang))


if __name__ == '__main__':
    main()
