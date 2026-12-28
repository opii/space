#!/usr/bin/env python3
"""Figures of lesson `logarithm_inverse_exponential` (the logarithm: undoing the exponential).

  area_hyperbola  the area under 1/t: the strip over [3, 6] has the area of the strip over [1, 2],
                     so ln 6 = ln 3 + ln 2 (areas by Simpson's rule, compared with math.log)
  log_sheets      a closed curve that winds twice around 0 and its lift w = log z, which climbs
                     by 4πi through two strips of the height 2π

The script also checks every number of the page: the areas, the harmonic sum, the values of the
complex logarithm, the winding integral, residues with windings, the argument principle, the
logarithm of a rotation.

Usage: python3 figures/logarithm.py <out_dir>
"""
import cmath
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


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if k % 2 else 2) * f(a + k * h) for k in range(1, n)))


def curve(theta):
    """The closed curve of the second figure: two turns around 0."""
    return (1.15 + 0.35 * math.cos(theta / 2)) * cmath.exp(1j * theta)


def dcurve(theta):
    return (-0.175 * math.sin(theta / 2) + 1j * (1.15 + 0.35 * math.cos(theta / 2))) * cmath.exp(1j * theta)


def contour(f, path, dpath, a, b, n=20000):
    re_ = simpson(lambda t: (f(path(t)) * dpath(t)).real, a, b, n)
    im_ = simpson(lambda t: (f(path(t)) * dpath(t)).imag, a, b, n)
    return complex(re_, im_)


def checks():
    inv = lambda t: 1 / t
    # the area under 1/t
    assert close(simpson(inv, 1, 2), math.log(2)) and close(simpson(inv, 3, 6), math.log(2))
    assert close(simpson(inv, 1, 6), math.log(2) + math.log(3))
    assert f'{math.log(2):.4f} {math.log(3):.4f} {math.log(6):.4f}' == '0.6931 1.0986 1.7918'
    assert close(simpson(inv, 1, math.e), 1) and f'{math.e:.3f}' == '2.718'
    # the harmonic sum
    H10 = sum(Fr(1, k) for k in range(1, 11))
    assert H10 == Fr(7381, 2520) and f'{float(H10):.4f}' == '2.9290'
    assert f'{math.log(10):.4f}' == '2.3026' and f'{math.log(11):.4f}' == '2.3979'
    assert f'{float(H10) - math.log(10):.4f}' == '0.6264'
    assert f'{float(H10) - math.log(10) - 0.05:.4f}' == '0.5764'
    gamma = 0.5772156649
    H = sum(1 / k for k in range(1, 10 ** 6 + 1))
    assert abs(H - math.log(10 ** 6) - gamma) < 1e-6
    n100 = math.exp(100 - gamma)
    assert f'{n100:.1e}' == '1.5e+43'
    assert f'{(2 ** 0.01 - 1) / 0.01:.4f}' == '0.6956'
    # compound interest
    assert f'{(1 + 1 / 12) ** 12:.3f}' == '2.613' and f'{(1 + 1 / 365) ** 365:.4f}' == '2.7146'
    assert f'{math.e:.4f}' == '2.7183'
    # scales
    assert f'{math.log2(6 * 4 ** 30):.1f}' == '62.6' and f'{6 * 4 ** 30:.1e}' == '6.9e+18'
    assert f'{math.log(2):.4f} {math.log(10):.4f}' == '0.6931 2.3026'
    assert f'{math.log(math.tan(math.radians(75))):.3f}' == '1.317'
    # the exercises
    assert f'{math.log(5):.4f} {math.log(25):.4f}' == '1.6094 3.2189' and f'{math.log(2) / 0.07:.1f}' == '9.9'
    assert f'{0.5 * math.log(2):.4f} {math.pi / 4:.4f}' == '0.3466 0.7854'
    assert f'{math.log(4) / math.log(3):.4f}' == '1.2619'
    assert f'{10 * math.log10(2):.2f}' == '3.01'
    # the complex logarithm
    assert close(abs(cmath.log(-1) - 1j * math.pi), 0)
    assert close(abs(cmath.log(1j) - 1j * math.pi / 2), 0)
    assert f'{math.exp(-math.pi / 2):.4f}' == '0.2079'
    assert close(abs(1j ** 1j - math.exp(-math.pi / 2)), 0)
    assert f'{math.exp(2 * math.pi * 0.1):.3f}' == '1.874'
    # the winding of the curve of the figure
    w = contour(lambda z: 1 / z, curve, dcurve, 0, 4 * math.pi)
    assert abs(w - 4j * math.pi) < 1e-8
    assert close(abs(curve(0) - curve(4 * math.pi)), 0)
    # residues with windings: f = 3/(z - 1) + 5/(z + 1) around a figure eight,
    # once anticlockwise around 1 and once clockwise around -1
    f = lambda z: 3 / (z - 1) + 5 / (z + 1)
    right = contour(f, lambda t: 1 + 0.5 * cmath.exp(1j * t), lambda t: 0.5j * cmath.exp(1j * t), 0, 2 * math.pi)
    left = contour(f, lambda t: -1 + 0.5 * cmath.exp(-1j * t), lambda t: -0.5j * cmath.exp(-1j * t), 0, 2 * math.pi)
    assert abs(right + left - (-4j * math.pi)) < 1e-8
    # the argument principle for z^3/(z - 2) on the circles of the radii 1 and 3
    g = lambda z: 3 / z - 1 / (z - 2)
    for R, n in ((1, 3), (3, 2)):
        v = contour(g, lambda t: R * cmath.exp(1j * t), lambda t: 1j * R * cmath.exp(1j * t), 0, 2 * math.pi)
        assert abs(v / (2j * math.pi) - n) < 1e-8
    # the logarithm of a rotation: (θ / 2 sin θ)(R − Rᵀ) = θ J, at θ = π/2 and θ = 1
    for th in (math.pi / 2, 1.0):
        c, s = math.cos(th), math.sin(th)
        assert close(th / (2 * s) * (-s - s), -th) and close(th / (2 * s) * (s + s), th)
    # diag(−1, −2): a real logarithm would need eigenvalues iπ(2k+1) and ln 2 + iπ(2m+1),
    # which are not complex conjugates of each other
    assert not close(0.0, math.log(2))
    print('checks: areas, harmonic sum, complex logarithm, winding, residues, argument principle, rotation')


def poly(points, color, opacity, stroke=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    s = f' stroke="{stroke}" stroke-width="1.2" stroke-dasharray="4 3"' if stroke else ''
    return f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}"{s}/>'


def polyline(points, color, width, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    o = f' stroke-opacity="{opacity}"' if opacity else ''
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def num(x, lang, digits=3):
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s


def fig_area(lang):
    T = {'en': {'title': 'equal ratios, equal areas', 'same': 'the same area', 'sum': 'together'},
         'sr': {'title': 'једнаки односи, једнаке површине', 'same': 'иста површина', 'sum': 'заједно'}}[lang]
    X = lambda t: 46 + 72 * t
    Y = lambda y: 282 - 150 * y
    b = [text(270, 30, T['title'], WHITE, 13, 'middle', True)]

    def strip(a, c, color, opacity, stroke=None):
        pts = [(X(a), Y(0))] + [(X(a + (c - a) * k / 60), Y(1 / (a + (c - a) * k / 60))) for k in range(61)]
        pts.append((X(c), Y(0)))
        return poly(pts, color, opacity, stroke)
    b.append(strip(1, 3, PURPLE, 0.30))
    b.append(strip(3, 6, BLUE, 0.30))
    b.append(strip(1, 2, PINK, 0.0, PINK))
    b.append(line((X(0), Y(0)), (X(6.6), Y(0)), GREY, 1))
    b.append(line((X(0), Y(0)), (X(0), Y(1.5)), GREY, 1))
    b.append(polyline([(X(0.68 + 5.9 * k / 200), Y(1 / (0.68 + 5.9 * k / 200))) for k in range(201)], GOLD, 2))
    for t in (1, 2, 3, 6):
        b.append(line((X(t), Y(0)), (X(t), Y(0) + 4), GREY, 1))
        b.append(text(X(t), Y(0) + 17, str(t), GREY, 11, 'middle'))
    b.append(text(X(6.6) + 4, Y(0) + 4, 't', GREY, 11))
    b.append(text(X(1.02), Y(1.27), '1/t', GOLD, 12))
    b.append(text(X(1.5), Y(0.40), 'ln 2', PINK, 12, 'middle', True))
    b.append(text(X(2.0), Y(0.08), 'ln 3 = ' + num(math.log(3), lang), PURPLE, 11, 'middle'))
    b.append(text(X(4.5), Y(0.08), 'ln 2 = ' + num(math.log(2), lang), BLUE, 11, 'middle'))
    b.append(text(X(4.5), Y(0.42), T['same'], BLUE, 11, 'middle'))
    b.append(line((X(1.78), Y(0.43)), (X(3.7), Y(0.44)), PINK, 0.9, '3 3'))
    b.append(text(X(4.3), Y(0.95), T['sum'] + ':  ln 6 = ln 3 + ln 2 = ' + num(math.log(6), lang), WHITE, 12, 'middle'))
    return b


def fig_sheets(lang):
    T = {'en': {'left': 'a curve twice around 0', 'right': 'its logarithm climbs two strips',
                'start': 'start = end', 's': 'start', 'e': 'end'},
         'sr': {'left': 'крива двапут око 0', 'right': 'њен логаритам се пење за две траке',
                'start': 'почетак = крај', 's': 'почетак', 'e': 'крај'}}[lang]
    b = [text(140, 30, T['left'], WHITE, 13, 'middle', True), text(400, 30, T['right'], WHITE, 13, 'middle', True)]
    cx, cy, sc = 140, 170, 62
    Z = lambda z: (cx + sc * z.real, cy - sc * z.imag)
    b.append(line((cx - 118, cy), (cx + 118, cy), GREY, 0.8, opacity=0.7))
    b.append(line((cx, cy - 112), (cx, cy + 112), GREY, 0.8, opacity=0.7))
    N = 240
    first = [Z(curve(2 * math.pi * k / N)) for k in range(N + 1)]
    second = [Z(curve(2 * math.pi + 2 * math.pi * k / N)) for k in range(N + 1)]
    b.append(polyline(first, PINK, 2))
    b.append(polyline(second, BLUE, 2))
    b.append(dot((cx, cy), 3, GOLD))
    b.append(text(cx - 9, cy + 15, '0', GOLD, 12, 'middle'))
    b.append(dot(Z(curve(0)), 3.2, WHITE))
    b.append(text(Z(curve(0))[0] + 2, Z(curve(0))[1] + 18, T['start'], WHITE, 10, 'middle'))
    b.append(text(cx + 100, cy - 96, 'z', GREY, 13))
    # the plane of w = log z
    ox, oy, sx, sy = 400, 268, 150, 16.5
    W = lambda th: (ox + sx * math.log(abs(curve(th))), oy - sy * th)
    for k, lab in ((0, '0'), (1, '2π'), (2, '4π')):
        y = oy - sy * 2 * math.pi * k
        b.append(line((ox - 110, y), (ox + 110, y), GREY, 0.9, '4 4'))
        b.append(text(ox - 116, y + 4, lab, GREY, 11, 'end'))
    b.append(line((ox, oy + 8), (ox, oy - sy * 4 * math.pi - 10), GREY, 0.8, opacity=0.7))
    b.append(polyline([W(2 * math.pi * k / N) for k in range(N + 1)], PINK, 2))
    b.append(polyline([W(2 * math.pi + 2 * math.pi * k / N) for k in range(N + 1)], BLUE, 2))
    b.append(dot(W(0), 3.2, WHITE))
    b.append(dot(W(4 * math.pi), 3.2, WHITE))
    b.append(text(W(0)[0] + 8, W(0)[1] + 14, T['s'], WHITE, 10))
    b.append(text(W(4 * math.pi)[0] + 8, W(4 * math.pi)[1] - 6, T['e'], WHITE, 10))
    b.append(text(ox - 60, oy - sy * math.pi + 4, 'w = log z', GREY, 12, 'middle'))
    b.append(text(ox - 60, oy - sy * 3 * math.pi + 4, '4πi = 2πi · 2', GOLD, 12, 'middle', True))
    b.append(text(270, 306, 'z = e^{w}', GREY, 12, 'middle'))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('area_hyperbola', lang, fig_area(lang))
        write('log_sheets', lang, fig_sheets(lang))
    print('all checks passed')


if __name__ == '__main__':
    main()
