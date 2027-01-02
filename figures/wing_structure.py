#!/usr/bin/env python3
"""Figures of lesson `wing_span_spar_torsion_box` (the whole wing).

  wing_loading  two loadings of the span with the same lift, the ellipse and one with a third harmonic,
                and the downwash each of them makes: constant for the ellipse
  wing_spar     shear force and bending moment along the half span for the elliptic and the uniform load,
                and the torsion box with its shear flow

The script also checks every number of the page.

Usage: python3 figures/wing_structure.py <out_dir>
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
W, H = 540, 320
LABELS = []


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
    LABELS.append((x, y, s, size, anchor))
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def poly(pts, fill, stroke, width, fop=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts) + ' Z'
    o = f' fill-opacity="{fop}"' if fop else ''
    return f'  <path d="{d}" fill="{fill}"{o} stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"/>'


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(b))


def check_labels(name):
    for x, y, s, size, anchor in LABELS:
        plain = re.sub(r'[\^_]\{([^}]*)\}', r'\1', s)
        w = 0.6 * size * len(plain)
        x0 = x - (w if anchor == 'end' else w / 2 if anchor == 'middle' else 0)
        assert 2 <= x0 and x0 + w <= W - 2 and size <= y <= H - 3, (name, s, x0, x0 + w, y)
    LABELS.clear()


def path(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
    return f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round"{extra}/>'


def arrow(p, q, color, width):
    ang = math.atan2(q[1] - p[1], q[0] - p[0])
    a1 = (q[0] - 7 * math.cos(ang - 0.45), q[1] - 7 * math.sin(ang - 0.45))
    a2 = (q[0] - 7 * math.cos(ang + 0.45), q[1] - 7 * math.sin(ang + 0.45))
    return [line(p, q, color, width), line(q, a1, color, width), line(q, a2, color, width)]



RHO, G0 = 1.225, 9.80665


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if k % 2 else 2) * f(a + k * h) for k in range(1, n)))


def shear_ell(u):
    """V/P for the elliptic load at y = u s."""
    return 2 / math.pi * (math.acos(u) - u * math.sqrt(1 - u * u))


def moment_ell(u):
    """M/(P s) for the elliptic load."""
    return 2 / math.pi * (math.sqrt(1 - u * u) - u * math.acos(u) - (1 - u * u) ** 1.5 / 3)


def checks():
    pi = math.pi
    # orthogonality of the sines and the sums of the lifting line
    for n in range(1, 5):
        for m in range(1, 5):
            v = simpson(lambda t: math.sin(n * t) * math.sin(m * t), 0, pi)
            assert abs(v - (pi / 2 if n == m else 0)) < 1e-9
    # Glauert's integrals by the recurrence, against pi sin(n t0)/sin(t0)
    t0 = 1.1
    J = [0.0, pi]
    for n in range(1, 6):
        J.append(2 * math.cos(t0) * J[n] - J[n - 1])
    for n in range(7):
        assert abs(J[n] - pi * math.sin(n * t0) / math.sin(t0)) < 1e-9
    # a principal value computed directly (a symmetric gap about the pole)
    def pv(n, e=1e-3):
        f = lambda t: math.cos(n * t) / (math.cos(t) - math.cos(t0))
        return simpson(f, 0, t0 - e, 40000) + simpson(f, t0 + e, pi, 40000)
    assert abs(pv(0)) < 5e-3 and abs(pv(1) - pi) < 5e-3 and abs(pv(3) - J[3]) < 5e-3
    # the elliptic wing
    assert abs(2 * pi * 8 / 10 - 5.0265) < 5e-5 and abs(2 * pi * 25 / 27 - 5.8178) < 5e-5
    assert abs(0.25 / (8 * pi) - 0.009947) < 5e-7 and abs(0.25 / (25 * pi) - 0.003183) < 5e-7
    assert close(25 / 8, 3.125)
    # the aeroplane of the examples
    m, b, c, U = 1200.0, 12.0, 1.5, 50.0
    S = b * c
    lam = b * b / S
    assert S == 18 and lam == 8
    q = 0.5 * RHO * U * U
    L = m * G0
    CL = L / (q * S)
    assert abs(q - 1531.25) < 1e-9 and abs(L - 11768.0) < 0.05 and abs(CL - 0.4270) < 5e-5
    CDi = CL ** 2 / (pi * lam)
    Di = L ** 2 / (q * pi * b * b)
    assert close(q * S * CDi, Di) and abs(CDi - 0.00725) < 5e-6 and abs(Di - 199.9) < 0.05
    assert abs(Di * U - 9996) < 1 and abs(L / Di - 58.9) < 0.05
    assert abs(Di * 144 / 324 - 88.9) < 0.05                       # span 18 m
    assert abs(L ** 2 / (0.5 * RHO * 625 * pi * 144) - 799.7) < 0.05  # 25 m/s
    eps = CL / (pi * lam)
    assert abs(math.degrees(eps) - 0.973) < 5e-4 and abs(eps * U - 0.849) < 5e-4
    assert close(RHO * U * (pi * b * b / 4) * 2 * eps * U, L)       # the tube of air
    # a third harmonic
    assert close(3 * 0.1 ** 2, 0.03)
    assert close(1 + 3 * 0.1 * math.sin(3 * pi / 2) / math.sin(pi / 2), 0.7)
    assert close(1 + 9 * 0.1, 1.9)                                  # the limit at the tips
    # the spar
    n_load, s = 3.8, 6.0
    P = n_load * m * G0 / 2
    assert abs(P - 22359.2) < 0.05
    ybar = 4 * s / (3 * pi)
    assert abs(ybar - 2.5465) < 5e-5 and abs(4 / (3 * pi) - 0.4244) < 5e-5
    M0 = P * ybar
    assert abs(M0 - 56937) < 1
    assert abs(simpson(lambda y: y * 4 * P / (pi * s) * math.sqrt(max(0.0, 1 - (y / s) ** 2)), 0, s, 20000) - M0) < 5
    assert close(moment_ell(0.0), 4 / (3 * pi)) and close(shear_ell(0.0), 1.0)
    for u in (0.2, 0.5, 0.8):
        d = (moment_ell(u + 1e-6) - moment_ell(u - 1e-6)) / 2e-6
        assert abs(d + shear_ell(u)) < 1e-6
    assert abs(P * s / 2 - 67078) < 1 and abs(1 - M0 / (P * s / 2) - 0.151) < 5e-4
    h, sigma, E = 0.18, 300e6, 70e9
    A = M0 / (sigma * h)
    assert abs(A * 1e4 - 10.54) < 0.005
    I = 2 * A * (h / 2) ** 2
    assert abs(I * 1e5 - 1.708) < 5e-4
    kappa = M0 / (E * I)
    assert close(kappa, sigma / (E * h / 2)) and close(1 / kappa, 21.0)
    assert abs(sigma / E * 100 - 0.4286) < 5e-5
    qu = P / s
    assert abs(qu - 3726.5) < 0.05 and abs(qu * s ** 4 / (8 * E * I) - 0.505) < 5e-4
    # the torsion box
    a, t, Gs, T = 0.6, 0.0015, 26e9, 5000.0
    Ab, Pb = a * h, 2 * (a + h)
    assert close(Ab, 0.108) and close(Pb, 1.56)
    qs = T / (2 * Ab)
    assert abs(qs - 23148) < 0.5 and abs(qs / t / 1e6 - 15.43) < 5e-3
    Jc = 4 * Ab ** 2 * t / Pb
    Jo = Pb * t ** 3 / 3
    tw = T / (Gs * Jc)
    assert abs(Jc * 1e5 - 4.486) < 5e-4 and abs(Jo * 1e9 - 1.755) < 5e-4
    assert abs(tw - 0.004287) < 5e-7 and abs(math.degrees(tw) - 0.2456) < 5e-5
    assert abs(math.degrees(tw) * 6 - 1.47) < 5e-3
    assert abs(Jc / Jo - 25562) < 1
    assert close(3 * 50 ** 2, 7500) and abs(pi ** 2 / 16 - 0.6169) < 5e-5
    assert abs(22359.2 * 0.225 - 5031) < 1
    # exercises
    assert abs(0.8 ** 2 / (pi * 6) - 0.03395) < 5e-6
    assert close(1 + 2 * 0.2 ** 2 + 3 * 0.1 ** 2, 1.11)
    assert abs(2 * pi * 6 / 8 - 4.712) < 5e-4
    assert abs(4 * 4 / (3 * pi) - 1.698) < 5e-4 and abs(8000 * 4 * 4 / (3 * pi) - 13581) < 1
    assert abs(13581 / (250e6 * 0.15) * 1e4 - 3.62) < 5e-3
    assert close(3 * 20 ** 2, 1200)
    assert close(4 * (0.4 * 0.1) ** 2 * 0.002 / 1.0, 1.28e-5)
    return dict()


def fig_loading(lang):
    L = {'en': dict(title='Two loadings of the span with the same lift',
                    load='circulation Γ(y)', wash='downwash w(y)',
                    ell='ellipse: one sine', other='with a third sine: 3 % more drag',
                    const='constant', tip='strong at the tips',
                    note='The lift reads only the first coefficient; the drag pays for every one.'),
         'sr': dict(title='Две расподеле по размаху са истим узгоном',
                    load='циркулација Γ(y)', wash='силазна брзина w(y)',
                    ell='елипса: један синус', other='са трећим синусом: 3 % више отпора',
                    const='стална', tip='јака на врховима',
                    note='Узгон чита само први коефицијент; отпор плаћа сваки.')}[lang]
    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    xl, xr = 70.0, 390.0
    X = lambda u: (xl + xr) / 2 + (xr - xl) / 2 * u
    y1, h1 = 150.0, 80.0          # loading: base line and the height of 1
    y2, h2 = 270.0, 38.0          # downwash
    out.append(line((xl - 8, y1), (xr + 8, y1), GREY, 1))
    out.append(line((xl - 8, y2), (xr + 8, y2), GREY, 1))
    ths = [math.pi * k / 400 for k in range(401)]
    ell = [(X(-math.cos(t)), y1 - h1 * math.sin(t)) for t in ths]
    oth = [(X(-math.cos(t)), y1 - h1 * (math.sin(t) + 0.1 * math.sin(3 * t))) for t in ths]
    out.append(path(ell, BLUE, 2.2))
    out.append(path(oth, PINK, 1.8))
    out.append(line((xl, y2 - h2), (xr, y2 - h2), BLUE, 2.2))
    wo = []
    for t in ths[8:-8]:
        wo.append((X(-math.cos(t)), y2 - h2 * (1 + 0.3 * math.sin(3 * t) / math.sin(t))))
    assert min(p[1] for p in wo) > y1 + 30
    out.append(path(wo, PINK, 1.8))
    out.append(text(xl - 8, y1 - h1 - 8, L['load'], WHITE, 11.5))
    out.append(text(xl - 8, y2 - 2 * h2 - 8, L['wash'], WHITE, 11.5))
    out.append(text(400, y1 - 58, L['ell'], BLUE, 11))
    out.append(text(400, y1 - 40, L['other'][:L['other'].index(':') + 1], PINK, 11))
    out.append(text(400, y1 - 24, L['other'][L['other'].index(':') + 2:], PINK, 11))
    out.append(text(400, y2 - h2 + 4, L['const'], BLUE, 11))
    out.append(text(400, y2 - 2 * h2 + 6, L['tip'], PINK, 11))
    out.append(text(X(-1), y2 + 16, '−b/2', GREY, 10.5, 'middle'))
    out.append(text(X(1), y2 + 16, 'b/2', GREY, 10.5, 'middle'))
    out.append(text(X(0), y2 + 16, '0', GREY, 10.5, 'middle'))
    out.append(text(270, 306, L['note'], GREY, 10.8, 'middle'))
    out.append('</svg>')
    write('wing_loading', lang, out)


def fig_spar(lang):
    L = {'en': dict(title='The spar carries bending, the box carries torsion',
                    v='shear force V/P', m='moment M/(Ps)', uni='dashed: uniform load',
                    root='root', tip='tip', box='shear flow q = T/(2A)', cap='caps of the spar',
                    note='Elliptic load: root moment 0.424 Ps, against 0.5 Ps for the uniform one.'),
         'sr': dict(title='Рамењача носи савијање, кутија носи увијање',
                    v='трансверзална сила V/P', m='момент M/(Ps)', uni='испрекидано: равномерно',
                    root='корен', tip='врх', box='смичући ток q = T/(2A)', cap='појасеви рамењаче',
                    note='Елиптично оптерећење: момент у корену 0,424 Ps, према 0,5 Ps за равномерно.')}[lang]
    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    xl, xr, yb, hh = 50.0, 270.0, 250.0, 170.0
    X = lambda u: xl + (xr - xl) * u
    Y = lambda v: yb - hh * v
    out.append(line((xl, yb), (xr + 6, yb), GREY, 1))
    out.append(line((xl, yb), (xl, Y(1.08)), GREY, 1))
    us = [k / 300 for k in range(301)]
    out.append(path([(X(u), Y(shear_ell(u))) for u in us], BLUE, 2.2))
    out.append(path([(X(u), Y(moment_ell(u))) for u in us], GOLD, 2.2))
    out.append(path([(X(u), Y(1 - u)) for u in us], BLUE, 1, dash='4 4', opacity=0.7))
    out.append(path([(X(u), Y((1 - u) ** 2 / 2)) for u in us], GOLD, 1, dash='4 4', opacity=0.7))
    out.append(text(X(0.30), Y(0.80), L['v'], BLUE, 11))
    out.append(text(X(0.03), Y(0.04), L['m'], GOLD, 11))
    out.append(text(X(0.42), Y(0.62), L['uni'], GREY, 10))
    out.append(text(xl, yb + 16, L['root'], GREY, 10.5, 'middle'))
    out.append(text(xr, yb + 16, L['tip'], GREY, 10.5, 'middle'))
    out.append(text(xl - 6, Y(1.0) + 4, '1', GREY, 10.5, 'end'))
    # the box: 0.6 m x 0.18 m
    cx, cy, bw, bh = 410.0, 150.0, 180.0, 54.0
    x0, x1, y0, y1 = cx - bw / 2, cx + bw / 2, cy - bh / 2, cy + bh / 2
    out.append(poly([(x0, y0), (x1, y0), (x1, y1), (x0, y1)], PURPLE, WHITE, 2, fop=0.12))
    for xa in (x0, x1):
        for ya in (y0, y1):
            out.append(line((xa - 9 if xa == x1 else xa, ya), (xa if xa == x1 else xa + 9, ya), GOLD, 6))
    d = 9
    for p, qq in (((x0 + 30, y1 + d), (x1 - 30, y1 + d)), ((x1 + d, y1 - 10), (x1 + d, y0 + 10)),
                  ((x1 - 30, y0 - d), (x0 + 30, y0 - d)), ((x0 - d, y0 + 10), (x0 - d, y1 - 10))):
        out.extend(arrow(p, qq, PINK, 1.8))
    out.append(text(cx, cy + 4, 'A', WHITE, 13, 'middle', True))
    out.append(text(cx, y0 - 22, L['box'], PINK, 11, 'middle'))
    out.append(text(cx, y1 + 30, L['cap'], GOLD, 11, 'middle'))
    out.append(text(cx, y1 + 52, 'J = 4A^{2}t/P', WHITE, 11.5, 'middle'))
    out.append(text(270, 306, L['note'], GREY, 10.8, 'middle'))
    out.append('</svg>')
    write('wing_spar', lang, out)


def write(name, lang, out):
    check_labels(f'{name}_{lang}')
    body = '\n'.join(out)
    assert '\n\n' not in body
    (OUT / f'{name}_{lang}.svg').write_text(body + '\n', encoding='utf-8')


def main():
    checks()
    for lang in ('en', 'sr'):
        fig_loading(lang)
        fig_spar(lang)
    print('wing_structure: numbers checked, 4 figures written to', OUT)


if __name__ == '__main__':
    main()
