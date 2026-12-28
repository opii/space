#!/usr/bin/env python3
"""Figures of lesson `fourier_series_transform` (Fourier series and the Fourier transform).

  fourier_partial_sums          the square wave and its partial sums with 1, 3 and 15 terms; on the
                                right the first peak for 10, 20 and 40 terms: it moves towards the
                                jump and keeps the height (2/pi) Si(pi) = 1.179
  fourier_gaussian_uncertainty  the densities of a narrow and of a wide Gaussian packet in x and of
                                their transforms in k (computed by quadrature and compared with the
                                formula); the product of the two widths is 1/2 for both

The script also checks every number of the page: the coefficients of the square and the sawtooth
wave, Parseval's sums, the Gibbs overshoot, the fixed Gaussian in three conventions, the heat on a
copper ring, the spreading electron, the theta identity, Bragg's angle, the ellipse of Hurwitz.

Usage: python3 figures/fourier_transform.py <out_dir>
"""
import cmath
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
W, H = 540, 320
LABELS = []
PI = math.pi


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
    LABELS.append((x, y, s, size, anchor, bold))
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def poly(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return ('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
            + f'" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
              f'stroke-linejoin="round"{extra}/>')


def frame(x0, y0, x1, y1):
    return (f'  <rect x="{x0:.1f}" y="{y0:.1f}" width="{x1 - x0:.1f}" height="{y1 - y0:.1f}" rx="8" '
            f'fill="none" stroke="{GREY}" stroke-width="0.8" stroke-opacity="0.45"/>')


def check_labels(name, lang):
    """Every label stays inside the viewBox (width estimated at 0.52 em per character, 0.56 em in bold)."""
    for x, y, s, size, anchor, bold in LABELS:
        plain = re.sub(r'[\^_]\{([^}]*)\}', r'\1', s)
        w = (0.56 if bold else 0.52) * size * len(plain)
        x0 = x - w if anchor == 'end' else (x - w / 2 if anchor == 'middle' else x)
        assert 4 <= x0 and x0 + w <= W - 4 and size <= y <= H - 4, (name, lang, s, x0, x0 + w, y)
    LABELS.clear()


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    check_labels(name, lang)
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def num(x, digits, lang):
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s


# ---------------------------------------------------------------- the mathematics

def simpson(f, a, b, n=2000):
    """Simpson's rule with n (even) steps."""
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + i * h)
    return s * h / 3


def square_sum(x, terms):
    """The partial sum of the square wave with the given number of odd harmonics."""
    return 4 / PI * sum(math.sin((2 * j - 1) * x) / (2 * j - 1) for j in range(1, terms + 1))


def sinc(t):
    return 1.0 if t == 0 else math.sin(t) / t


SI_PI = simpson(sinc, 0, PI)                 # the integral of sin t / t from 0 to pi
GIBBS = 2 / PI * SI_PI                       # the limit of the first peak
OVERSHOOT = (GIBBS - 1) / 2                  # as a fraction of the jump (the jump is 2)


def density(a, x):
    """|f|^2 normalized, for f = exp(-a x^2 / 2)."""
    return math.sqrt(a / PI) * math.exp(-a * x * x)


def transform(f, k, lim=12.0, n=4000):
    """(2 pi)^(-1/2) times the integral of f(x) e^{-ikx} dx, by Simpson's rule."""
    re_ = simpson(lambda x: f(x) * math.cos(k * x), -lim, lim, n)
    im_ = simpson(lambda x: -f(x) * math.sin(k * x), -lim, lim, n)
    return complex(re_, im_) / math.sqrt(2 * PI)


def theta(a, terms=200):
    return sum(math.exp(-PI * a * n * n) for n in range(-terms, terms + 1))


def checks():
    # --- coefficients of the two waves, by quadrature
    for n in range(1, 8):
        b_sq = 2 / PI * simpson(lambda x: math.sin(n * x), 0, PI)
        assert abs(b_sq - 2 * (1 - (-1) ** n) / (n * PI)) < 1e-9
        b_saw = 1 / PI * simpson(lambda x: x * math.sin(n * x), -PI, PI)
        assert abs(b_saw - 2 * (-1) ** (n + 1) / n) < 1e-9
    # --- the square wave at pi/2: Leibniz's series
    vals = [square_sum(PI / 2, t) for t in (1, 2, 3)]
    assert [round(v, 3) for v in vals] == [1.273, 0.849, 1.103]
    assert abs(square_sum(PI / 2, 20000) - 1) < 1e-4
    # --- Parseval
    assert abs(1 / PI * simpson(lambda x: x * x, -PI, PI) - 2 * PI ** 2 / 3) < 1e-9
    assert round(2 * PI ** 2 / 3, 4) == 6.5797
    s1000 = sum(4 / n ** 2 for n in range(1, 1001))
    assert round(s1000, 4) == 6.5757
    three = [(4 / ((2 * k + 1) * PI)) ** 2 for k in range(3)]
    assert [round(t, 4) for t in three] == [1.6211, 0.1801, 0.0648]
    assert round(sum(three), 3) == 1.866 and round(sum(three) / 2 * 100) == 93
    assert abs(sum((4 / ((2 * k + 1) * PI)) ** 2 for k in range(200000)) - 2) < 1e-5
    assert abs(sum(1 / (2 * k + 1) ** 2 for k in range(200000)) - PI ** 2 / 8) < 1e-5
    # --- Gibbs
    assert round(SI_PI, 4) == 1.8519
    assert round(GIBBS, 4) == 1.1790
    assert round(100 * OVERSHOOT, 2) == 8.95
    peaks = [square_sum(PI / (2 * t), t) for t in (1, 2, 3, 10, 100)]
    assert [round(p, 4) for p in peaks] == [1.2732, 1.2004, 1.1884, 1.1798, 1.1790]
    assert abs(peaks[1] - 8 * math.sqrt(2) / (3 * PI)) < 1e-12 and abs(peaks[2] - 56 / (15 * PI)) < 1e-12
    for t in (10, 20, 40):                       # the first peak is the highest point
        top = max(square_sum(i * PI / 20000, t) for i in range(1, 10000))
        assert abs(top - square_sum(PI / (2 * t), t)) < 1e-6
    # --- the Gaussian: fixed by the transform, and the rule for exp(-a x^2 / 2)
    for k in (0.0, 0.7, 2.0):
        g = transform(lambda x: math.exp(-x * x / 2), k)
        assert abs(g - math.exp(-k * k / 2)) < 1e-9
        for a in (4.0, 0.25):
            g = transform(lambda x: math.exp(-a * x * x / 2), k, lim=30.0, n=20000)
            assert abs(g - math.exp(-k * k / (2 * a)) / math.sqrt(a)) < 1e-8
    # the convention with 2 pi in the exponent: exp(-pi x^2) is fixed
    for xi in (0.0, 0.5, 1.2):
        g = simpson(lambda x: math.exp(-PI * x * x) * math.cos(2 * PI * xi * x), -8, 8, 4000)
        assert abs(g - math.exp(-PI * xi * xi)) < 1e-9
    # --- the box function: Plancherel, the integral of (2/pi) sin^2 k / k^2 is 2
    box = transform(lambda x: 1.0, 1.3, lim=1.0, n=2000)
    assert abs(box - math.sqrt(2 / PI) * math.sin(1.3) / 1.3) < 1e-9
    energy = simpson(lambda k: 2 / PI * sinc(k) ** 2, -2000, 2000, 400000)
    assert abs(energy - 2) < 1e-3
    # --- uncertainty: the widths of the figure
    for a in (4.0, 0.25, 1.0):
        vx = simpson(lambda x: x * x * density(a, x), -40, 40, 40000)
        vk = simpson(lambda k: k * k * density(1 / a, k), -40, 40, 40000)
        assert abs(vx - 1 / (2 * a)) < 1e-8 and abs(vk - a / 2) < 1e-8
        assert abs(math.sqrt(vx * vk) - 0.5) < 1e-8
    assert round(1 / math.sqrt(8), 3) == 0.354 and round(math.sqrt(2), 3) == 1.414
    # a function that is not a Gaussian: the two-sided exponential exp(-|x|), sigma_x sigma_k = 1/sqrt 2
    n2 = simpson(lambda x: math.exp(-2 * abs(x)), -40, 40, 40000)
    vx = simpson(lambda x: x * x * math.exp(-2 * abs(x)), -40, 40, 40000) / n2
    vk = 1.0                                     # the integral of f'^2 over the integral of f^2
    assert abs(n2 - 1) < 1e-6 and abs(vx - 0.5) < 1e-6
    assert round(math.sqrt(vx * vk), 3) == 0.707
    # --- heat: the square wave after t = 0.1, and a copper ring of one metre
    amps = [4 / (n * PI) * math.exp(-n * n * 0.1) for n in (1, 3, 5)]
    assert [round(a, 4) for a in amps] == [1.1521, 0.1726, 0.0209]
    D = 1.11e-4
    tau1 = 1 / (4 * PI ** 2 * D)
    assert round(tau1) == 228 and round(tau1 / 9, 1) == 25.4
    # the heat kernel: total heat 1, variance 2t, and the equation by finite differences
    kern = lambda x, t: math.exp(-x * x / (4 * t)) / math.sqrt(4 * PI * t)
    for t in (0.3, 2.0):
        assert abs(simpson(lambda x: kern(x, t), -60, 60, 20000) - 1) < 1e-9
        assert abs(simpson(lambda x: x * x * kern(x, t), -60, 60, 20000) - 2 * t) < 1e-8
        x, h = 0.8, 1e-3
        dt = (kern(x, t + h) - kern(x, t - h)) / (2 * h)
        dxx = (kern(x + h, t) - 2 * kern(x, t) + kern(x - h, t)) / h ** 2
        assert abs(dt - dxx) < 1e-5
    # --- the free packet of an electron
    hbar, me = 1.0546e-34, 9.109e-31
    tau = 2 * me * (1e-10) ** 2 / hbar
    assert 1.727e-16 < tau < 1.728e-16
    ratio = 1e-15 / tau
    assert round(ratio, 2) == 5.79 and round(math.sqrt(1 + ratio ** 2), 2) == 5.87
    tau_dust = 2 * 1e-15 * (1e-6) ** 2 / hbar
    assert round(tau_dust / 1e7, 1) == 1.9 and 219 < tau_dust / 86400 < 220
    # --- the theta identity
    assert abs(theta(1) - 1.0864348) < 1e-7
    assert abs(theta(2) - 1.0037349) < 1e-7 and abs(theta(0.5) - 1.4194955) < 1e-6
    assert abs(theta(2) - theta(0.5) / math.sqrt(2)) < 1e-12
    assert abs(theta(0.01, 400) - 10 * theta(100)) < 1e-10 and abs(theta(0.01, 400) - 10) < 1e-12
    for a in (0.3, 1.7):
        assert abs(theta(a) - theta(1 / a) / math.sqrt(a)) < 1e-12
    # Poisson for another function: the sum of 1/(1 + n^2) is pi coth(pi)
    left = sum(1 / (1 + n * n) for n in range(-200000, 200001))
    right = PI * sum(math.exp(-2 * PI * abs(m)) for m in range(-50, 51))
    assert abs(left - right) < 2e-5 and abs(right - PI / math.tanh(PI)) < 1e-12
    assert round(right, 4) == 3.1533
    # --- a chain of atoms: the sum of N waves, and Bragg's angle for rock salt
    N, a = 8, 1.0
    for m in (0, 1, 2):
        s = sum(cmath.exp(1j * (2 * PI * m / a) * n * a) for n in range(N))
        assert abs(s - N) < 1e-9
    s = sum(cmath.exp(1j * (PI / (4 * a)) * n * a) for n in range(N))
    assert abs(s) < 1e-9                          # k a = 2 pi / N: the waves cancel
    sin_th = 0.154 / (2 * 0.282)
    assert round(sin_th, 3) == 0.273 and round(math.degrees(math.asin(sin_th)), 1) == 15.8
    # --- the exercises
    assert round(PI ** 2 / 8, 4) == 1.2337
    assert round(2 * math.sqrt(2 / PI), 3) == 1.596 and round(math.sqrt(2 / PI), 3) == 0.798
    g = transform(lambda x: math.exp(-2 * x * x), 2.0)
    assert abs(g - 0.5 * math.exp(-0.5)) < 1e-9 and round(g.real, 3) == 0.303
    assert round(math.log(100) / 8, 3) == 0.576
    assert round(500 / (2 * PI), 1) == 79.6
    assert round(0.154 / 0.282, 3) == 0.546 and round(math.degrees(math.asin(0.154 / 0.282)), 1) == 33.1
    assert math.exp(-0.01 * PI * 40 ** 2) < 1e-21        # forty terms of theta(0.01) are enough
    # --- the torus: the eigenvalue 25 of the Laplacian has twelve waves
    assert sum(1 for m in range(-5, 6) for n in range(-5, 6) if m * m + n * n == 25) == 12
    # --- Hurwitz: the ellipse x = 2 cos s, y = sin s
    E = simpson(lambda s: 4 * math.sin(s) ** 2 + math.cos(s) ** 2, 0, 2 * PI)
    A = simpson(lambda s: 2 * math.cos(s) * math.cos(s), 0, 2 * PI)
    L = simpson(lambda s: math.sqrt(4 * math.sin(s) ** 2 + math.cos(s) ** 2), 0, 2 * PI, 20000)
    assert abs(E - 5 * PI) < 1e-9 and abs(A - 2 * PI) < 1e-9 and abs(E - 2 * A - PI) < 1e-9
    assert round(L, 3) == 9.688 and round(L * L, 2) == 93.87 and round(4 * PI * A, 2) == 78.96
    assert L * L < 2 * PI * E and round(2 * PI * E, 1) == 98.7


# ---------------------------------------------------------------- figure 1

T1 = {
    'en': dict(title='A square wave from sines', one='1 term', three='3 terms', many='15 terms',
               zoom='the first peak', n='terms', lim='limit {v}', over='{p} % of the jump', x='x'),
    'sr': dict(title='Четвртасти талас из синуса', one='1 члан', three='3 члана', many='15 чланова',
               zoom='први врх', n='чланова', lim='граница {v}', over='{p} % скока', x='x'),
}


def fig_partial(lang):
    t = T1[lang]
    b = []
    # left panel: x in [-pi, pi], y in [-1.45, 1.45]
    x0, x1, y0, y1 = 28, 328, 52, 268
    X = lambda x: x0 + (x + PI) / (2 * PI) * (x1 - x0)
    Y = lambda y: (y0 + y1) / 2 - y / 1.45 * (y1 - y0) / 2
    b.append(text(178, 30, t['title'], WHITE, 15, 'middle', True))
    b.append(frame(x0 - 8, y0 - 8, x1 + 8, y1 + 8))
    b.append(line((X(-PI), Y(0)), (X(PI), Y(0)), GREY, 0.8, opacity=0.6))
    b.append(line((X(0), Y(-1.4)), (X(0), Y(1.4)), GREY, 0.8, opacity=0.6))
    # the wave itself
    b.append(poly([(X(-PI), Y(-1)), (X(0), Y(-1))], WHITE, 1.4, dash='4 3', opacity=0.8))
    b.append(poly([(X(0), Y(1)), (X(PI), Y(1))], WHITE, 1.4, dash='4 3', opacity=0.8))
    xs = [-PI + i * 2 * PI / 1200 for i in range(1201)]
    for terms, color, width in ((1, PURPLE, 1.6), (3, BLUE, 1.6), (15, PINK, 1.8)):
        b.append(poly([(X(x), Y(square_sum(x, terms))) for x in xs], color, width))
    for x, lab in ((-PI, '−π'), (0, '0'), (PI, 'π')):
        b.append(text(X(x), y1 + 24, lab, GREY, 11, 'middle'))
    b.append(text(x0 - 2, Y(1) + 4, '1', GREY, 11, 'end'))
    b.append(text(x0 - 2, Y(-1) + 4, '−1', GREY, 11, 'end'))
    ly = 296
    for i, (lab, color) in enumerate(((t['one'], PURPLE), (t['three'], BLUE), (t['many'], PINK))):
        lx = 78 + 92 * i
        b.append(line((lx, ly + 8), (lx + 16, ly + 8), color, 2.2))
        b.append(text(lx + 21, ly + 12, lab, color, 11))
    # right panel: the first peak, x in [0, 0.42], y in [0.86, 1.24]
    u0, u1, v0, v1 = 372, 516, 62, 258
    U = lambda x: u0 + x / 0.42 * (u1 - u0)
    V = lambda y: v1 - (y - 0.86) / (1.24 - 0.86) * (v1 - v0)
    b.append(text((u0 + u1) / 2, 30, t['zoom'], WHITE, 13, 'middle', True))
    b.append(frame(u0 - 8, v0 - 18, u1 + 8, v1 + 8))
    b.append(line((U(0), V(1)), (U(0.42), V(1)), WHITE, 1.2, dash='4 3', opacity=0.8))
    b.append(line((U(0), V(GIBBS)), (U(0.42), V(GIBBS)), GOLD, 1.2, dash='2 3'))
    zs = [i * 0.42 / 600 for i in range(601)]
    for terms, color in ((10, BLUE), (20, PURPLE), (40, PINK)):
        pts = [(U(x), V(square_sum(x, terms))) for x in zs if square_sum(x, terms) >= 0.86]
        b.append(poly(pts, color, 1.5))
        px = PI / (2 * terms)
        b.append(dot((U(px), V(square_sum(px, terms))), 2.6, color))
    b.append(text(U(0.42) - 2, V(GIBBS) - 6, t['lim'].format(v=num(GIBBS, 3, lang)), GOLD, 11, 'end'))
    b.append(text(u0 - 12, V(1) + 4, '1', GREY, 11, 'end'))
    b.append(text(U(0.2), V(0.9), '10', BLUE, 11, 'middle'))
    b.append(text(U(0.115), V(0.9), '20', PURPLE, 11, 'middle'))
    b.append(text(U(0.045), V(0.9), '40', PINK, 11, 'middle'))
    b.append(text(U(0.33), V(0.9), t['n'], GREY, 11, 'middle'))
    b.append(text((u0 + u1) / 2, 290, t['over'].format(p=num(100 * OVERSHOOT, 2, lang)), GOLD, 12, 'middle', True))
    b.append(text(U(0), v1 + 24, '0', GREY, 11, 'middle'))
    b.append(text(U(0.4), v1 + 24, num(0.4, 1, lang), GREY, 11, 'middle'))
    write('fourier_partial_sums', lang, b)


# ---------------------------------------------------------------- figure 2

T2 = {
    'en': dict(title='Narrow here, wide there', left='position x', right='wave number k',
               prod='σ_{x}σ_{k} = ½ for both packets'),
    'sr': dict(title='Уско овде, широко тамо', left='положај x', right='таласни број k',
               prod='σ_{x}σ_{k} = ½ за оба пакета'),
}


def fig_gauss(lang):
    t = T2[lang]
    b = []
    b.append(text(270, 30, t['title'], WHITE, 15, 'middle', True))
    panels = ((24, 258, 'x', t['left']), (282, 516, 'k', t['right']))
    top, base = 62, 236
    for x0, x1, var, lab in panels:
        X = lambda x, x0=x0, x1=x1: x0 + (x + 4.2) / 8.4 * (x1 - x0)
        Y = lambda y: base - y / 1.2 * (base - top)
        b.append(frame(x0 - 6, top - 14, x1 + 6, base + 42))
        b.append(line((X(-4.2), Y(0)), (X(4.2), Y(0)), GREY, 0.8, opacity=0.6))
        for tick in (-4, -2, 0, 2, 4):
            b.append(line((X(tick), Y(0)), (X(tick), Y(0) + 4), GREY, 0.8, opacity=0.6))
            b.append(text(X(tick), Y(0) + 17, str(tick).replace('-', '−'), GREY, 10, 'middle'))
        xs = [-4.2 + i * 8.4 / 500 for i in range(501)]
        for a, color in ((4.0, PINK), (0.25, BLUE)):
            aa = a if var == 'x' else 1 / a
            if var == 'k':                        # the transform, computed, against the formula
                for k in (0.0, 0.9, 2.1):
                    g = transform(lambda x: (a / PI) ** 0.25 * math.exp(-a * x * x / 2), k, lim=30.0, n=12000)
                    assert abs(abs(g) ** 2 - density(1 / a, k)) < 1e-8
            b.append(poly([(X(x), Y(density(aa, x))) for x in xs], color, 1.8))
            sig = 1 / math.sqrt(2 * aa)
            h = density(aa, sig)
            b.append(line((X(-sig), Y(h)), (X(sig), Y(h)), color, 1.2, dash='3 3'))
            s = f'σ_{{{var}}} = ' + num(sig, 2, lang)
            if aa > 1:
                b.append(text(X(0.75), Y(0.92), s, color, 11))
            else:
                b.append(text(X(1.55), Y(0.26), s, color, 11))
        b.append(text((x0 + x1) / 2, base + 34, lab, WHITE, 11, 'middle'))
    b.append(text(270, 304, t['prod'], GOLD, 13, 'middle', True))
    write('fourier_gaussian_uncertainty', lang, b)


checks()
for lang in ('en', 'sr'):
    fig_partial(lang)
    fig_gauss(lang)
print('fourier_transform.py: all checks passed; 4 files written to', OUT)
