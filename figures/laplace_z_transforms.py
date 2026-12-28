#!/usr/bin/env python3
"""Figures of lesson `laplace_z_transforms` (the Laplace and Z transforms).

  laplace_step_response  the answer of the oscillator y'' + 2y' + 5y = 5 to a unit step from rest:
                         the formula read from the table of transforms (curve) against a numerical
                         integration of the equation (dots); the peak, the envelope and the time
                         after which the answer stays within 2 % of its final value
  laplace_z_planes       the s-plane with its stable left half and the z-plane with its unit disc,
                         joined by z = e^{sT} with T = 0.5; the poles of the examples of the page

The script also checks every number of the page: the charging capacitor, the step response,
resonance, Fibonacci and Binet, the loan, exponential smoothing, Euler's steps, the sampled poles.

Usage: python3 figures/laplace_z_transforms.py <out_dir>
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
LABELS = []          # (name, lang, x, y, string, size, anchor) for the check of the viewBox

T_S = 0.5            # the sampling step of the second figure
PHI = (1 + math.sqrt(5)) / 2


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


def ring(p, r, color, width, dash=None):
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"{extra}/>')


def poly(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return ('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
            + f'" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
              f'stroke-linejoin="round"{extra}/>')


def head(p, q, color, size=6.0):
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    ux, uy = dx / n, dy / n
    b = (q[0] - size * ux, q[1] - size * uy)
    l = (b[0] - 0.5 * size * uy, b[1] + 0.5 * size * ux)
    r = (b[0] + 0.5 * size * uy, b[1] - 0.5 * size * ux)
    return (f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {l[0]:.2f} {l[1]:.2f} L {r[0]:.2f} {r[1]:.2f} Z" '
            f'fill="{color}" stroke="none"/>')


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

def rk4(f, t, y, h):
    k1 = f(t, y)
    k2 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
    k3 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k2)])
    k4 = f(t + h, [a + h * b for a, b in zip(y, k3)])
    return [a + h / 6 * (p + 2 * q + 2 * r + s) for a, p, q, r, s in zip(y, k1, k2, k3, k4)]


def orbit(f, y, T, h=0.001):
    out = [list(y)]
    for i in range(round(T / h)):
        y = rk4(f, i * h, y, h)
        out.append(y)
    return out


def step(t):
    """The inverse transform of 5/(s(s² + 2s + 5)) = 1/s − (s + 2)/((s + 1)² + 4)."""
    return 1 - math.exp(-t) * (math.cos(2 * t) + math.sin(2 * t) / 2)


def impulse(t):
    """The inverse transform of 5/(s² + 2s + 5)."""
    return 2.5 * math.exp(-t) * math.sin(2 * t)


def oscillator(t, y):
    return [y[1], 5 - 2 * y[1] - 5 * y[0]]


def laplace_num(f, s, T=60.0, n=600000):
    """∫₀^T e^{-st} f(t) dt by Simpson's rule (the tail beyond T is negligible for the uses below)."""
    h = T / n
    tot = f(0.0) + math.exp(-s * T) * f(T)
    for i in range(1, n):
        tot += (4 if i % 2 else 2) * math.exp(-s * i * h) * f(i * h)
    return tot * h / 3


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(b))


def settling_time(band=0.02):
    ts = [i / 100000 for i in range(0, 1000001)]
    return max(t for t in ts if abs(step(t) - 1) > band)


def checks():
    # the table, numerically at s = 1.5
    s = 1.5
    assert close(laplace_num(lambda t: 1.0, s), 1 / s, 1e-7)
    assert close(laplace_num(lambda t: math.exp(-2 * t), s), 1 / (s + 2), 1e-7)
    assert close(laplace_num(lambda t: t ** 3, s), 6 / s ** 4, 1e-7)
    assert close(laplace_num(lambda t: math.sin(2 * t), s), 2 / (s * s + 4), 1e-7)
    assert close(laplace_num(lambda t: math.cos(2 * t), s), s / (s * s + 4), 1e-7)
    assert close(laplace_num(lambda t: t * math.exp(-2 * t), s), 1 / (s + 2) ** 2, 1e-7)
    assert close(laplace_num(lambda t: t * math.sin(2 * t), s), 4 * s / (s * s + 4) ** 2, 1e-7)
    # the charging capacitor: y' + 2y = 6, y(0) = 1
    y = lambda t: 3 - 2 * math.exp(-2 * t)
    orb = orbit(lambda t, v: [6 - 2 * v[0]], [1.0], 3.0)
    assert all(close(orb[i][0], y(i / 1000), 1e-9) for i in range(0, 3001, 100))
    for sv in (Fr(1), Fr(5, 2), Fr(7)):
        assert (sv + 6) / (sv * (sv + 2)) == 3 / sv - 2 / (sv + 2)
        assert sv * ((sv + 6) / (sv * (sv + 2))) - 1 + 2 * ((sv + 6) / (sv * (sv + 2))) == 6 / sv
    assert round(y(0.5), 3) == 2.264 and round(math.log(20) / 2, 2) == 1.50 and close(y(math.log(20) / 2), 2.9)
    assert close(laplace_num(y, s), (s + 6) / (s * (s + 2)), 1e-7)
    # the oscillator with a unit step
    for sv in (Fr(1), Fr(5, 2), Fr(7)):
        assert 5 / (sv * (sv * sv + 2 * sv + 5)) == 1 / sv - (sv + 2) / ((sv + 1) ** 2 + 4)
    orb = orbit(oscillator, [0.0, 0.0], 8.0)
    assert all(close(orb[i][0], step(i / 1000), 1e-9) and close(orb[i][1], impulse(i / 1000), 1e-9)
               for i in range(0, 8001, 50))
    assert close(laplace_num(step, s), 5 / (s * (s * s + 2 * s + 5)), 1e-7)
    assert close(laplace_num(impulse, s), 5 / (s * s + 2 * s + 5), 1e-7)
    peak = step(math.pi / 2)
    assert close(peak, 1 + math.exp(-math.pi / 2)) and round(peak, 3) == 1.208 and round(100 * (peak - 1), 1) == 20.8
    assert abs(impulse(math.pi / 2)) < 1e-12 and round(math.pi / 2, 2) == 1.57
    assert max(o[0] for o in orb) <= peak + 1e-9
    assert round(step(math.pi), 3) == 0.957
    ts = settling_time()
    assert round(ts, 2) == 3.74, ts
    assert round(math.sqrt(5) / 2, 3) == 1.118 and round(math.log(math.sqrt(5) / 2 / 0.02), 2) == 4.02
    assert all(abs(step(i / 100) - 1) <= math.sqrt(5) / 2 * math.exp(-i / 100) + 1e-12 for i in range(0, 1000))
    roots = [complex(-1, 2), complex(-1, -2)]
    assert all(abs(r * r + 2 * r + 5) < 1e-12 for r in roots)
    assert round(2 * math.pi / 2, 2) == 3.14                 # the period of the swings
    # the convolution of two exponentials and its transform
    a, b, t = -1.0, -3.0, 0.7
    n = 20000
    conv = sum(math.exp(a * (t - (i + 0.5) * t / n)) * math.exp(b * (i + 0.5) * t / n) for i in range(n)) * t / n
    assert round(conv, 3) == 0.187
    assert close(conv, (math.exp(a * t) - math.exp(b * t)) / (a - b), 1e-8)
    assert close(laplace_num(lambda u: (math.exp(a * u) - math.exp(b * u)) / (a - b), s), 1 / ((s - a) * (s - b)), 1e-7)
    # the step response is the convolution of the impulse response with the step
    conv = sum(impulse((i + 0.5) * 2.0 / n) for i in range(n)) * 2.0 / n
    assert close(conv, step(2.0), 1e-8)
    # resonance: y'' + 4y = cos 2t from rest
    res = lambda u: u * math.sin(2 * u) / 4
    orb = orbit(lambda u, v: [v[1], math.cos(2 * u) - 4 * v[0]], [0.0, 0.0], 10.0)
    assert all(close(orb[i][0], res(i / 1000), 1e-8) for i in range(0, 10001, 250))
    assert close(10 / 4, 2.5)
    # the resolvent of the rotation: (s − J)⁻¹ has the entries s/(s²+1), ∓1/(s²+1)
    d = s * s + 1
    R = [[s / d, -1 / d], [1 / d, s / d]]
    M = [[s, 1], [-1, s]]
    P = [[sum(M[i][k] * R[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    assert all(close(P[i][j], 1.0 if i == j else 0.0) for i in range(2) for j in range(2))
    # the Z-transform table at z = 3
    z = 3.0
    zt = lambda x: sum(x(k) / z ** k for k in range(400))
    assert close(zt(lambda k: 1.0), z / (z - 1)) and close(zt(lambda k: 0.8 ** k), z / (z - 0.8))
    assert close(zt(lambda k: k * 0.8 ** k), 0.8 * z / (z - 0.8) ** 2)
    # Fibonacci
    fib = [0, 1]
    for _ in range(60):
        fib.append(fib[-1] + fib[-2])
    assert close(zt(lambda k: float(fib[k]) if k < 62 else PHI ** k / math.sqrt(5)), z / (z * z - z - 1), 1e-9)
    assert fib[10] == 55 and fib[20] == 6765 and fib[30] == 832040
    assert round(PHI ** 10 / math.sqrt(5), 3) == 55.004 and round(PHI, 3) == 1.618 and round(1 - PHI, 3) == -0.618
    assert all(round(PHI ** k / math.sqrt(5)) == fib[k] for k in range(0, 60))
    assert round(fib[21] / fib[20], 6) == round(PHI, 6)
    psi = 1 - PHI
    assert close(1 / math.sqrt(5), 1 / (PHI - psi)) and round(1 / math.sqrt(5), 3) == 0.447
    # the loan: 100 000 at 0.5 % a month over 240 months
    r, N, x0 = Fr(1, 200), 240, Fr(100000)
    q = (1 + r) ** N
    p = r * x0 * q / (q - 1)
    assert round(float(p), 2) == 716.43 and round(float(q), 3) == 3.310
    x = x0
    for k in range(N):
        x = (1 + r) * x - p
    assert x == 0
    x = x0
    hist = [x]
    for k in range(N):
        x = (1 + r) * x - Fr(71643, 100)
        hist.append(x)
    assert 0 < x < 1 and round(float(x), 2) == 0.49
    assert all(hist[k] == (1 + r) ** k * x0 - Fr(71643, 100) * ((1 + r) ** k - 1) / r for k in range(N + 1))
    assert 240 * Fr(71643, 100) == Fr(17194320, 100) and round(float(240 * Fr(71643, 100) - x0), 2) == 71943.20
    assert r * x0 == 500 and round(float(hist[120])) == 64532 and hist[1] == Fr(9978357, 100)
    # exponential smoothing with a = 0.8
    a = 0.8
    yv, out = 0.0, []
    for k in range(30):
        yv = a * yv + (1 - a) * 1.0
        out.append(yv)
    assert all(close(out[k], 1 - a ** (k + 1)) for k in range(30))
    assert round(out[10], 3) == 0.914 and round(out[4], 3) == 0.672 and round(-1 / math.log(a), 1) == 4.5
    # Euler's forward step for y' = -10y
    for h, fac in ((0.25, -1.5), (0.15, -0.5), (0.05, 0.5)):
        assert close(1 - 10 * h, fac)
    assert close(2 / 10, 0.2) and round(1.5 ** 10, 1) == 57.7 and round(math.exp(-10 * 2.5), 12) == round(1.4e-11, 12)
    assert close(1 / (1 + 10 * 0.25), 2 / 7) and round(2 / 7, 3) == 0.286
    # the sampled poles, T = 0.5
    zp = cmath.exp(complex(-1, 2) * T_S)
    assert round(abs(zp), 3) == 0.607 and close(cmath.phase(zp), 1.0) and round(zp.real, 3) == 0.328 and round(zp.imag, 3) == 0.510
    assert round(math.exp(-2 * T_S), 3) == 0.368 and round(math.degrees(1.0), 1) == 57.3
    assert close(abs(cmath.exp(complex(-1, 2 + 2 * math.pi / T_S) * T_S) - zp), 0.0, 1e-12) and round(2 * math.pi / T_S, 2) == 12.57
    # exercises
    assert all(close(orbit(lambda u, v: [v[1], -3 * v[1] - 2 * v[0]], [1.0, 0.0], 2.0)[i][0],
                     2 * math.exp(-i / 1000) - math.exp(-2 * i / 1000), 1e-9) for i in range(0, 2001, 100))
    assert all(close(orbit(lambda u, v: [-v[0] + math.exp(-u)], [0.0], 2.0)[i][0], i / 1000 * math.exp(-i / 1000), 1e-9)
               for i in range(0, 2001, 100))
    xs = [0, 1]
    for _ in range(20):
        xs.append(5 * xs[-1] - 6 * xs[-2])
    assert all(xs[k] == 3 ** k - 2 ** k for k in range(22)) and xs[5] == 211
    sav, m = Fr(0), Fr(1, 200)
    for k in range(120):
        sav = (1 + m) * sav + 100
    assert sav == 100 * ((1 + m) ** 120 - 1) / m and round(float(sav), 2) == 16387.93
    assert round(1.005 ** 120, 4) == 1.8194 and close(716.43 - 500, 216.43) and close(1 / 3.5, 2 / 7)
    assert round((math.exp(-0.7) - math.exp(-2.1)) / 2, 3) == 0.187 and round(math.exp(-0.7), 4) == 0.4966 and round(math.exp(-2.1), 4) == 0.1225
    assert round(1 - 0.5 ** 4, 4) == 0.9375 and round(math.log(0.01) / math.log(0.5), 2) == 6.64
    assert close(2 / 50, 0.04) and close(1 - 50 * 0.05, -1.5)
    print('checks: table, capacitor, step response, convolution, resonance, resolvent, Z table, Fibonacci, loan, '
          'smoothing, Euler, sampled poles, exercises')
    return ts


# ---------------------------------------------------------------- figure 1

def fig_step(lang, ts):
    L = {
        'en': dict(title='A unit step into y″ + 2y′ + 5y = 5: formula against integration',
                   curve='curve: 1 − e^{−t}(cos 2t + ½ sin 2t), read from the table',
                   dots='dots: the equation integrated numerically',
                   peak=f'peak {num(1.208, 3, lang)} at t = π/2',
                   settle=f'within 2 % after t = {num(ts, 2, lang)}',
                   env=f'envelope 1 ± {num(1.118, 3, lang)} e^{{−t}}', final='final value 1'),
        'sr': dict(title='Јединични скок у y″ + 2y′ + 5y = 5: формула наспрам интеграције',
                   curve='крива: 1 − e^{−t}(cos 2t + ½ sin 2t), прочитано из таблице',
                   dots='тачке: једначина решена нумерички',
                   peak=f'врх {num(1.208, 3, lang)} за t = π/2',
                   settle=f'унутар 2 % после t = {num(ts, 2, lang)}',
                   env=f'обвојница 1 ± {num(1.118, 3, lang)} e^{{−t}}', final='крајња вредност 1'),
    }[lang]
    b = [text(270, 28, L['title'], WHITE, 14, 'middle', True)]
    x0, x1, yb, yt = 52, 508, 262, 62           # the frame: t from 0 to 6, y from 0 to 1.4
    X = lambda t: x0 + (x1 - x0) * t / 6.0
    Y = lambda v: yb - (yb - yt) * v / 1.4
    b += [line((X(0), Y(0)), (X(6), Y(0)), GREY, 0.9), line((X(0), Y(0)), (X(0), Y(1.4)), GREY, 0.9)]
    for t in range(1, 7):
        b += [line((X(t), Y(0)), (X(t), Y(0) + 4), GREY, 0.9), text(X(t), Y(0) + 16, str(t), GREY, 10.5, 'middle')]
    for v in (0.5, 1.0):
        b += [line((X(0) - 4, Y(v)), (X(0), Y(v)), GREY, 0.9), text(X(0) - 7, Y(v) + 4, num(v, 1, lang), GREY, 10.5, 'end')]
    b += [text(X(6) + 8, Y(0) + 4, 't', GREY, 11.5), text(X(0) - 7, Y(1.4) + 4, 'y', GREY, 11.5, 'end')]
    # the band of 2 % and the final value
    b.append(f'  <rect x="{X(0):.2f}" y="{Y(1.02):.2f}" width="{X(6) - X(0):.2f}" height="{Y(0.98) - Y(1.02):.2f}" '
             f'fill="{GOLD}" fill-opacity="0.16" stroke="none"/>')
    b.append(line((X(0), Y(1)), (X(6), Y(1)), GOLD, 0.9, dash='5 4'))
    # the envelope
    amp = math.sqrt(5) / 2
    for sgn in (1, -1):
        pts = [(X(i / 100), Y(1 + sgn * amp * math.exp(-i / 100))) for i in range(0, 601)
               if 0 <= 1 + sgn * amp * math.exp(-i / 100) <= 1.4]
        b.append(poly(pts, GREY, 1.0, dash='3 4', opacity=0.8))
    # the formula
    b.append(poly([(X(i / 100), Y(step(i / 100))) for i in range(0, 601)], BLUE, 2.0))
    # the numerical integration
    orb = orbit(oscillator, [0.0, 0.0], 6.0)
    for i in range(0, 6001, 250):
        assert close(orb[i][0], step(i / 1000), 1e-9)
        b.append(dot((X(i / 1000), Y(orb[i][0])), 2.6, WHITE))
    # the peak and the settling time
    tp, vp = math.pi / 2, step(math.pi / 2)
    b += [line((X(tp), Y(0)), (X(tp), Y(vp)), PINK, 0.9, dash='2 4'), dot((X(tp), Y(vp)), 3.6, PINK),
          text(X(tp) + 9, Y(vp) - 5, L['peak'], PINK, 11.5)]
    assert abs(abs(step(ts) - 1) - 0.02) < 1e-4
    b += [line((X(ts), Y(0.88)), (X(ts), Y(1.13)), PURPLE, 1.1, dash='2 4'), dot((X(ts), Y(step(ts))), 3.4, PURPLE),
          text(X(ts) + 2, Y(1.13) - 5, L['settle'], PURPLE, 11.5, 'middle')]
    b += [text(X(6), Y(0.86), L['final'], GOLD, 11, 'end'),
          text(X(2.55), Y(0.62), L['env'], GREY, 11),
          text(X(1.75), Y(0.34), L['curve'], BLUE, 11),
          text(X(1.75), Y(0.34) + 16, L['dots'], WHITE, 11)]
    write('laplace_step_response', lang, b)


# ---------------------------------------------------------------- figure 2

def fig_planes(lang):
    L = {
        'en': dict(title='Stable poles: the left half-plane of s, the unit disc of z',
                   s='s-plane', z='z-plane', stable='stable', unstable='unstable',
                   osc='oscillator', oscv='−1 ± 2i', cap='capacitor', capv='−2', res='resonance ±2i', stp='step 0',
                   fil=f'filter {num(0.8, 1, lang)}', fib='Fibonacci', fibv=f'φ = {num(PHI, 3, lang)}',
                   psi=f'ψ = −{num(PHI - 1, 3, lang)}', arrow=f'z = e^{{sT}},  T = {num(T_S, 1, lang)}',
                   foot='crosses: poles;  dashed: the line Re s = −1 and its image, the circle of radius e^{−T}'),
        'sr': dict(title='Стабилни полови: лева полураван за s, јединични круг за z',
                   s='s-раван', z='z-раван', stable='стабилно', unstable='нестабилно',
                   osc='осцилатор', oscv='−1 ± 2i', cap='кондензатор', capv='−2', res='резонанција ±2i', stp='скок 0',
                   fil=f'филтер {num(0.8, 1, lang)}', fib='Фибоначи', fibv=f'φ = {num(PHI, 3, lang)}',
                   psi=f'ψ = −{num(PHI - 1, 3, lang)}', arrow=f'z = e^{{sT}},  T = {num(T_S, 1, lang)}',
                   foot='крстићи: полови;  испрекидано: права Re s = −1 и њена слика, круг полупречника e^{−T}'),
    }[lang]
    b = [text(270, 28, L['title'], WHITE, 14, 'middle', True)]

    def cross(p, color, size=4.2, width=2.0):
        return [line((p[0] - size, p[1] - size), (p[0] + size, p[1] + size), color, width),
                line((p[0] - size, p[1] + size), (p[0] + size, p[1] - size), color, width)]

    # ---- the s-plane: Re s from -3.3 to 1.2, Im s from -3 to 3
    cx, cy, u = 128, 160, 34.0
    S = lambda s: (cx + u * s.real, cy - u * s.imag)
    left, right, top, bot = cx - 3.3 * u, cx + 1.5 * u, cy - 3.0 * u, cy + 3.0 * u
    b.append(f'  <rect x="{left:.2f}" y="{top:.2f}" width="{cx - left:.2f}" height="{bot - top:.2f}" '
             f'fill="{BLUE}" fill-opacity="0.13" stroke="none"/>')
    b += [line((left, cy), (right, cy), GREY, 0.8, opacity=0.6), line((cx, top), (cx, bot), BLUE, 1.8)]
    b.append(line(S(complex(-1, -3)), S(complex(-1, 3)), GOLD, 1.1, dash='4 4'))
    poles_s = [(complex(-1, 2), PINK), (complex(-1, -2), PINK), (complex(-2, 0), WHITE),
               (complex(0, 2), GOLD), (complex(0, -2), GOLD), (complex(0, 0), GREY)]
    for s, col in poles_s:
        b += cross(S(s), col)
    b += [text(left, top - 7, L['s'], WHITE, 12, 'start', True),
          text(left + 4, bot - 6, L['stable'], BLUE, 11), text(cx + 5, bot - 6, L['unstable'], GREY, 11),
          text(left + 5, S(complex(-1, 2))[1] + 1, L['osc'], PINK, 10.5), text(left + 5, S(complex(-1, 2))[1] + 15, L['oscv'], PINK, 10.5),
          text(S(complex(-2, 0))[0], S(complex(-2, 0))[1] + 17, L['cap'], WHITE, 10.5, 'middle'),
          text(S(complex(-2, 0))[0], S(complex(-2, 0))[1] + 31, L['capv'], WHITE, 10.5, 'middle'),
          text(S(complex(0, 2))[0] + 7, S(complex(0, 2))[1] - 7, L['res'], GOLD, 10.5),
          text(S(0)[0] + 7, S(0)[1] + 14, L['stp'], GREY, 10.5)]
    # ---- the z-plane
    zx, zy, w = 406, 160, 62.0
    Z = lambda z: (zx + w * z.real, zy - w * z.imag)
    b.append(f'  <circle cx="{zx}" cy="{zy}" r="{w:.2f}" fill="{BLUE}" fill-opacity="0.13" stroke="{BLUE}" stroke-width="1.8"/>')
    b += [line((zx - 1.3 * w, zy), (zx + 2.0 * w, zy), GREY, 0.8, opacity=0.6),
          line((zx, zy - 1.3 * w), (zx, zy + 1.3 * w), GREY, 0.8, opacity=0.6)]
    rad = math.exp(-T_S)
    b.append(ring((zx, zy), w * rad, GOLD, 1.1, dash='4 4'))
    images = [(cmath.exp(s * T_S), col) for s, col in poles_s]
    for (s, _), (z, col) in zip(poles_s, images):
        assert (abs(z) < 1 - 1e-12) == (s.real < 0) and close(abs(z), math.exp(s.real * T_S))
        b += cross(Z(z), col)
    assert close(abs(images[0][0]), rad)                       # the oscillator's pair lies on the dashed circle
    for z, col in ((complex(0.8, 0), BLUE), (complex(PHI, 0), PURPLE), (complex(1 - PHI, 0), PURPLE)):
        b += cross(Z(z), col)
    assert abs(PHI) > 1 and abs(1 - PHI) < 1 and close(PHI * PHI - PHI - 1, 0.0)
    b += [text(zx - 1.3 * w, top - 7, L['z'], WHITE, 12, 'start', True),
          text(Z(images[0][0])[0] - 14, Z(images[0][0])[1] - 5, L['osc'], PINK, 10.5, 'end'),
          text(Z(complex(0.8, 0))[0] + 18, Z(complex(0.8, 0))[1] + 36, L['fil'], BLUE, 10.5),
          text(Z(complex(PHI, 0))[0] - 28, Z(complex(PHI, 0))[1] - 26, L['fib'], PURPLE, 10.5), text(Z(complex(PHI, 0))[0] - 28, Z(complex(PHI, 0))[1] - 12, L['fibv'], PURPLE, 10.5),
          text(Z(complex(1 - PHI, 0))[0] - 6, Z(complex(1 - PHI, 0))[1] + 19, L['psi'], PURPLE, 10.5),
          text(zx - 8, zy + w + 17, L['stable'], BLUE, 11, 'end')]
    # ---- the arrow between the planes
    p, q = (right + 22, cy - 0.9 * u), (zx - 1.3 * w - 8, cy - 0.9 * u)
    b += [line(p, q, WHITE, 1.2), head(p, q, WHITE), text((p[0] + q[0]) / 2 - 2, p[1] - 9, L['arrow'], WHITE, 11, 'middle')]
    b.append(text(270, 306, L['foot'], GREY, 10.5, 'middle'))
    write('laplace_z_planes', lang, b)


def main():
    ts = checks()
    for lang in ('en', 'sr'):
        fig_step(lang, ts)
        fig_planes(lang)
    print('all checks passed')


if __name__ == '__main__':
    main()
