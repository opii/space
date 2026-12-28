#!/usr/bin/env python3
"""Figures of lesson `lorentzian_geometry` (Lorentzian geometry).

  minkowski_plane   the Minkowski plane: the light cone, the hyperbolas t² − x² = 1 and
                       x² − t² = 1 with the points that the boosts of rapidity ln 2 and ln 4 move
                       along them, and the triangle of the twins, (5, 3) + (5, −3) = (10, 0)
  horizon_desitter  left: the observer of acceleration one on x² − t² = 1, the horizon t = x and
                       four light signals sent from x = 0; right: de Sitter's surface
                       x² + y² − t² = 1 drawn by its light rays, which are straight lines

The script also checks the numbers of the page: the reversed inequalities, the twins, the boosts,
the addition of velocities, the mirrors, the signature, the geodesics of de Sitter's surface, the
accelerated observer in units of years and light years, and the incomplete geodesic of the torus
of Clifton and Pohl.

Usage: python3 figures/lorentz.py <out_dir>
"""
import math
import random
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
LABELS = []   # (x0, x1, y0, y1, string) of every label of the figure being drawn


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
    plain = re.sub(r'[\^_]\{([^}]*)\}', r'\1', s)
    width = 0.62 * size * len(plain) * (1.06 if bold else 1.0)   # a generous estimate
    x0 = {'start': x, 'middle': x - width / 2, 'end': x - width}[anchor]
    LABELS.append((x0, x0 + width, y - size, y + 0.3 * size, s))
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def polyline(points, color, width, opacity=None, dash=None):
    d = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in points)
    o = (f' stroke-opacity="{opacity}"' if opacity else '') + (f' stroke-dasharray="{dash}"' if dash else '')
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    for x0, x1, y0, y1, s in LABELS:
        assert 2 <= x0 and x1 <= W - 2 and 2 <= y0 and y1 <= H - 2, (name, lang, s, x0, x1, y0, y1)
    for m in re.finditer(r'(?:M|L) (-?[\d.]+) (-?[\d.]+)', svg):
        assert 0 <= float(m.group(1)) <= W and 0 <= float(m.group(2)) <= H, (name, m.group(0))
    LABELS.clear()
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


# ---------------------------------------------------------------- the mathematics of the page

def form(u, v):
    """The Minkowski form, time first: u0 v0 - u1 v1 - ..."""
    return u[0] * v[0] - sum(a * b for a, b in zip(u[1:], v[1:]))


def tau(u):
    return math.sqrt(form(u, u))


def boost(eta):
    return [[math.cosh(eta), math.sinh(eta)], [math.sinh(eta), math.cosh(eta)]]


def mirror(a):
    return [[math.cosh(2 * a), -math.sinh(2 * a)], [math.sinh(2 * a), -math.cosh(2 * a)]]


def mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def app(X, u):
    return [X[0][0] * u[0] + X[0][1] * u[1], X[1][0] * u[0] + X[1][1] * u[1]]


def checks():
    rnd = random.Random(67)
    LN2 = math.log(2)
    # 1. the form x^2 + 4xy + y^2 = (x + 2y)^2 - 3y^2: signature (1, 1); eigenvalues 3 and -1
    for _ in range(20):
        x, y = rnd.uniform(-3, 3), rnd.uniform(-3, 3)
        assert close(x * x + 4 * x * y + y * y, (x + 2 * y) ** 2 - 3 * y * y)
    assert 1 * 1 - 2 * 2 == -3 and (3 + -1, 3 * -1) == (2, -3)
    # Sylvester in the plane: P^T eta P has a negative determinant for every invertible P
    for _ in range(200):
        a, b, c, d = (rnd.uniform(-2, 2) for _ in range(4))
        if abs(a * d - b * c) < 1e-3:
            continue
        g = [[a * a - c * c, a * b - c * d], [a * b - c * d, b * b - d * d]]
        assert close(g[0][0] * g[1][1] - g[0][1] ** 2, -(a * d - b * c) ** 2, 1e-9)
    # 2. reversed Cauchy-Schwarz and the reversed triangle inequality, in 1 + 1 and in 1 + 3
    def future(n):
        s = [rnd.uniform(-1, 1) for _ in range(n)]
        return [math.sqrt(sum(x * x for x in s)) + rnd.uniform(0.01, 2)] + s
    for n in (1, 3):
        for _ in range(2000):
            u, v = future(n), future(n)
            assert form(u, u) > 0 and form(v, v) > 0 and form(u, v) > 0
            assert form(u, v) ** 2 >= form(u, u) * form(v, v) - 1e-12
            w = [a + b for a, b in zip(u, v)]
            assert tau(w) >= tau(u) + tau(v) - 1e-12
    u, v = [5, 3], [5, -3]
    assert form(u, u) == 16 and form(v, v) == 16 and form(u, v) == 34
    assert tau(u) + tau(v) == 8 and tau([10, 0]) == 10
    assert Fr(34, 16) == Fr(17, 8) and close(math.cosh(2 * LN2), 17 / 8)
    assert 16 + 16 + 2 * 4 * 4 * Fr(17, 8) == 100
    assert close(1 / math.sqrt(1 - 0.6 ** 2), 1.25) and close(10 / 1.25, 8)
    # a curved way between the same events: three legs (2,1), (6,0), (2,-1)
    assert close(2 * math.sqrt(3) + 6, 9.4641, 1e-4) and 8 < 2 * math.sqrt(3) + 6 < 10
    # 3. boosts, rapidities, velocities, Doppler, mirrors
    for _ in range(50):
        a, b = rnd.uniform(-2, 2), rnd.uniform(-2, 2)
        u, v = [rnd.uniform(-3, 3) for _ in range(2)], [rnd.uniform(-3, 3) for _ in range(2)]
        assert close(form(app(boost(a), u), app(boost(a), v)), form(u, v), 1e-9)
        AB, C = mul(boost(a), boost(b)), boost(a + b)
        assert all(close(AB[i][j], C[i][j], 1e-9) for i in range(2) for j in range(2))
        MM, D = mul(mirror(b), mirror(a)), boost(2 * (b - a))
        assert all(close(MM[i][j], D[i][j], 1e-8) for i in range(2) for j in range(2))
        assert close(math.tanh(a + b), (math.tanh(a) + math.tanh(b)) / (1 + math.tanh(a) * math.tanh(b)))
        assert close(form([math.cosh(a), math.sinh(a)], [math.cosh(b), math.sinh(b)]), math.cosh(a - b))
        w = app(boost(a), u)
        assert close(w[0] + w[1], math.exp(a) * (u[0] + u[1]), 1e-9)
        assert close(w[0] - w[1], math.exp(-a) * (u[0] - u[1]), 1e-9)
    assert close(math.atanh(0.6), LN2) and close(math.cosh(LN2), 1.25) and close(math.sinh(LN2), 0.75)
    assert (Fr(3, 5) + Fr(3, 5)) / (1 + Fr(3, 5) ** 2) == Fr(15, 17)
    assert close(math.tanh(2 * LN2), 15 / 17) and close(math.sqrt((1 + 0.6) / (1 - 0.6)), 2)
    assert close(math.cosh(2 * LN2), 17 / 8) and close(math.sinh(2 * LN2), 15 / 8)
    # mirrors of the rapidities 0 and (ln 2)/2 give the boost of the rapidity ln 2
    M = mul(mirror(LN2 / 2), mirror(0))
    assert close(M[0][0], 1.25) and close(M[0][1], 0.75)
    # dimensions: O(1, 3) has dimension 6, O(1, n - 1) has n(n - 1)/2
    assert 4 * 3 // 2 == 6 and 3 + 3 == 6 and 2 * 1 // 2 == 1
    # 4. de Sitter's surface -t^2 + x^2 + y^2 = 1, vectors (t, x, y), form t^2 - x^2 - y^2 = -1
    p = [0.0, 1.0, 0.0]
    for s in (-1.3, -0.4, 0.0, 0.7, 2.0):
        v = [1.0, 0.0, 0.0]                      # timelike unit, orthogonal to p
        x = [math.cosh(s) * a + math.sinh(s) * b for a, b in zip(p, v)]
        assert close(form(x, x), -1) and close(form(p, x), -math.cosh(s))
        wv = [0.0, 0.0, 1.0]                     # spacelike unit, orthogonal to p
        x = [math.cos(s) * a + math.sin(s) * b for a, b in zip(p, wv)]
        assert close(form(x, x), -1) and close(form(p, x), -math.cos(s))
        nv = [1.0, 0.0, 1.0]                     # null, orthogonal to p
        x = [a + s * b for a, b in zip(p, nv)]
        assert close(form(nv, nv), 0) and close(form(x, x), -1) and close(form(p, x), -1)
    q = [math.sqrt(3), -2.0, 0.0]
    assert close(form(q, q), -1) and close(form(p, q), 2) and form(p, q) > 1
    # the hyperbolic plane t^2 - x^2 - y^2 = 1: geodesic and distance
    o, e = [1.0, 0.0, 0.0], [0.0, 1.0, 0.0]
    x = [math.cosh(LN2) * a + math.sinh(LN2) * b for a, b in zip(o, e)]
    assert close(form(x, x), 1) and close(math.acosh(form(o, x)), LN2) and close(x[0], 1.25)
    # 5. the accelerated observer x^2 - t^2 = 1 and signals from x = 0 at the time t0
    for t0, eta in ((-1.0, 0.0), (-0.5, LN2), (-0.25, 2 * LN2)):
        t = (t0 * t0 - 1) / (2 * t0)
        x = t - t0
        assert close(x * x - t * t, 1) and x > 0 and close(t + x, -1 / t0)
        assert close(math.asinh(t), eta) and close(-math.log(-t0), eta)
    assert ((-0.5) ** 2 - 1) / (2 * -0.5) == 0.75 and ((-0.25) ** 2 - 1) / (2 * -0.25) == 1.875
    t0 = 0.3
    t = (t0 * t0 - 1) / (2 * t0)
    assert t + (t - t0) < 0          # the other branch: never arrives
    c, g, year = 299792458.0, 9.80665, 365.25 * 86400
    L = c / g / year                 # the distance 1/a in light years, and the time in years
    print('c/g =', round(c / g), 's =', round(L, 4), 'years; horizon', round(L, 3), 'light years behind')
    assert close(L, 0.969, 5e-4)
    print('rapidity 3: own time', round(3 * L, 2), 'yr, time at home', round(L * math.sinh(3), 2),
          'yr, distance', round(L * (math.cosh(3) - 1), 2), 'ly, speed', round(math.tanh(3), 4))
    assert close(3 * L, 2.91, 5e-3) and close(L * math.sinh(3), 9.70, 5e-3)
    assert close(L * (math.cosh(3) - 1), 8.78, 5e-3) and close(math.tanh(3), 0.9951, 5e-5)
    # the torus of Clifton and Pohl: g = 2 du dv/(u^2 + v^2); on v = 0 the geodesic equation is
    # u'' = (2/u) u'^2, solved by u = 1/(1 - t), which leaves every compact set as t -> 1
    for t in (0.0, 0.3, 0.9, 0.99):
        u, du, ddu = 1 / (1 - t), 1 / (1 - t) ** 2, 2 / (1 - t) ** 3
        assert close(ddu, 2 / u * du * du, 1e-6 * ddu)
    # (u, v) -> (2u, 2v) is an isometry: 2 (2du)(2dv)/(4u^2 + 4v^2) = 2 du dv/(u^2 + v^2)
    assert Fr(2 * 2 * 2, 4) == 2
    # laps around the torus before t: log2 u = -log2(1 - t)
    assert close(-math.log2(1 - 0.999), 9.966, 1e-3)
    # Euler characteristics: sphere 2, torus 0
    assert 2 - 2 * 0 == 2 and 2 - 2 * 1 == 0


# ---------------------------------------------------------------- figure 1

def fig_plane(lang):
    T = {'en': 'The Minkowski plane', 'sr': 'Раван Минковског'}[lang]
    T2 = {'en': 'The twins', 'sr': 'Близанци'}[lang]
    CONE = {'en': 'light', 'sr': 'светлост'}[lang]
    TL = {'en': 'timelike', 'sr': 'временски'}[lang]
    SL = {'en': 'spacelike', 'sr': 'просторни'}[lang]
    cx, cy, S, R = 172, 172, 54, 2.3
    P = lambda t, x: (cx + S * x, cy - S * t)
    b = [text(cx, 28, T, WHITE, 15, 'middle', True)]
    b.append(line(P(0, -R), P(0, R), GREY, 1))
    b.append(line(P(-R, 0), P(R, 0), GREY, 1))
    b.append(text(cx + 7, cy - S * R + 6, 't', GREY, 12))
    b.append(text(cx + S * R + 5, cy + 4, 'x', GREY, 12))
    for sgn in (1, -1):
        b.append(line(P(-R, -sgn * R), P(R, sgn * R), GOLD, 1.3, '5 4'))
    ss = [-1.5 + 3 * k / 120 for k in range(121)]
    clip = lambda pts: [q for q in pts if abs(q[0] - cx) <= S * R + 0.01 and abs(q[1] - cy) <= S * R + 0.01]
    for sgn in (1, -1):
        b.append(polyline(clip([P(sgn * math.cosh(s), math.sinh(s)) for s in ss]), BLUE, 2))
        b.append(polyline(clip([P(math.sinh(s), sgn * math.cosh(s)) for s in ss]), PINK, 2))
    ln2 = math.log(2)
    for k, lab in ((0, 'η = 0'), (1, 'ln 2'), (2, 'ln 4')):
        e = k * ln2
        b.append(line(P(0, 0), P(math.cosh(e), math.sinh(e)), BLUE, 0.9, None, 0.55))
        b.append(dot(P(math.cosh(e), math.sinh(e)), 3.6, WHITE if k == 0 else BLUE))
        b.append(dot(P(math.sinh(e), math.cosh(e)), 3.6, WHITE if k == 0 else PINK))
        q = P(math.cosh(e), math.sinh(e))
        if k == 0:
            b.append(text(q[0] + 8, q[1] + 17, lab, WHITE, 10.5))
        else:
            b.append(text(q[0] - 7, q[1] - 7, lab, WHITE, 10.5, 'end'))
    b.append(text(cx - 48, cy - S * 1.93, 't^{2} − x^{2} = 1', BLUE, 12, 'middle', True))
    b.append(text(cx + S * 1.22, cy + 28, 'x^{2} − t^{2} = 1', PINK, 12, 'start', True))
    b.append(text(cx - S * R - 4, 312, CONE, GOLD, 11, 'start'))
    b.append(text(cx + 6, cy + S * 1.95, TL, GREY, 11))
    b.append(text(cx - S * 2.25, cy - 8, SL, GREY, 11))
    # the twins
    X0, Y0, U = 418, 288, 22.5
    Q = lambda t, x: (X0 + U * x, Y0 - U * t)
    b.append(text(455, 28, T2, WHITE, 15, 'middle', True))
    b.append(line(Q(0, 0), Q(3.4, 3.4), GOLD, 1, '4 4', 0.7))
    b.append(line(Q(10, 0), Q(6.6, 3.4), GOLD, 1, '4 4', 0.7))
    b.append(line(Q(0, 0), Q(10, 0), WHITE, 2.2))
    b.append(polyline([Q(0, 0), Q(5, 3), Q(10, 0)], BLUE, 2.2))
    for t, x in ((0, 0), (5, 3), (10, 0)):
        b.append(dot(Q(t, x), 3.4, WHITE))
    b.append(text(X0 - 9, Y0 - U * 5 + 5, '10', WHITE, 14, 'end', True))
    b.append(text(Q(2.5, 1.5)[0] + 9, Q(2.5, 1.5)[1] + 9, '4', BLUE, 14, 'start', True))
    b.append(text(Q(7.5, 1.5)[0] + 9, Q(7.5, 1.5)[1] + 1, '4', BLUE, 14, 'start', True))
    b.append(text(Q(5, 3)[0] + 7, Q(5, 3)[1] + 4, '(5, 3)', GREY, 11))
    b.append(text(X0 - 9, Y0 + 4, '(0, 0)', GREY, 11, 'end'))
    b.append(text(X0 - 9, Y0 - U * 10 + 4, '(10, 0)', GREY, 11, 'end'))
    b.append(text(455, 306, '4 + 4 &lt; 10', GOLD, 13, 'middle', True))
    return b


# ---------------------------------------------------------------- figure 2

def fig_horizon(lang):
    T = {'en': 'Acceleration and its horizon', 'sr': 'Убрзање и његов хоризонт'}[lang]
    T2 = {'en': 'de Sitter: straight light rays', 'sr': 'Де Ситер: зраци су праве'}[lang]
    NEVER = {'en': 'never arrives', 'sr': 'никад не стиже'}[lang]
    HOR = {'en': 'horizon t = x', 'sr': 'хоризонт t = x'}[lang]
    cx, cy, S = 38, 178, 56
    P = lambda t, x: (cx + S * x, cy - S * t)
    b = [text(142, 28, T, WHITE, 13, 'middle', True)]
    b.append(line(P(-2.15, 0), P(2.25, 0), WHITE, 1.6))
    b.append(line(P(0, 0), P(0, 3.9), GREY, 1))
    b.append(text(P(2.25, 0)[0] - 12, P(2.25, 0)[1] + 9, 't', GREY, 12))
    b.append(text(P(0, 3.9)[0] + 4, P(0, 3.9)[1] + 4, 'x', GREY, 12))
    b.append(line(P(0, 0), P(2.25, 2.25), GOLD, 1.5, '5 4'))
    b.append(line(P(0, 0), P(-2.15, 2.15), GOLD, 1, '5 4', 0.6))
    ss = [-1.42 + 2.9 * k / 100 for k in range(101)]
    b.append(polyline([P(math.sinh(s), math.cosh(s)) for s in ss], PINK, 2.3))
    for t0, lab in ((-1.0, 'τ = 0'), (-0.5, 'ln 2'), (-0.25, 'ln 4')):
        t = (t0 * t0 - 1) / (2 * t0)
        b.append(line(P(t0, 0), P(t, t - t0), BLUE, 1.4))
        b.append(dot(P(t0, 0), 2.6, BLUE))
        b.append(dot(P(t, t - t0), 3.6, WHITE))
        q = P(t, t - t0)
        b.append(text(q[0] + 9, q[1] + (12 if t0 > -0.3 else -7 if t0 == -1.0 else 5), lab, WHITE, 11))
    b.append(line(P(0.45, 0), P(2.25, 1.8), GREY, 1.4, '2 4'))
    b.append(dot(P(0.45, 0), 2.6, GREY))
    b.append(text(122, 64, NEVER, GREY, 11, 'end'))
    b.append(text(184, 60, HOR, GOLD, 11, 'start'))
    b.append(text(P(-1.25, 2.3)[0], P(-1.25, 2.3)[1], 'x^{2} − t^{2} = 1', PINK, 12, 'start', True))
    # de Sitter's surface by its two families of lines
    b.append(text(408, 28, T2, WHITE, 13, 'middle', True))
    ox, oy, U, beta, smax = 408, 176, 50, math.radians(22), 1.25
    D = lambda t, x, y: (ox + U * x, oy - U * (t * math.cos(beta) + y * math.sin(beta)))
    n = 28
    for k in range(n):
        ph = 2 * math.pi * k / n
        for sgn, col in ((1, BLUE), (-1, PURPLE)):
            a = D(-smax, math.cos(ph) + sgn * smax * math.sin(ph), math.sin(ph) - sgn * smax * math.cos(ph))
            z = D(smax, math.cos(ph) - sgn * smax * math.sin(ph), math.sin(ph) + sgn * smax * math.cos(ph))
            b.append(line(a, z, col, 0.8, None, 0.6))
    b.append(polyline([D(0, math.cos(2 * math.pi * k / 90), math.sin(2 * math.pi * k / 90)) for k in range(91)], GOLD, 2))
    hs = [-math.asinh(smax) + 2 * math.asinh(smax) * k / 60 for k in range(61)]
    b.append(polyline([D(math.sinh(s), math.cosh(s) * math.cos(-0.9), math.cosh(s) * math.sin(-0.9)) for s in hs], PINK, 2.3))
    b.append(text(408, 292, 'x^{2} + y^{2} − t^{2} = 1', WHITE, 12, 'middle', True))
    b.append(text(408, 309, {'en': 'gold: closed, 2π · pink: a clock', 'sr': 'жуто: затворена, 2π · ружичасто: сат'}[lang], GREY, 10.5, 'middle'))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('minkowski_plane', lang, fig_plane(lang))
        write('horizon_desitter', lang, fig_horizon(lang))
    print('all checks passed')


if __name__ == '__main__':
    main()
