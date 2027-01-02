#!/usr/bin/env python3
"""Figures of lesson `hull_form_fair_lines_waves` (the form of a hull).

  fair_lines      two ways round one corner with their curvature combs: a line, a circular arc and a line
                  (the curvature jumps) against a uniform cubic B-spline (the curvature is continuous)
  kelvin_circles  the two circles behind Kelvin's angle: where the phase of a wave would be, and where
                  its energy is, with the tangent from the ship
  kelvin_wake     the crests of the stationary waves behind a ship and the wedge that holds them

The script also checks every number of the page.

Usage: python3 figures/hull_form.py <out_dir>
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


def circle(c, r, color, width, dash=None):
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <circle cx="{c[0]:.2f}" cy="{c[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" stroke-width="{width}"{extra}/>'


G0 = 9.80665            # standard gravity, m/s^2
KNOT = 1852 / 3600      # m/s
FOOT = 0.3048           # m
RHO = 1025.0            # sea water, kg/m^3


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + i * h)
    return s * h / 3


def bezier3(P, t):
    b = ((1 - t) ** 3, 3 * (1 - t) ** 2 * t, 3 * (1 - t) * t ** 2, t ** 3)
    return (sum(b[i] * P[i][0] for i in range(4)), sum(b[i] * P[i][1] for i in range(4)))


def bspline_basis(t):
    return ((1 - t) ** 3 / 6, (3 * t ** 3 - 6 * t ** 2 + 4) / 6, (-3 * t ** 3 + 3 * t ** 2 + 3 * t + 1) / 6, t ** 3 / 6)


def bspline_d1(t):
    return (-(1 - t) ** 2 / 2, (3 * t ** 2 - 4 * t) / 2, (-3 * t ** 2 + 2 * t + 1) / 2, t ** 2 / 2)


def bspline_d2(t):
    return (1 - t, 3 * t - 2, -3 * t + 1, t)


def spline_point(P, u):
    """Point, first and second derivative of the uniform cubic B-spline with control points P at u in [0, len(P)-3]."""
    i = min(int(u), len(P) - 4)
    t = u - i
    res = []
    for basis in (bspline_basis, bspline_d1, bspline_d2):
        b = basis(t)
        res.append((sum(b[j] * P[i + j][0] for j in range(4)), sum(b[j] * P[i + j][1] for j in range(4))))
    return res


def curvature(d1, d2):
    return (d1[0] * d2[1] - d1[1] * d2[0]) / math.hypot(*d1) ** 3


CTRL = [(-1.0, 0.0), (-0.5, 0.0), (0.0, 0.0), (0.55, 0.0), (1.0, 0.45), (1.0, 1.0), (1.0, 1.5), (1.0, 2.0)]


def checks():
    K = {}
    # --- form coefficients of the parabolic hull y = (B/2)(1 - xi^2)(1 - zeta^2) -------------------
    i1 = simpson(lambda x: 1 - x * x, -1, 1)
    i3 = simpson(lambda x: (1 - x * x) ** 3, -1, 1)
    assert close(i1, 4 / 3) and close(i3, 32 / 35)
    assert close(simpson(lambda z: 1 - z * z, 0, 1), 2 / 3) and close(simpson(lambda z: z * (1 - z * z), 0, 1), 1 / 4)
    L, B, T = 100.0, 10.0, 5.0
    alpha = i1 / 2                      # waterplane area / (L B)
    beta = 2 / 3                        # midship section / (B T)
    delta = alpha * beta                # block coefficient
    assert close(alpha, 2 / 3) and close(delta, 4 / 9) and close(delta / beta, 2 / 3)
    V = delta * L * B * T
    assert abs(V - 2222.2) < 0.05
    Ix = (2 / 3) * (B / 2) ** 3 * (L / 2) * i3
    assert close(Ix, 4 / 105 * B ** 3 * L)
    BM = Ix / V
    assert close(BM, 3 * B * B / (35 * T)) and abs(BM - 1.714) < 5e-4
    KB = T - (1 / 4) / (2 / 3) * T
    assert close(KB, 5 * T / 8) and close(KB, 3.125)
    assert abs(B * B / (12 * T) - 1.667) < 5e-4
    assert abs(V * 1.025 - 2278) < 0.5          # tonnes of sea water
    # --- a cubic Bezier quarter circle ------------------------------------------------------------
    k = 4 * (math.sqrt(2) - 1) / 3
    assert abs(k - 0.55228) < 5e-6
    P = [(1, 0), (1, k), (k, 1), (0, 1)]
    rmax = max(math.hypot(*bezier3(P, i / 20000)) for i in range(20001))
    rmin = min(math.hypot(*bezier3(P, i / 20000)) for i in range(20001))
    assert abs(rmax - 1.000273) < 1e-6 and abs(rmin - 1) < 1e-12
    assert close(math.hypot(*bezier3(P, 0.5)), 1)
    kap0 = (2 / 3) * (1 - k) / k ** 2
    assert abs(kap0 - 0.9786) < 5e-5
    # curvature at the end of a Bezier curve, against a numerical derivative
    h = 1e-5
    p0, p1, p2 = bezier3(P, 0), bezier3(P, h), bezier3(P, 2 * h)
    d1 = ((p1[0] - p0[0]) / h, (p1[1] - p0[1]) / h)
    d2 = ((p2[0] - 2 * p1[0] + p0[0]) / h ** 2, (p2[1] - 2 * p1[1] + p0[1]) / h ** 2)
    assert abs(curvature(d1, d2) - kap0) < 1e-3
    # --- the uniform cubic B-spline ----------------------------------------------------------------
    for t in (0.0, 0.3, 1.0):
        assert close(sum(bspline_basis(t)), 1) and abs(sum(bspline_d1(t))) < 1e-12
    b0, b1 = bspline_basis(0), bspline_basis(1)
    assert b0 == (1 / 6, 4 / 6, 1 / 6, 0) and all(close(b1[j + 1], b0[j]) for j in range(3)) and b1[0] == 0
    for f in (bspline_d1, bspline_d2):
        a0, a1 = f(0), f(1)
        assert all(close(a1[j + 1], a0[j]) for j in range(3)) and a1[0] == 0 and a0[3] == 0
    assert bspline_d1(0) == (-0.5, 0, 0.5, 0) and bspline_d2(0) == (1, -2, 1, 0)
    kmax = max(abs(curvature(*spline_point(CTRL, u / 400 * 5)[1:])) for u in range(2001))
    K['kmax'] = kmax
    # --- the rational quarter circle ---------------------------------------------------------------
    w1 = math.sqrt(2) / 2
    for i in range(0, 101):
        t = i / 100
        a, b, c = (1 - t) ** 2, t * t, 2 * w1 * t * (1 - t)
        X, Y, Wt = a + c, c + b, a + b + c
        assert abs(X * X + Y * Y - Wt * Wt) < 1e-14 and abs((X / Wt) ** 2 + (Y / Wt) ** 2 - 1) < 1e-14
    assert close((0.25 + w1 / 2) / (0.5 + w1 / 2), math.sqrt(2) / 2)
    # the angle reached at t = 1/4 is not a quarter of the right angle
    t = 0.25
    a, b, c = (1 - t) ** 2, t * t, 2 * w1 * t * (1 - t)
    ang = math.degrees(math.atan2(c + b, a + c))
    assert abs(ang - 21.6) < 0.05
    # --- plates: the cap of a sphere, the cone ------------------------------------------------------
    x = 1.0 / 10.0
    strain = 1 - math.sin(x) / x
    assert abs(strain - 0.0016658) < 5e-8 and abs(x * x / 6 - 0.0016667) < 5e-8
    assert abs(235e6 / 210e9 - 0.001119) < 5e-7
    assert abs(strain / (235e6 / 210e9) - 1.49) < 0.005
    a_lim = 10 * math.sqrt(6 * 235e6 / 210e9)
    assert abs(a_lim - 0.819) < 5e-4
    assert abs(2 * math.pi * 10 * math.sin(0.1) - 6.2727) < 5e-5 and abs(2 * math.pi - 6.2832) < 5e-5
    assert abs((2 * math.pi - 2 * math.pi * 10 * math.sin(0.1)) * 1000 - 10.47) < 0.01       # mm
    assert close(360 * math.sin(math.radians(30)), 180)
    # hyperboloid of one sheet: det(c', d, d') = -1
    for u in (0.0, 0.7, 2.0):
        s, c = math.sin(u), math.cos(u)
        cp, d, dp = (-s, c, 0), (-s, c, 1), (-c, -s, 0)
        det = (cp[0] * (d[1] * dp[2] - d[2] * dp[1]) - cp[1] * (d[0] * dp[2] - d[2] * dp[0])
               + cp[2] * (d[0] * dp[1] - d[1] * dp[0]))
        assert close(det, -1)
    # --- pressure across a streamline ---------------------------------------------------------------
    v, Rb = 8.0, 2.0
    grad = RHO * v * v / Rb
    assert close(grad, 32800) and abs(grad / 101325 - 0.324) < 5e-4
    assert abs(v / KNOT - 15.55) < 0.005
    assert abs(0.5 * RHO * v * v - 32800) < 1e-9          # the stagnation pressure, by coincidence of R = 2 m
    # --- waves on deep water ------------------------------------------------------------------------
    lam = 100.0
    c = math.sqrt(G0 * lam / (2 * math.pi))
    assert abs(c - 12.493) < 5e-4 and abs(c / KNOT - 24.28) < 0.005 and abs(lam / c - 8.00) < 0.005
    assert abs(c / 2 - 6.25) < 0.005
    fr = 1 / math.sqrt(2 * math.pi)
    assert abs(fr - 0.3989) < 5e-5
    coef = math.sqrt(G0 * FOOT / (2 * math.pi)) / KNOT
    assert abs(coef - 1.3407) < 5e-5
    Lw = 9.0
    vh = math.sqrt(G0 * Lw / (2 * math.pi))
    assert abs(vh - 3.748) < 5e-4 and abs(vh / KNOT - 7.29) < 0.005 and abs(Lw / FOOT - 29.53) < 0.005
    assert abs(coef * math.sqrt(Lw / FOOT) - vh / KNOT) < 1e-9
    Ls, vs = 150.0, 20 * KNOT
    assert abs(vs - 10.289) < 5e-4 and abs(vs / math.sqrt(G0 * Ls) - 0.268) < 5e-4
    assert close(Ls / 25, 6.0) and abs(vs / 5 - 2.058) < 5e-4
    assert abs(2 * math.pi * vs ** 2 / G0 - 67.8) < 0.05
    # --- Kelvin's angle -----------------------------------------------------------------------------
    psi = math.asin(1 / 3)
    assert abs(math.degrees(psi) - 19.4712) < 5e-5 and close(math.tan(psi), 1 / (2 * math.sqrt(2)))
    assert abs(2 * math.degrees(psi) - 38.94) < 0.005
    th = math.atan(1 / math.sqrt(2))
    assert abs(math.degrees(th) - 35.264) < 5e-4 and close(math.cos(th) ** 2, 2 / 3)
    assert abs(90 - math.degrees(th) - 54.74) < 0.005
    assert close(math.cos(2 * th), 1 / 3)
    best = 0
    for i in range(1, 9000):
        a = math.radians(i / 100)
        s, co = math.sin(a), math.cos(a)
        assert 2 * math.sqrt(2) * s * co <= 1 + s * s + 1e-12
        best = max(best, s * co / (1 + s * s))
        # the point reached by the energy lies on the circle of centre 3/4 and radius 1/4 (seen from the ship)
        X, Y = 1 - co * co / 2, s * co / 2
        assert close(math.hypot(X - 0.75, Y), 0.25)
    assert abs(best - math.tan(psi)) < 1e-7
    # --- wave resistance, two waves -----------------------------------------------------------------
    amp, width, vship = 0.5, 20.0, 10.0
    R = 0.25 * RHO * G0 * amp ** 2 * width
    assert abs(R - 12565) < 1 and abs(R * vship / 1000 - 125.6) < 0.06
    assert close((1 - 0.6) ** 2, 0.16)
    assert close(1 + 0.36 + 2 * 0.6 * math.cos(math.radians(150)), 0.32077, 1e-4)
    for n, val in ((0, 0.564), (1, 0.326), (2, 0.252)):
        assert abs(1 / math.sqrt(math.pi * (2 * n + 1)) - val) < 5e-4
    for n, val in ((1, 0.399), (2, 0.282), (3, 0.230)):
        assert abs(1 / math.sqrt(2 * math.pi * n) - val) < 5e-4
    # exercises
    assert abs(math.sqrt(G0 * 200 / (2 * math.pi)) / KNOT - 34.3) < 0.05
    assert abs(1 - math.sin(0.05) / 0.05 - 0.000417) < 5e-7
    assert close(2 * math.pi * 6 ** 2 / G0, 23.06, 1e-3) and close(2 / 3 * 2 * math.pi * 36 / G0, 15.38, 1e-3)
    assert abs(RHO * 36 / 0.5 - 73800) < 1e-6
    return K


def fig_fair(lang, K):
    L = {'en': dict(title='Two ways round a corner, with their combs of curvature',
                    a='line, arc, line', a2='tangent continuous', a3='the curvature jumps',
                    b='cubic B-spline', b2='second derivative continuous', b3='the curvature is continuous',
                    note='The comb: at each point a tooth along the normal, of length proportional to κ.'),
         'sr': dict(title='Два пута око угла, са чешљевима кривине',
                    a='права, лук, права', a2='тангента непрекидна', a3='кривина скаче',
                    b='кубни B-сплајн', b2='други извод непрекидан', b3='кривина је непрекидна',
                    note='Чешаљ: у свакој тачки зубац дуж нормале, дужине сразмерне κ.')}[lang]
    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    sc, comb = 62.0, 34.0

    def panel(ox, oy, pts_fn, n, color):
        pts, teeth = [], []
        for i in range(n + 1):
            (x, y), kap, (nx, ny) = pts_fn(i / n)
            p = (ox + sc * x, oy - sc * y)
            pts.append(p)
            q = (p[0] + comb * kap * nx, p[1] - comb * kap * ny)
            teeth.append((p, q))
        for i, (p, q) in enumerate(teeth):
            if i % 3 == 0:
                out.append(line(p, q, color, 0.8, opacity=0.75))
        out.append(path([q for _, q in teeth], color, 1.2))
        out.append(path(pts, WHITE, 2.4))

    def arc_curve(s):
        # a line of length 1, a quarter circle of radius 1, a line of length 1: parameter by arclength
        tot = 2 + math.pi / 2
        d = s * tot
        if d <= 1:
            return (-1 + d, 0.0), 0.0, (0.0, -1.0)
        if d <= 1 + math.pi / 2:
            a = d - 1
            return (math.sin(a), 1 - math.cos(a)), 1.0, (math.sin(a), -math.cos(a))
        return (1.0, 1 + d - 1 - math.pi / 2), 0.0, (1.0, 0.0)

    def spl_curve(s):
        p, d1, d2 = spline_point(CTRL, s * 5)
        kap = curvature(d1, d2)
        sp = math.hypot(*d1)
        return p, kap, (d1[1] / sp, -d1[0] / sp)

    panel(100, 236, arc_curve, 240, PINK)
    panel(370, 236, spl_curve, 240, BLUE)
    for c in CTRL:
        out.append(dot((370 + sc * c[0], 236 - sc * c[1]), 2.2, GOLD))
    out.append(path([(370 + sc * c[0], 236 - sc * c[1]) for c in CTRL], GOLD, 0.8, '3 3', 0.7))
    out.append(text(30, 62, L['a'], PINK, 12.5, bold=True))
    out.append(text(30, 80, L['a2'], GREY, 11))
    out.append(text(30, 96, L['a3'], PINK, 11))
    out.append(text(292, 62, L['b'], BLUE, 12.5, bold=True))
    out.append(text(292, 80, L['b2'], GREY, 11))
    out.append(text(292, 96, L['b3'], BLUE, 11))
    out.append(text(270, 304, L['note'], GREY, 11, 'middle'))
    out.append('</svg>')
    write('fair_lines', lang, out)


def fig_circles(lang):
    L = {'en': dict(title="Kelvin's angle from two circles", p='P: the ship, a time t ago', s='S: the ship now',
                    big='where the phase would be', small='where the energy is', tan='sin ψ = 1/3,  ψ = 19.47°',
                    note='Phase: the circle on the diameter PS (Thales). Energy: half as far from P.'),
         'sr': dict(title='Келвинов угао из два круга', p='P: брод пре времена t', s='S: брод сада',
                    big='где би била фаза', small='где је енергија', tan='sin ψ = 1/3,  ψ = 19,47°',
                    note='Фаза: круг над пречником PS (Талес). Енергија: упола ближе тачки P.')}[lang]
    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    Px, Sx, y0 = 150.0, 380.0, 172.0
    d = Sx - Px
    P, S = (Px, y0), (Sx, y0)
    out.append(line((Px - 40, y0), (Sx + 60, y0), GREY, 1, '2 3'))
    out.append(circle((Px + d / 2, y0), d / 2, PURPLE, 1.3, '5 4'))
    out.append(circle((Px + d / 4, y0), d / 4, BLUE, 2))
    th = math.radians(50)
    Q = (Px + d * math.cos(th) * math.cos(th), y0 - d * math.cos(th) * math.sin(th))
    Mq = ((Px + Q[0]) / 2, (y0 + Q[1]) / 2)
    out.append(line(P, Q, PURPLE, 1.3))
    out.append(line(Q, S, PURPLE, 1, '3 3'))
    out.append(dot(Q, 3, PURPLE))
    out.append(dot(Mq, 3.4, BLUE))
    # the tangent from S to the small circle (both sides)
    th0 = math.atan(1 / math.sqrt(2))
    for sg in (1, -1):
        Tt = (Px + d / 2 * math.cos(th0) ** 2, y0 - sg * d / 2 * math.cos(th0) * math.sin(th0))
        ext = (S[0] + 1.32 * (Tt[0] - S[0]), S[1] + 1.32 * (Tt[1] - S[1]))
        out.append(line(S, ext, GOLD, 1.8))
        out.append(dot(Tt, 3, GOLD))
    C = (Px + d / 4, y0)
    Tt = (Px + d / 2 * math.cos(th0) ** 2, y0 - d / 2 * math.cos(th0) * math.sin(th0))
    out.append(line(C, Tt, BLUE, 1, '3 3'))
    out.append(dot(C, 2.4, BLUE))
    out.append(dot(P, 3.4, WHITE))
    out.append(dot(S, 3.4, WHITE))
    # the angle psi at S
    psi = math.asin(1 / 3)
    arc = [(Sx - 52 * math.cos(a), y0 - 52 * math.sin(a)) for a in [psi * i / 20 for i in range(21)]]
    out.append(path(arc, GOLD, 1.2))
    out.append(text(Sx - 58, y0 - 6, 'ψ', GOLD, 13, 'end', True))
    out.append(text(Px - 4, y0 + 18, 'P', WHITE, 13, 'end', True))
    out.append(text(Sx + 6, y0 + 18, 'S', WHITE, 13, bold=True))
    out.append(text(Q[0] + 8, Q[1] - 6, 'Q', PURPLE, 12.5, bold=True))
    out.append(text(Mq[0] - 9, Mq[1] - 6, 'Q/2', BLUE, 11.5, 'end', True))
    out.append(text(C[0], y0 + 17, 'C', BLUE, 12, 'middle', True))
    out.append(text(24, 50, L['p'], WHITE, 11))
    out.append(text(516, 50, L['s'], WHITE, 11, 'end'))
    out.append(text(24, 68, L['big'], PURPLE, 11.5, bold=True))
    out.append(text(24, 86, L['small'], BLUE, 11.5, bold=True))
    out.append(text(516, 68, L['tan'], GOLD, 12, 'end', True))
    out.append(text(270, 306, L['note'], GREY, 10.8, 'middle'))
    out.append('</svg>')
    write('kelvin_circles', lang, out)


def fig_wake(lang):
    L = {'en': dict(title='The waves behind a ship: every crest stays inside one wedge',
                    tr='transverse waves', dv='diverging waves', wedge='half-angle 19.47°', cusp='cusps on the edge',
                    note='Crests of equal phase: X = A cos θ (1 − ½ cos²θ), Y = ½ A cos²θ sin θ.'),
         'sr': dict(title='Таласи иза брода: сваки брег остаје у истом клину',
                    tr='попречни таласи', dv='разилазни таласи', wedge='полуугао 19,47°', cusp='шиљци на ивици',
                    note='Брегови једнаке фазе: X = A cos θ (1 − ½ cos²θ), Y = ½ A cos²θ sin θ.')}[lang]
    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    Sx, y0, unit = 512.0, 166.0, 62.0
    psi = math.asin(1 / 3)
    far = 335.0
    for sg in (1, -1):
        out.append(line((Sx, y0), (Sx - far, y0 - sg * far * math.tan(psi)), GOLD, 1.3, '5 4'))
    for n in range(1, 13):
        A = n * unit * 2
        pts = []
        for i in range(-300, 301):
            th = math.radians(i * 0.2995)
            c, s = math.cos(th), math.sin(th)
            X, Y = A * c * (1 - c * c / 2), A / 2 * c * c * s
            pts.append((Sx - X, y0 - Y))
        # split at the two cusps: transverse part |θ| < θ0, diverging parts beyond
        th0 = math.atan(1 / math.sqrt(2))
        seg_t = [p for i, p in zip(range(-300, 301), pts) if abs(math.radians(i * 0.2995)) <= th0 and p[0] > Sx - far]
        if n * unit > far:
            seg_t = []
        seg_u = [p for i, p in zip(range(-300, 301), pts) if math.radians(i * 0.2995) >= th0 and p[0] > Sx - far]
        seg_l = [p for i, p in zip(range(-300, 301), pts) if math.radians(i * 0.2995) <= -th0 and p[0] > Sx - far]
        if len(seg_t) > 1:
            out.append(path(seg_t, BLUE, 1.7))
        for seg in (seg_u, seg_l):
            if len(seg) > 1:
                out.append(path(seg, PINK, 1.3))
    # the ship
    out.append(poly([(Sx + 14, y0), (Sx + 4, y0 - 5), (Sx - 14, y0 - 5), (Sx - 14, y0 + 5), (Sx + 4, y0 + 5)], WHITE, WHITE, 1, 0.9))
    arc = [(Sx - 300 * math.cos(a), y0 - 300 * math.sin(a)) for a in [psi * i / 20 for i in range(21)]]
    out.append(path(arc, GOLD, 1.2))
    out.append(line((Sx - far, y0), (Sx - 20, y0), GREY, 0.8, '2 3'))
    out.append(text(24, 198, L['wedge'], GOLD, 12, bold=True))
    out.append(text(24, 146, L['tr'], BLUE, 12, bold=True))
    out.append(text(24, 164, L['dv'], PINK, 12, bold=True))
    out.append(text(24, 181, L['cusp'], GREY, 10.5))
    out.append(text(270, 306, L['note'], GREY, 10.8, 'middle'))
    out.append('</svg>')
    write('kelvin_wake', lang, out)


def write(name, lang, out):
    check_labels(f'{name}_{lang}')
    body = '\n'.join(out)
    assert '\n\n' not in body
    (OUT / f'{name}_{lang}.svg').write_text(body + '\n', encoding='utf-8')


def main():
    K = checks()
    for lang in ('en', 'sr'):
        fig_fair(lang, K)
        fig_circles(lang)
        fig_wake(lang)
    print('hull_form: numbers checked, 6 figures written to', OUT)


if __name__ == '__main__':
    main()
