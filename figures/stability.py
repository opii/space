#!/usr/bin/env python3
"""Figures of lesson `lyapunov_stability` (Lyapunov stability).

  pendulum_friction  the phase plane of the pendulum of the length 1 m: level curves of the
                        energy, the separatrix through the top, and two computed motions with
                        friction that spiral into the bottom
  three_fates        the ε-ball and the δ-ball for a centre (stable), for the matrix of lesson `linear_systems_matrix_exponential`
                        that grows first (asymptotically stable) and for a saddle (unstable)

The script also checks every number of the page: Lyapunov's equation for the matrix of lesson `linear_systems_matrix_exponential`,
the scalar equations x' = ∓x³, the pendulum with and without friction, the exponents.

Usage: python3 figures/stability.py <out_dir>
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
LABELS = []          # (name, lang, x, y, string, size, anchor) for the check of the viewBox

G, LEN = 9.81, 1.0
K = G / LEN          # g/l
B = 0.5              # friction, per second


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

def rk4(f, y, h):
    k1 = f(y)
    k2 = f([a + h / 2 * b for a, b in zip(y, k1)])
    k3 = f([a + h / 2 * b for a, b in zip(y, k2)])
    k4 = f([a + h * b for a, b in zip(y, k3)])
    return [a + h / 6 * (p + 2 * q + 2 * r + s) for a, p, q, r, s in zip(y, k1, k2, k3, k4)]


def orbit(f, y, T, h=0.001):
    out = [list(y)]
    for _ in range(round(T / h)):
        y = rk4(f, y, h)
        out.append(y)
    return out


def pendulum(b):
    return lambda y: [y[1], -K * math.sin(y[0]) - b * y[1]]


def energy(y):
    return y[1] ** 2 / 2 + K * (1 - math.cos(y[0]))


def exp_transient(t):
    """e^{tA} for A = [[-1, 10], [0, -2]] (lesson `linear_systems_matrix_exponential`)."""
    a, b = math.exp(-t), math.exp(-2 * t)
    return [[a, 10 * (a - b)], [0.0, b]]


def opnorm(M):
    (a, b), (c, d) = M
    s = a * a + b * b + c * c + d * d
    det = a * d - b * c
    return math.sqrt((s + math.sqrt(max(s * s - 4 * det * det, 0.0))) / 2)


P = [[Fr(1, 2), Fr(5, 3)], [Fr(5, 3), Fr(103, 12)]]


def Vp(x, y):
    return 0.5 * x * x + 10 / 3 * x * y + 103 / 12 * y * y


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(b))


def checks():
    # Lyapunov's equation Aᵀ P + P A = -1 for the matrix of lesson `linear_systems_matrix_exponential`, in exact fractions
    A = [[Fr(-1), Fr(10)], [Fr(0), Fr(-2)]]
    AT = [[A[j][i] for j in range(2)] for i in range(2)]
    mul = lambda X, Y: [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    S = [[mul(AT, P)[i][j] + mul(P, A)[i][j] for j in range(2)] for i in range(2)]
    assert S == [[-1, 0], [0, -1]]
    tr, det = P[0][0] + P[1][1], P[0][0] * P[1][1] - P[0][1] ** 2
    assert tr == Fr(109, 12) and det == Fr(109, 72)
    disc = math.sqrt(float(tr) ** 2 - 4 * float(det))
    alpha, beta = (float(tr) - disc) / 2, (float(tr) + disc) / 2
    assert round(alpha, 3) == 0.170 and round(beta, 3) == 8.913
    assert round(math.sqrt(beta / alpha), 2) == 7.24
    assert round(1 / beta, 3) == 0.112
    # along the solution from (0, 1): V' = -|y|², V falls while the length grows to 2.5
    h = 1e-5
    for t in (0.0, 0.3, math.log(2), 2.0):
        y = lambda u: (exp_transient(u)[0][1], exp_transient(u)[1][1])
        dV = (Vp(*y(t + h)) - Vp(*y(t - h))) / (2 * h)
        assert close(dV, -(y(t)[0] ** 2 + y(t)[1] ** 2), 1e-6)
    y2 = (exp_transient(math.log(2))[0][1], exp_transient(math.log(2))[1][1])
    assert close(y2[0], 2.5) and close(y2[1], 0.25)
    assert round(Vp(0, 1), 3) == 8.583 and round(Vp(*y2), 3) == 5.745
    assert round(math.hypot(*y2), 2) == 2.51
    # the largest stretch of e^{tA} over all times: the best δ is ε / M
    M, tM = max((opnorm(exp_transient(i / 10000)), i / 10000) for i in range(0, 60001))
    assert round(M, 2) == 2.56 and round(tM, 2) == 0.66, (M, tM)
    # x' = -x³ and x' = x³ from x0 = 0.1
    x0 = 0.1
    assert close(3 / (2 * x0 ** 2), 150) and close(3 / (8 * x0 ** 2), 37.5) and close(1 / (2 * x0 ** 2), 50)
    ym = orbit(lambda y: [-y[0] ** 3], [x0], 150, 0.01)[-1][0]
    yp = orbit(lambda y: [y[0] ** 3], [x0], 37.5, 0.0025)[-1][0]
    assert close(ym, 0.05, 1e-8) and close(yp, 0.2, 1e-8)
    assert round(x0 / math.sqrt(1 + 2 * x0 ** 2 * 10000), 4) == 0.0071
    # the pendulum of the length 1 m
    r = math.sqrt(K)
    assert round(r, 2) == 3.13 and round(math.log(2) / r, 2) == 0.22 and round(2 * math.pi / r, 2) == 2.01
    assert round(2 * K, 2) == 19.62 and round(2 * r, 2) == 6.26
    # a push of 3 rad/s at the bottom, no friction: energy 4.5, the swing reaches 57.2°
    tmax = math.acos(1 - 4.5 / K)
    assert round(4.5 / K, 3) == 0.459 and round(math.degrees(tmax), 1) == 57.2
    orb = orbit(pendulum(0.0), [0.0, 3.0], 6.0)
    assert all(close(energy(y), 4.5, 1e-9) for y in orb)
    assert close(max(abs(y[0]) for y in orb), tmax, 1e-5)
    # with friction b = 0.5: the energy only falls, by the rate -b ω²
    orb = orbit(pendulum(B), [0.0, 3.0], 20.0)
    E = [energy(y) for y in orb]
    assert all(E[i + 1] <= E[i] + 1e-13 for i in range(len(E) - 1)) and E[-1] < 1e-3
    i = 700
    dE = (E[i + 1] - E[i - 1]) / 0.002
    assert close(dE, -B * orb[i][1] ** 2, 1e-5)
    # the linear part at the bottom: -b/2 ± i sqrt(k - b²/4)
    w = math.sqrt(K - B * B / 4)
    assert round(w, 3) == 3.122 and round(math.log(2) / (B / 2), 2) == 2.77 and round(math.log(2) / B, 2) == 1.39
    # successive swings to the same side of a small motion shrink by e^{-(b/2) T}
    orb = orbit(pendulum(B), [0.05, 0.0], 8.0)
    peaks = [orb[i][0] for i in range(1, len(orb) - 1) if orb[i][0] > orb[i - 1][0] and orb[i][0] >= orb[i + 1][0]]
    T = 2 * math.pi / w
    assert round(T, 2) == 2.01 and round(math.exp(-B / 2 * T), 3) == 0.605
    assert abs(peaks[1] / peaks[0] - math.exp(-B / 2 * T)) < 2e-4
    # the exponent at the top: two motions that start 1e-6 apart
    a = orbit(pendulum(0.0), [math.pi - 1e-6, 0.0], 2.0)
    b = orbit(pendulum(0.0), [math.pi - 2e-6, 0.0], 2.0)
    sep = lambda i: math.hypot(a[i][0] - b[i][0], a[i][1] - b[i][1])
    lam = math.log(sep(2000) / sep(1000)) / 1.0
    assert abs(lam - r) < 0.01, lam
    # with friction the top is still a saddle: roots -b/2 ± sqrt(k + b²/4)
    lp = -B / 2 + math.sqrt(K + B * B / 4)
    assert round(lp, 2) == 2.89 and round(-B / 2 - math.sqrt(K + B * B / 4), 2) == -3.39
    # geodesics: two rays at the angle 0.001
    assert round(0.001 * math.sinh(10), 2) == 11.01 and round(0.001 * 10, 2) == 0.01
    assert round(math.log(math.sinh(10)) / 10, 3) == 0.931 and round(math.log(math.sinh(100)) / 100, 3) == 0.993
    assert round(math.sqrt(4), 1) == 2.0
    # exercises
    assert close(math.sqrt(2 * 2.0), 2.0)                       # speed for the energy 2
    assert round(math.degrees(math.acos(1 - 2.0 / K)), 1) == 37.2
    assert round(math.log(1000) / r, 2) == 2.21
    assert round(math.log(10) / 0.25, 1) == 9.2
    A2 = [[Fr(0), Fr(1)], [Fr(-2), Fr(-3)]]
    P2 = [[Fr(5, 4), Fr(1, 4)], [Fr(1, 4), Fr(1, 4)]]
    AT2 = [[A2[j][i] for j in range(2)] for i in range(2)]
    assert [[mul(AT2, P2)[i][j] + mul(P2, A2)[i][j] for j in range(2)] for i in range(2)] == [[-1, 0], [0, -1]]
    assert P2[0][0] * P2[1][1] - P2[0][1] ** 2 == Fr(1, 4)
    assert round(math.sinh(6) / 2, 1) == 100.9
    assert round(math.log((3 + math.sqrt(5)) / 2), 3) == 0.962    # the cat map of lesson `thurston_geometries`
    assert close(0.01 / 2 * (2 / 0.01), 1.0) and 2 / 0.01 == 200   # the free particle from (0, δ/2)
    print('checks: Lyapunov equation, transient, cubic equations, pendulum, friction, exponents, geodesics')
    return M


# ---------------------------------------------------------------- figure 1

def fig_pendulum(lang):
    L = {
        'en': dict(title='The pendulum with friction: the energy is a Lyapunov function',
                   sep='separatrix: E = 2g/l', top='top',
                   t1='from rest near the top', t2=f'push of {num(6.2, 1, lang)} rad/s at the bottom',
                   foot=f'l = 1 m,  b = {num(B, 1, lang)} s^{{−1}};  grey: levels of E = ω^{{2}}/2 + (g/l)(1 − cos θ)'),
        'sr': dict(title='Клатно са трењем: енергија је функција Љапунова',
                   sep='сепаратриса: E = 2g/l', top='врх',
                   t1='из мировања близу врха', t2=f'потисак од {num(6.2, 1, lang)} rad/s на дну',
                   foot=f'l = 1 m,  b = {num(B, 1, lang)} s^{{−1}};  сиво: нивои E = ω^{{2}}/2 + (g/l)(1 − cos θ)'),
    }[lang]
    b = [text(270, 28, L['title'], WHITE, 14, 'middle', True)]
    cx, cy, sx, sy = 270, 160, 62, 14.2
    X = lambda th: cx + sx * th
    Y = lambda om: cy - sy * om
    tmaxv, omax = 3.75, 7.6
    b += [line((X(-tmaxv), Y(0)), (X(tmaxv), Y(0)), GREY, 0.8, opacity=0.5),
          line((X(0), Y(-omax)), (X(0), Y(omax)), GREY, 0.8, opacity=0.5)]
    # level curves of the energy
    for E in (1.5, 5.0, 10.0, 15.0):
        tm = math.acos(1 - E / K)
        th = [-tm + 2 * tm * i / 240 for i in range(241)]
        up = [(X(t), Y(math.sqrt(max(2 * (E - K * (1 - math.cos(t))), 0.0)))) for t in th]
        dn = [(X(t), Y(-math.sqrt(max(2 * (E - K * (1 - math.cos(t))), 0.0)))) for t in reversed(th)]
        b.append(poly(up + dn + [up[0]], GREY, 0.9, opacity=0.55))
    for E in (26.0,):
        th = [-tmaxv + 2 * tmaxv * i / 240 for i in range(241)]
        for sgn in (1, -1):
            b.append(poly([(X(t), Y(sgn * math.sqrt(2 * (E - K * (1 - math.cos(t)))))) for t in th], GREY, 0.9, opacity=0.55))
    # the separatrix E = 2k: ω = ±2 sqrt(k) cos(θ/2)
    th = [-tmaxv + 2 * tmaxv * i / 300 for i in range(301)]
    for sgn in (1, -1):
        pts = [(X(t), Y(sgn * 2 * math.sqrt(K) * abs(math.cos(t / 2)))) for t in th]
        assert all(close(energy([t, 2 * math.sqrt(K) * math.cos(t / 2)]), 2 * K) for t in th)
        b.append(poly(pts, PURPLE, 1.6, dash='5 4'))
    # two motions with friction
    for start, col, T in (([-(math.pi - 0.05), 0.0], GOLD, 24.0), ([0.0, 6.2], PINK, 24.0)):
        orb = orbit(pendulum(B), start, T)
        E = [energy(y) for y in orb]
        assert all(E[i + 1] <= E[i] + 1e-13 for i in range(len(E) - 1))
        assert E[0] < 2 * K and all(abs(y[0]) < math.pi for y in orb)        # trapped below the top
        assert math.hypot(*orb[-1]) < 0.3
        b.append(poly([(X(y[0]), Y(y[1])) for y in orb[::8]], col, 1.5))
        for i in (900, 2300):
            b.append(head((X(orb[i][0]), Y(orb[i][1])), (X(orb[i + 30][0]), Y(orb[i + 30][1])), col))
        b.append(dot((X(start[0]), Y(start[1])), 3.2, col))
    b += [dot((X(0), Y(0)), 3.5, WHITE), dot((X(math.pi), Y(0)), 3.5, PURPLE), dot((X(-math.pi), Y(0)), 3.5, PURPLE)]
    b += [text(X(math.pi) + 7, Y(0) + 15, L['top'], PURPLE, 11), text(X(-math.pi) - 7, Y(0) + 15, L['top'], PURPLE, 11, 'end'),
          text(X(tmaxv) + 2, Y(0) - 6, 'θ', GREY, 12), text(X(0) + 6, Y(omax) + 9, 'ω', GREY, 12),
          text(X(-tmaxv) + 2, Y(7.6) + 8, L['sep'], PURPLE, 11),
          text(X(tmaxv) + 12, Y(-6.3), L['t1'], GOLD, 11, 'end'),
          text(X(tmaxv) + 12, Y(-7.4), L['t2'], PINK, 11, 'end'),
          text(270, 306, L['foot'], GREY, 11, 'middle')]
    write('pendulum_friction', lang, b)


# ---------------------------------------------------------------- figure 2

def fig_fates(lang, M):
    L = {
        'en': dict(title='Start inside δ, stay inside ε: three fates of an equilibrium',
                   names=['centre', 'node that grows first', 'saddle'],
                   subs=['stable, not attracting', 'asymptotically stable', 'unstable'],
                   ds=['δ = ε/2', f'δ = ε/{num(M, 2, lang)}', 'no δ works'],
                   foot='white: the ε-ball;  gold: the δ-ball;  the motion starts at the dot'),
        'sr': dict(title='Крени унутар δ, остани унутар ε: три судбине равнотеже',
                   names=['центар', 'чвор који прво расте', 'седло'],
                   subs=['стабилан, не привлачи', 'асимптотски стабилан', 'нестабилан'],
                   ds=['δ = ε/2', f'δ = ε/{num(M, 2, lang)}', 'ниједно δ не ваља'],
                   foot='бело: ε-лопта;  златно: δ-лопта;  кретање полази из тачке'),
    }[lang]
    b = [text(270, 28, L['title'], WHITE, 14, 'middle', True)]
    eps = 58.0
    cols = [BLUE, PINK, PURPLE]
    for k, cx in enumerate((100, 270, 440)):
        cy, half = 160, 72
        b.append(f'  <rect x="{cx - half}" y="{cy - half}" width="{2 * half}" height="{2 * half}" rx="10" fill="none" '
                 f'stroke="{GREY}" stroke-opacity="0.35" stroke-width="1"/>')
        b.append(ring((cx, cy), eps, WHITE, 1.2, dash='4 4'))
        if k == 0:
            # x'' + 4x = 0: the ellipse through (d, 0) reaches the height 2d
            delta = eps / 2
            d = 0.92 * delta
            pts = [(d * math.cos(2 * t), -2 * d * math.sin(2 * t)) for t in [math.pi * i / 200 for i in range(201)]]
            assert all(close(x * x + y * y / 4, d * d) for x, y in pts)
            start = pts[0]
        elif k == 1:
            delta = eps / M
            a = math.radians(84)
            y0 = (0.92 * delta * math.cos(a), 0.92 * delta * math.sin(a))
            pts = []
            for i in range(0, 801):
                E = exp_transient(i / 100)
                pts.append((E[0][0] * y0[0] + E[0][1] * y0[1], E[1][0] * y0[0] + E[1][1] * y0[1]))
            start = pts[0]
            far = max(math.hypot(*p) for p in pts)
            assert far > 2.3 * math.hypot(*y0) and math.hypot(*pts[-1]) < 0.5
        else:
            delta = eps / 4
            y0 = (0.66 * delta, -0.5 * delta)
            pts = []
            for i in range(0, 800):
                t = i / 100
                c, s = math.cosh(t), math.sinh(t)
                p = (c * y0[0] + s * y0[1], s * y0[0] + c * y0[1])
                if max(abs(p[0]), abs(p[1])) > half - 2:
                    break
                assert close(p[0] ** 2 - p[1] ** 2, y0[0] ** 2 - y0[1] ** 2, 1e-7)
                pts.append(p)
            start = pts[0]
            assert math.hypot(*pts[-1]) > eps
            b += [line((cx - half + 3, cy + half - 3), (cx + half - 3, cy - half + 3), GREY, 0.8, dash='3 4', opacity=0.6),
                  line((cx - half + 3, cy - half + 3), (cx + half - 3, cy + half - 3), GREY, 0.8, dash='3 4', opacity=0.6)]
        assert all(math.hypot(*p) < eps for p in pts) == (k < 2)
        assert math.hypot(*start) < delta
        b.append(ring((cx, cy), delta, GOLD, 1.4))
        scr = [(cx + x, cy - y) for x, y in pts]
        b.append(poly(scr, cols[k], 1.7))
        i = {0: 40, 1: 30, 2: len(scr) - 12}[k]
        b.append(head(scr[i], scr[i + 6], cols[k]))
        b.append(dot(scr[0], 3, cols[k]))
        b.append(dot((cx, cy), 2.2, WHITE))
        b.append(text(cx, 74, L['names'][k], cols[k], 12.5, 'middle', True))
        b.append(text(cx, 251, L['subs'][k], WHITE, 11.5, 'middle'))
        b.append(text(cx, 268, L['ds'][k], GOLD, 11.5, 'middle'))
    b.append(text(270, 300, L['foot'], GREY, 11, 'middle'))
    write('three_fates', lang, b)


def main():
    M = checks()
    for lang in ('en', 'sr'):
        fig_pendulum(lang)
        fig_fates(lang, M)
    print('all checks passed')


if __name__ == '__main__':
    main()
