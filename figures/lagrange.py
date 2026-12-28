"""Figures for lesson `lagrangian_mechanics_inertia` (Lagrangian mechanics: least action, symmetry and the spinning top).

Figure 1 (action_*.svg): the oscillator L = (q'^2 - q^2) / 2. Left: the true path q = sin t from
q(0) = 0, read up to the time tau = 2 and up to tau = 4, a varied path with the same ends for each, and two
neighbouring true paths, which meet the first one again at t = pi (the conjugate point). Right: the
action of the varied paths q + eps sin(k pi t / tau) minus the action of q. The script integrates
the actions by Simpson's rule and compares them with eps^2 (tau / 4) ((k pi / tau)^2 - 1).

Figure 2 (double_*.svg): the double pendulum with equal masses and lengths (1 kg, 1 m), released
at rest from 120 degrees and from an angle larger by 10^-6 rad. Left: the two paths of the lower
bob. Right: the distance of the two lower bobs against time on a logarithmic scale, and the same
for a release from 20 degrees. The script integrates by the Runge-Kutta method of order four,
checks the energy, the periods of the two normal modes and that halving the step does not change
the curve.

Figure 3 (top_*.svg): the heavy symmetric top (a disc of 100 g and radius 3 cm on a light stem,
centre 4 cm above the point, 30 turns per second), released at 30 degrees from the vertical with
three precession rates. Left: the track of the axis, the angle theta against the angle phi (waves,
cusps, loops). Right: the effective potential of the release from rest with its turning angles.
The script checks the energy, the turning angles against the roots of the cubic, the two rates of
steady precession and the frequency of small nutations.

Usage: python3 figures/lagrange.py <out_dir>
"""
import math
import sys
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24'
G = 9.81


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{s}</text>'


def polyline(points, color, width, dash=None, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{extra}/>')


def line(p, q, color, width, dash=None, opacity=None):
    return polyline([p, q], color, width, dash, opacity)


def dot(p, r, color, stroke=None):
    s = f' stroke="{stroke}" stroke-width="1"' if stroke else ''
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"{s}/>'


def num(x, lang, digits=2):
    s = f'{x:.{digits}f}'.replace('-', '−')
    return s.replace('.', ',') if lang == 'sr' else s


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + 4 * sum(f(a + (2 * i - 1) * h) for i in range(1, n // 2 + 1))
                    + 2 * sum(f(a + 2 * i * h) for i in range(1, n // 2)))


def rk4(f, s, h):
    k1 = f(s)
    k2 = f(tuple(x + h / 2 * k for x, k in zip(s, k1)))
    k3 = f(tuple(x + h / 2 * k for x, k in zip(s, k2)))
    k4 = f(tuple(x + h * k for x, k in zip(s, k3)))
    return tuple(x + h / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(s, k1, k2, k3, k4))


def close(a, b, tol):
    return abs(a - b) <= tol


# ------------------------------------------------------------------ 1. the action of varied paths
def osc_action(eps, k, T):
    """The action of q = sin t + eps sin(k pi t / T) on [0, T] for L = (q'^2 - q^2) / 2."""
    w = k * math.pi / T
    return simpson(lambda t: 0.5 * ((math.cos(t) + eps * w * math.cos(w * t)) ** 2
                                    - (math.sin(t) + eps * math.sin(w * t)) ** 2), 0, T)


def second_variation(k, T):
    return T / 4 * ((k * math.pi / T) ** 2 - 1)


def check_action():
    # the free particle: q = t + eps sin(pi t) on [0, 1] has the action 1/2 + eps^2 pi^2 / 4
    for eps in (0.1, 0.5):
        S = simpson(lambda t: 0.5 * (1 + eps * math.pi * math.cos(math.pi * t)) ** 2, 0, 1)
        assert close(S, 0.5 + eps ** 2 * math.pi ** 2 / 4, 1e-10)
    assert close(0.5 + 0.1 ** 2 * math.pi ** 2 / 4, 0.5247, 5e-5)
    # the oscillator: the action is that of the true path plus eps^2 times the second variation
    for T in (2.0, 4.0):
        assert close(osc_action(0, 1, T), math.sin(2 * T) / 4, 1e-10)
        for k in (1, 2):
            for eps in (-1.0, -0.5, 0.5, 1.0):
                assert close(osc_action(eps, k, T) - osc_action(0, 1, T), eps ** 2 * second_variation(k, T), 1e-9)
    assert close(second_variation(1, 2.0), 0.734, 5e-4) and close(second_variation(1, 4.0), -0.383, 5e-4)
    assert close(second_variation(2, 4.0), 1.467, 5e-4)
    assert close(math.sin(4) / 4, -0.189, 5e-4) and close(math.sin(8) / 4, 0.247, 5e-4)
    assert second_variation(1, math.pi) == 0                         # the sign changes at T = pi
    assert close(2 * math.pi / math.sqrt(G), 2.006, 5e-4)            # a pendulum of one metre


def fig_action(lang):
    L = {
        'en': dict(t1='one true path, two end times', t2='the action of the varied paths',
                   true='q = sin t', conj='at t = π the neighbouring true paths meet again', ax='t',
                   v2='varied, τ = 2', v4='varied, τ = 4', eps='ε', dS='S − S₀',
                   c2='τ = 2, η₁', c4='τ = 4, η₁', c42='τ = 4, η₂',
                   n1='τ = 2 &lt; π: a minimum', n2='τ = 4 &gt; π: a saddle'),
        'sr': dict(t1='једна стварна путања, два краја', t2='дејство варираних путања',
                   true='q = sin t', conj='у t = π суседне стварне путање се поново срећу', ax='t',
                   v2='варирана, τ = 2', v4='варирана, τ = 4', eps='ε', dS='S − S₀',
                   c2='τ = 2, η₁', c4='τ = 4, η₁', c42='τ = 4, η₂',
                   n1='τ = 2 &lt; π: минимум', n2='τ = 4 &gt; π: седло'),
    }[lang]
    b = []
    # left panel: the (t, q) plane
    X0, X1, Y0, Y1 = 34.0, 286.0, 262.0, 62.0
    TMAX, QMIN, QMAX = 4.45, -1.5, 1.72
    P = lambda t, q: (X0 + (X1 - X0) * t / TMAX, Y0 + (Y1 - Y0) * (q - QMIN) / (QMAX - QMIN))
    curve = lambda f, t1, n=160: [P(t1 * i / n, f(t1 * i / n)) for i in range(n + 1)]
    b.append(text(160, 34, L['t1'], WHITE, 12.5, 'middle', True))
    b.append(line(P(0, 0), P(TMAX, 0), GREY, 0.8, opacity=0.7))
    b.append(line(P(0, QMIN), P(0, QMAX), GREY, 0.8, opacity=0.7))
    b.append(text(P(TMAX, 0)[0] + 3, P(TMAX, 0)[1] + 4, L['ax'], GREY, 11))
    b.append(text(P(0, QMAX)[0] - 4, P(0, QMAX)[1] - 5, 'q', GREY, 11, 'middle'))
    for tt, lab in ((2.0, '2'), (4.0, '4')):
        b.append(line((P(tt, 0)[0], P(tt, 0)[1] - 3), (P(tt, 0)[0], P(tt, 0)[1] + 3), GREY, 0.8))
        b.append(text(P(tt, 0)[0] + (7 if tt == 2.0 else 0), P(tt, 0)[1] + (15 if tt == 2.0 else -8), lab, GREY, 10.5, 'middle'))
    for a in (0.62, 1.38):                                           # neighbouring true paths
        b.append(polyline(curve(lambda t: a * math.sin(t), TMAX), GREY, 1.0, '4 3', 0.8))
    b.append(polyline(curve(lambda t: math.sin(t) + 0.42 * math.sin(math.pi * t / 2), 2.0), PINK, 1.6))
    b.append(polyline(curve(lambda t: math.sin(t) - 0.42 * math.sin(math.pi * t / 4), 4.0), BLUE, 1.6))
    b.append(polyline(curve(math.sin, TMAX), WHITE, 2.2))
    b.append(dot(P(0, 0), 3.4, WHITE))
    b.append(dot(P(2, math.sin(2)), 3.6, PINK, WHITE))
    b.append(dot(P(4, math.sin(4)), 3.6, BLUE, WHITE))
    b.append(dot(P(math.pi, 0), 3.6, GOLD))
    b.append(text(P(math.pi, 0)[0] + 2, P(math.pi, 0)[1] - 9, 'π', GOLD, 11.5))
    b.append(text(160, 300, L['conj'], GOLD, 10.5, 'middle'))
    b.append(text(P(1.02, 1.5)[0], P(1.02, 1.5)[1] - 2, L['v2'], PINK, 10.5, 'middle'))
    b.append(text(P(2.62, 0.72)[0], P(2.62, 0.72)[1], L['true'], WHITE, 10.5))
    b.append(text(P(0.55, -0.55)[0], P(0.55, -0.55)[1], L['v4'], BLUE, 10.5))
    # right panel: the action against eps
    U0, U1, V0, V1 = 336.0, 470.0, 262.0, 62.0
    SMIN, SMAX = -0.55, 1.62
    Q = lambda e, s: (U0 + (U1 - U0) * (e + 1) / 2, V0 + (V1 - V0) * (s - SMIN) / (SMAX - SMIN))
    b.append(text(425, 34, L['t2'], WHITE, 12.5, 'middle', True))
    b.append(line(Q(-1, 0), Q(1, 0), GREY, 0.8, opacity=0.7))
    b.append(line(Q(0, SMIN), Q(0, SMAX), GREY, 0.8, opacity=0.7))
    b.append(text(Q(1, 0)[0] + 7, Q(1, 0)[1] + 4, L['eps'], GREY, 11))
    b.append(text(Q(0, SMAX)[0], Q(0, SMAX)[1] - 6, L['dS'], GREY, 10.5, 'middle'))
    for e in (-1, 1):
        b.append(line((Q(e, 0)[0], Q(e, 0)[1] - 3), (Q(e, 0)[0], Q(e, 0)[1] + 3), GREY, 0.8))
        b.append(text(Q(e, 0)[0], Q(e, 0)[1] + 14, ('−1' if e < 0 else '1'), GREY, 10, 'middle'))
    for (k, T, col, dash) in ((2, 4.0, PURPLE, '5 3'), (1, 2.0, PINK, None), (1, 4.0, BLUE, None)):
        c2 = second_variation(k, T)
        b.append(polyline([Q(-1 + i / 40, c2 * (-1 + i / 40) ** 2) for i in range(81)], col, 1.8, dash))
        for e in (-1.0, -0.5, 0.5, 1.0):                             # the integrated values
            b.append(dot(Q(e, osc_action(e, k, T) - osc_action(0, 1, T)), 2.4, WHITE))
    for (k, T, col, key) in ((2, 4.0, PURPLE, 'c42'), (1, 2.0, PINK, 'c2'), (1, 4.0, BLUE, 'c4')):
        b.append(text(Q(1, 0)[0] + 7, Q(1, second_variation(k, T))[1] + 4, L[key], col, 10.5))
    b.append(text(425, 290, L['n1'], PINK, 10.5, 'middle'))
    b.append(text(425, 305, L['n2'], BLUE, 10.5, 'middle'))
    write('action', lang, b)


# ------------------------------------------------------------------ 2. the double pendulum
M1 = M2 = 1.0
L1 = L2 = 1.0


def dp_deriv(s):
    t1, t2, w1, w2 = s
    d = t1 - t2
    a11, a12 = (M1 + M2) * L1, M2 * L2 * math.cos(d)
    a21, a22 = M2 * L1 * math.cos(d), M2 * L2
    b1 = -M2 * L2 * w2 * w2 * math.sin(d) - (M1 + M2) * G * math.sin(t1)
    b2 = M2 * L1 * w1 * w1 * math.sin(d) - M2 * G * math.sin(t2)
    det = a11 * a22 - a12 * a21
    return (w1, w2, (b1 * a22 - a12 * b2) / det, (a11 * b2 - a21 * b1) / det)


def dp_energy(s):
    t1, t2, w1, w2 = s
    return (0.5 * (M1 + M2) * L1 ** 2 * w1 ** 2 + 0.5 * M2 * L2 ** 2 * w2 ** 2
            + M2 * L1 * L2 * w1 * w2 * math.cos(t1 - t2)
            - (M1 + M2) * G * L1 * math.cos(t1) - M2 * G * L2 * math.cos(t2))


def dp_run(s, T, h):
    out = [s]
    for _ in range(round(T / h)):
        s = rk4(dp_deriv, s, h)
        out.append(s)
    return out


def dp_bob(s):
    return (L1 * math.sin(s[0]) + L2 * math.sin(s[1]), -L1 * math.cos(s[0]) - L2 * math.cos(s[1]))


def dp_period(tr, h):
    z = []
    for i in range(1, len(tr)):
        a, c = tr[i - 1][0], tr[i][0]
        if a < 0 <= c:
            z.append((i - 1 + a / (a - c)) * h)
    return (z[-1] - z[0]) / (len(z) - 1)


DP_H, DP_T, DP_EPS = 5e-4, 20.0, 1e-6


def check_double():
    # the speed of the lower bob and the determinant of the kinetic energy
    t1, t2, w1, w2 = 0.7, -0.4, 1.3, 2.1
    vx = L1 * w1 * math.cos(t1) + L2 * w2 * math.cos(t2)
    vy = L1 * w1 * math.sin(t1) + L2 * w2 * math.sin(t2)
    assert close(vx * vx + vy * vy, L1 ** 2 * w1 ** 2 + L2 ** 2 * w2 ** 2 + 2 * L1 * L2 * w1 * w2 * math.cos(t1 - t2), 1e-12)
    d = t1 - t2
    assert close((M1 + M2) * L1 ** 2 * M2 * L2 ** 2 - (M2 * L1 * L2 * math.cos(d)) ** 2,
                 M2 * L1 ** 2 * L2 ** 2 * (M1 + M2 * math.sin(d) ** 2), 1e-12)
    # the normal modes: omega^2 = (2 -+ sqrt 2) g / l, theta_2 = +- sqrt 2 theta_1
    modes = []
    for sign in (1, -1):
        w = math.sqrt((2 - sign * math.sqrt(2)) * G / L1)
        tr = dp_run((0.001, sign * 0.001 * math.sqrt(2), 0, 0), 30, 1e-3)
        assert close(dp_period(tr, 1e-3), 2 * math.pi / w, 1e-5)
        assert all(close(s[1], sign * math.sqrt(2) * s[0], 2e-8) for s in tr[::500])   # the mode keeps its shape
        modes.append((w, 2 * math.pi / w))
    assert close(modes[0][0], 2.397, 5e-4) and close(modes[0][1], 2.621, 5e-4)
    assert close(modes[1][0], 5.787, 5e-4) and close(modes[1][1], 1.086, 5e-4)
    # the two releases from 120 degrees and the two from 20 degrees
    res = {}
    for deg in (120, 20):
        a0 = math.radians(deg)
        A = dp_run((a0, a0, 0, 0), DP_T, DP_H)
        B = dp_run((a0 + DP_EPS, a0, 0, 0), DP_T, DP_H)
        E0 = dp_energy(A[0])
        assert max(abs(dp_energy(s) - E0) for s in A[::20]) < 1e-7      # the energy is kept
        dist = [math.dist(dp_bob(p), dp_bob(q)) for p, q in zip(A, B)]
        res[deg] = (A, B, dist)
    assert close(dp_energy(res[120][0][0]), 14.715, 1e-9)
    # halving the step does not change the distance curve up to 13 s
    n = round(1 / DP_H)
    A2 = dp_run((math.radians(120), math.radians(120), 0, 0), 13, DP_H / 2)
    B2 = dp_run((math.radians(120) + DP_EPS, math.radians(120), 0, 0), 13, DP_H / 2)
    for sec in range(1, 14):
        d1 = res[120][2][sec * n]
        d2 = math.dist(dp_bob(A2[2 * sec * n]), dp_bob(B2[2 * sec * n]))
        assert abs(d1 - d2) < 0.02 * d1, (sec, d1, d2)
    # the rate of growth: a least-squares line through ln(distance) while it is below 0.1 m
    dist = res[120][2]
    t_end = next(i for i, x in enumerate(dist) if x > 0.1) * DP_H
    pts = [(i * DP_H, math.log(dist[i])) for i in range(0, round(t_end / DP_H), 20) if dist[i] > 0]
    mt = sum(t for t, _ in pts) / len(pts)
    my = sum(y for _, y in pts) / len(pts)
    lam = sum((t - mt) * (y - my) for t, y in pts) / sum((t - mt) ** 2 for t, _ in pts)
    t_one = next(i for i, x in enumerate(dist) if x > 1.0) * DP_H
    assert max(res[20][2]) < 2e-5                                     # the gentle release stays together
    assert close(lam, 1.2, 0.05) and close(math.log(10) / lam, 1.9, 0.05) and close(t_one, 11.0, 0.1)
    return res, lam, my - lam * mt, t_end, t_one


def fig_double(lang, res, lam, icpt, t_one):
    A, B, dist = res[120]
    L = {
        'en': dict(t1='two releases, 10⁻⁶ rad apart', t2='distance of the two lower bobs',
                   s='start: 120°', a='first', bb='second', ax='t (s)', y='m',
                   fit=f'×10 every {num(math.log(10) / lam, lang, 1)} s', c120='from 120°', c20='from 20°',
                   n=f'together for about {num(t_one, lang, 0)} s, then apart'),
        'sr': dict(t1='два пуштања, размак 10⁻⁶ rad', t2='растојање два доња тега',
                   s='почетак: 120°', a='прво', bb='друго', ax='t (s)', y='m',
                   fit=f'×10 сваких {num(math.log(10) / lam, lang, 1)} s', c120='са 120°', c20='са 20°',
                   n=f'заједно око {num(t_one, lang, 0)} s, затим раздвојено'),
    }[lang]
    b = []
    CX, CY, SC = 150.0, 158.0, 52.0
    P = lambda p: (CX + SC * p[0], CY - SC * p[1])
    T_SHOW = t_one + 1.0
    n_show = round(T_SHOW / DP_H)
    b.append(text(150, 34, L['t1'], WHITE, 12.5, 'middle', True))
    b.append(polyline([P(dp_bob(s)) for s in B[:n_show + 1:8]], BLUE, 1.3, opacity=0.95))
    b.append(polyline([P(dp_bob(s)) for s in A[:n_show + 1:8]], PINK, 1.3, opacity=0.95))
    # the start (dashed) and the two pendulums at the last moment shown
    s0 = A[0]
    j0 = (L1 * math.sin(s0[0]), -L1 * math.cos(s0[0]))
    b.append(polyline([P((0, 0)), P(j0), P(dp_bob(s0))], GREY, 1.2, '4 3'))
    for tr, col in ((B, BLUE), (A, PINK)):
        s = tr[n_show]
        j = (L1 * math.sin(s[0]), -L1 * math.cos(s[0]))
        b.append(polyline([P((0, 0)), P(j), P(dp_bob(s))], WHITE, 1.6))
        b.append(dot(P(j), 3.2, WHITE))
        b.append(dot(P(dp_bob(s)), 4.2, col, WHITE))
    b.append(dot(P((0, 0)), 3.0, GREY))
    b.append(text(P(dp_bob(s0))[0] + 6, P(dp_bob(s0))[1] - 6, L['s'], GREY, 10))
    b.append(text(150, 300, L['n'], WHITE, 11, 'middle'))
    # right panel: the distance on a logarithmic scale
    U0, U1, V0, V1 = 338.0, 512.0, 268.0, 62.0
    LMIN, LMAX = -7.0, 1.0
    Q = lambda t, lg: (U0 + (U1 - U0) * t / DP_T, V0 + (V1 - V0) * (lg - LMIN) / (LMAX - LMIN))
    b.append(text(425, 34, L['t2'], WHITE, 12.5, 'middle', True))
    b.append(line(Q(0, LMIN), Q(DP_T, LMIN), GREY, 0.8, opacity=0.7))
    b.append(line(Q(0, LMIN), Q(0, LMAX), GREY, 0.8, opacity=0.7))
    for e in (-6, -4, -2, 0):
        b.append(line(Q(0, e), Q(DP_T, e), GREY, 0.5, '2 3', 0.5))
        lab = {-6: '10⁻⁶', -4: '10⁻⁴', -2: '10⁻²', 0: '1'}[e]
        b.append(text(Q(0, e)[0] - 5, Q(0, e)[1] + 3.5, lab, GREY, 9.5, 'end'))
    b.append(text(Q(0, LMAX)[0] - 5, Q(0, LMAX)[1] + 3.5, L['y'], GREY, 9.5, 'end'))
    for tt in (5, 10, 15, 20):
        b.append(line((Q(tt, LMIN)[0], Q(tt, LMIN)[1] - 3), (Q(tt, LMIN)[0], Q(tt, LMIN)[1] + 3), GREY, 0.8))
        b.append(text(Q(tt, LMIN)[0], Q(tt, LMIN)[1] + 14, str(tt), GREY, 9.5, 'middle'))
    b.append(text(Q(DP_T, LMIN)[0], Q(DP_T, LMIN)[1] + 27, L['ax'], GREY, 10, 'end'))
    step = 40
    clip = lambda x: max(math.log10(max(x, 1e-12)), LMIN)
    b.append(polyline([Q(i * DP_H, clip(res[20][2][i])) for i in range(0, len(dist), step)], BLUE, 1.4))
    b.append(polyline([Q(i * DP_H, clip(dist[i])) for i in range(0, len(dist), step)], PINK, 1.4))
    fit = lambda t: (icpt + lam * t) / math.log(10)
    ta, tb = 0.0, (math.log(10) * 0.3 - icpt) / lam
    b.append(line(Q(ta, fit(ta)), Q(tb, fit(tb)), GOLD, 1.2, '5 3'))
    b.append(text(Q(19.6, -2.9)[0], Q(19.6, -2.9)[1], L['fit'], GOLD, 10.5, 'end'))
    b.append(text(Q(19.6, -1.2)[0], Q(19.6, -1.2)[1], L['c120'], PINK, 10.5, 'end'))
    b.append(text(Q(19.6, -4.6)[0], Q(19.6, -4.6)[1], L['c20'], BLUE, 10.5, 'end'))
    write('double', lang, b)


# ------------------------------------------------------------------ 3. the heavy symmetric top
TOP_M, TOP_R, TOP_H = 0.1, 0.03, 0.04
I3 = 0.5 * TOP_M * TOP_R ** 2
I1 = 0.25 * TOP_M * TOP_R ** 2 + TOP_M * TOP_H ** 2
MGH = TOP_M * G * TOP_H
W3 = 30 * 2 * math.pi
PPSI = I3 * W3
TH0 = math.radians(30)


def top_launch(phidot0, T=1.2, h=2e-5):
    """Release at TH0 with theta' = 0 and phi' = phidot0: the track (theta, theta', phi) and its data."""
    pphi = I1 * phidot0 * math.sin(TH0) ** 2 + PPSI * math.cos(TH0)
    veff = lambda th: (pphi - PPSI * math.cos(th)) ** 2 / (2 * I1 * math.sin(th) ** 2) + MGH * math.cos(th)

    def f(s):
        th, thd, _ = s
        c, sn = math.cos(th), math.sin(th)
        k = pphi - PPSI * c
        return (thd, -(k * (PPSI * sn * sn - k * c) / (I1 * sn ** 3) - MGH * sn) / I1, k / (I1 * sn * sn))

    s = (TH0, 0.0, 0.0)
    tr = [s]
    for _ in range(round(T / h)):
        s = rk4(f, s, h)
        tr.append(s)
    E = 0.5 * I1 * tr[0][1] ** 2 + veff(tr[0][0])
    assert max(abs(0.5 * I1 * x[1] ** 2 + veff(x[0]) - E) for x in tr[::50]) < 1e-12      # the energy is kept
    ths = [x[0] for x in tr]
    back = [i for i in range(1, len(tr) - 1) if abs(ths[i] - TH0) <= abs(ths[i - 1] - TH0)
            and abs(ths[i] - TH0) < abs(ths[i + 1] - TH0) and abs(ths[i] - TH0) < 1e-6]
    per = (back[-1] - back[0]) * h / (len(back) - 1) if len(back) > 1 else None
    mean = (tr[back[-1]][2] - tr[back[0]][2]) / ((back[-1] - back[0]) * h) if len(back) > 1 else None
    # the turning angles are roots of f(u) = (1 - u^2)(alpha - beta u) - (b - a u)^2, u = cos(theta)
    a, bb, alpha, beta = PPSI / I1, pphi / I1, 2 * E / I1, 2 * MGH / I1
    fu = lambda u: (1 - u * u) * (alpha - beta * u) - (bb - a * u) ** 2
    for th in (min(ths), max(ths)):
        assert abs(fu(math.cos(th))) < 1e-6 * a * a
    return dict(tr=tr, h=h, veff=veff, E=E, lo=min(ths), hi=max(ths), per=per, mean=mean, pphi=pphi)


def check_top():
    assert close(I3, 4.5e-5, 1e-12) and close(I1, 1.825e-4, 1e-12) and close(MGH, 0.03924, 1e-9)
    assert close(W3, 188.5, 0.05) and close(PPSI, 8.482e-3, 5e-7)
    slow = MGH / PPSI                                                 # the fast-top estimate
    assert close(slow, 4.63, 5e-3) and close(2 * math.pi / slow, 1.36, 5e-3)
    A = I1 * math.cos(TH0)                                            # steady precession at TH0
    root = math.sqrt(PPSI ** 2 - 4 * A * MGH)
    om1, om2 = (PPSI - root) / (2 * A), (PPSI + root) / (2 * A)
    assert close(om1, 5.11, 5e-3) and close(om2, 48.6, 5e-2)
    sleep = 2 * math.sqrt(I1 * MGH) / I3
    assert close(sleep, 118.9, 5e-2) and close(sleep / (2 * math.pi), 18.9, 5e-2)
    a = PPSI / I1
    assert close(a, 46.5, 5e-2)
    nut = math.sqrt((a - 2 * om1 * math.cos(TH0)) ** 2 + (om1 * math.sin(TH0)) ** 2)      # small nutations
    assert close(nut, 37.7, 5e-2)
    steady = top_launch(om1)
    assert steady['hi'] - steady['lo'] < 1e-8                         # the axis keeps its angle
    near = top_launch(om1 - 0.01)
    assert close(2 * math.pi / near['per'], nut, 2e-2)
    runs = {key: top_launch(v) for key, v in (('waves', 2.5), ('cusps', 0.0), ('loops', -5.0))}
    c = runs['cusps']
    beta, u0 = 2 * MGH / I1, math.cos(TH0)                            # the release from rest in closed form
    u1 = (a * a - math.sqrt(a ** 4 - 4 * beta * (a * a * u0 - beta))) / (2 * beta)
    assert close(math.degrees(c['hi']), math.degrees(math.acos(u1)), 1e-5)
    assert close(math.degrees(c['hi']), 37.65, 5e-3) and close(c['per'], 0.164, 5e-4) and close(c['mean'], 5.06, 5e-3)
    assert close(math.degrees(runs['waves']['hi']), 33.94, 5e-3) and close(math.degrees(runs['loops']['hi']), 44.88, 5e-3)
    return runs, dict(slow=slow, om1=om1, om2=om2, sleep=sleep, a=a, nut=nut)


def fig_top(lang, runs):
    L = {
        'en': dict(t1='the track of the axis', t2='why the axis nods',
                   waves='pushed forward at 2.5 rad/s: waves', cusps='released at rest: cusps',
                   loops='pushed back at 5 rad/s: loops', ax='φ', veff='U(θ) − E  (mJ)', th='θ',
                   turn='turning angles', mn='steady precession'),
        'sr': dict(t1='траг осе', t2='зашто оса клима',
                   waves='гурнута напред са 2,5 rad/s: таласи', cusps='пуштена из мировања: шиљци',
                   loops='гурнута уназад са 5 rad/s: петље', ax='φ', veff='U(θ) − E  (mJ)', th='θ',
                   turn='повратни углови', mn='регуларна прецесија'),
    }[lang]
    b = []
    deg = lambda x: num(math.degrees(x), lang, 1) + '°'
    b.append(text(160, 34, L['t1'], WHITE, 12.5, 'middle', True))
    X0, X1 = 40.0, 290.0
    PHI0, PHI1 = -12.0, 200.0
    PXD = 5.6                                                         # pixels per degree of theta
    x_of = lambda ph: X0 + (X1 - X0) * (math.degrees(ph) - PHI0) / (PHI1 - PHI0)
    top = 62.0
    for key, col in (('waves', BLUE), ('cusps', PINK), ('loops', GOLD)):
        r = runs[key]
        y_of = lambda th: top + PXD * (math.degrees(th) - 30.0)
        pts = [(x_of(s[2]), y_of(s[0])) for s in r['tr'][::25] if math.degrees(s[2]) <= PHI1]
        bottom = y_of(r['hi'])
        b.append(text(X0, top - 7, L[key], col, 10.5))
        b.append(line((X0, top), (X1, top), GREY, 0.7, '3 3', 0.8))
        b.append(line((X0, bottom), (X1, bottom), GREY, 0.7, '3 3', 0.8))
        b.append(text(X1 + 4, top + 3.5, deg(TH0), GREY, 9.5))
        b.append(text(X1 + 4, bottom + 3.5, deg(r['hi']), GREY, 9.5))
        b.append(polyline(pts, col, 1.6))
        b.append(dot(pts[0], 2.8, WHITE))
        top = bottom + 31.0
    axis_y = top - 12.0
    b.append(line((X0, axis_y), (X1, axis_y), GREY, 0.8, opacity=0.7))
    for d in (0, 60, 120, 180):
        x = X0 + (X1 - X0) * (d - PHI0) / (PHI1 - PHI0)
        b.append(line((x, axis_y - 3), (x, axis_y + 3), GREY, 0.8))
        b.append(text(x, axis_y + 14, f'{d}°', GREY, 9.5, 'middle'))
    b.append(text(X1 + 4, axis_y + 4, L['ax'], GREY, 11))
    # right panel: the effective potential of the release from rest
    c = runs['cusps']
    U0, U1, V0, V1 = 368.0, 512.0, 252.0, 66.0
    TMIN, TMAX = 26.0, 42.0
    vals = [(c['veff'](math.radians(TMIN + (TMAX - TMIN) * i / 200)) - c['E']) * 1e3 for i in range(201)]
    VMIN, VMAX = -1.0, 1.4
    Q = lambda thd, v: (U0 + (U1 - U0) * (thd - TMIN) / (TMAX - TMIN), V0 + (V1 - V0) * (v - VMIN) / (VMAX - VMIN))
    b.append(text(440, 34, L['t2'], WHITE, 12.5, 'middle', True))
    b.append(line(Q(TMIN, VMIN), Q(TMAX, VMIN), GREY, 0.8, opacity=0.7))
    b.append(line(Q(TMIN, VMIN), Q(TMIN, VMAX), GREY, 0.8, opacity=0.7))
    b.append(line(Q(TMIN, 0), Q(TMAX, 0), GREY, 0.6, '3 3', 0.8))
    for v in (-0.5, 0, 0.5, 1.0):
        b.append(line((Q(TMIN, v)[0] - 3, Q(TMIN, v)[1]), (Q(TMIN, v)[0] + 3, Q(TMIN, v)[1]), GREY, 0.8))
        b.append(text(Q(TMIN, v)[0] - 6, Q(TMIN, v)[1] + 3.5, num(v, lang, 1), GREY, 9.5, 'end'))
    for thd in (30, 35, 40):
        b.append(line((Q(thd, VMIN)[0], Q(thd, VMIN)[1] - 3), (Q(thd, VMIN)[0], Q(thd, VMIN)[1] + 3), GREY, 0.8))
        b.append(text(Q(thd, VMIN)[0], Q(thd, VMIN)[1] + 14, f'{thd}°', GREY, 9.5, 'middle'))
    b.append(text(Q(TMAX, VMIN)[0] + 4, Q(TMAX, VMIN)[1] + 14, L['th'], GREY, 11, 'middle'))
    b.append(text(Q(TMIN, VMAX)[0] - 30, Q(TMIN, VMAX)[1] - 8, L['veff'], GREY, 10))
    pts = [Q(TMIN + (TMAX - TMIN) * i / 200, v) for i, v in enumerate(vals) if v <= VMAX]
    b.append(polyline(pts, WHITE, 1.8))
    lo, hi = math.degrees(c['lo']), math.degrees(c['hi'])
    b.append(line(Q(lo, 0), Q(hi, 0), PINK, 2.4))
    b.append(dot(Q(lo, 0), 3.4, PINK, WHITE))
    b.append(dot(Q(hi, 0), 3.4, PINK, WHITE))
    imin = min(range(201), key=lambda i: vals[i])
    thmin = TMIN + (TMAX - TMIN) * imin / 200
    b.append(dot(Q(thmin, vals[imin]), 3.2, GOLD))
    b.append(text(Q(thmin, vals[imin])[0], Q(thmin, vals[imin])[1] + 16, L['mn'], GOLD, 10, 'middle'))
    b.append(text(Q((lo + hi) / 2, 0)[0], Q((lo + hi) / 2, 0)[1] - 24, L['turn'], PINK, 10, 'middle'))
    b.append(text(440, 300, f'{deg(c["lo"])} ≤ θ ≤ {deg(c["hi"])}', PINK, 11, 'middle'))
    write('top', lang, b)
    return thmin


check_action()
RES, LAM, ICPT, T_END, T_ONE = check_double()
RUNS, TOPN = check_top()
for lang in ('en', 'sr'):
    fig_action(lang)
    fig_double(lang, RES, LAM, ICPT, T_ONE)
    THMIN = fig_top(lang, RUNS)
c = RUNS['cusps']
print(f'figures written to {OUT}; double pendulum: growth rate {LAM:.3f} 1/s (fit up to {T_END:.2f} s), '
      f'distance 1 m at {T_ONE:.2f} s; top: slow {TOPN["slow"]:.3f}, steady {TOPN["om1"]:.3f} and {TOPN["om2"]:.2f} rad/s, '
      f'sleeping {TOPN["sleep"]:.1f} rad/s, nutation {TOPN["nut"]:.2f} rad/s; release from rest: '
      f'{math.degrees(c["lo"]):.2f} to {math.degrees(c["hi"]):.2f} deg, period {c["per"]:.4f} s, mean precession '
      f'{c["mean"]:.3f} rad/s, bottom of the well at {THMIN:.2f} deg')
