"""Figures for lesson `hamiltonian_quantum_transition` (Hamiltonian mechanics: phase space, the symplectic form and quantization).

Figure 1 (legendre_*.svg): the Legendre transformation of the relativistic Lagrangian
L(v) = -sqrt(1 - v^2) (units m = c = 1), whose graph is a half-circle. Left: the tangent of the
slope p = 0.75 touches at v = 0.6 and cuts the vertical axis at -H = -1.25; the parabola
-1 + v^2 / 2 is Newton's Lagrangian. Right: the Hamiltonian H(p) = sqrt(1 + p^2), a hyperbola, and
Newton's 1 + p^2 / 2. The script checks H as a supremum over v and the return L = sup (p v - H).

Figure 2 (liouville_*.svg): the pendulum H = p^2 / 2 - cos q. Left: a disc of states and its
images at three later times, on the level curves of H. Right: the area of the image divided by
the area of the disc, for the pendulum (constant) and for the pendulum with the friction
p' = -sin q - 2 gamma p (it falls as exp(-2 gamma t)). The script integrates the boundary of the
disc by the Runge-Kutta method of order four and measures the areas of the polygons.

Figure 3 (quanta_*.svg): the oscillator in the plane (q / q0, p / p0) with q0 p0 = hbar. Left:
the orbits of the energies (n + 1/2) hbar omega are circles of the radii sqrt(2n + 1); every ring
between two of them has the area h. Right: the number of levels below the energy E, a staircase,
against the area enclosed by the orbit of the energy E divided by h, a straight line.

The script also checks the numbers of the worked examples of the page, the bracket of two
components of the angular momentum, and Groenewold's obstruction by exact arithmetic.

Usage: python3 figures/hamilton.py <out_dir>
"""
import math
import random
import sys
from fractions import Fraction
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24'


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{s}</text>'


def polyline(points, color, width, dash=None, opacity=None, fill='none', fill_opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + (' Z' if fill != 'none' else '')
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    extra += f' fill-opacity="{fill_opacity}"' if fill_opacity else ''
    return (f'  <path d="{d}" fill="{fill}" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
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


def rk4(f, s, h):
    k1 = f(s)
    k2 = f(tuple(x + h / 2 * k for x, k in zip(s, k1)))
    k3 = f(tuple(x + h / 2 * k for x, k in zip(s, k2)))
    k4 = f(tuple(x + h * k for x, k in zip(s, k3)))
    return tuple(x + h / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(s, k1, k2, k3, k4))


def close(a, b, tol):
    return abs(a - b) <= tol


# ------------------------------------------------------------------ 1. the Legendre transformation
V0 = 0.6
P0 = V0 / math.sqrt(1 - V0 ** 2)          # 0.75
H0 = 1 / math.sqrt(1 - V0 ** 2)           # 1.25


def lag(v):
    return -math.sqrt(1 - v * v)


def ham(p):
    return math.sqrt(1 + p * p)


def check_legendre():
    assert close(P0, 0.75, 1e-12) and close(H0, 1.25, 1e-12)
    # the tangent at v0 cuts the vertical axis at -H
    assert close(lag(V0) - P0 * V0, -H0, 1e-12)
    # H(p) is the greatest value of p v - L(v), and L(v) the least value of p v - H(p) turned round
    for p in (-1.5, -0.3, 0.75, 2.0):
        best = max(p * v - lag(v) for v in (i / 200000 - 1 for i in range(1, 400000)))
        assert close(best, ham(p), 1e-9), (p, best)
    best = max(V0 * (i / 10000 - 5) - ham(i / 10000 - 5) for i in range(100001))
    assert close(best, lag(V0), 1e-8)
    # Newton's Hamiltonian at the same momentum, and the energy of an electron in MeV
    newton = 1 + P0 ** 2 / 2
    assert close(newton, 1.28125, 1e-12) and close(newton / H0 - 1, 0.025, 1e-12)
    assert close(H0 ** 2 - P0 ** 2, 1, 1e-12)
    assert close(0.51100 * H0, 0.6387, 5e-5)
    # exercise: the transform of v^4 / 4 is (3/4) p^(4/3)
    p = 2.0
    best = max(p * (i / 100000) - (i / 100000) ** 4 / 4 for i in range(300001))
    assert close(best, 0.75 * p ** (4 / 3), 1e-9) and close(0.75 * p ** (4 / 3), 1.8899, 5e-5)


def fig_legendre(lang):
    sr = lang == 'sr'
    b = [text(152, 30, 'тангента нагиба p' if sr else 'the tangent of the slope p', WHITE, 13, 'middle', True),
         text(418, 30, 'хамилтонијан H(p)' if sr else 'the Hamiltonian H(p)', WHITE, 13, 'middle', True)]
    # left: v in [-1.2, 1.2], y in [-1.5, 0.2]
    X0, SX, Y0, SY = 152, 96, 62, 124

    def P(v, y):
        return (X0 + SX * v, Y0 - SY * y)
    b.append(line(P(-1.22, 0), P(1.22, 0), GREY, 1))
    b.append(line(P(0, 0.12), P(0, -1.5), GREY, 1))
    b.append(text(P(1.22, 0)[0] + 4, P(0, 0)[1] + 4, 'v', GREY, 12))
    for v in (-1, 1):
        b.append(line(P(v, 0.02), P(v, -0.02), GREY, 1))
        b.append(text(P(v, 0)[0], P(v, 0)[1] - 7, num(v, lang, 0), GREY, 10, 'middle'))
    b.append(polyline([P(v, -1 + v * v / 2) for v in (i / 50 - 1.2 for i in range(121))], GREY, 1.2, '4 3'))
    b.append(polyline([P(math.sin(a), -math.cos(a)) for a in (i * math.pi / 200 - math.pi / 2 for i in range(201))],
                      BLUE, 2.2))
    b.append(line(P(-0.25, lag(V0) + P0 * (-0.25 - V0)), P(1.2, lag(V0) + P0 * (1.2 - V0)), GOLD, 1.6))
    b.append(line(P(0, 0), P(0, -H0), PINK, 2.4))
    b.append(dot(P(V0, lag(V0)), 4, GOLD, '#050811'))
    b.append(dot(P(0, -H0), 4, PINK, '#050811'))
    b.append(text(P(-0.95, 0)[0], P(0, -0.2)[1], 'L = −√(1 − v²)', BLUE, 10.5))
    b.append(text(P(-0.07, 0)[0], P(0, -0.66)[1], 'H = ' + num(H0, lang), PINK, 11, 'end'))
    b.append(text(P(0.64, 0)[0] + 4, P(0, -0.86)[1], 'v = ' + num(V0, lang, 1), GOLD, 11))
    b.append(text(P(0.52, 0)[0], P(0, -0.33)[1], 'p = ' + num(P0, lang), GOLD, 11))
    b.append(text(P(-1.2, 0)[0], P(0, -1.36)[1], ('Њутн: ' if sr else 'Newton: ') + '−1 + v²/2', GREY, 10.5))
    b.append(text(152, 268, 'одсечак тангенте на оси је −H(p)' if sr else 'the tangent cuts the axis at −H(p)',
                  PINK, 11.5, 'middle'))
    b.append(text(152, 286, 'јединице: m = c = 1' if sr else 'units: m = c = 1', GREY, 10.5, 'middle'))
    # right: p in [-2, 2], H in [0, 3]
    U0, SU, W0, SW = 418, 46, 238, 56

    def Q(p, h):
        return (U0 + SU * p, W0 - SW * h)
    b.append(line(Q(-2.1, 0), Q(2.1, 0), GREY, 1))
    b.append(line(Q(0, 0), Q(0, 3.05), GREY, 1))
    b.append(text(Q(2.1, 0)[0] + 4, Q(0, 0)[1] + 4, 'p', GREY, 12))
    for h in (1, 2, 3):
        b.append(line(Q(-0.05, h), Q(0.05, h), GREY, 1))
        b.append(text(Q(0, h)[0] - 8, Q(0, h)[1] + 4, num(h, lang, 0), GREY, 10, 'end'))
    for p in (-2, -1, 1, 2):
        b.append(line(Q(p, 0.04), Q(p, -0.04), GREY, 1))
        b.append(text(Q(p, 0)[0], Q(p, 0)[1] + 14, num(p, lang, 0), GREY, 10, 'middle'))
    b.append(polyline([Q(p, abs(p)) for p in (-2, 0, 2)], GREY, 0.8, None, 0.6))
    b.append(polyline([Q(p, 1 + p * p / 2) for p in (i / 50 - 2 for i in range(201))], GREY, 1.2, '4 3'))
    b.append(polyline([Q(p, ham(p)) for p in (i / 50 - 2 for i in range(201))], PINK, 2.2))
    b.append(dot(Q(P0, H0), 4, GOLD, '#050811'))
    b.append(text(Q(0.15, 0)[0], Q(0, 2.6)[1], '1 + p²/2', GREY, 10.5))
    b.append(text(Q(1.02, 0)[0], Q(0, 0.5)[1], '√(1 + p²)', PINK, 11))
    b.append(text(418, 268, 'кружница прелази у хиперболу' if sr else 'the circle turns into a hyperbola',
                  PINK, 11.5, 'middle'))
    b.append(text(418, 286, 'H(' + num(P0, lang) + ') = ' + num(H0, lang), GOLD, 10.5, 'middle'))
    write('legendre', lang, b)


# ------------------------------------------------------------------ 2. Liouville's theorem
GAMMA = 0.1
CENTRE, RADIUS = (0.0, 1.0), 0.45
TIMES = (0.0, 3.0, 6.0, 9.0)
NPTS = 720
STEP = 0.01


def pend(s):
    return (s[1], -math.sin(s[0]))


def pend_damped(s):
    return (s[1], -math.sin(s[0]) - 2 * GAMMA * s[1])


def area(poly):
    return 0.5 * sum(x1 * y2 - x2 * y1 for (x1, y1), (x2, y2) in zip(poly, poly[1:] + poly[:1]))


def carry(field, tmax, every):
    """The boundary of the disc carried by the flow; a list of (t, polygon)."""
    poly = [(CENTRE[0] + RADIUS * math.cos(2 * math.pi * i / NPTS),
             CENTRE[1] + RADIUS * math.sin(2 * math.pi * i / NPTS)) for i in range(NPTS)]
    out = [(0.0, poly)]
    steps = round(tmax / STEP)
    for n in range(1, steps + 1):
        poly = [rk4(field, s, STEP) for s in poly]
        if n % every == 0:
            out.append((n * STEP, poly))
    return out


def check_liouville():
    free = carry(pend, 10.0, 50)
    damp = carry(pend_damped, 10.0, 50)
    a0 = area(free[0][1])
    assert close(a0, math.pi * RADIUS ** 2, 2e-5 * a0)
    for t, poly in free:
        assert close(area(poly) / a0, 1, 2e-4), (t, area(poly) / a0)
        assert all(abs(q) < math.pi for q, _ in poly)
    for t, poly in damp:
        assert close(area(poly) / a0, math.exp(-2 * GAMMA * t), 2e-4), (t, area(poly) / a0)
    # the energy of every point of the free disc is below the separatrix, and is kept
    e0 = [p * p / 2 - math.cos(q) for q, p in free[0][1]]
    e1 = [p * p / 2 - math.cos(q) for q, p in free[-1][1]]
    assert max(e0) < 1 and max(abs(a - b) for a, b in zip(e0, e1)) < 1e-8
    assert close(math.pi * RADIUS ** 2, 0.636, 5e-4)
    assert close(math.log(2) / (2 * GAMMA), 3.47, 5e-3) and close(math.exp(-1.8), 0.165, 5e-4)
    assert close(math.exp(-1), 0.368, 5e-4)
    assert close(math.log(1000) / 0.1, 69.1, 5e-2)     # the exercise: one thousandth with gamma = 0.05
    # equilibria: the matrix of the linearized field has the trace zero; a centre and a saddle
    for cq, want in ((1.0, -1.0), (-1.0, 1.0)):       # cos q at q = 0 and at q = pi; want = lambda^2
        assert close(-cq, want, 1e-12)
    return free, damp, a0


def level(e, n=240):
    """The level curve H = e of the pendulum as a list of branches (lists of points)."""
    if e < 1:
        qm = math.acos(-e)
        up = [(q, math.sqrt(max(0.0, 2 * (e + math.cos(q))))) for q in (qm * (2 * i / n - 1) for i in range(n + 1))]
        return [up + [(q, -p) for q, p in reversed(up)]]
    up = [(q, math.sqrt(max(0.0, 2 * (e + math.cos(q))))) for q in (math.pi * (2 * i / n - 1) for i in range(n + 1))]
    return [up, [(q, -p) for q, p in up]]


def fig_liouville(lang, free, damp, a0):
    sr = lang == 'sr'
    b = [text(152, 30, 'круг стања ношен током' if sr else 'a disc of states carried by the flow', WHITE, 13,
              'middle', True),
         text(418, 30, 'површина слике круга' if sr else 'the area of its image', WHITE, 13, 'middle', True)]
    X0, SX, Y0, SY = 152, 37, 150, 37

    def P(q, p):
        return (X0 + SX * q, Y0 - SY * p)
    b.append(line(P(-math.pi, 0), P(math.pi, 0), GREY, 0.8, None, 0.7))
    b.append(line(P(0, -2.35), P(0, 2.35), GREY, 0.8, None, 0.7))
    b.append(text(P(math.pi, 0)[0] + 4, P(0, 0)[1] + 4, 'q', GREY, 12))
    b.append(text(P(0, 0)[0] + 6, P(0, 2.35)[1] + 6, 'p', GREY, 12))
    for e in (-0.6, -0.1, 0.45, 1.0, 1.9):
        for branch in level(e):
            b.append(polyline([P(q, p) for q, p in branch], GREY, 0.9 if e != 1.0 else 1.3, None, 0.75))
    snaps = {round(t, 2): poly for t, poly in free}
    for t, col in zip(TIMES, (WHITE, BLUE, PINK, GOLD)):
        poly = snaps[round(t, 2)]
        b.append(polyline([P(q, p) for q, p in poly[::4]], col, 1.4, None, None, col, 0.35))
    for t, col in zip(TIMES, (WHITE, BLUE, PINK, GOLD)):
        poly = snaps[round(t, 2)]
        cq, cp = sum(q for q, _ in poly) / len(poly), sum(p for _, p in poly) / len(poly)
        r = math.hypot(cq, cp)
        far = max(math.hypot(q, p) for q, p in poly)
        x, y = P(cq / r * (far + 0.3), cp / r * (far + 0.3))
        b.append(text(x, y + 4, 't = ' + num(t, lang, 0), col, 11, 'middle'))
    b.append(text(152, 268, ('свака слика има површину ' if sr else 'every image has the area ') + num(a0, lang, 3),
                  WHITE, 11.5, 'middle'))
    b.append(text(152, 286, 'клатно, H = p²/2 − cos q' if sr else 'the pendulum, H = p²/2 − cos q', GREY, 10.5, 'middle'))
    # right: the ratio of areas against time
    U0, U1, W0, W1 = 330, 505, 232, 72

    def Q(t, r):
        return (U0 + (U1 - U0) * t / 10, W0 - (W0 - W1) * r)
    b.append(line(Q(0, 0), Q(10.3, 0), GREY, 1))
    b.append(line(Q(0, 0), Q(0, 1.12), GREY, 1))
    b.append(text(Q(10.3, 0)[0] + 3, Q(0, 0)[1] + 4, 't', GREY, 12))
    for r in (0.5, 1.0):
        b.append(line(Q(-0.15, r), Q(0.15, r), GREY, 1))
        b.append(text(Q(0, r)[0] - 7, Q(0, r)[1] + 4, num(r, lang, 1), GREY, 10, 'end'))
    for t in (5, 10):
        b.append(line(Q(t, 0.02), Q(t, -0.02), GREY, 1))
        b.append(text(Q(t, 0)[0], Q(t, 0)[1] + 14, num(t, lang, 0), GREY, 10, 'middle'))
    b.append(polyline([Q(t, math.exp(-2 * GAMMA * t)) for t in (i / 10 for i in range(101))], PINK, 2))
    b.append(polyline([Q(0, 1), Q(10, 1)], BLUE, 2))
    for (t, poly), (_, polyd) in zip(free[::2], damp[::2]):
        b.append(dot(Q(t, area(poly) / a0), 2.3, WHITE))
        b.append(dot(Q(t, area(polyd) / a0), 2.3, WHITE))
    b.append(text(Q(5, 0)[0], Q(0, 1.07)[1], 'клатно: површина очувана' if sr else 'pendulum: the area is kept',
                  BLUE, 11, 'middle'))
    b.append(text(Q(4.1, 0)[0], Q(0, 0.56)[1], 'са трењем:' if sr else 'with friction:', PINK, 11))
    b.append(text(Q(4.1, 0)[0], Q(0, 0.46)[1], 'A(t) = A(0) e^(−' + num(2 * GAMMA, lang, 1) + ' t)', PINK, 11))
    b.append(text(418, 268, 'A(t) / A(0)', GREY, 11.5, 'middle'))
    b.append(text(418, 286, 'тачке: измерене површине многоуглова' if sr else 'dots: measured areas of the polygons',
                  GREY, 10.5, 'middle'))
    write('liouville', lang, b)


# ------------------------------------------------------------------ 3. quanta
HBAR, H_PLANCK, M_E, EV, A_BOHR = 1.054571817e-34, 6.62607015e-34, 9.1093837e-31, 1.602176634e-19, 5.29177e-11


def check_quanta():
    # rings of equal area: pi (2n + 3) - pi (2n + 1) = 2 pi, in units of hbar, which is h
    for n in range(5):
        assert close(math.pi * (2 * n + 3) - math.pi * (2 * n + 1), H_PLANCK / HBAR, 1e-8)
    # the staircase stays within one half of the line
    for i in range(1, 550):
        x = i / 100
        assert abs(math.floor(x + 0.5) - x) <= 0.5 + 1e-12
    # a mass on a spring: 0.1 kg, 10 rad/s, amplitude 5 cm
    m, w, amp = 0.1, 10.0, 0.05
    e = 0.5 * m * w * w * amp * amp
    act = e / w
    assert close(e, 0.0125, 1e-12) and close(act, 1.25e-3, 1e-12)
    assert close(2 * math.pi * act, 7.854e-3, 5e-7)
    cells = 2 * math.pi * act / H_PLANCK
    assert close(cells / 1e31, 1.185, 5e-4) and close(e / (HBAR * w) / 1e31, 1.185, 5e-4)
    # the half-axes of the orbit and its area
    assert close(math.pi * amp * (m * w * amp), 2 * math.pi * act, 1e-15)
    # the uncertainty relation for an electron held within the Bohr radius
    sp = HBAR / (2 * A_BOHR)
    kin = sp * sp / (2 * M_E) / EV
    assert close(sp / 1e-25, 9.96, 5e-3) and close(kin, 3.40, 5e-3)
    assert close(HBAR ** 2 / (2 * M_E * A_BOHR ** 2) / EV, 13.6, 5e-2)
    return cells


def fig_quanta(lang):
    sr = lang == 'sr'
    b = [text(152, 30, 'орбите са E = (n + ½)ħω' if sr else 'the orbits with E = (n + ½)ħω', WHITE, 13, 'middle', True),
         text(418, 30, 'број стања испод енергије E' if sr else 'the states below the energy E', WHITE, 13, 'middle',
              True)]
    X0, Y0, S = 152, 150, 31
    for n in range(4, -1, -1):
        col = BLUE if n % 2 == 0 else PINK
        b.append(f'  <circle cx="{X0}" cy="{Y0}" r="{S * math.sqrt(2 * n + 1):.2f}" fill="{col}" '
                 f'fill-opacity="0.22" stroke="{col}" stroke-width="1.3"/>')
        if n:
            b.append(f'  <circle cx="{X0}" cy="{Y0}" r="{S * math.sqrt(2 * n - 1):.2f}" fill="#050811"/>')
    for n in range(5):
        col = BLUE if n % 2 == 0 else PINK
        b.append(f'  <circle cx="{X0}" cy="{Y0}" r="{S * math.sqrt(2 * n + 1):.2f}" fill="none" stroke="{col}" '
                 f'stroke-width="1.3"/>')
    b.append(line((X0 - 3.3 * S, Y0), (X0 + 3.3 * S, Y0), GREY, 0.8, None, 0.8))
    b.append(line((X0, Y0 + 3.3 * S), (X0, Y0 - 3.3 * S), GREY, 0.8, None, 0.8))
    b.append(text(X0 + 3.3 * S + 4, Y0 + 4, 'q', GREY, 12))
    b.append(text(X0 + 6, Y0 - 3.3 * S + 8, 'p', GREY, 12))
    for n in range(5):
        r = S * (math.sqrt(2 * n + 1) + (math.sqrt(2 * n - 1) if n else 0)) / 2
        b.append(text(X0 + r * math.cos(0.62), Y0 - r * math.sin(0.62) + 4, str(n), WHITE, 10.5, 'middle'))
    b.append(text(152, 268, 'сваки прстен има површину h = 2πħ' if sr else 'every ring has the area h = 2πħ', WHITE,
                  11.5, 'middle'))
    b.append(text(152, 286, 'осцилатор, n = 0, 1, 2, 3, 4' if sr else 'the oscillator, n = 0, 1, 2, 3, 4', GREY, 10.5,
                  'middle'))
    U0, U1, W0, W1 = 330, 505, 232, 66

    def Q(x, n):
        return (U0 + (U1 - U0) * x / 5.5, W0 - (W0 - W1) * n / 5.5)
    b.append(line(Q(0, 0), Q(5.7, 0), GREY, 1))
    b.append(line(Q(0, 0), Q(0, 5.7), GREY, 1))
    for k in range(1, 6):
        b.append(line(Q(k, 0.07), Q(k, -0.07), GREY, 1))
        b.append(text(Q(k, 0)[0], Q(k, 0)[1] + 14, str(k), GREY, 10, 'middle'))
        b.append(line(Q(-0.07, k), Q(0.07, k), GREY, 1))
        b.append(text(Q(0, k)[0] - 7, Q(0, k)[1] + 4, str(k), GREY, 10, 'end'))
    b.append(polyline([Q(0, 0), Q(5.5, 5.5)], GOLD, 1.6, '5 3'))
    stairs = [Q(0, 0)]
    for k in range(5):
        stairs += [Q(k + 0.5, k), Q(k + 0.5, k + 1)]
    stairs.append(Q(5.5, 5))
    b.append(polyline(stairs, PINK, 2))
    b.append(text(Q(0.35, 0)[0], Q(0, 4.6)[1], 'површина / h' if sr else 'area / h', GOLD, 11))
    b.append(text(Q(3.2, 0)[0], Q(0, 1.55)[1], 'N(E)', PINK, 11))
    b.append(text(418, 268, 'E / ħω', GREY, 11.5, 'middle'))
    b.append(text(418, 286, 'једно стање на површину h' if sr else 'one state for each area h', GOLD, 10.5, 'middle'))
    write('quanta', lang, b)


# ------------------------------------------------------------------ 4. brackets and Groenewold
def check_angular():
    """{Lx, Ly} = Lz for L = q x p, by central differences (exact for these polynomials up to rounding)."""
    def lx(s):
        return s[1] * s[5] - s[2] * s[4]

    def ly(s):
        return s[2] * s[3] - s[0] * s[5]

    def lz(s):
        return s[0] * s[4] - s[1] * s[3]

    def d(f, s, i, h=1e-3):
        a, b = list(s), list(s)
        a[i] += h
        b[i] -= h
        return (f(a) - f(b)) / (2 * h)
    rnd = random.Random(18)
    for _ in range(20):
        s = [rnd.uniform(-2, 2) for _ in range(6)]
        br = sum(d(lx, s, i) * d(ly, s, i + 3) - d(lx, s, i + 3) * d(ly, s, i) for i in range(3))
        assert close(br, lz(s), 1e-8), (br, lz(s))


def w_mul_gen(x, g):
    """x times a generator on the right, in the algebra with q p - p q = c; monomials q^a p^b c^k."""
    z = {}
    for (a, b, k), v in x.items():
        if g == 'p':
            terms = [((a, b + 1, k), v)]
        else:                                   # p^b q = q p^b - b c p^(b-1)
            terms = [((a + 1, b, k), v)] + ([((a, b - 1, k + 1), -b * v)] if b else [])
        for m, t in terms:
            z[m] = z.get(m, 0) + t
            if z[m] == 0:
                del z[m]
    return z


def w_word(w):
    x = {(0, 0, 0): Fraction(1)}
    for g in w:
        x = w_mul_gen(x, g)
    return x


def w_add(x, y, s=1):
    z = dict(x)
    for m, v in y.items():
        z[m] = z.get(m, 0) + s * v
        if z[m] == 0:
            del z[m]
    return z


def w_mul(x, y):
    z = {}
    for (a, b, k), v in y.items():
        t = x
        for g in 'q' * a + 'p' * b:
            t = w_mul_gen(t, g)
        z = w_add(z, {(m[0], m[1], m[2] + k): c * v for m, c in t.items()})
    return z


def w_comm(x, y):
    return w_add(w_mul(x, y), w_mul(y, x), -1)


def check_groenewold():
    q, p = w_word('q'), w_word('p')
    assert w_comm(q, p) == {(0, 0, 1): 1}
    t1 = w_comm(w_word('qqq'), w_word('ppp'))
    w1 = w_add(w_word('qqp'), w_word('pqq'))
    w2 = w_add(w_word('qpp'), w_word('ppq'))
    t2 = w_comm(w1, w2)
    # [q^3, p^3] / 9c and [q^2 p, q p^2] / 3c, both candidates for the operator of q^2 p^2
    assert t1 == {(2, 2, 1): 9, (1, 1, 2): -18, (0, 0, 3): 6}
    assert t2 == {(2, 2, 1): 12, (1, 1, 2): -24, (0, 0, 3): 4}
    diff = w_add({m: v * 4 for m, v in t1.items()}, {m: v * 3 for m, v in t2.items()}, -1)
    assert diff == {(0, 0, 3): 12}
    # quadratic polynomials: the commutator is c times the operator of the bracket
    qp = w_add(w_word('qp'), w_word('pq'))          # twice the symmetric product
    assert w_comm(w_word('qq'), w_word('pp')) == {(1, 1, 1): 4, (0, 0, 2): -2}
    assert {(m[0], m[1], m[2] + 1): 2 * v for m, v in qp.items()} == {(1, 1, 1): 4, (0, 0, 2): -2}
    assert w_comm(w_word('qq'), qp) == {(2, 0, 1): 4} and w_comm(qp, w_word('pp')) == {(0, 2, 1): 4}
    # the three orderings of q p: q p, p q and the symmetric one differ by c and c / 2
    assert w_add(w_word('qp'), w_word('pq'), -1) == {(0, 0, 1): 1}


if __name__ == '__main__':
    check_legendre()
    free, damp, a0 = check_liouville()
    cells = check_quanta()
    check_angular()
    check_groenewold()
    for lang in ('en', 'sr'):
        fig_legendre(lang)
        fig_liouville(lang, free, damp, a0)
        fig_quanta(lang)
    print(f'figures written to {OUT}; Legendre: p = {P0:.2f}, H = {H0:.2f}, Newton {1 + P0 ** 2 / 2:.5f}; '
          f'disc of the area {a0:.4f}, kept to 2e-4 for the pendulum, exp(-0.2 t) with friction; '
          f'spring: {cells:.4g} cells of the area h; Groenewold: 4 [q^3, p^3] - 3 [q^2 p, q p^2] = 12 c^3')
