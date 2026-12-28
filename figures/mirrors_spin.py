"""SVGs for lesson `reflections_spin_quantum_jumps` (reflections, spin and quantum jumps), English and Serbian.

reflections_spin_quantum_jumps_a: two mirrors make one motion, in Poincare's upper half-plane.
        Elliptic: mirrors = half-circles centred at -+tan(22.5 deg) through i (angle 45 deg);
                  their product is the rotation about i by 90 deg; orbit = hyperbolic circle about i.
        Parabolic: mirrors Re z = -1/2 and Re z = 1/2 (parallel, they meet at infinity);
                  product z -> z + 2; orbit = horocycle Im z = const.
        Hyperbolic: mirrors |z| = 1 and |z| = 3/2 (common perpendicular: the imaginary axis);
                  product z -> (3/2)^2 z = 2.25 z; orbit = ray from 0 (an equidistant curve).
        A point P, its image P' in the first mirror and P'' = image of P' in the second mirror
        are computed by the actual reflections (inversions).
reflections_spin_quantum_jumps_b: two flows on the Bloch sphere (orthographic view).
        Left: phase gate z -> e^{i phi} z: latitude circles turn about the axis |0>-|1> (elliptic).
        Right: no-click evolution of a decaying qubit z -> e^{-Gamma t/2} z: meridians flow from |1>
               to |0> (hyperbolic); dots at Gamma t = 0..4 on theta(t) = 2 arctan(e^{-Gamma t/2}).
reflections_spin_quantum_jumps_c: Grover's search as two mirrors, N = 16: sin(theta) = 1/4; states at theta, 3 theta, 5 theta,
        7 theta; oracle mirror = unmarked axis, diffusion mirror = line through |s>.
Run:  python3 figures/mirrors_spin.py <out_dir>
"""
import cmath
import math
import pathlib
import re
import sys

out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
out.mkdir(parents=True, exist_ok=True)
F = "font-family=\"'Inter', sans-serif\""
HEAD = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
        'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
        'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
BLUE, PINK, GOLD, PURPLE, WHITE, GREY, DIM = '#38bdf8', '#f472b6', '#fbbf24', '#a855f7', '#e2e8f0', '#94a3b8', '#64748b'


def esc(s):
    return s.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')


def rich(s, size):
    """Escape a label and turn every ^{...} into a raised, smaller tspan."""
    parts = re.split(r'\^\{([^}]*)\}', s)
    outp = esc(parts[0])
    for k in range(1, len(parts), 2):
        outp += f'<tspan dy="-{0.42 * size:.1f}" font-size="{0.72 * size:.1f}">{esc(parts[k])}</tspan>'
        outp += f'<tspan dy="{0.42 * size:.1f}">{esc(parts[k + 1])}</tspan>'
    return outp


def text(x, y, s, fill=WHITE, size=11, anchor=None, weight=None, style=None):
    a = f' text-anchor="{anchor}"' if anchor else ''
    w = f' font-weight="{weight}"' if weight else ''
    st = f' font-style="{style}"' if style else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{fill}" {F} font-size="{size}"{w}{st}{a}>{rich(s, size)}</text>'


def poly(pts, color, width=1.6, dash=None, opacity=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' stroke-opacity="{opacity}"' if opacity is not None else ''
    p = ' '.join(f'{x:.1f},{y:.1f}' for x, y in pts)
    return f'  <polyline points="{p}" fill="none" stroke="{color}" stroke-width="{width}"{d}{o}/>'


def head(tip, direction, color, size=7.0):
    """Filled arrowhead with its tip at `tip`, pointing along `direction` (screen coordinates)."""
    dx, dy = direction
    n = math.hypot(dx, dy)
    dx, dy = dx / n, dy / n
    bx, by = tip[0] - size * dx, tip[1] - size * dy
    l = (bx + 0.5 * size * dy, by - 0.5 * size * dx)
    r = (bx - 0.5 * size * dy, by + 0.5 * size * dx)
    return (f'  <path d="M {tip[0]:.1f} {tip[1]:.1f} L {l[0]:.1f} {l[1]:.1f} L {r[0]:.1f} {r[1]:.1f} Z" '
            f'fill="{color}"/>')


def dot(p, color, r=4.2, hollow=False):
    if hollow:
        return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="#050811" stroke="{color}" stroke-width="1.6"/>'
    return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{color}" stroke="#050811" stroke-width="1.2"/>'


# ====================================================================== reflections_spin_quantum_jumps_a: three pencils, three motions
S, Y0 = 50.0, 246.0                       # px per unit, pixel row of the real axis
CX = (98.0, 272.0, 446.0)                 # panel centres (x of Re z = 0)
HALF = 80.0                               # half-width of a panel in px


def P(cx, z):
    return (cx + S * z.real, Y0 - S * z.imag)


def inv(z, c, R):
    """Inversion in the circle |z - c| = R (c real): the reflection in a hyperbolic line."""
    w = z - c
    return c + R * R / w.conjugate()


def refl_vert(z, a):
    """Reflection in the vertical line Re z = a."""
    return complex(2 * a - z.real, z.imag)


def half_circle(c, R, n=120):
    return [(c + R * math.cos(t), R * math.sin(t)) for t in (math.pi * k / n for k in range(n + 1))]


LA = {
    'en': dict(title='TWO MIRRORS, ONE MOTION (UPPER HALF-PLANE)',
               top=('intersecting mirrors', 'parallel mirrors', 'common perpendicular'),
               l1=('rotation by 90° about i', 'z ↦ z + 2 (horocyclic)', 'z ↦ 2.25 z (translation)'),
               l2=('elliptic · |tr| < 2', 'parabolic · |tr| = 2', 'hyperbolic · |tr| > 2')),
    'sr': dict(title='ДВА ОГЛЕДАЛА, ЈЕДНО КРЕТАЊЕ (ГОРЊА ПОЛУРАВАН)',
               top=('огледала се секу', 'паралелна огледала', 'заједничка нормала'),
               l1=('ротација за 90° око i', 'z ↦ z + 2 (орицикличка)', 'z ↦ 2,25 z (транслација)'),
               l2=('елиптичко · |tr| < 2', 'параболичко · |tr| = 2', 'хиперболичко · |tr| > 2')),
}

C1 = math.tan(math.radians(22.5))         # mirrors of panel 1: centres -+C1, radius R1, both through i
R1 = math.hypot(1.0, C1)
RHO = 0.75                                # orbit: hyperbolic circle of radius RHO about i
OC, OR = math.cosh(RHO), math.sinh(RHO)   # its Euclidean centre i*OC and radius OR


def label(p, s, dx, dy, anchor=None):
    return text(p[0] + dx, p[1] + dy, s, WHITE, 10.5, anchor, style='italic')


def panel_a(lang, T):
    s = []
    cx1, cx2, cx3 = CX
    # real axes (ideal boundary) of the three panels
    for cx in CX:
        s.append(f'  <line x1="{cx - HALF:.1f}" y1="{Y0}" x2="{cx + HALF:.1f}" y2="{Y0}" stroke="{DIM}" stroke-width="1.2"/>')
    # ---- panel 1: elliptic
    orbit = [P(cx1, complex(OR * math.cos(t), OC + OR * math.sin(t))) for t in (2 * math.pi * k / 160 for k in range(161))]
    s.append(poly(orbit, PURPLE, 1.3, '4 4', 0.8))
    s.append(poly([P(cx1, complex(x, y)) for x, y in half_circle(-C1, R1)], BLUE, 2.2))
    s.append(poly([P(cx1, complex(x, y)) for x, y in half_circle(C1, R1)], PINK, 2.2))
    # P on the orbit, then reflect in mirror a (centre -C1) and in mirror b (centre +C1)
    w = cmath.rect(math.tanh(RHO / 2), math.radians(-40))   # a point at distance RHO from i (Cayley disc)
    p0 = 1j * (1 + w) / (1 - w)
    p1 = inv(p0, -C1, R1)
    p2 = inv(p1, C1, R1)
    # arrow along the orbit from p0 to p2 (the rotation)
    a0 = math.atan2(p0.imag - OC, p0.real)
    a2 = math.atan2(p2.imag - OC, p2.real)
    da = (a2 - a0) % (2 * math.pi)
    if da > math.pi:
        da -= 2 * math.pi
    arc = [P(cx1, complex(OR * math.cos(a0 + da * k / 40), OC + OR * math.sin(a0 + da * k / 40))) for k in range(5, 36)]
    s.append(poly(arc, GOLD, 1.8))
    s.append(head(arc[-1], (arc[-1][0] - arc[-3][0], arc[-1][1] - arc[-3][1]), GOLD))
    s.append(dot(P(cx1, 1j), WHITE, 3.0))
    s.append(text(P(cx1, 1j)[0] + 7, P(cx1, 1j)[1] + 4, 'i', WHITE, 11, style='italic'))
    s += [dot(P(cx1, p0), GOLD), dot(P(cx1, p1), GOLD, hollow=True), dot(P(cx1, p2), GOLD)]
    s += [label(P(cx1, p0), 'P', 8, 4), label(P(cx1, p1), 'P′', 7, 13), label(P(cx1, p2), 'P″', -8, 4, 'end')]
    # ---- panel 2: parabolic
    top = 3.3
    s.append(f'  <line x1="{cx2 - HALF:.1f}" y1="{Y0 - S * 1.5:.1f}" x2="{cx2 + HALF:.1f}" y2="{Y0 - S * 1.5:.1f}" stroke="{PURPLE}" stroke-opacity="0.8" stroke-width="1.3" stroke-dasharray="4 4"/>')
    s.append(f'  <line x1="{cx2 - S * 0.5:.1f}" y1="{Y0}" x2="{cx2 - S * 0.5:.1f}" y2="{Y0 - S * top:.1f}" stroke="{BLUE}" stroke-width="2.2"/>')
    s.append(f'  <line x1="{cx2 + S * 0.5:.1f}" y1="{Y0}" x2="{cx2 + S * 0.5:.1f}" y2="{Y0 - S * top:.1f}" stroke="{PINK}" stroke-width="2.2"/>')
    q0 = complex(-1.0, 1.5)
    q1 = refl_vert(q0, -0.5)
    q2 = refl_vert(q1, 0.5)
    y = Y0 - S * 1.5 - 13
    s.append(poly([(cx2 + S * q0.real + 4, y), (cx2 + S * q2.real - 6, y)], GOLD, 1.8))
    s.append(head((cx2 + S * q2.real - 2, y), (1, 0), GOLD))
    s += [dot(P(cx2, q0), GOLD), dot(P(cx2, q1), GOLD, hollow=True), dot(P(cx2, q2), GOLD)]
    s += [label(P(cx2, q), t, 0, 18, 'middle') for q, t in ((q0, 'P'), (q1, 'P′'), (q2, 'P″'))]
    s.append(text(cx2, Y0 - S * top - 6, '∞', WHITE, 14, 'middle'))
    # ---- panel 3: hyperbolic
    ang = math.radians(60)
    ray = [P(cx3, cmath.rect(r, ang)) for r in (0.0, 2.05)]
    s.append(poly(ray, PURPLE, 1.3, '4 4', 0.8))
    s.append(poly([P(cx3, 0j), P(cx3, 3.3j)], GREY, 1.0, '2 4', 0.8))
    s.append(poly([P(cx3, complex(x, y)) for x, y in half_circle(0.0, 1.0)], BLUE, 2.2))
    s.append(poly([P(cx3, complex(x, y)) for x, y in half_circle(0.0, 1.5)], PINK, 2.2))
    w0 = cmath.rect(0.8, ang)
    w1 = inv(w0, 0.0, 1.0)
    w2 = inv(w1, 0.0, 1.5)
    assert abs(w2 - 2.25 * w0) < 1e-12
    off = cmath.rect(0.17, ang + math.pi / 2)  # arrow drawn beside the ray
    a_from, a_to = P(cx3, w0 + off + cmath.rect(0.08, ang)), P(cx3, w2 + off - cmath.rect(0.06, ang))
    s.append(poly([a_from, a_to], GOLD, 1.8))
    s.append(head(a_to, (a_to[0] - a_from[0], a_to[1] - a_from[1]), GOLD))
    s += [dot(P(cx3, w0), GOLD), dot(P(cx3, w1), GOLD, hollow=True), dot(P(cx3, w2), GOLD)]
    s += [label(P(cx3, q), t, 8, 7) for q, t in ((w0, 'P'), (w1, 'P′'), (w2, 'P″'))]
    s.append(dot(P(cx3, 0j), WHITE, 3.0))
    s.append(text(P(cx3, 0j)[0], Y0 + 13, '0', WHITE, 10, 'middle'))
    # labels
    for k, cx in enumerate(CX):
        s.append(text(cx, 62, T['top'][k], WHITE, 11, 'middle', 'bold'))
        s.append(text(cx, Y0 + 30, T['l1'][k], GOLD, 10.5, 'middle'))
        s.append(text(cx, Y0 + 46, T['l2'][k], PURPLE, 10.5, 'middle', 'bold'))
    return s


for lang, T in LA.items():
    s = [HEAD, text(24, 32, T['title'], GREY, 12, weight='bold')]
    s += panel_a(lang, T)
    s.append('</svg>')
    (out / f'reflections_spin_quantum_jumps_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


# ====================================================================== reflections_spin_quantum_jumps_b: two flows on the Bloch sphere
RS, CYS = 88.0, 170.0
CXS = (140.0, 400.0)
ELEV, AZ = math.radians(16), math.radians(-25)


def sph(cx, th, ph):
    """Bloch angles (theta from |0> at the north pole, phi) -> screen point and depth (> 0: front)."""
    X, Y, Z = math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), math.cos(th)
    Xr = X * math.cos(AZ) - Y * math.sin(AZ)
    Yr = X * math.sin(AZ) + Y * math.cos(AZ)
    u = Xr
    v = Yr * math.sin(ELEV) + Z * math.cos(ELEV)
    depth = -Yr * math.cos(ELEV) + Z * math.sin(ELEV)
    return (cx + RS * u, CYS - RS * v), depth


def curve(cx, pts_th_ph):
    """Split a curve on the sphere into front (solid) and back (dashed) runs."""
    runs, cur, front = [], [], None
    for th, ph in pts_th_ph:
        p, d = sph(cx, th, ph)
        f = d >= 0
        if front is None or f == front:
            cur.append(p)
        else:
            cur.append(p)
            runs.append((front, cur))
            cur = [p]
        front = f
    runs.append((front, cur))
    return runs


def draw_curve(cx, pts, color, width):
    s = []
    for front, run in curve(cx, pts):
        if len(run) > 1:
            s.append(poly(run, color, width if front else 1.0, None if front else '3 4', 1.0 if front else 0.45))
    return s


LB = {
    'en': dict(title='TWO FLOWS ON THE BLOCH SPHERE', l1=('phase gate: z ↦ e^{iφ} z', 'no click: z ↦ e^{−Γt/2} z'),
               l2=('elliptic: circles turn about the axis', 'hyperbolic: flow from |1⟩ to |0⟩'),
               click='click', gt='Γt = '),
    'sr': dict(title='ДВА ТОКА НА БЛОХОВОЈ СФЕРИ', l1=('фазна капија: z ↦ e^{iφ} z', 'без клика: z ↦ e^{−Γt/2} z'),
               l2=('елиптички: кругови се окрећу око осе', 'хиперболички: ток од |1⟩ ка |0⟩'),
               click='клик', gt='Γt = '),
}

for lang, T in LB.items():
    s = [HEAD, text(24, 32, T['title'], GREY, 12, weight='bold')]
    for k, cx in enumerate(CXS):
        s.append(f'  <circle cx="{cx}" cy="{CYS}" r="{RS}" fill="rgba(56,189,248,0.05)" stroke="{GREY}" stroke-width="1.2"/>')
        n_pt, _ = sph(cx, 0.0, 0.0)
        s_pt, _ = sph(cx, math.pi, 0.0)
        s.append(poly([n_pt, s_pt], DIM, 1.0, '2 4'))
    # left: latitude circles with arrows (increasing phi)
    cx = CXS[0]
    for thd in (35, 62, 90, 118, 145):
        th = math.radians(thd)
        pts = [(th, 2 * math.pi * j / 180) for j in range(181)]
        s += draw_curve(cx, pts, BLUE if thd != 90 else PINK, 1.8)
        # arrowhead at the front-most point, along increasing phi
        best = max(range(180), key=lambda j: sph(cx, th, 2 * math.pi * j / 180)[1])
        ph = 2 * math.pi * (best + 6) / 180
        tip, _ = sph(cx, th, ph)
        back, _ = sph(cx, th, ph - 0.08)
        s.append(head(tip, (tip[0] - back[0], tip[1] - back[1]), BLUE if thd != 90 else PINK, 7.5))
    # right: meridians with arrows toward |0> (decreasing theta)
    cx = CXS[1]
    for j in range(8):
        ph = 2 * math.pi * j / 8 + math.radians(10)
        pts = [(math.pi * (1 - i / 120), ph) for i in range(121)]
        s += draw_curve(cx, pts, BLUE, 1.5)
        (tip, d) = sph(cx, math.radians(58), ph)
        if d > 0.05:
            back, _ = sph(cx, math.radians(64), ph)
            s.append(head(tip, (tip[0] - back[0], tip[1] - back[1]), BLUE, 7.0))
    # the no-click trajectory from the equator: theta(t) = 2 arctan(e^{-Gamma t / 2})
    phT = math.radians(-20)
    traj = [(2 * math.atan(math.exp(-g / 2)), phT) for g in [4.0 * i / 80 for i in range(81)]]
    s.append(poly([sph(cx, th, ph)[0] for th, ph in traj], GOLD, 2.4))
    for g in range(5):
        p, _ = sph(cx, 2 * math.atan(math.exp(-g / 2)), phT)
        s.append(dot(p, GOLD, 3.8))
        lab = T['gt'] + str(g) if g == 0 else str(g)
        s.append(text(p[0] + 8, p[1] + 4, lab, GOLD, 10))
    # a click: jump from the dot at Gamma t = 0 to |0> (dashed chord through the ball)
    p1, _ = sph(cx, 2 * math.atan(math.exp(0.0)), phT)
    n_pt, _ = sph(cx, 0.0, 0.0)
    s.append(poly([(p1[0] + 4, p1[1] - 4), (n_pt[0] - 3, n_pt[1] + 5)], PINK, 1.6, '5 3'))
    s.append(head((n_pt[0] - 2, n_pt[1] + 4), (n_pt[0] - p1[0], n_pt[1] - p1[1]), PINK, 7.0))
    mid = ((p1[0] + n_pt[0]) / 2, (p1[1] + n_pt[1]) / 2)
    s.append(text(mid[0] - 7, mid[1] + 4, T['click'], PINK, 10.5, 'end'))
    # poles and labels
    for cx in CXS:
        n_pt, _ = sph(cx, 0.0, 0.0)
        s_pt, _ = sph(cx, math.pi, 0.0)
        s.append(dot(n_pt, WHITE, 3.6))
        s.append(dot(s_pt, WHITE, 3.6))
        s.append(text(n_pt[0] + 8, n_pt[1] - 6, '|0⟩', WHITE, 12, weight='bold'))
        s.append(text(s_pt[0] + 8, s_pt[1] + 13, '|1⟩', WHITE, 12, weight='bold'))
    for k, cx in enumerate(CXS):
        s.append(text(cx, 290, T['l1'][k], GOLD, 11, 'middle', 'bold'))
        s.append(text(cx, 307, T['l2'][k], PURPLE, 10.5, 'middle'))
    s.append('</svg>')
    (out / f'reflections_spin_quantum_jumps_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


# ====================================================================== reflections_spin_quantum_jumps_c: Grover = two mirrors
N = 16
TH = math.asin(1 / math.sqrt(N))
OX, OY, RG = 168.0, 252.0, 186.0


def G(a, r=RG):
    return (OX + r * math.cos(a), OY - r * math.sin(a))


LC = {
    'en': dict(title='GROVER’S SEARCH = TWO MIRRORS', w='|w⟩ marked', sp='|s′⟩ unmarked', s='|s⟩',
               oracle='oracle mirror', diff='diffusion mirror', os='O|s⟩',
               box=('N = 16, sin θ = 1/4', 'θ ≈ 14.48°', 'one step: rotation by 2θ', 'after k steps:',
                    'P = sin²((2k + 1)θ)', 'k = 3: P ≈ 0.961'),
               g=('G|s⟩', 'G²|s⟩', 'G³|s⟩')),
    'sr': dict(title='ГРОВЕРОВА ПРЕТРАГА = ДВА ОГЛЕДАЛА', w='|w⟩ означено', sp='|s′⟩ неозначено', s='|s⟩',
               oracle='огледало оракла', diff='огледало дифузије', os='O|s⟩',
               box=('N = 16, sin θ = 1/4', 'θ ≈ 14,48°', 'један корак: ротација за 2θ', 'после k корака:',
                    'P = sin²((2k + 1)θ)', 'k = 3: P ≈ 0,961'),
               g=('G|s⟩', 'G²|s⟩', 'G³|s⟩')),
}

for lang, T in LC.items():
    s = [HEAD, text(24, 32, T['title'], GREY, 12, weight='bold')]
    # axes
    s.append(poly([(OX - 52, OY), (OX + RG + 14, OY)], BLUE, 2.0))           # oracle mirror = unmarked axis
    s.append(poly([(OX, OY + 8), (OX, OY - RG - 12)], DIM, 1.2))
    s.append(text(OX + RG + 14, OY - 7, T['sp'], GREY, 10.5, 'end'))
    s.append(text(OX + 6, OY - RG - 4, T['w'], GREY, 10.5))
    # diffusion mirror: line through the origin along |s>
    d0, d1 = G(TH + math.pi, 40), G(TH, RG + 26)
    s.append(text(d1[0] + 5, d1[1] + 6, T['diff'], PINK, 10.5))
    s.append(text(OX + RG + 14, OY + 16, T['oracle'], BLUE, 10.5, 'end'))
    # unit arc
    arc = [G(-TH - 0.12 + (math.radians(112) + TH + 0.12) * k / 120) for k in range(121)]
    s.append(poly(arc, DIM, 1.0, '3 4'))
    # first step: |s> -> O|s> (reflection in the unmarked axis) -> G|s> (reflection in the |s> line)
    for a_from, a_to, rr in ((TH, -TH, 0.52), (-TH, 3 * TH, 0.7)):
        pts = [G(a_from + (a_to - a_from) * k / 40, RG * rr) for k in range(41)]
        s.append(poly(pts[2:-2], PURPLE, 1.4, '3 3'))
        s.append(head(pts[-2], (pts[-2][0] - pts[-4][0], pts[-2][1] - pts[-4][1]), PURPLE, 6.0))
    # state vectors
    def vec(a, color, w=2.4):
        tip = G(a)
        base = (OX, OY)
        L = [base, (tip[0] - 7 * math.cos(a), tip[1] + 7 * math.sin(a))]
        return [poly(L, color, w), head(tip, (math.cos(a), -math.sin(a)), color, 9.0)]
    s += vec(-TH, PURPLE, 1.6)
    s += vec(TH, GOLD)
    for k, a in enumerate((3 * TH, 5 * TH, 7 * TH)):
        s += vec(a, GOLD if k < 2 else '#fde68a')
    s.append(poly([d0, d1], PINK, 2.2, '6 4', 0.9))      # diffusion mirror, drawn over |s>
    s.append(text(G(TH)[0] + 6, G(TH)[1] + 13, T['s'], GOLD, 11.5, weight='bold'))
    s.append(text(G(-TH)[0] + 4, G(-TH)[1] + 12, T['os'], PURPLE, 11))
    for k, a in enumerate((3 * TH, 5 * TH, 7 * TH)):
        p = G(a)
        dx = 8 if k < 2 else -8
        s.append(text(p[0] + dx, p[1] - 2, T['g'][k], GOLD, 11, None if k < 2 else 'end', 'bold'))
    # angle mark 2 theta between |s> and G|s>
    am = [G(TH + 2 * TH * k / 20, 62) for k in range(21)]
    s.append(poly(am, WHITE, 1.2))
    p = G(2 * TH, 72)
    s.append(text(p[0], p[1] + 4, '2θ', WHITE, 11))
    am = [G(TH * k / 20, 96) for k in range(21)]
    s.append(poly(am, WHITE, 1.0))
    p = G(TH / 2, 104)
    s.append(text(p[0], p[1] + 4, 'θ', WHITE, 11))
    # info box
    bx, by = 382, 92
    s.append(f'  <rect x="{bx - 10}" y="{by - 18}" width="160" height="118" rx="10" fill="rgba(168,85,247,0.08)" stroke="rgba(168,85,247,0.45)" stroke-width="1"/>')
    for k, line in enumerate(T['box']):
        col = WHITE if k not in (0, 5) else GOLD
        s.append(text(bx, by + 18 * k, line, col, 10.5, weight='bold' if k in (0, 5) else None))
    s.append('</svg>')
    (out / f'reflections_spin_quantum_jumps_c_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

print('wrote reflections_spin_quantum_jumps_a/b/c (en, sr) to', out)
