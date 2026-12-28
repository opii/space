"""SVGs for lesson `hyperbolic_reflections_born_oppenheimer` (hyperbolic mirrors: angle shifts, pair creation, Born-Oppenheimer), EN and SR.

hyperbolic_reflections_born_oppenheimer_a: two computed pictures in the Poincare disk (hyperboloid model projected by (x1, x2) / (1 + x0)).
        Left: the mirrors a (normal (0, 1, 0)) and b (normal (sinh d, cosh d, 0)), d = 1/2, with the common
              perpendicular s. Their product is applied to the points of a and to its ideal end
              Omega = (1, 0, 1): the image a' is the perpendicular to s at the distance eta = 2 d = 1, and its
              end Omega' is seen from O under the angle 2 arctan(e^{-eta}) = Pi(eta) = 40.4 deg (asserted).
        Right: the right triangle O, A, C with the legs eta_1 = eta_2 = 1 (one quadrant of the disk, enlarged).
              The three translations O -> A -> C -> O are multiplied as Lorentz matrices; the product is the
              rotation about O by -omega, omega = 2 arctan(tanh(1/2)^2) = 24.1 deg, and omega equals the
              defect 90 deg - alpha - beta measured in the picture (both asserted).
hyperbolic_reflections_born_oppenheimer_b: Left: a loop around a conical intersection. The mirror S(theta) = cos(theta) sigma_z + sin(theta) sigma_x
              is applied in pairs, S((theta_j + theta_{j+1}) / 2) S(theta_j), eight times; each pair carries the
              upper eigenvector (cos(theta/2), sin(theta/2)) one step further, and after the lap the vector is
              (-1, 0): the sign of Longuet-Higgins (asserted).
        Right: the two laws for a pair of mirrors: sinh^2 r (quanta created by a Bogoliubov boost) and
              sin^2 (theta/2) (probability of a flip on the circle), with the point r = ln(10)/2 (10 dB of
              squeezing), where sinh^2 r = 2.025.
Run:  python3 figures/hyperbolic_reflections.py <out_dir>
"""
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
    """Escape a label; ^{...} becomes a raised and _{...} a lowered, smaller tspan."""
    parts = re.split(r'([\^_])\{([^}]*)\}', s)
    outp = esc(parts[0])
    for k in range(1, len(parts), 3):
        d = 0.42 * size if parts[k] == '^' else -0.28 * size
        outp += f'<tspan dy="{-d:.1f}" font-size="{0.72 * size:.1f}">{esc(parts[k + 1])}</tspan>'
        outp += f'<tspan dy="{d:.1f}">{esc(parts[k + 2])}</tspan>'
    return outp


def dec(s, lang):
    """Serbian labels use the decimal comma."""
    return s.replace('.', ',') if lang == 'sr' else s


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


def head(tip, direction, color, size=7.0, opacity=None):
    """Filled arrowhead with its tip at `tip`, pointing along `direction` (screen coordinates)."""
    dx, dy = direction
    n = math.hypot(dx, dy)
    dx, dy = dx / n, dy / n
    bx, by = tip[0] - size * dx, tip[1] - size * dy
    l = (bx + 0.5 * size * dy, by - 0.5 * size * dx)
    r = (bx - 0.5 * size * dy, by + 0.5 * size * dx)
    o = f' fill-opacity="{opacity}"' if opacity is not None else ''
    return (f'  <path d="M {tip[0]:.1f} {tip[1]:.1f} L {l[0]:.1f} {l[1]:.1f} L {r[0]:.1f} {r[1]:.1f} Z" '
            f'fill="{color}"{o}/>')


def arrow(a, b, color, width=2.2, size=7.0, dash=None, opacity=None):
    """Segment from a to b with an arrowhead at b (screen coordinates)."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    n = math.hypot(dx, dy)
    shaft_end = (b[0] - 0.6 * size * dx / n, b[1] - 0.6 * size * dy / n)
    return [poly([a, shaft_end], color, width, dash, opacity), head(b, (dx, dy), color, size, opacity)]


def dot(p, color, r=3.6):
    return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{color}" stroke="#050811" stroke-width="1.2"/>'


# ---------------------------------------------------------------------- Minkowski space R^{1,2}
def mink(x, y):
    return -x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def line_mirror(u, x):
    """R_u(x) = x - 2 <u, x> u for a unit spacelike normal u."""
    m = mink(u, x)
    return tuple(x[i] - 2 * m * u[i] for i in range(3))


def mat_vec(m, x):
    return tuple(sum(m[i][j] * x[j] for j in range(3)) for i in range(3))


def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def boost_x(e):
    return [[math.cosh(e), math.sinh(e), 0.0], [math.sinh(e), math.cosh(e), 0.0], [0.0, 0.0, 1.0]]


def boost_y(e):
    return [[math.cosh(e), 0.0, math.sinh(e)], [0.0, 1.0, 0.0], [math.sinh(e), 0.0, math.cosh(e)]]


def pure_boost(g, u1, u2):
    """The symmetric Lorentz matrix that carries (1, 0, 0) to (g, u1, u2)."""
    return [[g, u1, u2],
            [u1, 1 + u1 * u1 / (1 + g), u1 * u2 / (1 + g)],
            [u2, u1 * u2 / (1 + g), 1 + u2 * u2 / (1 + g)]]


def disk(x):
    """Poincare disk coordinates of a point of the hyperboloid."""
    return (x[1] / (1 + x[0]), x[2] / (1 + x[0]))


def lob(x):
    return 2 * math.atan(math.exp(-x))


# ---------------------------------------------------------------------- hyperbolic_reflections_born_oppenheimer_a: numbers
ETA = 1.0
D = ETA / 2
UA = (0.0, 1.0, 0.0)
UB = (math.sinh(D), math.cosh(D), 0.0)
assert abs(mink(UA, UA) - 1) < 1e-12 and abs(mink(UB, UB) - 1) < 1e-12
assert abs(mink(UA, UB) - math.cosh(D)) < 1e-12          # hyperparallel mirrors at the distance d


def pair(x):
    return line_mirror(UB, line_mirror(UA, x))


for x in ((1.0, 0.0, 0.0), (math.cosh(0.7), 0.3, math.sqrt(math.sinh(0.7) ** 2 - 0.09)), (1.0, 0.0, 1.0)):
    y, z = pair(x), mat_vec(boost_x(2 * D), x)
    assert max(abs(y[i] - z[i]) for i in range(3)) < 1e-12   # two mirrors = the boost of rapidity 2 d
K1 = pair((1.0, 0.0, 1.0))                                   # image of the ideal end of a
TH1 = math.atan2(K1[2], K1[1])
PI_ETA = lob(ETA)
assert abs(TH1 - PI_ETA) < 1e-12 and abs(K1[0] - math.cosh(ETA)) < 1e-12
assert abs(math.cos(PI_ETA) - math.tanh(ETA)) < 1e-12 and abs(math.sin(PI_ETA) - 1 / math.cosh(ETA)) < 1e-12

E1 = E2 = 1.0
OMEGA = 2 * math.atan(math.tanh(E1 / 2) * math.tanh(E2 / 2))
PA = (math.cosh(E1), math.sinh(E1), 0.0)
PC = mat_vec(boost_x(E1), (math.cosh(E2), 0.0, math.sinh(E2)))
# the three translations O -> A -> C -> O as Lorentz matrices: T_OA = B_x, T_AC T_OA = B_x B_y, T_CO = B(u)^{-1}
BACK = pure_boost(PC[0], -PC[1], -PC[2])
HOL = mat_mul(BACK, mat_mul(boost_x(E1), boost_y(E2)))
assert abs(HOL[0][0] - 1) < 1e-12 and abs(HOL[0][1]) < 1e-12 and abs(HOL[0][2]) < 1e-12
HOL_ANGLE = math.atan2(HOL[2][1], HOL[1][1])
assert abs(HOL_ANGLE + OMEGA) < 1e-12                        # the loop turns vectors by -omega (clockwise)
ALPHA = math.atan2(disk(PC)[1], disk(PC)[0])
assert abs(math.tan(ALPHA) - math.tanh(E2) / math.sinh(E1)) < 1e-12

LA = {
    'en': {'t1': 'One pair of mirrors: the angle Π(η)', 't2': 'Around a triangle: the defect ω',
           'l1': 'd(a, b) = d,   d(O, O′) = 2d = η', 'l2': 'tan(Π(η)/2) = e^{−η};   η = 1:  Π(η) = %.1f°',
           'r1': 'tan(ω/2) = tanh(η_{1}/2) tanh(η_{2}/2)', 'r2': 'η_{1} = η_{2} = 1:  ω = 90° − α − β = %.1f°'},
    'sr': {'t1': 'Један пар огледала: угао Π(η)', 't2': 'Око троугла: дефект ω',
           'l1': 'd(a, b) = d,   d(O, O′) = 2d = η', 'l2': 'tan(Π(η)/2) = e^{−η};   η = 1:  Π(η) = %.1f°',
           'r1': 'tan(ω/2) = tanh(η_{1}/2) tanh(η_{2}/2)', 'r2': 'η_{1} = η_{2} = 1:  ω = 90° − α − β = %.1f°'},
}

for lang, T in LA.items():
    s = [HEAD]
    # ------------------------------------------------ left: two hyperparallel mirrors
    cx, cy, R = 140.0, 156.0, 104.0

    def scr(p):
        return (cx + R * p[0], cy - R * p[1])

    s.append(text(cx, 28, T['t1'], WHITE, 12, 'middle', 'bold'))
    s.append(f'  <circle cx="{cx}" cy="{cy}" r="{R}" fill="#0b1220" stroke="{GREY}" stroke-width="1.4"/>')
    s.append(poly([scr((-1, 0)), scr((1, 0))], DIM, 1.1, '4 3'))
    ts = [-7 + 14 * j / 280 for j in range(281)]
    geo_a = [(math.cosh(t), 0.0, math.sinh(t)) for t in ts]
    s.append(poly([scr(disk(p)) for p in geo_a], BLUE, 2.0))
    s.append(poly([scr(disk(mat_vec(boost_x(D), p))) for p in geo_a], PINK, 2.0))
    s.append(poly([scr(disk(pair(p))) for p in geo_a], BLUE, 1.8, '5 3'))
    o1 = disk(pair((1.0, 0.0, 0.0)))
    assert abs(o1[0] - math.tanh(ETA / 2)) < 1e-12 and abs(o1[1]) < 1e-12
    om1 = (K1[1] / K1[0], K1[2] / K1[0])
    # the parallel through O to a': the radius to Omega'
    s.append(poly([scr((0, 0)), scr(om1)], GOLD, 1.8))
    arc = [(cx + 30 * math.cos(t), cy - 30 * math.sin(t)) for t in (TH1 * j / 30 for j in range(31))]
    wedge = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in [(cx, cy)] + arc) + ' Z'
    s.append(f'  <path d="{wedge}" fill="{GOLD}" fill-opacity="0.22" stroke="none"/>')
    s.append(poly(arc, GOLD, 1.2))
    s.append(text(cx + 57, cy - 12, 'Π(η)', GOLD, 11, 'start', 'bold'))
    # the ideal end of a moves along the absolute from Omega to Omega'
    ang = [math.pi / 2 - (math.pi / 2 - TH1) * j / 30 for j in range(31)]
    rim = [(cx + (R + 7) * math.cos(t), cy - (R + 7) * math.sin(t)) for t in ang[2:-2]]
    s.append(poly(rim[:-1], GOLD, 1.3))
    s.append(head(rim[-1], (rim[-1][0] - rim[-2][0], rim[-1][1] - rim[-2][1]), GOLD, 6.5))
    s.append(dot(scr((0, 1)), GOLD, 3.4))
    s.append(dot(scr(om1), GOLD, 3.4))
    s.append(dot(scr((0, 0)), WHITE, 3.2))
    s.append(dot(scr(o1), WHITE, 3.2))
    s.append(text(cx - 8, cy - R - 6, 'Ω', GOLD, 11, 'end', 'bold'))
    q = scr(om1)
    s.append(text(q[0] + 12, q[1] - 2, 'Ω′', GOLD, 11, 'start', 'bold'))
    s.append(text(cx - 8, cy + 15, 'O', WHITE, 11, 'end', 'bold'))
    q = scr(o1)
    s.append(text(q[0] + 6, q[1] + 15, 'O′', WHITE, 11, 'start', 'bold'))
    s.append(text(cx - 8, cy + R - 26, 'a', BLUE, 12, 'end', 'bold', 'italic'))
    q = scr(disk(mat_vec(boost_x(D), (math.cosh(-1.5), 0.0, math.sinh(-1.5)))))
    s.append(text(q[0] - 7, q[1] + 3, 'b', PINK, 12, 'end', 'bold', 'italic'))
    q = scr(disk(pair((math.cosh(-1.3), 0.0, math.sinh(-1.3)))))
    s.append(text(q[0] + 7, q[1] + 5, 'a′', BLUE, 12, 'start', 'bold', 'italic'))
    s.append(text(cx - R + 12, cy - 6, 's', GREY, 11, 'start', None, 'italic'))
    qb = scr(disk(mat_vec(boost_x(D), (1.0, 0.0, 0.0))))
    s.append(text((cx + qb[0]) / 2, cy + 13, 'd', GREY, 10.5, 'middle', None, 'italic'))
    s.append(text(cx, 288, T['l1'], WHITE, 10.5, 'middle'))
    s.append(text(cx, 306, dec(T['l2'] % math.degrees(PI_ETA), lang), GOLD, 10.5, 'middle'))
    # ------------------------------------------------ right: the triangle O, A, C (one quadrant, enlarged)
    ox, oy, S = 300.0, 246.0, 196.0

    def sc2(p):
        return (ox + S * p[0], oy - S * p[1])

    s.append(text(405, 28, T['t2'], WHITE, 12, 'middle', 'bold'))
    rimq = [(ox + S * math.cos(t), oy - S * math.sin(t)) for t in (math.radians(-4 + 91 * j / 90) for j in range(91))]
    s.append(poly(rimq, GREY, 1.4))
    pO, pA, pC = sc2((0, 0)), sc2(disk(PA)), sc2(disk(PC))
    leg = [sc2(disk(mat_vec(boost_x(E1), (math.cosh(t), 0.0, math.sinh(t))))) for t in (E2 * j / 40 for j in range(41))]
    tri = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in [pO] + leg) + ' Z'
    s.append(f'  <path d="{tri}" fill="{PURPLE}" fill-opacity="0.16" stroke="none"/>')
    s.append(poly([pO, pA], BLUE, 2.2))
    s.append(poly(leg, PINK, 2.2))
    s.append(poly([pC, pO], GOLD, 2.2))
    # direction of travel O -> A -> C -> O
    s.append(head(((pO[0] + pA[0]) / 2 + 4, pO[1]), (1, 0), BLUE, 7.5))
    m = leg[22]
    s.append(head(m, (leg[23][0] - leg[21][0], leg[23][1] - leg[21][1]), PINK, 7.5))
    h = ((pO[0] + pC[0]) / 2, (pO[1] + pC[1]) / 2)
    s.append(head((h[0] - 3 * math.cos(ALPHA), h[1] + 3 * math.sin(ALPHA)), (pO[0] - pC[0], pO[1] - pC[1]), GOLD, 7.5))
    # the right angle at A, the angles alpha at O and beta at C (the disk model is conformal)
    s.append(poly([(pA[0] - 8, pA[1]), (pA[0] - 8, pA[1] - 8), (pA[0], pA[1] - 8)], WHITE, 1.1))
    arc = [(ox + 36 * math.cos(t), oy - 36 * math.sin(t)) for t in (ALPHA * j / 20 for j in range(21))]
    s.append(poly(arc, WHITE, 1.1))
    s.append(text(ox + 47 * math.cos(ALPHA / 2), oy - 47 * math.sin(ALPHA / 2) + 4, 'α', WHITE, 11, 'start'))
    d_co = math.atan2(-(pO[1] - pC[1]), pO[0] - pC[0])               # direction C -> O (math angle)
    e = 1e-6                                                         # tangent of the leg at C, pointing to A
    c1 = sc2(disk(mat_vec(boost_x(E1), (math.cosh(E2 - e), 0.0, math.sinh(E2 - e)))))
    d_ca = math.atan2(-(c1[1] - pC[1]), c1[0] - pC[0])
    BETA = d_ca - d_co
    assert abs(BETA - math.atan(math.tanh(E1) / math.sinh(E2))) < 1e-5, BETA
    BETA = math.atan(math.tanh(E1) / math.sinh(E2))
    assert abs(math.pi / 2 - ALPHA - BETA - OMEGA) < 1e-12           # the defect is the Wigner angle
    arc = [(pC[0] + 26 * math.cos(t), pC[1] - 26 * math.sin(t)) for t in (d_co + BETA * j / 20 for j in range(21))]
    s.append(poly(arc, WHITE, 1.1))
    mid = d_co + BETA / 2
    s.append(text(pC[0] + 37 * math.cos(mid), pC[1] - 37 * math.sin(mid) + 4, 'β', WHITE, 11, 'middle'))
    # a vector carried around the loop comes back turned by -omega
    L = 74.0
    a0 = math.radians(100.0)
    a1 = a0 + HOL_ANGLE
    s += arrow(pO, (ox + L * math.cos(a0), oy - L * math.sin(a0)), WHITE, 2.0, 7.0, '4 3')
    s += arrow(pO, (ox + L * math.cos(a1), oy - L * math.sin(a1)), PURPLE, 2.4, 7.5)
    arc = [(ox + 50 * math.cos(t), oy - 50 * math.sin(t)) for t in (a0 + HOL_ANGLE * j / 20 for j in range(21))]
    s.append(poly(arc, PURPLE, 1.2))
    am = a0 + HOL_ANGLE / 2
    s.append(text(ox + 60 * math.cos(am), oy - 60 * math.sin(am) + 2, 'ω', PURPLE, 12, 'middle', 'bold'))
    s.append(dot(pO, WHITE, 3.2))
    s.append(dot(pA, WHITE, 3.2))
    s.append(dot(pC, WHITE, 3.2))
    s.append(text(pO[0] - 7, pO[1] + 14, 'O', WHITE, 11, 'end', 'bold'))
    s.append(text(pA[0] + 4, pA[1] + 15, 'A', WHITE, 11, 'start', 'bold'))
    s.append(text(pC[0] + 7, pC[1] - 5, 'C', WHITE, 11, 'start', 'bold'))
    s.append(text((pO[0] + pA[0]) / 2 - 14, pO[1] + 15, 'η_{1}', BLUE, 11, 'middle', 'bold'))
    s.append(text(leg[18][0] + 9, leg[18][1] + 4, 'η_{2}', PINK, 11, 'start', 'bold'))
    s.append(text(405, 288, T['r1'], WHITE, 10.5, 'middle'))
    s.append(text(405, 306, dec(T['r2'] % math.degrees(OMEGA), lang), PURPLE, 10.5, 'middle'))
    s.append('</svg>')
    (out / f'hyperbolic_reflections_born_oppenheimer_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

print(f'hyperbolic_reflections_born_oppenheimer_a: d = {D}, eta = {ETA}, Pi(eta) = {math.degrees(PI_ETA):.3f} deg, cos = tanh(eta) = {math.tanh(ETA):.4f}; '
      f'triangle: alpha = beta = {math.degrees(ALPHA):.3f} deg, omega = {math.degrees(OMEGA):.3f} deg, '
      f'holonomy = {math.degrees(HOL_ANGLE):.3f} deg')


# ---------------------------------------------------------------------- hyperbolic_reflections_born_oppenheimer_b: numbers
def cone_mirror(th):
    return ((math.cos(th), math.sin(th)), (math.sin(th), -math.cos(th)))


def apply2(m, v):
    return (m[0][0] * v[0] + m[0][1] * v[1], m[1][0] * v[0] + m[1][1] * v[1])


NSTEP = 8
THS = [2 * math.pi * j / NSTEP for j in range(NSTEP + 1)]
VECS = [(1.0, 0.0)]
for j in range(NSTEP):
    v = apply2(cone_mirror(THS[j]), VECS[-1])                       # the mirror at the start keeps the vector ...
    v = apply2(cone_mirror((THS[j] + THS[j + 1]) / 2), v)           # ... the mirror at the midpoint moves it on
    VECS.append(v)
for th, v in zip(THS, VECS):
    assert abs(v[0] - math.cos(th / 2)) < 1e-12 and abs(v[1] - math.sin(th / 2)) < 1e-12
    w = apply2(cone_mirror(th), v)
    assert abs(w[0] - v[0]) < 1e-12 and abs(w[1] - v[1]) < 1e-12   # an eigenvector with the value +1
assert abs(VECS[-1][0] + 1) < 1e-12 and abs(VECS[-1][1]) < 1e-12   # one lap: the sign -1
R10 = math.log(10) / 2
N10 = math.sinh(R10) ** 2
assert abs(N10 - 2.025) < 1e-12

LB = {
    'en': {'t1': 'A cone is a circle of mirrors', 't2': 'Two mirrors: create or flip',
           'l1': 'S(θ) = cos θ σ_{z} + sin θ σ_{x},   S(θ)^{2} = I', 'l2': 'one lap: the eigenvector turns by π, sign −1',
           'start': 'θ = 0', 'end': 'θ = 2π', 'tip': 'E_{+} = E_{−}',
           'c1': 'sinh^{2} r', 'c2': 'sin^{2} (θ/2)', 'db': '10 dB: %.2f', 'xl': 'r,  θ/2',
           'r1': 'hyperbolic pair: ⟨N⟩ = sinh^{2} r, unbounded', 'r2': 'circular pair: P = sin^{2} (θ/2) ≤ 1'},
    'sr': {'t1': 'Конус је круг огледала', 't2': 'Два огледала: стварање или обртање',
           'l1': 'S(θ) = cos θ σ_{z} + sin θ σ_{x},   S(θ)^{2} = I', 'l2': 'круг: сопствени вектор се окрене за π, знак −1',
           'start': 'θ = 0', 'end': 'θ = 2π', 'tip': 'E_{+} = E_{−}',
           'c1': 'sinh^{2} r', 'c2': 'sin^{2} (θ/2)', 'db': '10 dB: %.2f', 'xl': 'r,  θ/2',
           'r1': 'хиперболички пар: ⟨N⟩ = sinh^{2} r, неограничено', 'r2': 'кружни пар: P = sin^{2} (θ/2) ≤ 1'},
}

for lang, T in LB.items():
    s = [HEAD]
    # ------------------------------------------------ left: the loop around the tip of the cone
    cx, cy, R = 138.0, 156.0, 78.0
    s.append(text(cx, 28, T['t1'], WHITE, 12, 'middle', 'bold'))
    loop = [(cx + R * math.cos(t), cy - R * math.sin(t)) for t in (2 * math.pi * j / 180 for j in range(181))]
    s.append(poly(loop, PURPLE, 1.4, None, 0.8))
    k = 11                                                            # direction of travel, between two mirrors
    s.append(head(loop[k], (loop[k][0] - loop[k - 1][0], loop[k][1] - loop[k - 1][1]), PURPLE, 7.5))
    s.append(dot((cx, cy), WHITE, 3.0))
    s.append(text(cx, cy + 17, T['tip'], GREY, 10.5, 'middle'))
    LM, LV = 25.0, 18.0
    for j in range(NSTEP + 1):
        th, v = THS[j], VECS[j]
        p = (cx + R * math.cos(th), cy - R * math.sin(th))
        if j == 0:
            p = (p[0], p[1] - 9)
        if j == NSTEP:
            p = (p[0], p[1] + 9)
        # the mirror line of S(theta): the line at the angle theta/2
        s.append(poly([(p[0] - LM * v[0], p[1] + LM * v[1]), (p[0] + LM * v[0], p[1] - LM * v[1])], DIM, 1.0))
        col = GOLD if j == 0 else (PINK if j == NSTEP else BLUE)
        s += arrow((p[0] - LV * v[0], p[1] + LV * v[1]), (p[0] + LV * v[0], p[1] - LV * v[1]), col, 2.3, 7.0)
    s.append(text(cx + R + 31, cy - 17, T['start'], GOLD, 10.5, 'middle', 'bold'))
    s.append(text(cx + R + 31, cy + 26, T['end'], PINK, 10.5, 'middle', 'bold'))
    s.append(text(cx, 288, T['l1'], WHITE, 10.5, 'middle'))
    s.append(text(cx, 306, T['l2'], PINK, 10.5, 'middle'))
    # ------------------------------------------------ right: sinh^2 and sin^2
    x0, y0, W, H = 312.0, 252.0, 196.0, 196.0
    TMAX, YMAX = 1.5, 4.6

    def pl(t, y):
        return (x0 + W * t / TMAX, y0 - H * y / YMAX)

    s.append(text(407, 28, T['t2'], WHITE, 12, 'middle', 'bold'))
    s.append(poly([(x0, y0 - H - 6), (x0, y0), (x0 + W + 8, y0)], GREY, 1.2))
    for t in (0.5, 1.0, 1.5):
        q = pl(t, 0)
        s.append(poly([(q[0], q[1]), (q[0], q[1] + 4)], GREY, 1.0))
        s.append(text(q[0], q[1] + 15, dec(f'{t:g}', lang), GREY, 9.5, 'middle'))
    for y in (1, 2, 3, 4):
        q = pl(0, y)
        s.append(poly([(q[0] - 4, q[1]), (q[0], q[1])], GREY, 1.0))
        s.append(text(q[0] - 7, q[1] + 3.5, f'{y}', GREY, 9.5, 'end'))
    s.append(text(x0 - 7, y0 + 3.5, '0', GREY, 9.5, 'end'))
    s.append(poly([pl(0, 1), pl(TMAX, 1)], DIM, 1.0, '4 3'))
    tt = [TMAX * j / 150 for j in range(151)]
    s.append(poly([pl(t, math.sin(t) ** 2) for t in tt], BLUE, 2.2))
    s.append(poly([pl(t, math.sinh(t) ** 2) for t in tt], PINK, 2.2))
    q = pl(R10, N10)
    s.append(poly([pl(R10, 0), q, pl(0, N10)], DIM, 1.0, '2 3'))
    s.append(dot(q, GOLD, 3.6))
    s.append(text(q[0] - 8, q[1] - 7, dec(T['db'] % N10, lang), GOLD, 10.5, 'end', 'bold'))
    q = pl(1.36, math.sinh(1.36) ** 2)
    s.append(text(q[0] - 9, q[1] - 2, T['c1'], PINK, 11, 'end', 'bold'))
    q = pl(R10, math.sin(R10) ** 2)   # the label starts just right of the dotted line at r = R10
    s.append(text(q[0] + 5, q[1] + 16, T['c2'], BLUE, 11, 'start', 'bold'))
    s.append(text(pl(1.25, 0)[0], y0 + 15, T['xl'], GREY, 10, 'middle'))
    s.append(text(407, 288, T['r1'], PINK, 10.5, 'middle'))
    s.append(text(407, 306, T['r2'], BLUE, 10.5, 'middle'))
    s.append('</svg>')
    (out / f'hyperbolic_reflections_born_oppenheimer_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

print(f'hyperbolic_reflections_born_oppenheimer_b: after {NSTEP} pairs of mirrors the eigenvector is ({VECS[-1][0]:.3f}, {VECS[-1][1]:.3f}); '
      f'r = ln(10)/2 = {R10:.4f}, sinh^2 r = {N10:.4f}')
for name in ('hyperbolic_reflections_born_oppenheimer_a', 'hyperbolic_reflections_born_oppenheimer_b'):
    for lang in ('en', 'sr'):
        print('wrote', out / f'{name}_{lang}.svg')
