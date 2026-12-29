"""SVGs for lesson `quantum_first_mirrors_fields_gravity` (quantum-first geometry: mirrors, the epsilon-ball, fields and gravity), EN and SR.

quantum_first_mirrors_fields_gravity_a: Left: the codimension ladder in space. Three perpendicular mirrors (the coordinate planes, in an
              orthographic projection) meet in pairs in three hinges (the axes) and all together in the
              point O. A point x is reflected in the three mirrors in turn: every step is perpendicular to
              its mirror and is halved by it, and the third image is -x, in every one of the six orders
              (all asserted).
        Right: the mirrors of colour. The six roots e_i - e_j of SU(3), projected to the plane
              x1 + x2 + x3 = 0, the three mirror lines perpendicular to them, and the three colour states
              (the weights e_i - (1/3)(1, 1, 1)), which lie on the mirror lines. Asserted: the simple roots
              make 120 degrees, s1 swaps the colours 1 and 2 and fixes 3, s2 swaps 2 and 3 and fixes 1,
              s1 s2 s1 = s2 s1 s2, s1 s2 has order three, and the two mirrors generate six maps.
quantum_first_mirrors_fields_gravity_b: Left: two fans of geodesics from one point p, drawn in geodesic polar coordinates: the height of
              a curve over the axis is the true distance from the central geodesic,
              k * dphi * sin(sqrt(K) rho) / sqrt(K) for K = +2 kappa and
              k * dphi * sinh(sqrt(|K|) rho) / sqrt(|K|) for K = -kappa (the two values of a vacuum tide).
              Constant K is the first approximation inside the ball and the size is exaggerated
              (sqrt(kappa) * rho runs to 1.1). Dashed: the flat fan k * dphi * rho. Inside the marked radius
              epsilon the curved and the flat fan differ by less than half a pixel (asserted).
        Right: the reduced Compton wavelength hbar / (m c) and the gravitational radius G m / c^2 against
              the mass, on logarithmic scales (CODATA 2022). They cross at the Planck mass and the Planck
              length, and their product is l_P^2 for every mass (asserted), so on this scale the horizontal
              line through l_P is a mirror that exchanges the two lines; the electron's two lengths are
              marked.
Run:  python3 figures/quantum_first_mirrors.py <out_dir>
"""
import itertools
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
BG = '#050811'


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


def polygon(pts, stroke, fill, width=1.2, opacity=None):
    o = f' stroke-opacity="{opacity}"' if opacity is not None else ''
    p = ' '.join(f'{x:.1f},{y:.1f}' for x, y in pts)
    return f'  <polygon points="{p}" fill="{fill}" stroke="{stroke}" stroke-width="{width}"{o}/>'


def line(p, q, color, width=1.4, dash=None, opacity=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' stroke-opacity="{opacity}"' if opacity is not None else ''
    return (f'  <line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{color}" '
            f'stroke-width="{width}"{d}{o}/>')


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


def arrow(p, q, color, width=2.0, size=7.0, dash=None):
    """A straight arrow from p to q, the shaft stopping at the base of the head."""
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    base = (q[0] - 0.8 * size * dx / n, q[1] - 0.8 * size * dy / n)
    return [line(p, base, color, width, dash), head(q, (dx, dy), color, size)]


def dot(p, color, r=3.6, hollow=False):
    if hollow:
        return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{BG}" stroke="{color}" stroke-width="1.4"/>'
    return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{color}" stroke="{BG}" stroke-width="1.0"/>'


def inner(a, b):
    return sum(x * y for x, y in zip(a, b))


def reflect(u, x):
    """The mirror with normal u (not necessarily a unit vector): x - 2 <u, x> / <u, u> u."""
    c = 2.0 * inner(u, x) / inner(u, u)
    return tuple(xi - c * ui for xi, ui in zip(x, u))


def close(a, b, tol=1e-12):
    return all(abs(x - y) < tol for x, y in zip(a, b))


E3 = [(1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)]

# ====================================================================== quantum_first_mirrors_fields_gravity_a, left: the ladder
AZ, EL = math.radians(-35.0), math.radians(22.0)          # the direction to the eye
RIGHT = (-math.sin(AZ), math.cos(AZ), 0.0)
UP = (-math.sin(EL) * math.cos(AZ), -math.sin(EL) * math.sin(AZ), math.cos(EL))
CXA, CYA, SA = 141.0, 160.0, 62.0                         # screen centre and px per unit
assert abs(inner(RIGHT, UP)) < 1e-12 and abs(inner(UP, UP) - 1) < 1e-12


def proj(p):
    return (CXA + SA * inner(p, RIGHT), CYA - SA * inner(p, UP))


X0 = (0.72, 0.78, 0.62)
orbit = [X0]
for k in range(3):
    orbit.append(reflect(E3[k], orbit[-1]))
assert close(orbit[3], tuple(-c for c in X0))                       # three mirrors: x -> -x
for order in itertools.permutations(range(3)):                      # in every order
    y = X0
    for k in order:
        y = reflect(E3[k], y)
    assert close(y, tuple(-c for c in X0))
for k in range(3):                                                  # each step is perpendicular to its
    step = tuple(b - a for a, b in zip(orbit[k], orbit[k + 1]))     # mirror and halved by it
    midp = tuple((a + b) / 2 for a, b in zip(orbit[k], orbit[k + 1]))
    assert abs(midp[k]) < 1e-12 and all(abs(step[j]) < 1e-12 for j in range(3) if j != k)


def wall(k):
    """The corners of the square |x_i| <= 1 in the coordinate plane x_k = 0."""
    i, j = [m for m in range(3) if m != k]
    pts = []
    for a, b in ((1, 1), (-1, 1), (-1, -1), (1, -1)):
        p = [0.0, 0.0, 0.0]
        p[i], p[j] = float(a), float(b)
        pts.append(proj(p))
    return pts


# ====================================================================== quantum_first_mirrors_fields_gravity_a, right: the roots of SU(3)
CXR, CYR, SR_PX = 405.0, 158.0, 44.0
F1 = (1 / math.sqrt(2), -1 / math.sqrt(2), 0.0)                     # an orthonormal basis of the plane
F2 = (1 / math.sqrt(6), 1 / math.sqrt(6), -2 / math.sqrt(6))        # x1 + x2 + x3 = 0


def plane(v):
    return (inner(v, F1), inner(v, F2))


def scr_r(v2):
    return (CXR + SR_PX * v2[0], CYR - SR_PX * v2[1])


ROOTS = {(i, j): tuple(E3[i][k] - E3[j][k] for k in range(3)) for i in range(3) for j in range(3) if i != j}
A1, A2 = ROOTS[(0, 1)], ROOTS[(1, 2)]
A12 = tuple(a + b for a, b in zip(A1, A2))
WEIGHTS = [tuple(E3[i][k] - 1 / 3 for k in range(3)) for i in range(3)]


def s1(x):
    return reflect(A1, x)


def s2(x):
    return reflect(A2, x)


ang = math.degrees(math.acos(inner(A1, A2) / math.sqrt(inner(A1, A1) * inner(A2, A2))))
assert abs(ang - 120.0) < 1e-9
assert close(s1(WEIGHTS[0]), WEIGHTS[1]) and close(s1(WEIGHTS[2]), WEIGHTS[2])     # s1: 1 <-> 2
assert close(s2(WEIGHTS[1]), WEIGHTS[2]) and close(s2(WEIGHTS[0]), WEIGHTS[0])     # s2: 2 <-> 3
for e in E3:
    assert close(s1(s2(s1(e))), s2(s1(s2(e))))                                     # the braid relation
    assert close(s1(s2(s1(s2(s1(s2(e)))))), e)                                     # (s1 s2)^3 = 1
    assert close(s1(s2(s1(e))), reflect(A12, e))                                   # the third mirror
for r in ROOTS.values():                                                           # mirrors permute the roots
    assert any(close(s1(r), q) for q in ROOTS.values()) and any(close(s2(r), q) for q in ROOTS.values())
group = {tuple(E3)}                                                                # maps as images of the basis
frontier = [tuple(E3)]
while frontier:
    g = frontier.pop()
    for s in (s1, s2):
        h = tuple(tuple(round(c, 9) + 0.0 for c in s(v)) for v in g)
        if h not in group:
            group.add(h)
            frontier.append(h)
assert len(group) == 6
for i, w in enumerate(WEIGHTS):                                    # colour i lies on the mirror of the root
    j, k = [m for m in range(3) if m != i]                         # e_j - e_k that does not touch it
    assert abs(inner(w, ROOTS[(j, k)])) < 1e-12
ROOT_PX = SR_PX * math.sqrt(2.0)
MIRROR_PX = 84.0

LA = {
    'en': dict(title='THE LADDER OF MIRRORS AND THE MIRRORS OF COLOUR',
               sub=('three perpendicular mirrors in space', 'the Weyl group of SU(3)'),
               wall='wall', hinge='hinge',
               leg=('1 mirror: a wall, dimension n − 1', '2 mirrors: a hinge, dimension n − 2',
                    'n mirrors: a point, x ↦ −x'),
               cap=('roots e_{i} − e_{j}: 6 gluons; centre: 2 more', 's₁: 1 ↔ 2,   s₂: 2 ↔ 3',
                    's₁s₂s₁ = s₂s₁s₂,   |W| = 6')),
    'sr': dict(title='ЛЕСТВИЦА ОГЛЕДАЛА И ОГЛЕДАЛА БОЈЕ',
               sub=('три управна огледала у простору', 'Вајлова група групе SU(3)'),
               wall='зид', hinge='шарка',
               leg=('1 огледало: зид, димензија n − 1', '2 огледала: шарка, димензија n − 2',
                    'n огледала: тачка, x ↦ −x'),
               cap=('корени e_{i} − e_{j}: 6 глуона; центар: још 2', 's₁: 1 ↔ 2,   s₂: 2 ↔ 3',
                    's₁s₂s₁ = s₂s₁s₂,   |W| = 6')),
}

for lang, T in LA.items():
    s = [HEAD, text(22, 30, T['title'], GREY, 12, weight='bold')]
    s.append(line((270, 44), (270, 304), 'rgba(148,163,184,0.22)', 1.2))
    s.append(text(141, 52, T['sub'][0], BLUE, 11, 'middle', 'bold'))
    s.append(text(405, 52, T['sub'][1], PURPLE, 11, 'middle', 'bold'))
    # ---- left: three walls, three hinges, one point
    for k in (2, 0, 1):
        s.append(polygon(wall(k), BLUE, 'rgba(56,189,248,0.08)', 1.1, 0.75))
    for k in (0, 1):
        s.append(line(proj(tuple(-c for c in E3[k])), proj(E3[k]), GOLD, 1.3, '5 4', 0.85))
    s.append(line(proj((0, 0, -1.12)), proj((0, 0, 1.12)), GOLD, 2.6))
    s.append(line(proj(orbit[0]), proj(orbit[3]), WHITE, 1.0, '3 3', 0.8))
    for k in range(3):
        a, b = proj(orbit[k]), proj(orbit[k + 1])
        s += arrow(a, b, PINK, 2.0, 7.0)
        s.append(dot(((a[0] + b[0]) / 2, (a[1] + b[1]) / 2), BLUE, 2.6, hollow=True))
    for k in (1, 2):
        s.append(dot(proj(orbit[k]), PINK, 2.8))
    s.append(dot(proj(orbit[0]), PINK, 4.0))
    s.append(dot(proj(orbit[3]), PINK, 4.0))
    s.append(dot(proj((0, 0, 0)), WHITE, 3.8))
    p0, p1, p2, p3 = (proj(q) for q in orbit)
    s.append(text(p0[0] + 8, p0[1] + 4, 'x', PINK, 12, None, 'bold', 'italic'))
    s.append(text(p3[0] - 8, p3[1] + 4, '−x', PINK, 12, 'end', 'bold', 'italic'))
    s.append(text((p0[0] + p1[0]) / 2 + 5, (p0[1] + p1[1]) / 2 - 6, 'R₁', PINK, 10.5, 'middle'))
    s.append(text((p1[0] + p2[0]) / 2 + 3, (p1[1] + p2[1]) / 2 + 17, 'R₂', PINK, 10.5, 'middle'))
    s.append(text(p2[0] - 6, (p2[1] + p3[1]) / 2 - 14, 'R₃', PINK, 10.5, 'end'))
    o = proj((0, 0, 0))
    s.append(text(o[0] + 4, o[1] + 19, 'O', WHITE, 11, None, 'bold', 'italic'))
    top = proj((0, 0, 1.12))
    s.append(text(top[0], top[1] - 8, T['hinge'], GOLD, 10.5, 'middle', 'bold'))
    corner = proj((0, 1, 1))
    s.append(text(corner[0] + 5, corner[1] + 5, T['wall'], BLUE, 10.5, None, 'bold'))
    for y, lab, col in ((266, T['leg'][0], BLUE), (282, T['leg'][1], GOLD), (298, T['leg'][2], PINK)):
        s.append(text(141, y, lab, col, 10.5, 'middle'))
    # ---- right: roots, mirrors, colours
    for root, lab in ((A1, 's₁'), (A2, 's₂'), (A12, 's₁s₂s₁')):
        px_, py_ = plane(root)
        n = math.hypot(px_, py_)
        d = (-py_ / n, px_ / n)                                     # the mirror line: perpendicular to the root
        if d[1] < 0:
            d = (-d[0], -d[1])
        a = (CXR - MIRROR_PX * d[0], CYR + MIRROR_PX * d[1])
        b = (CXR + MIRROR_PX * d[0], CYR - MIRROR_PX * d[1])
        s.append(line(a, b, GREY, 1.2, '5 4'))
        if abs(d[0]) < 1e-9:
            s.append(text(b[0], b[1] - 5, lab, GREY, 10.5, 'middle'))
        elif d[0] > 0:
            s.append(text(b[0] + 4, b[1] + 2, lab, GREY, 10.5))
        else:
            s.append(text(b[0] - 4, b[1] + 2, lab, GREY, 10.5, 'end'))
    tri = [scr_r(plane(w)) for w in WEIGHTS]
    s.append(polygon(tri, WHITE, 'rgba(226,232,240,0.05)', 1.0, 0.55))
    for r in ROOTS.values():
        s += arrow((CXR, CYR), scr_r(plane(r)), PURPLE, 2.0, 7.0)
    s.append(f'  <circle cx="{CXR:.1f}" cy="{CYR:.1f}" r="6.5" fill="{BG}" stroke="{WHITE}" stroke-width="1.3"/>')
    s.append(f'  <circle cx="{CXR:.1f}" cy="{CYR:.1f}" r="2.6" fill="{WHITE}"/>')
    for w, col, lab in zip(WEIGHTS, (PINK, GOLD, BLUE), ('1', '2', '3')):
        x, y = scr_r(plane(w))
        s.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="7.5" fill="{col}" stroke="{BG}" stroke-width="1.2"/>')
        s.append(text(x, y + 3.7, lab, BG, 10.5, 'middle', 'bold'))
    t1, t2, t12 = scr_r(plane(A1)), scr_r(plane(A2)), scr_r(plane(A12))
    s.append(text(t1[0] + 5, t1[1] + 4, 'α₁', WHITE, 11))
    s.append(text(t2[0] - 4, t2[1] - 5, 'α₂', WHITE, 11, 'end'))
    s.append(text(t12[0] + 4, t12[1] - 5, 'α₁ + α₂', WHITE, 11))
    for y, lab, col in ((266, T['cap'][0], WHITE), (282, T['cap'][1], GREY), (298, T['cap'][2], GOLD)):
        s.append(text(405, y, lab, col, 10.5, 'middle'))
    s.append('</svg>')
    (out / f'quantum_first_mirrors_fields_gravity_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

# ====================================================================== quantum_first_mirrors_fields_gravity_b, left: two fans
PX0, RHO = 38.0, 196.0                        # the point p (screen x) and the length of the fans in px
U_MAX = 1.1                                   # sqrt(kappa) * rho at the right end
SQK = U_MAX / RHO                             # sqrt(kappa), per px
DPHI = 0.085                                  # the angle between neighbouring geodesics, rad
EPS = 46.0                                    # the radius of the marked ball, px
AX_T, AX_B = 112.0, 208.0                     # the axes of the two fans (screen y)


def s_pos(r):
    """Distance between neighbours per unit angle, K = +2 kappa."""
    k = math.sqrt(2.0) * SQK
    return math.sin(k * r) / k


def s_neg(r):
    """The same for K = -kappa."""
    return math.sinh(SQK * r) / SQK


for fn in (s_pos, s_neg):
    assert abs(2 * DPHI * (fn(EPS) - EPS)) < 0.5            # inside the ball the fan is flat to the eye
    h = 1e-3                                                # and it starts with slope 1
    assert abs(fn(h) / h - 1) < 1e-6
ratio_pos = s_pos(RHO) / RHO                                # 0.643: the fan has closed
ratio_neg = s_neg(RHO) / RHO                                # 1.214: the fan has opened
assert abs(ratio_pos - math.sin(math.sqrt(2) * U_MAX) / (math.sqrt(2) * U_MAX)) < 1e-12
assert abs(ratio_neg - math.sinh(U_MAX) / U_MAX) < 1e-12
assert ratio_pos < 1 < ratio_neg

# ====================================================================== quantum_first_mirrors_fields_gravity_b, right: two lengths
HBAR, C_LIGHT, G_NEWTON, M_E = 1.054571817e-34, 299792458.0, 6.67430e-11, 9.1093837139e-31
L_P = math.sqrt(HBAR * G_NEWTON / C_LIGHT ** 3)
M_P = math.sqrt(HBAR * C_LIGHT / G_NEWTON)


def compton(m):
    return HBAR / (m * C_LIGHT)


def grav(m):
    return G_NEWTON * m / C_LIGHT ** 2


assert abs(L_P / 1.616255e-35 - 1) < 1e-6 and abs(M_P / 2.176434e-8 - 1) < 1e-6
assert abs(compton(M_P) / L_P - 1) < 1e-12 and abs(grav(M_P) / L_P - 1) < 1e-12      # the crossing
for m in (M_E, 1.0, 1e12):
    assert abs(compton(m) * grav(m) / L_P ** 2 - 1) < 1e-12                          # the product
X_P, Y_P, DEC = 328.0, 62.0, 3.6              # the corner of the plot (px) and px per decade
M_LO, M_HI, L_LO, L_HI = -32, 16, -60, -10    # decades shown: kg and m


def plot(m, l):
    return (X_P + DEC * (math.log10(m) - M_LO), Y_P + DEC * (L_HI - math.log10(l)))


for m in (10.0 ** M_LO, 10.0 ** M_HI):
    for l in (compton(m), grav(m)):
        assert L_LO <= math.log10(l) <= L_HI                 # both lines stay inside the frame
e_top, e_bot = plot(M_E, compton(M_E)), plot(M_E, grav(M_E))
cross = plot(M_P, L_P)
assert abs((e_top[1] + e_bot[1]) / 2 - cross[1]) < 1e-9     # the electron's lengths are mirror images

LB = {
    'en': dict(title='TWO SIGNS IN ONE ε-BALL, ONE MIRROR AT THE PLANCK LENGTH',
               sub=('a vacuum tide: neighbouring geodesics', 'two lengths of one mass'),
               fan=('K = +2κ: the fan closes', 'K = −κ: the fan opens'),
               cap=('dashed: flat space', 'inside ε they differ by O(ε^{3})', 'vacuum: 2κ − κ − κ = 0'),
               prod='ħ/(mc) · Gm/c^{2} = ℓ_{P}² for every m',
               planck='ℓ_{P} = 1.6·10^{−35} m,  m_{P} = 2.2·10^{−8} kg'),
    'sr': dict(title='ДВА ЗНАКА У ЈЕДНОЈ ε-ЛОПТИ, ЈЕДНО ОГЛЕДАЛО НА ПЛАНКОВОЈ ДУЖИНИ',
               sub=('вакуумска плима: суседне геодезијске', 'две дужине једне масе'),
               fan=('K = +2κ: лепеза се скупља', 'K = −κ: лепеза се шири'),
               cap=('испрекидано: раван простор', 'унутар ε разликују се за O(ε^{3})', 'вакуум: 2κ − κ − κ = 0'),
               prod='ħ/(mc) · Gm/c^{2} = ℓ_{P}² за свако m',
               planck='ℓ_{P} = 1,6·10^{−35} m,  m_{P} = 2,2·10^{−8} kg'),
}

for lang, T in LB.items():
    s = [HEAD, text(22, 30, T['title'], GREY, 12, weight='bold')]
    s.append(line((270, 44), (270, 304), 'rgba(148,163,184,0.22)', 1.2))
    s.append(text(141, 52, T['sub'][0], BLUE, 11, 'middle', 'bold'))
    s.append(text(405, 52, T['sub'][1], GOLD, 11, 'middle', 'bold'))
    # ---- left: the two fans
    for ax, fn, col, lab in ((AX_T, s_pos, BLUE, T['fan'][0]), (AX_B, s_neg, PINK, T['fan'][1])):
        for k in (-2, -1, 1, 2):
            s.append(line((PX0, ax), (PX0 + RHO, ax - k * DPHI * RHO), DIM, 1.0, '4 3'))
        for k in (-2, -1, 0, 1, 2):
            pts = [(PX0 + r, ax - k * DPHI * fn(r)) for r in [RHO * t / 80 for t in range(81)]]
            s.append(poly(pts, col, 1.8 if k else 1.3))
        s.append(line((PX0 + EPS, ax - 15), (PX0 + EPS, ax + 15), WHITE, 1.1, '2 3'))
        s.append(text(PX0 + EPS, ax - 20, 'ε', WHITE, 11, 'middle', None, 'italic'))
        s.append(dot((PX0, ax), WHITE, 3.6))
        s.append(text(PX0 - 4, ax + 16, 'p', WHITE, 11, 'middle', None, 'italic'))
        s.append(text(PX0 + 12, ax - 36, lab, col, 10.5, None, 'bold'))
    s.append(text(141, 266, T['cap'][0], GREY, 10.5, 'middle'))
    s.append(text(141, 282, T['cap'][1], WHITE, 10.5, 'middle'))
    s.append(text(141, 298, T['cap'][2], GOLD, 10.5, 'middle', 'bold'))
    # ---- right: the Compton wavelength and the gravitational radius
    x_l, x_r = X_P, X_P + DEC * (M_HI - M_LO)
    y_t, y_b = Y_P, Y_P + DEC * (L_HI - L_LO)
    lo, hi = 10.0 ** M_LO, 10.0 ** M_HI
    shade = [plot(lo, compton(lo)), cross, plot(hi, grav(hi)), (x_r, y_b), (x_l, y_b)]
    s.append('  <polygon points="' + ' '.join(f'{x:.1f},{y:.1f}' for x, y in shade)
             + '" fill="rgba(168,85,247,0.13)" stroke="none"/>')
    s.append(line((x_l, y_t), (x_l, y_b), GREY, 1.2))
    s.append(line((x_l, y_b), (x_r, y_b), GREY, 1.2))
    for dec in range(M_LO, M_HI + 1, 12):
        x = X_P + DEC * (dec - M_LO)
        s.append(line((x, y_b), (x, y_b + 4), GREY, 1.0))
        lab = '10^{%s}' % str(dec).replace('-', '−') + (' kg' if dec == M_HI else '')
        s.append(text(x, y_b + 16, lab, GREY, 9.5, 'middle'))
    for dec in range(L_LO, L_HI + 1, 10):
        y = Y_P + DEC * (L_HI - dec)
        s.append(line((x_l - 4, y), (x_l, y), GREY, 1.0))
        if dec > L_LO:
            lab = '10^{%s}' % str(dec).replace('-', '−') + (' m' if dec == L_HI else '')
            s.append(text(x_l - 7, y + 3.5, lab, GREY, 9.5, 'end'))
    s.append(line((x_l, cross[1]), (x_r, cross[1]), GOLD, 1.1, '5 4'))
    s.append(line(plot(lo, compton(lo)), cross, BLUE, 2.0))
    s.append(line(cross, plot(hi, compton(hi)), BLUE, 2.0, None, 0.4))
    s.append(line(plot(lo, grav(lo)), cross, PINK, 2.0, None, 0.4))
    s.append(line(cross, plot(hi, grav(hi)), PINK, 2.0))
    s.append(line(e_top, e_bot, GREY, 1.0, '2 3'))
    s.append(dot(e_top, BLUE, 3.4))
    s.append(dot(e_bot, PINK, 3.4))
    s.append(text(e_top[0] + 6, cross[1] - 30, 'e^{−}', WHITE, 10.5))
    s.append(line(cross, (cross[0], y_b), GOLD, 1.1, '5 4'))
    s.append(dot(cross, GOLD, 4.4))
    s.append(text(cross[0] + 5, y_b - 6, 'm_{P}', GOLD, 10.5, None, 'bold'))
    s.append(text(x_r - 3, cross[1] - 6, 'ℓ_{P}', GOLD, 10.5, 'end', 'bold'))
    b1 = plot(1e-27, compton(1e-27))
    s.append(text(b1[0] + 8, b1[1] - 2, 'ħ/(mc)', BLUE, 10.5))
    b2 = plot(1e11, grav(1e11))
    s.append(text(b2[0] - 8, b2[1] - 2, 'Gm/c^{2}', PINK, 10.5, 'end'))
    s.append(text(405, 280, T['prod'], WHITE, 10.5, 'middle'))
    s.append(text(405, 298, T['planck'], GOLD, 10.5, 'middle'))
    s.append('</svg>')
    (out / f'quantum_first_mirrors_fields_gravity_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

print('wrote quantum_first_mirrors_fields_gravity_a/b (en, sr) to', out, '| three mirrors: x -> -x in all 6 orders | Weyl group:', len(group),
      'maps | fans at the end:', round(ratio_pos, 3), 'and', round(ratio_neg, 3), 'of flat | l_P =',
      f'{L_P:.6e} m, m_P = {M_P:.6e} kg | electron: {compton(M_E):.4e} m and {grav(M_E):.4e} m')
