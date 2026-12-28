"""SVGs for lesson `mirrors_transport_lie_riemann` (count the mirrors: spin, parallel transport, Lie dragging, Riemann tensor), EN and SR.

mirrors_transport_lie_riemann_a: count the mirrors, four panels; every image is computed by applying the actual reflections.
        1 mirror: a flag and its mirror image (orientation reversed); a vector lying in the mirror is kept (+1),
                  a vector across it is reversed (-1).
        2 parallel mirrors at distance d: P -> P' -> P'' = P translated by 2d.
        2 mirrors crossing at alpha = 30 deg: P -> P' -> P'' = P rotated by 2 alpha = 60 deg about O.
        4 mirrors (two motions, then back): a geodesic quadrilateral on the unit sphere with vertices
                  (lat, lon) = (10, -30), (10, 30), (60, 30), (60, -30) deg. Each side is crossed by a
                  transvection (the rotation about p x q), which carries a tangent vector parallel; the vector comes
                  back turned counterclockwise by the enclosed area. Both are computed (0.7275 rad = 41.7 deg) and
                  must agree (Girard: angle sum - 2 pi).
mirrors_transport_lie_riemann_b: one lap of the latitude of Belgrade (44.82 deg N, colatitude theta = 45.18 deg), orthographic view.
        Gold: the Lie-dragged vector (flow of d/dphi = rotation about the axis), always due east, back unchanged.
        Pink: the parallel vector V = sin(c s) e_theta + cos(c s) e_phi, c = cos(theta), s = phi - phi_0, started due
              east; after one lap it is turned by 2 pi (1 - cos theta) = 106.2 deg counterclockwise (seen from
              outside), and 1.854 rad equals the area of the polar cap in steradians.
Run:  python3 figures/mirrors_transport.py <out_dir>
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


def dot(p, color, r=4.2, hollow=False):
    if hollow:
        return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="#050811" stroke="{color}" stroke-width="1.6"/>'
    return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{color}" stroke="#050811" stroke-width="1.2"/>'


# ---------------------------------------------------------------------- small 2D / 3D helpers
def refl_line(p, o, ang):
    """Reflect the point p (math coordinates) in the line through o at angle ang (radians)."""
    x, y = p[0] - o[0], p[1] - o[1]
    c, s = math.cos(2 * ang), math.sin(2 * ang)
    return (o[0] + c * x + s * y, o[1] + s * x - c * y)


def vdot(a, b):
    return sum(x * y for x, y in zip(a, b))


def vcross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def vunit(a):
    n = math.sqrt(vdot(a, a))
    return tuple(x / n for x in a)


def vadd(a, b, t=1.0):
    return tuple(x + t * y for x, y in zip(a, b))


def rotate(n, t, x):
    """Rotate x by the angle t about the unit axis n (Rodrigues)."""
    c, s = math.cos(t), math.sin(t)
    nx, d = vcross(n, x), vdot(n, x)
    return tuple(x[i] * c + nx[i] * s + n[i] * d * (1 - c) for i in range(3))


def latlon(lat, lon):
    la, lo = math.radians(lat), math.radians(lon)
    return (math.cos(la) * math.cos(lo), math.cos(la) * math.sin(lo), math.sin(la))


class View:
    """Orthographic view of the unit sphere (z = north) from elevation `elev` above the meridian lon = 0."""

    def __init__(self, cx, cy, r, elev_deg):
        e = math.radians(elev_deg)
        self.cx, self.cy, self.r = cx, cy, r
        self.w = (math.cos(e), 0.0, math.sin(e))          # towards the viewer
        self.u = (0.0, 1.0, 0.0)                           # screen right
        self.v = (-math.sin(e), 0.0, math.cos(e))         # screen up

    def scr(self, p):
        return (self.cx + self.r * vdot(p, self.u), self.cy - self.r * vdot(p, self.v))

    def depth(self, p):
        return vdot(p, self.w)

    def curve(self, pts, color, width, back_opacity=0.45):
        """Front runs solid, back runs dashed."""
        s, run, front = [], [], None
        for p in pts:
            f = self.depth(p) >= 0
            if front is None or f == front:
                run.append(self.scr(p))
            else:
                run.append(self.scr(p))
                s.append((front, run))
                run = [self.scr(p)]
            front = f
        s.append((front, run))
        return [poly(r, color, width if f else 1.0, None if f else '3 4', 1.0 if f else back_opacity)
                for f, r in s if len(r) > 1]


# ====================================================================== mirrors_transport_lie_riemann_a: count the mirrors
PX = (78.0, 206.0, 338.0, 468.0)        # panel centres
FL, FW, FH = 36.0, 14.0, 12.0           # flag: pole length, flag width, flag height


def flag_pts(base, e, f):
    """Pole from `base` along e; triangular flag at the top on the side f (math coordinates)."""
    top = vadd(base, e, FL)
    tip = vadd(vadd(base, e, FL - FH / 2), f, FW)
    low = vadd(base, e, FL - FH)
    return [base, top, tip, low]


def draw_flag(pts, to_scr, color, hollow=False):
    base, top, tip, low = [to_scr(p) for p in pts]
    s = [poly([base, top], color, 2.0)]
    fill = '#050811' if hollow else color
    op = '' if hollow else ' fill-opacity="0.85"'
    s.append(f'  <path d="M {top[0]:.1f} {top[1]:.1f} L {tip[0]:.1f} {tip[1]:.1f} L {low[0]:.1f} {low[1]:.1f} Z" '
             f'fill="{fill}"{op} stroke="{color}" stroke-width="1.4"/>')
    return s


LA = {
    'en': dict(title='COUNT THE MIRRORS',
               top=('1 mirror', '2 mirrors', '2 mirrors', '4 mirrors'),
               sub=('', 'parallel', 'crossing', 'two motions, a loop'),
               l1=('orientation flips', 'translation by 2d', 'rotation by 2α', 'angle = K · area'),
               l2=('spin · parity', 'momentum p', 'angular momentum L', 'holonomy · flux'),
               l3=('eigenvalues ±1', 'e^{−2i d p/ħ}', 'e^{−2i α L/ħ}', 'e^{iqΦ/ħ}')),
    'sr': dict(title='ПРЕБРОЈТЕ ОГЛЕДАЛА',
               top=('1 огледало', '2 огледала', '2 огледала', '4 огледала'),
               sub=('', 'паралелна', 'секу се', 'два кретања, петља'),
               l1=('оријентација се обрће', 'транслација за 2d', 'ротација за 2α', 'угао = K · површина'),
               l2=('спин · парност', 'импулс p', 'момент импулса L', 'холономија · флукс'),
               l3=('сопствене вредности ±1', 'e^{−2i d p/ħ}', 'e^{−2i α L/ħ}', 'e^{iqΦ/ħ}')),
}

# ---- panel 4 geometry: the geodesic quadrilateral and the transported vector
QUAD = [latlon(10, -30), latlon(10, 30), latlon(60, 30), latlon(60, -30)]
V0 = vcross(vunit(vcross(QUAD[0], QUAD[1])), QUAD[0])      # unit tangent at A along the first side
CARRIED = [V0]
for k in range(4):
    p, q = QUAD[k], QUAD[(k + 1) % 4]
    CARRIED.append(rotate(vunit(vcross(p, q)), math.acos(vdot(p, q)), CARRIED[-1]))
A = QUAD[0]
HOL = math.atan2(vdot(vcross(V0, CARRIED[-1]), A), vdot(V0, CARRIED[-1]))
ANG = 0.0
for k in range(4):
    b, a_, c_ = QUAD[k], QUAD[k - 1], QUAD[(k + 1) % 4]
    t1 = vunit(vadd(a_, b, -vdot(a_, b)))
    t2 = vunit(vadd(c_, b, -vdot(c_, b)))
    ANG += math.acos(vdot(t1, t2))
AREA = ANG - 2 * math.pi
assert abs(HOL - AREA) < 1e-9, (HOL, AREA)


def panel_a(lang, T):
    s = [HEAD, text(24, 32, T['title'], GREY, 12, weight='bold')]
    for k, cx in enumerate(PX):
        s.append(text(cx, 62, T['top'][k], GOLD, 12, 'middle', 'bold'))
        if T['sub'][k]:
            s.append(text(cx, 78, T['sub'][k], GREY, 10, 'middle'))
        s.append(text(cx, 254, T['l1'][k], WHITE, 11, 'middle', 'bold'))
        s.append(text(cx, 272, T['l2'][k], GOLD, 10.5, 'middle'))
        s.append(text(cx, 292, T['l3'][k], PURPLE, 11, 'middle'))
    # thin separators between the panels
    for x in ((PX[0] + PX[1]) / 2 + 6, (PX[1] + PX[2]) / 2 + 4, (PX[2] + PX[3]) / 2 + 2):
        s.append(f'  <line x1="{x:.1f}" y1="92" x2="{x:.1f}" y2="226" stroke="{DIM}" stroke-width="0.8" '
                 f'stroke-opacity="0.5"/>')

    # ---------------- panel 1: one mirror (vertical line x = 0 in local coordinates)
    cx, cy = PX[0], 230.0

    def sc1(p):
        return (cx + p[0], cy - p[1])
    s.append(poly([sc1((0, 6)), sc1((0, 136))], BLUE, 2.2))
    P = flag_pts((-30.0, 72.0), (0.0, 1.0), (1.0, 0.0))
    s += draw_flag(P, sc1, WHITE)
    s += draw_flag([refl_line(p, (0, 0), math.pi / 2) for p in P], sc1, GOLD)
    # eigenvectors: along the mirror (+1) and across it (-1)
    o = (0.0, 22.0)
    s += arrow(sc1(o), sc1((0.0, 52.0)), GOLD, 2.4, 7.5)
    s.append(text(sc1((6, 40))[0], sc1((6, 40))[1], '+1', GOLD, 11, weight='bold'))
    s += arrow(sc1(o), sc1((30.0, 22.0)), WHITE, 2.0, 7.0)
    s += arrow(sc1(o), sc1(refl_line((30.0, 22.0), (0, 0), math.pi / 2)), PINK, 2.0, 7.0)
    s.append(text(sc1((-34, 28))[0], sc1((-34, 28))[1], '−1', PINK, 11, 'middle', 'bold'))

    # ---------------- panel 2: two parallel mirrors x = a, x = b (local coordinates, y up)
    cx = PX[1]
    g = 6.0
    x0 = -36.0
    a = x0 + FW + g
    d = FW + 2 * g
    b = a + d

    def sc2(p):
        return (cx + p[0], cy - p[1])
    s.append(poly([sc2((a, 36)), sc2((a, 136))], BLUE, 2.2))
    s.append(poly([sc2((b, 36)), sc2((b, 136))], PINK, 2.2))
    P = flag_pts((x0, 72.0), (0.0, 1.0), (1.0, 0.0))
    P1 = [refl_line(p, (a, 0), math.pi / 2) for p in P]
    P2 = [refl_line(p, (b, 0), math.pi / 2) for p in P1]
    assert all(abs(q[0] - p[0] - 2 * d) < 1e-9 and abs(q[1] - p[1]) < 1e-9 for p, q in zip(P, P2))
    s += draw_flag(P, sc2, WHITE)
    s += draw_flag(P1, sc2, GREY, hollow=True)
    s += draw_flag(P2, sc2, GOLD)
    for pts, lab, col in ((P, 'P', WHITE), (P1, 'P′', GREY), (P2, 'P″', GOLD)):
        mx = (pts[1][0] + pts[2][0]) / 2
        s.append(text(sc2((mx, 120))[0], sc2((mx, 120))[1], lab, col, 11, 'middle', style='italic'))
    # d between the mirrors, 2d from P to P''
    yd = 56.0
    s += arrow(sc2((a + 13, yd)), sc2((b, yd)), GREY, 1.2, 5.0)
    s += arrow(sc2((a + 13, yd)), sc2((a, yd)), GREY, 1.2, 5.0)
    s.append(text(sc2((a + 13, yd - 13))[0], sc2((a + 13, yd - 13))[1], 'd', GREY, 11, 'middle', style='italic'))
    y2 = 22.0
    s += arrow(sc2((x0, y2)), sc2((x0 + 2 * d, y2)), GOLD, 1.8, 7.0)
    s.append(text(sc2((x0 + d, y2 - 16))[0], sc2((x0 + d, y2 - 16))[1], '2d', GOLD, 11, 'middle',
                  'bold', 'italic'))

    # ---------------- panel 3: two mirrors through O at angles 0 and alpha
    alpha = math.radians(30)
    O = (PX[2], 156.0)

    def sc3(p):
        return (O[0] + p[0], O[1] - p[1])
    for ang, col in ((0.0, BLUE), (alpha, PINK)):
        e = (math.cos(ang), math.sin(ang))
        s.append(poly([sc3((-62 * e[0], -62 * e[1])), sc3((62 * e[0], 62 * e[1]))], col, 2.2))
    phi = math.radians(-120)
    e, f = (math.cos(phi), math.sin(phi)), (-math.sin(phi), math.cos(phi))
    P = flag_pts((22 * e[0], 22 * e[1]), e, f)
    P1 = [refl_line(p, (0, 0), 0.0) for p in P]
    P2 = [refl_line(p, (0, 0), alpha) for p in P1]
    c2, s2 = math.cos(2 * alpha), math.sin(2 * alpha)
    assert all(abs(q[0] - (c2 * p[0] - s2 * p[1])) < 1e-9 and abs(q[1] - (s2 * p[0] + c2 * p[1])) < 1e-9
               for p, q in zip(P, P2))
    s += draw_flag(P, sc3, WHITE)
    s += draw_flag(P1, sc3, GREY, hollow=True)
    s += draw_flag(P2, sc3, GOLD)
    for pts, lab, col in ((P, 'P', WHITE), (P1, 'P′', GREY), (P2, 'P″', GOLD)):
        top = pts[1]                                       # label just beyond the top of the pole
        r = math.hypot(*top)
        q = sc3((top[0] * (r + 12) / r, top[1] * (r + 12) / r))
        s.append(text(q[0], q[1] + 4, lab, col, 11, 'middle', style='italic'))
    # arcs: alpha between the mirrors, 2 alpha from P to P''
    arc = [sc3((18 * math.cos(t), 18 * math.sin(t))) for t in (alpha * j / 20 for j in range(21))]
    s.append(poly(arc, GREY, 1.2))
    q = sc3((32 * math.cos(alpha / 2), 32 * math.sin(alpha / 2)))
    s.append(text(q[0], q[1] + 4, 'α', GREY, 11, 'middle', style='italic'))
    t0, t1 = phi, phi + 2 * alpha
    arc = [sc3((16 * math.cos(t), 16 * math.sin(t))) for t in (t0 + (t1 - t0) * j / 30 for j in range(31))]
    s.append(poly(arc[:-2], GOLD, 1.6))
    s.append(head(arc[-1], (arc[-1][0] - arc[-3][0], arc[-1][1] - arc[-3][1]), GOLD, 6.0))
    q = sc3((34 * math.cos(phi + alpha), 34 * math.sin(phi + alpha)))
    s.append(text(q[0], q[1] + 4, '2α', GOLD, 11, 'middle', 'bold', 'italic'))
    s.append(dot(sc3((0, 0)), WHITE, 3.0))
    q = sc3((-15, 3))
    s.append(text(q[0], q[1], 'O', WHITE, 10.5, 'middle', style='italic'))

    # ---------------- panel 4: the geodesic quadrilateral on the unit sphere
    V = View(PX[3], 158.0, 60.0, 20.0)
    s.append(f'  <circle cx="{V.cx:.1f}" cy="{V.cy:.1f}" r="{V.r:.1f}" fill="rgba(56,189,248,0.05)" '
             f'stroke="{GREY}" stroke-width="1.2"/>')
    s += V.curve([latlon(0, 360 * j / 180) for j in range(181)], DIM, 1.0)
    for k in range(4):
        p, q_ = QUAD[k], QUAD[(k + 1) % 4]
        n = vunit(vcross(p, q_))
        om = math.acos(vdot(p, q_))
        pts = [rotate(n, om * j / 40, p) for j in range(41)]
        s += V.curve(pts, BLUE, 1.8)
        m0, m1 = V.scr(pts[21]), V.scr(pts[19])
        s.append(head(m0, (m0[0] - m1[0], m0[1] - m1[1]), BLUE, 6.0))
    L = 0.36
    for k in range(4):
        p, v = QUAD[k], CARRIED[k]
        col = GOLD if k == 0 else PINK
        s += arrow(V.scr(p), V.scr(vadd(p, v, L)), col, 2.0 if k == 0 else 1.6, 6.5)
    s += arrow(V.scr(A), V.scr(vadd(A, CARRIED[-1], L)), PINK, 2.2, 6.5)
    # the angle between the start vector and the returned one, in the tangent plane at A
    w90 = vcross(A, V0)                                  # V0 turned by +90 deg in the tangent plane at A

    def turned(t, r):
        return vadd(A, vadd(tuple(math.cos(t) * x for x in V0), tuple(math.sin(t) * x for x in w90)), r)
    s.append(poly([V.scr(turned(HOL * j / 20, 0.2)) for j in range(21)], WHITE, 1.1))
    for p in QUAD:
        s.append(dot(V.scr(p), WHITE, 2.6))
    q = V.scr(turned(HOL / 2, 0.48))
    deg = f'{math.degrees(HOL):.0f}°'
    s.append(text(q[0] + 2, q[1] + 4, deg, WHITE, 10, 'start'))
    s.append('</svg>')
    (out / f'mirrors_transport_lie_riemann_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


for lang, T in LA.items():
    panel_a(lang, T)
print(f'mirrors_transport_lie_riemann_a: holonomy of the quadrilateral = {HOL:.4f} rad = {math.degrees(HOL):.2f} deg; '
      f'Girard area = {AREA:.4f}')

# ====================================================================== mirrors_transport_lie_riemann_b: Lie dragging vs parallel transport
LAT = 44.82                              # Belgrade, deg N
TH = math.radians(90 - LAT)              # colatitude
C = math.cos(TH)
HOLB = 2 * math.pi * (1 - C)             # holonomy (rad) = cap area (sr) on the unit sphere
PHI0 = 0.0                               # start on the meridian that faces the viewer


def on_lat(ph):
    return (math.sin(TH) * math.cos(ph), math.sin(TH) * math.sin(ph), math.cos(TH))


def e_phi(ph):
    return (-math.sin(ph), math.cos(ph), 0.0)


def e_th(ph):
    return (math.cos(TH) * math.cos(ph), math.cos(TH) * math.sin(ph), -math.sin(TH))


def par_vec(ph):
    """The parallel vector, started due east at PHI0: sin(c s) e_theta + cos(c s) e_phi."""
    s_ = ph - PHI0
    a, b = math.sin(C * s_), math.cos(C * s_)
    return vadd(tuple(a * x for x in e_th(ph)), tuple(b * x for x in e_phi(ph)))


# numerical check of the transport ODE da/ds = c b, db/ds = -c a (Levi-Civita on the sphere, frame e_theta, e_phi)
_a, _b, _n = 0.0, 1.0, 200000
for _ in range(_n):
    h = 2 * math.pi / _n
    _a, _b = _a + h * C * _b, _b - h * C * _a
_ang = math.atan2(-_a, _b)               # angle of (e_phi, -e_theta) = (east, north) components
assert abs((_ang % (2 * math.pi)) - HOLB) < 1e-3, (_ang, HOLB)

LB = {
    'en': dict(title='ONE LAP OF THE LATITUDE OF BELGRADE', plane='tangent plane at the start',
               east='east', north='north', start='start', npole='N',
               leg1='Lie-dragged: stays due east', leg2='parallel: turns at rate cos θ',
               t1='colatitude θ = 45.2°', t2='2π(1 − cos θ) = 1.854 rad = 106.2°', t3='= cap area 1.854 sr'),
    'sr': dict(title='ЈЕДАН КРУГ ПО УПОРЕДНИКУ БЕОГРАДА', plane='тангентна раван у почетној тачки',
               east='исток', north='север', start='почетак', npole='С',
               leg1='Лијево превлачење: увек на исток', leg2='паралелни: окреће се брзином cos θ',
               t1='коширина θ = 45,2°', t2='2π(1 − cos θ) = 1,854 rad = 106,2°', t3='= површина капе 1,854 sr'),
}

for lang, T in LB.items():
    V = View(168.0, 194.0, 112.0, 50.0)
    s = [HEAD, text(24, 32, T['title'], GREY, 12, weight='bold')]
    s.append(f'  <circle cx="{V.cx:.1f}" cy="{V.cy:.1f}" r="{V.r:.1f}" fill="rgba(56,189,248,0.05)" '
             f'stroke="{GREY}" stroke-width="1.2"/>')
    # the polar cap: seen from 50 deg above the equator the whole latitude circle is in front
    ring = [on_lat(2 * math.pi * j / 360) for j in range(360)]
    assert all(V.depth(p) > 0 for p in ring)
    capd = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in (V.scr(p) for p in ring)) + ' Z'
    s.append(f'  <path d="{capd}" fill="{PURPLE}" fill-opacity="0.13" stroke="none"/>')
    s += V.curve([latlon(0, 360 * j / 180) for j in range(181)], DIM, 1.0, 0.0)     # front half of the equator
    s += V.curve([on_lat(2 * math.pi * j / 240) for j in range(241)], PURPLE, 2.0)
    npole = V.scr((0.0, 0.0, 1.0))
    s.append(dot(npole, WHITE, 3.2))
    s.append(text(npole[0] + 7, npole[1] - 5, T['npole'], WHITE, 11, weight='bold'))
    # direction of travel: arrowhead on the front arc
    pa, pb = V.scr(on_lat(math.radians(26))), V.scr(on_lat(math.radians(22)))
    s.append(head(pa, (pa[0] - pb[0], pa[1] - pb[1]), PURPLE, 8.0))
    L = 0.30
    for k in range(8):
        ph = PHI0 + k * math.pi / 4
        p = on_lat(ph)
        dep = V.depth(p)
        op = 1.0 if dep > 0.02 else 0.3
        s += arrow(V.scr(p), V.scr(vadd(p, e_phi(ph), L)), GOLD, 2.2, 7.0, opacity=op)
        if k > 0:
            s += arrow(V.scr(p), V.scr(vadd(p, par_vec(ph), L)), PINK, 2.2, 7.0, opacity=op)
        s.append(dot(V.scr(p), WHITE, 2.8))
    p0 = on_lat(PHI0)
    s += arrow(V.scr(p0), V.scr(vadd(p0, par_vec(PHI0 + 2 * math.pi), L)), PINK, 2.2, 7.0, dash='4 3')
    q = V.scr(p0)
    s.append(text(q[0], q[1] + 20, T['start'], WHITE, 10.5, 'middle'))
    # inset: the tangent plane at the start (east to the right, north up)
    ox, oy, R = 412.0, 156.0, 62.0
    s.append(text(ox, 66, T['plane'], GREY, 10.5, 'middle'))
    s.append(f'  <line x1="{ox - 18:.1f}" y1="{oy}" x2="{ox + R + 16:.1f}" y2="{oy}" stroke="{DIM}" stroke-width="1"/>')
    s.append(f'  <line x1="{ox}" y1="{oy + 18}" x2="{ox}" y2="{oy - R - 14:.1f}" stroke="{DIM}" stroke-width="1"/>')
    s.append(text(ox + R + 18, oy + 4, T['east'], GREY, 10, 'start'))
    s.append(text(ox + 6, oy - R - 6, T['north'], GREY, 10, 'start'))
    s += arrow((ox, oy), (ox + R, oy), GOLD, 2.6, 8.0)
    # the returned parallel vector, from the (east, north) components of the transported vector
    pe, pn = vdot(par_vec(PHI0 + 2 * math.pi), e_phi(PHI0)), -vdot(par_vec(PHI0 + 2 * math.pi), e_th(PHI0))
    ang = math.atan2(pn, pe)
    assert abs(ang - HOLB) < 1e-9, (ang, HOLB)
    s += arrow((ox, oy), (ox + R * math.cos(ang), oy - R * math.sin(ang)), PINK, 2.6, 8.0)
    arc = [(ox + 24 * math.cos(t), oy - 24 * math.sin(t)) for t in (ang * j / 40 for j in range(41))]
    s.append(poly(arc, WHITE, 1.2))
    s.append(text(ox + 38 * math.cos(ang / 2) + 2, oy - 38 * math.sin(ang / 2) + 4,
                  f'{math.degrees(ang):.0f}°', WHITE, 11, 'start', 'bold'))
    # legend and numbers
    ly = 206.0
    lx = 304.0
    s += arrow((lx, ly - 4), (lx + 22, ly - 4), GOLD, 2.2, 6.5)
    s.append(text(lx + 28, ly, T['leg1'], GOLD, 10.5))
    s += arrow((lx, ly + 14), (lx + 22, ly + 14), PINK, 2.2, 6.5)
    s.append(text(lx + 28, ly + 18, T['leg2'], PINK, 10.5))
    s.append(text(lx, 256, T['t1'], WHITE, 10.5))
    s.append(text(lx, 274, T['t2'], WHITE, 10.5))
    s.append(text(lx, 292, T['t3'], PURPLE, 10.5))
    s.append('</svg>')
    (out / f'mirrors_transport_lie_riemann_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

print(f'mirrors_transport_lie_riemann_b: colatitude {math.degrees(TH):.2f} deg, cos = {C:.4f}, holonomy = {HOLB:.4f} rad = '
      f'{math.degrees(HOLB):.2f} deg; parallel vector turns {math.degrees(C * 2 * math.pi):.1f} deg clockwise '
      f'relative to (e_theta, e_phi)')
for name in ('mirrors_transport_lie_riemann_a', 'mirrors_transport_lie_riemann_b'):
    for lang in ('en', 'sr'):
        print('wrote', out / f'{name}_{lang}.svg')
