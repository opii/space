"""SVGs for lesson `local_curvature_quantum_gravity` (the epsilon-ball: constant curvature as the local face of every geometry).

local_curvature_quantum_gravity_a: a torus with radii R = 2, r = 1, coloured by the sign and size of its Gaussian curvature
        K = cos v / (r (R + r cos v)), from +1/3 on the outer equator to -1 on the inner one.
        Three geodesic discs of radius eps = 0.5 (computed by shooting geodesics, i.e. the exponential map):
        on the outer equator (sphere-like), on the top circle v = pi/2 (flat-like) and on the inner
        equator (saddle-like), with the measured ratio C(eps) / (2 pi eps) of each.
local_curvature_quantum_gravity_b: the ratio C(r) / (2 pi r) of geodesic circles against r (horizontal axis proportional to r^2,
        so that the initial slope is -K/6): the constant-curvature models K = +1, 0, -1, the outer point
        of the torus (K = 1/3) with its osculating model, and the inner point of the torus (K = -1).
All coordinates are computed here; run:  python3 figures/local_curvature.py <out_dir>
"""
import math
import pathlib
import sys

OUT = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = "font-family=\"'Inter', sans-serif\""
HEAD = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
        'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
        'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')

R_T, r_T = 2.0, 1.0          # torus radii
EPS = 0.5                    # radius of the geodesic discs


def text(x, y, s, fill='#e2e8f0', size=11, anchor=None, weight=None):
    a = f' text-anchor="{anchor}"' if anchor else ''
    w = f' font-weight="{weight}"' if weight else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{fill}" {F} font-size="{size}"{w}{a}>{s}</text>'


def path(pts, close=False):
    s = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in pts)
    return s + (' Z' if close else '')


def dec(x, lang, nd=3):
    s = f'{x:.{nd}f}'
    return s.replace('.', ',') if lang == 'sr' else s


# ---------------------------------------------------------------- torus geometry and geodesics
def K_torus(v):
    return math.cos(v) / (r_T * (R_T + r_T * math.cos(v)))


def X(u, v):
    rho = R_T + r_T * math.cos(v)
    return (rho * math.cos(u), rho * math.sin(u), r_T * math.sin(v))


def normal(u, v):
    return (math.cos(v) * math.cos(u), math.cos(v) * math.sin(u), math.sin(v))


def rhs(st):
    """Geodesic equations of the torus metric (R + r cos v)^2 du^2 + r^2 dv^2."""
    u, v, du, dv = st
    rho = R_T + r_T * math.cos(v)
    return (du, dv, 2 * r_T * math.sin(v) / rho * du * dv, -rho * math.sin(v) / r_T * du * du)


def shoot(u0, v0, th, s, n=160):
    """exp_p(s * e(theta)) for the unit vector at angle theta from the u-direction; returns the path."""
    rho = R_T + r_T * math.cos(v0)
    st = (u0, v0, math.cos(th) / rho, math.sin(th) / r_T)
    h = s / n
    out = [(u0, v0)]
    for _ in range(n):
        k1 = rhs(st)
        k2 = rhs(tuple(a + h / 2 * b for a, b in zip(st, k1)))
        k3 = rhs(tuple(a + h / 2 * b for a, b in zip(st, k2)))
        k4 = rhs(tuple(a + h * b for a, b in zip(st, k3)))
        st = tuple(a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(st, k1, k2, k3, k4))
        out.append(st[:2])
    return out


def circumference(u0, v0, s, n_dir=720):
    pts = [X(*shoot(u0, v0, 2 * math.pi * k / n_dir, s, 120)[-1]) for k in range(n_dir)]
    return sum(math.dist(pts[k], pts[(k + 1) % n_dir]) for k in range(n_dir))


def s_K(K, x):
    if K > 0:
        return math.sin(math.sqrt(K) * x) / math.sqrt(K)
    if K < 0:
        return math.sinh(math.sqrt(-K) * x) / math.sqrt(-K)
    return x


# ================================================================ local_curvature_quantum_gravity_a: the torus with three eps-discs
ELEV = math.radians(35)
VIEW = (0.0, -math.cos(ELEV), math.sin(ELEV))         # from the torus towards the viewer
UP = (0.0, math.sin(ELEV), math.cos(ELEV))
RIGHT = (1.0, 0.0, 0.0)
SC, CX, CY = 56.0, 192.0, 184.0
LIGHT = (-0.35, -0.55, 0.76)
ln = math.sqrt(sum(c * c for c in LIGHT))
LIGHT = tuple(c / ln for c in LIGHT)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def scr(p):
    return (CX + SC * dot(p, RIGHT), CY - SC * dot(p, UP))


def mix(c1, c2, t):
    return tuple(a + (b - a) * t for a, b in zip(c1, c2))


PINK, SKY, AMBER = (244, 114, 182), (56, 189, 248), (251, 191, 36)
NEUTRAL = (100, 116, 139)
K_MAX, K_MIN = K_torus(0.0), K_torus(math.pi)


def face_colour(v, shade):
    K = K_torus(v)
    if K >= 0:
        base = mix(NEUTRAL, PINK, (K / K_MAX) ** 0.6)
    else:
        base = mix(NEUTRAL, SKY, (K / K_MIN) ** 0.6)
    c = tuple(int(round(x * shade)) for x in base)
    return f'#{c[0]:02x}{c[1]:02x}{c[2]:02x}'


NU, NV = 40, 20
quads = []
for i in range(NU):
    for j in range(NV):
        u0, u1 = 2 * math.pi * i / NU, 2 * math.pi * (i + 1) / NU
        v0, v1 = 2 * math.pi * j / NV, 2 * math.pi * (j + 1) / NV
        um, vm = (u0 + u1) / 2, (v0 + v1) / 2
        n = normal(um, vm)
        if dot(n, VIEW) <= 0:                               # back face
            continue
        corners = [X(u0, v0), X(u1, v0), X(u1, v1), X(u0, v1)]
        depth = dot(X(um, vm), VIEW)
        shade = 0.42 + 0.58 * max(0.0, dot(n, LIGHT))
        quads.append((depth, [scr(p) for p in corners], face_colour(vm, shade)))
quads.sort(key=lambda q: q[0])

# the three discs: outer equator (front left), top circle (front right), inner equator (far side)
DISCS = [
    ('1', -math.pi / 2 - 0.55, 0.0, '#f472b6'),
    ('2', -math.pi / 2 + 0.95, math.pi / 2, '#fbbf24'),
    ('3', math.pi / 2 + 0.15, math.pi, '#38bdf8'),
]
DISC_DATA = []
for tag, u0, v0, col in DISCS:
    ring = [X(*shoot(u0, v0, 2 * math.pi * k / 96, EPS)[-1]) for k in range(96)]
    spokes = [[X(*q) for q in shoot(u0, v0, 2 * math.pi * k / 8, EPS, 24)] for k in range(8)]
    ratio = circumference(u0, v0, EPS) / (2 * math.pi * EPS)
    DISC_DATA.append((tag, u0, v0, col, ring, spokes, ratio, K_torus(v0)))

LA = {
    'en': dict(title='A TORUS UNDER THE MAGNIFIER', sub='R = 2, r = 1; geodesic discs of radius ε = 0.5',
               rows=[('sphere-like', 'K = +1/3'), ('flat-like', 'K = 0'), ('saddle-like', 'K = −1')],
               key='K = cos v / (r (R + r cos v))', pos='K > 0', neg='K < 0'),
    'sr': dict(title='ТОРУС ПОД ЛУПОМ', sub='R = 2, r = 1; геодезијски дискови полупречника ε = 0,5',
               rows=[('налик сфери', 'K = +1/3'), ('налик равни', 'K = 0'), ('налик седлу', 'K = −1')],
               key='K = cos v / (r (R + r cos v))', pos='K > 0', neg='K < 0'),
}

for lang, T in LA.items():
    s = [HEAD]
    s.append(text(22, 30, T['title'], '#94a3b8', 12, weight='bold'))
    s.append(text(22, 48, T['sub'], '#e2e8f0', 11))
    s.append('  <g stroke-width="0.6" stroke-linejoin="round">')
    for _, pts, col in quads:
        s.append(f'  <path d="{path(pts, True)}" fill="{col}" stroke="{col}"/>')
    s.append('  </g>')
    # the visible part of the top circle v = pi/2, where K = 0
    top = [X(2 * math.pi * k / 180, math.pi / 2) for k in range(181)]
    run = []
    for k, p in enumerate(top):
        vis = dot(normal(2 * math.pi * k / 180, math.pi / 2 + 0.25), VIEW) > 0
        if vis:
            run.append(scr(p))
    s.append(f'  <path d="{path(run)}" fill="none" stroke="#fbbf24" stroke-opacity="0.7" stroke-width="1.2" stroke-dasharray="4 3"/>')
    for tag, u0, v0, col, ring, spokes, ratio, K in DISC_DATA:
        s.append(f'  <path d="{path([scr(p) for p in ring], True)}" fill="rgba(226,232,240,0.30)" stroke="{col}" stroke-width="2"/>')
        for sp in spokes:
            s.append(f'  <path d="{path([scr(p) for p in sp])}" fill="none" stroke="#050811" stroke-opacity="0.55" stroke-width="0.9"/>')
        cx, cy = scr(X(u0, v0))
        s.append(f'  <circle cx="{cx:.1f}" cy="{cy:.1f}" r="2.6" fill="#050811"/>')
        # number tag next to the disc
        tx, ty = {'1': (cx - 42, cy + 6), '2': (cx + 46, cy - 12), '3': (cx + 44, cy - 10)}[tag]
        s.append(f'  <circle cx="{tx:.1f}" cy="{ty - 4:.1f}" r="8" fill="#050811" stroke="{col}" stroke-width="1.4"/>')
        s.append(text(tx, ty, tag, col, 10.5, 'middle', 'bold'))
    # legend on the right
    LX, LY = 386, 92
    for k, ((name, kval), d) in enumerate(zip(T['rows'], DISC_DATA)):
        tag, col, ratio = d[0], d[3], d[6]
        y = LY + 58 * k
        s.append(f'  <circle cx="{LX + 8}" cy="{y - 4}" r="8" fill="#050811" stroke="{col}" stroke-width="1.4"/>')
        s.append(text(LX + 8, y, tag, col, 10.5, 'middle', 'bold'))
        s.append(text(LX + 22, y, name, col, 11.5, None, 'bold'))
        s.append(text(LX + 22, y + 16, kval, '#e2e8f0', 11))
        s.append(text(LX + 22, y + 32, f'C(ε) / 2πε = {dec(ratio, lang)}', '#e2e8f0', 11))
    # colour key and formula
    s.append(f'  <rect x="{LX}" y="268" width="14" height="10" rx="2" fill="rgb(244,114,182)"/>')
    s.append(text(LX + 19, 277, T['pos'], '#f9a8d4', 10.5))
    s.append(f'  <rect x="{LX + 64}" y="268" width="14" height="10" rx="2" fill="rgb(56,189,248)"/>')
    s.append(text(LX + 83, 277, T['neg'], '#7dd3fc', 10.5))
    s.append(text(LX, 300, T['key'], '#94a3b8', 10.5))
    s.append('</svg>')
    (OUT / f'local_curvature_quantum_gravity_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


# ================================================================ local_curvature_quantum_gravity_b: C(r) / (2 pi r) against r
X0, X1, Y0, Y1 = 62.0, 360.0, 286.0, 62.0          # plot box (pixels): x = r^2 in [0, 4], y in [0.4, 1.9]
RMAX, YMIN, YMAX = 2.0, 0.4, 1.9


def gx(r):
    return X0 + (X1 - X0) * (r * r) / (RMAX * RMAX)


def gy(y):
    return Y0 - (Y0 - Y1) * (y - YMIN) / (YMAX - YMIN)


RS = [0.02 + (RMAX - 0.02) * k / 120 for k in range(121)]
RS_T = [0.05 + (RMAX - 0.05) * k / 40 for k in range(41)]
TORUS_OUT = [(rr, circumference(0.0, 0.0, rr, 360) / (2 * math.pi * rr)) for rr in RS_T]
TORUS_IN = [(rr, circumference(0.0, math.pi, rr, 360) / (2 * math.pi * rr)) for rr in RS_T]

LB = {
    'en': dict(title='CIRCLES MEASURE CURVATURE: C(r) / 2πr', xlab='r (axis scaled as r²)',
               sph='sphere, K = +1', flat='plane, K = 0', hyp='hyperbolic, K = −1',
               tout='torus, outer point', tmod='its model, K = 1/3', tin='torus, inner point',
               slope='initial slope −K/6'),
    'sr': dict(title='КРУЖНИЦЕ МЕРЕ КРИВИНУ: C(r) / 2πr', xlab='r (оса у размери r²)',
               sph='сфера, K = +1', flat='раван, K = 0', hyp='хиперболичка, K = −1',
               tout='торус, спољна тачка', tmod='њен модел, K = 1/3', tin='торус, унутрашња тачка',
               slope='почетни нагиб −K/6'),
}

for lang, T in LB.items():
    s = [HEAD]
    s.append(text(22, 30, T['title'], '#94a3b8', 12, weight='bold'))
    # axes, grid and ticks
    s.append(f'  <line x1="{X0}" y1="{Y0}" x2="{X1 + 6}" y2="{Y0}" stroke="#64748b" stroke-width="1.2"/>')
    s.append(f'  <line x1="{X0}" y1="{Y0}" x2="{X0}" y2="{Y1 - 6}" stroke="#64748b" stroke-width="1.2"/>')
    for yv in (0.5, 0.75, 1.0, 1.25, 1.5, 1.75):
        s.append(f'  <line x1="{X0 - 4}" y1="{gy(yv):.1f}" x2="{X1}" y2="{gy(yv):.1f}" stroke="#1e293b" stroke-width="1"/>')
        s.append(text(X0 - 7, gy(yv) + 4, dec(yv, lang, 2), '#64748b', 10, 'end'))
    for rv in (0.5, 1.0, 1.5, 2.0):
        s.append(f'  <line x1="{gx(rv):.1f}" y1="{Y0}" x2="{gx(rv):.1f}" y2="{Y0 + 4}" stroke="#64748b" stroke-width="1"/>')
        s.append(text(gx(rv), Y0 + 15, dec(rv, lang, 1), '#64748b', 10, 'middle'))
    s.append(text(X1 + 4, Y0 + 27, T['xlab'], '#94a3b8', 10.5, 'end'))
    # tangent lines y = 1 - K r^2 / 6 for K = +1 and -1, up to r^2 = 2.4
    for K in (1.0, -1.0):
        s.append(f'  <line x1="{gx(0):.1f}" y1="{gy(1):.1f}" x2="{gx(math.sqrt(2.4)):.1f}" y2="{gy(1 - K * 2.4 / 6):.1f}" '
                 f'stroke="#e2e8f0" stroke-opacity="0.8" stroke-width="1.1" stroke-dasharray="2 3"/>')
    s.append(text(gx(math.sqrt(2.4)) - 4, gy(0.6) + 16, T['slope'], '#cbd5e1', 10.5, 'end'))
    # model curves
    curves = [
        ([(rr, math.sin(rr) / rr) for rr in RS], '#f472b6', 2.2, None),
        ([(rr, 1.0) for rr in RS], '#fbbf24', 2.2, None),
        ([(rr, math.sinh(rr) / rr) for rr in RS], '#38bdf8', 2.2, None),
        ([(rr, s_K(1 / 3, rr) / rr) for rr in RS], '#a855f7', 1.6, '6 4'),
    ]
    for pts, col, w, dash in curves:
        d = f' stroke-dasharray="{dash}"' if dash else ''
        s.append(f'  <path d="{path([(gx(a), gy(b)) for a, b in pts if YMIN <= b <= YMAX])}" fill="none" stroke="{col}" stroke-width="{w}"{d}/>')
    # torus points (computed by shooting geodesics)
    s.append(f'  <path d="{path([(gx(a), gy(b)) for a, b in TORUS_OUT])}" fill="none" stroke="#a855f7" stroke-width="2.4"/>')
    for a, b in TORUS_IN[::2]:
        s.append(f'  <circle cx="{gx(a):.1f}" cy="{gy(b):.1f}" r="2.3" fill="#e2e8f0"/>')
    # legend
    LX, LY = 372, 92
    rows = [(T['sph'], '#f472b6', 'line'), (T['flat'], '#fbbf24', 'line'), (T['hyp'], '#38bdf8', 'line'),
            (T['tout'], '#a855f7', 'line'), (T['tmod'], '#a855f7', 'dash'), (T['tin'], '#e2e8f0', 'dots')]
    for k, (lab, col, kind) in enumerate(rows):
        y = LY + 24 * k
        if kind == 'line':
            s.append(f'  <line x1="{LX}" y1="{y - 4}" x2="{LX + 20}" y2="{y - 4}" stroke="{col}" stroke-width="2.4"/>')
        elif kind == 'dash':
            s.append(f'  <line x1="{LX}" y1="{y - 4}" x2="{LX + 20}" y2="{y - 4}" stroke="{col}" stroke-width="1.6" stroke-dasharray="6 4"/>')
        else:
            for xx in (LX + 3, LX + 10, LX + 17):
                s.append(f'  <circle cx="{xx}" cy="{y - 4}" r="2.3" fill="{col}"/>')
        s.append(text(LX + 26, y, lab, col if kind != 'dots' else '#e2e8f0', 10.5))
    s.append('</svg>')
    (OUT / f'local_curvature_quantum_gravity_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

if __name__ == '__main__':
    for tag, u0, v0, col, ring, spokes, ratio, K in DISC_DATA:
        print(f'disc {tag}: K = {K:+.4f}, C(eps)/(2 pi eps) = {ratio:.4f}')
