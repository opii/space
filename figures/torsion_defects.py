"""SVGs for lesson `torsion_defects_strong_sources` (torsion: crystal defects, spacetime and strong sources), English and Serbian.

torsion_defects_strong_sources_a: Volterra's defects are rigid motions.
        Left: an edge dislocation in a square lattice. The atoms (i + 1/2, j + 1/2) are moved by the
              displacement field of an edge dislocation in an isotropic body (Hirth & Lothe; Poisson ratio
              0.3, Burgers vector one lattice step, cut along the negative x-axis). A Burgers circuit of
              7 steps down, right, up and left, walked atom by atom (the atom nearest to each intended
              step), misses its starting atom by one lattice step b.
        Right: a pentagon (+60°) centred at c1 and a heptagon (-60°) centred at c2 share an edge (side
              1.42 Å, so |c2 - c1| = sum of the two apothems = 2.45 Å). A ring centre P of the reference
              lattice (spacing |c2 - c1|) is turned by +60° about c1 and then by -60° about c2; it lands
              on P + b with b = (c2 - c1)(1 - e^{-i 60°}), again a lattice point, and |b| = |c2 - c1|.
torsion_defects_strong_sources_b: Left: a straight cosmic string as a cone, unrolled. A wedge of angle delta (drawn as 50°) is cut
              out along the ray from the string to the source S; its two edges are glued, so S appears on
              both. The straight lines from the observer O to the two copies are the two light paths; the
              images are delta * l / (l + d) apart (here about 23°).
        Right: a Wilson loop: the rectangle C of width r and duration T traced by a static quark and
              antiquark; the colour flux tube between them sweeps its area, <W(C)> ~ exp(-sigma r T), so
              V(r) = sigma r. Below: the flux tube at one instant.
Run:  python3 figures/torsion_defects.py <out_dir>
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


def poly(pts, color, width=1.6, dash=None, opacity=None, fill='none'):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' stroke-opacity="{opacity}"' if opacity is not None else ''
    p = ' '.join(f'{x:.1f},{y:.1f}' for x, y in pts)
    return f'  <polyline points="{p}" fill="{fill}" stroke="{color}" stroke-width="{width}"{d}{o}/>'


def polygon(pts, stroke, fill, width=1.6):
    p = ' '.join(f'{x:.1f},{y:.1f}' for x, y in pts)
    return f'  <polygon points="{p}" fill="{fill}" stroke="{stroke}" stroke-width="{width}"/>'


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


def arrow(p, q, color, width=1.8, size=7.0, dash=None):
    """A straight arrow from p to q, the shaft stopping at the base of the head."""
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    base = (q[0] - 0.8 * size * dx / n, q[1] - 0.8 * size * dy / n)
    return [line(p, base, color, width, dash), head(q, (dx, dy), color, size)]


def dot(p, color, r=4.0, hollow=False):
    if hollow:
        return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="#050811" stroke="{color}" stroke-width="1.6"/>'
    return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{color}" stroke="#050811" stroke-width="1.0"/>'


# ====================================================================== torsion_defects_strong_sources_a, left: edge dislocation
S_PX = 20.0                                   # px per lattice step
CXL, CYL = 141.0, 166.0                       # dislocation core (screen)
NU = 0.3                                      # Poisson ratio
B = 1.0                                       # Burgers vector, in lattice steps


def edge_displacement(x, y):
    """Displacement of an edge dislocation along z with Burgers vector B e_x (Hirth & Lothe, isotropic)."""
    r2 = x * x + y * y
    th = math.atan2(y, x)                     # cut along the negative x-axis
    ux = B / (2 * math.pi) * (th + x * y / (2 * (1 - NU) * r2))
    uy = -B / (2 * math.pi) * ((1 - 2 * NU) / (4 * (1 - NU)) * math.log(r2) + (x * x - y * y) / (4 * (1 - NU) * r2))
    return ux, uy


atoms = {}
for i in range(-5, 5):
    for j in range(-5, 5):
        x, y = i + 0.5, j + 0.5
        ux, uy = edge_displacement(x, y)
        atoms[(i, j)] = (x + ux, y + uy)


def scr_l(p):
    return (CXL + S_PX * p[0], CYL - S_PX * p[1])


def nearest(target):
    return min(atoms, key=lambda k: math.hypot(atoms[k][0] - target[0], atoms[k][1] - target[1]))


# bonds: nearby pairs whose direction is close to a lattice direction
bonds = []
keys = list(atoms)
for a_i, ka in enumerate(keys):
    for kb in keys[a_i + 1:]:
        (xa, ya), (xb, yb) = atoms[ka], atoms[kb]
        d = math.hypot(xb - xa, yb - ya)
        if d < 1.32:
            ang = math.degrees(math.atan2(yb - ya, xb - xa)) % 90
            if ang < 30 or ang > 60:
                bonds.append((ka, kb))

# Burgers circuit: 7 steps down, right, up, left, atom to atom
start = nearest((-3.5, 3.5))
path = [start]
cur = start
for (dx, dy) in [(0, -1)] * 7 + [(1, 0)] * 7 + [(0, 1)] * 7 + [(-1, 0)] * 7:
    cx_, cy_ = atoms[cur]
    nxt = nearest((cx_ + dx, cy_ + dy))
    path.append(nxt)
    cur = nxt
gap = (atoms[start][0] - atoms[cur][0], atoms[start][1] - atoms[cur][1])
assert abs(math.hypot(*gap) - 1.0) < 0.25, gap     # the circuit misses by one lattice step

# ====================================================================== torsion_defects_strong_sources_a, right: 5-7 dipole
K_PX = 26.0                                   # px per ångström
C1 = complex(383.0, -112.0)                   # screen position of c1 as a complex number (y up = -screen y)
SIDE = 1.42                                   # C-C bond, Å
R5, R7 = SIDE / (2 * math.sin(math.pi / 5)), SIDE / (2 * math.sin(math.pi / 7))
AP5, AP7 = SIDE / (2 * math.tan(math.pi / 5)), SIDE / (2 * math.tan(math.pi / 7))
DIST = AP5 + AP7                              # |c2 - c1| = 2.451 Å (graphene: a = 2.46 Å)
OMEGA = math.pi / 3


def rot(c, om, z):
    return c + cmath.exp(1j * om) * (z - c)


c1, c2 = 0j, complex(DIST, 0.0)
P = c1 - 2 * DIST * cmath.exp(1j * math.pi / 3)              # a ring centre of the reference lattice
P1 = rot(c1, OMEGA, P)
P2 = rot(c2, -OMEGA, P1)
b_vec = (c2 - c1) * (1 - cmath.exp(-1j * OMEGA))
assert abs(P2 - (P + b_vec)) < 1e-12
assert abs(abs(b_vec) - 2 * math.sin(OMEGA / 2) * abs(c2 - c1)) < 1e-12
assert abs(abs(b_vec) - abs(c2 - c1)) < 1e-12               # 60°: |b| = |c2 - c1|


def scr_r(z):
    w = C1 + K_PX * z
    return (w.real, -w.imag)


def arc(c, z0, om, n=60):
    return [scr_r(rot(c, om * k / n, z0)) for k in range(n + 1)]


LA = {
    'en': dict(title='VOLTERRA: CUT, MOVE BY (R, b), GLUE',
               sub=('edge dislocation: the circuit misses by b', '5–7 pair: two turns make a shift'),
               core='extra half-plane',
               rot=('+60° about c₁', '−60° about c₂'),
               pp=('P', 'P′', 'P″ = P + b'),
               f1='b = (c₂ − c₁)(1 − e^{−iΩ}), Ω = 60°',
               f2='|b| = 2 sin 30° · |c₂ − c₁| = 2.45 Å ≈ a'),
    'sr': dict(title='ВОЛТЕРА: ПРЕСЕЦИ, ПОМЕРИ ЗА (R, b), ЗАЛЕПИ',
               sub=('ивична дислокација: циклус промаши за b', 'пар 5–7: два обртања дају помак'),
               core='уметнута полураван',
               rot=('+60° око c₁', '−60° око c₂'),
               pp=('P', 'P′', 'P″ = P + b'),
               f1='b = (c₂ − c₁)(1 − e^{−iΩ}), Ω = 60°',
               f2='|b| = 2 sin 30° · |c₂ − c₁| = 2,45 Å ≈ a'),
}

for lang, T in LA.items():
    s = [HEAD, text(22, 30, T['title'], GREY, 12, weight='bold')]
    s.append(line((270, 44), (270, 304), 'rgba(148,163,184,0.22)', 1.2))
    s.append(text(141, 52, T['sub'][0], BLUE, 11, 'middle', 'bold'))
    s.append(text(405, 52, T['sub'][1], PINK, 11, 'middle', 'bold'))
    # ---- left: lattice, bonds, circuit, gap
    for ka, kb in bonds:
        s.append(line(scr_l(atoms[ka]), scr_l(atoms[kb]), 'rgba(148,163,184,0.45)', 1.0))
    for k, p in atoms.items():
        s.append(dot(scr_l(p), WHITE, 2.6))
    s.append(poly([scr_l(atoms[k]) for k in path], GOLD, 2.0))
    s.append(dot(scr_l(atoms[start]), GOLD, 4.2, hollow=True))
    s.append(dot(scr_l(atoms[cur]), GOLD, 4.2))
    s += arrow(scr_l(atoms[cur]), scr_l(atoms[start]), PINK, 2.2, 7.5)
    mid = scr_l(((atoms[cur][0] + atoms[start][0]) / 2, atoms[start][1]))
    s.append(text(mid[0], mid[1] - 9, 'b', PINK, 13, 'middle', 'bold', 'italic'))
    # the core symbol ⊥: the vertical bar points into the extra half-plane (y > 0)
    core = (CXL, CYL)
    s.append(line((core[0] - 7, core[1] + 3), (core[0] + 7, core[1] + 3), PINK, 2.4))
    s.append(line((core[0], core[1] + 3), (core[0], core[1] - 10), PINK, 2.4))
    s.append(text(141, 290, T['core'] + ' ⊥', GREY, 10.5, 'middle'))
    # ---- right: lattice of ring centres, pentagon, heptagon, two rotations
    a1, a2 = complex(DIST, 0), DIST * cmath.exp(1j * math.pi / 3)
    for m in range(-4, 5):
        for n in range(-4, 4):
            z = m * a1 + n * a2
            x, y = scr_r(z)
            if 292 < x < 512 and 64 < y < 246 and min(abs(z - c1), abs(z - c2)) > 1e-9:
                s.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="1.8" fill="{DIM}"/>')
    pent = [scr_r(c1 + R5 * cmath.exp(1j * math.radians(36 + 72 * k))) for k in range(5)]
    hept = [scr_r(c2 + R7 * cmath.exp(1j * (math.pi + math.pi / 7 + 2 * math.pi * k / 7))) for k in range(7)]
    s.append(polygon(pent, BLUE, 'rgba(56,189,248,0.10)', 1.8))
    s.append(polygon(hept, PINK, 'rgba(244,114,182,0.10)', 1.8))
    for z, lab, cname, col in ((c1, '5', 'c₁', BLUE), (c2, '7', 'c₂', PINK)):
        x, y = scr_r(z)
        s.append(text(x, y - 5, lab, col, 13, 'middle', 'bold'))
        s.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="2.2" fill="{col}"/>')
        s.append(text(x, y + 14, cname, col, 10.5, 'middle'))
    # rotation arcs
    arc1 = arc(c1, P, OMEGA)
    arc2 = arc(c2, P1, -OMEGA)
    s.append(poly(arc1[1:-3], BLUE, 1.6, '4 3'))
    s.append(head(arc1[-2], (arc1[-2][0] - arc1[-5][0], arc1[-2][1] - arc1[-5][1]), BLUE, 6.5))
    s.append(poly(arc2[1:-3], PINK, 1.6, '4 3'))
    s.append(head(arc2[-2], (arc2[-2][0] - arc2[-5][0], arc2[-2][1] - arc2[-5][1]), PINK, 6.5))
    s += arrow(scr_r(P), scr_r(P2), GOLD, 2.4, 8.0)
    for z, lab, dx, dy, anc in ((P, T['pp'][0], -8, 4, 'end'), (P1, T['pp'][1], 8, 4, None),
                                (P2, T['pp'][2], -9, -4, 'end')):
        x, y = scr_r(z)
        s.append(dot((x, y), GOLD, 3.6))
        s.append(text(x + dx, y + dy, lab, GOLD, 11, anc, style='italic'))
    m1 = arc1[len(arc1) // 2]
    s.append(text(m1[0] - 4, m1[1] + 15, T['rot'][0], BLUE, 10.5, 'middle'))
    m2 = arc2[len(arc2) // 2]
    s.append(text(m2[0] + 34, m2[1] - 26, T['rot'][1], PINK, 10.5, 'middle'))
    s.append(text(405, 272, T['f1'], WHITE, 10.5, 'middle'))
    s.append(text(405, 290, T['f2'], GOLD, 10.5, 'middle'))
    s.append('</svg>')
    (out / f'torsion_defects_strong_sources_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

# ====================================================================== torsion_defects_strong_sources_b
DELTA = math.radians(50.0)                    # deficit angle as drawn (exaggerated)
AX, AY = 140.0, 166.0                         # the string (apex)
RD = 88.0                                     # radius of the drawn disc
L_SRC, D_OBS = 62.0, 74.0                     # string-source and observer-string distances (px)


def cone_pt(r, ang):
    return (AX + r * math.cos(ang), AY - r * math.sin(ang))


sep = 2 * math.atan(L_SRC * math.sin(DELTA / 2) / (D_OBS + L_SRC * math.cos(DELTA / 2)))
assert abs(math.degrees(sep) - math.degrees(DELTA) * L_SRC / (L_SRC + D_OBS)) < 0.6

# Wilson loop rectangle
WX0, WX1, WY0, WY1 = 318.0, 418.0, 78.0, 196.0

LB = {
    'en': dict(title='A CONE IN SPACETIME, A TUBE OF COLOUR FLUX',
               sub=('cosmic string: a cone with deficit δ', 'Wilson loop: the area law'),
               obs='observer', src='source, seen twice', glue=('edges', 'glued'),
               delta='δ = 8πGμ/c^{2}', exag='drawn 50°; for Gμ/c^{2} = 10^{−6}: 5″',
               time=('time', 'T'), dist='distance r', loop='C',
               w='⟨W(C)⟩ ∼ e^{−σrT}', v='V(r) = σr', tube='flux tube',
               sigma='σ ≈ 0.9 GeV/fm', newton='≈ 1.4·10^{5} N'),
    'sr': dict(title='КОНУС У ПРОСТОР-ВРЕМЕНУ, ЦЕВ ФЛУКСА БОЈЕ',
               sub=('космичка струна: конус са дефицитом δ', 'Вилсонова петља: закон површине'),
               obs='посматрач', src='извор, виђен двапут', glue=('ивице', 'слепљене'),
               delta='δ = 8πGμ/c^{2}', exag='нацртано 50°; за Gμ/c^{2} = 10^{−6}: 5″',
               time=('време', 'T'), dist='растојање r', loop='C',
               w='⟨W(C)⟩ ∼ e^{−σrT}', v='V(r) = σr', tube='цев флукса',
               sigma='σ ≈ 0,9 GeV/fm', newton='≈ 1,4·10^{5} N'),
}

for lang, T in LB.items():
    s = [HEAD, text(22, 30, T['title'], GREY, 12, weight='bold')]
    s.append(line((270, 44), (270, 304), 'rgba(148,163,184,0.22)', 1.2))
    s.append(text(141, 52, T['sub'][0], BLUE, 11, 'middle', 'bold'))
    s.append(text(405, 52, T['sub'][1], PURPLE, 11, 'middle', 'bold'))
    # ---- left: the unrolled cone
    rim = [cone_pt(RD, DELTA / 2 + (2 * math.pi - DELTA) * k / 160) for k in range(161)]
    s.append(poly([(AX, AY)] + rim + [(AX, AY)], 'rgba(56,189,248,0.55)', 1.4, fill='rgba(56,189,248,0.07)'))
    e1, e2 = cone_pt(RD, DELTA / 2), cone_pt(RD, -DELTA / 2)
    s.append(line((AX, AY), e1, BLUE, 2.0))
    s.append(line((AX, AY), e2, BLUE, 2.0))
    for ang in (DELTA / 2, -DELTA / 2):          # the same double tick on both edges: they are glued
        for rr in (40.0, 46.0):
            p = cone_pt(rr, ang)
            nx, ny = math.sin(ang), math.cos(ang)
            s.append(line((p[0] - 5 * nx, p[1] - 5 * ny), (p[0] + 5 * nx, p[1] + 5 * ny), WHITE, 1.4))
    # deficit angle mark
    am = [cone_pt(26, -DELTA / 2 + DELTA * k / 30) for k in range(31)]
    s.append(poly(am, GOLD, 1.4))
    s.append(text(AX + 32, AY + 4, 'δ', GOLD, 12, weight='bold'))
    # source, observer, rays
    S1, S2 = cone_pt(L_SRC, DELTA / 2), cone_pt(L_SRC, -DELTA / 2)
    O = (AX - D_OBS, AY)
    for Sx in (S1, S2):
        s += arrow(O, (Sx[0] - 5 * (Sx[0] - O[0]) / math.dist(O, Sx), Sx[1] - 5 * (Sx[1] - O[1]) / math.dist(O, Sx)),
                   GOLD, 1.5, 6.5)
    s.append(dot(S1, PINK, 4.2))
    s.append(dot(S2, PINK, 4.2))
    s.append(dot(O, WHITE, 4.2))
    s.append(dot((AX, AY), PURPLE, 4.6))
    s.append(text(O[0] - 2, O[1] + 26, T['obs'], WHITE, 10.5))
    s.append(text(S1[0] - 6, S1[1] - 11, T['src'], PINK, 10.5, 'end'))
    gx = (e1[0] + 256) / 2                       # the two words in the removed wedge, clear of the divider
    s.append(text(gx, AY - 3, T['glue'][0], WHITE, 10, 'middle'))
    s.append(text(gx, AY + 10, T['glue'][1], WHITE, 10, 'middle'))
    s.append(text(141, 278, T['delta'], GOLD, 11.5, 'middle', 'bold'))
    s.append(text(141, 295, T['exag'], GREY, 10, 'middle'))
    # ---- right: Wilson loop in the (r, t) plane
    s.append(f'  <rect x="{WX0}" y="{WY0}" width="{WX1 - WX0}" height="{WY1 - WY0}" fill="rgba(168,85,247,0.14)" stroke="none"/>')
    for k in range(1, 10):
        y = WY0 + (WY1 - WY0) * k / 10
        s.append(line((WX0 + 3, y), (WX1 - 3, y), 'rgba(168,85,247,0.55)', 1.0))
    s += arrow((WX0, WY1), (WX0, WY0 + (WY1 - WY0) / 2), BLUE, 2.2, 7.5)
    s.append(line((WX0, WY0 + (WY1 - WY0) / 2), (WX0, WY0), BLUE, 2.2))
    s += arrow((WX1, WY0), (WX1, WY0 + (WY1 - WY0) / 2), PINK, 2.2, 7.5)
    s.append(line((WX1, WY0 + (WY1 - WY0) / 2), (WX1, WY1), PINK, 2.2))
    s.append(line((WX0, WY0), (WX1, WY0), WHITE, 1.6))
    s.append(line((WX0, WY1), (WX1, WY1), WHITE, 1.6))
    s.append(text(WX0 - 7, WY0 + 12, 'q', BLUE, 12, 'end', 'bold', 'italic'))
    s.append(text(WX1 + 7, WY0 + 12, 'q̄', PINK, 12, None, 'bold', 'italic'))
    tx = (270 + WX0) / 2                         # two short lines, centred between the divider and the loop
    s.append(text(tx, (WY0 + WY1) / 2 + 12, T['time'][0], GREY, 10, 'middle'))
    s.append(text(tx, (WY0 + WY1) / 2 + 25, T['time'][1], GREY, 10, 'middle'))
    s.append(text((WX0 + WX1) / 2, WY1 + 15, T['dist'], GREY, 10, 'middle'))
    s.append(text(WX1 - 6, WY1 - 6, T['loop'], WHITE, 11, 'end', 'bold', 'italic'))
    s.append(text(WX1 + 10, 142, T['w'], WHITE, 11))
    s.append(text(WX1 + 10, 166, T['v'], GOLD, 11.5, weight='bold'))
    # flux tube between a quark and an antiquark at one instant
    qy = 244.0
    for k, h in enumerate((-7.0, -3.5, 0.0, 3.5, 7.0)):
        pts = []
        for t in range(41):
            u = t / 40
            x = WX0 + (WX1 - WX0) * u
            y = qy + h * math.sin(math.pi * u) ** 0.35
            pts.append((x, y))
        s.append(poly(pts, PURPLE, 1.2, opacity=0.85))
    s.append(dot((WX0, qy), BLUE, 5.0))
    s.append(dot((WX1, qy), PINK, 5.0))
    s.append(text(WX0 - 9, qy + 4, 'q', BLUE, 12, 'end', 'bold', 'italic'))
    s.append(text(WX1 + 9, qy + 4, 'q̄', PINK, 12, None, 'bold', 'italic'))
    s.append(text((WX0 + WX1) / 2, qy - 14, T['tube'], PURPLE, 10.5, 'middle'))
    s.append(text(405, 278, T['sigma'], WHITE, 10.5, 'middle'))
    s.append(text(405, 295, T['newton'], GOLD, 10.5, 'middle'))
    s.append('</svg>')
    (out / f'torsion_defects_strong_sources_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

print('wrote torsion_defects_strong_sources_a/b (en, sr) to', out, '| circuit gap', tuple(round(g, 3) for g in gap),
      '| |b| =', round(abs(b_vec), 4), 'Å | image separation', round(math.degrees(sep), 2), '°')
