"""SVGs for lesson `discrete_geometry` (discrete differential geometry).

discrete_geometry_a_{en,sr}.svg : four unfolded vertex stars (cube corner, icosahedron, flat, saddle) with their angle defects.
discrete_geometry_b_{en,sr}.svg : the cotan weight of an edge: the two opposite angles, their numerical values,
                     and the circumcircle that decides the Delaunay condition.
All coordinates are computed here; only the text between <text> tags differs between the languages.
Usage: python3 make_fig.py <output folder>
"""
import math, pathlib, sys

out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
F = "font-family=\"'Inter', sans-serif\""
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')


def f1(x):
    return f'{x:.1f}'.rstrip('0').rstrip('.')


def pt(cx, cy, r, deg):
    """Point at distance r and angle deg (counter-clockwise from +x, y axis pointing up on screen)."""
    a = math.radians(deg)
    return cx + r * math.cos(a), cy - r * math.sin(a)


def poly(points):
    return ' '.join(f'{f1(x)},{f1(y)}' for x, y in points)


def arc(cx, cy, r, a0, a1):
    """SVG path of a circular arc from angle a0 to a1 (degrees, counter-clockwise, a1 > a0)."""
    x0, y0 = pt(cx, cy, r, a0)
    x1, y1 = pt(cx, cy, r, a1)
    large = 1 if (a1 - a0) % 360 > 180 else 0
    return f'M {f1(x0)} {f1(y0)} A {r} {r} 0 {large} 0 {f1(x1)} {f1(y1)}'


# ---------------------------------------------------------------- figure A: vertex stars
LA = {
    'en': dict(title='UNFOLDED VERTEX STARS', formula='δ(v) = 2π − Σ θ',
               heads=['cube corner', 'icosahedron', 'flat plane', 'saddle'],
               caption='gap ⇒ δ &gt; 0   ·   exact fit ⇒ δ = 0   ·   overlap ⇒ δ &lt; 0'),
    'sr': dict(title='РАЗВИЈЕНЕ ЗВЕЗДЕ ТЕМЕНА', formula='δ(v) = 2π − Σ θ',
               heads=['теме коцке', 'икосаедар', 'раван', 'седло'],
               caption='процеп ⇒ δ &gt; 0   ·   тачно уклапање ⇒ δ = 0   ·   преклоп ⇒ δ &lt; 0'),
}
CY = 150            # centre height of the stars
RT = 50             # side of the equilateral triangles (px)
SQ = 40             # side of the squares (px)
CXS = [82, 210, 335, 460]
FILL = 'rgba(56,189,248,0.16)'
EDGE = '#38bdf8'
# (face polygon angle, number of faces, first sector start angle, defect label, colour, sum label)
PANELS = [
    (90, 3, 135, 'δ = π/2', '#fbbf24', '3 × 90° = 270°'),
    (60, 5, 120, 'δ = π/3', '#fbbf24', '5 × 60° = 300°'),
    (60, 6, 0, 'δ = 0', '#e2e8f0', '6 × 60° = 360°'),
    (60, 7, 60, 'δ = −π/3', '#f472b6', '7 × 60° = 420°'),
]


def face(cx, cy, corner, start):
    """Polygon of one face with its corner at the centre, occupying the sector [start, start + corner]."""
    if corner == 90:   # square
        return [(cx, cy), pt(cx, cy, SQ, start), pt(cx, cy, SQ * math.sqrt(2), start + 45), pt(cx, cy, SQ, start + 90)]
    return [(cx, cy), pt(cx, cy, RT, start), pt(cx, cy, RT, start + 60)]


for lang, T in LA.items():
    s = [SVG_OPEN]
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    s.append(f'  <text x="516" y="30" fill="#e2e8f0" {F} font-size="12" text-anchor="end">{T["formula"]}</text>')
    for p, (corner, n, start, dlabel, dcol, slabel) in enumerate(PANELS):
        cx = CXS[p]
        s.append(f'  <text x="{cx}" y="76" fill="#94a3b8" {F} font-size="11.5" text-anchor="middle">{T["heads"][p]}</text>')
        for k in range(n):
            a = start + corner * k
            pts = face(cx, CY, corner, a)
            if n == 7 and k == 6:    # the seventh triangle lands on top of the first one: the overlap
                s.append(f'  <polygon points="{poly(pts)}" fill="rgba(244,114,182,0.45)" stroke="#f472b6" '
                         f'stroke-width="1.6" stroke-dasharray="4 3"/>')
            else:
                s.append(f'  <polygon points="{poly(pts)}" fill="{FILL}" stroke="{EDGE}" stroke-width="1.4"/>')
        total = corner * n
        if total < 360:            # gap: from the end of the last face round to the first edge
            g0, g1 = start + total, start + 360
            s.append(f'  <path d="{arc(cx, CY, 20, g0, g1)}" fill="none" stroke="#fbbf24" stroke-width="2" stroke-dasharray="3 3"/>')
            lx, ly = pt(cx, CY, 33, (g0 + g1) / 2)
            s.append(f'  <text x="{f1(lx)}" y="{f1(ly + 4)}" fill="#fbbf24" {F} font-size="11" font-weight="bold" '
                     f'text-anchor="middle">{360 - total}°</text>')
        elif total > 360:          # overlap: the sector covered twice
            o0, o1 = start, start + (total - 360)
            s.append(f'  <path d="{arc(cx, CY, 20, o0, o1)}" fill="none" stroke="#fdf2f8" stroke-width="2"/>')
            lx, ly = pt(cx, CY, 33, (o0 + o1) / 2)
            s.append(f'  <text x="{f1(lx)}" y="{f1(ly + 4)}" fill="#fdf2f8" {F} font-size="11" font-weight="bold" '
                     f'text-anchor="middle">{total - 360}°</text>')
        s.append(f'  <circle cx="{cx}" cy="{CY}" r="3" fill="#e2e8f0"/>')
        s.append(f'  <text x="{cx}" y="238" fill="#e2e8f0" {F} font-size="11" text-anchor="middle">{slabel}</text>')
        s.append(f'  <text x="{cx}" y="260" fill="{dcol}" {F} font-size="13.5" font-weight="bold" text-anchor="middle">{dlabel}</text>')
    s.append(f'  <text x="270" y="298" fill="#94a3b8" {F} font-size="11.5" text-anchor="middle">{T["caption"]}</text>')
    s.append('</svg>')
    (out / f'discrete_geometry_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

# ---------------------------------------------------------------- figure B: cotan weight of an edge
S, OX, OY = 85, 160, 165                     # px per unit, position of the midpoint of the edge ij
U = {'i': (-1.0, 0.0), 'j': (1.0, 0.0), 'k': (0.3, 1.2), 'l': (-0.25, -1.3)}
P = {n: (OX + S * x, OY - S * y) for n, (x, y) in U.items()}


def angle_at(a, b, c):
    ux, uy = U[b][0] - U[a][0], U[b][1] - U[a][1]
    vx, vy = U[c][0] - U[a][0], U[c][1] - U[a][1]
    return math.degrees(math.acos((ux * vx + uy * vy) / math.hypot(ux, uy) / math.hypot(vx, vy)))


def heading(a, b):
    return math.degrees(math.atan2(U[b][1] - U[a][1], U[b][0] - U[a][0]))


alpha, beta = angle_at('k', 'i', 'j'), angle_at('l', 'i', 'j')
ca, cb = 1 / math.tan(math.radians(alpha)), 1 / math.tan(math.radians(beta))
w = ca + cb
# circumcircle of the triangle ijk: centre on the perpendicular bisector x = 0 of the edge ij
c = (U['k'][0] ** 2 + U['k'][1] ** 2 - 1) / (2 * U['k'][1])
rc = math.hypot(1, c)
dl = math.hypot(U['l'][0], U['l'][1] - c)
assert alpha + beta < 180 and dl > rc     # l outside the circle <=> Delaunay edge <=> w > 0
print(f'alpha={alpha:.2f} beta={beta:.2f} cot={ca:.4f}+{cb:.4f}={w:.4f} circumradius={rc:.4f} |l-centre|={dl:.4f}')


def num(x, lang, d=2):
    t = f'{x:.{d}f}'
    return t.replace('.', ',') if lang == 'sr' else t


LB = {
    'en': dict(title='THE COTAN WEIGHT OF AN EDGE', opp='α, β: the angles opposite the edge',
               here='here', delaunay='⇔ l lies outside the circle', name='(a Delaunay edge)',
               lap='(Δf)(i) = ½ Σ w · (f(j) − f(i))', over='sum over the neighbours j of i'),
    'sr': dict(title='КОТАНГЕНСНА ТЕЖИНА ИВИЦЕ', opp='α, β: углови наспрам ивице',
               here='овде', delaunay='⇔ l је изван кружнице', name='(Делонеова ивица)',
               lap='(Δf)(i) = ½ Σ w · (f(j) − f(i))', over='збир по суседима j темена i'),
}
for lang, T in LB.items():
    s = [SVG_OPEN]
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    # circumcircle of ijk (dashed)
    s.append(f'  <circle cx="{f1(OX)}" cy="{f1(OY - S * c)}" r="{f1(S * rc)}" fill="none" stroke="rgba(148,163,184,0.55)" '
             f'stroke-width="1.2" stroke-dasharray="5 4"/>')
    s.append(f'  <polygon points="{poly([P["i"], P["j"], P["k"]])}" fill="rgba(56,189,248,0.12)" stroke="#38bdf8" stroke-width="1.6"/>')
    s.append(f'  <polygon points="{poly([P["j"], P["i"], P["l"]])}" fill="rgba(168,85,247,0.12)" stroke="#a855f7" stroke-width="1.6"/>')
    s.append(f'  <line x1="{f1(P["i"][0])}" y1="{f1(P["i"][1])}" x2="{f1(P["j"][0])}" y2="{f1(P["j"][1])}" stroke="#fbbf24" stroke-width="3.2"/>')
    # angle arcs at k (alpha) and l (beta), drawn between the directions towards i and j
    for v, col in (('k', '#f472b6'), ('l', '#c084fc')):
        h1, h2 = sorted((heading(v, 'i'), heading(v, 'j')))
        if h2 - h1 > 180:
            h1, h2 = h2, h1 + 360
        s.append(f'  <path d="{arc(P[v][0], P[v][1], 24, h1, h2)}" fill="none" stroke="{col}" stroke-width="2"/>')
        mx, my = pt(P[v][0], P[v][1], 38, (h1 + h2) / 2)
        s.append(f'  <text x="{f1(mx)}" y="{f1(my + 5)}" fill="{col}" {F} font-size="14" font-weight="bold" '
                 f'text-anchor="middle">{"α" if v == "k" else "β"}</text>')
    for v in 'ijkl':
        s.append(f'  <circle cx="{f1(P[v][0])}" cy="{f1(P[v][1])}" r="3.5" fill="#e2e8f0"/>')
    s.append(f'  <text x="{f1(P["i"][0] - 10)}" y="{f1(P["i"][1] + 5)}" fill="#e2e8f0" {F} font-size="14" font-style="italic" text-anchor="end">i</text>')
    s.append(f'  <text x="{f1(P["j"][0] + 10)}" y="{f1(P["j"][1] + 5)}" fill="#e2e8f0" {F} font-size="14" font-style="italic">j</text>')
    s.append(f'  <text x="{f1(P["k"][0] + 8)}" y="{f1(P["k"][1] - 8)}" fill="#e2e8f0" {F} font-size="14" font-style="italic">k</text>')
    s.append(f'  <text x="{f1(P["l"][0] + 10)}" y="{f1(P["l"][1] + 12)}" fill="#e2e8f0" {F} font-size="14" font-style="italic">l</text>')
    # right-hand panel: the formula and the numbers of this example
    X = 316
    s.append(f'  <text x="{X}" y="74" fill="#fbbf24" {F} font-size="15" font-weight="bold">w = cot α + cot β</text>')
    s.append(f'  <text x="{X}" y="97" fill="#e2e8f0" {F} font-size="11.5">{T["opp"]}</text>')
    s.append(f'  <text x="{X}" y="131" fill="#94a3b8" {F} font-size="11.5">{T["here"]}: α ≈ {alpha:.0f}°, β ≈ {beta:.0f}°</text>')
    s.append(f'  <text x="{X}" y="152" fill="#e2e8f0" {F} font-size="11.5">w ≈ {num(ca, lang)} + {num(cb, lang)} = {num(w, lang)}</text>')
    s.append(f'  <text x="{X}" y="186" fill="#e2e8f0" {F} font-size="11.5">w &gt; 0 ⇔ α + β &lt; π</text>')
    s.append(f'  <text x="{X}" y="207" fill="#94a3b8" {F} font-size="11.5">{T["delaunay"]}</text>')
    s.append(f'  <text x="{X}" y="226" fill="#94a3b8" {F} font-size="11.5">{T["name"]}</text>')
    s.append(f'  <rect x="{X - 8}" y="246" width="214" height="54" rx="10" fill="rgba(251,191,36,0.08)" stroke="rgba(251,191,36,0.45)"/>')
    s.append(f'  <text x="{X + 99}" y="268" fill="#e2e8f0" {F} font-size="12" text-anchor="middle">{T["lap"]}</text>')
    s.append(f'  <text x="{X + 99}" y="288" fill="#94a3b8" {F} font-size="10.5" text-anchor="middle">{T["over"]}</text>')
    s.append('</svg>')
    (out / f'discrete_geometry_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print('ok')
