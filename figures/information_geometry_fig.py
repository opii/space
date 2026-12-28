"""SVGs for lesson `information_geometry` (information geometry).

information_geometry_a: the (mu, sigma) upper half-plane of Gaussians N(mu, sigma^2) with the Fisher metric
        ds^2 = (dmu^2 + 2 dsigma^2) / sigma^2  (hyperbolic, K = -1/2).
        Geodesics: vertical lines and half-ellipses (mu - m)^2 / (2 R^2) + sigma^2 / R^2 = 1.
        Marked: N(0,1), N(0,4) (same mean, distance sqrt2 ln 2), N(-2,1) and the midpoint N(-1, 3/2)
        of the geodesic from N(-2,1) to N(0,1) (length sqrt2 arccosh 2 = 1.862 < 2 = path at sigma = 1).
information_geometry_b: the simplex of distributions on three outcomes and its image z_i = 2 sqrt(p_i) on the sphere
        of radius 2 (Fisher metric = round metric, K = 1/4); Fisher geodesic between P and Q.
All coordinates are computed here; run:  python3 make_fig.py <out_dir>
"""
import math, pathlib, sys

out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
F = "font-family=\"'Inter', sans-serif\""
HEAD = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
        'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
        'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')


def path(pts, close=False):
    s = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in pts)
    return s + (' Z' if close else '')


def text(x, y, s, fill='#e2e8f0', size=11, anchor=None, weight=None):
    a = f' text-anchor="{anchor}"' if anchor else ''
    w = f' font-weight="{weight}"' if weight else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{fill}" {F} font-size="{size}"{w}{a}>{s}</text>'


# ====================================================================== information_geometry_a: Gaussian half-plane
S, X0, Y0 = 74, 330, 288                  # px per unit (same for mu and sigma), x of mu = 0, y of sigma = 0
px = lambda m: X0 + S * m
py = lambda s: Y0 - S * s
MU_MIN, MU_MAX, SG_MAX = -4.0, 2.55, 2.75


def half_ellipse(m, R, n=160, t0=0.0, t1=math.pi):
    """Fisher geodesic: mu = m + sqrt2 R cos t, sigma = R sin t."""
    pts = []
    for k in range(n + 1):
        t = t0 + (t1 - t0) * k / n
        pts.append((px(m + math.sqrt(2) * R * math.cos(t)), py(R * math.sin(t))))
    return pts


def bell(cx, base, sigma, color, unit=7.0, half=36, h=24):
    """Glyph of N(., sigma^2): same horizontal scale (unit px per data unit) and same area for all glyphs."""
    pts = []
    for k in range(73):
        x = -half + 2 * half * k / 72
        u = x / unit
        pts.append((cx + x, base - h / sigma * math.exp(-u * u / (2 * sigma * sigma))))
    fill = pts + [(cx + half, base), (cx - half, base)]
    return [f'  <path d="{path(fill, True)}" fill="rgba(244,114,182,0.16)"/>',
            f'  <path d="{path(pts)}" fill="none" stroke="{color}" stroke-width="1.8"/>',
            f'  <line x1="{cx - half}" y1="{base}" x2="{cx + half}" y2="{base}" stroke="#94a3b8" stroke-width="1"/>']


LA = {
    'en': dict(title='GAUSSIANS N(μ, σ²) AS POINTS (μ, σ)', metric='Fisher metric: ds² = (dμ² + 2 dσ²) / σ²',
               cap='hyperbolic plane, K = −1/2', geo='geodesic: 1.86', flat='path at σ = 1: 2.00',
               vert='√2 ln 2 ≈ 0.98'),
    'sr': dict(title='ГАУСОВЕ РАСПОДЕЛЕ N(μ, σ²) КАО ТАЧКЕ (μ, σ)', metric='Фишерова метрика: ds² = (dμ² + 2 dσ²) / σ²',
               cap='хиперболичка раван, K = −1/2', geo='геодезијска: 1,86', flat='пут на σ = 1: 2,00',
               vert='√2 ln 2 ≈ 0,98'),
}

R_AB = math.sqrt(1.5)                     # geodesic through (-2, 1) and (0, 1): centre -1, R^2 = 3/2
A, B, D, M = (-2, 1), (0, 1), (0, 2), (-1, R_AB)

for lang, T in LA.items():
    s = [HEAD]
    s.append(text(24, 32, T['title'], '#94a3b8', 12, weight='bold'))
    s.append(text(24, 51, T['metric'], '#e2e8f0', 11.5))
    s.append(text(516, 32, T['cap'], '#a855f7', 12.5, 'end', 'bold'))
    # axes
    s.append(f'  <line x1="{px(MU_MIN) - 6:.1f}" y1="{Y0}" x2="{px(MU_MAX) + 4:.1f}" y2="{Y0}" stroke="#64748b" stroke-width="1.2"/>')
    s.append(f'  <line x1="{px(MU_MIN):.1f}" y1="{Y0 + 4}" x2="{px(MU_MIN):.1f}" y2="{py(SG_MAX):.1f}" stroke="#64748b" stroke-width="1.2"/>')
    s.append(text(px(MU_MAX) + 8, Y0 + 4, 'μ', '#94a3b8', 13))
    s.append(text(px(MU_MIN) - 4, py(SG_MAX) - 6, 'σ', '#94a3b8', 13))
    for m in range(-3, 3):
        s.append(f'  <line x1="{px(m):.1f}" y1="{Y0}" x2="{px(m):.1f}" y2="{Y0 + 4}" stroke="#64748b" stroke-width="1"/>')
        s.append(text(px(m), Y0 + 15, str(m).replace('-', '−'), '#64748b', 10, 'middle'))
    for sg in (1, 2):
        s.append(f'  <line x1="{px(MU_MIN) - 4:.1f}" y1="{py(sg):.1f}" x2="{px(MU_MIN):.1f}" y2="{py(sg):.1f}" stroke="#64748b" stroke-width="1"/>')
        s.append(text(px(MU_MIN) - 8, py(sg) + 4, str(sg), '#64748b', 10, 'end'))
    # faint background geodesics (half-ellipses and one vertical line)
    for m, R in ((-3.0, 0.45), (-1.0, 0.55), (1.45, 0.5)):
        pts = [p for p in half_ellipse(m, R) if px(MU_MIN) + 1 <= p[0] <= px(MU_MAX)]
        s.append(f'  <path d="{path(pts)}" fill="none" stroke="#a855f7" stroke-opacity="0.45" stroke-width="1.3"/>')
    # highlighted geodesic from A to B (half-ellipse, centre -1) and the longer path at sigma = 1
    full = half_ellipse(-1.0, R_AB)
    s.append(f'  <path d="{path(full)}" fill="none" stroke="#38bdf8" stroke-opacity="0.35" stroke-width="1.3"/>')
    t0 = math.asin(1 / R_AB)
    s.append(f'  <path d="{path(half_ellipse(-1.0, R_AB, 120, t0, math.pi - t0))}" fill="none" stroke="#38bdf8" stroke-width="2.6"/>')
    s.append(f'  <line x1="{px(A[0]):.1f}" y1="{py(1):.1f}" x2="{px(B[0]):.1f}" y2="{py(1):.1f}" stroke="#94a3b8" stroke-width="1.4" stroke-dasharray="5 4"/>')
    # vertical geodesic mu = 0: whole line faint, segment from sigma = 1 to sigma = 2 bright
    s.append(f'  <line x1="{px(0):.1f}" y1="{Y0}" x2="{px(0):.1f}" y2="{py(SG_MAX):.1f}" stroke="#fbbf24" stroke-opacity="0.35" stroke-width="1.3"/>')
    s.append(f'  <line x1="{px(0):.1f}" y1="{py(1):.1f}" x2="{px(0):.1f}" y2="{py(2):.1f}" stroke="#fbbf24" stroke-width="2.6"/>')
    # labels of the two geodesics and of the flat path
    s.append(text(px(-1.0), py(R_AB) - 9, T['geo'], '#38bdf8', 11, 'middle', 'bold'))
    s.append(text(px(-1.0), py(1) + 17, T['flat'], '#94a3b8', 10.5, 'middle'))
    s.append(text(px(0) + 8, py(1.5) + 4, T['vert'], '#fbbf24', 11, None, 'bold'))
    # bell glyphs next to the points (same scale: narrow = tall, wide = low)
    glyphs = [  # point, glyph centre x, glyph baseline y, label, label position
        (A, px(-2) - 58, py(1) + 2, 'N(−2, 1)', 'below'),
        (B, px(0) + 76, py(1) + 2, 'N(0, 1)', 'below'),
        (D, px(0) + 76, py(2) + 2, 'N(0, 4)', 'below'),
        (M, px(-1), py(R_AB) - 34, 'N(−1, 3/2)', 'above'),
    ]
    for (m, sg), gx, gy, lab, where in glyphs:
        s += bell(gx, gy, sg, '#f472b6')
        if where == 'below':
            s.append(text(gx, gy + 14, lab, '#f9a8d4', 10.5, 'middle'))
        else:
            s.append(text(gx, gy - 24 / sg - 6, lab, '#f9a8d4', 10.5, 'middle'))
    for (m, sg) in (A, B, D, M):
        s.append(f'  <circle cx="{px(m):.1f}" cy="{py(sg):.1f}" r="4.5" fill="#f472b6" stroke="#050811" stroke-width="1.2"/>')
    s.append('</svg>')
    (out / f'information_geometry_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


# ====================================================================== information_geometry_b: simplex -> sphere
def norm(v):
    n = math.sqrt(sum(c * c for c in v))
    return [c / n for c in v]


def cross(a, b):
    return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


VIEW = norm([1.0, 1.0, 1.0])               # orthographic view along (1, 1, 1): the octant faces the viewer
RIGHT = norm(cross([0, 0, 1], VIEW))
UP = cross(VIEW, RIGHT)
SC, SX, SY = 46, 400, 184                  # px per unit of the sphere of radius 2, centre of the sphere on screen


def sph(y):                                # y = (sqrt p1, sqrt p2, sqrt p3) on the unit sphere -> z = 2y -> screen
    z = [2 * c for c in y]
    return (SX + SC * dot(z, RIGHT), SY - SC * dot(z, UP))


TX, TY, TS = 128, 232, 190                 # flat simplex: bottom-left corner x, bottom y, side length
V1, V2, V3 = (TX - TS / 2, TY), (TX + TS / 2, TY), (TX, TY - TS * math.sqrt(3) / 2)


def tri(p):
    return (p[0] * V1[0] + p[1] * V2[0] + p[2] * V3[0], p[0] * V1[1] + p[1] * V2[1] + p[2] * V3[1])


def slerp(P, Q, n=80):
    """Fisher geodesic between P and Q: great-circle arc between sqrt(P) and sqrt(Q)."""
    a, b = [math.sqrt(c) for c in P], [math.sqrt(c) for c in Q]
    om = math.acos(min(1.0, dot(a, b)))
    res = []
    for k in range(n + 1):
        t = k / n
        w1, w2 = math.sin((1 - t) * om) / math.sin(om), math.sin(t * om) / math.sin(om)
        res.append([w1 * x + w2 * y for x, y in zip(a, b)])
    return res, 2 * om


P, Q, U = (0.75, 0.2, 0.05), (0.05, 0.2, 0.75), (1 / 3, 1 / 3, 1 / 3)
GEO, DPQ = slerp(P, Q)

LB = {
    'en': dict(title='THREE OUTCOMES: TRIANGLE → SPHERE', simplex='simplex p₁ + p₂ + p₃ = 1',
               sphere='sphere of radius 2, K = 1/4', map='zᵢ = 2√pᵢ', geo='Fisher geodesic', seg='straight segment',
               dist=f'd(P, Q) = 2 arccos Σ√(pᵢqᵢ) ≈ {DPQ:.2f}', uni='uniform'),
    'sr': dict(title='ТРИ ИСХОДА: ТРОУГАО → СФЕРА', simplex='симплекс p₁ + p₂ + p₃ = 1',
               sphere='сфера полупречника 2, K = 1/4', map='zᵢ = 2√pᵢ', geo='Фишерова геодезијска', seg='права дуж',
               dist=f'd(P, Q) = 2 arccos Σ√(pᵢqᵢ) ≈ {DPQ:.2f}'.replace('.', ','), uni='униформна'),
}

for lang, T in LB.items():
    s = [HEAD]
    s.append(text(24, 32, T['title'], '#94a3b8', 12, weight='bold'))
    # ---- flat simplex with grid lines p_i = 1/4, 1/2, 3/4
    s.append(f'  <path d="{path([V1, V2, V3], True)}" fill="rgba(56,189,248,0.07)" stroke="#e2e8f0" stroke-width="1.5"/>')
    for i in range(3):
        for c in (0.25, 0.5, 0.75):
            j, k = (i + 1) % 3, (i + 2) % 3
            e1 = [0, 0, 0]; e1[i] = c; e1[j] = 1 - c
            e2 = [0, 0, 0]; e2[i] = c; e2[k] = 1 - c
            s.append(f'  <path d="{path([tri(e1), tri(e2)])}" fill="none" stroke="#64748b" stroke-opacity="0.6" stroke-width="0.9"/>')
    s.append(f'  <path d="{path([tri(P), tri(Q)])}" fill="none" stroke="#94a3b8" stroke-width="1.4" stroke-dasharray="5 4"/>')
    s.append(f'  <path d="{path([tri([c * c for c in y]) for y in GEO])}" fill="none" stroke="#fbbf24" stroke-width="2.4"/>')
    # ---- sphere: faint silhouette, octant with the images of the same grid lines (small circles)
    s.append(f'  <circle cx="{SX}" cy="{SY}" r="{2 * SC}" fill="none" stroke="#64748b" stroke-opacity="0.45" stroke-width="1" stroke-dasharray="3 4"/>')
    edge = []
    for i in range(3):                       # boundary of the octant: three quarter great circles
        j = (i + 1) % 3
        for k in range(41):
            t = (math.pi / 2) * k / 40
            y = [0, 0, 0]; y[i] = math.cos(t); y[j] = math.sin(t)
            edge.append(sph(y))
    s.append(f'  <path d="{path(edge, True)}" fill="rgba(56,189,248,0.10)" stroke="#e2e8f0" stroke-width="1.5"/>')
    for i in range(3):
        for c in (0.25, 0.5, 0.75):
            j, k = (i + 1) % 3, (i + 2) % 3
            pts = []
            for n in range(41):
                t = (math.pi / 2) * n / 40
                y = [0, 0, 0]; y[i] = math.sqrt(c); r = math.sqrt(1 - c)
                y[j] = r * math.cos(t); y[k] = r * math.sin(t)
                pts.append(sph(y))
            s.append(f'  <path d="{path(pts)}" fill="none" stroke="#64748b" stroke-opacity="0.6" stroke-width="0.9"/>')
    s.append(f'  <path d="{path([sph(y) for y in GEO])}" fill="none" stroke="#fbbf24" stroke-width="2.4"/>')
    # ---- points P, Q, uniform on both pictures
    for pt, lab, dx, dy, anc in ((P, 'P', -8, 4, 'end'), (U, T['uni'], 8, 4, None), (Q, 'Q', 9, 4, None)):
        y = [math.sqrt(c) for c in pt]
        for (x0, y0) in (tri(pt), sph(y)):
            s.append(f'  <circle cx="{x0:.1f}" cy="{y0:.1f}" r="4" fill="#f472b6" stroke="#050811" stroke-width="1.2"/>')
            s.append(text(x0 + dx, y0 + dy, lab, '#f9a8d4', 11 if len(lab) == 1 else 10, anc, 'bold' if len(lab) == 1 else None))
    # vertices
    for v, lab, dx, dy, anc in ((V1, '(1, 0, 0)', -4, 16, 'middle'), (V2, '(0, 1, 0)', 4, 16, 'middle'), (V3, '(0, 0, 1)', 0, -8, 'middle')):
        s.append(text(v[0] + dx, v[1] + dy, lab, '#94a3b8', 10, anc))
    for e, lab, dx, dy, anc in (([1, 0, 0], '(2, 0, 0)', -6, 16, 'middle'), ([0, 1, 0], '(0, 2, 0)', 6, 16, 'middle'), ([0, 0, 1], '(0, 0, 2)', 0, -8, 'middle')):
        x0, y0 = sph(e)
        s.append(text(x0 + dx, y0 + dy, lab, '#94a3b8', 10, anc))
    # arrow simplex -> sphere
    ax0, ax1, ay = 236, 300, 150
    s.append(f'  <line x1="{ax0}" y1="{ay}" x2="{ax1 - 8}" y2="{ay}" stroke="#e2e8f0" stroke-width="1.6"/>')
    s.append(f'  <polygon points="{ax1},{ay} {ax1 - 10},{ay - 5} {ax1 - 10},{ay + 5}" fill="#e2e8f0"/>')
    s.append(text((ax0 + ax1) / 2 - 2, ay - 9, T['map'], '#e2e8f0', 12, 'middle', 'bold'))
    # captions
    s.append(text(TX, TY + 36, T['simplex'], '#38bdf8', 11, 'middle'))
    s.append(text(SX, 296, T['sphere'], '#a855f7', 12, 'middle', 'bold'))
    s.append('  <line x1="26" y1="292" x2="44" y2="292" stroke="#fbbf24" stroke-width="2.4"/>')
    s.append(text(50, 296, T['geo'], '#fbbf24', 10.5, None, 'bold'))
    s.append('  <line x1="186" y1="292" x2="204" y2="292" stroke="#94a3b8" stroke-width="1.4" stroke-dasharray="5 4"/>')
    s.append(text(210, 296, T['seg'], '#94a3b8', 10.5))
    s.append(text(516, 32, T['dist'], '#fbbf24', 11, 'end'))
    s.append('</svg>')
    (out / f'information_geometry_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print('ok', f'd(P,Q) = {DPQ:.4f}')
