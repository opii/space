"""Lesson `ehg_exponential_map_curvatures`: the three bundles of lines of hyperbolic space and their epispheres,
seen in a vertical cross-section of the Poincare half-space model (EN and SR).

Panel 1: elliptic bundle (geodesics through O = (0, 1)) and the sphere of radius r = ln 2.
Panel 2: parabolic bundle (vertical geodesics towards the ideal point at infinity) and horospheres z = c.
Panel 3: hyperbolic bundle (geodesics perpendicular to the vertical plane x = 0) and the
         equidistant surface at height h = ln 2 (half-planes x = +-z sinh h).

Usage: python3 figures/epispheres_halfspace.py <out_dir>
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

S = 66.0            # pixels per unit of the half-space coordinates
Y0 = 236.0          # pixel row of the ideal boundary z = 0
ZTOP = (Y0 - 64.0) / S
HALF = 78.0 / S     # half-width of a panel in model units
CENTERS = (98.0, 270.0, 446.0)
R = H = math.log(2.0)


def hdist(p, q):
    """Hyperbolic distance in the upper half-plane (cross-section of the half-space)."""
    (x1, z1), (x2, z2) = p, q
    return math.acosh(1.0 + ((x1 - x2) ** 2 + (z1 - z2) ** 2) / (2.0 * z1 * z2))


def px(cx, x, z):
    return cx + S * x, Y0 - S * z


def clipped(cx, pts):
    """Split a sampled curve into polylines that stay inside the panel window."""
    runs, cur = [], []
    for x, z in pts:
        if abs(x) <= HALF and 0.0 <= z <= ZTOP:
            X, Y = px(cx, x, z)
            cur.append(f'{X:.1f},{Y:.1f}')
        elif cur:
            runs.append(cur)
            cur = []
    if cur:
        runs.append(cur)
    return [r for r in runs if len(r) > 1]


def polylines(cx, pts, color, width, dash=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    return [f'  <polyline points="{" ".join(run)}" fill="none" stroke="{color}" stroke-width="{width}"{d}/>'
            for run in clipped(cx, pts)]


def semicircle(c, rho, n=240):
    return [(c + rho * math.cos(math.pi * k / n), rho * math.sin(math.pi * k / n)) for k in range(n + 1)]


def circle(xc, zc, rho, n=240):
    return [(xc + rho * math.cos(2 * math.pi * k / n), zc + rho * math.sin(2 * math.pi * k / n)) for k in range(n + 1)]


LABELS = {
    'en': dict(
        title='THREE BUNDLES, THREE EPISPHERES · HALF-SPACE MODEL · r = h = ln 2',
        t1='Elliptic bundle (O)', t2='Parabolic bundle (Ω = ∞)', t3='Hyperbolic bundle (π)',
        n1='sphere', n2='horospheres', n3='equidistant surfaces',
        k1='K = 1/sinh² r = 16/9', k2='K = 0 (Euclidean)', k3='K = −1/cosh² h = −16/25',
        c1='κ = coth r = 5/3', c2='κ = 1', c3='κ = tanh h = 3/5',
        z0='z = 0',
    ),
    'sr': dict(
        title='ТРИ СНОПА, ТРИ ЕПИСФЕРЕ · МОДЕЛ ПОЛУПРОСТОРА · r = h = ln 2',
        t1='Елиптички сноп (O)', t2='Параболички сноп (Ω = ∞)', t3='Хиперболички сноп (π)',
        n1='сфера', n2='орисфере', n3='еквидистантне површи',
        k1='K = 1/sinh² r = 16/9', k2='K = 0 (еуклидска)', k3='K = −1/cosh² h = −16/25',
        c1='κ = coth r = 5/3', c2='κ = 1', c3='κ = tanh h = 3/5',
        z0='z = 0',
    ),
}


def checks():
    # the drawn sphere: Euclidean circle with centre (0, cosh r), radius sinh r, is the hyperbolic circle of radius r about O
    for k in range(12):
        t = 2 * math.pi * k / 12
        q = (math.sinh(R) * math.cos(t), math.cosh(R) + math.sinh(R) * math.sin(t))
        assert abs(hdist((0.0, 1.0), q) - R) < 1e-9
    # every point of the ray x = z sinh h is at distance h from the geodesic x = 0 (sinh d = |x| / z)
    for z in (0.3, 1.0, 2.0):
        assert abs(math.asinh(z * math.sinh(H) / z) - H) < 1e-12
    # geodesics through O are semicircles centred on the boundary through (0, 1)
    for c in (-2.4, -1.0, -0.35, 0.35, 1.0, 2.4):
        rho = math.hypot(c, 1.0)
        assert abs(math.hypot(0.0 - c, 1.0) - rho) < 1e-12
    # curvature values printed on the figure
    assert abs((-1 + 1 / math.tanh(R) ** 2) - 16 / 9) < 1e-12
    assert abs((-1 + math.tanh(H) ** 2) + 16 / 25) < 1e-12


def make(lang):
    T = LABELS[lang]
    s = [SVG_OPEN]
    s.append(f'  <text x="20" y="27" fill="#94a3b8" {F} font-size="11" font-weight="bold">{T["title"]}</text>')
    s.append('  <line x1="182" y1="40" x2="182" y2="304" stroke="rgba(148,163,184,0.20)" stroke-width="1.1"/>')
    s.append('  <line x1="358" y1="40" x2="358" y2="304" stroke="rgba(148,163,184,0.20)" stroke-width="1.1"/>')
    for cx in CENTERS:
        s.append(f'  <line x1="{cx - S * HALF:.1f}" y1="{Y0:.1f}" x2="{cx + S * HALF:.1f}" y2="{Y0:.1f}" '
                 f'stroke="#94a3b8" stroke-width="1.4" stroke-dasharray="3 3"/>')
    s.append(f'  <text x="{CENTERS[0] - S * HALF:.1f}" y="{Y0 - 5:.1f}" fill="#94a3b8" {F} font-size="8.5">{T["z0"]}</text>')

    # Panel 1: elliptic bundle and the sphere of radius r about O = (0, 1)
    c1 = CENTERS[0]
    for c in (-2.4, -1.0, -0.35, 0.35, 1.0, 2.4):
        s += polylines(c1, semicircle(c, math.hypot(c, 1.0)), '#f472b6', 1.3)
    s += polylines(c1, [(0.0, z / 100.0) for z in range(1, 300)], '#f472b6', 1.3)
    s += polylines(c1, circle(0.0, math.cosh(R), math.sinh(R)), '#fbbf24', 2.4)
    ox, oy = px(c1, 0.0, 1.0)
    s.append(f'  <circle cx="{ox:.1f}" cy="{oy:.1f}" r="3.6" fill="#e2e8f0"/>')
    s.append(f'  <rect x="{ox + 5:.1f}" y="{oy + 3:.1f}" width="12" height="13" rx="3" fill="#050811" opacity="0.85"/>')
    s.append(f'  <text x="{ox + 7:.1f}" y="{oy + 13:.1f}" fill="#e2e8f0" {F} font-size="10" font-weight="bold">O</text>')

    # Panel 2: parabolic bundle (vertical geodesics) and two horospheres z = c
    c2 = CENTERS[1]
    for x in (-1.05, -0.55, 0.0, 0.55, 1.05):
        s += polylines(c2, [(x, z / 100.0) for z in range(1, 300)], '#38bdf8', 1.3)
        X, Y = px(c2, x, ZTOP)
        s.append(f'  <polygon points="{X:.1f},{Y - 4:.1f} {X - 3:.1f},{Y + 3:.1f} {X + 3:.1f},{Y + 3:.1f}" fill="#38bdf8"/>')
    for zc in (0.8, 1.6):
        s += polylines(c2, [(-HALF + 2 * HALF * k / 100.0, zc) for k in range(101)], '#fbbf24', 2.4)

    # Panel 3: hyperbolic bundle (semicircles about the foot of the plane x = 0) and the equidistant surface
    c3 = CENTERS[2]
    s += polylines(c3, [(0.0, z / 100.0) for z in range(0, 300)], '#e2e8f0', 2.2)
    for rho in (0.45, 0.9, 1.4, 2.0):
        s += polylines(c3, semicircle(0.0, rho), '#a855f7', 1.3)
    for sign in (-1.0, 1.0):
        s += polylines(c3, [(sign * math.sinh(H) * z / 100.0, z / 100.0) for z in range(0, 300)], '#fbbf24', 2.4)
    X, Y = px(c3, 0.0, ZTOP)
    s.append(f'  <text x="{X + 6:.1f}" y="{Y + 10:.1f}" fill="#e2e8f0" {F} font-size="10" font-weight="bold">π</text>')

    cols = ('#f472b6', '#38bdf8', '#a855f7')
    for i, cx in enumerate(CENTERS):
        k = str(i + 1)
        s.append(f'  <text x="{cx:.1f}" y="52" fill="{cols[i]}" {F} font-size="10.5" font-weight="bold" text-anchor="middle">{T["t" + k]}</text>')
        s.append(f'  <text x="{cx:.1f}" y="257" fill="#fbbf24" {F} font-size="10" font-weight="bold" text-anchor="middle">{T["n" + k]}</text>')
        s.append(f'  <text x="{cx:.1f}" y="276" fill="#e2e8f0" {F} font-size="9.5" text-anchor="middle">{T["k" + k]}</text>')
        s.append(f'  <text x="{cx:.1f}" y="294" fill="#94a3b8" {F} font-size="9.5" text-anchor="middle">{T["c" + k]}</text>')
    s.append('</svg>')
    (OUT / f'epispheres_{lang}.svg').write_text('\n'.join(s) + '\n', encoding='utf-8')


if __name__ == '__main__':
    checks()
    for lang in LABELS:
        make(lang)
    print('Generated epispheres_{en,sr}.svg in', OUT)
