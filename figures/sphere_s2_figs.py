"""Figures for lesson `mapping_sphere_s2`.
(a) Hilbert curves of orders 1, 2, 3, each quarter coloured, so the recursion (4 copies, lower two mirrored) is visible.
(b) Mercator world graticule (no coastlines) with Tissot indicatrices: semi-axes = r0 * sigma, sigma = 1/cos(phi).
All coordinates are computed here; run:  python3 make_figs.py <out_dir>
"""
import math, pathlib, sys

out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
F = "font-family=\"'Inter', sans-serif\""
HEAD = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
        'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
        'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
QCOL = ['#38bdf8', '#a855f7', '#f472b6', '#fbbf24']      # colour of quarter 0, 1, 2, 3


def d2xy(order, d):
    """Standard Hilbert index -> cell (x, y), x to the right, y upwards; start (0,0), end (2^n - 1, 0)."""
    x = y = 0
    s = 1
    while s < 2 ** order:
        rx = (d >> 1) & 1
        ry = (d ^ rx) & 1
        if ry == 0:
            if rx == 1:
                x, y = s - 1 - x, s - 1 - y
            x, y = y, x
        x, y = x + s * rx, y + s * ry
        d >>= 2
        s *= 2
    return x, y


# sanity: consecutive cells are edge neighbours, every cell visited once
for n in (1, 2, 3):
    P = [d2xy(n, i) for i in range(4 ** n)]
    assert len(set(P)) == 4 ** n
    assert all(abs(a[0] - b[0]) + abs(a[1] - b[1]) == 1 for a, b in zip(P, P[1:]))

# ---------------------------------------------------------------- figure (a)
LA = {
    'en': dict(title='HILBERT CURVES OF ORDER 1, 2, 3',
               lab=['order 1 · 4 cells', 'order 2 · 16 cells', 'order 3 · 64 cells'],
               cap1='next order: 4 shrunken copies, the bottom two mirrored',
               cap2='colour = quarter of the square = first base-4 digit of the index'),
    'sr': dict(title='ХИЛБЕРТОВЕ КРИВЕ РЕДА 1, 2, 3',
               lab=['ред 1 · 4 ћелије', 'ред 2 · 16 ћелија', 'ред 3 · 64 ћелије'],
               cap1='следећи ред: 4 умањене копије, доње две огледално обрнуте',
               cap2='боја = четвртина квадрата = прва цифра индекса у основи 4'),
}
SIDE, GAP, X0, Y0 = 136, 32, 34, 52


def panel(order, px, py):
    n = 2 ** order
    c = SIDE / n
    s = []
    # cell grid
    s.append(f'  <rect x="{px}" y="{py}" width="{SIDE}" height="{SIDE}" fill="rgba(56,189,248,0.04)" '
             f'stroke="#475569" stroke-width="1.2"/>')
    for k in range(1, n):
        a = px + k * c
        b = py + k * c
        s.append(f'  <line x1="{a:.1f}" y1="{py}" x2="{a:.1f}" y2="{py + SIDE}" stroke="#1e293b" stroke-width="1"/>')
        s.append(f'  <line x1="{px}" y1="{b:.1f}" x2="{px + SIDE}" y2="{b:.1f}" stroke="#1e293b" stroke-width="1"/>')
    centre = lambda xy: (px + (xy[0] + 0.5) * c, py + SIDE - (xy[1] + 0.5) * c)
    P = [centre(d2xy(order, i)) for i in range(n * n)]
    q = (n * n) // 4                                   # cells per quarter
    width = {1: 2.6, 2: 2.6, 3: 2.2}[order]
    # connecting segments between quarters (grey), then each quarter as one coloured polyline
    for k in range(1, 4):
        a, b = P[k * q - 1], P[k * q]
        s.append(f'  <line x1="{a[0]:.1f}" y1="{a[1]:.1f}" x2="{b[0]:.1f}" y2="{b[1]:.1f}" stroke="#94a3b8" '
                 f'stroke-width="{width}" stroke-dasharray="4 3"/>')
    if order > 1:
        for k in range(4):
            pts = ' '.join(f'{x:.1f},{y:.1f}' for x, y in P[k * q:(k + 1) * q])
            s.append(f'  <polyline points="{pts}" fill="none" stroke="{QCOL[k]}" stroke-width="{width}" '
                     f'stroke-linejoin="round" stroke-linecap="round"/>')
    else:
        for k in range(4):
            x, y = P[k]
            s.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="13" fill="#0f172a" stroke="{QCOL[k]}" stroke-width="2.2"/>')
    # start and end markers
    for (x, y) in (P[0], P[-1]):
        if order > 1:
            s.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="3.2" fill="#e2e8f0"/>')
    return s, P, c


for lang, T in LA.items():
    s = [HEAD]
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    for i, order in enumerate((1, 2, 3)):
        px = X0 + i * (SIDE + GAP)
        part, P, c = panel(order, px, Y0)
        s += part
        if order == 1:
            for k, (x, y) in enumerate(P):
                s.append(f'  <text x="{x:.1f}" y="{y + 5:.1f}" fill="{QCOL[k]}" {F} font-size="14" font-weight="bold" '
                         f'text-anchor="middle">{k}</text>')
        if order == 2:
            for k in range(16):
                cx, cy = d2xy(2, k)
                tx = px + cx * c + 3
                ty = Y0 + SIDE - (cy + 1) * c + 10
                s.append(f'  <text x="{tx:.1f}" y="{ty:.1f}" fill="#cbd5e1" {F} font-size="8.5">{k}</text>')
        s.append(f'  <text x="{px + SIDE / 2:.1f}" y="{Y0 + SIDE + 22}" fill="#e2e8f0" {F} font-size="12" '
                 f'text-anchor="middle">{T["lab"][i]}</text>')
    s.append(f'  <text x="270" y="{Y0 + SIDE + 56}" fill="#e2e8f0" {F} font-size="11.5" text-anchor="middle">{T["cap1"]}</text>')
    s.append(f'  <text x="270" y="{Y0 + SIDE + 78}" fill="#94a3b8" {F} font-size="10.5" text-anchor="middle">{T["cap2"]}</text>')
    s.append('</svg>')
    (out / f'mapping_sphere_s2_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

# ---------------------------------------------------------------- figure (b)
LB = {
    'en': dict(title='MERCATOR MAP WITH TISSOT INDICATRICES', head='area factor',
               t1='equal circles', t2='on the globe', t3='radius ∝ 1/cos φ', t4='area ∝ 1/cos² φ', t5='poles: y → ∞'),
    'sr': dict(title='МЕРКАТОРОВА КАРТА И ТИСООВЕ ИНДИКАТРИСЕ', head='фактор површине',
               t1='једнаки кругови', t2='на глобусу', t3='полупречник ∝ 1/cos φ', t4='површина ∝ 1/cos² φ', t5='полови: y → ∞'),
}
U = 52.0                         # px per radian
LATMAX = 80.0                    # map frame at +-80 deg
merc = lambda phi_deg: math.log(math.tan(math.pi / 4 + math.radians(phi_deg) / 2))
MX0, MY0 = 28.0, 48.0
W = 2 * math.pi * U
YM = merc(LATMAX)
H = 2 * YM * U
MX1, MY1 = MX0 + W, MY0 + H
EQ = MY0 + YM * U                # equator in px
X = lambda lam_deg: MX0 + (math.radians(lam_deg) + math.pi) * U
Y = lambda phi_deg: EQ - merc(phi_deg) * U
R0 = 5.0                          # indicatrix radius at the equator (px)
ROWS = [75, 60, 30, 0, -30, -60, -75]
COLS = [-120, -60, 0, 60, 120]
# no overlaps between neighbouring rows / columns
for a, b in zip(ROWS, ROWS[1:]):
    ra, rb = R0 / math.cos(math.radians(a)), R0 / math.cos(math.radians(b))
    assert Y(b) - Y(a) > ra + rb + 2, (a, b)
assert (X(60) - X(0)) > 2 * R0 / math.cos(math.radians(75)) + 4
assert Y(75) - R0 / math.cos(math.radians(75)) > MY0 + 1
print(f'map frame x {MX0:.1f}..{MX1:.1f}, y {MY0:.1f}..{MY1:.1f}, equator {EQ:.1f}')

for lang, T in LB.items():
    s = [HEAD]
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    s.append(f'  <rect x="{MX0:.1f}" y="{MY0:.1f}" width="{W:.1f}" height="{H:.1f}" fill="rgba(56,189,248,0.05)" '
             f'stroke="#475569" stroke-width="1.2"/>')
    for lam in range(-150, 180, 30):
        s.append(f'  <line x1="{X(lam):.1f}" y1="{MY0:.1f}" x2="{X(lam):.1f}" y2="{MY1:.1f}" stroke="#334155" stroke-width="0.9"/>')
    for phi in range(-75, 90, 15):
        col, wid = ('#38bdf8', 1.3) if phi == 0 else ('#334155', 0.9)
        s.append(f'  <line x1="{MX0:.1f}" y1="{Y(phi):.1f}" x2="{MX1:.1f}" y2="{Y(phi):.1f}" stroke="{col}" stroke-width="{wid}"/>')
    for phi in ROWS:
        sig = 1 / math.cos(math.radians(phi))          # sigma_1 = sigma_2 = sec(phi)
        for lam in COLS:
            s.append(f'  <ellipse cx="{X(lam):.1f}" cy="{Y(phi):.1f}" rx="{R0 * sig:.2f}" ry="{R0 * sig:.2f}" '
                     f'fill="rgba(244,114,182,0.22)" stroke="#f472b6" stroke-width="1.3"/>')
        lab = f'{phi}°'.replace('-', '−')
        s.append(f'  <text x="{MX0 + 4:.1f}" y="{Y(phi) - 3:.1f}" fill="#94a3b8" {F} font-size="9">{lab}</text>')
    # right column: area factor sec^2(phi) for the northern rows
    RX = MX1 + 14
    s.append(f'  <text x="{RX:.1f}" y="{MY0 + 6:.1f}" fill="#94a3b8" {F} font-size="10.5" font-weight="bold">{T["head"]}</text>')
    for phi in (75, 60, 30, 0):
        mu = 1 / math.cos(math.radians(phi)) ** 2
        txt = f'×{mu:.3g}'.replace('.', '.' if lang == 'en' else ',')
        s.append(f'  <text x="{RX:.1f}" y="{Y(phi) + 5:.1f}" fill="#fbbf24" {F} font-size="13" font-weight="bold">{txt}</text>')
        s.append(f'  <line x1="{MX1 + 2:.1f}" y1="{Y(phi):.1f}" x2="{RX - 4:.1f}" y2="{Y(phi):.1f}" stroke="#fbbf24" '
                 f'stroke-width="1" stroke-dasharray="2 2"/>')
    yy = Y(-30) + 4
    for key, colr, size in (('t1', '#e2e8f0', 11), ('t2', '#e2e8f0', 11), ('t3', '#f472b6', 11), ('t4', '#fbbf24', 11), ('t5', '#94a3b8', 10.5)):
        s.append(f'  <text x="{RX:.1f}" y="{yy:.1f}" fill="{colr}" {F} font-size="{size}">{T[key]}</text>')
        yy += 18 if key != 't2' else 24
    s.append('</svg>')
    (out / f'mapping_sphere_s2_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print('svg written')
