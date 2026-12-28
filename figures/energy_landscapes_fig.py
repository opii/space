"""SVGs for lesson `energy_landscapes_morse` (energy landscapes, Morse theory, soap films, avoided crossings).

energy_landscapes_morse:  soap film between two coaxial rings of radius R at distance h.
        Catenoid r = a cosh(z/a), t = h/(2a):  h/R = 2t/cosh t,  A/(2 pi R^2) = tanh t + t/cosh^2 t.
        Fat (stable) branch t < t*, thin (unstable) branch t > t*, where t* tanh t* = 1.
        Two flat discs (Goldschmidt): A/(2 pi R^2) = 1.
energy_landscapes_morse_b: avoided crossing of two energy sheets, H = [[t, H12], [H12, -t]] (alpha/2 = 1), E = +-sqrt(t^2 + H12^2).
All coordinates are computed here; run:  python3 make_fig.py <out_dir>
"""
import math, pathlib, sys

out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
F = "font-family=\"'Inter', sans-serif\""
HEAD = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
        'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
        'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')


def bisect(g, lo, hi, n=200):
    glo = g(lo)
    for _ in range(n):
        mid = 0.5 * (lo + hi)
        gm = g(mid)
        if (gm > 0) == (glo > 0):
            lo, glo = mid, gm
        else:
            hi = mid
    return 0.5 * (lo + hi)


def path(pts):
    return 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in pts)


# ---------------------------------------------------------------- energy_landscapes_morse: catenoid vs two discs
hR = lambda t: 2 * t / math.cosh(t)
ar = lambda t: math.tanh(t) + t / math.cosh(t) ** 2
TS = bisect(lambda t: t * math.tanh(t) - 1, 0.5, 2.0)          # fold
UG = bisect(lambda u: u - 1 - math.exp(-u), 0.5, 3.0)          # h/a at equal areas
TG = UG / 2
XF, YF, XG = hR(TS), ar(TS), hR(TG)
X0, X1, XMAX = 62, 510, 1.45                                     # plot frame (px) and data range
Y0, Y1, YMAX = 268, 58, 1.3
px = lambda x: X0 + (X1 - X0) * x / XMAX
py = lambda y: Y0 - (Y0 - Y1) * y / YMAX

stable = [(px(hR(t)), py(ar(t))) for t in [TS * k / 120 for k in range(121)]]
thin_t, t = [], TS
while hR(t) > 0.004:                                             # thin branch back towards h -> 0
    thin_t.append(t)
    t += 0.02 if t < 3 else 0.05
unstable = [(px(hR(t)), py(ar(t))) for t in thin_t]


def catenoid_inset(cx, ytop, ybot, ring, hr):
    """Side view of the fat catenoid spanning rings of radius `ring` px at heights ytop/ybot (gap h/R = hr)."""
    t1 = bisect(lambda t: hR(t) - hr, 1e-9, TS)
    a = (hr / (2 * t1))                                          # a/R
    zc, half = (ytop + ybot) / 2, (ybot - ytop) / 2
    pts = [(z, ring * a * math.cosh(z * (hr / 2) / half / a)) for z in [-half + 2 * half * k / 30 for k in range(31)]]
    left = path([(cx - r, zc + z) for z, r in pts])
    right = path([(cx + r, zc + z) for z, r in pts])
    s = [f'  <path d="{left} {" ".join("L " + f"{cx + r:.1f} {zc + z:.1f}" for z, r in reversed(pts))} Z" fill="rgba(56,189,248,0.16)"/>',
         f'  <path d="{left}" fill="none" stroke="#38bdf8" stroke-width="2"/>',
         f'  <path d="{right}" fill="none" stroke="#38bdf8" stroke-width="2"/>']
    for y in (ytop, ybot):
        s.append(f'  <ellipse cx="{cx}" cy="{y}" rx="{ring}" ry="5" fill="none" stroke="#e2e8f0" stroke-width="1.6"/>')
    return s


def discs_inset(cx, ytop, ybot, ring):
    s = [f'  <line x1="{cx}" y1="{ytop}" x2="{cx}" y2="{ybot}" stroke="#94a3b8" stroke-width="1" stroke-dasharray="2 3"/>']
    for y in (ytop, ybot):
        s.append(f'  <ellipse cx="{cx}" cy="{y}" rx="{ring}" ry="5" fill="rgba(251,191,36,0.35)" stroke="#e2e8f0" stroke-width="1.6"/>')
    return s


L1 = {
    'en': dict(title='SOAP FILM BETWEEN TWO RINGS', ylab='area / 2πR²', xlab='distance of the rings  h / R',
               fat='fat catenoid: stable', thin='thin catenoid: unstable (saddle)', discs='two flat discs (Goldschmidt)',
               cross='1.0554:', cross2='equal areas', fold='fold  h/R = 1.3255', jump='jump', meta='metastable',
               cat='catenoid', two='two discs', t0='0', t05='0.5', t1='1', y05='0.5', y1='1'),
    'sr': dict(title='САПУНСКА ОПНА ИЗМЕЂУ ДВА ПРСТЕНА', ylab='површина / 2πR²', xlab='растојање прстенова  h / R',
               fat='дебели катеноид: стабилан', thin='танки катеноид: нестабилан (седло)', discs='два равна диска (Голдшмит)',
               cross='1,0554:', cross2='једнаке површине', fold='набор  h/R = 1,3255', jump='скок', meta='метастабилно',
               cat='катеноид', two='два диска', t0='0', t05='0,5', t1='1', y05='0,5', y1='1'),
}
for lang, T in L1.items():
    s = [HEAD]
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    s.append(f'  <text x="24" y="48" fill="#e2e8f0" {F} font-size="12">{T["ylab"]}</text>')
    # metastable band between the equal-area point and the fold
    s.append(f'  <rect x="{px(XG):.1f}" y="{Y1}" width="{px(XF) - px(XG):.1f}" height="{Y0 - Y1}" fill="rgba(168,85,247,0.10)"/>')
    s.append(f'  <text x="{(px(XG) + px(XF)) / 2:.1f}" y="{Y0 - 10}" fill="#c4b5fd" {F} font-size="11" text-anchor="middle">{T["meta"]}</text>')
    # axes and ticks
    s.append(f'  <line x1="{X0}" y1="{Y0}" x2="{X1}" y2="{Y0}" stroke="#64748b" stroke-width="1.2"/>')
    s.append(f'  <line x1="{X0}" y1="{Y0}" x2="{X0}" y2="{Y1}" stroke="#64748b" stroke-width="1.2"/>')
    for v, lab in ((0, T['t0']), (0.5, T['t05']), (1.0, T['t1'])):
        s.append(f'  <line x1="{px(v):.1f}" y1="{Y0}" x2="{px(v):.1f}" y2="{Y0 + 5}" stroke="#64748b" stroke-width="1.2"/>')
        s.append(f'  <text x="{px(v):.1f}" y="{Y0 + 18}" fill="#94a3b8" {F} font-size="11" text-anchor="middle">{lab}</text>')
    for v, lab in ((0.5, T['y05']), (1.0, T['y1'])):
        s.append(f'  <line x1="{X0 - 5}" y1="{py(v):.1f}" x2="{X0}" y2="{py(v):.1f}" stroke="#64748b" stroke-width="1.2"/>')
        s.append(f'  <text x="{X0 - 9}" y="{py(v) + 4:.1f}" fill="#94a3b8" {F} font-size="11" text-anchor="end">{lab}</text>')
    s.append(f'  <text x="{(X0 + X1) / 2:.0f}" y="{Y0 + 38}" fill="#94a3b8" {F} font-size="12" text-anchor="middle">{T["xlab"]}</text>')
    # the three energy branches
    s.append(f'  <line x1="{X0}" y1="{py(1):.1f}" x2="{X1}" y2="{py(1):.1f}" stroke="#fbbf24" stroke-width="2.5"/>')
    s.append(f'  <path d="{path(unstable)}" fill="none" stroke="#f472b6" stroke-width="2.5" stroke-dasharray="7 5"/>')
    s.append(f'  <path d="{path(stable)}" fill="none" stroke="#38bdf8" stroke-width="3"/>')
    # labels of the branches
    s.append(f'  <text x="{X0 + 14}" y="{py(1) + 18:.1f}" fill="#fbbf24" {F} font-size="11.5">{T["discs"]}</text>')
    s.append(f'  <text x="{X0 + 14}" y="{py(1) - 22:.1f}" fill="#f472b6" {F} font-size="11.5">{T["thin"]}</text>')
    s.append(f'  <text x="{px(0.62):.1f}" y="{py(0.66):.1f}" fill="#38bdf8" {F} font-size="11.5" text-anchor="end">{T["fat"]}</text>')
    # equal-area point and fold
    s.append(f'  <circle cx="{px(XG):.1f}" cy="{py(1):.1f}" r="4.5" fill="#050811" stroke="#e2e8f0" stroke-width="2"/>')
    s.append(f'  <text x="{px(XG) + 8:.1f}" y="{py(1) + 18:.1f}" fill="#e2e8f0" {F} font-size="11">{T["cross"]}</text>')
    s.append(f'  <text x="{px(XG) + 8:.1f}" y="{py(1) + 32:.1f}" fill="#e2e8f0" {F} font-size="11">{T["cross2"]}</text>')
    s.append(f'  <circle cx="{px(XF):.1f}" cy="{py(YF):.1f}" r="4.5" fill="#e2e8f0"/>')
    s.append(f'  <text x="{px(XF) + 26:.1f}" y="{py(YF) - 10:.1f}" fill="#e2e8f0" {F} font-size="11" text-anchor="end">{T["fold"]}</text>')
    # the jump: from the fold straight down to the two discs
    ya, yb = py(YF) + 7, py(1) - 3
    s.append(f'  <line x1="{px(XF):.1f}" y1="{ya:.1f}" x2="{px(XF):.1f}" y2="{yb - 7:.1f}" stroke="#a855f7" stroke-width="2.5"/>')
    s.append(f'  <polygon points="{px(XF):.1f},{yb:.1f} {px(XF) - 5:.1f},{yb - 9:.1f} {px(XF) + 5:.1f},{yb - 9:.1f}" fill="#a855f7"/>')
    s.append(f'  <text x="{px(XF) + 8:.1f}" y="{(ya + yb) / 2 + 4:.1f}" fill="#c4b5fd" {F} font-size="11" font-weight="bold">{T["jump"]}</text>')
    # insets: the stable catenoid and the two discs (same rings, h/R = 1.2)
    ring, top = 25, 186                                          # ring radius 25 px; gap h = 1.2 R = 30 px
    bot = top + 1.2 * ring
    s += catenoid_inset(298, top, bot, ring, 1.2)
    s += discs_inset(366, top, bot, ring)
    s.append(f'  <text x="298" y="{bot + 22:.0f}" fill="#38bdf8" {F} font-size="11" text-anchor="middle">{T["cat"]}</text>')
    s.append(f'  <text x="366" y="{bot + 22:.0f}" fill="#fbbf24" {F} font-size="11" text-anchor="middle">{T["two"]}</text>')
    s.append('</svg>')
    (out / f'energy_landscapes_morse_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

# ---------------------------------------------------------------- energy_landscapes_morse_b: avoided crossing
H12 = 0.8
CX, CY, SX, SY = 190, 170, 50, 34                                # t in [-3, 3] -> px 40..340
ex = lambda t: CX + SX * t
ey = lambda e: CY - SY * e
ts = [-3 + 6 * k / 120 for k in range(121)]
up = [(ex(t), ey(math.sqrt(t * t + H12 * H12))) for t in ts]
lo = [(ex(t), ey(-math.sqrt(t * t + H12 * H12))) for t in ts]
TA, TB = -2.4, 2.4
fast = [(ex(t), ey(t)) for t in (TA, TB)]
slow = [(ex(t), ey(-math.sqrt(t * t + H12 * H12))) for t in [TA + (TB - TA) * k / 60 for k in range(61)]]

L2 = {
    'en': dict(title='AVOIDED CROSSING: TWO SHEETS, ONE JUMP', up='upper sheet E₊', lo='lower sheet E₋',
               gap='2H₁₂', fast='fast → upper sheet: P', slow='slow → lower sheet: 1 − P', t='t',
               b1='LANDAU–ZENER (1932)', b2='P = exp(−2πH₁₂² / ħ|α|)', b3='dashed: diabatic states',
               b4='their energy gap = αt'),
    'sr': dict(title='ИЗБЕГНУТО УКРШТАЊЕ: ДВА ЛИСТА, ЈЕДАН СКОК', up='горњи лист E₊', lo='доњи лист E₋',
               gap='2H₁₂', fast='брзо → горњи лист: P', slow='споро → доњи лист: 1 − P', t='t',
               b1='ЛАНДАУ–ЗЕНЕР (1932)', b2='P = exp(−2πH₁₂² / ħ|α|)', b3='испрекидано: дијабатска стања',
               b4='њихов енергетски процеп = αt'),
}
for lang, T in L2.items():
    s = [HEAD]
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    # time axis
    s.append(f'  <line x1="{ex(-3)}" y1="304" x2="{ex(3) + 6}" y2="304" stroke="#64748b" stroke-width="1.2"/>')
    s.append(f'  <polygon points="{ex(3) + 12},304 {ex(3) + 3},299 {ex(3) + 3},309" fill="#64748b"/>')
    s.append(f'  <text x="{ex(3) + 16}" y="308" fill="#94a3b8" {F} font-size="12">{T["t"]}</text>')
    # highlighter strokes for the two routes (under the curves)
    s.append(f'  <path d="{path(slow)}" fill="none" stroke="rgba(168,85,247,0.38)" stroke-width="9" stroke-linecap="round"/>')
    s.append(f'  <path d="{path(fast)}" fill="none" stroke="rgba(251,191,36,0.35)" stroke-width="9" stroke-linecap="round"/>')
    # diabatic states (dashed) and adiabatic sheets (solid)
    s.append(f'  <line x1="{ex(-3)}" y1="{ey(-3)}" x2="{ex(3)}" y2="{ey(3)}" stroke="#94a3b8" stroke-width="1.4" stroke-dasharray="5 4"/>')
    s.append(f'  <line x1="{ex(-3)}" y1="{ey(3)}" x2="{ex(3)}" y2="{ey(-3)}" stroke="#94a3b8" stroke-width="1.4" stroke-dasharray="5 4"/>')
    s.append(f'  <path d="{path(up)}" fill="none" stroke="#f472b6" stroke-width="2.6"/>')
    s.append(f'  <path d="{path(lo)}" fill="none" stroke="#38bdf8" stroke-width="2.6"/>')
    s.append(f'  <text x="{ex(-3) + 6}" y="{ey(3.1) - 6:.1f}" fill="#f472b6" {F} font-size="11.5">{T["up"]}</text>')
    s.append(f'  <text x="{ex(-3) + 6}" y="{ey(-3.1) + 16:.1f}" fill="#38bdf8" {F} font-size="11.5">{T["lo"]}</text>')
    # minimal gap at the crossing
    g1, g2 = ey(H12), ey(-H12)
    s.append(f'  <line x1="{CX}" y1="{g1 + 7:.1f}" x2="{CX}" y2="{g2 - 7:.1f}" stroke="#e2e8f0" stroke-width="1.5"/>')
    s.append(f'  <polygon points="{CX},{g1 + 1:.1f} {CX - 4},{g1 + 8:.1f} {CX + 4},{g1 + 8:.1f}" fill="#e2e8f0"/>')
    s.append(f'  <polygon points="{CX},{g2 - 1:.1f} {CX - 4},{g2 - 8:.1f} {CX + 4},{g2 - 8:.1f}" fill="#e2e8f0"/>')
    s.append(f'  <text x="{CX + 8}" y="{g2 + 30:.1f}" fill="#e2e8f0" {F} font-size="12" font-weight="bold">{T["gap"]}</text>')
    # start point and the two end points with arrowheads
    sx0, sy0 = ex(TA), ey(-math.sqrt(TA * TA + H12 * H12))
    s.append(f'  <circle cx="{sx0:.1f}" cy="{sy0:.1f}" r="5" fill="#e2e8f0"/>')
    for (xa, ya), (xb, yb), col in ((fast[0], fast[1], '#fbbf24'), (slow[-2], slow[-1], '#a855f7')):
        d = math.hypot(xb - xa, yb - ya); ux, uy = (xb - xa) / d, (yb - ya) / d
        tipx, tipy = xb + 9 * ux, yb + 9 * uy
        s.append(f'  <polygon points="{tipx:.1f},{tipy:.1f} {xb - 6 * uy:.1f},{yb + 6 * ux:.1f} {xb + 6 * uy:.1f},{yb - 6 * ux:.1f}" fill="{col}"/>')
    s.append(f'  <text x="{ex(TB) + 16:.1f}" y="{ey(TB) + 4:.1f}" fill="#fbbf24" {F} font-size="11.5" font-weight="bold">{T["fast"]}</text>')
    s.append(f'  <text x="{ex(TB) + 16:.1f}" y="{ey(-math.sqrt(TB * TB + H12 * H12)) + 4:.1f}" fill="#c4b5fd" {F} font-size="11.5" font-weight="bold">{T["slow"]}</text>')
    # formula box
    s.append('  <rect x="352" y="118" width="176" height="104" rx="12" fill="rgba(251,191,36,0.08)" stroke="rgba(251,191,36,0.45)"/>')
    s.append(f'  <text x="440" y="142" fill="#94a3b8" {F} font-size="11" font-weight="bold" text-anchor="middle">{T["b1"]}</text>')
    s.append(f'  <text x="440" y="168" fill="#fbbf24" {F} font-size="12.5" font-weight="bold" text-anchor="middle">{T["b2"]}</text>')
    s.append(f'  <text x="440" y="192" fill="#e2e8f0" {F} font-size="10.5" text-anchor="middle">{T["b3"]}</text>')
    s.append(f'  <text x="440" y="210" fill="#e2e8f0" {F} font-size="10.5" text-anchor="middle">{T["b4"]}</text>')
    s.append('</svg>')
    (out / f'energy_landscapes_morse_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

print(f'fold t*={TS:.6f} h/R={XF:.6f} area={YF:.6f} | equal areas h/a={UG:.6f} h/R={XG:.6f}')
