"""Generate the parallel-transport-on-a-latitude SVG (EN and SR labels) for lesson `dg_covariant_riemann`."""
import math, pathlib, sys
out = pathlib.Path(sys.argv[1])
TH0 = math.radians(50)            # colatitude of the circle
C = math.cos(TH0)                  # rotation rate of the transported vector w.r.t. (e_theta, e_phi)
EL = math.radians(35)              # viewing elevation
CX, CY, R = 172, 190, 116
def proj(p):
    x, y, z = p
    sx = CX + R * y
    sy = CY - R * (z * math.cos(EL) - x * math.sin(EL))
    depth = x * math.cos(EL) + z * math.sin(EL)
    return sx, sy, depth
def pt(th, ph):
    return (math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), math.cos(th))
def e_th(th, ph):
    return (math.cos(th) * math.cos(ph), math.cos(th) * math.sin(ph), -math.sin(th))
def e_ph(th, ph):
    return (-math.sin(ph), math.cos(ph), 0.0)
def add(a, b, s=1.0):
    return tuple(ai + s * bi for ai, bi in zip(a, b))
def vec(phi):
    # a' = C b, b' = -C a with a(0)=1, b(0)=0  (orthonormal components along e_theta, e_phi)
    a, b = math.cos(C * phi), -math.sin(C * phi)
    return add(tuple(a * u for u in e_th(TH0, phi)), e_ph(TH0, phi), b)
def arrow(phi, color, width, L=0.33, opacity=1.0):
    p = pt(TH0, phi)
    q = add(p, vec(phi), L)
    x1, y1, _ = proj(p); x2, y2, _ = proj(q)
    dx, dy = x2 - x1, y2 - y1; n = math.hypot(dx, dy) or 1
    ux, uy = dx / n, dy / n
    hx, hy = x2 - 9 * ux, y2 - 9 * uy
    left = (hx - 4.5 * uy, hy + 4.5 * ux); right = (hx + 4.5 * uy, hy - 4.5 * ux)
    return (f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{hx:.1f}" y2="{hy:.1f}" stroke="{color}" stroke-width="{width}" opacity="{opacity}"/>'
            f'<polygon points="{x2:.1f},{y2:.1f} {left[0]:.1f},{left[1]:.1f} {right[0]:.1f},{right[1]:.1f}" fill="{color}" opacity="{opacity}"/>')
# latitude circle split into front / back halves
front, back = [], []
for k in range(0, 361, 3):
    ph = math.radians(k); x, y, d = proj(pt(TH0, ph))
    (front if d >= 0 else back).append((x, y, k))
def polyline(points):
    return ' '.join(f'{x:.1f},{y:.1f}' for x, y, _ in points)
# split into contiguous runs
def runs(points):
    out, cur = [], []
    for p in points:
        if cur and p[2] - cur[-1][2] > 3:
            out.append(cur); cur = []
        cur.append(p)
    if cur: out.append(cur)
    return out
# cap (shaded) = filled latitude ellipse region approximated by polygon of the circle
cap = ' '.join(f'{proj(pt(TH0, math.radians(k)))[0]:.1f},{proj(pt(TH0, math.radians(k)))[1]:.1f}' for k in range(0, 360, 4))
np_x, np_y, _ = proj((0, 0, 1))
hol = 360 * (1 - C)
LABELS = {
 'en': dict(title='PARALLEL TRANSPORT ON A LATITUDE', start='start', end='after one loop',
            th='θ₀ = 50°', law='∇<tspan dy="5" font-size="11">γ′</tspan><tspan dy="-5"> V = 0</tspan>', rot=f'turned by {hol:.0f}°', area='= area of the cap', eq='2π(1 − cos θ₀)',
            note='equator: no turn · pole: full turn'),
 'sr': dict(title='ПАРАЛЕЛНИ ПРЕНОС ДУЖ ПАРАЛЕЛЕ', start='почетак', end='после једног круга',
            th='θ₀ = 50°', law='∇<tspan dy="5" font-size="11">γ′</tspan><tspan dy="-5"> V = 0</tspan>', rot=f'заокренут за {hol:.0f}°', area='= површина капе', eq='2π(1 − cos θ₀)',
            note='екватор: без окрета · пол: пун окрет'),
}
for lang, T in LABELS.items():
    parts = []
    parts.append('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
    parts.append(f'  <text x="24" y="32" fill="#94a3b8" font-family="\'Inter\', sans-serif" font-size="12" font-weight="bold">{T["title"]}</text>')
    parts.append(f'  <circle cx="{CX}" cy="{CY}" r="{R}" stroke="rgba(56,189,248,0.55)" stroke-width="2" fill="rgba(56,189,248,0.06)"/>')
    parts.append(f'  <polygon points="{cap}" fill="rgba(168,85,247,0.22)"/>')
    for r_ in runs(back):
        parts.append(f'  <polyline points="{polyline(r_)}" fill="none" stroke="#fbbf24" stroke-width="1.5" stroke-dasharray="4 4" opacity="0.55"/>')
    for r_ in runs(front):
        parts.append(f'  <polyline points="{polyline(r_)}" fill="none" stroke="#fbbf24" stroke-width="2.5"/>')
    parts.append(f'  <circle cx="{np_x:.1f}" cy="{np_y:.1f}" r="3" fill="#e2e8f0"/>')
    for k in range(45, 360, 45):
        ph = math.radians(k); d = proj(pt(TH0, ph))[2]
        parts.append('  ' + arrow(ph, '#e2e8f0', 2, opacity=1.0 if d >= 0 else 0.35))
    parts.append('  ' + arrow(0.0, '#38bdf8', 3))
    parts.append('  ' + arrow(2 * math.pi, '#f472b6', 3))
    sx, sy, _ = proj(pt(TH0, 0.0))
    parts.append(f'  <circle cx="{sx:.1f}" cy="{sy:.1f}" r="4" fill="#fbbf24"/>')
    parts.append(f'  <text x="{CX}" y="{np_y + 34:.1f}" fill="#e9d5ff" font-family="\'Inter\', sans-serif" font-size="12" font-weight="bold" text-anchor="middle">{T["th"]}</text>')
    # legend / formulas on the right
    x0 = 330
    parts.append(f'  <text x="{x0}" y="78" fill="#fbbf24" font-family="\'Inter\', sans-serif" font-size="15" font-weight="bold">{T["law"]}</text>')
    parts.append(f'  <line x1="{x0}" y1="104" x2="{x0 + 26}" y2="104" stroke="#38bdf8" stroke-width="3"/>')
    parts.append(f'  <text x="{x0 + 34}" y="108" fill="#e2e8f0" font-family="\'Inter\', sans-serif" font-size="12">{T["start"]}</text>')
    parts.append(f'  <line x1="{x0}" y1="128" x2="{x0 + 26}" y2="128" stroke="#f472b6" stroke-width="3"/>')
    parts.append(f'  <text x="{x0 + 34}" y="132" fill="#e2e8f0" font-family="\'Inter\', sans-serif" font-size="12">{T["end"]}</text>')
    parts.append(f'  <rect x="{x0 - 8}" y="160" width="196" height="92" rx="12" fill="rgba(251,191,36,0.08)" stroke="rgba(251,191,36,0.45)"/>')
    parts.append(f'  <text x="{x0 + 90}" y="188" fill="#f472b6" font-family="\'Inter\', sans-serif" font-size="14" font-weight="bold" text-anchor="middle">{T["rot"]}</text>')
    parts.append(f'  <text x="{x0 + 90}" y="214" fill="#fbbf24" font-family="\'Inter\', sans-serif" font-size="14" text-anchor="middle">{T["eq"]}</text>')
    parts.append(f'  <text x="{x0 + 90}" y="238" fill="#e2e8f0" font-family="\'Inter\', sans-serif" font-size="12" text-anchor="middle">{T["area"]}</text>')
    parts.append(f'  <text x="{x0 + 90}" y="282" fill="#64748b" font-family="\'Inter\', sans-serif" font-size="10.5" text-anchor="middle">{T["note"]}</text>')
    parts.append('</svg>')
    (out / f'dg_covariant_riemann_{lang}.svg').write_text('\n'.join(parts), encoding='utf-8')
print('holonomy deg', round(hol, 2), 'cos', round(C, 4))
