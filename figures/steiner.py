"""Lesson `dg_variations_willmore` figure: soap films between plates compute the Steiner tree of a square (computed coordinates)."""
import math, pathlib, sys
OUT = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path.cwd()
S = 150.0                                   # square side in px
def square(ox, oy):
    return [(ox, oy), (ox + S, oy), (ox + S, oy + S), (ox, oy + S)]
x0 = 1 / (2 * math.sqrt(3))                 # Steiner points at (x0, 1/2) and (1 - x0, 1/2) of the unit square
steiner_len = 1 + math.sqrt(3)
diag_len = 2 * math.sqrt(2)
F = "font-family=\"'Inter', sans-serif\""
L = {'en': dict(title='SOAP FILMS FIND SHORTEST NETWORKS', diag='diagonals: 2√2 ≈ 2.828', st='soap film: 1 + √3 ≈ 2.732', ang='three films meet at 120°'),
     'sr': dict(title='ОПНЕ ОД САПУНИЦЕ НАЛАЗЕ НАЈКРАЋЕ МРЕЖЕ', diag='дијагонале: 2√2 ≈ 2,828', st='опна: 1 + √3 ≈ 2,732', ang='три опне се сусрећу под 120°')}
for lang, T in L.items():
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    for k, (ox, oy) in enumerate(((60.0, 75.0), (330.0, 75.0))):
        sq = square(ox, oy)
        s.append(f'  <rect x="{ox}" y="{oy}" width="{S}" height="{S}" fill="none" stroke="#334155" stroke-width="1.2" stroke-dasharray="4 4"/>')
        if k == 0:
            for a, b in ((sq[0], sq[2]), (sq[1], sq[3])):
                s.append(f'  <line x1="{a[0]:.1f}" y1="{a[1]:.1f}" x2="{b[0]:.1f}" y2="{b[1]:.1f}" stroke="#94a3b8" stroke-width="3"/>')
            label, colour = T['diag'], '#94a3b8'
        else:
            p1 = (ox + x0 * S, oy + S / 2); p2 = (ox + (1 - x0) * S, oy + S / 2)
            segs = [(sq[0], p1), (sq[3], p1), (p1, p2), (sq[1], p2), (sq[2], p2)]
            for a, b in segs:
                s.append(f'  <line x1="{a[0]:.1f}" y1="{a[1]:.1f}" x2="{b[0]:.1f}" y2="{b[1]:.1f}" stroke="#38bdf8" stroke-width="3"/>')
            for p in (p1, p2):
                s.append(f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="4.5" fill="#fbbf24"/>')
            # 120-degree arc marks at the left Steiner point
            r = 16
            for a0 in (0, 120, 240):
                a1 = math.radians(a0 + 12); a2 = math.radians(a0 + 108)
                xa, ya = p1[0] + r * math.cos(a1), p1[1] - r * math.sin(a1)
                xb, yb = p1[0] + r * math.cos(a2), p1[1] - r * math.sin(a2)
                s.append(f'  <path d="M {xa:.1f} {ya:.1f} A {r} {r} 0 0 0 {xb:.1f} {yb:.1f}" fill="none" stroke="#fbbf24" stroke-width="1.2"/>')
            label, colour = T['st'], '#38bdf8'
        for (x, y) in sq:
            s.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="5" fill="#f472b6"/>')
        s.append(f'  <text x="{ox + S / 2:.1f}" y="{oy + S + 34:.1f}" fill="{colour}" {F} font-size="12" font-weight="bold" text-anchor="middle">{label}</text>')
    s.append(f'  <text x="{330 + S / 2:.1f}" y="{75 + S + 54:.1f}" fill="#fbbf24" {F} font-size="11" text-anchor="middle">{T["ang"]}</text>')
    s.append('</svg>')
    (OUT / f'dg_variations_willmore_steiner_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print('Steiner length', round(steiner_len, 4), 'diagonals', round(diag_len, 4), 'x0', round(x0, 4))
