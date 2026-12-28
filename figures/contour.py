"""SVG for lesson `residues_contours`: closing the contour in the upper half-plane for f(z) = 1/(1+z^2)."""
import pathlib, sys
out = pathlib.Path(sys.argv[1])
CX, CY, U, RR = 250, 214, 70, 170          # origin, unit length (px), arc radius (px)
F = "font-family=\"'Inter', sans-serif\""
L = {
 'en': dict(title='CLOSING THE CONTOUR', f='f(z) = 1 / (1 + z²)', inside='pole z = i (inside)', outside='pole z = −i (outside)',
            axis='real axis: −R … R', arc='arc: → 0 as R → ∞', res='Res(f, i) = 1/(2i)', result='∮ = 2πi · 1/(2i) = π'),
 'sr': dict(title='ЗАТВАРАЊЕ КОНТУРЕ', f='f(z) = 1 / (1 + z²)', inside='пол z = i (унутра)', outside='пол z = −i (споља)',
            axis='реална оса: −R … R', arc='лук: → 0 када R → ∞', res='Res(f, i) = 1/(2i)', result='∮ = 2πi · 1/(2i) = π'),
}
for lang, T in L.items():
    s = []
    s.append('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
    s.append(f'  <text x="24" y="32" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    s.append(f'  <text x="24" y="52" fill="#e2e8f0" {F} font-size="12">{T["f"]}</text>')
    # axes
    s.append(f'  <line x1="40" y1="{CY}" x2="470" y2="{CY}" stroke="#64748b" stroke-width="1.2"/>')
    s.append(f'  <line x1="{CX}" y1="304" x2="{CX}" y2="30" stroke="#64748b" stroke-width="1.2"/>')
    s.append(f'  <text x="472" y="{CY + 4}" fill="#64748b" {F} font-size="11">Re</text>')
    s.append(f'  <text x="{CX + 6}" y="34" fill="#64748b" {F} font-size="11">Im</text>')
    # shaded inside of the contour
    s.append(f'  <path d="M {CX - RR} {CY} L {CX + RR} {CY} A {RR} {RR} 0 0 0 {CX - RR} {CY} Z" fill="rgba(56,189,248,0.07)"/>')
    # contour: real segment + arc
    s.append(f'  <line x1="{CX - RR}" y1="{CY}" x2="{CX + RR}" y2="{CY}" stroke="#38bdf8" stroke-width="3"/>')
    s.append(f'  <path d="M {CX + RR} {CY} A {RR} {RR} 0 0 0 {CX - RR} {CY}" fill="none" stroke="#fbbf24" stroke-width="2.5"/>')
    # direction arrows
    s.append(f'  <polygon points="{CX - 60},{CY} {CX - 72},{CY - 6} {CX - 72},{CY + 6}" fill="#38bdf8"/>')
    s.append(f'  <polygon points="{CX - 10},{CY - RR} {CX + 2},{CY - RR - 6} {CX + 2},{CY - RR + 6}" fill="#fbbf24"/>')
    # poles
    s.append(f'  <circle cx="{CX}" cy="{CY - U}" r="5" fill="#f472b6"/>')
    s.append(f'  <circle cx="{CX}" cy="{CY + U}" r="5" fill="none" stroke="#f472b6" stroke-width="2"/>')
    s.append(f'  <text x="{CX + 10}" y="{CY - U + 4}" fill="#f472b6" {F} font-size="12" font-weight="bold">{T["inside"]}</text>')
    s.append(f'  <text x="{CX - 10}" y="{CY + U + 4}" fill="#f9a8d4" {F} font-size="11" text-anchor="end">{T["outside"]}</text>')
    # labels for the pieces
    s.append(f'  <text x="{CX - RR}" y="{CY + 20}" fill="#38bdf8" {F} font-size="11">{T["axis"]}</text>')
    s.append(f'  <text x="{CX + 128}" y="{CY - RR + 6}" fill="#fbbf24" {F} font-size="11">{T["arc"]}</text>')
    # result box
    s.append('  <rect x="330" y="246" width="196" height="58" rx="10" fill="rgba(251,191,36,0.08)" stroke="rgba(251,191,36,0.45)"/>')
    s.append(f'  <text x="428" y="268" fill="#e2e8f0" {F} font-size="11.5" text-anchor="middle">{T["res"]}</text>')
    s.append(f'  <text x="428" y="292" fill="#fbbf24" {F} font-size="14" font-weight="bold" text-anchor="middle">{T["result"]}</text>')
    s.append('</svg>')
    (out / f'residues_contours_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print('ok')
