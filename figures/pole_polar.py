"""Lesson `projective_geometry` second figure: pole and polar with respect to a circle (P outside, tangents, polar, inverse point)."""
import math, pathlib, sys
out = pathlib.Path(sys.argv[1])
CX, CY, R = 140.0, 172.0, 95.0
PX = 2.0                                  # pole P = (2, 0) in circle units
P = (CX + PX * R, CY)
mx = 1.0 / PX                             # polar x = 1/2, inverse point M
M = (CX + mx * R, CY)
ty = math.sqrt(1 - mx * mx)
T1 = (CX + mx * R, CY - ty * R); T2 = (CX + mx * R, CY + ty * R)
F = "font-family=\"'Inter', sans-serif\""
def ext(a, b, s): return (a[0] + s * (b[0] - a[0]), a[1] + s * (b[1] - a[1]))
L = {'en': dict(title='POLE AND POLAR', pole='P (pole)', polar='polar of P', law='polar of (p, q): px + qy = r²', inv='|OM| · |OP| = r²', hire='La Hire: Q on polar(P) ⇔ P on polar(Q)'),
     'sr': dict(title='ПОЛ И ПОЛАРА', pole='P (пол)', polar='полара тачке P', law='полара тачке (p, q): px + qy = r²', inv='|OM| · |OP| = r²', hire='Ла Ир: Q на полари P ⇔ P на полари Q')}
for lang, T in L.items():
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    s.append(f'  <circle cx="{CX}" cy="{CY}" r="{R}" fill="rgba(56,189,248,0.06)" stroke="#38bdf8" stroke-width="2"/>')
    # segment O-P (dashed) and tangents
    s.append(f'  <line x1="{CX}" y1="{CY}" x2="{P[0]:.1f}" y2="{P[1]:.1f}" stroke="#94a3b8" stroke-width="1.2" stroke-dasharray="5 4"/>')
    for T_ in (T1, T2):
        a = ext(P, T_, 1.18)
        s.append(f'  <line x1="{P[0]:.1f}" y1="{P[1]:.1f}" x2="{a[0]:.1f}" y2="{a[1]:.1f}" stroke="#e2e8f0" stroke-width="1.4"/>')
    # polar line through T1, T2
    s.append(f'  <line x1="{M[0]:.1f}" y1="44" x2="{M[0]:.1f}" y2="300" stroke="#fbbf24" stroke-width="2.4"/>')
    # right-angle mark at M
    s.append(f'  <polyline points="{M[0] + 9:.1f},{M[1]:.1f} {M[0] + 9:.1f},{M[1] - 9:.1f} {M[0]:.1f},{M[1] - 9:.1f}" fill="none" stroke="#fbbf24" stroke-width="1.2"/>')
    for V, c in ((T1, '#fbbf24'), (T2, '#fbbf24'), (M, '#fbbf24'), (P, '#f472b6'), ((CX, CY), '#e2e8f0')):
        s.append(f'  <circle cx="{V[0]:.1f}" cy="{V[1]:.1f}" r="4" fill="{c}"/>')
    s.append(f'  <text x="{CX - 14:.1f}" y="{CY + 16:.1f}" fill="#e2e8f0" {F} font-size="12" font-weight="bold">O</text>')
    s.append(f'  <text x="{M[0] + 6:.1f}" y="{M[1] + 16:.1f}" fill="#fbbf24" {F} font-size="12" font-weight="bold">M</text>')
    s.append(f'  <text x="{T1[0] + 8:.1f}" y="{T1[1] - 6:.1f}" fill="#fbbf24" {F} font-size="12" font-weight="bold">T₁</text>')
    s.append(f'  <text x="{T2[0] + 8:.1f}" y="{T2[1] + 16:.1f}" fill="#fbbf24" {F} font-size="12" font-weight="bold">T₂</text>')
    s.append(f'  <text x="{P[0] - 10:.1f}" y="{P[1] - 12:.1f}" fill="#f472b6" {F} font-size="12" font-weight="bold">{T["pole"]}</text>')
    s.append(f'  <text x="{M[0] + 6:.1f}" y="58" fill="#fbbf24" {F} font-size="11">{T["polar"]}</text>')
    x0 = 334
    s.append(f'  <rect x="{x0 - 10}" y="214" width="204" height="88" rx="10" fill="rgba(251,191,36,0.08)" stroke="rgba(251,191,36,0.45)"/>')
    s.append(f'  <text x="{x0}" y="236" fill="#fbbf24" {F} font-size="11" font-weight="bold">{T["law"]}</text>')
    s.append(f'  <text x="{x0}" y="260" fill="#e2e8f0" {F} font-size="11">{T["inv"]}</text>')
    s.append(f'  <text x="{x0}" y="284" fill="#e2e8f0" {F} font-size="10">{T["hire"]}</text>')
    s.append('</svg>')
    (out / f'projective_geometry_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print('T1', [round(v, 1) for v in T1], 'M', [round(v, 1) for v in M])
