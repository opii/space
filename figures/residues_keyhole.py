#!/usr/bin/env python3
"""Figure of lesson `residues_contours`, section 4: the keyhole contour and the branch L of the logarithm.

    python3 figures/residues_keyhole.py <out_dir>

writes residues_keyhole_en.svg and residues_keyhole_sr.svg. Every coordinate is computed; the script
also checks numerically the integrals that the section computes by residues.
"""
import cmath
import math
import sys

# ---------------------------------------------------------------- numerical checks of the text
def integral(g, n=200000, lo=-40.0, hi=40.0):
    """int_0^oo g(x) dx with x = e^u, by the midpoint rule."""
    h = (hi - lo) / n
    s = 0.0
    for k in range(n):
        x = math.exp(lo + (k + 0.5) * h)
        s += g(x) * x
    return s * h


def L(z):
    """The branch ln|z| + i*phi with 0 < phi < 2*pi."""
    phi = cmath.phase(z)
    if phi <= 0:
        phi += 2 * math.pi
    return math.log(abs(z)) + 1j * phi


def checks():
    a = 2.0
    # residues of 1/(z^2 + a^2) at +-ia
    r_up, r_dn = 1 / (2j * a), -1 / (2j * a)
    s1 = r_up * L(1j * a) + r_dn * L(-1j * a)
    s2 = r_up * L(1j * a) ** 2 + r_dn * L(-1j * a) ** 2
    j0 = integral(lambda x: 1 / (x * x + a * a))
    j1 = integral(lambda x: math.log(x) / (x * x + a * a))
    assert abs(j0 - math.pi / (2 * a)) < 1e-7 and abs(-s1 - j0) < 1e-7
    assert abs(j1 - math.pi * math.log(a) / (2 * a)) < 1e-7
    assert abs(-s2.real / 2 - j1) < 1e-7 and abs(-s2.imag / (2 * math.pi) - j0) < 1e-7
    # 1/(1 + x^3)
    poles = [cmath.exp(1j * math.pi / 3), -1 + 0j, cmath.exp(5j * math.pi / 3)]
    s3 = sum(L(z) / (3 * z * z) for z in poles)
    j3 = integral(lambda x: 1 / (1 + x ** 3))
    assert abs(j3 - 2 * math.pi / (3 * math.sqrt(3))) < 1e-7 and abs(-s3 - j3) < 1e-7
    # x^(alpha - 1)/(1 + x)
    al = 1 / 3
    j4 = integral(lambda x: x ** (al - 1) / (1 + x), n=400000, lo=-90.0, hi=90.0)
    assert abs(j4 - math.pi / math.sin(math.pi * al)) < 1e-6
    # ln^2 x/(1 + x^2)
    s5 = (1 / 2j) * L(1j) ** 3 - (1 / 2j) * L(-1j) ** 3
    assert abs(s5 - 13 * math.pi ** 3 / 8) < 1e-9
    j5 = integral(lambda x: math.log(x) ** 2 / (1 + x * x))
    assert abs(j5 - math.pi ** 3 / 8) < 1e-6
    return j0, j1, j3


# ---------------------------------------------------------------- the figure
TXT = {
    'en': dict(title='THE KEYHOLE CONTOUR', sub='branch L(z) = ln|z| + iφ,  0 &lt; φ &lt; 2π',
               up='upper bank: L = ln x', dn='lower bank: L = ln x + 2πi', cut='cut',
               big='big circle → 0', small='small circle → 0',
               p1='z = ia:  φ = π/2', p2='z = −ia:  φ = 3π/2',
               b1='jump across the cut', b2='L: −2πi', b3='L²: −4πi ln x + 4π²'),
    'sr': dict(title='КОНТУРА „КЉУЧАОНИЦА“', sub='грана L(z) = ln|z| + iφ,  0 &lt; φ &lt; 2π',
               up='горња обала: L = ln x', dn='доња обала: L = ln x + 2πi', cut="рез",
               big='велики круг → 0', small='мали круг → 0',
               p1='z = ia:  φ = π/2', p2='z = −ia:  φ = 3π/2',
               b1='скок преко засека', b2='L: −2πi', b3='L²: −4πi ln x + 4π²'),
}
F = "font-family=\"'Inter', sans-serif\""


def svg(lang):
    t = TXT[lang]
    cx, cy, R, r, gap = 190.0, 172.0, 122.0, 13.0, 7.0
    d_big, d_small = math.asin(gap / R), math.asin(gap / r)

    def pt(rad, ang):
        return cx + rad * math.cos(ang), cy - rad * math.sin(ang)

    a1, a2 = pt(r, d_small), pt(R, d_big)                    # upper bank, outwards
    b1, b2 = pt(R, 2 * math.pi - d_big), pt(r, 2 * math.pi - d_small)   # lower bank, inwards
    path = (f'M {a1[0]:.1f} {a1[1]:.1f} L {a2[0]:.1f} {a2[1]:.1f} '
            f'A {R:.0f} {R:.0f} 0 1 0 {b1[0]:.1f} {b1[1]:.1f} '
            f'L {b2[0]:.1f} {b2[1]:.1f} '
            f'A {r:.0f} {r:.0f} 0 1 1 {a1[0]:.1f} {a1[1]:.1f} Z')
    o = []
    o.append('<div style="text-align: center; margin: 2rem 0;">')
    o.append('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
             'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
             'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
    o.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{t["title"]}</text>')
    o.append(f'  <text x="516" y="30" fill="#e2e8f0" {F} font-size="12" text-anchor="end">{t["sub"]}</text>')
    o.append(f'  <line x1="40" y1="{cy:.0f}" x2="{cx:.0f}" y2="{cy:.0f}" stroke="#64748b" stroke-width="1.2"/>')
    o.append(f'  <line x1="{cx:.0f}" y1="304" x2="{cx:.0f}" y2="40" stroke="#64748b" stroke-width="1.2"/>')
    o.append(f'  <path d="{path}" fill="rgba(56,189,248,0.07)" stroke="none"/>')
    # the cut
    o.append(f'  <line x1="{cx:.0f}" y1="{cy:.0f}" x2="350" y2="{cy:.0f}" stroke="#f472b6" stroke-width="2.5" stroke-dasharray="6 4"/>')
    o.append(f'  <text x="340" y="{cy + 22:.0f}" fill="#f472b6" {F} font-size="11">{t["cut"]}</text>')
    # the contour
    o.append(f'  <path d="{path}" fill="none" stroke="#38bdf8" stroke-width="2.4"/>')
    # arrows: upper bank (to the right), lower bank (to the left), big circle (counter-clockwise at the top)
    ux, uy = pt(70, 0)[0], cy - gap
    o.append(f'  <polygon points="{ux + 7:.1f},{uy:.1f} {ux - 5:.1f},{uy - 5:.1f} {ux - 5:.1f},{uy + 5:.1f}" fill="#38bdf8"/>')
    lx, ly = pt(70, 0)[0], cy + gap
    o.append(f'  <polygon points="{lx - 7:.1f},{ly:.1f} {lx + 5:.1f},{ly - 5:.1f} {lx + 5:.1f},{ly + 5:.1f}" fill="#38bdf8"/>')
    tx, ty = pt(R, math.pi / 2)
    o.append(f'  <polygon points="{tx - 7:.1f},{ty:.1f} {tx + 5:.1f},{ty - 5:.1f} {tx + 5:.1f},{ty + 5:.1f}" fill="#38bdf8"/>')
    # poles at +-ia, a = 0.45 R
    for sgn, key in ((1, 'p1'), (-1, 'p2')):
        px, py = pt(0.45 * R, sgn * math.pi / 2)
        o.append(f'  <circle cx="{px:.1f}" cy="{py:.1f}" r="5" fill="#fbbf24"/>')
        o.append(f'  <text x="{px - 10:.1f}" y="{py + 4:.1f}" fill="#fbbf24" {F} font-size="11" text-anchor="end">{t[key]}</text>')
    # angle arcs for phi
    for ang, col in ((math.pi / 2, '#a855f7'), (3 * math.pi / 2, '#a855f7')):
        e = pt(30, ang)
        s0 = pt(30, 0.25)
        large = 1 if ang > math.pi else 0
        o.append(f'  <path d="M {s0[0]:.1f} {s0[1]:.1f} A 30 30 0 {large} 0 {e[0]:.1f} {e[1]:.1f}" fill="none" stroke="{col}" stroke-width="1.3" opacity="{0.9 if large == 0 else 0.55}"/>')
    # labels of the banks
    o.append(f'  <text x="352" y="{cy - 12:.0f}" fill="#e2e8f0" {F} font-size="11.5">{t["up"]}</text>')
    o.append(f'  <text x="352" y="{cy + 44:.0f}" fill="#e2e8f0" {F} font-size="11.5">{t["dn"]}</text>')
    o.append(f'  <line x1="348" y1="{cy - 16:.0f}" x2="300" y2="{cy - gap - 2:.0f}" stroke="#94a3b8" stroke-width="0.8"/>')
    o.append(f'  <line x1="348" y1="{cy + 40:.0f}" x2="300" y2="{cy + gap + 2:.0f}" stroke="#94a3b8" stroke-width="0.8"/>')
    o.append(f'  <text x="{pt(R, 2.2)[0] - 6:.1f}" y="{pt(R, 2.2)[1] - 6:.1f}" fill="#94a3b8" {F} font-size="11" text-anchor="end">{t["big"]}</text>')
    o.append(f'  <text x="{cx - 18:.0f}" y="{cy + 30:.0f}" fill="#94a3b8" {F} font-size="10.5" text-anchor="end">{t["small"]}</text>')
    # the box
    o.append('  <rect x="352" y="232" width="170" height="68" rx="10" fill="rgba(251,191,36,0.08)" stroke="rgba(251,191,36,0.45)"/>')
    o.append(f'  <text x="437" y="251" fill="#94a3b8" {F} font-size="11" text-anchor="middle">{t["b1"]}</text>')
    o.append(f'  <text x="437" y="270" fill="#e2e8f0" {F} font-size="12" text-anchor="middle">{t["b2"]}</text>')
    o.append(f'  <text x="437" y="289" fill="#fbbf24" {F} font-size="12" font-weight="bold" text-anchor="middle">{t["b3"]}</text>')
    o.append('</svg>')
    o.append('</div>')
    return '\n'.join(o) + '\n'


def main():
    out = sys.argv[1] if len(sys.argv) > 1 else '.'
    j0, j1, j3 = checks()
    for lang in ('en', 'sr'):
        with open(f'{out}/residues_keyhole_{lang}.svg', 'w', encoding='utf-8') as fh:
            fh.write(svg(lang))
    print(f'checks passed: J0 = {j0:.6f}, J1 = {j1:.6f} (a = 2), int dx/(1+x^3) = {j3:.6f}')


if __name__ == '__main__':
    main()
