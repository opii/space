"""Generate all 6 computed bilingual SVG figures (EN and SR) for the lessons of the Lučić reading (`ehg_map` to `ehg_exponential_map_curvatures`),
a guided reading of Zoran Lučić, 'Euklidska i hiperbolička geometrija' + Riemannian synthesis.
Usage: python3 figures/ehg_figs.py <out_dir>
"""
import math
import pathlib
import sys

OUT = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path.cwd()
F = "font-family=\"'Inter', sans-serif\""


def svg_open():
    return '<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">'


def arrow_svg(x1, y1, x2, y2, color, width=2.0, head=7.0, wing=3.5, opacity=1.0):
    dx, dy = x2 - x1, y2 - y1
    n = math.hypot(dx, dy) or 1.0
    ux, uy = dx / n, dy / n
    hx, hy = x2 - head * ux, y2 - head * uy
    lx, ly = hx - wing * uy, hy + wing * ux
    rx, ry = hx + wing * uy, hy - wing * ux
    return (f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{hx:.1f}" y2="{hy:.1f}" stroke="{color}" stroke-width="{width}" opacity="{opacity}"/>'
            f'<polygon points="{x2:.1f},{y2:.1f} {lx:.1f},{ly:.1f} {rx:.1f},{ry:.1f}" fill="{color}" opacity="{opacity}"/>')


def make_fig_1():
    L = {
        'en': dict(
            title='ARCHITECTURE OF AXIOMATIC GEOMETRY (LUČIĆ: 5 GROUPS)',
            g1='I · Incidence', g1s='points, lines, planes',
            g2='II · Order B(A,B,C)', g2s='betweenness &amp; Pasch',
            g3='III · Congruence', g3s='(A,B) ≅ (C,D), reflections',
            g4='IV · Continuity', g4s='Archimedes &amp; Cantor',
            sph='Spherical S² / Elliptic ℝP²', sphs='K = +1 · closed lines (drops I3 / II)',
            abs_t='ABSOLUTE GEOMETRY (Bolyai, 1832)',
            abs_s='pencils &amp; bundles · Saccheri · Legendre: σ(△) ≤ π · angle Π(d)',
            ve='VE · Playfair (Euclidean)', ves='K = 0 · 1 parallel · σ(△) = π',
            vl='VL · Lobachevsky (Hyperbolic)', vls='K = −1 · ≥ 2 parallels · horosphere K = 0'
        ),
        'sr': dict(
            title='АРХИТЕКТУРА АКСИОМАТСКЕ ГЕОМЕТРИЈЕ (ЛУЧИЋ: 5 ГРУПА)',
            g1='I · Припадање', g1s='тачке, праве, равни',
            g2='II · Распоред B(A,B,C)', g2s='између и Пашова акс.',
            g3='III · Подударност', g3s='(A,B) ≅ (C,D), рефлексије',
            g4='IV · Непрекидност', g4s='Архимед и Кантор',
            sph='Сферна S² / Елиптичка ℝP²', sphs='K = +1 · затворене праве (падају I3 / II)',
            abs_t='АПСОЛУТНА ГЕОМЕТРИЈА (Бољај, 1832)',
            abs_s='праменови и снопови · Сакери · Лежандр: σ(△) ≤ π · угао Π(d)',
            ve='VE · Плејфер (Еуклидска)', ves='K = 0 · 1 паралела · σ(△) = π',
            vl='VL · Лобачевски (Хиперболичка)', vls='K = −1 · ≥ 2 паралеле · орисфера K = 0'
        ),
    }
    boxes = [(18, 'g1', 'g1s', '#38bdf8'), (147, 'g2', 'g2s', '#38bdf8'),
             (276, 'g3', 'g3s', '#a855f7'), (405, 'g4', 'g4s', '#a855f7')]
    for lang, T in L.items():
        s = [svg_open()]
        s.append(f'  <text x="20" y="27" fill="#94a3b8" {F} font-size="11.2" font-weight="bold">{T["title"]}</text>')
        for bx, k1, k2, col in boxes:
            s.append(f'  <rect x="{bx}" y="44" width="117" height="44" rx="9" fill="rgba(56,189,248,0.07)" stroke="{col}" stroke-width="1.5"/>')
            s.append(f'  <text x="{bx + 58.5:.1f}" y="62" fill="{col}" {F} font-size="10.2" font-weight="bold" text-anchor="middle">{T[k1]}</text>')
            s.append(f'  <text x="{bx + 58.5:.1f}" y="78" fill="#cbd5e1" {F} font-size="8.8" text-anchor="middle">{T[k2]}</text>')
            s.append('  ' + arrow_svg(bx + 58.5, 88, 295, 146, col, 1.5, 6.0, 3.0, 0.7))
        # Early branch off I & II to Spherical / Elliptic (K = +1)
        s.append('  ' + arrow_svg(135, 88, 108, 128, '#f472b6', 1.8, 6.5, 3.2))
        s.append('  <rect x="18" y="130" width="184" height="48" rx="10" fill="rgba(244,114,182,0.10)" stroke="#f472b6" stroke-width="1.6" stroke-dasharray="4 3"/>')
        s.append(f'  <text x="110" y="150" fill="#f472b6" {F} font-size="10.2" font-weight="bold" text-anchor="middle">{T["sph"]}</text>')
        s.append(f'  <text x="110" y="167" fill="#e2e8f0" {F} font-size="8.5" text-anchor="middle">{T["sphs"]}</text>')
        # Absolute geometry central trunk
        s.append('  <rect x="214" y="146" width="308" height="54" rx="11" fill="rgba(56,189,248,0.11)" stroke="#38bdf8" stroke-width="2"/>')
        s.append(f'  <text x="368" y="168" fill="#e2e8f0" {F} font-size="11" font-weight="bold" text-anchor="middle">{T["abs_t"]}</text>')
        s.append(f'  <text x="368" y="187" fill="#94a3b8" {F} font-size="9" text-anchor="middle">{T["abs_s"]}</text>')
        # Branches VE and VL
        s.append('  ' + arrow_svg(315, 200, 150, 244, '#38bdf8', 2.2, 7.0, 3.5))
        s.append('  ' + arrow_svg(415, 200, 395, 244, '#fbbf24', 2.2, 7.0, 3.5))
        s.append('  <rect x="22" y="246" width="236" height="54" rx="11" fill="rgba(56,189,248,0.10)" stroke="#38bdf8" stroke-width="1.8"/>')
        s.append(f'  <text x="140" y="268" fill="#38bdf8" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["ve"]}</text>')
        s.append(f'  <text x="140" y="287" fill="#e2e8f0" {F} font-size="9.2" text-anchor="middle">{T["ves"]}</text>')
        s.append('  <rect x="274" y="246" width="248" height="54" rx="11" fill="rgba(251,191,36,0.10)" stroke="#fbbf24" stroke-width="1.8"/>')
        s.append(f'  <text x="398" y="268" fill="#fbbf24" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["vl"]}</text>')
        s.append(f'  <text x="398" y="287" fill="#e2e8f0" {F} font-size="9.2" text-anchor="middle">{T["vls"]}</text>')
        s.append('</svg>')
        (OUT / f'ehg_map_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


def make_fig_2():
    L = {
        'en': dict(
            title='PASCH SEPARATION (AXIOM II6) VS SPHERICAL GEOMETRY (K = +1)',
            lh='Linear order &amp; Pasch (K ≤ 0)',
            lsub='line p cuts AB at R ⇒ must exit AC or BC',
            hp1='half-plane π⁺', hp2='half-plane π⁻',
            rh='Sphere S² (K = +1): why I3 &amp; II fail',
            rsub='antipodes N, S share ∞ lines · closed cyclic order',
            cap='local cap r &lt; πR/2: order holds'
        ),
        'sr': dict(
            title='ПАШОВО РАЗДВАЈАЊЕ (АКСИОМА II6) НАСПРАМ СФЕРЕ (K = +1)',
            lh='Линеарни поредак и Паш (K ≤ 0)',
            lsub='права p сече AB у R ⇒ мора сећи AC или BC',
            hp1='полураван π⁺', hp2='полураван π⁻',
            rh='Сфера S² (K = +1): пад аксиома I3 и II',
            rsub='антиподи N, S деле ∞ правих · затворен циклични ред',
            cap='локална капа r &lt; πR/2: поредак важи'
        ),
    }
    # Left triangle A, B, C and Pasch line p
    A, B, C = (115.0, 86.0), (52.0, 236.0), (222.0, 224.0)
    p1, p2 = (30.0, 148.0), (248.0, 198.0)

    def seg_inter(u1, u2, v1, v2):
        x1, y1 = u1; x2, y2 = u2; x3, y3 = v1; x4, y4 = v2
        den = (x1 - x2) * (y3 - y4) - (y1 - y2) * (x3 - x4)
        t = ((x1 - x3) * (y3 - y4) - (y1 - y3) * (x3 - x4)) / den
        return (x1 + t * (x2 - x1), y1 + t * (y2 - y1))

    Q = seg_inter(A, B, p1, p2)
    P = seg_inter(A, C, p1, p2)

    # Right sphere S^2 projection
    scx, scy, sr = 404.0, 170.0, 86.0
    el = math.radians(24)

    def sproj(th, ph):
        x = math.sin(th) * math.cos(ph)
        y = math.sin(th) * math.sin(ph)
        z = math.cos(th)
        sx = scx + sr * y
        sy = scy - sr * (z * math.cos(el) - x * math.sin(el))
        d = x * math.cos(el) + z * math.sin(el)
        return sx, sy, d

    for lang, T in L.items():
        s = [svg_open()]
        s.append(f'  <text x="20" y="27" fill="#94a3b8" {F} font-size="11.2" font-weight="bold">{T["title"]}</text>')
        s.append('  <line x1="268" y1="42" x2="268" y2="304" stroke="rgba(148,163,184,0.22)" stroke-width="1.2"/>')
        s.append(f'  <text x="136" y="50" fill="#38bdf8" {F} font-size="11" font-weight="bold" text-anchor="middle">{T["lh"]}</text>')
        s.append(f'  <text x="136" y="300" fill="#94a3b8" {F} font-size="9.2" text-anchor="middle">{T["lsub"]}</text>')
        # Half-plane tint & triangle
        s.append(f'  <polygon points="{A[0]:.1f},{A[1]:.1f} {B[0]:.1f},{B[1]:.1f} {C[0]:.1f},{C[1]:.1f}" fill="rgba(56,189,248,0.12)" stroke="#38bdf8" stroke-width="2.2"/>')
        s.append(f'  <line x1="{p1[0]:.1f}" y1="{p1[1]:.1f}" x2="{p2[0]:.1f}" y2="{p2[1]:.1f}" stroke="#fbbf24" stroke-width="2.5"/>')
        for pt_xy, col, lbl, dx, dy in ((A, '#38bdf8', 'A', -4, -9), (B, '#38bdf8', 'B', -14, 12),
                                        (C, '#38bdf8', 'C', 8, 12), (Q, '#f472b6', 'R', -15, -6), (P, '#f472b6', 'Q', 8, -6)):
            s.append(f'  <circle cx="{pt_xy[0]:.1f}" cy="{pt_xy[1]:.1f}" r="4.2" fill="{col}"/>')
            s.append(f'  <text x="{pt_xy[0]+dx:.1f}" y="{pt_xy[1]+dy:.1f}" fill="{col}" {F} font-size="11" font-weight="bold">{lbl}</text>')
        s.append(f'  <text x="236" y="186" fill="#fbbf24" {F} font-size="11" font-weight="bold">p</text>')
        s.append(f'  <text x="196" y="114" fill="#94a3b8" {F} font-size="9.8">{T["hp1"]}</text>')
        s.append(f'  <text x="122" y="264" fill="#94a3b8" {F} font-size="9.8">{T["hp2"]}</text>')

        # Right panel: Sphere S^2
        s.append(f'  <text x="404" y="50" fill="#f472b6" {F} font-size="11" font-weight="bold" text-anchor="middle">{T["rh"]}</text>')
        s.append(f'  <text x="404" y="300" fill="#94a3b8" {F} font-size="9.0" text-anchor="middle">{T["rsub"]}</text>')
        s.append(f'  <circle cx="{scx:.1f}" cy="{scy:.1f}" r="{sr:.1f}" fill="rgba(244,114,182,0.06)" stroke="rgba(226,232,240,0.45)" stroke-width="1.6"/>')
        # Shaded local convex cap (theta <= 42 deg around N)
        cap_pts = ' '.join(f'{sproj(math.radians(42), math.radians(k))[0]:.1f},{sproj(math.radians(42), math.radians(k))[1]:.1f}' for k in range(0, 360, 8))
        s.append(f'  <polygon points="{cap_pts}" fill="rgba(56,189,248,0.20)" stroke="#38bdf8" stroke-width="1.2" stroke-dasharray="3 2"/>')
        # Three great-circle meridians meeting at BOTH N and S (violating I3!)
        for ph_deg, col in ((-55, '#f472b6'), (-12, '#a855f7'), (38, '#f472b6')):
            ph = math.radians(ph_deg)
            front_m = [sproj(math.radians(t), ph) for t in range(0, 181, 5)]
            pts = ' '.join(f'{x:.1f},{y:.1f}' for x, y, _ in front_m)
            s.append(f'  <polyline points="{pts}" fill="none" stroke="{col}" stroke-width="2"/>')
        # Closed equatorial geodesic (violating II3-II4)
        eq_f = [sproj(math.pi / 2, math.radians(k)) for k in range(-90, 91, 5)]
        eq_b = [sproj(math.pi / 2, math.radians(k)) for k in range(90, 271, 5)]
        s.append(f'  <polyline points="{" ".join(f"{x:.1f},{y:.1f}" for x,y,_ in eq_b)}" fill="none" stroke="#fbbf24" stroke-width="1.4" stroke-dasharray="4 4" opacity="0.5"/>')
        s.append(f'  <polyline points="{" ".join(f"{x:.1f},{y:.1f}" for x,y,_ in eq_f)}" fill="none" stroke="#fbbf24" stroke-width="2.3"/>')
        nx, ny, _ = sproj(0, 0)
        sx_p, sy_p, _ = sproj(math.pi, 0)
        s.append(f'  <circle cx="{nx:.1f}" cy="{ny:.1f}" r="4.5" fill="#fbbf24"/>')
        s.append(f'  <text x="{nx + 8:.1f}" y="{ny - 4:.1f}" fill="#fbbf24" {F} font-size="11" font-weight="bold">N</text>')
        s.append(f'  <circle cx="{sx_p:.1f}" cy="{sy_p:.1f}" r="4.5" fill="#fbbf24"/>')
        s.append(f'  <text x="{sx_p + 8:.1f}" y="{sy_p + 12:.1f}" fill="#fbbf24" {F} font-size="11" font-weight="bold">S</text>')
        s.append(f'  <text x="404" y="74" fill="#38bdf8" {F} font-size="9.5" text-anchor="middle">{T["cap"]}</text>')
        s.append('</svg>')
        (OUT / f'ehg_order_topology_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


def poincare_geodesic_arc(cx, cy, R, a1, a2, n=40):
    """Exact orthogonal circular arc in Poincaré disk of radius R between boundary angles a1, a2."""
    da = (a2 - a1)
    # Normalize da to (-pi, pi)
    while da <= -math.pi:
        da += 2 * math.pi
    while da > math.pi:
        da -= 2 * math.pi
    if abs(abs(da) - math.pi) < 1e-4:
        x1, y1 = cx + R * math.cos(a1), cy - R * math.sin(a1)
        x2, y2 = cx + R * math.cos(a2), cy - R * math.sin(a2)
        return f'{x1:.1f},{y1:.1f} {x2:.1f},{y2:.1f}'
    mid = a1 + 0.5 * da
    sec = 1.0 / math.cos(0.5 * da)
    rc = R * abs(math.tan(0.5 * da))
    ocx = cx + R * sec * math.cos(mid)
    ocy = cy - R * sec * math.sin(mid)
    # Angles from (ocx, ocy) to boundary endpoints
    p1x, p1y = cx + R * math.cos(a1), cy - R * math.sin(a1)
    p2x, p2y = cx + R * math.cos(a2), cy - R * math.sin(a2)
    t1 = math.atan2(p1y - ocy, p1x - ocx)
    t2 = math.atan2(p2y - ocy, p2x - ocx)
    dt = t2 - t1
    while dt <= -math.pi:
        dt += 2 * math.pi
    while dt > math.pi:
        dt -= 2 * math.pi
    pts = []
    for k in range(n + 1):
        t = t1 + dt * k / n
        pts.append(f'{ocx + rc * math.cos(t):.1f},{ocy + rc * math.sin(t):.1f}')
    return ' '.join(pts)


def make_fig_3():
    L = {
        'en': dict(
            title='PENCILS &amp; BUNDLES: GENERALIZED POINTS, LINES AND PLANES',
            lh='3 pencils &amp; epicycles in H²',
            el='elliptic X_O + circle',
            pa='parabolic X_Ω + horocycle',
            hy='hyperbolic X_s + equidistant',
            rh='Plane pencil Y cut by π (Thm 18.10)',
            r1='bundle = generalized 3D point',
            r2='pencil of planes = generalized 3D line',
            r3='section by plane π → line pencil X'
        ),
        'sr': dict(
            title='ПРАМЕНОВИ И СНОПОВИ: УОПШТЕНЕ ТАЧКЕ, ПРАВЕ И РАВНИ',
            lh='3 прамена и епицикла у H²',
            el='елиптички X_O + круг',
            pa='параболички X_Ω + орицикл',
            hy='хиперболички X_s + еквидистанта',
            rh='Пресек прамена равни Y и π (Теор. 18.10)',
            r1='сноп правих/равни = уопштена 3D тачка',
            r2='прамен равни = уопштена 3D права',
            r3='пресек са равни π → прамен правих X'
        ),
    }
    dcx, dcy, dR = 134.0, 162.0, 92.0
    for lang, T in L.items():
        s = [svg_open()]
        s.append(f'  <text x="20" y="27" fill="#94a3b8" {F} font-size="11.2" font-weight="bold">{T["title"]}</text>')
        s.append('  <line x1="268" y1="42" x2="268" y2="304" stroke="rgba(148,163,184,0.22)" stroke-width="1.2"/>')
        s.append(f'  <text x="134" y="50" fill="#38bdf8" {F} font-size="11" font-weight="bold" text-anchor="middle">{T["lh"]}</text>')
        # Poincaré disk boundary
        s.append(f'  <circle cx="{dcx:.1f}" cy="{dcy:.1f}" r="{dR:.1f}" fill="rgba(56,189,248,0.05)" stroke="#64748b" stroke-width="1.8" stroke-dasharray="4 3"/>')
        # 1. Parabolic pencil meeting at ideal point Omega at angle 90 deg (top of disk!) + horocycle tangent at top
        om_ang = math.radians(90)
        for a_other in (35, 58, 122, 145):
            pts = poincare_geodesic_arc(dcx, dcy, dR, om_ang, math.radians(a_other))
            s.append(f'  <polyline points="{pts}" fill="none" stroke="#fbbf24" stroke-width="1.5" opacity="0.85"/>')
        # Horocycle tangent at top (dcx, dcy - dR) of radius 30
        s.append(f'  <circle cx="{dcx:.1f}" cy="{dcy - dR + 30:.1f}" r="30" fill="none" stroke="#fbbf24" stroke-width="2.3"/>')
        s.append(f'  <circle cx="{dcx:.1f}" cy="{dcy - dR:.1f}" r="4" fill="#fbbf24"/>')
        s.append(f'  <text x="{dcx + 8:.1f}" y="{dcy - dR - 4:.1f}" fill="#fbbf24" {F} font-size="10.5" font-weight="bold">Ω</text>')
        # 2. Hyperbolic pencil orthogonal to base geodesic s (bottom arc between -145 and -35 deg) + equidistant arc
        s_pts = poincare_geodesic_arc(dcx, dcy, dR, math.radians(-148), math.radians(-32))
        s.append(f'  <polyline points="{s_pts}" fill="none" stroke="#a855f7" stroke-width="2.4"/>')
        # Equidistant curve (non-orthogonal arc sharing endpoints -148, -32!)
        pL = (dcx + dR * math.cos(math.radians(-148)), dcy - dR * math.sin(math.radians(-148)))
        pR = (dcx + dR * math.cos(math.radians(-32)), dcy - dR * math.sin(math.radians(-32)))
        s.append(f'  <path d="M {pL[0]:.1f} {pL[1]:.1f} Q {dcx:.1f} {dcy + 14:.1f} {pR[0]:.1f} {pR[1]:.1f}" fill="none" stroke="#f472b6" stroke-width="1.8" stroke-dasharray="4 2"/>')
        for b1, b2 in ((-130, -108), (-90, -90), (-50, -72)):
            if b1 == -90:
                s.append(f'  <line x1="{dcx:.1f}" y1="{dcy + 26:.1f}" x2="{dcx:.1f}" y2="{dcy + dR:.1f}" stroke="#a855f7" stroke-width="1.4"/>')
            else:
                pts_h = poincare_geodesic_arc(dcx, dcy, dR, math.radians(b1), math.radians(b2 - 180))
                # Draw short orthogonal segment near bottom
        for dx_off in (-32, 0, 32):
            s.append(f'  <line x1="{dcx + dx_off:.1f}" y1="{dcy + 34:.1f}" x2="{dcx + 1.18*dx_off:.1f}" y2="{dcy + 78:.1f}" stroke="#a855f7" stroke-width="1.5" opacity="0.85"/>')
        # 3. Mini elliptic pencil around center (dcx - 36, dcy - 2)
        ecx, ecy = dcx - 38.0, dcy + 2.0
        for ang_e in (0, 60, 120):
            r_seg = 22.0
            rad_e = math.radians(ang_e)
            s.append(f'  <line x1="{ecx - r_seg*math.cos(rad_e):.1f}" y1="{ecy - r_seg*math.sin(rad_e):.1f}" x2="{ecx + r_seg*math.cos(rad_e):.1f}" y2="{ecy + r_seg*math.sin(rad_e):.1f}" stroke="#38bdf8" stroke-width="1.5"/>')
        s.append(f'  <circle cx="{ecx:.1f}" cy="{ecy:.1f}" r="14" fill="none" stroke="#38bdf8" stroke-width="2"/>')
        s.append(f'  <circle cx="{ecx:.1f}" cy="{ecy:.1f}" r="3" fill="#38bdf8"/>')
        # Legend below disk
        s.append(f'  <text x="26" y="272" fill="#38bdf8" {F} font-size="9.2" font-weight="bold">• {T["el"]}</text>')
        s.append(f'  <text x="26" y="287" fill="#fbbf24" {F} font-size="9.2" font-weight="bold">• {T["pa"]}</text>')
        s.append(f'  <text x="26" y="302" fill="#a855f7" {F} font-size="9.2" font-weight="bold">• {T["hy"]}</text>')

        # Right panel: 3D coaxial pencil of planes Y_o meeting along vertical axis o, cut by tilted plane pi in pencil X
        s.append(f'  <text x="404" y="50" fill="#a855f7" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["rh"]}</text>')
        # Transverse cutting plane pi (parallelogram)
        s.append('  <polygon points="292,202 368,154 516,174 440,222" fill="rgba(56,189,248,0.12)" stroke="#38bdf8" stroke-width="1.8"/>')
        s.append(f'  <text x="502" y="187" fill="#38bdf8" {F} font-size="11" font-weight="bold">π</text>')
        # Coaxial planes alpha, beta, gamma around vertical axis o through (404, 188)
        ax_x, ax_top, ax_bot = 404.0, 74.0, 244.0
        # the last number lowers the label below the wing's top corner (β's corner sits just under the subtitle)
        planes = [(-68, -22, '#a855f7', 'α', 4), (-18, -36, '#f472b6', 'β', 14), (58, -18, '#fbbf24', 'γ', 4)]
        for dx_w, dy_w, col, lbl, dy_lbl in planes:
            # Plane wing from axis
            p_tl = (ax_x, ax_top + 14)
            p_bl = (ax_x, ax_bot - 14)
            p_tr = (ax_x + dx_w, ax_top + 14 + dy_w)
            p_br = (ax_x + dx_w, ax_bot - 14 + dy_w)
            s.append(f'  <polygon points="{p_tl[0]:.1f},{p_tl[1]:.1f} {p_tr[0]:.1f},{p_tr[1]:.1f} {p_br[0]:.1f},{p_br[1]:.1f} {p_bl[0]:.1f},{p_bl[1]:.1f}" fill="rgba(168,85,247,0.10)" stroke="{col}" stroke-width="1.5"/>')
            # Intersection line in plane pi
            s.append(f'  <line x1="{ax_x - 0.75*dx_w:.1f}" y1="{188 - 0.45*dy_w:.1f}" x2="{ax_x + 0.95*dx_w:.1f}" y2="{188 + 0.58*dy_w:.1f}" stroke="{col}" stroke-width="2.4"/>')
            s.append(f'  <text x="{p_tr[0] + (6 if dx_w>0 else -12):.1f}" y="{p_tr[1] + dy_lbl:.1f}" fill="{col}" {F} font-size="10.5" font-weight="bold">{lbl}</text>')
        # Axis o of pencil Y_o
        s.append(f'  <line x1="{ax_x:.1f}" y1="{ax_top:.1f}" x2="{ax_x:.1f}" y2="{ax_bot:.1f}" stroke="#e2e8f0" stroke-width="2.6"/>')
        s.append(f'  <circle cx="{ax_x:.1f}" cy="188.0" r="4.5" fill="#e2e8f0"/>')
        s.append(f'  <text x="{ax_x + 7:.1f}" y="{ax_top + 8:.1f}" fill="#e2e8f0" {F} font-size="11" font-weight="bold">o</text>')
        # 3 explanatory lines at bottom right
        s.append(f'  <text x="284" y="268" fill="#e2e8f0" {F} font-size="9.2">• {T["r1"]}</text>')
        s.append(f'  <text x="284" y="284" fill="#e2e8f0" {F} font-size="9.2">• {T["r2"]}</text>')
        s.append(f'  <text x="284" y="300" fill="#38bdf8" {F} font-size="9.2" font-weight="bold">• {T["r3"]}</text>')
        s.append('</svg>')
        (OUT / f'ehg_congruence_pencils_bundles_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


def make_fig_4():
    L = {
        'en': dict(
            title='SACCHERI QUADRILATERAL &amp; DEDEKIND CUT OF PARALLELISM',
            lh='Saccheri summit angles (§23, §26)',
            s_obt='K = +1: obtuse (&gt; 90°)',
            s_rig='VE (K = 0): right (= 90°)',
            s_acu='VL (K = −1): acute (&lt; 90°)',
            rh='Boundary parallels &amp; Π(d) (Thm 25.1)',
            sec='intersecting rays',
            hyp='hyperparallel lines',
            par='limiting parallels p′, q′'
        ),
        'sr': dict(
            title='САКЕРИЈЕВ ЧЕТВОРОУГАО И ДЕДЕКИНДОВ ПРЕСЕК ПАРАЛЕЛНОСТИ',
            lh='Углови Сакеријевог четвороугла (§23, §26)',
            s_obt='K = +1: тупи (&gt; 90°)',
            s_rig='VE (K = 0): прави (= 90°)',
            s_acu='VL (K = −1): оштри (&lt; 90°)',
            rh='Граничне паралеле и Π(d) (Теор. 25.1)',
            sec='зраци који секу a',
            hyp='хиперпаралелне праве',
            par='граничне паралеле p′, q′'
        ),
    }
    for lang, T in L.items():
        s = [svg_open()]
        s.append(f'  <text x="20" y="27" fill="#94a3b8" {F} font-size="11.2" font-weight="bold">{T["title"]}</text>')
        s.append('  <line x1="268" y1="42" x2="268" y2="304" stroke="rgba(148,163,184,0.22)" stroke-width="1.2"/>')
        # Left: Saccheri quadrilateral B(54,218) - C(214,218), perpendicular legs BA and CD of height 96
        s.append(f'  <text x="134" y="50" fill="#38bdf8" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["lh"]}</text>')
        bx, cx_s, by = 56.0, 212.0, 218.0
        ay = 116.0
        s.append(f'  <line x1="{bx:.1f}" y1="{by:.1f}" x2="{cx_s:.1f}" y2="{by:.1f}" stroke="#e2e8f0" stroke-width="2.4"/>')
        s.append(f'  <line x1="{bx:.1f}" y1="{by:.1f}" x2="{bx:.1f}" y2="{ay:.1f}" stroke="#e2e8f0" stroke-width="2.4"/>')
        s.append(f'  <line x1="{cx_s:.1f}" y1="{by:.1f}" x2="{cx_s:.1f}" y2="{ay:.1f}" stroke="#e2e8f0" stroke-width="2.4"/>')
        # Right-angle markers at B and C
        s.append(f'  <polyline points="{bx+10:.1f},{by:.1f} {bx+10:.1f},{by-10:.1f} {bx:.1f},{by-10:.1f}" fill="none" stroke="#94a3b8" stroke-width="1.3"/>')
        s.append(f'  <polyline points="{cx_s-10:.1f},{by:.1f} {cx_s-10:.1f},{by-10:.1f} {cx_s:.1f},{by-10:.1f}" fill="none" stroke="#94a3b8" stroke-width="1.3"/>')
        # Three summit curves: obtuse (arches up), Euclidean straight (flat), Lobachevsky acute (dips down)
        s.append(f'  <path d="M {bx:.1f} {ay:.1f} Q 134 80 {cx_s:.1f} {ay:.1f}" fill="none" stroke="#f472b6" stroke-width="2" stroke-dasharray="5 3"/>')
        s.append(f'  <line x1="{bx:.1f}" y1="{ay:.1f}" x2="{cx_s:.1f}" y2="{ay:.1f}" stroke="#38bdf8" stroke-width="2.4"/>')
        s.append(f'  <path d="M {bx:.1f} {ay:.1f} Q 134 156 {cx_s:.1f} {ay:.1f}" fill="none" stroke="#fbbf24" stroke-width="2.6"/>')
        for px_i, py_i, lbl, dx, dy in ((bx, ay, 'A', -14, -4), (cx_s, ay, 'D', 7, -4), (bx, by, 'B', -14, 14), (cx_s, by, 'C', 7, 14)):
            s.append(f'  <circle cx="{px_i:.1f}" cy="{py_i:.1f}" r="3.8" fill="#e2e8f0"/>')
            s.append(f'  <text x="{px_i+dx:.1f}" y="{py_i+dy:.1f}" fill="#e2e8f0" {F} font-size="11" font-weight="bold">{lbl}</text>')
        s.append(f'  <text x="26" y="262" fill="#f472b6" {F} font-size="9.5" font-weight="bold">• {T["s_obt"]}</text>')
        s.append(f'  <text x="26" y="280" fill="#38bdf8" {F} font-size="9.5" font-weight="bold">• {T["s_rig"]}</text>')
        s.append(f'  <text x="26" y="298" fill="#fbbf24" {F} font-size="9.5" font-weight="bold">• {T["s_acu"]}</text>')

        # Right: Dedekind cut at A(404, 112) above line a (y = 222)
        s.append(f'  <text x="404" y="50" fill="#fbbf24" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["rh"]}</text>')
        ax0, ay0, by0 = 404.0, 108.0, 222.0
        # Shaded intersecting cone
        s.append(f'  <polygon points="{ax0:.1f},{ay0:.1f} 302,222 506,222" fill="rgba(56,189,248,0.12)"/>')
        # Base line a and perpendicular AB
        s.append(f'  <line x1="286" y1="{by0:.1f}" x2="524" y2="{by0:.1f}" stroke="#e2e8f0" stroke-width="2.4"/>')
        s.append(f'  <line x1="{ax0:.1f}" y1="{ay0:.1f}" x2="{ax0:.1f}" y2="{by0:.1f}" stroke="#94a3b8" stroke-width="1.8"/>')
        s.append(f'  <polyline points="{ax0+9:.1f},{by0:.1f} {ax0+9:.1f},{by0-9:.1f} {ax0:.1f},{by0-9:.1f}" fill="none" stroke="#94a3b8" stroke-width="1.2"/>')
        # Hyperparallel lines through A (horizontal & slightly tilted)
        s.append(f'  <line x1="288" y1="{ay0:.1f}" x2="520" y2="{ay0:.1f}" stroke="#a855f7" stroke-width="1.7" stroke-dasharray="4 3"/>')
        # Limiting parallel rays p' and q' (curving/tilted asymptotes at angle Pi(d) = 52 deg)
        s.append('  ' + arrow_svg(ax0, ay0, 518, 198, '#fbbf24', 2.5, 7.0, 3.6))
        s.append('  ' + arrow_svg(ax0, ay0, 290, 198, '#fbbf24', 2.5, 7.0, 3.6))
        # Angle arc for Pi(d)
        arc_pts = ' '.join(f'{ax0 + 30*math.sin(math.radians(a)):.1f},{ay0 + 30*math.cos(math.radians(a)):.1f}' for a in range(0, 53, 4))
        s.append(f'  <polyline points="{arc_pts}" fill="none" stroke="#fbbf24" stroke-width="1.8"/>')
        s.append(f'  <text x="{ax0 + 14:.1f}" y="{ay0 + 44:.1f}" fill="#fbbf24" {F} font-size="10.5" font-weight="bold">Π(d)</text>')
        s.append(f'  <text x="{ax0 - 12:.1f}" y="{0.5*(ay0+by0)+6:.1f}" fill="#cbd5e1" {F} font-size="10.5">d</text>')
        s.append(f'  <circle cx="{ax0:.1f}" cy="{ay0:.1f}" r="4" fill="#fbbf24"/>')
        s.append(f'  <text x="{ax0 - 4:.1f}" y="{ay0 - 9:.1f}" fill="#e2e8f0" {F} font-size="11" font-weight="bold">A</text>')
        s.append(f'  <circle cx="{ax0:.1f}" cy="{by0:.1f}" r="3.6" fill="#e2e8f0"/>')
        s.append(f'  <text x="{ax0 - 4:.1f}" y="{by0 + 15:.1f}" fill="#e2e8f0" {F} font-size="11" font-weight="bold">B</text>')
        s.append(f'  <text x="516" y="{by0 - 6:.1f}" fill="#e2e8f0" {F} font-size="11" font-weight="bold">a</text>')
        s.append(f'  <text x="506" y="185" fill="#fbbf24" {F} font-size="10.5" font-weight="bold">p′</text>')
        s.append(f'  <text x="292" y="185" fill="#fbbf24" {F} font-size="10.5" font-weight="bold">q′</text>')
        s.append(f'  <text x="284" y="262" fill="#a855f7" {F} font-size="9.5" font-weight="bold">• {T["hyp"]}</text>')
        s.append(f'  <text x="284" y="280" fill="#fbbf24" {F} font-size="9.5" font-weight="bold">• {T["par"]}</text>')
        s.append(f'  <text x="284" y="298" fill="#38bdf8" {F} font-size="9.5" font-weight="bold">• {T["sec"]}</text>')
        s.append('</svg>')
        (OUT / f'ehg_continuity_legendre_parallel_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


def make_fig_5():
    L = {
        'en': dict(
            title='EUCLIDEAN HOROSPHERE IN H³ &amp; LOBACHEVSKY FUNCTION Π(x)',
            lh='Horosphere z = c in H³ (§32)',
            horo='horosphere (K = 0): σ(△) = π',
            bund='parabolic bundle U → ∞',
            bdry='ideal boundary z = 0',
            rh='Π(x) = 2 arctan(e⁻ˣ) (§33–34)',
            euc='Euclidean: Π(x) = π/2',
            ax_x='x / k (hyperbolic distance)'
        ),
        'sr': dict(
            title='ЕУКЛИДСКА ОРИСФЕРА У H³ И ФУНКЦИЈА ЛОБАЧЕВСКОГ Π(x)',
            lh='Орисфера z = c у H³ (§32)',
            horo='орисфера (K = 0): σ(△) = π',
            bund='параболички сноп U → ∞',
            bdry='идеална граница z = 0',
            rh='Π(x) = 2 arctan(e⁻ˣ) (§33–34)',
            euc='Еуклидска: Π(x) = π/2',
            ax_x='x / k (хиперболичко растојање)'
        ),
    }
    for lang, T in L.items():
        s = [svg_open()]
        s.append(f'  <text x="20" y="27" fill="#94a3b8" {F} font-size="11.2" font-weight="bold">{T["title"]}</text>')
        s.append('  <line x1="268" y1="42" x2="268" y2="304" stroke="rgba(148,163,184,0.22)" stroke-width="1.2"/>')
        s.append(f'  <text x="136" y="50" fill="#38bdf8" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["lh"]}</text>')
        # Boundary plane z = 0 at bottom
        s.append('  <polygon points="26,256 84,222 250,222 192,256" fill="rgba(148,163,184,0.08)" stroke="#64748b" stroke-width="1.3"/>')
        # Horosphere plane z = c above (flat Euclidean geometry!)
        s.append('  <polygon points="26,158 84,124 250,124 192,158" fill="rgba(56,189,248,0.16)" stroke="#38bdf8" stroke-width="2"/>')
        # Euclidean triangle on horosphere (straight horocycle segments!)
        t1, t2, t3 = (76.0, 148.0), (194.0, 146.0), (144.0, 130.0)
        s.append(f'  <polygon points="{t1[0]:.1f},{t1[1]:.1f} {t2[0]:.1f},{t2[1]:.1f} {t3[0]:.1f},{t3[1]:.1f}" fill="rgba(251,191,36,0.22)" stroke="#fbbf24" stroke-width="2.2"/>')
        # Vertical lines of parabolic bundle rising through t1, t2, t3 to z -> infinity
        for tx, ty in (t1, t2, t3):
            s.append('  ' + arrow_svg(tx, ty + 96, tx, 78, '#a855f7', 1.6, 6.0, 3.0, 0.85))
            s.append(f'  <circle cx="{tx:.1f}" cy="{ty:.1f}" r="3.6" fill="#fbbf24"/>')
        # Semicircular H^3 geodesic arch connecting base points on z = 0
        b1x, b1y = t1[0], t1[1] + 96
        b2x, b2y = t2[0], t2[1] + 96
        rm = 0.5 * (b2x - b1x)
        mx = 0.5 * (b1x + b2x)
        arch = ' '.join(f'{mx - rm*math.cos(math.radians(a)):.1f},{b1y - rm*math.sin(math.radians(a)):.1f}' for a in range(0, 181, 6))
        s.append(f'  <polyline points="{arch}" fill="none" stroke="#f472b6" stroke-width="2" stroke-dasharray="4 3"/>')
        s.append(f'  <text x="136" y="70" fill="#e9d5ff" {F} font-size="9.5" font-weight="bold" text-anchor="middle">{T["bund"]}</text>')
        s.append(f'  <text x="136" y="176" fill="#38bdf8" {F} font-size="9.8" font-weight="bold" text-anchor="middle">{T["horo"]}</text>')
        s.append(f'  <text x="136" y="276" fill="#94a3b8" {F} font-size="9.5" text-anchor="middle">{T["bdry"]}</text>')

        # Right panel: Plot of Pi(x) = 2 arctan(e^{-x}) for x in [0, 3.2]
        s.append(f'  <text x="404" y="50" fill="#fbbf24" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["rh"]}</text>')
        gx0, gx1 = 308.0, 514.0
        gy0, gy1 = 248.0, 78.0
        xmax = 3.2
        ymax = math.pi / 2

        def px(x):
            return gx0 + (x / xmax) * (gx1 - gx0)

        def py(y):
            return gy0 - (y / ymax) * (gy0 - gy1)

        s.append(f'  <line x1="{gx0:.1f}" y1="{gy0:.1f}" x2="{gx1+6:.1f}" y2="{gy0:.1f}" stroke="#64748b" stroke-width="1.5"/>')
        s.append(f'  <line x1="{gx0:.1f}" y1="{gy0:.1f}" x2="{gx0:.1f}" y2="{gy1-10:.1f}" stroke="#64748b" stroke-width="1.5"/>')
        # Euclidean horizontal line Pi = pi/2
        s.append(f'  <line x1="{gx0:.1f}" y1="{py(ymax):.1f}" x2="{gx1:.1f}" y2="{py(ymax):.1f}" stroke="#38bdf8" stroke-width="1.8" stroke-dasharray="5 4"/>')
        s.append(f'  <text x="{gx1 - 4:.1f}" y="{py(ymax) - 6:.1f}" fill="#38bdf8" {F} font-size="9.5" text-anchor="end">{T["euc"]}</text>')
        # Ticks
        for xt in (0, 1, 2, 3):
            s.append(f'  <line x1="{px(xt):.1f}" y1="{gy0:.1f}" x2="{px(xt):.1f}" y2="{gy0+4:.1f}" stroke="#94a3b8" stroke-width="1.2"/>')
            s.append(f'  <text x="{px(xt):.1f}" y="{gy0+16:.1f}" fill="#94a3b8" {F} font-size="9.5" text-anchor="middle">{xt}</text>')
        for yval, ylbl in ((math.pi / 2, 'π/2'), (math.pi / 4, 'π/4'), (0.0, '0')):
            ty = py(yval)
            s.append(f'  <line x1="{gx0-4:.1f}" y1="{ty:.1f}" x2="{gx0:.1f}" y2="{ty:.1f}" stroke="#94a3b8" stroke-width="1.2"/>')
            s.append(f'  <text x="{gx0-7:.1f}" y="{ty+3.5:.1f}" fill="#94a3b8" {F} font-size="9.5" text-anchor="end">{ylbl}</text>')
        # Curve Pi(x)
        c_pts = ' '.join(f'{px(0.04*k):.1f},{py(2*math.atan(math.exp(-0.04*k))):.1f}' for k in range(81))
        s.append(f'  <polyline points="{c_pts}" fill="none" stroke="#fbbf24" stroke-width="2.8"/>')
        # Highlight special point x = ln(1 + sqrt(2)) ~ 0.8814 -> Pi = pi/4
        xs = math.log(1.0 + math.sqrt(2.0))
        s.append(f'  <circle cx="{px(xs):.1f}" cy="{py(math.pi/4):.1f}" r="4.2" fill="#f472b6"/>')
        s.append(f'  <text x="{px(xs)+8:.1f}" y="{py(math.pi/4)-5:.1f}" fill="#f472b6" {F} font-size="9.5" font-weight="bold">x = ln(1+√2)</text>')
        s.append(f'  <text x="{0.5*(gx0+gx1):.1f}" y="284" fill="#e2e8f0" {F} font-size="10.2" text-anchor="middle">{T["ax_x"]}</text>')
        s.append('</svg>')
        (OUT / f'ehg_hyperbolic_horosphere_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


def make_fig_6():
    L = {
        'en': dict(
            title='EXPONENTIAL MAP exp_p : T_p M → M ACROSS K ∈ {+1, 0, −1}',
            p1='K = +1 · Sphere S²', p1s='J(r) = sin r,  C &lt; 2πr', p1b='focus at r = π (order fails)',
            p2='K = 0 · Euclid E²', p2s='J(r) = r,  C = 2πr', p2b='global isometry (Playfair VE)',
            p3='K = −1 · Hyperbolic H²', p3s='J(r) = sinh r,  C &gt; 2πr', p3b='global diffeo (Lobachevsky VL)'
        ),
        'sr': dict(
            title='ЕКСПОНЕНЦИЈАЛНО ПРЕСЛИКАВАЊЕ exp_p : T_p M → M ЗА K ∈ {+1, 0, −1}',
            p1='K = +1 · Сфера S²', p1s='J(r) = sin r,  C &lt; 2πr', p1b='жижа на r = π (пада ред)',
            p2='K = 0 · Еуклид E²', p2s='J(r) = r,  C = 2πr', p2b='глобална изометрија (VE)',
            p3='K = −1 · Хиперболичка H²', p3s='J(r) = sinh r,  C &gt; 2πr', p3b='глобални дифеоморфизам (VL)'
        ),
    }
    for lang, T in L.items():
        s = [svg_open()]
        s.append(f'  <text x="20" y="27" fill="#94a3b8" {F} font-size="11.2" font-weight="bold">{T["title"]}</text>')
        s.append('  <line x1="182" y1="44" x2="182" y2="304" stroke="rgba(148,163,184,0.20)" stroke-width="1.1"/>')
        s.append('  <line x1="358" y1="44" x2="358" y2="304" stroke="rgba(148,163,184,0.20)" stroke-width="1.1"/>')

        # Panel 1: K = +1 (x center = 98, y center = 166)
        c1x, c1y, r1 = 98.0, 166.0, 58.0
        s.append(f'  <text x="{c1x:.1f}" y="52" fill="#f472b6" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["p1"]}</text>')
        s.append(f'  <circle cx="{c1x:.1f}" cy="{c1y:.1f}" r="{r1:.1f}" fill="rgba(244,114,182,0.08)" stroke="#f472b6" stroke-width="1.8"/>')
        # Geodesic rays from top pole p reconverging at bottom antipode -p!
        py_top, py_bot = c1y - r1, c1y + r1
        for k_w in (-0.85, -0.42, 0.0, 0.42, 0.85):
            pts = ' '.join(f'{c1x + k_w*r1*math.sin(math.radians(t)):.1f},{c1y - r1*math.cos(math.radians(t)):.1f}' for t in range(0, 181, 6))
            s.append(f'  <polyline points="{pts}" fill="none" stroke="#f472b6" stroke-width="1.5"/>')
        # Geodesic circle r = const (latitude ellipse)
        s.append(f'  <ellipse cx="{c1x:.1f}" cy="{c1y - 16:.1f}" rx="{r1*0.92:.1f}" ry="13" fill="none" stroke="#fbbf24" stroke-width="1.8" stroke-dasharray="4 2"/>')
        s.append(f'  <circle cx="{c1x:.1f}" cy="{py_top:.1f}" r="4" fill="#e2e8f0"/>')
        s.append(f'  <text x="{c1x+7:.1f}" y="{py_top-4:.1f}" fill="#e2e8f0" {F} font-size="10" font-weight="bold">p</text>')
        s.append(f'  <circle cx="{c1x:.1f}" cy="{py_bot:.1f}" r="4" fill="#fbbf24"/>')
        s.append(f'  <text x="{c1x+7:.1f}" y="{py_bot+12:.1f}" fill="#fbbf24" {F} font-size="10" font-weight="bold">−p</text>')
        s.append(f'  <text x="{c1x:.1f}" y="272" fill="#e2e8f0" {F} font-size="9.5" font-weight="bold" text-anchor="middle">{T["p1s"]}</text>')
        s.append(f'  <text x="{c1x:.1f}" y="292" fill="#94a3b8" {F} font-size="8.8" text-anchor="middle">{T["p1b"]}</text>')

        # Panel 2: K = 0 (x center = 270, y center = 166)
        c2x, c2y, r2 = 270.0, 166.0, 58.0
        s.append(f'  <text x="{c2x:.1f}" y="52" fill="#38bdf8" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["p2"]}</text>')
        s.append(f'  <circle cx="{c2x:.1f}" cy="{c2y:.1f}" r="30" fill="none" stroke="#fbbf24" stroke-width="1.5" stroke-dasharray="4 2"/>')
        s.append(f'  <circle cx="{c2x:.1f}" cy="{c2y:.1f}" r="{r2:.1f}" fill="rgba(56,189,248,0.07)" stroke="#fbbf24" stroke-width="1.8"/>')
        for a in range(0, 360, 45):
            rad = math.radians(a)
            s.append('  ' + arrow_svg(c2x, c2y, c2x + r2 * math.cos(rad), c2y + r2 * math.sin(rad), '#38bdf8', 1.6, 5.5, 2.8))
        s.append(f'  <circle cx="{c2x:.1f}" cy="{c2y:.1f}" r="4" fill="#e2e8f0"/>')
        s.append(f'  <text x="{c2x+7:.1f}" y="{c2y-6:.1f}" fill="#e2e8f0" {F} font-size="10" font-weight="bold">p</text>')
        s.append(f'  <text x="{c2x:.1f}" y="272" fill="#e2e8f0" {F} font-size="9.5" font-weight="bold" text-anchor="middle">{T["p2s"]}</text>')
        s.append(f'  <text x="{c2x:.1f}" y="292" fill="#94a3b8" {F} font-size="8.8" text-anchor="middle">{T["p2b"]}</text>')

        # Panel 3: K = -1 (x center = 446, y center = 166)
        c3x, c3y, r3 = 446.0, 166.0, 58.0
        s.append(f'  <text x="{c3x:.1f}" y="52" fill="#a855f7" {F} font-size="10.8" font-weight="bold" text-anchor="middle">{T["p3"]}</text>')
        s.append(f'  <circle cx="{c3x:.1f}" cy="{c3y:.1f}" r="{r3:.1f}" fill="rgba(168,85,247,0.07)" stroke="#64748b" stroke-width="1.6" stroke-dasharray="4 3"/>')
        # Wavy/flared hyperbolic circle inside disk + flaring rays + skinny triangle
        s.append(f'  <circle cx="{c3x:.1f}" cy="{c3y:.1f}" r="40" fill="none" stroke="#fbbf24" stroke-width="1.8"/>')
        for a in range(15, 360, 45):
            rad = math.radians(a)
            s.append('  ' + arrow_svg(c3x, c3y, c3x + 0.96 * r3 * math.cos(rad), c3y + 0.96 * r3 * math.sin(rad), '#a855f7', 1.6, 5.5, 2.8))
        # Hyperbolic geodesic chord not meeting center ray
        g_arc = poincare_geodesic_arc(c3x, c3y, r3, math.radians(32), math.radians(118))
        s.append(f'  <polyline points="{g_arc}" fill="none" stroke="#fbbf24" stroke-width="2.2"/>')
        s.append(f'  <circle cx="{c3x:.1f}" cy="{c3y:.1f}" r="4" fill="#e2e8f0"/>')
        s.append(f'  <text x="{c3x+7:.1f}" y="{c3y+13:.1f}" fill="#e2e8f0" {F} font-size="10" font-weight="bold">p</text>')
        s.append(f'  <text x="{c3x:.1f}" y="272" fill="#e2e8f0" {F} font-size="9.5" font-weight="bold" text-anchor="middle">{T["p3s"]}</text>')
        s.append(f'  <text x="{c3x:.1f}" y="292" fill="#94a3b8" {F} font-size="8.8" text-anchor="middle">{T["p3b"]}</text>')

        s.append('</svg>')
        (OUT / f'ehg_exponential_map_curvatures_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


if __name__ == '__main__':
    make_fig_1()
    make_fig_2()
    make_fig_3()
    make_fig_4()
    make_fig_5()
    make_fig_6()
    print('Generated the six figures ehg_map … ehg_exponential_map_curvatures (en, sr) in', OUT)
