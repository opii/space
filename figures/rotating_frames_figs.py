"""Generate computed SVG figures (EN and SR) for lesson `rotating_frames_torsion_crystals`:
1. rotating_frames_torsion_crystals_a_{en,sr}.svg — Relativistic rotating disk (Born coordinates, light cylinder, Sagnac & negative curvature K < 0).
2. rotating_frames_torsion_crystals_b_{en,sr}.svg — Crystal defects: edge dislocation (torsion T != 0, incomplete Burgers circuit) vs disclination (R != 0, holonomy).
Usage: python3 figures/rotating_frames_figs.py <out_dir>
"""
import math
import pathlib
import sys

OUT = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path.cwd()
F = "font-family=\"'Inter', sans-serif\""


def arrow_svg(x1, y1, x2, y2, color, width=2.2, head=7.5, wing=3.8, opacity=1.0):
    dx, dy = x2 - x1, y2 - y1
    n = math.hypot(dx, dy) or 1.0
    ux, uy = dx / n, dy / n
    hx, hy = x2 - head * ux, y2 - head * uy
    lx, ly = hx - wing * uy, hy + wing * ux
    rx, ry = hx + wing * uy, hy - wing * ux
    return (f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{hx:.1f}" y2="{hy:.1f}" stroke="{color}" stroke-width="{width}" opacity="{opacity}"/>'
            f'<polygon points="{x2:.1f},{y2:.1f} {lx:.1f},{ly:.1f} {rx:.1f},{ry:.1f}" fill="{color}" opacity="{opacity}"/>')


def make_fig_a():
    LABELS = {
        'en': dict(
            title='RELATIVISTIC ROTATING DISK: LIGHT CYLINDER &amp; CURVATURE',
            lc='light cylinder r = c/Ω',
            rim='rim rods shrink: C = 2πγr',
            rad='dr (uncontracted)',
            sagnac='Sagnac Δt ≠ 0',
            ax_u='u = Ωr / c',
            c_k='−c²K/Ω² = 3/(1−u²)²',
            c_g='γ = (1−u²)⁻¹/²',
            foot='4D spacetime: R⁽⁴⁾ = 0 (flat)   ·   3D disk quotient space: K(r) &lt; 0 (curved)'
        ),
        'sr': dict(
            title='РЕЛАТИВИСТИЧКИ РОТИРАЈУЋИ ДИСК: СВЕТЛОСНИ ЦИЛИНДАР И КРИВИНА',
            lc='светлосни цилиндар r = c/Ω',
            rim='штапови на ободу краћи: C = 2πγr',
            rad='dr (нескраћен)',
            sagnac='Сањаков Δt ≠ 0',
            ax_u='u = Ωr / c',
            c_k='−c²K/Ω² = 3/(1−u²)²',
            c_g='γ = (1−u²)⁻¹/²',
            foot='4D простор-време: R⁽⁴⁾ = 0 (равно)   ·   3D простор диска: K(r) &lt; 0 (закривљен)'
        ),
    }

    cx, cy = 132.0, 168.0
    r_lc = 98.0
    r_disk = 72.0  # u = 0.735

    for lang, T in LABELS.items():
        s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
        s.append(f'  <text x="22" y="29" fill="#94a3b8" {F} font-size="11.5" font-weight="bold">{T["title"]}</text>')
        # Light cylinder boundary
        s.append(f'  <circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r_lc:.1f}" fill="none" stroke="#f472b6" stroke-width="1.6" stroke-dasharray="5 4" opacity="0.8"/>')
        # Rotating disk
        s.append(f'  <circle cx="{cx:.1f}" cy="{cy:.1f}" r="{r_disk:.1f}" fill="rgba(56,189,248,0.08)" stroke="rgba(56,189,248,0.45)" stroke-width="1.5"/>')
        s.append(f'  <circle cx="{cx:.1f}" cy="{cy:.1f}" r="{0.5*r_disk:.1f}" fill="none" stroke="rgba(148,163,184,0.22)" stroke-width="1" stroke-dasharray="3 3"/>')
        # Lorentz-contracted measuring rods around rim (18 short golden chord segments with gaps)
        n_rods = 18
        for k in range(n_rods):
            a1 = 2 * math.pi * (k + 0.14) / n_rods
            a2 = 2 * math.pi * (k + 0.86) / n_rods
            x1, y1 = cx + r_disk * math.cos(a1), cy + r_disk * math.sin(a1)
            x2, y2 = cx + r_disk * math.cos(a2), cy + r_disk * math.sin(a2)
            s.append(f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="#fbbf24" stroke-width="3"/>')
        # Uncontracted radial ruler
        s.append(f'  <line x1="{cx:.1f}" y1="{cy:.1f}" x2="{cx + r_disk:.1f}" y2="{cy:.1f}" stroke="#38bdf8" stroke-width="2.6"/>')
        for frac in (0.25, 0.5, 0.75):
            tx = cx + frac * r_disk
            s.append(f'  <line x1="{tx:.1f}" y1="{cy - 3.5:.1f}" x2="{tx:.1f}" y2="{cy + 3.5:.1f}" stroke="#38bdf8" stroke-width="1.6"/>')
        s.append(f'  <circle cx="{cx:.1f}" cy="{cy:.1f}" r="3.5" fill="#e2e8f0"/>')
        # Sagnac counter-propagating arcs at r = 52
        r_sag = 52.0
        pts_ccw = ' '.join(f'{cx + r_sag*math.cos(math.radians(a)):.1f},{cy - r_sag*math.sin(math.radians(a)):.1f}' for a in range(25, 145, 5))
        s.append(f'  <polyline points="{pts_ccw}" fill="none" stroke="#a855f7" stroke-width="2"/>')
        a_end = math.radians(145)
        s.append('  ' + arrow_svg(cx + r_sag*math.cos(math.radians(135)), cy - r_sag*math.sin(math.radians(135)),
                                  cx + r_sag*math.cos(a_end), cy - r_sag*math.sin(a_end), '#a855f7', 2.0, 6.5, 3.3))
        pts_cw = ' '.join(f'{cx + r_sag*math.cos(math.radians(a)):.1f},{cy - r_sag*math.sin(math.radians(a)):.1f}' for a in range(-25, -145, -5))
        s.append(f'  <polyline points="{pts_cw}" fill="none" stroke="#38bdf8" stroke-width="1.8" stroke-dasharray="3 2"/>')
        a_cw = math.radians(-145)
        s.append('  ' + arrow_svg(cx + r_sag*math.cos(math.radians(-135)), cy - r_sag*math.sin(math.radians(-135)),
                                  cx + r_sag*math.cos(a_cw), cy - r_sag*math.sin(a_cw), '#38bdf8', 1.8, 6.5, 3.3))
        # Left labels
        s.append(f'  <text x="{cx:.1f}" y="59" fill="#f472b6" {F} font-size="10.5" font-weight="bold" text-anchor="middle">{T["lc"]}</text>')
        s.append(f'  <text x="{cx + 31:.1f}" y="{cy - 8:.1f}" fill="#38bdf8" {F} font-size="9.5" text-anchor="middle">{T["rad"]}</text>')
        s.append(f'  <text x="{cx:.1f}" y="{cy + 27:.1f}" fill="#e9d5ff" {F} font-size="10" text-anchor="middle">{T["sagnac"]}</text>')
        s.append(f'  <text x="{cx:.1f}" y="280" fill="#fbbf24" {F} font-size="10.5" font-weight="bold" text-anchor="middle">{T["rim"]}</text>')

        # Right panel: Plot of -c^2 K / Omega^2 and gamma(u) for u in [0, 1)
        gx0, gx1 = 294.0, 504.0
        gy0, gy1 = 248.0, 66.0
        ymax = 14.0

        def px(u):
            return gx0 + u * (gx1 - gx0)

        def py(val):
            return gy0 - (val / ymax) * (gy0 - gy1)

        # Axes & light-cylinder vertical asymptote at u = 1
        s.append(f'  <line x1="{gx0:.1f}" y1="{gy0:.1f}" x2="{gx1 + 8:.1f}" y2="{gy0:.1f}" stroke="#64748b" stroke-width="1.5"/>')
        s.append(f'  <line x1="{gx0:.1f}" y1="{gy0:.1f}" x2="{gx0:.1f}" y2="{gy1 - 8:.1f}" stroke="#64748b" stroke-width="1.5"/>')
        s.append(f'  <line x1="{px(1.0):.1f}" y1="{gy0:.1f}" x2="{px(1.0):.1f}" y2="{gy1:.1f}" stroke="#f472b6" stroke-width="1.4" stroke-dasharray="4 4" opacity="0.75"/>')
        for u_tick in (0.0, 0.5, 1.0):
            tx = px(u_tick)
            s.append(f'  <line x1="{tx:.1f}" y1="{gy0:.1f}" x2="{tx:.1f}" y2="{gy0 + 4:.1f}" stroke="#94a3b8" stroke-width="1.2"/>')
            s.append(f'  <text x="{tx:.1f}" y="{gy0 + 16:.1f}" fill="#94a3b8" {F} font-size="10" text-anchor="middle">{u_tick:.1f}</text>')
        for y_tick in (1, 3, 10):
            ty = py(y_tick)
            s.append(f'  <line x1="{gx0 - 4:.1f}" y1="{ty:.1f}" x2="{gx0:.1f}" y2="{ty:.1f}" stroke="#94a3b8" stroke-width="1.2"/>')
            s.append(f'  <text x="{gx0 - 8:.1f}" y="{ty + 3.5:.1f}" fill="#94a3b8" {F} font-size="10" text-anchor="end">{y_tick}</text>')

        # Curve 1: gamma(u) = (1 - u^2)^(-1/2) up to u = 0.994 -> y <= 14
        g_pts = []
        for i in range(0, 97):
            u = 0.01 * i
            val = 1.0 / math.sqrt(1.0 - u * u)
            if val <= ymax:
                g_pts.append(f'{px(u):.1f},{py(val):.1f}')
        s.append(f'  <polyline points="{" ".join(g_pts)}" fill="none" stroke="#fbbf24" stroke-width="2.4"/>')

        # Curve 2: -c^2 K / Omega^2 = 3 / (1 - u^2)^2 up to val <= 14 (u <= 0.733)
        k_pts = []
        for i in range(0, 74):
            u = 0.01 * i
            val = 3.0 / ((1.0 - u * u) ** 2)
            if val <= ymax:
                k_pts.append(f'{px(u):.1f},{py(val):.1f}')
        s.append(f'  <polyline points="{" ".join(k_pts)}" fill="none" stroke="#f472b6" stroke-width="2.6"/>')

        # Labels on plot
        s.append(f'  <text x="{(gx0 + gx1)/2:.1f}" y="279" fill="#e2e8f0" {F} font-size="11" text-anchor="middle">{T["ax_u"]}</text>')
        s.append(f'  <text x="{gx0 + 10:.1f}" y="84" fill="#f472b6" {F} font-size="11" font-weight="bold">{T["c_k"]}</text>')
        s.append(f'  <text x="{gx0 + 64:.1f}" y="224" fill="#fbbf24" {F} font-size="11" font-weight="bold">{T["c_g"]}</text>')
        s.append(f'  <text x="270" y="304" fill="#94a3b8" {F} font-size="10.2" text-anchor="middle">{T["foot"]}</text>')
        s.append('</svg>')
        (OUT / f'rotating_frames_torsion_crystals_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


def make_fig_b():
    LABELS = {
        'en': dict(
            title='CRYSTAL DEFECTS: TORSION (DISLOCATION) VS CURVATURE (DISCLINATION)',
            l_head='Edge dislocation: T ≠ 0, R = 0',
            l_sub='Burgers circuit (+3e₁, +3e₂, −3e₁, −3e₂): open',
            b_lbl='gap = b',
            half='extra half-plane',
            r_head='Pentagon disclination: R ≠ 0',
            r_sub='5 sectors (60° wedge) rotate parallel vectors',
            rot_lbl='Δα = +60°'
        ),
        'sr': dict(
            title='ДЕФЕКТИ КРИСТАЛА: ТОРЗИЈА (ДИСЛОКАЦИЈА) И КРИВИНА (ДИСКЛИНАЦИЈА)',
            l_head='Ивична дислокација: T ≠ 0, R = 0',
            l_sub='Бургерсов циклус (+3e₁, +3e₂, −3e₁, −3e₂): отворен',
            b_lbl='процеп = b',
            half='уметнута полураван',
            r_head='Петоугаона дисклинација: R ≠ 0',
            r_sub='5 сектора (клин од 60°) окреће паралелни вектор',
            rot_lbl='Δα = +60°'
        ),
    }

    # --- Compute relaxed 2D edge-dislocation lattice coordinates ---
    # Rows j in [-2, -1, 0] have 6 atoms (m = 0,1,2,  4,5,6; m=3 absent below core!).
    # Rows j in [1, 2, 3] have 7 atoms (m = 0,1,2,3,4,5,6; m=3 is the inserted extra half-plane!).
    sp_x, sp_y = 29.0, 29.0
    ox, oy = 48.0, 178.0

    def atom_pos(m, j):
        # Continuous elastic relaxation around core at (m=3, y_core=0.45)
        # Below core (j <= 0), columns m < 3 shift +0.5 toward center and m > 3 shift -0.5 toward center,
        # smoothly interpolated by atan2 around the dislocation core!
        dx_raw = m - 3.0
        dy_raw = j - 0.45
        # Angle from positive y-axis (extra half-plane is along +y, so below core |theta_from_up| -> pi)
        # Use smooth spreading: at j >> 0.45, spacing is uniform (7 cols across width 6); at j << 0.45, gap at m=3 closes cleanly!
        t = 0.5 * (1.0 - math.tanh(1.35 * dy_raw))  # t ~ 0 above core, t ~ 1 below core
        if m < 3:
            x_eff = m + 0.5 * t * (1.0 - 0.12 * (2 - m))
        elif m > 3:
            x_eff = m - 0.5 * t * (1.0 - 0.12 * (m - 4))
        else:
            x_eff = 3.0
        # Slight vertical arching near core (elastic Poisson bending)
        y_eff = j + 0.16 * math.exp(-0.35 * dx_raw * dx_raw - 0.6 * dy_raw * dy_raw) * (1.0 if j >= 1 else -0.8)
        # Screen y goes downward, crystal +e_2 goes UPWARD
        return ox + x_eff * sp_x, oy - y_eff * sp_y

    lower_cols = [0, 1, 2, 4, 5, 6]
    upper_cols = [0, 1, 2, 3, 4, 5, 6]

    # Burgers circuit: 3 steps East, 3 steps North, 3 steps West, 3 steps South
    # Start at (1, -1):
    # East (3 steps): (1,-1) -> (2,-1) -> (4,-1) -> (5,-1)   [note: in lower rows, (2,-1) is bonded directly to (4,-1)!]
    # North (3 steps): (5,-1) -> (5,0) -> (5,1) -> (5,2)
    # West (3 steps): (5,2) -> (4,2) -> (3,2) -> (2,2)       [passes through extra half-plane m=3!]
    # South (3 steps): (2,2) -> (2,1) -> (2,0) -> (2,-1)     [lands at (2,-1) instead of (1,-1)!]
    circuit = [
        (1, -1), (2, -1), (4, -1), (5, -1),
        (5, 0), (5, 1), (5, 2),
        (4, 2), (3, 2), (2, 2),
        (2, 1), (2, 0), (2, -1)
    ]

    # --- Compute 5-fold pentagonal disclination lattice on right panel ---
    rcx, rcy = 404.0, 174.0
    r1, r2 = 34.0, 74.0
    # 5 sectors at angles 90 + k*72 deg
    ang5 = [math.radians(90 + 72 * k) for k in range(5)]
    ring1 = [(rcx + r1 * math.cos(a), rcy - r1 * math.sin(a)) for a in ang5]
    ring2 = [(rcx + r2 * math.cos(a), rcy - r2 * math.sin(a)) for a in ang5]
    ring2_mid = [(rcx + 0.88 * r2 * math.cos(a + math.radians(36)), rcy - 0.88 * r2 * math.sin(a + math.radians(36))) for a in ang5]

    for lang, T in LABELS.items():
        s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
        s.append(f'  <text x="20" y="28" fill="#94a3b8" {F} font-size="11" font-weight="bold">{T["title"]}</text>')
        s.append('  <line x1="272" y1="44" x2="272" y2="304" stroke="rgba(148,163,184,0.22)" stroke-width="1.2"/>')

        # Left panel headings
        s.append(f'  <text x="136" y="52" fill="#38bdf8" {F} font-size="11.5" font-weight="bold" text-anchor="middle">{T["l_head"]}</text>')
        s.append(f'  <text x="136" y="299" fill="#94a3b8" {F} font-size="9.6" text-anchor="middle">{T["l_sub"]}</text>')

        # Draw horizontal crystal bonds
        for j in (-2, -1, 0, 1, 2, 3):
            cols = lower_cols if j <= 0 else upper_cols
            for a, b_col in zip(cols, cols[1:]):
                x1, y1 = atom_pos(a, j)
                x2, y2 = atom_pos(b_col, j)
                s.append(f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="rgba(148,163,184,0.32)" stroke-width="1.3"/>')
        # Draw vertical crystal bonds
        for m in upper_cols:
            j_list = [1, 2, 3] if m == 3 else [-2, -1, 0, 1, 2, 3]
            for j1, j2 in zip(j_list, j_list[1:]):
                x1, y1 = atom_pos(m, j1)
                x2, y2 = atom_pos(m, j2)
                col = '#a855f7' if m == 3 else 'rgba(148,163,184,0.32)'
                w = '2.2' if m == 3 else '1.3'
                s.append(f'  <line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" stroke="{col}" stroke-width="{w}"/>')

        # Draw Burgers circuit (yellow arrows along crystal steps)
        c_pts = ' '.join(f'{atom_pos(m, j)[0]:.1f},{atom_pos(m, j)[1]:.1f}' for m, j in circuit)
        s.append(f'  <polyline points="{c_pts}" fill="none" stroke="#fbbf24" stroke-width="2.6"/>')
        # Direction arrowheads on the 4 sides of Burgers circuit
        for idx_a, idx_b in ((1, 2), (4, 5), (7, 8), (10, 11)):
            p1 = atom_pos(*circuit[idx_a])
            p2 = atom_pos(*circuit[idx_b])
            mx, my = 0.5 * (p1[0] + p2[0]), 0.5 * (p1[1] + p2[1])
            s.append('  ' + arrow_svg(p1[0], p1[1], mx + 0.15*(p2[0]-p1[0]), my + 0.15*(p2[1]-p1[1]), '#fbbf24', 2.4, 6.5, 3.4))

        # Draw Burgers vector gap from start (1,-1) to end (2,-1) in bright pink!
        sx, sy = atom_pos(*circuit[0])
        ex, ey = atom_pos(*circuit[-1])
        s.append('  ' + arrow_svg(sx, sy + 7.0, ex, ey + 7.0, '#f472b6', 3.0, 7.5, 4.0))
        s.append(f'  <text x="{0.5*(sx+ex):.1f}" y="{sy + 23.0:.1f}" fill="#f472b6" {F} font-size="11" font-weight="bold" text-anchor="middle">{T["b_lbl"]}</text>')

        # Draw atoms
        for j in (-2, -1, 0, 1, 2, 3):
            cols = lower_cols if j <= 0 else upper_cols
            for m in cols:
                ax, ay = atom_pos(m, j)
                if (m, j) == circuit[0]:
                    s.append(f'  <circle cx="{ax:.1f}" cy="{ay:.1f}" r="4.6" fill="#38bdf8" stroke="#e2e8f0" stroke-width="1.2"/>')
                elif (m, j) == circuit[-1]:
                    s.append(f'  <circle cx="{ax:.1f}" cy="{ay:.1f}" r="4.6" fill="#f472b6" stroke="#e2e8f0" stroke-width="1.2"/>')
                elif m == 3:
                    s.append(f'  <circle cx="{ax:.1f}" cy="{ay:.1f}" r="4.0" fill="#a855f7"/>')
                else:
                    s.append(f'  <circle cx="{ax:.1f}" cy="{ay:.1f}" r="3.1" fill="#e2e8f0" opacity="0.85"/>')
        hx_top, hy_top = atom_pos(3, 3)
        s.append(f'  <text x="{hx_top:.1f}" y="{hy_top - 10:.1f}" fill="#e9d5ff" {F} font-size="10" font-weight="bold" text-anchor="middle">{T["half"]}</text>')

        # Right panel: Pentagonal disclination (R != 0)
        s.append(f'  <text x="406" y="52" fill="#a855f7" {F} font-size="11.5" font-weight="bold" text-anchor="middle">{T["r_head"]}</text>')
        s.append(f'  <text x="406" y="299" fill="#94a3b8" {F} font-size="9.6" text-anchor="middle">{T["r_sub"]}</text>')

        # Pentagon shaded core
        pent_pts = ' '.join(f'{x:.1f},{y:.1f}' for x, y in ring1)
        s.append(f'  <polygon points="{pent_pts}" fill="rgba(168,85,247,0.22)" stroke="#a855f7" stroke-width="2.2"/>')
        # Outer lattice bonds around pentagon
        for k in range(5):
            kn = (k + 1) % 5
            s.append(f'  <line x1="{ring1[k][0]:.1f}" y1="{ring1[k][1]:.1f}" x2="{ring2[k][0]:.1f}" y2="{ring2[k][1]:.1f}" stroke="rgba(148,163,184,0.38)" stroke-width="1.4"/>')
            s.append(f'  <line x1="{ring2[k][0]:.1f}" y1="{ring2[k][1]:.1f}" x2="{ring2_mid[k][0]:.1f}" y2="{ring2_mid[k][1]:.1f}" stroke="rgba(148,163,184,0.32)" stroke-width="1.3"/>')
            s.append(f'  <line x1="{ring2_mid[k][0]:.1f}" y1="{ring2_mid[k][1]:.1f}" x2="{ring2[kn][0]:.1f}" y2="{ring2[kn][1]:.1f}" stroke="rgba(148,163,184,0.32)" stroke-width="1.3"/>')
            s.append(f'  <line x1="{ring1[k][0]:.1f}" y1="{ring1[k][1]:.1f}" x2="{ring2_mid[k][0]:.1f}" y2="{ring2_mid[k][1]:.1f}" stroke="rgba(148,163,184,0.22)" stroke-width="1.1"/>')
            s.append(f'  <line x1="{ring1[kn][0]:.1f}" y1="{ring1[kn][1]:.1f}" x2="{ring2_mid[k][0]:.1f}" y2="{ring2_mid[k][1]:.1f}" stroke="rgba(148,163,184,0.22)" stroke-width="1.1"/>')

        # Loop path on outer ring2
        loop_pts = [ring2[0], ring2_mid[0], ring2[1], ring2_mid[1], ring2[2], ring2_mid[2], ring2[3], ring2_mid[3], ring2[4], ring2_mid[4], ring2[0]]
        s.append(f'  <polyline points="{" ".join(f"{x:.1f},{y:.1f}" for x,y in loop_pts)}" fill="none" stroke="#fbbf24" stroke-width="2" stroke-dasharray="4 3"/>')

        # Nodes
        for x, y in ring1:
            s.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="4.0" fill="#a855f7"/>')
        for x, y in ring2 + ring2_mid:
            s.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="3.2" fill="#e2e8f0" opacity="0.85"/>')

        # Parallel transported vector around the 5-sector cone:
        # In the unrolled 300-deg crystal net (5*60 deg), a parallel vector stays at constant crystal angle;
        # when mapped to the 360-deg screen projection (angle_screen = 6/5 * angle_crystal), after one full
        # CCW circuit (+300 deg in crystal), relative to the local radial/tangent frame it rotates by +60 deg!
        L_vec = 27.0
        base_ang0 = math.radians(20)  # initial vector angle at top vertex ring2[0]
        # Intermediate transported vectors at ring2[1..4]
        for k in range(1, 5):
            px_k, py_k = ring2[k]
            # Screen angle advances by (72 - 60) = +12 deg per sector so after 5 sectors total turn = +60 deg!
            ang_k = base_ang0 + math.radians(12 * k)
            s.append('  ' + arrow_svg(px_k, py_k, px_k + 0.85*L_vec*math.cos(ang_k), py_k - 0.85*L_vec*math.sin(ang_k), '#e2e8f0', 1.8, 6.0, 3.0, opacity=0.75))

        # Start vector (blue) and returned vector after 1 loop (pink, turned by +60 deg!) at ring2[0]
        vx0, vy0 = ring2[0]
        s.append('  ' + arrow_svg(vx0, vy0, vx0 + L_vec*math.cos(base_ang0), vy0 - L_vec*math.sin(base_ang0), '#38bdf8', 2.8, 7.5, 3.8))
        ang_end = base_ang0 + math.radians(60)
        s.append('  ' + arrow_svg(vx0, vy0, vx0 + L_vec*math.cos(ang_end), vy0 - L_vec*math.sin(ang_end), '#f472b6', 2.8, 7.5, 3.8))
        s.append(f'  <circle cx="{vx0:.1f}" cy="{vy0:.1f}" r="4.5" fill="#fbbf24"/>')
        s.append(f'  <text x="{vx0 + 34:.1f}" y="{vy0 - 12:.1f}" fill="#f472b6" {F} font-size="11" font-weight="bold">{T["rot_lbl"]}</text>')
        s.append(f'  <text x="{rcx:.1f}" y="{rcy + 4:.1f}" fill="#e9d5ff" {F} font-size="11" font-weight="bold" text-anchor="middle">5</text>')

        s.append('</svg>')
        (OUT / f'rotating_frames_torsion_crystals_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')


if __name__ == '__main__':
    make_fig_a()
    make_fig_b()
    print('Generated rotating_frames_torsion_crystals_a and rotating_frames_torsion_crystals_b (en, sr) in', OUT)
