#!/usr/bin/env python3
"""Figures of lesson `qm_examples_spin_scattering` (ten solved examples: spin, angular momentum, scattering).

  spin_cones        left: a spin 1/2 prepared along one direction and measured along another, with the
                    probability cos^2 of half the angle; right: the cones of the vector model for j = 2
  scattering_chord  left: the sphere of momenta with the chord q = 2k sin(theta/2); right: the circle of
                    unitarity on which k f_l lies, with the chord sin(delta)

The script also checks every number of the page.

Usage: python3 figures/qm_examples_spin_scattering.py <out_dir>
"""
import cmath
import math
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24'
W, H = 540, 320
LABELS = []


def rich(s, size):
    parts = re.split(r'([\^_])\{([^}]*)\}', s)
    out = parts[0]
    for k in range(1, len(parts), 3):
        d = 0.42 * size if parts[k] == '^' else -0.28 * size
        out += f'<tspan dy="{-d:.1f}" font-size="{0.72 * size:.1f}">{parts[k + 1]}</tspan>'
        out += f'<tspan dy="{d:.1f}">{parts[k + 2]}</tspan>'
    return out


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    LABELS.append((x, y, s, size, anchor))
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def poly(pts, fill, stroke, width, fop=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts) + ' Z'
    o = f' fill-opacity="{fop}"' if fop else ''
    return f'  <path d="{d}" fill="{fill}"{o} stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"/>'


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(b))


def check_labels(name):
    for x, y, s, size, anchor in LABELS:
        plain = re.sub(r'[\^_]\{([^}]*)\}', r'\1', s)
        w = 0.6 * size * len(plain)
        x0 = x - (w if anchor == 'end' else w / 2 if anchor == 'middle' else 0)
        assert 2 <= x0 and x0 + w <= W - 2 and size <= y <= H - 3, (name, s, x0, x0 + w, y)
    LABELS.clear()


def path(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
    return f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round"{extra}/>'


def arrow(p, q, color, width):
    ang = math.atan2(q[1] - p[1], q[0] - p[0])
    a1 = (q[0] - 7 * math.cos(ang - 0.45), q[1] - 7 * math.sin(ang - 0.45))
    a2 = (q[0] - 7 * math.cos(ang + 0.45), q[1] - 7 * math.sin(ang + 0.45))
    return [line(p, q, color, width), line(q, a1, color, width), line(q, a2, color, width)]



# CODATA 2018
MU_B_J = 9.2740100783e-24      # J/T
MU_B_EV = 5.7883818060e-5      # eV/T
AMU = 1.66053906660e-27        # kg
KB_J = 1.380649e-23            # J/K
KB_EV = 8.617333262e-5         # eV/K
H_EV = 4.135667696e-15         # eV s
C = 299792458.0
HC_EVNM = 1239.841984          # eV nm
HBARC = 197.3269804            # MeV fm
ALPHA_HBARC = 1.43996448       # MeV fm
MN = 939.56542052              # MeV
ME_KEV = 510.99895             # keV


def checks():
    pi = math.pi
    deg = math.degrees
    # Example 1: a tilted analyser
    assert close(math.cos(math.radians(30)) ** 2, 0.75) and close(0.5 * 0.5, 0.25)
    th = 1.1
    c, s = math.cos(th / 2), math.sin(th / 2)
    assert close(math.cos(th) * c + math.sin(th) * s, c) and close(math.sin(th) * c - math.cos(th) * s, s)
    m_ag = 107.8682 * AMU
    assert abs(m_ag * 1e25 - 1.7912) < 5e-5
    v = math.sqrt(3 * KB_J * 1300 / m_ag)
    assert abs(v - 548.3) < 0.05
    acc = MU_B_J * 1000 / m_ag
    assert abs(acc - 5.178e4) < 5
    t = 0.035 / v
    z = 0.5 * acc * t * t
    assert abs(z * 1e3 - 0.1055) < 5e-5 and abs(2 * z * 1e3 - 0.211) < 5e-4
    # Example 2: spin 1
    for b in (0.4, pi / 2, 2.0):
        p = [math.cos(b / 2) ** 4, math.sin(b) ** 2 / 2, math.sin(b / 2) ** 4]
        assert close(sum(p), 1.0)
        # from the matrix 1 + sin(b) G + (1 - cos b) G^2 with G = H / sqrt 2
        H = [[0, -1, 0], [1, 0, -1], [0, 1, 0]]
        H2 = [[sum(H[i][k] * H[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        H3 = [[sum(H2[i][k] * H[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        assert H3 == [[-2 * x for x in row] for row in H]
        d = [[(1 if i == j else 0) + math.sin(b) / math.sqrt(2) * H[i][j] + (1 - math.cos(b)) / 2 * H2[i][j]
              for j in range(3)] for i in range(3)]
        for i in range(3):
            assert close(d[i][0] ** 2, p[i])
        for i in range(3):
            for j in range(3):
                assert abs(sum(d[k][i] * d[k][j] for k in range(3)) - (1 if i == j else 0)) < 1e-12
    assert close(math.cos(pi / 4) ** 4, 0.25) and close(math.sin(pi / 2) ** 2 / 2, 0.5)
    # Example 3: cones
    a_half = deg(math.acos(0.5 / math.sqrt(0.75)))
    assert abs(a_half - 54.74) < 5e-3
    a2 = [deg(math.acos(m / math.sqrt(6))) for m in (2, 1, 0)]
    assert abs(a2[0] - 35.26) < 5e-3 and abs(a2[1] - 65.91) < 5e-3 and close(a2[2], 90.0)
    assert close(a_half + a2[0], 90.0)
    assert close(math.sqrt(6), 2.4495, 1e-4)
    # Example 4: the 21 cm line
    nu = 1420.405751768e6
    assert abs(C / nu * 100 - 21.1061) < 5e-5
    E = H_EV * nu
    assert abs(E * 1e6 - 5.8743) < 5e-5
    assert abs(E / KB_EV - 0.06817) < 5e-6
    assert close((1 * 2 - 1.5) / 2, 0.25) and close((0 - 1.5) / 2, -0.75)
    M = [[1, 0, 0, 0], [0, -1, 2, 0], [0, 2, -1, 0], [0, 0, 0, 1]]
    M2 = [[sum(M[i][k] * M[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    assert M2 == [[3 * (i == j) - 2 * M[i][j] for j in range(4)] for i in range(4)]
    assert sum(M[i][i] for i in range(4)) == 0
    assert abs(deg(math.acos(1 / 3)) - 70.53) < 5e-3 and close(deg(math.acos(1 / 3)), 2 * a2[0])
    assert abs(math.exp(-E / (KB_EV * 100)) - 0.99932) < 5e-6       # Boltzmann factor at 100 K
    # Example 5: Lande factors and the D lines of sodium
    def g(j, l, sp):
        return 1 + (j * (j + 1) - l * (l + 1) + sp * (sp + 1)) / (2 * j * (j + 1))
    assert close(g(0.5, 0, 0.5), 2) and close(g(0.5, 1, 0.5), 2 / 3) and close(g(1.5, 1, 0.5), 4 / 3)
    def lines(ju, gu, jl, gl):
        out = set()
        mu = -ju
        while mu <= ju:
            ml = -jl
            while ml <= jl:
                if abs(mu - ml) <= 1:
                    out.add(Fr(gu).limit_denominator(9) * Fr(mu).limit_denominator(2)
                            - Fr(gl).limit_denominator(9) * Fr(ml).limit_denominator(2))
                ml += 1
            mu += 1
        return sorted(out)
    assert lines(0.5, 2 / 3, 0.5, 2) == [Fr(-4, 3), Fr(-2, 3), Fr(2, 3), Fr(4, 3)]
    assert lines(1.5, 4 / 3, 0.5, 2) == [Fr(-5, 3), Fr(-1), Fr(-1, 3), Fr(1, 3), Fr(1), Fr(5, 3)]
    unit = 589.592 ** 2 * MU_B_EV / HC_EVNM
    assert abs(unit - 0.016229) < 5e-7
    assert abs(unit * 2 / 3 - 0.01082) < 5e-6 and abs(unit * 4 / 3 - 0.02164) < 5e-6
    assert abs(MU_B_EV * 1e5 - 5.788) < 5e-4
    assert abs((589.592 - 588.995) / unit - 36.8) < 0.05
    # Example 6: the dipole between l = 0 and l = 1
    f = lambda k: simpson(lambda x: math.cos(x) ** k * math.sin(x), 0, pi)
    assert abs(f(2) - 2 / 3) < 1e-9 and abs(f(1)) < 1e-9 and abs(f(3)) < 1e-9
    assert abs(simpson(lambda x: (3 * math.cos(x) ** 2 - 1) / 2 * math.cos(x) * math.sin(x), 0, pi)) < 1e-9
    assert close(1 / math.sqrt(3), 0.57735, 1e-5)
    # Example 7: the beta decay of tritium
    ov = lambda Z, Zp: (2 * math.sqrt(Z * Zp) / (Z + Zp)) ** 3
    num = simpson(lambda r: 2 * math.exp(-r) * 2 * 2 ** 1.5 * math.exp(-2 * r) * r * r, 0, 40, 40000)
    assert abs(num - ov(1, 2)) < 1e-8
    p1 = ov(1, 2) ** 2
    assert close(p1, 512 / 729) and abs(p1 - 0.7023) < 5e-5
    amp2 = simpson(lambda r: 2 * math.exp(-r) * 2 * (1 - r) * math.exp(-r) * r * r, 0, 40, 40000)
    assert abs(amp2 + 0.5) < 1e-8
    assert abs(p1 + 0.25 - 0.9523) < 5e-5 and abs(1 - p1 - 0.25 - 0.0477) < 5e-5
    assert abs(deg(math.acos(ov(1, 2))) - 33.06) < 5e-3
    gam = 1 + 5.7 / ME_KEV
    beta = math.sqrt(1 - 1 / gam ** 2)
    assert abs(beta - 0.148) < 5e-4 and abs(beta * 137.036 - 20.3) < 0.05
    # Example 8: Rutherford
    cst = 2 * 79 * ALPHA_HBARC
    assert abs(cst - 227.51) < 5e-3
    Ea = 5.30
    a0 = cst / (4 * Ea)
    assert abs(a0 - 10.732) < 5e-4
    ds60 = a0 ** 2 / math.sin(math.radians(30)) ** 4
    assert abs(ds60 - 1842.7) < 0.06 and abs(ds60 / 100 - 18.43) < 5e-3
    assert abs(a0 ** 2 / 100 - 1.152) < 5e-4 and close(ds60 / a0 ** 2, 16)
    assert abs(cst / Ea - 42.93) < 5e-3
    # the radial Born integral for a screened potential, and the chord
    aa, q = 0.7, 1.9
    val = simpson(lambda r: math.exp(-aa * r) * math.sin(q * r), 0, 80, 80000)
    assert abs(val - q / (q * q + aa * aa)) < 1e-8
    k, thx = 1.3, 0.9
    kv, kp = (k, 0.0), (k * math.cos(thx), k * math.sin(thx))
    assert close(math.hypot(kv[0] - kp[0], kv[1] - kp[1]), 2 * k * math.sin(thx / 2))
    assert abs(4 / 197 - 0.0203) < 5e-5
    # Example 9: a hard sphere and the optical theorem
    kn = math.sqrt(2 * MN * 0.005) / HBARC
    assert abs(kn - 0.015534) < 5e-7
    x = kn * 6
    assert abs(x - 0.0932) < 5e-5
    sig = 4 * pi / kn ** 2 * math.sin(x) ** 2
    assert abs(4 * pi * 36 - 452.39) < 5e-3 and abs(sig - 451.08) < 5e-3 and abs(sig / 100 - 4.511) < 5e-4
    assert abs(pi * 36 / 100 - 1.131) < 5e-4
    # tan d1 = j1(x)/n1(x)
    d1 = math.atan((x * math.cos(x) - math.sin(x)) / (math.cos(x) + x * math.sin(x)))
    assert abs(d1 + x ** 3 / 3) < 2e-6 and abs(d1 + 2.68e-4) < 5e-7
    s1 = 12 * pi / kn ** 2 * math.sin(d1) ** 2
    assert abs(s1 - 0.0113) < 5e-5 and abs(s1 / sig - 2.5e-5) < 5e-7
    dl = -x
    zr, zi = math.sin(dl) * math.cos(dl), math.sin(dl) ** 2
    assert close(math.hypot(zr, zi - 0.5), 0.5) and close(zi, zr * zr + zi * zi)
    assert close(zi / kn, kn * sig / (4 * pi))
    # Example 10: identical nuclei at 90 degrees
    a12 = 36 * ALPHA_HBARC / (4 * 3.0)
    base = a12 ** 2 / math.sin(math.radians(45)) ** 4
    assert abs(a12 - 4.3199) < 5e-5 and abs(base - 74.65) < 5e-3
    assert abs(4 * base / 100 - 2.986) < 5e-4 and abs(2 * base / 100 - 1.493) < 5e-4 and abs(base / 100 - 0.746) < 5e-4
    assert abs(36 * ALPHA_HBARC / 3.0 - 17.28) < 5e-3
    assert close(0.25 * 4 + 0.75 * 0, 1.0)
    # exercises
    assert close(math.cos(math.radians(45)) ** 2, 0.5) and abs(math.cos(math.radians(60)) ** 2 - 0.25) < 1e-12
    assert abs(deg(math.acos(1 / math.sqrt(2))) - 45) < 1e-9          # j = 1, m = 1
    assert close(g(2.5, 2, 0.5), 6 / 5) and close(g(1.5, 2, 0.5), 4 / 5)
    assert abs(ov(2, 3) ** 2 - 0.8847) < 5e-5
    assert abs((2 * 79 * ALPHA_HBARC / (4 * 7.7)) ** 2 / 100 - 0.5456) < 5e-4
    assert abs(4 * pi * 25 / 100 - 3.142) < 5e-4
    return dict()


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if k % 2 else 2) * f(a + k * h) for k in range(1, n)))


def fig_cones(lang):
    L = {'en': dict(title='A spin is a direction; a measurement sees half the angle',
                    prep='prepared', meas='analyser', p='P = cos^{2}(θ/2)',
                    cone='j = 2: five cones, radius √6', axis='the axis is never reached',
                    note='Left: 60° gives 3/4 and 1/4. Right: cos θ = m/√(j(j+1)).'),
         'sr': dict(title='Спин је правац; мерење види половину угла',
                    prep='припремљен', meas='анализатор', p='P = cos^{2}(θ/2)',
                    cone='j = 2: пет конуса, полупречник √6', axis='оса се никад не достиже',
                    note='Лево: 60° даје 3/4 и 1/4. Десно: cos θ = m/√(j(j+1)).')}[lang]
    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    # left: the sphere of directions
    cx, cy, R = 135.0, 165.0, 85.0
    circ = [(cx + R * math.cos(2 * math.pi * k / 200), cy + R * math.sin(2 * math.pi * k / 200)) for k in range(201)]
    out.append(path(circ, GREY, 1.2))
    th = math.radians(60)
    out.extend(arrow((cx, cy), (cx, cy - R), BLUE, 2.2))
    out.extend(arrow((cx, cy), (cx + R * math.sin(th), cy - R * math.cos(th)), PINK, 2.2))
    arc = [(cx + 30 * math.sin(a), cy - 30 * math.cos(a)) for a in [th * k / 30 for k in range(31)]]
    out.append(path(arc, GOLD, 1.5))
    out.append(text(cx + 14, cy - 36, 'θ', GOLD, 12))
    out.append(text(cx - 8, cy - R - 8, L['prep'], BLUE, 11, 'end'))
    out.append(text(cx + R * math.sin(th) + 6, cy - R * math.cos(th) - 6, L['meas'], PINK, 11))
    out.append(text(cx, cy + R + 22, L['p'], WHITE, 12, 'middle'))
    # right: the cones for j = 2
    ox, oy, sc = 400.0, 165.0, 38.0
    rad = math.sqrt(6)
    semi = [(ox + sc * rad * math.cos(a), oy - sc * rad * math.sin(a))
            for a in [-math.pi / 2 + math.pi * k / 200 for k in range(201)]]
    out.append(path(semi, GREY, 1.2))
    out.append(line((ox, oy + sc * rad + 6), (ox, oy - sc * rad - 6), GREY, 1, dash='3 4'))
    for m in (2, 1, 0, -1, -2):
        r = math.sqrt(6 - m * m)
        col = PURPLE if m else GOLD
        out.append(line((ox, oy), (ox + sc * r, oy - sc * m), col, 1.8))
        out.append(line((ox, oy - sc * m), (ox + sc * r, oy - sc * m), GREY, 0.8, dash='2 3'))
        out.append(text(ox - 8, oy - sc * m + 4, f'm = {m}'.replace('-', '−'), WHITE, 10.5, 'end'))
    out.append(text(ox + 4, oy - sc * rad - 12, L['axis'], GREY, 10.5, 'middle'))
    out.append(text(ox + 20, oy + sc * rad + 22, L['cone'], PURPLE, 11, 'middle'))
    out.append(text(270, 306, L['note'], GREY, 10.8, 'middle'))
    out.append('</svg>')
    write('spin_cones', lang, out)


def fig_chord(lang):
    L = {'en': dict(title='Two circles of scattering theory',
                    k='k', kp="k'", q='q = 2k sin(θ/2)', born='Born: the amplitude is the transform of V at q',
                    uni='unitarity: k f_{l} lies on this circle', chord='chord = sin δ',
                    note='Left: the sphere of momenta. Right: Im(k f) = |k f|^{2}, the optical theorem.'),
         'sr': dict(title='Два круга теорије расејања',
                    k='k', kp="k'", q='q = 2k sin(θ/2)', born='Борн: амплитуда је трансформација од V у q',
                    uni='унитарност: k f_{l} лежи на овом кругу', chord='тетива = sin δ',
                    note='Лево: сфера импулса. Десно: Im(k f) = |k f|^{2}, оптичка теорема.')}[lang]
    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    cx, cy, R = 135.0, 160.0, 80.0
    circ = lambda x0, y0, r: [(x0 + r * math.cos(2 * math.pi * k / 200), y0 + r * math.sin(2 * math.pi * k / 200))
                              for k in range(201)]
    out.append(path(circ(cx, cy, R), GREY, 1.2))
    th = math.radians(70)
    A = (cx + R, cy)
    B = (cx + R * math.cos(th), cy - R * math.sin(th))
    out.extend(arrow((cx, cy), A, BLUE, 2.2))
    out.extend(arrow((cx, cy), B, BLUE, 2.2))
    out.extend(arrow(A, B, PINK, 2.0))
    assert close(math.hypot(A[0] - B[0], A[1] - B[1]), 2 * R * math.sin(th / 2))
    arc = [(cx + 26 * math.cos(a), cy - 26 * math.sin(a)) for a in [th * k / 30 for k in range(31)]]
    out.append(path(arc, GOLD, 1.5))
    out.append(text(cx + 30, cy - 12, 'θ', GOLD, 12))
    out.append(text(cx + R / 2, cy + 16, L['k'], BLUE, 12, 'middle', True))
    out.append(text(B[0] - 26, B[1] + 34, L['kp'], BLUE, 12, 'middle', True))
    out.append(text(A[0] - 2, B[1] + 10, L['q'], PINK, 11))
    out.append(text(cx + 18, cy + R + 24, L['born'], WHITE, 10.5, 'middle'))
    # the circle of unitarity: centre i/2, radius 1/2
    ox, oy, sc = 400.0, 225.0, 130.0
    P = lambda x, y: (ox + sc * x, oy - sc * y)
    out.append(line(P(-0.62, 0), P(0.62, 0), GREY, 1))
    out.append(line(P(0, -0.05), P(0, 1.12), GREY, 1))
    out.append(path([P(0.5 * math.cos(2 * math.pi * k / 200), 0.5 + 0.5 * math.sin(2 * math.pi * k / 200))
                     for k in range(201)], PURPLE, 1.8))
    dl = math.radians(50)
    z = (math.sin(dl) * math.cos(dl), math.sin(dl) ** 2)
    assert close(math.hypot(z[0], z[1]), math.sin(dl)) and close(math.hypot(z[0], z[1] - 0.5), 0.5)
    out.append(line(P(0, 0), P(*z), PINK, 2.2))
    out.append(dot(P(*z), 4, PINK))
    out.append(dot(P(0, 0.5), 2.5, GREY))
    arc = [P(0.16 * math.cos(a), 0.16 * math.sin(a)) for a in [dl * k / 30 for k in range(31)]]
    out.append(path(arc, GOLD, 1.5))
    out.append(text(P(0.2, 0.08)[0], P(0.2, 0.08)[1], 'δ', GOLD, 12))
    out.append(text(P(*z)[0] + 8, P(*z)[1] + 4, 'k f_{l}', PINK, 12))
    out.append(text(P(-0.42, 0.40)[0], P(-0.42, 0.40)[1], L['chord'], PINK, 10.5))
    out.append(text(ox, oy - sc * 1.0 - 26, L['uni'], PURPLE, 10.5, 'middle'))
    out.append(text(270, 306, L['note'], GREY, 10.8, 'middle'))
    out.append('</svg>')
    write('scattering_chord', lang, out)


def write(name, lang, out):
    check_labels(f'{name}_{lang}')
    body = '\n'.join(out)
    assert '\n\n' not in body
    (OUT / f'{name}_{lang}.svg').write_text(body + '\n', encoding='utf-8')


def main():
    checks()
    for lang in ('en', 'sr'):
        fig_cones(lang)
        fig_chord(lang)
    print('qm_examples_spin_scattering: numbers checked, 4 figures written to', OUT)


if __name__ == '__main__':
    main()
