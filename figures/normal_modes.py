#!/usr/bin/env python3
"""Figures of lesson `normal_modes_small_oscillations` (small oscillations and normal modes).

  normal_modes_chain      the five modes of a chain of five equal masses with fixed ends (computed
                          eigenvectors of the tridiagonal matrix) beside the dispersion curve
                          omega = 2 sqrt(kappa/m) sin(theta/2) with the five frequencies marked
  normal_modes_molecules  the two stretches and the bend of carbon dioxide and the three modes of
                          water, the arrows computed from the eigenvectors of the valence-force
                          models (centre of mass fixed, no net rotation: asserted)

The script also checks every number of the page: the coupled pendulums, the chain and its trial
vectors, the chain with two masses, carbon dioxide and its isotope, water and heavy water,
the zero-point energies.

Measured data (NIST): fundamentals of 12C16O2 2349.16, 667.38 and the Fermi pair 1388.15, 1285.40
(unperturbed 1333), of H2O 3657, 1595, 3756 and of D2O 2671, 1178, 2788 cm^-1 (Shimanouchi 1972,
NIST Chemistry WebBook); 13C16O2 antisymmetric stretch 2283.48, bend 648.91; the angle of water
104.4776 degrees and the bond 0.958 angstrom (Hoy and Bunker 1979, NIST CCCBDB); atomic masses
(NIST Atomic Weights and Isotopic Compositions).

Usage: python3 figures/normal_modes.py <out_dir>
"""
import math
import re
import sys
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24'
W, H = 540, 320
LABELS = []          # (name, lang, x, y, string, size, anchor) for the check of the viewBox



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
    LABELS.append((x, y, s, size, anchor, bold))
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def ring(p, r, color, width, dash=None):
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"{extra}/>')


def poly(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return ('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
            + f'" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
              f'stroke-linejoin="round"{extra}/>')


def head(p, q, color, size=6.0):
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    ux, uy = dx / n, dy / n
    b = (q[0] - size * ux, q[1] - size * uy)
    l = (b[0] - 0.5 * size * uy, b[1] + 0.5 * size * ux)
    r = (b[0] + 0.5 * size * uy, b[1] - 0.5 * size * ux)
    return (f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {l[0]:.2f} {l[1]:.2f} L {r[0]:.2f} {r[1]:.2f} Z" '
            f'fill="{color}" stroke="none"/>')


def check_labels(name, lang):
    """Every label stays inside the viewBox (width estimated at 0.52 em per character, 0.56 em in bold)."""
    for x, y, s, size, anchor, bold in LABELS:
        plain = re.sub(r'[\^_]\{([^}]*)\}', r'\1', s)
        w = (0.56 if bold else 0.52) * size * len(plain)
        x0 = x - w if anchor == 'end' else (x - w / 2 if anchor == 'middle' else x)
        assert 4 <= x0 and x0 + w <= W - 4 and size <= y <= H - 4, (name, lang, s, x0, x0 + w, y)
    LABELS.clear()


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    check_labels(name, lang)
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def num(x, digits, lang):
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s



# ---------------------------------------------------------------- the mathematics

M_H, M_D, M_C, M_C13, M_O = 1.00782503223, 2.01410177812, 12.0, 13.00335483507, 15.99491461957
C_LIGHT = 2.99792458e10            # cm/s
AMU = 1.66053906660e-27            # kg
UNIT = 4 * math.pi ** 2 * C_LIGHT ** 2 * AMU      # N/m per (cm^-1)^2 u
EV = 8065.544                      # cm^-1 per eV
ME_PER_U = 1822.888                # electron masses per u
ANGLE = 104.4776                   # degrees, water
BOND = 0.958                       # angstrom, water
CO2 = {'nu1': 1333.0, 'nu2': 667.38, 'nu3': 2349.16, 'nu3_13': 2283.48, 'nu2_13': 648.91}
H2O = (3657.0, 1595.0, 3756.0)
D2O = (2671.0, 1178.0, 2788.0)


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(a), abs(b))


def jacobi(A):
    """Eigenvalues and eigenvectors (columns) of a real symmetric matrix, by Jacobi rotations."""
    n = len(A)
    A = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for _ in range(100):
        off = sum(A[i][j] ** 2 for i in range(n) for j in range(n) if i != j)
        if off < 1e-22 * max(1.0, sum(A[i][i] ** 2 for i in range(n))):
            break
        for p in range(n):
            for q in range(p + 1, n):
                if abs(A[p][q]) < 1e-300:
                    continue
                th = 0.5 * math.atan2(2 * A[p][q], A[q][q] - A[p][p])
                c, s = math.cos(th), math.sin(th)
                for k in range(n):
                    A[k][p], A[k][q] = c * A[k][p] - s * A[k][q], s * A[k][p] + c * A[k][q]
                for k in range(n):
                    A[p][k], A[q][k] = c * A[p][k] - s * A[q][k], s * A[p][k] + c * A[q][k]
                for k in range(n):
                    V[k][p], V[k][q] = c * V[k][p] - s * V[k][q], s * V[k][p] + c * V[k][q]
    order = sorted(range(n), key=lambda i: A[i][i])
    return [A[i][i] for i in order], [[V[k][i] for k in range(n)] for i in order]


def modes(K, m):
    """Modes of the pair (K, diag m): eigenvalues and the vectors a = M^{-1/2} x."""
    n = len(m)
    D = [[K[i][j] / math.sqrt(m[i] * m[j]) for j in range(n)] for i in range(n)]
    lam, X = jacobi(D)
    return lam, [[x[i] / math.sqrt(m[i]) for i in range(n)] for x in X]


def chain_matrix(n):
    return [[2.0 if i == j else (-1.0 if abs(i - j) == 1 else 0.0) for j in range(n)] for i in range(n)]


def rayleigh(K, m, a):
    n = len(a)
    return (sum(a[i] * K[i][j] * a[j] for i in range(n) for j in range(n))
            / sum(m[i] * a[i] ** 2 for i in range(n)))


def water_geometry():
    h = math.radians(ANGLE / 2)
    # oxygen at the origin, the hydrogens below it; lengths in units of the bond
    return [(0.0, 0.0), (-math.sin(h), -math.cos(h)), (math.sin(h), -math.cos(h))]


def water_K(k, kt):
    """Cartesian stiffness matrix (x_O, y_O, x_1, y_1, x_2, y_2) of the valence-force model
    V = k (dr1^2 + dr2^2)/2 + kt (r dtheta)^2/2, from Wilson's vectors."""
    P = water_geometry()
    e1, e2 = P[1], P[2]
    phi = math.radians(ANGLE)
    c, s = math.cos(phi), math.sin(phi)
    rows = []
    for e in (e1, e2):
        row = [0.0] * 6
        k0 = 2 if e is e1 else 4
        row[k0], row[k0 + 1] = e
        row[0], row[1] = -e[0], -e[1]
        rows.append(row)
    s1 = ((c * e1[0] - e2[0]) / s, (c * e1[1] - e2[1]) / s)
    s2 = ((c * e2[0] - e1[0]) / s, (c * e2[1] - e1[1]) / s)
    rows.append([-(s1[0] + s2[0]), -(s1[1] + s2[1]), s1[0], s1[1], s2[0], s2[1]])
    f = (k, k, kt)
    return [[sum(f[r] * rows[r][i] * rows[r][j] for r in range(3)) for j in range(6)] for i in range(6)]


def water_formula(k, kt, mY, mX=M_O):
    """The three wavenumbers from the two blocks: (symmetric stretch, bend, antisymmetric stretch)."""
    h = math.radians(ANGLE / 2)
    s, c = math.sin(h), math.cos(h)
    y, x = 1 / mY, 1 / mX
    g11, g22 = y + 2 * x * c * c, 2 * y + 4 * x * s * s
    g12 = -2 * math.sqrt(2) * x * s * c
    assert close(g11 * g22 - g12 ** 2, 2 * y * (y + 2 * x))
    tr, det = k * g11 + kt * g22, k * kt * 2 * y * (y + 2 * x)
    r = math.sqrt(tr * tr - 4 * det)
    return math.sqrt((tr + r) / 2), math.sqrt((tr - r) / 2), math.sqrt(k * (y + 2 * x * s * s))


def water_fit():
    """k from the antisymmetric stretch, kt from the bend (bisection)."""
    h = math.radians(ANGLE / 2)
    k = H2O[2] ** 2 / (1 / M_H + 2 / M_O * math.sin(h) ** 2)
    lo, hi = 1e3, 1e7
    for _ in range(200):
        mid = (lo + hi) / 2
        if water_formula(k, mid, M_H)[1] < H2O[1]:
            lo = mid
        else:
            hi = mid
    return k, lo


def water_modes(k, kt, mY):
    m = [M_O, M_O, mY, mY, mY, mY]
    lam, A = modes(water_K(k, kt), m)
    P = water_geometry()
    out = []
    for l, a in zip(lam[3:], A[3:]):
        d = [(a[0], a[1]), (a[2], a[3]), (a[4], a[5])]
        mm = [M_O, mY, mY]
        px = sum(mm[i] * d[i][0] for i in range(3))
        py = sum(mm[i] * d[i][1] for i in range(3))
        L = sum(mm[i] * (P[i][0] * d[i][1] - P[i][1] * d[i][0]) for i in range(3))
        assert abs(px) < 1e-7 and abs(py) < 1e-7 and abs(L) < 1e-7, (px, py, L)
        out.append((math.sqrt(l), d))
    assert all(abs(l) < 1e-5 * lam[5] for l in lam[:3]), lam          # two translations, one rotation
    return out


def checks():
    R = {}
    # --- two coupled pendulums: g/l = 9.81, kappa/m = 0.5
    p, c = 9.81, 0.5
    lam, _ = modes([[p + c, -c], [-c, p + c]], [1.0, 1.0])
    w1, w2 = math.sqrt(lam[0]), math.sqrt(lam[1])
    assert close(lam[0], p) and close(lam[1], p + 2 * c)
    assert f'{w1:.3f}' == '3.132' and f'{w2:.3f}' == '3.288'
    assert f'{2 * math.pi / w1:.3f}' == '2.006'
    assert f'{math.pi / (w2 - w1):.1f}' == '20.2' and f'{2 * math.pi / (w2 - w1):.1f}' == '40.3'
    assert f'{(w1 + w2) / 2:.3f}' == '3.210' and f'{(w2 - w1) / 2:.4f}' == '0.0779'
    # the motion from (1, 0) at rest: the second pendulum has everything at t = pi/(w2 - w1)
    t = math.pi / (w2 - w1)
    th1 = (math.cos(w1 * t) + math.cos(w2 * t)) / 2
    assert abs(th1) < 1e-12
    assert f'{20.2 / 1.957:.0f}' == '10' and f'{2 * math.pi / ((w1 + w2) / 2):.3f}' == '1.957'
    R['pendulums'] = (w1, w2, t)
    # --- the double pendulum of lesson lagrangian_mechanics_inertia
    for x, r in ((2 - math.sqrt(2), math.sqrt(2)), (2 + math.sqrt(2), -math.sqrt(2))):
        assert close(2 - x * (2 + r), 0, 1e-12) and close(r - x * (1 + r), 0, 1e-12)
    # --- the chain: N = 3 and N = 5
    for n in (3, 5, 12):
        lam, A = modes(chain_matrix(n), [1.0] * n)
        for k in range(1, n + 1):
            th = k * math.pi / (n + 1)
            assert close(lam[k - 1], 4 * math.sin(th / 2) ** 2, 1e-9)
            a = A[k - 1]
            sgn = 1 if a[0] > 0 else -1
            nrm = math.sqrt(sum(math.sin(j * th) ** 2 for j in range(1, n + 1)))
            assert all(abs(sgn * a[j - 1] - math.sin(j * th) / nrm) < 1e-8 for j in range(1, n + 1))
    lam3, _ = modes(chain_matrix(3), [1.0] * 3)
    assert close(lam3[0], 2 - math.sqrt(2)) and close(lam3[1], 2) and close(lam3[2], 2 + math.sqrt(2))
    K3 = chain_matrix(3)
    assert close(rayleigh(K3, [1] * 3, [1, 1, 1]), 2 / 3) and close(rayleigh(K3, [1] * 3, [1, 1.5, 1]), 10 / 17)
    assert f'{2 / 3:.3f}' == '0.667' and f'{10 / 17:.4f}' == '0.5882' and f'{lam3[0]:.4f}' == '0.5858'
    assert f'{math.sqrt(10 / 17) / math.sqrt(lam3[0]) - 1:.4f}' == '0.0021'
    # an added mass lowers every tone, a constraint raises them (interlacing)
    lam_heavy, _ = modes(K3, [1.0, 2.0, 1.0])
    assert all(lam_heavy[i] <= lam3[i] + 1e-12 for i in range(3))
    assert f'{lam_heavy[0]:.3f}' == '0.382' and f'{lam_heavy[1]:.3f}' == '2.000' and f'{lam_heavy[2]:.3f}' == '2.618'
    lam2, _ = modes(chain_matrix(2), [1.0, 1.0])          # the third mass held fixed
    assert lam3[0] <= lam2[0] <= lam3[1] <= lam2[1] <= lam3[2] and close(lam2[0], 1) and close(lam2[1], 3)
    w5 = [2 * math.sin(k * math.pi / 12) for k in range(1, 6)]
    assert [f'{w:.3f}' for w in w5] == ['0.518', '1.000', '1.414', '1.732', '1.932']
    # the limit of the string: omega_k/omega_1 -> k
    assert f'{math.sin(2 * math.pi / 202) / math.sin(math.pi / 202):.4f}' == '1.9998'
    assert f'{w5[1] / w5[0]:.3f}' == '1.932'
    R['chain5'] = w5
    # --- the chain with two masses: m1 = 1, m2 = 2, kappa = 1
    m1, m2, kap = 1.0, 2.0, 1.0
    def branches(phi):
        b, cc = 2 * kap * (m1 + m2), 4 * kap ** 2 * math.sin(phi / 2) ** 2
        r = math.sqrt(b * b - 4 * m1 * m2 * cc)
        return (b - r) / (2 * m1 * m2), (b + r) / (2 * m1 * m2)
    assert close(branches(0)[0], 0) and close(branches(0)[1], 3)
    assert close(branches(math.pi)[0], 1) and close(branches(math.pi)[1], 2)
    assert f'{math.sqrt(2):.3f}' == '1.414' and f'{math.sqrt(3):.3f}' == '1.732'
    # a finite chain of 6 cells with fixed ends has no frequency in the gap
    n = 12
    lam, _ = modes(chain_matrix(n), [m1 if i % 2 == 0 else m2 for i in range(n)])
    assert not any(1 + 1e-9 < l < 2 - 1e-9 for l in lam) and max(lam) < 3
    # --- carbon dioxide
    ratio = math.sqrt(1 + 2 * M_O / M_C)
    assert f'{ratio:.4f}' == '1.9146' and f'{CO2["nu3"] / CO2["nu1"]:.3f}' == '1.762'
    for kap, cc in ((1.0, 0.0), (1.0, 0.08)):
        Kc = [[kap, -kap + cc, -cc], [-kap + cc, 2 * kap - 2 * cc, -kap + cc], [-cc, -kap + cc, kap]]
        lam, A = modes(Kc, [M_O, M_C, M_O])
        assert abs(lam[0]) < 1e-12 and close(lam[1], (kap + cc) / M_O) and close(lam[2], (kap - cc) * (1 / M_O + 2 / M_C))
        assert abs(A[1][1]) < 1e-9 and close(A[2][1] / A[2][0], -2 * M_O / M_C)
    s_plus = CO2['nu1'] ** 2 * M_O * UNIT                           # kappa + c, N/m
    s_minus = CO2['nu3'] ** 2 / (1 / M_O + 2 / M_C) * UNIT          # kappa - c
    kap, cc = (s_plus + s_minus) / 2, (s_plus - s_minus) / 2
    assert f'{s_plus:.0f}' == '1675' and f'{s_minus:.0f}' == '1419'
    assert f'{kap:.0f}' == '1547' and f'{cc:.0f}' == '128' and f'{cc / kap:.3f}' == '0.083'
    # with no coupling and kappa from the antisymmetric line, the symmetric line would be at
    assert f'{CO2["nu3"] / ratio:.0f}' == '1227'
    f13 = math.sqrt((1 / M_O + 2 / M_C13) / (1 / M_O + 2 / M_C))
    assert f'{f13:.4f}' == '0.9715' and f'{CO2["nu3"] * f13:.1f}' == '2282.3'
    assert f'{CO2["nu3"] - CO2["nu3"] * f13:.1f}' == '66.9' and f'{CO2["nu3"] - CO2["nu3_13"]:.1f}' == '65.7'
    assert f'{CO2["nu2"] * f13:.1f}' == '648.4'
    assert f'{(1388.15 + 1285.40) / 2:.0f}' == '1337' and f'{2 * CO2["nu2"]:.0f}' == '1335'
    # the bend: zero modes (1,1,1), (1,0,-1) and one vibration
    Kb = [[1, -2, 1], [-2, 4, -2], [1, -2, 1]]
    lam, A = modes([[float(v) for v in r] for r in Kb], [M_O, M_C, M_O])
    assert abs(lam[0]) < 1e-12 and abs(lam[1]) < 1e-12 and close(lam[2], 2 / M_O + 4 / M_C)
    kb = CO2['nu2'] ** 2 / (2 / M_O + 4 / M_C) * UNIT
    assert f'{kb:.1f}' == '57.3'
    zp = (CO2['nu1'] + 2 * 667 + 2349) / 2
    assert zp == 2508.0 and f'{zp / EV:.3f}' == '0.311'
    R['co2'] = (ratio, kap, cc, f13)
    # --- water
    k, kt = water_fit()
    assert f'{k * UNIT:.0f}' == '777' and f'{kt * UNIT:.1f}' == '70.3'
    nu = water_formula(k, kt, M_H)
    assert f'{nu[0]:.0f}' == '3702' and f'{nu[1]:.0f}' == '1595' and f'{nu[2]:.0f}' == '3756'
    assert f'{(nu[0] - H2O[0]) / H2O[0] * 100:.1f}' == '1.2'
    wm = water_modes(k, kt, M_H)
    got = sorted(w for w, _ in wm)
    assert all(close(a, b, 1e-7) for a, b in zip(got, sorted(nu))), (got, nu)
    nd = water_formula(k, kt, M_D)
    assert [f'{v:.0f}' for v in nd] == ['2680', '1163', '2752'], nd
    assert all(close(a, b, 1e-7) for a, b in zip(sorted(w for w, _ in water_modes(k, kt, M_D)), sorted(nd)))
    assert f'{nd[2] / nu[2]:.4f}' == '0.7327' and f'{D2O[2] / H2O[2]:.4f}' == '0.7423'
    assert f'{math.sqrt(M_H / M_D):.4f}' == '0.7074'
    zw = sum(H2O) / 2
    assert zw == 4504.0 and f'{zw / EV:.3f}' == '0.558'
    assert f'{sum(D2O) / 2:.1f}' == '3318.5' and f'{(zw - sum(D2O) / 2) / EV:.3f}' == '0.147'
    # harmonic wavenumbers of water (NIST CCCBDB): 3832, 1649, 3943
    assert f'{(3832 - 3657) / 3832 * 100:.1f}' == '4.6' and f'{(2396 - 2349) / 2396 * 100:.1f}' == '2.0'
    assert f'{M_C * M_O / (M_C + M_O):.3f}' == '6.856' and f'{M_C * M_O / (M_C + M_O) * ME_PER_U:.0f}' == '12498'
    R['water'] = (k, kt, nu, nd, wm)
    # --- the hydrogen molecular ion (numbers of lesson many_particle_born_oppenheimer)
    r = math.sqrt(918.08 / 1835.24)
    assert f'{r:.4f}' == '0.7073' and f'{0.288 * r:.3f}' == '0.204' and f'{0.1441 * r:.4f}' == '0.1019'
    assert f'{0.1425 - 0.1011:.4f}' == '0.0414' and f'{2.692 - 2.650:.3f}' == '0.042'
    # --- the small parameter for oxygen against carbon: reduced mass of C and O
    mu = M_C * M_O / (M_C + M_O) * ME_PER_U
    assert f'{mu ** -0.25:.3f}' == '0.095' and f'{(918.08) ** -0.25:.4f}' == '0.1817'
    return R


# ---------------------------------------------------------------- the figures

TXT = {
    'chain_title': {'en': 'Five masses on six springs: five modes, five tones',
                    'sr': 'Пет маса на шест опруга: пет модова, пет тонова'},
    'mode': {'en': 'k = ', 'sr': 'k = '},
    'disp': {'en': 'ω / ω_{0} = 2 sin(θ/2)', 'sr': 'ω / ω_{0} = 2 sin(θ/2)'},
    'theta': {'en': 'θ = kπ/6', 'sr': 'θ = kπ/6'},
    'mol_title': {'en': 'Modes of carbon dioxide and of water (computed arrows)',
                  'sr': 'Модови угљен-диоксида и воде (израчунате стрелице)'},
    'sym': {'en': 'symmetric stretch', 'sr': 'симетрично истезање'},
    'anti': {'en': 'antisymmetric stretch', 'sr': 'антисиметрично истезање'},
    'bend': {'en': 'bend', 'sr': 'савијање'},
}


def arrow(p, q, color, width=1.8):
    if math.hypot(q[0] - p[0], q[1] - p[1]) < 1.5:
        return []
    return [line(p, q, color, width), head(p, q, color, 5.5)]


def fig_chain(lang, R):
    n = 5
    lam, A = modes(chain_matrix(n), [1.0] * n)
    body = [text(24, 30, TXT['chain_title'][lang], WHITE, 13, bold=True)]
    x0, x1 = 60.0, 270.0
    dx = (x1 - x0) / (n + 1)
    for k in range(1, n + 1):
        yc = 40 + 47 * k
        a = A[k - 1]
        if a[0] < 0:
            a = [-v for v in a]
        amax = max(abs(v) for v in a)
        th = k * math.pi / (n + 1)
        body.append(line((x0, yc), (x1, yc), GREY, 0.8, dash='3 4', opacity=0.6))
        # the envelope is the sine through the computed displacements, scaled as they are
        scale = 16 / amax
        nrm = math.sqrt(sum(math.sin(j * th) ** 2 for j in range(1, n + 1)))
        env = [(x0 + dx * (j / 20), yc - scale * math.sin(j / 20 * th) / nrm) for j in range(0, 20 * (n + 1) + 1)]
        body.append(poly(env, BLUE, 1.0, opacity=0.55))
        body.append(dot((x0, yc), 2.5, GREY))
        body.append(dot((x1, yc), 2.5, GREY))
        for j in range(1, n + 1):
            p = (x0 + dx * j, yc - scale * a[j - 1])
            body.append(line((x0 + dx * j, yc), p, PINK, 1.4))
            body.append(dot(p, 4.0, GOLD))
        body.append(text(22, yc + 4, f'{TXT["mode"][lang]}{k}', GREY, 11))
    # the dispersion curve
    ox, oy, wx, wy = 330.0, 268.0, 170.0, 190.0
    body.append(line((ox, oy), (ox + wx + 8, oy), GREY, 1))
    body.append(line((ox, oy), (ox, oy - wy - 8), GREY, 1))
    curve = [(ox + wx * t / 100, oy - wy * math.sin(math.pi * t / 200)) for t in range(101)]
    body.append(poly(curve, BLUE, 2))
    for v, lab in ((0, '0'), (1, '1'), (2, '2')):
        y = oy - wy * v / 2
        body.append(line((ox - 4, y), (ox, y), GREY, 1))
        body.append(text(ox - 8, y + 4, lab, GREY, 10, anchor='end'))
    body.append(text(ox, oy + 16, '0', GREY, 10, anchor='middle'))
    body.append(text(ox + wx, oy + 16, 'π', GREY, 10, anchor='middle'))
    body.append(line((ox + wx, oy), (ox + wx, oy + 4), GREY, 1))
    body.append(text(ox + wx / 2, oy + 32, TXT['theta'][lang], GREY, 11, anchor='middle'))
    body.append(text(ox + 8, oy - wy - 14, TXT['disp'][lang], WHITE, 11))
    for k in range(1, n + 1):
        th = k * math.pi / (n + 1)
        w = math.sqrt(lam[k - 1])
        assert close(w, R['chain5'][k - 1])
        p = (ox + wx * th / math.pi, oy - wy * w / 2)
        body.append(line((p[0], oy), p, GREY, 0.8, dash='2 3', opacity=0.7))
        body.append(dot(p, 4.0, GOLD))
        body.append(text(p[0] + 7, p[1] + 13, num(w, 3, lang), GOLD, 10))
    write('normal_modes_chain', lang, body)


def atom(p, r, color, label):
    return [f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="#050811" stroke="{color}" stroke-width="2"/>',
            text(p[0], p[1] + 3.5, label, color, 10, anchor='middle', bold=True)]


def fig_molecules(lang, R):
    body = [text(24, 30, TXT['mol_title'][lang], WHITE, 13, bold=True)]
    cm = 'cm^{−1}'
    # carbon dioxide: three rows
    cx, half = 140.0, 72.0
    stretch_sym = [(-1.0, 0.0), (0.0, 0.0), (1.0, 0.0)]
    anti = [(M_C, 0.0), (-2 * M_O, 0.0), (M_C, 0.0)]
    bendv = [(0.0, -M_C), (0.0, 2 * M_O), (0.0, -M_C)]
    rows = [('sym', stretch_sym, '1333'), ('anti', anti, '2349'), ('bend', bendv, '667')]
    mm = [M_O, M_C, M_O]
    pos = [(-1.0, 0.0), (0.0, 0.0), (1.0, 0.0)]
    for r, (key, vec, nu) in enumerate(rows):
        yc = 98 + 78 * r
        assert abs(sum(mm[i] * vec[i][0] for i in range(3))) < 1e-9
        assert abs(sum(mm[i] * vec[i][1] for i in range(3))) < 1e-9
        assert abs(sum(mm[i] * (pos[i][0] * vec[i][1] - pos[i][1] * vec[i][0]) for i in range(3))) < 1e-9
        big = max(math.hypot(*v) for v in vec)
        P = [(cx - half, yc), (cx, yc), (cx + half, yc)]
        body.append(line(P[0], P[2], GREY, 1.5))
        for i in range(3):
            d = (vec[i][0] / big * 20, -vec[i][1] / big * 20)
            n_ = math.hypot(*d)
            if n_ > 1.5:
                start = (P[i][0] + d[0] / n_ * 12, P[i][1] + d[1] / n_ * 12)
                body += arrow(start, (start[0] + d[0], start[1] + d[1]), PINK)
        body += atom(P[0], 10, BLUE, 'O') + atom(P[1], 10, GOLD, 'C') + atom(P[2], 10, BLUE, 'O')
        body.append(text(cx, yc - 30 if key != 'bend' else yc - 40, f'{TXT[key][lang]}, {nu} {cm}', WHITE, 11, anchor='middle'))
    body.append(line((270, 50), (270, 300), GREY, 0.8, dash='3 5', opacity=0.5))
    # water: three rows, the modes computed in Cartesian coordinates
    k, kt, nu, nd, wm = R['water']
    G = water_geometry()
    labels = {0: ('bend', '1595'), 1: ('sym', '3657'), 2: ('anti', '3756')}
    order = sorted(range(3), key=lambda i: wm[i][0])
    slots = {1: 0, 2: 1, 0: 2}            # rows: symmetric stretch, antisymmetric stretch, bend
    cxw, sc = 400.0, 44.0
    for rank, i in enumerate(order):
        w, d = wm[i]
        key, lab = labels[rank]
        # the mirror x -> -x: symmetric modes have d_x(H1) = -d_x(H2), the antisymmetric one the opposite
        symm = abs(d[1][0] + d[2][0]) < 1e-6 and abs(d[1][1] - d[2][1]) < 1e-6
        antis = abs(d[1][0] - d[2][0]) < 1e-6 and abs(d[1][1] + d[2][1]) < 1e-6
        assert (symm and key in ('bend', 'sym')) or (antis and key == 'anti'), (key, d)
        yc = 80 + 82 * slots[rank]
        P = [(cxw + sc * g[0], yc - sc * g[1]) for g in G]
        if d[1][0] > 0 and key != 'anti':
            d = [(-u, -v) for u, v in d]
        big = max(math.hypot(*v) for v in d)
        body.append(line(P[0], P[1], GREY, 1.5))
        body.append(line(P[0], P[2], GREY, 1.5))
        for j in range(3):
            v = (d[j][0] / big * 15, -d[j][1] / big * 15)
            n_ = math.hypot(*v)
            if n_ > 1.5:
                rad = 12 if j == 0 else 10
                start = (P[j][0] + v[0] / n_ * rad, P[j][1] + v[1] / n_ * rad)
                body += arrow(start, (start[0] + v[0], start[1] + v[1]), PINK)
        body += atom(P[0], 10, BLUE, 'O') + atom(P[1], 8, WHITE, 'H') + atom(P[2], 8, WHITE, 'H')
        body.append(text(cxw, yc - 22, f'{TXT[key][lang]}, {lab} {cm}', WHITE, 11, anchor='middle'))
    write('normal_modes_molecules', lang, body)


def main():
    R = checks()
    for lang in ('en', 'sr'):
        fig_chain(lang, R)
        fig_molecules(lang, R)
    print('all checks passed')
    w1, w2, t = R['pendulums']
    print(f'pendulums: omega = {w1:.4f}, {w2:.4f}; full exchange after {t:.2f} s')
    print('chain of five: omega/omega_0 =', ' '.join(f'{w:.3f}' for w in R['chain5']))
    ratio, kap, cc, f13 = R['co2']
    print(f'CO2: ratio {ratio:.4f} (measured 1.762), kappa = {kap:.0f} N/m, coupling = {cc:.0f} N/m, 13C factor {f13:.5f}')
    k, kt, nu, nd, wm = R['water']
    print(f'water: k = {k * UNIT:.1f} N/m, k_theta = {kt * UNIT:.2f} N/m; H2O {nu[0]:.1f} {nu[1]:.1f} {nu[2]:.1f}; '
          f'D2O {nd[0]:.1f} {nd[1]:.1f} {nd[2]:.1f}')


if __name__ == '__main__':
    main()
