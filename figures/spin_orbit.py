#!/usr/bin/env python3
"""Figures and numbers of lesson `spin_orbit_coupling`: spin-orbit coupling, the Thomas half, the fine structure of hydrogen.

    python3 figures/spin_orbit.py <out_dir>

writes thomas_{en,sr}.svg and levels_{en,sr}.svg, and checks every number of the page:

* the Thomas turn: pure boosts of 2+1 Lorentz matrices are composed round a regular polygon of velocities; the
  rotation that is left is the sum of the defects of the thin triangles (Reference Point 55.1), and for many sides
  it is the area of the hyperbolic disc, 2 pi (gamma - 1), backwards;
* the eigenvalues of L.S: the matrix of L.S on the states |m_l, m_s> satisfies (M - l/2)(M + (l+1)/2) = 0, trace 0;
* <r^-3> of the hydrogen states 2p, 3p, 3d by numerical integration;
* the three corrections of order alpha^4 m c^2 (kinetic, spin-orbit, Darwin), their sum, Dirac's formula;
* the numbers of the examples and exercises (fields, frequencies, sodium, H-alpha, magic numbers).

Constants: CODATA 2022 (c, h, e are exact).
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


def rich(s, size):
    """^{...} becomes a raised and _{...} a lowered, smaller tspan."""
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
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def polyline(points, color, width, dash=None, opacity=None, fill='none', fill_opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + (' Z' if fill != 'none' else '')
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    extra += f' fill-opacity="{fill_opacity}"' if fill_opacity else ''
    return (f'  <path d="{d}" fill="{fill}" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{extra}/>')


def line(p, q, color, width, dash=None, opacity=None):
    return polyline([p, q], color, width, dash, opacity)


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def ring(p, r, color, width, dash=None):
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"{extra}/>')


def arrow(p, q, color, width, head=5.0):
    """A segment from p to q with a filled head at q."""
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    ux, uy = dx / n, dy / n
    base = (q[0] - head * ux, q[1] - head * uy)
    left = (base[0] - 0.45 * head * uy, base[1] + 0.45 * head * ux)
    right = (base[0] + 0.45 * head * uy, base[1] - 0.45 * head * ux)
    return [line(p, base, color, width), polyline([q, left, right], color, 0.6, fill=color)]


def num(x, lang, digits=2):
    s = f'{x:.{digits}f}'.replace('-', '−')
    return s.replace('.', ',') if lang == 'sr' else s


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def close(a, b, tol):
    return abs(a - b) <= tol


def rel(a, b, tol):
    return abs(a - b) <= tol * abs(b)


# ---------------------------------------------------------------- constants (CODATA 2022)
C = 299792458.0                      # m/s, exact
H = 6.62607015e-34                   # J s, exact
E_CH = 1.602176634e-19               # C, exact
HBAR = H / (2 * math.pi)
ALPHA = 1 / 137.035999177
MC2 = 510998.95069                   # eV
M_E = MC2 * E_CH / C ** 2            # kg
G_S = 2.00231930436092
M_RATIO = 1 / 1836.152673426         # electron mass over proton mass
A0 = HBAR / (M_E * C * ALPHA)        # Bohr radius, m
MU_B = E_CH * HBAR / (2 * M_E)       # Bohr magneton, J/T
H_EV = H / E_CH                      # eV s
HC = H * C / E_CH * 1e9              # eV nm
A4 = ALPHA ** 4 * MC2 * 1e6          # alpha^4 m c^2 in micro-eV
LAMB_MHZ = 1057.845                  # measured 2s1/2 - 2p1/2, MHz
MEASURED_MHZ = 10969.0               # measured 2p3/2 - 2p1/2, MHz (as in lesson `hyperbolic_reflections_born_oppenheimer`)


def ghz(micro_ev):
    return micro_ev * 1e-6 / H_EV / 1e9


# ---------------------------------------------------------------- the Thomas turn from boosts
def boost(bx, by):
    """Lorentz matrix on (ct, x, y) of the pure boost to the frame that moves with the velocity (bx, by) c."""
    b2 = bx * bx + by * by
    if b2 == 0:
        return [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]]
    g = 1 / math.sqrt(1 - b2)
    f = (g - 1) / b2
    return [[g, -g * bx, -g * by], [-g * bx, 1 + f * bx * bx, f * bx * by], [-g * by, f * bx * by, 1 + f * by * by]]


def mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def wigner_step(b0, b1):
    """boost(b1) boost(b0)^-1 = rotation(w) boost(u): returns w.  The first row is the row of boost(u), the
    first column is that row turned by w."""
    m = mul(boost(*b1), boost(-b0[0], -b0[1]))
    w = math.atan2(m[2][0], m[1][0]) - math.atan2(m[0][2], m[0][1])
    return (w + math.pi) % (2 * math.pi) - math.pi


def lap(beta, n):
    """Turn of a gyroscope (in the axes of the laboratory, boosted) after one lap round the regular n-gon of
    velocities of radius beta, walked counterclockwise."""
    vs = [(beta * math.cos(2 * math.pi * k / n), beta * math.sin(2 * math.pi * k / n)) for k in range(n + 1)]
    return sum(wigner_step(vs[k], vs[k + 1]) for k in range(n))


def defect_isosceles(eta, apex):
    """Defect of the hyperbolic triangle (curvature -1) with two sides eta and the angle apex between them:
    the base angles obey cot B = cosh(eta) tan(apex / 2)."""
    b = math.atan2(1.0, math.cosh(eta) * math.tan(apex / 2))
    return math.pi - apex - 2 * b


def defect_right(a, b):
    """Defect of the right triangle with the legs a, b (HyperbolicQuantum.wignerAngle_eq_defect)."""
    return math.pi / 2 - math.atan(math.tanh(a) / math.sinh(b)) - math.atan(math.tanh(b) / math.sinh(a))


def check_thomas():
    beta = 0.6
    gamma = 1 / math.sqrt(1 - beta * beta)
    eta = math.atanh(beta)
    assert close(gamma, 1.25, 1e-12) and close(math.cosh(eta), gamma, 1e-12)
    full = 2 * math.pi * (gamma - 1)
    assert close(math.degrees(full), 90.0, 1e-9)
    out = {}
    for n in (12, 3600):
        d = defect_isosceles(eta, 2 * math.pi / n)
        # the same triangle as two right triangles: tanh a = tanh(eta) cos(A/2), sinh b = sinh(eta) sin(A/2)
        a = math.atanh(math.tanh(eta) * math.cos(math.pi / n))
        b = math.asinh(math.sinh(eta) * math.sin(math.pi / n))
        assert close(d, 2 * defect_right(a, b), 1e-12)
        turn = lap(beta, n)
        assert close(turn, -n * d, 1e-9), (turn, -n * d)      # the turn is the sum of the defects, backwards
        out[n] = n * d
    assert rel(out[3600], full, 1e-6)
    assert close(math.degrees(out[12]), 84.4, 0.05)
    # the exact rate (gamma^2 / (gamma + 1)) beta^2 equals gamma - 1; for small speeds it is beta^2 / 2
    for bb in (0.01, 0.3, 0.6, 0.8, 0.99):
        g = 1 / math.sqrt(1 - bb * bb)
        assert rel(g * g * bb * bb / (g + 1), g - 1, 1e-9)
        assert bb * bb / 2 <= g - 1
    assert close(360 * (1 / math.sqrt(1 - 0.64) - 1), 240.0, 1e-9)          # exercise: v = 0.8 c
    # hydrogen, the ground orbit of Bohr: beta = alpha
    lap1 = 2 * math.pi * (1 / math.sqrt(1 - ALPHA ** 2) - 1)
    assert rel(lap1, math.pi * ALPHA ** 2, 1e-4) and close(lap1 * 1e4, 1.673, 0.001)
    assert close(math.degrees(lap1) * 3600, 34.5, 0.05)
    f1 = ALPHA * C / (2 * math.pi * A0)                                      # laps per second
    assert rel(f1, 6.580e15, 1e-3)
    w_t = lap1 * f1
    assert rel(HBAR * w_t / E_CH * 1e6, A4 / 2, 1e-4) and close(A4 / 2, 724.5, 0.05)
    assert rel(w_t, 1.10e12, 5e-3)
    return math.degrees(out[12])


# ---------------------------------------------------------------- L.S on the states |m_l, m_s>
def ls_matrix(l):
    """Matrix of L.S / hbar^2 = L_z S_z + (L_+ S_- + L_- S_+) / 2 in the basis (m_l, m_s), m_s = +1/2, -1/2."""
    basis = [(m, s) for m in range(l, -l - 1, -1) for s in (0.5, -0.5)]
    idx = {b: k for k, b in enumerate(basis)}
    n = len(basis)
    mat = [[0.0] * n for _ in range(n)]
    for (m, s), k in idx.items():
        mat[k][k] = m * s
        if s == 0.5 and m < l:                       # L_+ S_- |m, up> = sqrt(l(l+1) - m(m+1)) |m+1, down>
            j = idx[(m + 1, -0.5)]
            mat[j][k] = mat[k][j] = 0.5 * math.sqrt(l * (l + 1) - m * (m + 1))
    return basis, mat


def check_ls():
    for l in (1, 2, 3):
        basis, m = ls_matrix(l)
        n = len(basis)
        assert n == 2 * (2 * l + 1)
        a = [[m[i][j] - (l / 2 if i == j else 0) for j in range(n)] for i in range(n)]
        b = [[m[i][j] + ((l + 1) / 2 if i == j else 0) for j in range(n)] for i in range(n)]
        prod = [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        assert max(abs(x) for row in prod for x in row) < 1e-12          # (M - l/2)(M + (l+1)/2) = 0
        assert abs(sum(m[i][i] for i in range(n))) < 1e-12               # trace 0
        assert (2 * l + 2) * l / 2 - 2 * l * (l + 1) / 2 == 0            # 2j+1 states each: the centre stays
    basis, m = ls_matrix(1)
    i, j = basis.index((0, 0.5)), basis.index((1, -0.5))                # the block m_j = 1/2 of l = 1
    block = [[m[i][i], m[i][j]], [m[j][i], m[j][j]]]
    assert close(block[0][0], 0, 1e-15) and close(block[1][1], -0.5, 1e-15)
    assert close(block[0][1], math.sqrt(2) / 2, 1e-15)
    for lam, v in ((0.5, (math.sqrt(2), 1.0)), (-1.0, (1.0, -math.sqrt(2)))):
        for r in range(2):
            assert close(block[r][0] * v[0] + block[r][1] * v[1], lam * v[r], 1e-12)


# ---------------------------------------------------------------- hydrogen: radial integrals and energies
RADIAL = {
    (2, 1): lambda r: r * math.exp(-r / 2) / (2 * math.sqrt(6)),
    (3, 1): lambda r: 8 / (27 * math.sqrt(6)) * r * (1 - r / 6) * math.exp(-r / 3),
    (3, 2): lambda r: 4 / (81 * math.sqrt(30)) * r * r * math.exp(-r / 3),
}


def simpson(f, lo, hi, n):
    h = (hi - lo) / n
    return h / 3 * (f(lo) + f(hi) + sum((4 if k % 2 else 2) * f(lo + k * h) for k in range(1, n)))


def check_radial():
    for (n, l), fun in RADIAL.items():
        norm = simpson(lambda r: fun(r) ** 2 * r * r, 0.0, 120.0, 24000)
        inv3 = simpson(lambda r: fun(r) ** 2 / r if r > 0 else 0.0, 0.0, 120.0, 24000)
        assert close(norm, 1.0, 1e-9)
        assert rel(inv3, 1 / (n ** 3 * l * (l + 0.5) * (l + 1)), 1e-8), (n, l, inv3)
    assert 8 * 1 * 1.5 * 2 == 24 and 27 * 1 * 1.5 * 2 == 81 and 27 * 2 * 2.5 * 3 == 405


def kinetic(n, l):
    return -A4 / (2 * n ** 4) * (n / (l + 0.5) - 0.75)


def spin_orbit(n, l, j):
    if l == 0:
        return 0.0
    return A4 / (4 * n ** 3) * (j * (j + 1) - l * (l + 1) - 0.75) / (l * (l + 0.5) * (l + 1))


def darwin(n, l):
    return A4 / (2 * n ** 3) if l == 0 else 0.0


def fine(n, j):
    return -A4 / (2 * n ** 4) * (n / (j + 0.5) - 0.75)


def dirac(n, j, z=1):
    """Dirac's energy without the rest energy, in micro-eV."""
    k = j + 0.5
    d = n - k + math.sqrt(k * k - (z * ALPHA) ** 2)
    return MC2 * 1e6 * math.expm1(-0.5 * math.log1p((z * ALPHA / d) ** 2))


STATES = [('2s_{1/2}', 0, 0.5), ('2p_{1/2}', 1, 0.5), ('2p_{3/2}', 1, 1.5)]


def check_levels():
    assert close(A4, 1449.04, 0.01)
    table = {}
    for name, l, j in STATES:
        row = (kinetic(2, l), spin_orbit(2, l, j), darwin(2, l))
        assert close(sum(row), fine(2, j), 1e-9)                         # the sum depends on j only
        table[name] = row
    want = {'2s_{1/2}': (-147.2, 0.0, 90.6, -56.6), '2p_{1/2}': (-26.4, -30.2, 0.0, -56.6),
            '2p_{3/2}': (-26.4, 15.1, 0.0, -11.3)}
    for name, row in table.items():
        for got, w in zip(row + (sum(row),), want[name]):
            assert close(got, w, 0.05), (name, got, w)
    for n in range(1, 6):                                                # every state up to n = 5
        for l in range(n):
            for j in ([0.5] if l == 0 else [l - 0.5, l + 0.5]):
                assert close(kinetic(n, l) + spin_orbit(n, l, j) + darwin(n, l), fine(n, j), 1e-9)
                bohr = -ALPHA ** 2 * MC2 * 1e6 / (2 * n * n)
                assert abs(dirac(n, j) - bohr - fine(n, j)) < 0.2        # the rest is of order alpha^6 m c^2
    split = fine(2, 1.5) - fine(2, 0.5)
    assert close(split, A4 / 32, 1e-9) and close(split, 45.28, 0.005)
    assert close(ghz(split), 10.949, 0.0005)
    exact = dirac(2, 1.5) - dirac(2, 0.5)
    assert rel(exact / split - 1, 5 * ALPHA ** 2 / 8, 2e-2)             # Dirac: factor 1 + 5 alpha^2 / 8
    corrected = ghz(split) * (G_S - 1) * (1 / (1 + M_RATIO))
    assert close(G_S - 1, 1.00232, 5e-6) and close(1 / (1 + M_RATIO), 0.99946, 5e-6)
    assert close(corrected, 10.969, 0.0005) and close(corrected * 1e3, MEASURED_MHZ, 0.5)
    lamb = LAMB_MHZ * 1e6 * H_EV * 1e6                                    # micro-eV
    assert close(lamb, 4.37, 0.005)
    assert close(fine(1, 0.5), -A4 / 8, 1e-9) and close(A4 / 8, 181.1, 0.05)        # the ground state
    assert close(kinetic(1, 0), -905.7, 0.05) and close(darwin(1, 0), 724.5, 0.05)
    assert close(MEASURED_MHZ * 1e6 * H_EV * 1e6, 45.4, 0.05)                       # the measured interval, micro-eV
    assert rel(A0, 5.29e-11, 1e-3) and close(math.degrees(math.pi * 0.64), 115, 0.5)
    assert close(A4 / 108, 13.42, 0.005) and close(ghz(A4 / 108), 3.244, 0.0005)    # 3p
    assert close(A4 / 324, 4.47, 0.005) and close(ghz(A4 / 324), 1.081, 0.0005)     # 3d
    assert close(16 * A4 / 32, 724.5, 0.05) and close(ghz(16 * A4 / 32), 175.2, 0.05)   # He+, 2p
    assert close(ALPHA ** 2 * MC2 / 2, 13.606, 0.0005) and close(ALPHA ** 2 * MC2 / 8, 3.40, 0.005)
    return table, split, lamb


def check_fields():
    coulomb = ALPHA * HBAR * C                    # e^2 / (4 pi eps0), J m
    e1 = coulomb / (E_CH * A0 ** 2)               # field of the proton at the Bohr radius, V/m
    assert rel(e1, 5.142e11, 1e-3)
    b1 = ALPHA * e1 / C                           # seen from the ground orbit of Bohr, v = alpha c
    assert close(b1, 12.5, 0.05)
    # the state 2p: B = e / (4 pi eps0 m c^2) <r^-3> L with L = hbar
    b2p = coulomb / (E_CH * M_E * C ** 2) * HBAR / (24 * A0 ** 3)
    assert close(b2p, 0.52, 0.005)
    mu_ev = MU_B / E_CH                            # eV / T
    assert close(mu_ev * 1e5, 5.788, 0.0005)
    naive = 2 * 1.5 * mu_ev * b2p * 1e6            # g_s / 2 = 1: interval (3/2) hbar^2 times 2 mu_B B / hbar^2
    assert rel(naive, 2 * A4 / 32, 1e-6) and close(naive, 90.6, 0.05)
    assert rel(1.5 * mu_ev * b2p * 1e6, A4 / 32, 1e-6)
    assert close(A4 / 32 * 1e-6 / mu_ev, 0.78, 0.005)                 # field whose Zeeman splitting is the same
    assert close((G_S - 2) / 2 * 1e3, 1.1597, 0.0005) and close(ALPHA / (2 * math.pi) * 1e3, 1.1614, 0.0005)
    # sodium D lines (in air), 588.995 and 589.592 nm
    d2, d1 = 588.995, 589.592
    de = HC * (1 / d2 - 1 / d1)
    assert close(de * 1e3, 2.13, 0.005) and close(de / H_EV / 1e9, 515, 1.0)
    assert close(de / (HC * 1e-7), 17.2, 0.05)                         # in 1/cm
    assert close(de * 1e6 / (A4 / 32), 47, 0.5)
    # H-alpha: 656.28 nm; the 2p interval as a difference of wavelengths
    dl = 656.28 ** 2 * (A4 / 32 * 1e-6) / HC
    assert close(dl, 0.0157, 0.00005) and close(656.28 / dl / 1e3, 41.7, 0.1)
    # nuclei: closures of the oscillator, 2, 8, 20, 40, 70, 112, and the levels that spin-orbit pulls down
    closures = [sum((k + 1) * (k + 2) for k in range(m + 1)) for m in range(6)]
    assert closures == [2, 8, 20, 40, 70, 112]
    assert all(3 * c == (m + 1) * (m + 2) * (m + 3) for m, c in enumerate(closures))
    assert [20 + 8, 40 + 10, 70 + 12, 112 + 14] == [28, 50, 82, 126]
    assert [int(2 * j + 1) for j in (3.5, 4.5, 5.5, 6.5)] == [8, 10, 12, 14]
    return b1, b2p


# ---------------------------------------------------------------- figures
TXT = {
    'en': dict(t1='a gyroscope on a circle, v = 0.6 c', start='start', after='after one lap', orbit='orbit',
               cap1='its axis turns by 2π(γ − 1) = 90° per lap', t2='the same lap in the space of velocities',
               leg2='dashed: v = c  ·  blue: v = 0.6 c', cap2='{} triangles: {}°  ·  the disc: {}°',
               t3='three corrections to the level n = 2, in μeV', kin='kinetic', so='spin–orbit', dar='Darwin',
               total='sum', t4='the level n = 2 of hydrogen, to scale', bohr='E_{2} = −3.40 eV',
               lamb='Lamb: {} GHz', ghz='{} GHz', uev='{} μeV'),
    'sr': dict(t1='жироскоп на кружници, v = 0,6 c', start='почетак', after='после обиласка', orbit='орбита',
               cap1='оса му се окреће за 2π(γ − 1) = 90° по обиласку', t2='исти обилазак у простору брзина',
               leg2='испрекидано: v = c  ·  плаво: v = 0,6 c', cap2='{} троуглова: {}°  ·  диск: {}°',
               t3='три поправке нивоа n = 2, у μeV', kin='кинетичка', so='спин–орбита', dar='Дарвинова',
               total='збир', t4='ниво n = 2 водоника, у размери', bohr='E_{2} = −3,40 eV',
               lamb='Лемб: {} GHz', ghz='{} GHz', uev='{} μeV'),
}


def fig_thomas(lang, poly_deg):
    T = TXT[lang]
    beta, gamma, n = 0.6, 1.25, 12
    body = [text(30, 40, T['t1'], WHITE, 12), text(300, 40, T['t2'], WHITE, 12),
            text(300, 57, T['leg2'], GREY, 10)]
    cx, cy, ro = 116, 170, 72
    body.append(ring((cx, cy), ro, BLUE, 1.6))
    body.append(dot((cx, cy), 3, GREY))
    arc = [(cx + 34 * math.cos(math.radians(a)), cy - 34 * math.sin(math.radians(a))) for a in range(15, 106, 5)]
    body.append(polyline(arc[:-1], GREY, 1))
    body += arrow(arc[-2], arc[-1], GREY, 1)
    body.append(text(cx, cy + 22, T['orbit'], GREY, 10, anchor='middle'))
    for k in range(n + 1):
        th = 2 * math.pi * k / n
        psi = -(gamma - 1) * th                       # the turn of the axis so far, backwards
        p = (cx + ro * math.cos(th), cy - ro * math.sin(th))
        q = (p[0] + 24 * math.cos(psi), p[1] - 24 * math.sin(psi))
        colour = WHITE if k == 0 else PINK if k == n else GOLD
        body += arrow(p, q, colour, 2.0 if k in (0, n) else 1.4)
        body.append(dot(p, 2.2, colour))
    body.append(text(cx + ro + 6, cy - 7, T['start'], WHITE, 10))
    body.append(text(cx + ro + 7, cy + 22, T['after'], PINK, 10))
    body.append(text(30, 296, T['cap1'], GREY, 10))
    vx, vy, rc = 412, 172, 96
    body.append(ring((vx, vy), rc, GREY, 1, dash='4 3'))
    pts = [(vx + rc * beta * math.cos(2 * math.pi * k / n), vy - rc * beta * math.sin(2 * math.pi * k / n))
           for k in range(n)]
    for k in range(n):
        body.append(polyline([(vx, vy), pts[k], pts[(k + 1) % n]], PURPLE, 0.8, fill=PURPLE,
                             fill_opacity=0.34 if k % 2 == 0 else 0.16))
    body.append(ring((vx, vy), rc * beta, BLUE, 1.6))
    body.append(dot((vx, vy), 2.5, WHITE))
    body.append(text(vx, 296, T['cap2'].format(n, num(poly_deg, lang, 1), 90), GREY, 10, anchor='middle'))
    write('thomas', lang, body)


def fig_levels(lang, table, split, lamb):
    T = TXT[lang]
    body = [text(30, 40, T['t3'], WHITE, 12), text(308, 40, T['t4'], WHITE, 12)]
    # left: bars of the three corrections
    x0, x1, yt, yb = 62, 268, 62, 282
    lo, hi = -160.0, 100.0

    def py(v):
        return yb - (v - lo) / (hi - lo) * (yb - yt)

    body.append(line((x0, yb), (x0, yt), GREY, 1))
    body.append(line((x0, py(0)), (x1, py(0)), GREY, 1))
    for v in (-150, -100, -50, 0, 50, 100):
        body.append(line((x0 - 3, py(v)), (x0, py(v)), GREY, 1))
        body.append(text(x0 - 6, py(v) + 3.5, num(v, lang, 0), GREY, 9, anchor='end'))
    for (name, row), gx in zip(table.items(), (102, 168, 234)):
        for v, colour, dx in zip(row, (BLUE, PINK, GOLD), (-15, 0, 15)):
            if v == 0:
                continue
            top, bot = min(py(v), py(0)), max(py(v), py(0))
            body.append(polyline([(gx + dx - 6, top), (gx + dx + 6, top), (gx + dx + 6, bot), (gx + dx - 6, bot)],
                                 colour, 0.6, fill=colour, fill_opacity=0.85))
        s = sum(row)
        body.append(line((gx - 25, py(s)), (gx + 25, py(s)), WHITE, 1.6, dash='5 3'))
        body.append(text(gx + 27, py(s) + 14, num(s, lang, 1), WHITE, 10, anchor='end', bold=True))
        body.append(text(gx, 300, name, GREY, 10.5, anchor='middle'))
    for k, (key, colour) in enumerate((('kin', BLUE), ('so', PINK), ('dar', GOLD), ('total', WHITE))):
        y = 72 + 14 * k
        if key == 'total':
            body.append(line((150, y - 3.5), (162, y - 3.5), WHITE, 1.6, dash='5 3'))
        else:
            body.append(polyline([(150, y - 8), (162, y - 8), (162, y + 1), (150, y + 1)], colour, 0.6, fill=colour,
                                 fill_opacity=0.85))
        body.append(text(168, y, T[key], colour, 10))
    # right: the levels to scale, energies in micro-eV below Bohr's level
    def ly(v):
        return 76 + (-v) * 3.3

    e12, e32 = sum(table['2p_{1/2}']), sum(table['2p_{3/2}'])
    body.append(line((322, ly(0)), (438, ly(0)), GREY, 1, dash='4 3'))
    body.append(text(444, ly(0) + 3.5, T['bohr'], GREY, 10))
    body.append(line((384, ly(e32)), (438, ly(e32)), PINK, 2.2))
    body.append(text(444, ly(e32) + 3.5, '2p_{3/2}', PINK, 11))
    body.append(text(444, ly(e32) + 17, T['uev'].format(num(e32, lang, 1)), GREY, 9))
    body.append(line((384, ly(e12)), (438, ly(e12)), BLUE, 2.2))
    body.append(text(444, ly(e12) + 3.5, '2p_{1/2}', BLUE, 11))
    body.append(text(444, ly(e12) + 17, T['uev'].format(num(e12, lang, 1)), GREY, 9))
    body.append(line((322, ly(e12 + lamb)), (376, ly(e12 + lamb)), GOLD, 2.2))
    body.append(text(322, ly(e12 + lamb) - 6, '2s_{1/2}', GOLD, 11))
    body.append(line((376, ly(e12 + lamb)), (384, ly(e12 + lamb)), GOLD, 0.8, dash='2 2'))
    body.append(text(322, ly(e12) + 14, T['lamb'].format(num(LAMB_MHZ / 1e3, lang, 2)), GOLD, 9.5))
    xa = 496
    body += arrow((xa, (ly(e32) + ly(e12)) / 2), (xa, ly(e32) + 1), WHITE, 1)
    body += arrow((xa, (ly(e32) + ly(e12)) / 2), (xa, ly(e12) - 1), WHITE, 1)
    mid = (ly(e32) + ly(e12)) / 2
    body.append(text(xa - 5, mid - 3, T['uev'].format(num(split, lang, 1)), WHITE, 10, anchor='end'))
    body.append(text(xa - 5, mid + 11, T['ghz'].format(num(MEASURED_MHZ / 1e3, lang, 2)), WHITE, 10, anchor='end'))
    write('levels', lang, body)


def main():
    poly_deg = check_thomas()
    check_ls()
    check_radial()
    table, split, lamb = check_levels()
    b1, b2p = check_fields()
    for lang in ('en', 'sr'):
        fig_thomas(lang, poly_deg)
        fig_levels(lang, table, split, lamb)
    print(f'alpha^4 m c^2 = {A4:.3f} micro-eV; interval of 2p = {split:.4f} micro-eV = {ghz(split):.4f} GHz')
    print(f'with g - 1 and the reduced mass: {ghz(split) * (G_S - 1) / (1 + M_RATIO):.4f} GHz; Lamb shift {lamb:.4f} micro-eV')
    for name, row in table.items():
        print(f'  {name}: kinetic {row[0]:.2f}, spin-orbit {row[1]:.2f}, Darwin {row[2]:.2f}, sum {sum(row):.2f}')
    print(f'12 triangles: {poly_deg:.3f} deg; field on the ground orbit {b1:.3f} T; field of 2p {b2p:.4f} T')


if __name__ == '__main__':
    main()
