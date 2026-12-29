#!/usr/bin/env python3
"""Figures and numbers of lesson `qm_examples_one_particle` (quantum mechanics by examples: one particle).

  qm_barrier_transmission  the transmission of a rectangular barrier of 5 eV and 0.5 nm against the
                           energy of an electron: on the left, below the top, on a logarithmic scale,
                           with the thick-barrier formula and the point of example 7; on the right,
                           above the top, on a linear scale, with the three resonances of example 8
  qm_kronig_penney_bands   the function cos qa + P sin(qa)/(qa) of the comb of Kronig and Penney for
                           P = 3 pi/2, the lines +1 and -1, the allowed bands shaded and their edges

The script also recomputes and checks every number of the lesson, example by example: the constants
of the box of units, the spreading packet (against a finite-difference check of the Schrödinger
equation and the variance of the density), the box and the well of gallium arsenide, the molecule
CO, the lines of hydrogen and deuterium, the Gaussian trial function (the integrals by quadrature),
the square well of the deuteron (the matching condition by bisection), the barrier (the closed
formulas against the four matching conditions solved as a linear system), Landau levels, the flux
quantum and the ring, and the comb of Kronig and Penney (the band condition against the transfer
matrix of one period).

Usage: python3 figures/qm_examples_one_particle.py <out_dir>
"""
import cmath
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
LABELS = []
PI = math.pi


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


def dot(p, r, color, opacity=None):
    extra = f' fill-opacity="{opacity}"' if opacity else ''
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"{extra}/>'


def poly(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return ('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
            + f'" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
              f'stroke-linejoin="round"{extra}/>')


def rect(x0, y0, x1, y1, color, opacity):
    return (f'  <rect x="{x0:.2f}" y="{y0:.2f}" width="{x1 - x0:.2f}" height="{y1 - y0:.2f}" '
            f'fill="{color}" fill-opacity="{opacity}"/>')


def frame(x0, y0, x1, y1):
    return (f'  <rect x="{x0:.1f}" y="{y0:.1f}" width="{x1 - x0:.1f}" height="{y1 - y0:.1f}" rx="8" '
            f'fill="none" stroke="{GREY}" stroke-width="0.8" stroke-opacity="0.45"/>')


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


# ---------------------------------------------------------------- constants (SI; CODATA 2022)
PLANCK = 6.62607015e-34            # J s, exact
CHARGE = 1.602176634e-19           # C, exact
LIGHT = 299792458.0                # m/s, exact
BOLTZMANN = 1.380649e-23           # J/K, exact
M_E = 9.1093837139e-31             # kg
M_P = 1.67262192595e-27
M_N = 1.67492750056e-27
M_D = 3.3435837768e-27
DALTON = 1.66053906892e-27
RYDBERG_INF = 10973731.568157      # 1/m
RYDBERG_EV = 13.605693123
BOHR = 5.29177210544e-11           # m
MU_B = 5.7883817982e-5             # eV/T
YEAR = 3.15576e7                   # s, the Julian year

HBAR = PLANCK / (2 * PI)
HBAR_EV = HBAR / CHARGE                            # eV s
HC = PLANCK * LIGHT / CHARGE * 1e9                 # eV nm
K2 = HBAR ** 2 / (2 * M_E) / CHARGE * 1e18         # hbar^2/(2 m_e) in eV nm^2
KB_EV = BOLTZMANN / CHARGE                         # eV/K


def sig(x, n):
    """x rounded to n significant digits."""
    if x == 0:
        return 0.0
    return round(x, n - 1 - int(math.floor(math.log10(abs(x)))))


def bisect(f, lo, hi, steps=200):
    flo = f(lo)
    assert flo * f(hi) <= 0, (lo, hi, flo, f(hi))
    for _ in range(steps):
        mid = (lo + hi) / 2
        fm = f(mid)
        if flo * fm <= 0:
            hi = mid
        else:
            lo, flo = mid, fm
    return (lo + hi) / 2


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + i * h)
    return s * h / 3


def solve(A, b):
    """Gaussian elimination with pivoting, complex entries."""
    n = len(A)
    M = [list(row) + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        M[c], M[p] = M[p], M[c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            for j in range(c, n + 1):
                M[r][j] -= f * M[c][j]
    x = [0j] * n
    for r in range(n - 1, -1, -1):
        x[r] = (M[r][n] - sum(M[r][j] * x[j] for j in range(r + 1, n))) / M[r][r]
    return x


# ---------------------------------------------------------------- example 1: the packet
def packet_tau(m, s0):
    return 2 * m * s0 ** 2 / HBAR


def packet_psi(x, t, s0, tau):
    """The spreading Gaussian packet (x and s0 in the same unit)."""
    w = 1 + 1j * t / tau
    return (2 * PI * s0 ** 2) ** -0.25 * cmath.exp(-x * x / (4 * s0 ** 2 * w)) / cmath.sqrt(w)


# ---------------------------------------------------------------- examples 7 and 8: the barrier
V0, WIDTH = 5.0, 0.5                               # eV, nm


def barrier_T(E, V=V0, a=WIDTH):
    """Closed formulas: sinh below the top, sin above, the limit at the top."""
    if abs(E - V) < 1e-12:
        return 1 / (1 + V * a * a / (4 * K2))
    if E < V:
        th = math.sqrt((V - E) / K2) * a
        return 1 / (1 + V * V * math.sinh(th) ** 2 / (4 * E * (V - E)))
    th = math.sqrt((E - V) / K2) * a
    return 1 / (1 + V * V * math.sin(th) ** 2 / (4 * E * (E - V)))


def barrier_T_thick(E, V=V0, a=WIDTH):
    return 16 * E * (V - E) / V ** 2 * math.exp(-2 * math.sqrt((V - E) / K2) * a)


def barrier_T_matching(E, V=V0, a=WIDTH):
    """|t|^2 from the four matching conditions, solved as a linear system (unknowns r, P, Q, t)."""
    k = math.sqrt(E / K2)
    kb = cmath.sqrt((E - V) / K2)
    u, v = cmath.exp(1j * kb * a), cmath.exp(-1j * kb * a)
    A = [[-1, 1, 1, 0], [k, kb, -kb, 0], [0, u, v, -1], [0, kb * u, -kb * v, -k]]
    r, _, _, t = solve(A, [1, k, 0, 0])
    assert abs(abs(r) ** 2 + abs(t) ** 2 - 1) < 1e-9
    return abs(t) ** 2


E_BOX = PI ** 2 * K2 / WIDTH ** 2                  # the first level of a box of the width of the barrier


# ---------------------------------------------------------------- example 11: the comb
P_COMB = 1.5 * PI


def comb(x, P=P_COMB):
    return math.cos(x) + P * math.sin(x) / x


EDGE1 = bisect(lambda x: comb(x) - 1, 0.5, PI)
EDGE3 = bisect(lambda x: comb(x) - 1, 2 * PI + 1e-9, 3 * PI)
BANDS = [(EDGE1, PI), (1.5 * PI, 2 * PI), (EDGE3, 3 * PI)]
E_CELL = K2 / WIDTH ** 2                           # hbar^2/(2 m a^2) for a = 0.5 nm, in eV


def checks():
    # ---- the box of units
    assert sig(HBAR, 7) == 1.054572e-34 and sig(HBAR_EV, 6) == 6.58212e-16
    assert sig(HC, 6) == 1239.84 and round(HC, 3) == 1239.842
    assert sig(K2, 6) == 0.0380998
    assert sig(KB_EV, 6) == 8.61733e-5 and round(KB_EV * 300 * 1e3, 3) == 25.852
    assert sig(PLANCK / CHARGE, 6) == 4.13567e-15
    assert abs(K2 - RYDBERG_EV * (BOHR * 1e9) ** 2) < 1e-9                  # hbar^2/2m = Ry a0^2
    assert sig(RYDBERG_EV, 6) == 13.6057 and sig(BOHR * 1e9, 6) == 0.0529177

    # ---- example 1: the free Gaussian packet
    tau = packet_tau(M_E, 1e-10)
    assert sig(tau, 5) == 1.7276e-16 and sig(math.sqrt(3) * tau, 5) == 2.9923e-16
    assert sig(HBAR / (2 * M_E * 1e-10), 4) == 5.788e5
    s_fs = 0.1 * math.sqrt(1 + (1e-15 / tau) ** 2)
    assert round(s_fs, 4) == 0.5874 and round(HBAR / (2 * M_E * 1e-10) * 1e-15 * 1e9, 4) == 0.5788
    tg = packet_tau(1e-9, 1e-6)
    assert sig(tg, 5) == 1.8965e13 and sig(math.sqrt(3) * tg, 5) == 3.2848e13
    assert sig(math.sqrt(3) * tg / YEAR, 4) == 1.041e6 and round(math.sqrt(3) * tg / YEAR / 1e6, 2) == 1.04
    assert sig(tg / tau, 4) == 1.098e29
    # the closed formula solves i psi_t = -(1/tau) s0^2 psi_xx  (units: x in s0, t in tau)
    s0, T = 1.0, 1.0
    for x, t in ((0.3, 0.7), (1.4, 2.0), (-0.8, 0.1)):
        d = 1e-4
        dt = (packet_psi(x, t + d, s0, T) - packet_psi(x, t - d, s0, T)) / (2 * d)
        dxx = (packet_psi(x + d, t, s0, T) - 2 * packet_psi(x, t, s0, T) + packet_psi(x - d, t, s0, T)) / d ** 2
        assert abs(1j * dt + s0 ** 2 / T * dxx) < 1e-6
    for t in (0.0, 1.0, math.sqrt(3), 5.0):
        dens = lambda x: abs(packet_psi(x, t, s0, T)) ** 2
        norm = simpson(dens, -60, 60, 6000)
        var = simpson(lambda x: x * x * dens(x), -60, 60, 6000)
        assert abs(norm - 1) < 1e-9 and abs(math.sqrt(var) - s0 * math.sqrt(1 + t * t)) < 1e-8
        # the peak stays below the dispersive bound and tends to it
        if t > 0:
            peak, bound = dens(0.0), 1 / (math.sqrt(2 * PI) * s0) * (T / t)
            assert peak < bound and abs(peak - 1 / (math.sqrt(2 * PI) * s0 * math.sqrt(1 + t * t))) < 1e-12
    assert abs(math.sqrt(1 + 3) - 2) < 1e-15

    # ---- example 2: the box and the quantum well
    KBOX = PLANCK ** 2 / (8 * M_E) / CHARGE * 1e18                           # pi^2 hbar^2/(2 m_e), eV nm^2
    assert abs(KBOX - PI ** 2 * K2) < 1e-12 and round(KBOX, 6) == 0.376030
    assert round(4 * KBOX, 5) == 1.50412 and round(3 * KBOX, 5) == 1.12809
    assert round(HC / (3 * KBOX), 2) == 1099.06 and round(HC / (3 * KBOX), 1) == 1099.1
    e1 = KBOX / (0.067 * 100) * 1e3                                           # meV
    assert round(e1, 2) == 56.12 and round(3 * e1, 2) == 168.37 and round(HC / (3 * e1), 3) == 7.364
    # the uncertainty product of the ground state of the box
    L = 1.0
    dens = lambda x: 2 / L * math.sin(PI * x / L) ** 2
    varx = simpson(lambda x: (x - L / 2) ** 2 * dens(x), 0, L)
    assert abs(varx - L * L * (1 / 12 - 1 / (2 * PI ** 2))) < 1e-10
    prod = math.sqrt(varx) * PI / L                                           # times hbar
    assert round(prod, 3) == 0.568 and abs(prod ** 2 - (PI ** 2 / 12 - 0.5)) < 1e-10 and prod > 0.5
    # the same well with walls of 0.25 eV (a model value): the even matching condition z tan z = sqrt(z0^2 - z^2)
    k2s = K2 / 0.067
    z0 = 5.0 * math.sqrt(0.25 / k2s)
    z = bisect(lambda z: z * math.tan(z) - math.sqrt(z0 * z0 - z * z), 1e-9, min(z0, PI / 2) - 1e-9)
    assert round(z * z * k2s / 25 * 1e3, 1) == 32.8

    # ---- example 3: the oscillator, the molecule CO
    nu = 2143.27                                                              # 1/cm, measured
    hw = HC * 1e-7 * nu
    assert round(hw, 6) == 0.265732 and round(hw / 2, 5) == 0.13287
    mu_u = 12 * 15.99491462 / (12 + 15.99491462)
    mu = mu_u * DALTON
    assert round(mu_u, 5) == 6.85621 and sig(mu, 5) == 1.1385e-26
    w = 2 * PI * LIGHT * 100 * nu
    assert sig(w, 6) == 4.03717e14 and round(2 * PI / w * 1e15, 2) == 15.56
    x0 = math.sqrt(HBAR / (mu * w))
    assert round(x0 * 1e10, 5) == 0.04790 and round(x0 * 1e10 / math.sqrt(2), 4) == 0.0339
    assert round(x0 / 1.128323e-10 * 100, 2) == 4.25
    assert round(mu * w * w, 1) == 1855.6
    assert abs(0.5 * mu * w * w * x0 * x0 - 0.5 * HBAR * w) < 1e-30          # x0 is the turning point
    xb = hw / (KB_EV * 300)
    assert round(xb, 3) == 10.279 and sig(math.exp(-xb), 3) == 3.43e-5 and sig(math.exp(-xb), 4) == 3.435e-5
    assert sig(xb * xb * math.exp(xb) / (math.exp(xb) - 1) ** 2, 2) == 3.6e-3  # Einstein's function
    assert round(2169.81358 - 2 * 13.28831, 2) == 2143.24                    # the constants of the WebBook

    # ---- example 4: hydrogen and deuterium
    RH = RYDBERG_INF / (1 + M_E / M_P)
    RD = RYDBERG_INF / (1 + M_E / M_D)
    assert sig(RH, 6) == 1.09678e7 and sig(M_E / M_P, 6) == 5.44617e-4 and sig(M_E / M_D, 6) == 2.72444e-4
    ly, ha, da = 1e9 / (RH * 0.75), 1e9 / (RH * 5 / 36), 1e9 / (RD * 5 / 36)
    assert round(ly, 3) == 121.568 and round(ha, 3) == 656.470 and round(da, 3) == 656.291
    assert round(ha - da, 4) == 0.1786 and round(1e9 / (RYDBERG_INF * 5 / 36), 3) == 656.112
    lam_inf = 1e9 / (RYDBERG_INF * 5 / 36)
    assert abs((ha - da) - lam_inf * (M_E / M_P - M_E / M_D)) < 1e-9
    assert round(HC / ly, 4) == 10.1987 and round(HC / ha, 5) == 1.88865
    assert round((ly - 121.56701) / ly * 1e5, 1) == 1.2                       # the measured line, NIST ASD

    # ---- example 5: the Gaussian trial function
    beta = 8 / (9 * PI)
    energy = lambda b: 1.5 * b - 2 * math.sqrt(2 * b / PI)
    assert abs(energy(beta) + 4 / (3 * PI)) < 1e-15 and round(beta, 5) == 0.28294
    assert all(energy(beta * (1 + s)) > energy(beta) for s in (-0.5, -0.01, 0.01, 0.5))
    assert round(-4 / (3 * PI), 6) == -0.424413 and round(-4 / (3 * PI) * 2 * RYDBERG_EV, 3) == -11.549
    assert round(8 / (3 * PI) * 100, 2) == 84.88 and abs(1.5 * beta - 4 / (3 * PI)) < 1e-15   # virial
    psi2 = lambda r, b: (2 * b / PI) ** 1.5 * math.exp(-2 * b * r * r)
    for b in (beta, 1.0):
        rmax = 12 / math.sqrt(b)
        assert abs(simpson(lambda r: 4 * PI * r * r * psi2(r, b), 0, rmax) - 1) < 1e-9
        kin = simpson(lambda r: 0.5 * 4 * PI * r * r * (2 * b * r) ** 2 * psi2(r, b), 0, rmax)
        pot = simpson(lambda r: 4 * PI * r * psi2(r, b), 0, rmax)
        assert abs(kin - 1.5 * b) < 1e-9 and abs(pot - 2 * math.sqrt(2 * b / PI)) < 1e-9

    # ---- example 6: the square well of the deuteron
    mu_d = M_P * M_N / (M_P + M_N)
    k2d = HBAR ** 2 / (2 * mu_d) / CHARGE * 1e30 / 1e6                        # MeV fm^2
    assert round(k2d, 3) == 41.471
    a, Eb = 2.0, 2.2246                                                       # fm (model), MeV (measured)
    crit = PI ** 2 * k2d / (4 * a * a)
    assert round(crit, 2) == 25.58

    def match(V):
        z, eta = a * math.sqrt((V - Eb) / k2d), a * math.sqrt(Eb / k2d)
        return z * math.cos(z) + eta * math.sin(z)

    depth = bisect(match, crit + 1e-6, 100.0)
    assert round(depth, 2) == 36.57 and match(36.5) > 0 > match(36.6)
    z0 = a * math.sqrt(depth / k2d)
    assert round(z0, 3) == 1.878 and PI / 2 < z0 < PI and math.floor(z0 / PI + 0.5) == 1
    assert round(depth / crit, 2) == 1.43 and round(Eb / depth * 100, 1) == 6.1
    kin, kap = math.sqrt((depth - Eb) / k2d), math.sqrt(Eb / k2d)
    assert round(1 / kap, 2) == 4.32 and round(kin * a, 3) == 1.820
    inside = a / 2 - math.sin(2 * kin * a) / (4 * kin)
    outside = math.sin(kin * a) ** 2 / (2 * kap)
    assert round(outside / (inside + outside) * 100) == 64
    # the same with the depth below the threshold: no root of the matching condition
    for V in (5.0, 15.0, 25.0):
        z0v = a * math.sqrt(V / k2d)
        assert z0v < PI / 2
        assert all(z * math.cos(z) + math.sqrt(z0v ** 2 - z * z) * math.sin(z) > 0
                   for z in (z0v * i / 400 for i in range(1, 400)))

    # ---- example 7: the step and the barrier
    k0, k1 = math.sqrt(2.0), 1.0                                              # a step met with E = 2 V0
    R, T = ((k0 - k1) / (k0 + k1)) ** 2, k1 / k0 * (2 * k0 / (k0 + k1)) ** 2
    assert abs(R + T - 1) < 1e-15 and abs(R - (17 - 12 * math.sqrt(2))) < 1e-14 and round(R * 100, 2) == 2.94
    E = 2.5
    kappa = math.sqrt((V0 - E) / K2)                                          # 1/nm
    assert round(kappa, 4) == 8.1004 and round(kappa * WIDTH, 4) == 4.0502
    T = barrier_T(E)
    assert sig(T, 5) == 1.2129e-3 and abs(T - 1 / math.cosh(kappa * WIDTH) ** 2) < 1e-15
    T0 = barrier_T_thick(E)
    assert sig(T0, 5) == 1.2136e-3 and abs(T0 - 4 * math.exp(-2 * kappa * WIDTH)) < 1e-15
    assert abs(T0 / T - (1 + math.exp(-2 * kappa * WIDTH)) ** 2) < 1e-12 and round(T0 / T, 4) == 1.0006
    for En in (0.3, 1.0, 2.5, 4.0, 4.9, 5.0 - 1e-7, 5.0 + 1e-7, 5.5, 6.504, 8.0, 12.0, 19.0):
        assert abs(barrier_T(En) - barrier_T_matching(En)) < 1e-9 * max(1.0, 1 / barrier_T(En)) * barrier_T(En) + 1e-12
    for En in (0.5, 2.5, 4.5):                                                # the two-sided bound of the thick barrier
        x = math.exp(-2 * math.sqrt((V0 - En) / K2) * WIDTH)
        assert barrier_T_thick(En) / (1 + x) ** 2 <= barrier_T(En) * (1 + 1e-12)
        assert barrier_T(En) < barrier_T_thick(En) / (1 - x) ** 2
    k1a = 1 / math.sqrt(K2 * 100)                                             # 1/angstrom per sqrt(eV)
    assert round(k1a, 6) == 0.512317
    ks = k1a * math.sqrt(4.5)
    assert round(ks, 4) == 1.0868 and round(math.exp(2 * ks), 2) == 8.79
    assert round(math.log10(math.exp(2 * ks)), 2) == 0.94 and round(math.exp(0.2 * ks), 2) == 1.24

    # ---- example 8: resonances above the top
    assert round(E_BOX, 4) == 1.5041
    assert [round(V0 + n * n * E_BOX, 3) for n in (1, 2, 3)] == [6.504, 11.016, 18.537]
    for n in (1, 2, 3):
        assert abs(barrier_T(V0 + n * n * E_BOX) - 1) < 1e-12
    top = barrier_T(V0)
    assert round(top, 4) == 0.1087 and abs(barrier_T(V0 - 1e-9) - top) < 1e-8 and abs(barrier_T(V0 + 1e-9) - top) < 1e-8
    halves = [(V0 + h * h * E_BOX, barrier_T(V0 + h * h * E_BOX)) for h in (1.5, 2.5)]
    assert [(round(e, 2), round(t, 4)) for e, t in halves] == [(8.38, 0.8195), (14.40, 0.9559)]
    for e, t in halves:
        assert abs(t - 4 * e * (e - V0) / (2 * e - V0) ** 2) < 1e-12

    # ---- example 9: Landau levels
    cyc = HBAR / M_E * 1e3                                                    # hbar e B/m_e in meV per tesla
    assert round(cyc, 6) == 0.115768 and abs(cyc - 2 * MU_B * 1e3) < 1e-9
    assert round(cyc / 0.067, 4) == 1.7279 and round(cyc / 0.067 * 10, 3) == 17.279
    assert round(cyc / 0.067 * 10 * 1e-3 / KB_EV, 1) == 200.5
    assert sig(10 * CHARGE / PLANCK, 4) == 2.418e15
    ell = lambda B: math.sqrt(HBAR / (CHARGE * B)) * 1e9                      # nm
    assert round(ell(1), 3) == 25.656 and round(ell(10), 3) == 8.113
    assert abs(2 * PI * (ell(10) * 1e-9) ** 2 * 10 * CHARGE / PLANCK - 1) < 1e-12
    assert round(2 * PI * ell(10) ** 2, 1) == 413.6
    assert round(PLANCK / CHARGE ** 2, 3) == 25812.807
    n_s = 10 * CHARGE / PLANCK
    assert abs(10 / (n_s * CHARGE) - PLANCK / CHARGE ** 2) < 1e-9             # B/(n e) at one full level

    # ---- example 10: the flux quantum and the ring
    phi0 = PLANCK / CHARGE
    assert sig(phi0, 6) == 4.13567e-15
    assert round(phi0 / (PI * (0.5e-6) ** 2) * 1e3, 3) == 5.266
    ring = HBAR ** 2 / (2 * M_E * (0.5e-6) ** 2) / CHARGE
    assert sig(ring, 4) == 1.524e-7 and abs(ring - K2 / 500 ** 2) < 1e-18
    assert round(ring / KB_EV * 1e3, 2) == 1.77 and round(ring / KB_EV * 1e3, 3) == 1.769
    for phi in (0.0, 0.2, 0.5, -0.37):
        assert min((n - phi) ** 2 for n in range(-5, 6)) == phi ** 2
    assert (0 - 0.5) ** 2 == (1 - 0.5) ** 2
    assert sig(ring / 4, 3) == 3.81e-8

    # ---- example 11: the comb of Kronig and Penney
    assert round(EDGE1, 5) == 2.25050 and round(EDGE3, 4) == 7.4154 and round((EDGE1 / PI) ** 2, 6) == 0.513168
    assert abs(comb(1.5 * PI) + 1) < 1e-12
    for n in (1, 2, 3):
        assert abs(comb(n * PI) - (-1) ** n) < 1e-12
    # the band condition is half the trace of the transfer matrix of one period
    for x in (0.7, 2.0, 2.6, 4.0, 5.5, 8.0):
        q, a = x / WIDTH, WIDTH
        free = [[math.cos(x), math.sin(x) / q], [-q * math.sin(x), math.cos(x)]]
        kick = [[1.0, 0.0], [2 * P_COMB / a, 1.0]]
        M = [[sum(kick[i][k] * free[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
        assert abs((M[0][0] + M[1][1]) / 2 - comb(x)) < 1e-12
        assert abs(M[0][0] * M[1][1] - M[0][1] * M[1][0] - 1) < 1e-12
    # the factorizations of f - 1 and f + 1
    for x in (0.4, 1.9, 2.25, 3.3, 5.0, 7.7):
        s, c = math.sin(x / 2), math.cos(x / 2)
        assert abs(comb(x) - 1 - 2 * s / x * (P_COMB * c - x * s)) < 1e-12
        assert abs(comb(x) + 1 - 2 * c / x * (x * c + P_COMB * s)) < 1e-12
    # allowed and forbidden on a grid
    for i in range(1, 2000):
        x = 3 * PI * i / 2000
        inside = any(lo - 1e-9 <= x <= hi + 1e-9 for lo, hi in BANDS)
        assert (abs(comb(x)) <= 1 + 1e-9) == inside, x
        if inside:
            assert abs(math.sin(x)) <= 2 * x / P_COMB + 1e-12
    assert round(E_CELL, 6) == 0.152399
    energies = [(round(lo * lo * E_CELL, 4), round(hi * hi * E_CELL, 4)) for lo, hi in BANDS]
    assert energies == [(0.7719, 1.5041), (3.3843, 6.0165), (8.3801, 13.5371)]
    assert round(1.25 * PI ** 2 * E_CELL, 3) == 1.880 and round(EDGE3 ** 2 * E_CELL - 4 * PI ** 2 * E_CELL, 3) == 2.364
    assert round(2 * P_COMB * K2 / WIDTH, 3) == 0.718                         # the strength g, eV nm
    assert round(1 + P_COMB, 2) == 5.71
    # the exercises
    assert sig(math.sqrt(3) * 100 * tau, 3) == 2.99e-14                       # a packet ten times wider
    assert round(12 * e1, 1) == 673.5 and round(HC / (12 * e1), 2) == 1.84    # a well of 5 nm (e1 in meV)
    assert round(16 * e1) == 898 and round(1 / T) == 824 and round(mu * w * w / 100) == 19
    assert round((2169.81358 - 2143.27) / 2169.81358 * 100, 1) == 1.2
    ly_inf = 1e9 / (RYDBERG_INF * 3 / 4)
    assert round(ly_inf * (M_E / M_P - M_E / M_D), 4) == 0.0331               # the shift of Lyman alpha
    assert round(crit * 16 / 9, 1) == 45.5                                    # the critical depth for 1.5 fm
    assert round(math.exp(ks), 2) == 2.96                                     # the tip moves by 0.5 angstrom
    assert sig(2 * 5 * CHARGE / PLANCK, 4) == 2.418e15 and round(PLANCK / CHARGE ** 2 / 2, 1) == 12906.4


# ---------------------------------------------------------------- figure 1
TXT1 = {
    'en': {'title': 'An electron meets a barrier of 5 eV and 0.5 nm: the transmission T',
           'below': 'below the top: logarithmic scale', 'above': 'above the top: linear scale',
           'exact': 'exact', 'thick': 'thick barrier', 'energy': 'E (eV)',
           'point': 'T = {t}·10^{{−3}}', 'at': 'at 2.5 eV', 'full': 'T = 1 at E = 5 + n^{{2}}·{e} eV',
           'top': 'T(5 eV) = {v}'},
    'sr': {'title': 'Електрон наилази на баријеру од 5 eV и 0,5 nm: трансмисија T',
           'below': 'испод врха: логаритамска скала', 'above': 'изнад врха: линеарна скала',
           'exact': 'тачно', 'thick': 'дебела баријера', 'energy': 'E (eV)',
           'point': 'T = {t}·10^{{−3}}', 'at': 'при 2,5 eV', 'full': 'T = 1 за E = 5 + n^{{2}}·{e} eV',
           'top': 'T(5 eV) = {v}'},
}


def fig_barrier(lang):
    t = TXT1[lang]
    b = [text(W / 2, 24, t['title'], WHITE, 12.5, 'middle', bold=True)]
    top, base = 66, 266
    # ---- left panel: 0 < E < 5 eV, log10 T from -6 to 0
    xa, xb = 52, 252
    X = lambda E: xa + (xb - xa) * E / V0
    Y = lambda lg: base - (base - top) * (lg + 6) / 6
    b.append(text((xa + xb) / 2, 48, t['below'], GREY, 10.5, 'middle'))
    b.append(line((xa, base), (xb, base), GREY, 0.9))
    b.append(line((xa, base), (xa, top), GREY, 0.9))
    for lg in (0, -2, -4, -6):
        if lg > -6:
            b.append(line((xa, Y(lg)), (xb, Y(lg)), GREY, 0.5, dash='2 4', opacity=0.6))
        lab = '1' if lg == 0 else '10^{−%d}' % -lg
        b.append(text(xa - 5, Y(lg) + 4, lab, GREY, 10, 'end'))
    for E in range(0, 6):
        b.append(line((X(E), base), (X(E), base + 4), GREY, 0.9))
        b.append(text(X(E), base + 16, str(E), GREY, 10, 'middle'))
    Es = [0.05 + (V0 - 0.05) * i / 300 for i in range(301)]
    thick = [(X(E), Y(math.log10(barrier_T_thick(E)))) for E in Es if barrier_T_thick(E) >= 1e-6]
    exact = [(X(E), Y(math.log10(barrier_T(E)))) for E in Es if barrier_T(E) >= 1e-6]
    b.append(poly(exact, PINK, 2.8))
    b.append(poly(thick, BLUE, 1.3, dash='5 4'))
    T25 = barrier_T(2.5)
    p = (X(2.5), Y(math.log10(T25)))
    b.append(dot(p, 3.6, GOLD))
    b.append(text(p[0] + 9, p[1] + 16, t['point'].format(t=num(T25 * 1e3, 3, lang)), GOLD, 10.5))
    b.append(text(p[0] + 9, p[1] + 30, t['at'], GOLD, 10))
    # legend
    b.append(line((xa + 12, top + 12), (xa + 34, top + 12), PINK, 2.8))
    b.append(text(xa + 40, top + 16, t['exact'], PINK, 10.5))
    b.append(line((xa + 12, top + 28), (xa + 34, top + 28), BLUE, 1.3, dash='5 4'))
    b.append(text(xa + 40, top + 32, t['thick'], BLUE, 10.5))
    b.append(text((xa + xb) / 2, base + 34, t['energy'], WHITE, 10.5, 'middle'))
    # ---- right panel: 5 < E < 20 eV, T from 0 to 1
    xc, xd = 312, 520
    E_MAX = 20.0
    X2 = lambda E: xc + (xd - xc) * (E - V0) / (E_MAX - V0)
    top2 = top + 22
    Y2 = lambda T: base - (base - top2) * T
    b.append(text((xc + xd) / 2, 48, t['above'], GREY, 10.5, 'middle'))
    b.append(line((xc, base), (xd, base), GREY, 0.9))
    b.append(line((xc, base), (xc, top2), GREY, 0.9))
    for T in (0.5, 1.0):
        b.append(line((xc, Y2(T)), (xd, Y2(T)), GREY, 0.5, dash='2 4', opacity=0.6))
    for T, lab in ((0.0, '0'), (0.5, num(0.5, 1, lang)), (1.0, '1')):
        b.append(text(xc - 5, Y2(T) + 4, lab, GREY, 10, 'end'))
    for E in (5, 10, 15, 20):
        b.append(line((X2(E), base), (X2(E), base + 4), GREY, 0.9))
        b.append(text(X2(E), base + 16, str(E), GREY, 10, 'middle'))
    Es = [V0 + (E_MAX - V0) * i / 600 for i in range(601)]
    b.append(poly([(X2(E), Y2(barrier_T(E))) for E in Es], PINK, 2.2))
    for n in (1, 2, 3):
        En = V0 + n * n * E_BOX
        b.append(dot((X2(En), Y2(1.0)), 3.4, GOLD))
        b.append(text(X2(En), Y2(1.0) - 9, num(En, 2, lang), GOLD, 10, 'middle'))
    b.append(dot((X2(V0), Y2(barrier_T(V0))), 3.2, WHITE))
    b.append(text(X2(V0) + 9, Y2(barrier_T(V0)) + 4, t['top'].format(v=num(barrier_T(V0), 3, lang)), WHITE, 10))
    for h in (1.5, 2.5):
        Eh = V0 + h * h * E_BOX
        b.append(text(X2(Eh), Y2(barrier_T(Eh)) + 15, num(barrier_T(Eh), 2, lang), GREY, 10, 'middle'))
    b.append(text((xc + xd) / 2 + 12, Y2(0.38), t['full'].format(e=num(E_BOX, 3, lang)), GOLD, 10.5, 'middle'))
    b.append(text((xc + xd) / 2, base + 34, t['energy'], WHITE, 10.5, 'middle'))
    write('qm_barrier_transmission', lang, b)


# ---------------------------------------------------------------- figure 2
TXT2 = {
    'en': {'title': 'The comb of Kronig and Penney, P = 3π/2: a band wherever |f(qa)| ≤ 1',
           'f': 'f(qa) = cos qa + P sin(qa)/(qa)', 'band': 'band {n}', 'gap': 'gap', 'start': 'f(0) = 1 + P',
           'cell': 'a = 0.5 nm:', 'range': '{lo}–{hi} eV',
           'tops': 'white: the tops, qa = nπ, the levels of a box of width a;  gold: the bottoms'},
    'sr': {'title': 'Чешаљ Кронига и Пенија, P = 3π/2: зона свуда где је |f(qa)| ≤ 1',
           'f': 'f(qa) = cos qa + P sin(qa)/(qa)', 'band': 'зона {n}', 'gap': 'процеп', 'start': 'f(0) = 1 + P',
           'cell': 'a = 0,5 nm:', 'range': '{lo}–{hi} eV',
           'tops': 'бело: врхови, qa = nπ, нивои кутије ширине a;  златно: дна зона'},
}


def fig_comb(lang):
    t = TXT2[lang]
    b = [text(W / 2, 24, t['title'], WHITE, 12.5, 'middle', bold=True)]
    x0, x1, top, base = 48, 520, 40, 236
    X_MAX, F_MIN, F_MAX = 10.2, -1.8, 3.2
    X = lambda x: x0 + (x1 - x0) * x / X_MAX
    Y = lambda f: base - (base - top) * (f - F_MIN) / (F_MAX - F_MIN)
    for k, (lo, hi) in enumerate(BANDS):
        b.append(rect(X(lo), top, X(hi), base, BLUE, 0.16))
        b.append(text(X((lo + hi) / 2), top + 13, t['band'].format(n=k + 1), BLUE, 10.5, 'middle'))
    for lo, hi in ((PI, 1.5 * PI), (2 * PI, EDGE3)):
        b.append(text(X((lo + hi) / 2), top + 13, t['gap'], GREY, 10, 'middle'))
    b.append(line((x0, base), (x1, base), GREY, 0.9))
    b.append(line((x0, base), (x0, top), GREY, 0.9))
    b.append(line((x0, Y(0)), (x1, Y(0)), GREY, 0.5, opacity=0.5))
    for f, lab in ((1, '+1'), (-1, '−1'), (0, '0')):
        if f:
            b.append(line((x0, Y(f)), (x1, Y(f)), WHITE, 0.9, dash='5 4', opacity=0.75))
        b.append(text(x0 - 5, Y(f) + 4, lab, GREY, 10, 'end'))
    for k, lab in ((0, '0'), (1, 'π'), (2, '2π'), (3, '3π')):
        b.append(line((X(k * PI), base), (X(k * PI), base + 4), GREY, 0.9))
        b.append(text(X(k * PI), base + 16, lab, GREY, 10.5, 'middle'))
    b.append(text(x1, base + 16, 'qa', WHITE, 10.5, 'end'))
    start = bisect(lambda x: comb(x) - F_MAX, 0.2, 2.0)
    xs = [start + (X_MAX - start) * i / 700 for i in range(701)]
    b.append(poly([(X(x), Y(comb(x))) for x in xs], PINK, 2.2))
    b.append(text(X(5.6), top + 31, t['f'], PINK, 11, 'middle'))
    b.append(text(x0 + 7, Y(-0.34), t['start'], GREY, 10))
    b.append(text(x0 + 7, Y(-0.34) + 13, '= ' + num(1 + P_COMB, 2, lang), GREY, 10))
    # the edges: bottoms in gold, tops in white
    b.append(dot((X(EDGE1), Y(1)), 3.4, GOLD))
    b.append(text(X(EDGE1) + 6, Y(1) - 7, num(EDGE1, 4, lang), GOLD, 10))
    b.append(dot((X(1.5 * PI), Y(-1)), 3.4, GOLD))
    b.append(text(X(1.5 * PI) + 6, Y(-1) + 14, '3π/2', GOLD, 10))
    b.append(dot((X(EDGE3), Y(1)), 3.4, GOLD))
    b.append(text(X(EDGE3) + 6, Y(1) - 7, num(EDGE3, 4, lang), GOLD, 10))
    for n in (1, 2, 3):
        b.append(dot((X(n * PI), Y((-1) ** n)), 3.2, WHITE))
    # the energies of the bands for a = 0.5 nm
    b.append(text(x0, base + 38, t['cell'], WHITE, 10))
    for lo, hi in BANDS:
        lab = t['range'].format(lo=num(lo * lo * E_CELL, 2, lang), hi=num(hi * hi * E_CELL, 2, lang))
        b.append(text(X((lo + hi) / 2), base + 38, lab, BLUE, 10, 'middle'))
    b.append(text(W / 2, base + 62, t['tops'], GREY, 10, 'middle'))
    write('qm_kronig_penney_bands', lang, b)


checks()
for lang in ('en', 'sr'):
    fig_barrier(lang)
    fig_comb(lang)
print('qm_examples_one_particle.py: all checks passed; 4 files written to', OUT)
