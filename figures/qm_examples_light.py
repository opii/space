#!/usr/bin/env python3
"""Figures and numbers of lesson `qm_examples_tunnelling_heat_light`
(quantum mechanics by examples: tunnelling, heat, qubits and light).

  qm_geiger_nuttall   left: the logarithm of the half-life of nine alpha emitters against Z_d / sqrt(Q),
                      measured (dots) and computed from Gamow's exponent with the one model parameter
                      r_0 = 1.2 fm (rings), with the straight line of Geiger and Nuttall fitted to the measured
                      points; right: the logarithm of the ratio computed / measured for each emitter
  qm_planck_sun_cmb   Planck's curve per unit wavelength, normalized to its maximum, for the Sun
                      (5772 K) and for the cosmic microwave background (2.7255 K) on a logarithmic
                      axis of wavelengths: the same curve, shifted by the ratio of the temperatures

The script also recomputes and asserts every computed number of the lesson (ten examples and the exercises).
Measured and evaluated values stand in ONE table at the top (`MEASURED` and `ALPHA_EMITTERS`), the
values that are only assumed for an example in `ASSUMED`; everything else is computed from them and
from the constants.

Usage: python3 figures/qm_examples_light.py <out_dir>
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
LABELS = []
PI = math.pi

# ---------------------------------------------------------------- constants
# Exact by the definition of the SI (2019).
H_PLANCK = 6.62607015e-34          # J s
E_CHARGE = 1.602176634e-19         # C
C_LIGHT = 299792458.0              # m / s
K_BOLTZ = 1.380649e-23             # J / K
HBAR = H_PLANCK / (2 * PI)
# CODATA 2022.
M_E = 9.1093837139e-31             # kg
M_P = 1.67262192595e-27            # kg
M_N = 1.67492750056e-27            # kg
U_MASS = 1.66053906892e-27         # kg, the atomic mass constant
M_ALPHA_U = 4.001506179            # the mass of the alpha particle in u
A_BOHR = 5.29177210544e-11         # m
ALPHA = 7.2973525643e-3            # the fine-structure constant
RYDBERG_EV = 13.605693123          # eV
EPS0 = 8.8541878188e-12            # F / m
MEC2_EV = 510998.95069             # eV
GAMMA_P_MHZ_T = 42.577478461       # proton gyromagnetic ratio over 2 pi, MHz / T
G_STANDARD = 9.80665               # m / s^2, the standard acceleration of gravity (a convention)
ASTRO_UNIT = 1.495978707e11        # m, exact (IAU 2012 Resolution B2)
YEAR = 3.15576e7                   # s, the Julian year
ZETA3 = 1.2020569031595943         # Apery's constant (OEIS A002117)
AIRY_ZEROS_DLMF = (2.3381074105, 4.0879494441, 5.5205598281)   # DLMF, Table 9.9.1 (minus the zeros of Ai)

# ---------------------------------------------------------------- measured values: ONE table
# name: (value, unit, source). Correct a value here and rerun: every assert below follows it.
MEASURED = {
    'neutron_turning_height': (12.2, 'micrometre',
                               'Nesvizhevsky et al., Eur. Phys. J. C 40, 479 (2005): 12.2 +- 1.8 (syst) +- 0.7 (stat)'),
    'neutron_slit': (15.0, 'micrometre',
                     'Nesvizhevsky et al., Nature 415, 297 (2002): no neutrons below a slit of about 15'),
    'Z_width': (2.4955, 'GeV', 'Particle Data Group 2026: 2.4955 +- 0.0023'),
    'Z_mass': (91.1879, 'GeV', 'Particle Data Group 2026: 91.1879 +- 0.0020'),
    'solar_constant': (1361.0, 'W / m^2', 'IAU 2015 Resolution B3, nominal total solar irradiance'),
    'solar_radius': (6.957e8, 'm', 'IAU 2015 Resolution B3, nominal solar radius'),
    'solar_temperature': (5772.0, 'K', 'IAU 2015 Resolution B3, nominal effective temperature'),
    'cmb_temperature': (2.7255, 'K', 'Fixsen, Astrophys. J. 707, 916 (2009): 2.72548 +- 0.00057'),
    'cmb_photons': (410.73, '1 / cm^3', 'Particle Data Group 2024, astrophysical constants: 410.73(27)'),
    'device_T1': (85.0, 'microsecond', 'Krantz et al., Appl. Phys. Rev. 6, 021318 (2019), an example device'),
    'device_T2': (95.0, 'microsecond', 'Krantz et al., Appl. Phys. Rev. 6, 021318 (2019), the same device'),
    'hene_vacuum': (632.991, 'nm', 'helium-neon laser, 632.99138 nm in vacuum'),
    'hene_air': (632.816, 'nm', 'helium-neon laser, 632.81646 nm in air'),
    'lyman_alpha_rate': (6.2648e8, '1 / s', 'NIST Atomic Spectra Database, H I, 1s - 2p1/2'),
    'two_photon_rate': (8.2294, '1 / s', 'Jentschura, Phys. Rev. A 69, 052118 (2004): 8.229352 for the 2s state'),
    'lamb_shift': (1057.845, 'MHz', 'Lundeen and Pipkin, Phys. Rev. Lett. 46, 232 (1981): 1057.845(9)'),
    'fine_structure_n2': (10969.05, 'MHz', 'NIST Atomic Spectra Database, H I levels 2p3/2 - 2p1/2'),
    'bethe_average_energy': (17.8, 'Ry', 'Bethe, Phys. Rev. 72, 339 (1947), a numerical average'),
    'bethe_result': (1040.0, 'MHz', 'Bethe, Phys. Rev. 72, 339 (1947)'),
}
# nuclide, Z of the daughter, A of the daughter, Q in MeV (AME2020, four digits), half-life in s (ENSDF)
ALPHA_EMITTERS = [
    ('212Po', 82, 208, 8.954, 294.3e-9),
    ('214Po', 82, 210, 7.834, 163.46e-6),
    ('216Po', 82, 212, 6.906, 0.1440),
    ('218Po', 82, 214, 6.115, 3.097 * 60),
    ('210Po', 82, 206, 5.408, 138.376 * 86400),
    ('222Rn', 84, 218, 5.590, 3.8222 * 86400),
    ('226Ra', 86, 222, 4.871, 1600 * YEAR),
    ('232Th', 88, 228, 4.082, 1.40e10 * YEAR),
    ('238U', 90, 234, 4.270, 4.468e9 * YEAR),
]
# ---------------------------------------------------------------- assumed for the examples ("say")
ASSUMED = {
    'r0': 1.2e-15,                 # m, the radius parameter of the nucleus (a model)
    'qubit_frequency': 5e9,        # Hz, a typical superconducting qubit
    'fridge': 0.020,               # K
    'warm_plate': 0.100,           # K
    'nmr_field': 9.4,              # T, a "400 MHz" magnet
    'room': 300.0,                 # K
    'schmidt_angle': PI / 6,       # the entangled state cos(theta)|00> + sin(theta)|11>
    'record_angle': 0.1,           # rad, between the two records one particle can carry
    'record_count': 1000,
    'T1': 100e-6,                  # s
    'Tphi': 100e-6,                # s
    'operation': 50e-9,            # s
    'laser_power': 1e-3,           # W
    'pulse': 1e-9,                 # s
}


# ---------------------------------------------------------------- drawing helpers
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


def ring(p, r, color, width):
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"/>')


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
    s = f'{x:.{digits}f}'.replace('-', '−')
    return s.replace('.', ',') if lang == 'sr' else s


def sig(x, digits):
    """x rounded to the given number of significant digits (for the asserts)."""
    if x == 0:
        return 0.0
    return round(x, digits - 1 - math.floor(math.log10(abs(x))))


# ---------------------------------------------------------------- the physics
def bisect(f, a, b, steps=200):
    fa = f(a)
    assert fa * f(b) < 0
    for _ in range(steps):
        m = (a + b) / 2
        fm = f(m)
        if fa * fm <= 0:
            b = m
        else:
            a, fa = m, fm
    return (a + b) / 2


def airy_ai(x):
    """Ai(x) from its Maclaurin series (good for |x| < 8 in double precision)."""
    c1 = 3 ** (-2 / 3) / math.gamma(2 / 3)
    c2 = 3 ** (-1 / 3) / math.gamma(1 / 3)
    f, g = 1.0, x
    tf, tg = 1.0, x
    for k in range(1, 80):
        tf *= x ** 3 / ((3 * k - 1) * (3 * k))
        tg *= x ** 3 / ((3 * k) * (3 * k + 1))
        f += tf
        g += tg
    return c1 * f - c2 * g


AIRY_ZEROS = [-bisect(airy_ai, a, b) for a, b in ((-2.6, -2.0), (-4.4, -3.8), (-5.8, -5.2))]


def bohr_sommerfeld_bouncer(n):
    """The rule: area of the parabolic segment = 2 pi hbar (n - 1/4), in units of the scale."""
    return (1.5 * PI * (n - 0.25)) ** (2 / 3)


BOUNCER_ENERGY = (M_N * G_STANDARD ** 2 * HBAR ** 2 / 2) ** (1 / 3)            # J
BOUNCER_LENGTH = BOUNCER_ENERGY / (M_N * G_STANDARD)                           # m
COULOMB = E_CHARGE ** 2 / (4 * PI * EPS0)                                      # J m, e^2 / (4 pi eps0)


def gamow(Zd, Ad, Q_MeV, r0=None):
    """Gamow's model of alpha decay. Returns a dict: R, b (m), x, v (m/s), two_gamma, P, attempts
    (1/s), rate (1/s), half (s)."""
    r0 = ASSUMED['r0'] if r0 is None else r0
    ma, md = M_ALPHA_U * U_MASS, Ad * U_MASS
    mu = ma * md / (ma + md)
    R = r0 * (Ad ** (1 / 3) + 4 ** (1 / 3))
    Q = Q_MeV * 1e6 * E_CHARGE
    b = 2 * Zd * COULOMB / Q
    x = R / b
    v = math.sqrt(2 * Q / mu)
    two_gamma = 8 * Zd * COULOMB / (HBAR * v) * (math.acos(math.sqrt(x)) - math.sqrt(x * (1 - x)))
    P = math.exp(-two_gamma)
    attempts = v / (2 * R)
    rate = attempts * P
    return dict(R=R, b=b, x=x, v=v, two_gamma=two_gamma, P=P, attempts=attempts, rate=rate,
                half=math.log(2) / rate, mu=mu)


def gamow_integral(Zd, Ad, Q_MeV, steps=200000):
    """The same exponent by direct quadrature of (2/hbar) sqrt(2 mu (V - Q)) from R to b
    (substitution r = b cos^2(theta) removes the square-root end point)."""
    g = gamow(Zd, Ad, Q_MeV)
    Q = Q_MeV * 1e6 * E_CHARGE
    th0 = math.acos(math.sqrt(g['x']))
    total = 0.0
    for i in range(steps):
        th = (i + 0.5) * th0 / steps
        r = g['b'] * math.cos(th) ** 2
        k = math.sqrt(2 * g['mu'] * (2 * Zd * COULOMB / r - Q))
        total += k * 2 * g['b'] * math.cos(th) * math.sin(th) * th0 / steps
    return 2 * total / HBAR


GAMOW = {name: gamow(Zd, Ad, Q) for name, Zd, Ad, Q, _ in ALPHA_EMITTERS}
LOG_MEASURED = {name: math.log10(t) for name, _, _, _, t in ALPHA_EMITTERS}
LOG_COMPUTED = {name: math.log10(GAMOW[name]['half']) for name in GAMOW}
LOG_DIFF = {name: LOG_COMPUTED[name] - LOG_MEASURED[name] for name in GAMOW}
GN_X = {name: Zd / math.sqrt(Q) for name, Zd, _, Q, _ in ALPHA_EMITTERS}


def least_squares(xs, ys):
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    return slope, my - slope * mx


GN_SLOPE, GN_INTERCEPT = least_squares([GN_X[n] for n in GN_X], [LOG_MEASURED[n] for n in GN_X])


def planck_shape(x):
    """x^5 / (e^x - 1): Planck's law per unit wavelength as a function of x = h c / (lambda k T)."""
    return x ** 5 / math.expm1(x)


WIEN_X = bisect(lambda x: 5 * (1 - math.exp(-x)) - x, 4.0, 6.0)
WIEN_B = H_PLANCK * C_LIGHT / (WIEN_X * K_BOLTZ)                               # m K
SIGMA_SB = 2 * PI ** 5 * K_BOLTZ ** 4 / (15 * H_PLANCK ** 3 * C_LIGHT ** 2)    # W m^-2 K^-4
T_SUN = MEASURED['solar_temperature'][0]
T_CMB = MEASURED['cmb_temperature'][0]


def photon_density(T):
    """Photons per cubic metre of black-body radiation: 16 pi zeta(3) (k T / h c)^3."""
    return 16 * PI * ZETA3 * (K_BOLTZ * T / (H_PLANCK * C_LIGHT)) ** 3


def integrate(f, a, b, steps=200000):
    h = (b - a) / steps
    return sum(f(a + (i + 0.5) * h) for i in range(steps)) * h


def checks():
    eV = E_CHARGE
    hbar_eVs = HBAR / eV
    hc_eVnm = H_PLANCK * C_LIGHT / eV * 1e9
    kB_eV = K_BOLTZ / eV
    # ---------------- section 1: the box of units
    assert sig(hbar_eVs, 6) == 6.58212e-16
    assert sig(hc_eVnm, 6) == 1239.84
    assert sig(HBAR * C_LIGHT / eV * 1e9, 6) == 197.327             # eV nm = MeV fm
    assert sig(kB_eV, 6) == 8.61733e-5
    assert sig(COULOMB / eV * 1e9, 6) == 1.43996                    # eV nm = MeV fm
    assert abs(COULOMB / (HBAR * C_LIGHT) - ALPHA) < 1e-12 and sig(1 / ALPHA, 6) == 137.036
    assert sig(U_MASS * C_LIGHT ** 2 / eV / 1e6, 6) == 931.494      # MeV
    assert sig(H_PLANCK / K_BOLTZ * 1e12, 6) == 47.9924             # mK per GHz
    assert round(MEC2_EV) == 510999
    assert sig(M_N * C_LIGHT ** 2 / eV / 1e6, 6) == 939.565         # MeV
    # ---------------- example 1: three areas in the phase plane
    # the oscillator: the ellipse has the area 2 pi E / omega (checked by quadrature for one case)
    m, w, E = 1.3, 0.7, 2.1
    a = math.sqrt(2 * E / (m * w * w))
    area = 2 * integrate(lambda x: math.sqrt(max(2 * m * (E - m * w * w * x * x / 2), 0)), -a, a)
    assert abs(area - 2 * PI * E / w) < 1e-6
    # the bouncer: the parabolic segment has the area (4/3) h sqrt(2 m E), h = E / (m g)
    g = 0.9
    h = E / (m * g)
    area = 2 * integrate(lambda z: math.sqrt(max(2 * m * (E - m * g * z), 0)), 0, h)
    assert abs(area - 4 / 3 * h * math.sqrt(2 * m * E)) < 1e-6
    # the scale and the levels of a neutron above a mirror
    assert sig(BOUNCER_ENERGY / eV * 1e12, 5) == 0.60165                         # peV
    assert sig(BOUNCER_LENGTH * 1e6, 4) == 5.869                                 # micrometre
    assert abs(HBAR ** 2 / (2 * M_N * BOUNCER_LENGTH ** 2) - BOUNCER_ENERGY) < 1e-9 * BOUNCER_ENERGY
    assert all(abs(z - d) < 1e-8 for z, d in zip(AIRY_ZEROS, AIRY_ZEROS_DLMF))
    rule = [bohr_sommerfeld_bouncer(n) for n in (1, 2, 3)]
    assert [round(r, 5) for r in rule] == [2.32025, 4.08181, 5.51716]
    assert [round(z, 5) for z in AIRY_ZEROS] == [2.33811, 4.08795, 5.52056]
    errors = [(z - r) / z * 100 for z, r in zip(AIRY_ZEROS, rule)]
    assert [round(e, 2) for e in errors] == [0.76, 0.15, 0.06]
    E1 = BOUNCER_ENERGY * AIRY_ZEROS[0] / eV * 1e12
    E1_rule = BOUNCER_ENERGY * rule[0] / eV * 1e12
    assert round(E1, 4) == 1.4067 and round(E1_rule, 4) == 1.3960
    assert [round(BOUNCER_ENERGY * z / eV * 1e12, 2) for z in AIRY_ZEROS] == [1.41, 2.46, 3.32]
    z1 = BOUNCER_LENGTH * AIRY_ZEROS[0] * 1e6
    assert round(z1, 2) == 13.72 and round(BOUNCER_LENGTH * rule[0] * 1e6, 2) == 13.62
    lo = MEASURED['neutron_turning_height'][0] - 1.8 - 0.7
    hi = MEASURED['neutron_turning_height'][0] + 1.8 + 0.7
    assert lo < z1 < hi and z1 < MEASURED['neutron_slit'][0]
    assert sig(BOUNCER_ENERGY * AIRY_ZEROS[0] / K_BOLTZ, 2) == 1.6e-8            # K
    assert round(math.sqrt(2 * G_STANDARD * z1 * 1e-6) * 100, 2) == 1.64         # cm / s
    # the box: 2 L sqrt(2 m E) = 2 pi hbar n gives the exact levels
    L, n = 1e-9, 3
    En = PI ** 2 * HBAR ** 2 * n ** 2 / (2 * M_E * L ** 2)
    assert abs(2 * L * math.sqrt(2 * M_E * En) - 2 * PI * HBAR * n) < 1e-12 * HBAR
    # ---------------- example 2: Gamow's alpha decay
    po, ur = GAMOW['212Po'], GAMOW['238U']
    assert round(po['R'] * 1e15, 2) == 9.01 and round(po['b'] * 1e15, 2) == 26.37
    assert round(po['x'], 4) == 0.3418 and round(po['v'] / C_LIGHT, 4) == 0.0700
    assert round(po['two_gamma'], 2) == 32.29 and sig(po['P'], 2) == 9.5e-15
    assert sig(po['attempts'], 3) == 1.16e21 and sig(po['half'], 2) == 6.3e-8
    assert round(ur['R'] * 1e15, 2) == 9.30 and round(ur['b'] * 1e15, 2) == 60.70
    assert round(ur['x'], 4) == 0.1532 and round(ur['v'] / C_LIGHT, 4) == 0.0483
    assert round(ur['two_gamma'], 2) == 87.99 and sig(ur['P'], 2) == 6.1e-39
    assert sig(ur['attempts'], 3) == 7.78e20
    assert sig(ur['half'], 3) == 1.46e17 and sig(ur['half'] / YEAR, 2) == 4.6e9
    for name, Zd, Ad, Q, _ in ALPHA_EMITTERS:
        if name in ('212Po', '238U'):
            assert abs(gamow_integral(Zd, Ad, Q) - GAMOW[name]['two_gamma']) < 1e-6
    # the form with alpha, and the thick-barrier limit 4 pi Z alpha c / v
    assert abs(8 * 82 * ALPHA * C_LIGHT / po['v'] * (math.acos(math.sqrt(po['x']))
               - math.sqrt(po['x'] * (1 - po['x']))) - po['two_gamma']) < 1e-9
    assert round(4 * PI * 82 * ALPHA * C_LIGHT / po['v'], 1) == 107.5
    assert round(4 * PI * 90 * ALPHA * C_LIGHT / ur['v'], 1) == 171.0
    # the measured half-lives of the two, and the nine differences of logarithms
    half = {name: t for name, _, _, _, t in ALPHA_EMITTERS}
    assert sig(half['212Po'], 3) == 2.94e-7 and sig(half['238U'] / YEAR, 4) == 4.468e9
    assert round(half['212Po'] / po['half'], 1) == 4.7
    assert round(ur['half'] / half['238U'], 2) == 1.03
    assert round(math.log10(half['238U'] / half['212Po']), 1) == 23.7
    assert round(8.954 / 4.270, 1) == 2.1
    assert round((ur['two_gamma'] - po['two_gamma']) / math.log(10), 1) == 24.2
    diffs = [round(LOG_DIFF[name], 2) for name, *_ in ALPHA_EMITTERS]
    assert diffs == [-0.67, -0.47, -0.40, -0.38, -1.61, -0.21, -0.18, 0.02, 0.01], diffs
    others = [abs(LOG_DIFF[name]) for name in LOG_DIFF if name != '210Po']
    assert round(10 ** -LOG_DIFF['210Po']) == 41 and 210 - 84 == 126
    assert max(others) < math.log10(5) and round(10 ** max(others), 1) == 4.7
    assert round(GN_SLOPE, 2) == 1.48 and round(GN_INTERCEPT, 1) == -46.8
    # the sensitivity to the one parameter of the model: r0 = 1.15 and 1.25 fm for uranium-238
    lo, hi = (gamow(90, 234, 4.270, r0)['half'] / ur['half'] for r0 in (1.25e-15, 1.15e-15))
    assert round(hi, 1) == 5.0 and round(1 / lo, 1) == 4.8
    # ---------------- example 3: a resonance is a pole
    width = {name: hbar_eVs * math.log(2) / t for name, t in half.items()}
    assert sig(width['238U'], 3) == 3.24e-33 and sig(width['212Po'], 3) == 1.55e-9
    z_width = MEASURED['Z_width'][0] * 1e9
    tau_z = hbar_eVs / z_width
    assert sig(tau_z, 3) == 2.64e-25
    assert round(C_LIGHT * tau_z * 1e15, 3) == 0.079                             # fm
    assert round(math.log10(z_width / width['238U'])) == 42
    assert round(MEASURED['Z_width'][0] / MEASURED['Z_mass'][0] * 100, 1) == 2.7
    # the transform of the decaying amplitude, by quadrature (hbar = 1): i / (E - z)
    Er, Gam, E = 1.0, 0.2, 1.37
    zs = complex(Er, -Gam / 2)
    re = integrate(lambda t: (math.cos((E - Er) * t) * math.exp(-Gam * t / 2)), 0, 200, 400000)
    im = integrate(lambda t: (math.sin((E - Er) * t) * math.exp(-Gam * t / 2)), 0, 200, 400000)
    assert abs(complex(re, im) - 1j / (E - zs)) < 1e-6
    lor = integrate(lambda x: 1 / ((x - Er) ** 2 + Gam ** 2 / 4), -4000, 4000, 4000000)
    assert abs(lor - 2 * PI / Gam) < 1e-3 and abs(1 / ((Gam / 2) ** 2 + Gam ** 2 / 4) - 0.5 / (Gam ** 2 / 4)) < 1e-9
    # ---------------- example 4: a thermal qubit and a thermal spin
    f = ASSUMED['qubit_frequency']
    theta = H_PLANCK * f / K_BOLTZ
    assert round(theta, 6) == 0.239962
    x_cold, x_warm = theta / ASSUMED['fridge'], theta / ASSUMED['warm_plate']
    assert round(x_cold, 3) == 11.998 and round(x_warm, 5) == 2.39962
    p_cold, p_warm = 1 / (1 + math.exp(x_cold)), 1 / (1 + math.exp(x_warm))
    assert sig(p_cold, 3) == 6.16e-6 and sig(p_warm, 3) == 0.0832
    assert sig(math.exp(-12), 3) == 6.14e-6 and round(1 / p_warm) == 12
    assert sig(H_PLANCK * f / eV * 1e6, 4) == 20.68                              # micro-eV
    f_nmr = GAMMA_P_MHZ_T * 1e6 * ASSUMED['nmr_field']
    assert round(f_nmr / 1e6, 3) == 400.228
    y = H_PLANCK * f_nmr / (K_BOLTZ * ASSUMED['room'])
    assert sig(y, 5) == 6.4026e-5
    pol = math.tanh(y / 2)
    assert sig(pol, 4) == 3.201e-5 and abs(pol - y / 2) < 1e-13
    assert round(pol * 1e6) == 32
    assert abs((1 - p_cold) - p_cold - math.tanh(x_cold / 2)) < 1e-12
    # ---------------- example 5: black-body radiation
    assert round(WIEN_X, 5) == 4.96511
    assert abs(5 * (1 - math.exp(-WIEN_X)) - WIEN_X) < 1e-12
    assert 5 * (1 - math.exp(-4.965)) - 4.965 > 0 > 5 * (1 - math.exp(-4.9652)) - 4.9652
    assert all(planck_shape(WIEN_X) > planck_shape(WIEN_X + d) for d in (-0.01, 0.01))
    assert sig(WIEN_B, 6) == 2.89777e-3
    assert round(WIEN_B / T_SUN * 1e9, 1) == 502.0 and round(WIEN_B / T_CMB * 1e3, 3) == 1.063
    assert sig(SIGMA_SB, 6) == 5.67037e-8
    stefan = integrate(lambda x: x ** 3 / math.expm1(x) if x > 0 else 0.0, 0, 60, 600000)
    assert abs(stefan - PI ** 4 / 15) < 1e-6
    theta_sun = MEASURED['solar_radius'][0] / ASTRO_UNIT
    assert sig(theta_sun, 5) == 4.6505e-3 and round(math.degrees(theta_sun) * 60, 1) == 16.0
    T_from_S = (MEASURED['solar_constant'][0] / (SIGMA_SB * theta_sun ** 2)) ** 0.25
    assert round(T_from_S, 1) == 5771.8 and round(T_from_S) == T_SUN
    assert sig(SIGMA_SB * T_SUN ** 4 / 1e6, 3) == 62.9                           # MW / m^2
    n_cmb = photon_density(T_CMB) / 1e6
    assert round(n_cmb, 1) == 410.7 and abs(n_cmb - MEASURED['cmb_photons'][0]) < 0.27
    count = integrate(lambda x: x ** 2 / math.expm1(x) if x > 0 else 0.0, 0, 60, 600000)
    assert abs(count - 2 * ZETA3) < 1e-6
    mean_energy = PI ** 4 / (30 * ZETA3)
    assert round(mean_energy, 3) == 2.701 and sig(mean_energy * kB_eV * T_CMB * 1e3, 3) == 0.634   # meV
    assert sig(C_LIGHT / (WIEN_B / T_CMB) / 1e9, 3) == 282.0                     # GHz, c / lambda_max
    x_f = bisect(lambda y: 3 * (1 - math.exp(-y)) - y, 2.0, 4.0)                 # the peak per unit frequency
    assert round(x_f, 4) == 2.8214 and round(x_f * K_BOLTZ * T_CMB / H_PLANCK / 1e9) == 160   # GHz
    x = 0.01
    assert abs(x / math.expm1(x) - 1) < x                                        # equipartition
    assert round(T_SUN / T_CMB) == 2118 and round(math.log10(T_SUN / T_CMB), 3) == 3.326
    # ---------------- example 6: a partial trace, an entropy and a record
    th = ASSUMED['schmidt_angle']
    p = [math.cos(th) ** 2, math.sin(th) ** 2]
    assert abs(p[0] - 0.75) < 1e-12 and abs(p[1] - 0.25) < 1e-12
    purity = p[0] ** 2 + p[1] ** 2
    assert abs(purity - 0.625) < 1e-12 and abs(purity - (1 - math.sin(2 * th) ** 2 / 2)) < 1e-12
    S = -sum(q * math.log(q) for q in p)
    assert abs(S - (2 * math.log(2) - 0.75 * math.log(3))) < 1e-12
    assert round(S, 4) == 0.5623 and round(S / math.log(2), 4) == 0.8113 and round(math.log(2), 4) == 0.6931
    d, N = ASSUMED['record_angle'], ASSUMED['record_count']
    overlap = math.cos(d) ** N
    assert round(math.cos(d), 6) == 0.995004 and sig(overlap, 3) == 6.68e-3
    assert sig(math.exp(-N * d * d / 2), 3) == 6.74e-3 and sig(overlap / 2, 3) == 3.34e-3
    assert abs(overlap - math.exp(-N * d * d / 2 - N * d ** 4 / 12)) < 1e-6
    # ---------------- example 7: T1 and T2
    T1, Tphi, t = ASSUMED['T1'], ASSUMED['Tphi'], ASSUMED['operation']
    T2 = 1 / (1 / (2 * T1) + 1 / Tphi)
    assert round(T2 * 1e6, 2) == 66.67 and T2 < 2 * T1 and abs(T2 - 2 * T1 * Tphi / (2 * T1 + Tphi)) < 1e-18
    loss1, loss2 = 1 - math.exp(-t / T1), 1 - math.exp(-t / T2)
    assert sig(loss1, 2) == 5.0e-4 and sig(loss2, 2) == 7.5e-4
    assert round(loss1, 7) == 4.999e-4 and round(loss2, 7) == 7.497e-4
    assert round(T2 / t) == 1333 and round(T1 / t) == 2000
    T1_dev, T2_dev = MEASURED['device_T1'][0], MEASURED['device_T2'][0]          # a published device
    assert T2_dev < 2 * T1_dev and round(1 / (1 / T2_dev - 1 / (2 * T1_dev))) == 215
    gam = 1 - math.exp(-t / T1)                                                  # the damping channel
    assert abs(math.sqrt(1 - gam) - math.exp(-t / (2 * T1))) < 1e-15
    # ---------------- example 8: photons
    lam_vac, lam_air = MEASURED['hene_vacuum'][0], MEASURED['hene_air'][0]
    E_ph = hc_eVnm / lam_vac
    assert round(E_ph, 4) == 1.9587 and round(hc_eVnm / lam_air, 4) == 1.9592
    assert round(lam_vac / lam_air, 5) == 1.00028
    assert round(C_LIGHT / (lam_vac * 1e-9) / 1e12, 1) == 473.6                  # THz
    rate = ASSUMED['laser_power'] / (E_ph * eV)
    assert sig(rate, 4) == 3.187e15
    n_pulse = rate * ASSUMED['pulse']
    assert sig(n_pulse, 3) == 3.19e6 and round(math.sqrt(n_pulse)) == 1785
    assert sig(1 / math.sqrt(n_pulse), 2) == 5.6e-4
    s = 2.5                                                                      # Poisson: mean and variance
    pk = [math.exp(-s) * s ** k / math.factorial(k) for k in range(60)]
    mean = sum(k * q for k, q in enumerate(pk))
    assert abs(mean - s) < 1e-12 and abs(sum(k * k * q for k, q in enumerate(pk)) - mean ** 2 - s) < 1e-12
    # ---------------- example 9: spontaneous emission, 2p -> 1s
    radial = integrate(lambda r: r ** 4 * math.exp(-1.5 * r), 0, 80, 800000) / math.sqrt(6)
    assert abs(radial - 256 / (81 * math.sqrt(6))) < 1e-9
    d2 = radial ** 2 / 3
    assert abs(d2 - 2 ** 15 / 3 ** 10) < 1e-9 and round(d2, 4) == 0.5549
    omega_inf = 0.75 * RYDBERG_EV * eV / HBAR
    A_inf = 4 * ALPHA * omega_inf ** 3 / (3 * C_LIGHT ** 2) * d2 * A_BOHR ** 2
    closed = (2 / 3) ** 8 * ALPHA ** 5 * MEC2_EV / hbar_eVs
    assert abs(A_inf / closed - 1) < 1e-8 and sig(closed, 5) == 6.2683e8
    A = closed / (1 + M_E / M_P)
    assert sig(A, 5) == 6.2649e8 and round(1e9 / A, 4) == 1.5962
    assert abs(A / MEASURED['lyman_alpha_rate'][0] - 1) < 5e-5
    assert round(hbar_eVs * A * 1e7, 3) == 4.124 and round(A / (2 * PI) / 1e6, 1) == 99.7
    assert sig(A / (omega_inf / (1 + M_E / M_P)), 3) == 4.04e-8
    assert abs(A_inf / omega_inf - 2 ** 11 / 3 ** 9 * ALPHA ** 3) < 1e-16
    assert sig(omega_inf / A_inf, 3) == 2.47e7
    assert round(0.75 * RYDBERG_EV / (1 + M_E / M_P), 3) == 10.199               # eV
    tau_2s = 1 / MEASURED['two_photon_rate'][0]
    assert round(tau_2s, 4) == 0.1215 and sig(tau_2s * A, 2) == 7.6e7
    # the brief's first number (frequency reduced, Bohr radius not): kept here as a record
    w_mixed = omega_inf / (1 + M_E / M_P)
    A_mixed = 4 / 3 * ALPHA * w_mixed ** 3 * d2 * A_BOHR ** 2 / C_LIGHT ** 2
    assert sig(A_mixed, 4) == 6.258e8 and round(1e9 / A_mixed, 3) == 1.598
    # ---------------- example 10: the Lamb shift by Bethe's estimate
    arg = MEC2_EV / (MEASURED['bethe_average_energy'][0] * RYDBERG_EV)
    assert abs(arg - 2 / (17.8 * ALPHA ** 2)) < 1e-6 * arg and round(arg) == 2110
    assert round(math.log(arg), 4) == 7.6544
    shift_eV = 8 / (3 * PI) * ALPHA ** 3 * RYDBERG_EV / 8 * math.log(arg)
    assert sig(shift_eV, 4) == 4.294e-6
    shift_MHz = shift_eV * eV / H_PLANCK / 1e6
    assert round(shift_MHz, 1) == 1038.3
    assert abs(shift_MHz - ALPHA ** 5 * MEC2_EV * eV / H_PLANCK / (6 * PI) * math.log(arg) / 1e6) < 1e-6
    assert round((1 - shift_MHz / MEASURED['lamb_shift'][0]) * 100, 1) == 1.8
    assert round(MEASURED['lamb_shift'][0] / MEASURED['fine_structure_n2'][0], 3) == 0.096
    assert abs(shift_MHz - MEASURED['bethe_result'][0]) < 2
    # ---------------- the exercises
    # 1: an electron above a mirror in the field g (the same rule, another mass)
    eps_e = (M_E * G_STANDARD ** 2 * HBAR ** 2 / 2) ** (1 / 3)
    assert sig(eps_e / eV * 1e12, 3) == 0.0491                                   # peV
    assert sig(eps_e / (M_E * G_STANDARD) * 1e3, 3) == 0.881                     # mm
    assert sig((M_N / M_E) ** (1 / 3), 4) == 12.25
    # 2: 226Ra
    ra = GAMOW['226Ra']
    assert round(ra['two_gamma'], 2) == 72.77 and sig(ra['half'] / YEAR, 3) == 1.05e3
    assert round(ra['half'] / half['226Ra'], 2) == 0.66 and sig(ra['attempts'], 3) == 8.43e20
    assert sig(ra['half'], 2) == 3.3e10
    # 3: a resonance of width 1 eV
    assert sig(hbar_eVs / 1.0, 3) == 6.58e-16
    # 4: a qubit of 5 GHz at 50 mK
    assert sig(1 / (1 + math.exp(theta / 0.050)), 2) == 8.2e-3
    # 5: a body at 310 K
    assert round(WIEN_B / 310 * 1e6, 2) == 9.35                                  # micrometre
    assert round(SIGMA_SB * 310 ** 4) == 524                                     # W / m^2
    # 6: T1 = 50, Tphi = 200 microseconds
    assert abs(1 / (1 / 100 + 1 / 200) - 200 / 3) < 1e-12
    assert round(1 / (1 / (2 * 50) + 1 / 200), 2) == 66.67


# ---------------------------------------------------------------- figure 1
TXT1 = {
    'en': dict(title='Alpha decay: Gamow’s formula against nine measured half-lives',
               ylab='log_{10} t_{1/2}   (t in s)', xlab='Z_{d} / √Q   (Q in MeV)',
               measured='measured', computed='Gamow, r_{0} = 1.2 fm', law='line of Geiger and Nuttall',
               ratio='log_{10}(t_{calc} / t_{meas})', band='band: within a factor 5',
               shell='closed shell'),
    'sr': dict(title='Алфа-распад: Гамовљева формула и девет измерених времена',
               ylab='log_{10} t_{1/2}   (t у s)', xlab='Z_{d} / √Q   (Q у MeV)',
               measured='измерено', computed='Гамов, r_{0} = 1,2 fm', law='права Гајгера и Натала',
               ratio='log_{10}(t_{рач} / t_{мер})', band='трака: до на чинилац 5',
               shell='затворена љуска'),
}


def nuclide_label(name):
    mass = re.match(r'\d+', name).group(0)
    return f'^{{{mass}}}{name[len(mass):]}'


def fig_geiger_nuttall(lang):
    t = TXT1[lang]
    body = [text(W / 2, 26, t['title'], WHITE, 13, 'middle', True)]
    # ---- left panel
    ax0, ax1, ay0, ay1 = 50, 322, 262, 52
    u0, u1, v0, v1 = 26.0, 45.0, -9.0, 20.0

    def X(u):
        return ax0 + (u - u0) / (u1 - u0) * (ax1 - ax0)

    def Y(v):
        return ay0 + (v - v0) / (v1 - v0) * (ay1 - ay0)

    body.append(frame(ax0 - 8, ay1 - 10, ax1 + 8, ay0 + 6))
    for u in (28, 32, 36, 40, 44):
        body.append(line((X(u), ay0), (X(u), ay0 + 4), GREY, 1))
        body.append(text(X(u), ay0 + 20, str(u), GREY, 10, 'middle'))
    for v in (-6, 0, 6, 12, 18):
        body.append(line((ax0 - 4, Y(v)), (ax1 + 4, Y(v)), GREY, 0.6, '2 4', 0.5))
        body.append(text(ax0 - 12, Y(v) + 3.5, str(v).replace('-', '−'), GREY, 10, 'end'))
    body.append(text(ax0 - 2, ay1 + 4, t['ylab'], GREY, 10.5))
    body.append(text((ax0 + ax1) / 2, ay0 + 38, t['xlab'], GREY, 10.5, 'middle'))
    # the fitted line
    ua, ub = 26.6, 44.6
    body.append(line((X(ua), Y(GN_SLOPE * ua + GN_INTERCEPT)), (X(ub), Y(GN_SLOPE * ub + GN_INTERCEPT)),
                     GREY, 1.2, '5 4', 0.8))
    for name in GN_X:
        body.append(ring((X(GN_X[name]), Y(LOG_COMPUTED[name])), 5.2, BLUE, 1.4))
    for name in GN_X:
        body.append(dot((X(GN_X[name]), Y(LOG_MEASURED[name])), 2.9, PINK if name == '210Po' else GOLD))
    # a few names
    p = (X(GN_X['212Po']), Y(LOG_MEASURED['212Po']))
    body.append(text(p[0] + 10, p[1] + 8, nuclide_label('212Po'), WHITE, 10.5))
    p = (X(GN_X['210Po']), Y(LOG_MEASURED['210Po']))
    body.append(text(p[0] - 9, p[1] - 4, nuclide_label('210Po'), PINK, 10.5, 'end'))
    p = (X(GN_X['226Ra']), Y(LOG_MEASURED['226Ra']))
    body.append(text(p[0] + 10, p[1] + 8, nuclide_label('226Ra'), WHITE, 10.5))
    p = (X(GN_X['238U']), Y(LOG_MEASURED['238U']))
    body.append(text(p[0] - 10, p[1] - 11, nuclide_label('232Th') + ', ' + nuclide_label('238U'), WHITE, 10.5, 'end'))
    # the legend
    lx, ly = 186, 214
    body.append(dot((lx, ly), 2.9, GOLD))
    body.append(text(lx + 10, ly + 3.5, t['measured'], WHITE, 10))
    body.append(ring((lx, ly + 16), 5.2, BLUE, 1.4))
    body.append(text(lx + 10, ly + 19.5, t['computed'], WHITE, 10))
    body.append(line((lx - 7, ly + 32), (lx + 5, ly + 32), GREY, 1.2, '5 4', 0.8))
    body.append(text(lx + 10, ly + 35.5, t['law'], GREY, 10))
    # ---- right panel
    bx0, bx1, by0, by1 = 344, 530, 42, 270
    body.append(frame(bx0, by0, bx1, by1))
    body.append(text((bx0 + bx1) / 2, by0 + 18, t['ratio'], WHITE, 10.5, 'middle'))
    w0, w1, px0, px1 = -1.8, 0.75, 396.0, 522.0

    def XB(wv):
        return px0 + (wv - w0) / (w1 - w0) * (px1 - px0)

    top, step = by0 + 52, 18.6
    bottom = top + step * 8 + 8
    k5 = math.log10(5)
    body.append(rect(XB(-k5), top - 10, XB(k5), bottom, WHITE, 0.08))
    body.append(line((XB(0), top - 10), (XB(0), bottom + 2), GREY, 1))
    body.append(line((XB(-1), top - 10), (XB(-1), bottom + 2), GREY, 0.6, '2 4', 0.6))
    body.append(text(XB(0), bottom + 15, '0', GREY, 10, 'middle'))
    body.append(text(XB(-1), bottom + 15, '−1', GREY, 10, 'middle'))
    for i, name in enumerate(GN_X):
        y = top + i * step
        colour = PINK if name == '210Po' else BLUE
        d = LOG_DIFF[name]
        xa, xb = sorted((XB(0), XB(d)))
        body.append(rect(xa, y - 4.5, max(xb, xa + 1.2), y + 4.5, colour, 0.9))
        body.append(text(bx0 + 8, y + 3.5, nuclide_label(name), PINK if name == '210Po' else WHITE, 10))
        body.append(text(XB(0) + 5, y + 3.5, num(d, 2, lang), colour, 9.5))
    body.append(text((bx0 + bx1) / 2, by0 + 32, t['band'], GREY, 9.5, 'middle'))
    return body


# ---------------------------------------------------------------- figure 2
TXT2 = {
    'en': dict(title='Planck’s curve at two temperatures (per unit wavelength)',
               shift='the same curve, moved by log_{10}(5772 / 2.7255) = 3.326 decades',
               sun='the Sun, 5772 K', sun2='surface: 62.9 MW / m^{2}', cmb='cosmic background, 2.7255 K',
               cmb2='410.7 photons per cm^{3}', visible='grey band: visible light',
               xlab='wavelength (logarithmic scale)',
               peak_sun='502 nm', peak_cmb='1.063 mm',
               ticks=['100 nm', '1 μm', '10 μm', '100 μm', '1 mm', '1 cm']),
    'sr': dict(title='Планкова крива на две температуре (по јединици таласне дужине)',
               shift='иста крива, померена за log_{10}(5772 / 2,7255) = 3,326 декада',
               sun='Сунце, 5772 K', sun2='површина: 62,9 MW / m^{2}', cmb='позадинско зрачење, 2,7255 K',
               cmb2='410,7 фотона по cm^{3}', visible='сива трака: видљива светлост',
               xlab='таласна дужина (логаритамска скала)',
               peak_sun='502 nm', peak_cmb='1,063 mm',
               ticks=['100 nm', '1 μm', '10 μm', '100 μm', '1 mm', '1 cm']),
}


def fig_planck(lang):
    t = TXT2[lang]
    body = [text(W / 2, 26, t['title'], WHITE, 13, 'middle', True)]
    ax0, ax1, ay0, ay1 = 46, 496, 258, 100
    l0, l1 = -7.0, -2.0

    def X(l):
        return ax0 + (l - l0) / (l1 - l0) * (ax1 - ax0)

    def Y(v):
        return ay0 + v * (ay1 - ay0)

    fmax = planck_shape(WIEN_X)

    def curve(T):
        pts = []
        for i in range(0, 601):
            l = l0 + (l1 - l0) * i / 600
            x = H_PLANCK * C_LIGHT / (10 ** l * K_BOLTZ * T)
            v = planck_shape(x) / fmax if x < 700 else 0.0
            if v > 1e-3:                       # each curve is drawn only where it leaves the axis
                pts.append((X(l), Y(v)))
        return pts

    # the visible band, 380 to 750 nm
    body.append(rect(X(math.log10(380e-9)), ay1 - 6, X(math.log10(750e-9)), ay0, WHITE, 0.13))
    body.append(line((ax0 - 6, ay0), (ax1 + 10, ay0), GREY, 1))
    for i, lab in enumerate(t['ticks']):
        body.append(line((X(l0 + i), ay0), (X(l0 + i), ay0 + 4), GREY, 1))
        body.append(text(X(l0 + i), ay0 + 18, lab, GREY, 10, 'middle'))
    body.append(text((ax0 + ax1) / 2, ay0 + 38, t['xlab'], GREY, 10.5, 'middle'))
    peaks = {}
    for T, colour, key in ((T_SUN, GOLD, 'sun'), (T_CMB, BLUE, 'cmb')):
        body.append(poly(curve(T), colour, 2))
        lp = math.log10(WIEN_B / T)
        peaks[key] = X(lp)
        body.append(line((X(lp), Y(1.0)), (X(lp), ay0), colour, 1, '3 4', 0.8))
        body.append(dot((X(lp), Y(1.0)), 3, colour))
    body.append(text(peaks['sun'], Y(1.0) - 9, t['peak_sun'], GOLD, 11, 'middle', True))
    body.append(text(peaks['cmb'], Y(1.0) - 9, t['peak_cmb'], BLUE, 11, 'middle', True))
    # the arrow of the shift
    ya = 62
    body.append(line((peaks['sun'], ya), (peaks['cmb'], ya), WHITE, 1.2))
    for xe, s in ((peaks['sun'], 1), (peaks['cmb'], -1)):
        body.append(poly([(xe + 7 * s, ya - 4), (xe, ya), (xe + 7 * s, ya + 4)], WHITE, 1.2))
    body.append(text((peaks['sun'] + peaks['cmb']) / 2, ya - 8, t['shift'], WHITE, 10.5, 'middle'))
    # the names
    body.append(text(peaks['sun'] + 36, 126, t['sun'], GOLD, 11))
    body.append(text(peaks['sun'] + 36, 142, t['sun2'], GREY, 10))
    body.append(text(peaks['cmb'] - 34, 176, t['cmb'], BLUE, 11, 'end'))
    body.append(text(peaks['cmb'] - 34, 192, t['cmb2'], GREY, 10, 'end'))
    body.append(text(peaks['sun'] + 48, 222, t['visible'], GREY, 10))
    return body


def report():
    eV = E_CHARGE
    print('== 1 bouncer: scale peV', BOUNCER_ENERGY / eV * 1e12, 'length um', BOUNCER_LENGTH * 1e6,
          'Airy', AIRY_ZEROS, 'rule', [bohr_sommerfeld_bouncer(n) for n in (1, 2, 3)])
    print('== 2 Gamow (r0 = 1.2 fm)')
    for name, Zd, Ad, Q, t in ALPHA_EMITTERS:
        g = GAMOW[name]
        print(f'  {name:6s} Q={Q:.3f} R={g["R"] * 1e15:.3f} b={g["b"] * 1e15:.3f} x={g["x"]:.5f} '
              f'v/c={g["v"] / C_LIGHT:.5f} 2gamma={g["two_gamma"]:.4f} P={g["P"]:.3e} '
              f'attempts={g["attempts"]:.3e} half={g["half"]:.3e} s log calc {LOG_COMPUTED[name]:.2f} '
              f'meas {LOG_MEASURED[name]:.2f} diff {LOG_DIFF[name]:+.2f} Z/sqrtQ {GN_X[name]:.2f}')
    print('   Geiger-Nuttall fit: slope', GN_SLOPE, 'intercept', GN_INTERCEPT)
    print('== 5 Wien x', WIEN_X, 'b', WIEN_B, 'sigma', SIGMA_SB, 'n CMB cm^-3', photon_density(T_CMB) / 1e6)


if __name__ == '__main__':
    checks()
    if '--report' in sys.argv:
        report()
    for lang in ('en', 'sr'):
        write('qm_geiger_nuttall', lang, fig_geiger_nuttall(lang))
        write('qm_planck_sun_cmb', lang, fig_planck(lang))
    print('qm_examples_light: all checks passed; 4 figures written to', OUT)
