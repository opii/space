#!/usr/bin/env python3
"""Figures and numbers of lesson `qm_examples_atoms_many_body` (quantum mechanics by examples:
atoms, molecules and many bodies).

  qm_helium_staircase   the energies of helium and of the negative hydrogen ion in hartrees: no
                        repulsion, first order, one exponent, two exponents, the measured value,
                        against the threshold of the continuum (three panels: helium on its whole
                        scale, the same magnified, the ion H-)
  qm_bose_condensate    left: the condensed fraction 1 - (T/T_c)^(3/2) of the ideal Bose gas in a
                        box, with the point T_c/2 and the measured lambda point of helium on the
                        scale of the ideal critical temperature; right: the critical temperature
                        against the density for helium-4 and rubidium-87 (two parallel lines of
                        slope 2/3 on logarithmic axes), with the two examples of the lesson

The script recomputes and asserts every number of the lesson from the constants (CODATA 2022) and
the measured inputs listed below: the two-exponent energy in closed form, from the pair integrals
and by a direct quadrature of the six-dimensional integrals reduced to two radii; the minimum over
the exponents; the Zeeman and Stark numbers; width and lifetime; the molecule HCl and its isotope;
the phase of a spin on a cone with its exact error; the critical temperature of the ideal Bose
gas; the uniform Gross-Pitaevskii state; the Fermi sea of copper.

Usage: python3 figures/qm_examples_atoms.py <out_dir>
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


# ---------------------------------------------------------------- constants (SI, CODATA 2022)
PLANCK = 6.62607015e-34            # J s (exact)
HBAR = PLANCK / (2 * PI)
CHARGE = 1.602176634e-19           # C (exact)
LIGHT = 299792458.0                # m/s (exact)
BOLTZMANN = 1.380649e-23           # J/K (exact)
AVOGADRO = 6.02214076e23           # 1/mol (exact)
EMASS = 9.1093837139e-31           # kg
PMASS = 1.67262192595e-27          # kg
AMU = 1.66053906892e-27            # kg
BOHR = 5.29177210544e-11           # m
RYDBERG_INF = 10973731.568157      # 1/m
HARTREE = 27.211386246             # eV
MAGNETON = 5.7883817982e-5         # eV/T
GAMMA_N = 1.83247174e8             # 1/(s T), gyromagnetic ratio of the neutron (absolute value)
ZETA32 = 2.612375                  # zeta(3/2)
HC = PLANCK * LIGHT / CHARGE * 1e9  # eV nm

# ---------------------------------------------------------------- measured inputs (see the Sources of the lesson)
HE_ION_1, HE_ION_2 = 24.587389, 54.417766    # eV, the two ionization energies of helium (NIST ASD)
H_ION = 13.598435                            # eV, the ionization energy of hydrogen (NIST ASD)
H_AFFINITY = 0.754195                        # eV, the electron affinity of hydrogen
CHANDRA = (1.03925, 0.28309)                 # Chandrasekhar's two exponents for H-
A_2P = 6.2648e8                              # 1/s, Einstein coefficient of Lyman alpha (NIST ASD)
TAU_2P = 1.596e-9                            # s, lifetime of the 2p state, 1/A_2P rounded
FINE_2P_GHZ, LAMB_MHZ = 10.949, 1057.8       # from lesson spin_orbit_coupling
M_H, M_D, M_CL = 1.00782503, 2.01410178, 34.96885269   # u, atomic masses of 1H, 2H, 35Cl
HCL_WE, HCL_BE = 2990.946, 10.59341          # 1/cm, H35Cl (NIST Chemistry WebBook)
DCL_WE, DCL_BE = 2145.163, 5.448794          # 1/cm, D35Cl (NIST Chemistry WebBook)
HE_MASS, HE_DENSITY, HE_LAMBDA = 4.002602, 145.0, 2.1768   # u, kg/m^3, K
RB_MASS = 86.909181                          # u, rubidium-87
GAS_DENSITY = 1e20                           # 1/m^3, our choice
RB_SCATTERING = 100 * BOHR                   # m, the scattering length taken in the lesson
CU_DENSITY, CU_MOLAR = 8.96e6, 63.546        # g/m^3, g/mol


# ---------------------------------------------------------------- two electrons
def two_exp(a, b, z):
    """Energy (hartree) of exp(-a r1 - b r2) + exp(-b r1 - a r2): (h + S x)/(1 + S)."""
    s = a + b
    direct = (a * a + b * b) / 2 - z * s + a * b * (a * a + 3 * a * b + b * b) / s ** 3
    cross = a * b - z * s + 5 / 16 * s
    overlap = 64 * a ** 3 * b ** 3 / s ** 6
    return (direct + overlap * cross) / (1 + overlap)


def kinetic2(a, b):
    """The kinetic part of two_exp alone (for the virial check)."""
    s = a + b
    overlap = 64 * a ** 3 * b ** 3 / s ** 6
    return ((a * a + b * b) / 2 + overlap * a * b) / (1 + overlap)


def pair_integrals(a, b, z):
    """The same energy from the four pair integrals (overlap, kinetic, attraction, repulsion)."""
    ovl = lambda p, q: 8 * PI / (p + q) ** 3
    kin = lambda p, q: p * q / 2 * ovl(p, q)
    att = lambda p, q: 4 * PI / (p + q) ** 2
    rep = lambda p, q: PI ** 2 * (p * p + 3 * p * q + q * q) / (p * p * q * q * (p + q) ** 3)
    k = (a + b) / 2
    norm = 2 * (ovl(a, a) * ovl(b, b) + ovl(a, b) ** 2)
    t = 2 * (kin(a, a) * ovl(b, b) + ovl(a, a) * kin(b, b) + 2 * kin(a, b) * ovl(a, b))
    vn = -2 * z * (att(a, a) * ovl(b, b) + ovl(a, a) * att(b, b) + 2 * att(a, b) * ovl(a, b))
    vee = 2 * (rep(a, b) + rep(k, k))
    return (t + vn + vee) / norm


def simpson_weights(n):
    return [1 if i in (0, n) else (4 if i % 2 else 2) for i in range(n + 1)]


def quadrature(a, b, z, smax, n1=360, n2=180):
    """The Rayleigh quotient by direct quadrature. After the angles are integrated (Newton's theorem
    turns 1/r12 into 1/max(r1, r2)) four integrals over two radii remain; every integrand is
    symmetric, so we integrate over r2 < r1 and double. Substitution r = s^2, Simpson's rule."""
    w1, w2 = simpson_weights(n1), simpson_weights(n2)
    h1 = smax / n1
    tot = [0.0, 0.0, 0.0, 0.0]
    for i in range(1, n1 + 1):
        s1 = i * h1
        r1 = s1 * s1
        h2 = s1 / n2
        ea1, eb1 = math.exp(-a * r1), math.exp(-b * r1)
        inner = [0.0, 0.0, 0.0, 0.0]
        for j in range(n2 + 1):
            s2 = j * h2
            r2 = s2 * s2
            ea2, eb2 = math.exp(-a * r2), math.exp(-b * r2)
            u, v = ea1 * eb2, eb1 * ea2
            psi = u + v
            d1, d2 = -a * u - b * v, -b * u - a * v
            jac = 2 * s2 * r2 * r2 * w2[j]                      # dr2 r2^2
            inner[0] += psi * psi * jac
            inner[1] += 0.5 * (d1 * d1 + d2 * d2) * jac
            if j:
                inner[2] += psi * psi * (1 / r1 + 1 / r2) * jac
            inner[3] += psi * psi / r1 * jac
        jac1 = 2 * s1 * r1 * r1 * w1[i] * h1 / 3
        for k in range(4):
            tot[k] += inner[k] * h2 / 3 * jac1
    norm, t, att, rep = tot
    return (t - z * att + rep) / norm


def moment_quadrature(k, c, rmax=60.0, n=20000):
    """int_0^inf r^k exp(-c r) dr by Simpson's rule (to check k!/c^(k+1))."""
    h = rmax / n
    w = simpson_weights(n)
    return sum(w[i] * (i * h) ** k * math.exp(-c * i * h) for i in range(n + 1)) * h / 3


def repulsion_quadrature(p, q, rmax=40.0, n=8000):
    """The repulsion of the clouds exp(-2pr), exp(-2qr): the potential of the second cloud, by
    Newton's theorem, integrated against the first."""
    h = rmax / n
    w = simpson_weights(n)
    tot = 0.0
    for i in range(1, n + 1):
        r = i * h
        phi = PI / (q ** 3 * r) * (1 - (1 + q * r) * math.exp(-2 * q * r))
        tot += w[i] * math.exp(-2 * p * r) * phi * 4 * PI * r * r
    return tot * h / 3


def minimize(z, a, b):
    """Pattern search for the minimum of two_exp over the two exponents."""
    step, best = 0.1, two_exp(a, b, z)
    while step > 1e-12:
        moved = False
        for da, db in ((step, 0), (-step, 0), (0, step), (0, -step), (step, step), (-step, -step),
                       (step, -step), (-step, step)):
            val = two_exp(a + da, b + db, z)
            if val < best - 1e-17:
                best, a, b, moved = val, a + da, b + db, True
        if not moved:
            step /= 2
    return best, a, b


HE_MEASURED = (HE_ION_1 + HE_ION_2) / HARTREE                  # hartree, positive
HE_OPT = minimize(2, 2.2, 1.2)
HM_OPT = minimize(1, 1.0, 0.3)
HE_TWO = two_exp(2.183, 1.189, 2)
HM_TWO = two_exp(CHANDRA[0], CHANDRA[1], 1)
HE_LEVELS = [('none', -4.0), ('first', -2.75), ('one', -(27 / 16) ** 2), ('two', HE_TWO),
             ('measured', -HE_MEASURED)]
HM_LEVELS = [('one', -(11 / 16) ** 2), ('two', HM_TWO), ('measured', -0.5 - H_AFFINITY / HARTREE)]


# ---------------------------------------------------------------- many bodies
def bose_tc(mass, density):
    return 2 * PI * HBAR ** 2 / (mass * BOLTZMANN) * (density / ZETA32) ** (2 / 3)


def fraction(t):
    """The condensed fraction of the ideal gas in a box at T = t T_c."""
    return 1 - t ** 1.5 if t < 1 else 0.0


HE_N = HE_DENSITY / (HE_MASS * AMU)
HE_TC = bose_tc(HE_MASS * AMU, HE_N)
RB_TC = bose_tc(RB_MASS * AMU, GAS_DENSITY)


def r(x, digits):
    return f'{x:.{digits}f}'


def sig(x, digits):
    return f'{x:.{digits}e}'


def checks():
    # ---- section 1: units
    assert r(HARTREE, 4) == '27.2114' and r(BOHR * 1e10, 6) == '0.529177'
    assert sig(MAGNETON, 5) == '5.78838e-05' and r(HC, 2) == '1239.84'
    assert sig(HBAR / CHARGE, 5) == '6.58212e-16' and sig(BOLTZMANN / CHARGE, 5) == '8.61733e-05'
    field0 = HARTREE / BOHR                                     # V/m, atomic unit of field
    assert sig(field0, 5) == '5.14221e+11'
    assert sig(EMASS / AMU, 5) == '5.48580e-04' and r(HC * 1e-7 * 1e3, 6) == '0.123984'   # meV per 1/cm
    # the hartree and the Bohr radius from the other constants
    alpha = 7.2973525643e-3
    assert abs(HBAR / (EMASS * LIGHT * alpha) / BOHR - 1) < 1e-9
    assert abs(alpha ** 2 * EMASS * LIGHT ** 2 / CHARGE / HARTREE - 1) < 1e-9
    assert abs(CHARGE * HBAR / (2 * EMASS) / CHARGE / MAGNETON - 1) < 1e-9

    # ---- section 2: the pair integrals, the closed form, the quadrature
    for k, c in ((1, 2.0), (2, 2.0), (4, 1.0), (5, 1.0), (5, 2.0)):
        assert abs(moment_quadrature(k, c) / (math.factorial(k) / c ** (k + 1)) - 1) < 1e-9
    for p, q in ((1.0, 1.0), (2.183, 1.189), (1.03925, 0.28309)):
        closed = PI ** 2 * (p * p + 3 * p * q + q * q) / (p * p * q * q * (p + q) ** 3)
        assert abs(repulsion_quadrature(p, q, rmax=25 / min(p, q), n=20000) / closed - 1) < 1e-8
    assert abs(PI ** 2 * 5 / 8 / (PI ** 2) - 0.625) < 1e-15                   # J(1,1)/norm = 5/8
    for a, b, z in ((2.183, 1.189, 2), (1.03925, 0.28309, 1), (1.7, 0.9, 2), (1.3, 1.3, 1)):
        assert abs(two_exp(a, b, z) - pair_integrals(a, b, z)) < 1e-12
        assert abs(two_exp(a, b, z) - two_exp(b, a, z)) < 1e-14
    for zeta, z in ((1.6875, 2), (0.6875, 1), (1.2, 2)):
        assert abs(two_exp(zeta, zeta, z) - (zeta ** 2 - 2 * z * zeta + 5 / 8 * zeta)) < 1e-13
    assert abs(quadrature(2.183, 1.189, 2, smax=4.2) - two_exp(2.183, 1.189, 2)) < 2e-6
    assert abs(quadrature(CHANDRA[0], CHANDRA[1], 1, smax=8.5) - HM_TWO) < 2e-6
    assert abs(quadrature(1.7, 0.9, 2, smax=4.6) - two_exp(1.7, 0.9, 2)) < 2e-6
    # helium in four steps
    assert r(-4 * HARTREE, 2) == '-108.85' and r(-2.75 * HARTREE, 2) == '-74.83'
    assert r(-(27 / 16) ** 2, 5) == '-2.84766' and r(-(27 / 16) ** 2 * HARTREE, 2) == '-77.49'
    assert abs(2 - 5 / 16 - 27 / 16) < 1e-15 and abs(-4 + 5 / 4 + 2.75) < 1e-15
    e, a, b = HE_OPT
    assert r(a, 3) == '2.183' and r(b, 3) == '1.189' and r(e, 5) == '-2.87566'
    assert r(HE_TWO, 5) == '-2.87566' and r(HE_TWO * HARTREE, 2) == '-78.25'
    assert abs(kinetic2(a, b) + e) < 1e-6                                     # the virial theorem
    assert r(kinetic2(a, b), 4) == '2.8757'
    assert r(HE_ION_1 + HE_ION_2, 6) == '79.005155' and r(HE_MEASURED, 5) == '2.90339'
    assert r(HE_ION_1 + HE_ION_2, 4) == '79.0052'
    bind = HE_ION_1 / HARTREE                                                 # the measured binding of the second electron
    assert r(bind, 4) == '0.9036' and r(HE_ION_1, 4) == '24.5874'
    assert r(2 * HARTREE, 4) == '54.4228' and r(HE_ION_2, 4) == '54.4178'     # the model ion and the real one
    assert r(0.75 / bind * 100, 1) == '83.0' and r(((27 / 16) ** 2 - 2) / bind * 100, 1) == '93.8'
    assert r((-HE_TWO - 2) / bind * 100, 1) == '96.9'
    assert -4 < -HE_MEASURED < HE_TWO < -(27 / 16) ** 2 < -2.75 < -2
    assert abs((27 / 16) ** 2 - 2.84765625) < 1e-15                           # kinetic energy = -E
    # the negative hydrogen ion
    assert r(-(11 / 16) ** 2, 5) == '-0.47266' and -(11 / 16) ** 2 > -0.5
    assert r(HM_TWO, 5) == '-0.51330' and HM_TWO < -0.5
    e, a, b = HM_OPT
    assert r(e, 5) == '-0.51330' and r(a, 3) == '1.039' and r(b, 3) == '0.283'
    assert abs(e - HM_TWO) < 1e-8 and abs(kinetic2(a, b) + e) < 1e-6
    binding = (-HM_TWO - 0.5) * HARTREE
    assert r(-HM_TWO - 0.5, 4) == '0.0133' and r(binding, 3) == '0.362'
    assert r(H_AFFINITY / HARTREE, 5) == '0.02772' and r(binding / H_AFFINITY * 100, 0) == '48'
    assert r(-0.5 - H_AFFINITY / HARTREE, 4) == '-0.5277'
    assert r(HC / H_AFFINITY, 0) == '1644' and r(HC / H_AFFINITY / 1000, 2) == '1.64'
    assert r(1.5 / CHANDRA[0], 2) == '1.44' and r(1.5 / CHANDRA[1], 2) == '5.30'

    # ---- section 3: Zeeman
    assert r(MAGNETON * CHARGE / PLANCK / 1e9, 4) == '13.9962'
    assert r(MAGNETON * CHARGE / BOLTZMANN, 5) == '0.67171'
    assert r(HC / 500, 5) == '2.47968'
    dlam = 500 ** 2 * MAGNETON / HC
    assert r(dlam, 6) == '0.011672' and r(0.3 * dlam, 4) == '0.0035'
    assert abs((500 - HC / (HC / 500 + MAGNETON)) - 500 ** 2 * MAGNETON / (HC + 500 * MAGNETON)) < 1e-12
    assert r(500 - HC / (HC / 500 + MAGNETON), 5) == '0.01167'
    assert abs(LIGHT * dlam * 1e-9 / (500e-9) ** 2 / 1e9 - 13.9962) < 1e-3     # the same in GHz
    assert sig(500 / (0.3 * dlam), 2) == '1.43e+05'
    bcrit = 2 * HBAR / (CHARGE * BOHR ** 2)
    dia = CHARGE * BOHR ** 2 / (4 * EMASS)                                     # eV/T^2
    assert sig(bcrit, 2) == '4.70e+05' and abs(MAGNETON / dia / bcrit - 1) < 1e-9
    assert sig(dia, 2) == '1.23e-10' and sig(10 / bcrit, 1) == '2.1e-05'
    assert abs(math.sqrt(HBAR / (CHARGE * bcrit)) / BOHR - 1 / math.sqrt(2)) < 1e-12
    # ---- section 3: Stark
    radial = (2 * math.factorial(4) - math.factorial(5)) / 24
    assert radial == -3
    assert abs(0.5 * (2 - 6 + 24 / 4) - 1) < 1e-15 and abs(24 / 24 - 1) < 1e-15   # norms of R20, R21
    shift = 3 * BOHR * 1e7                                                     # eV
    assert r(shift * 1e3, 4) == '1.5875' and r(shift * CHARGE / PLANCK / 1e9, 0) == '384'
    assert sig(1e7 / field0, 4) == '1.9447e-05'
    assert r(shift / 45.28e-6, 0) == '35' and r(HARTREE / 2 * (1 / 4 - 1 / 9), 2) == '1.89'
    ground = -(9 / 4) * (1e7 / field0) ** 2 * HARTREE
    assert sig(ground, 3) == '-2.315e-08'
    assert abs((3 + 0.5 * 7.5) / 3 - 9 / 4) < 1e-15
    assert r(4.5 * (BOHR * 1e10) ** 3, 3) == '0.667'
    # the first-order function g = (r + r^2/2) e^{-r}: -(g'' + 2g'/r - 2g/r^2)/2 - g/r + g/2 = r e^{-r}
    for x in (0.3, 1.0, 2.7):
        ex = math.exp(-x)
        g, g1, g2 = (x + x * x / 2) * ex, (1 - x * x / 2) * ex, (-1 - x + x * x / 2) * ex
        assert abs(-(g2 + 2 * g1 / x - 2 * g / x ** 2) / 2 - g / x + g / 2 - x * ex) < 1e-14
    # the 4 x 4 matrix of the level n = 2
    wmat = [[0, -3, 0, 0], [-3, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
    for lam, vec in ((3, [1, -1, 0, 0]), (-3, [1, 1, 0, 0]), (0, [0, 0, 1, 0]), (0, [0, 0, 0, 1])):
        assert [sum(wmat[i][j] * vec[j] for j in range(4)) for i in range(4)] == [lam * c for c in vec]
    # ---- section 3: width and lifetime
    assert r(1e9 / A_2P, 3) == '1.596' and sig(HBAR / CHARGE * A_2P, 3) == '4.124e-07'
    assert r(A_2P / (2 * PI) / 1e6, 1) == '99.7'
    gamma = HBAR / CHARGE / TAU_2P
    assert sig(gamma, 3) == '4.124e-07' and r(1 / (2 * PI * TAU_2P) / 1e6, 2) == '99.72'
    lyman_alpha = 0.75 * HARTREE / 2 / (1 + EMASS / PMASS)
    assert r(lyman_alpha, 4) == '10.1987' and sig(gamma / lyman_alpha, 2) == '4.04e-08'
    width_mhz = 1 / (2 * PI * TAU_2P) / 1e6
    assert r(FINE_2P_GHZ * 1e3 / width_mhz, 0) == '110' and r(LAMB_MHZ / width_mhz, 1) == '10.6'
    assert r(HC / H_ION, 3) == '91.175' and r(1e9 / (RYDBERG_INF / (1 + EMASS / PMASS)), 3) == '91.176'

    # ---- section 4: HCl
    mu = M_H * M_CL / (M_H + M_CL)
    mu_d = M_D * M_CL / (M_D + M_CL)
    assert r(mu, 5) == '0.97959' and r(mu_d, 5) == '1.90441'
    bond = math.sqrt(HBAR / (4 * PI * LIGHT * HCL_BE * 100 * mu * AMU))
    assert r(bond * 1e10, 5) == '1.27455' and r(bond / BOHR, 4) == '2.4086'
    kappa = EMASS / (mu * AMU)
    eps = kappa ** 0.25
    assert sig(kappa, 4) == '5.6001e-04' and r(eps, 5) == '0.15383' and r(eps ** 2, 5) == '0.02366'
    vib = HC * 1e-7 * HCL_WE                                                   # eV
    rot = 2 * HC * 1e-7 * HCL_BE                                               # eV
    assert r(vib, 5) == '0.37083' and r(rot * 1e3, 3) == '2.627' and r(vib / rot, 0) == '141'
    omega = 2 * PI * LIGHT * HCL_WE * 100
    spring = mu * AMU * omega ** 2
    spring_au = spring / (HARTREE * CHARGE / BOHR ** 2)
    assert r(spring, 0) == '516' and r(spring_au, 4) == '0.3316'
    assert abs(eps ** 2 * math.sqrt(spring_au) * HARTREE - vib) < 1e-9
    assert abs(eps ** 4 / (bond / BOHR) ** 2 * HARTREE - rot) < 1e-9
    assert r(eps ** 2 * HARTREE, 3) == '0.644' and r(eps ** 4 * HARTREE * 1e3, 1) == '15.2'
    assert r(math.sqrt(spring_au), 3) == '0.576' and r((BOHR / bond) ** 2, 3) == '0.172'
    assert r(1e4 / HCL_WE, 2) == '3.34' and r(10 / (2 * HCL_BE), 3) == '0.472'  # micron, mm
    assert r(mu / mu_d, 5) == '0.51438' and r(HCL_BE * mu / mu_d, 4) == '5.4490'
    assert r(HCL_WE * math.sqrt(mu / mu_d), 1) == '2145.1'
    assert abs(HCL_BE * mu / mu_d / DCL_BE - 1) < 1e-4 and abs(HCL_WE * math.sqrt(mu / mu_d) / DCL_WE - 1) < 1e-4
    assert r(DCL_BE, 4) == '5.4488' and r(DCL_WE, 1) == '2145.2'
    # ---- section 4: the spin on a cone
    assert abs(-PI * (1 - math.cos(PI / 3)) + PI / 2) < 1e-15 and abs(-PI * (1 - math.cos(PI / 2)) + PI) < 1e-15
    larmor = GAMMA_N * 1e-3                                                    # rad/s in 1 mT
    lap = 1e-3                                                                 # s
    x = 2 * PI / lap / larmor
    assert sig(larmor, 5) == '1.83247e+05' and r(larmor / (2 * PI) / 1e3, 2) == '29.16'
    assert r(x, 4) == '0.0343' and r(x * math.sin(PI / 3), 4) == '0.0297'
    assert r(larmor * lap / 2, 2) == '91.62' and abs(PI / x - larmor * lap / 2) < 1e-9
    c = math.cos(PI / 3)
    root = math.sqrt(1 - 2 * x * c + x * x)
    delta = PI / x * (root - (1 - x * c))
    bound = PI * x * (1 - c * c) / (2 * (1 - x * c))
    assert 0 <= delta <= bound and r(delta, 4) == '0.0411' and r(bound, 4) == '0.0411'
    assert r(delta / (PI / 2) * 100, 1) == '2.6'
    for cc in (-0.9, 0.0, 0.5, 1.0):
        for xx in (0.01, 0.2, 0.9):
            rt = math.sqrt(1 - 2 * xx * cc + xx * xx)
            assert 1 - xx * cc <= rt + 1e-15 and rt <= 1 - xx * cc + xx * xx * (1 - cc * cc) / (2 * (1 - xx * cc)) + 1e-15
    # the state that returns to itself, integrated numerically: H = (1/2)(n(t).sigma), omega_L = 1
    def lap_phase(xx, theta, steps=4000):
        """Propagate the eigenstate of the rotating-frame Hamiltonian through one lap of the field
        (fourth-order Runge-Kutta) and return its phase."""
        ct, st = math.cos(theta), math.sin(theta)
        hx, hz = st, ct - xx
        norm = math.hypot(hx, hz)
        ang = math.atan2(hx, hz)
        psi = [complex(math.cos(ang / 2)), complex(math.sin(ang / 2))]
        period = 2 * PI / xx
        dt = period / steps

        def rhs(t, v):
            cph, sph = math.cos(xx * t), math.sin(xx * t)
            a = 0.5 * (ct * v[0] + st * complex(cph, -sph) * v[1])
            b = 0.5 * (st * complex(cph, sph) * v[0] - ct * v[1])
            return [-1j * a, -1j * b]

        v, t = psi, 0.0
        for _ in range(steps):
            k1 = rhs(t, v)
            k2 = rhs(t + dt / 2, [v[i] + dt / 2 * k1[i] for i in range(2)])
            k3 = rhs(t + dt / 2, [v[i] + dt / 2 * k2[i] for i in range(2)])
            k4 = rhs(t + dt, [v[i] + dt * k3[i] for i in range(2)])
            v = [v[i] + dt / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(2)]
            t += dt
        overlap = psi[0].conjugate() * v[0] + psi[1].conjugate() * v[1]
        return overlap, PI - PI / xx * norm

    for xx, theta in ((0.05, PI / 3), (0.1, PI / 2), (0.2, 1.0)):
        overlap, phase = lap_phase(xx, theta)
        assert abs(abs(overlap) - 1) < 1e-8                                    # it does return
        diff = (math.atan2(overlap.imag, overlap.real) - phase) % (2 * PI)
        assert min(diff, 2 * PI - diff) < 1e-6

    # ---- section 5: Bose-Einstein condensation
    assert sig(HE_N, 4) == '2.1816e+28' and r(HE_TC, 3) == '3.134' and r(HE_TC / HE_LAMBDA, 2) == '1.44'
    assert r(HE_LAMBDA / HE_TC, 3) == '0.694'
    assert r(RB_TC * 1e9, 1) == '398.3'
    ratio = HE_TC / RB_TC
    assert sig(ratio, 2) == '7.87e+06' and abs(ratio / ((HE_N / GAS_DENSITY) ** (2 / 3) * RB_MASS / HE_MASS) - 1) < 1e-12
    assert sig((HE_N / GAS_DENSITY) ** (2 / 3), 3) == '3.624e+05' and r(RB_MASS / HE_MASS, 2) == '21.71'
    lam = (ZETA32 / GAS_DENSITY) ** (1 / 3)
    assert r(lam * 1e6, 4) == '0.2967' and r(GAS_DENSITY ** (-1 / 3) * 1e6, 4) == '0.2154'
    assert r(ZETA32 ** (1 / 3), 3) == '1.377'
    thermal = math.sqrt(2 * PI * HBAR ** 2 / (RB_MASS * AMU * BOLTZMANN * RB_TC))
    assert abs(thermal / lam - 1) < 1e-12                                      # n lambda^3 = zeta(3/2)
    assert r(fraction(0.5), 4) == '0.6464' and fraction(1.0) == 0 and fraction(0) == 1
    zeta_sum = sum(k ** -1.5 for k in range(1, 200001)) + 2 / math.sqrt(200000.5)
    assert abs(zeta_sum - ZETA32) < 2e-6                                       # the input zeta(3/2)
    # ---- section 5: Gross-Pitaevskii
    mass = RB_MASS * AMU
    coupling = 4 * PI * HBAR ** 2 * RB_SCATTERING / mass
    mu_gp = coupling * GAS_DENSITY
    xi = 1 / math.sqrt(8 * PI * GAS_DENSITY * RB_SCATTERING)
    sound = math.sqrt(mu_gp / mass)
    assert r(RB_SCATTERING * 1e9, 3) == '5.292' and r(mu_gp / BOLTZMANN * 1e9, 2) == '37.12'
    assert r(mu_gp / PLANCK, 0) == '773'
    assert r(xi * 1e6, 4) == '0.2742' and r(sound * 1e3, 3) == '1.884'
    assert sig(GAS_DENSITY * RB_SCATTERING ** 3, 2) == '1.48e-05'
    assert abs(HBAR ** 2 / (2 * mass * xi ** 2) / mu_gp - 1) < 1e-12
    assert abs(mass * sound * xi / HBAR - 1 / math.sqrt(2)) < 1e-12
    assert r(mu_gp / (BOLTZMANN * RB_TC), 4) == '0.0932'
    assert abs(mu_gp / (BOLTZMANN * RB_TC)
               - 2 * RB_SCATTERING * GAS_DENSITY ** (1 / 3) * ZETA32 ** (2 / 3)) < 1e-12
    assert r(xi / RB_SCATTERING, 0) == '52'

    # ---- section 6: copper
    n_cu = CU_DENSITY / CU_MOLAR * AVOGADRO
    k_f = (3 * PI ** 2 * n_cu) ** (1 / 3)
    e_f = HBAR ** 2 * k_f ** 2 / (2 * EMASS)
    assert sig(n_cu, 3) == '8.491e+28' and sig(k_f, 3) == '1.360e+10'
    assert abs(PLANCK ** 2 / (8 * EMASS) * (3 * n_cu / PI) ** (2 / 3) / e_f - 1) < 1e-12
    assert r(e_f / CHARGE, 3) == '7.045' and round(e_f / BOLTZMANN, -1) == 81750
    v_f = HBAR * k_f / EMASS
    assert sig(v_f, 3) == '1.574e+06' and r(LIGHT / v_f, 0) == '190'
    assert r(300 / (e_f / BOLTZMANN) * 100, 2) == '0.37' and r(0.6 * e_f / CHARGE, 2) == '4.23'
    assert abs(2 * (4 * PI / 3 * k_f ** 3) / (2 * PI) ** 3 / n_cu - 1) < 1e-12

    # ---- the exercises
    assert r(-(3 - 5 / 16) ** 2, 4) == '-7.2227' and r(-(3 - 5 / 16) ** 2 * HARTREE, 1) == '-196.5'
    assert r(-4.5, 1) == '-4.5' and (3 - 5 / 16) ** 2 > 4.5                    # Li+: below the threshold
    assert r(2 * MAGNETON * CHARGE / PLANCK / 1e9, 1) == '28.0'                # GHz at 2 T
    assert r(3 * BOHR * 1e6 * CHARGE / PLANCK / 1e9, 1) == '38.4'              # GHz at 10^6 V/m
    assert r(HBAR / CHARGE / 1e-8 * 1e9, 1) == '65.8' and r(1 / (2 * PI * 1e-8) / 1e6, 1) == '15.9'
    assert r(-PI * (1 - math.cos(math.radians(30))), 3) == '-0.421'
    assert r(2 * PI * (1 - math.cos(math.radians(30))), 3) == '0.842'
    assert r(RB_TC * 1e9 * 8 ** (2 / 3), 0) == '1593' and abs(8 ** (2 / 3) - 4) < 1e-12
    assert r(fraction(0.8), 3) == '0.284'
    n_na = 2.65e28                                                            # sodium, used in an exercise
    e_na = PLANCK ** 2 / (8 * EMASS) * (3 * n_na / PI) ** (2 / 3) / CHARGE
    assert r(e_na, 2) == '3.24' and r((n_na / n_cu) ** (2 / 3), 3) == '0.460'
    assert r(e_f / CHARGE * (n_na / n_cu) ** (2 / 3), 2) == '3.24'


# ---------------------------------------------------------------- figure 1
TXT1 = {
    'en': dict(title='Variational staircases: helium and the ion H^{−}', he='helium', zoom='helium, magnified',
               hm='the ion H^{−}', none='no repulsion', first='first order', one='one exponent',
               two='two exponents', measured='measured', threshold='threshold', cont='continuum',
               foot='energies in hartrees; dashed gold: the threshold of the continuum (HVZ)'),
    'sr': dict(title='Варијационе степенице: хелијум и јон H^{−}', he='хелијум', zoom='хелијум, увећано',
               hm='јон H^{−}', none='без одбијања', first='први ред', one='један експонент',
               two='два експонента', measured='измерено', threshold='праг', cont='континуум',
               foot='енергије у хартријима; златно испрекидано: праг континуума (HVZ)'),
}
LEVEL_COLOR = dict(none=GREY, first=BLUE, one=PURPLE, two=PINK, measured=WHITE)
YTOP, YBOT = 78.0, 268.0


def scale(lo, hi):
    return lambda e: YBOT - (e - lo) / (hi - lo) * (YBOT - YTOP)


def fig_staircase(lang):
    t = TXT1[lang]
    b = [text(270, 26, t['title'], WHITE, 14, 'middle', True)]
    # panel A: helium on its whole scale
    xa0, xa1 = 22.0, 136.0
    ya = scale(-4.2, -1.75)
    b.append(frame(xa0 - 8, YTOP - 30, xa1 + 4, YBOT + 10))
    b.append(text((xa0 + xa1) / 2 - 2, YTOP - 14, t['he'], WHITE, 11, 'middle'))
    b.append(rect(xa0, YTOP, xa1 - 4, ya(-2.0), GOLD, 0.10))
    b.append(text(xa1 - 8, ya(-2.0) - 6, t['cont'], GOLD, 9, 'end'))
    b.append(line((xa0, ya(-2.0)), (xa1 - 4, ya(-2.0)), GOLD, 1.4, dash='5 4'))
    b.append(text(xa0 + 4, ya(-2.0) + 13, '−2 ' + t['threshold'], GOLD, 10))
    for key, e in HE_LEVELS:
        b.append(line((xa0 + 4, ya(e)), (xa0 + 44, ya(e)), LEVEL_COLOR[key], 1.6 if key != 'none' else 2.0))
    b.append(text(xa0 + 4, ya(-4.0) - 7, '−4 ' + t['none'], GREY, 10))
    # panel B: the same magnified
    xb0, xb1 = 166.0, 338.0
    lo_b, hi_b = -2.93, -2.72
    yb = scale(lo_b, hi_b)
    b.append(frame(xb0 - 8, YTOP - 30, xb1 + 4, YBOT + 10))
    b.append(text((xb0 + xb1) / 2 - 2, YTOP - 14, t['zoom'], WHITE, 11, 'middle'))
    b.append(line((xa0 + 46, ya(-2.72)), (xb0 - 8, YTOP), GREY, 0.7, dash='2 3', opacity=0.8))
    b.append(line((xa0 + 46, ya(-2.93)), (xb0 - 8, YBOT), GREY, 0.7, dash='2 3', opacity=0.8))
    for key, e in HE_LEVELS[1:]:
        b.append(line((xb0, yb(e)), (xb0 + 40, yb(e)), LEVEL_COLOR[key], 2.0))
        b.append(text(xb0 + 47, yb(e) + 4, num(e, 4, lang) + '  ' + t[key], LEVEL_COLOR[key], 10))
    # panel C: the negative hydrogen ion
    xc0, xc1 = 368.0, 522.0
    lo_c, hi_c = -0.535, -0.462
    yc = scale(lo_c, hi_c)
    b.append(frame(xc0 - 8, YTOP - 30, xc1 + 4, YBOT + 10))
    b.append(text((xc0 + xc1) / 2 - 2, YTOP - 14, t['hm'], WHITE, 11, 'middle'))
    b.append(rect(xc0, YTOP, xc1 - 4, yc(-0.5), GOLD, 0.10))
    b.append(line((xc0, yc(-0.5)), (xc1 - 4, yc(-0.5)), GOLD, 1.4, dash='5 4'))
    b.append(text(xc0 + 33, yc(-0.5) + 13, num(-0.5, 4, lang) + '  ' + t['threshold'], GOLD, 10))
    b.append(text(xc1 - 8, YTOP + 13, t['cont'], GOLD, 9, 'end'))
    for key, e in HM_LEVELS:
        b.append(line((xc0, yc(e)), (xc0 + 28, yc(e)), LEVEL_COLOR[key], 2.0))
        b.append(text(xc0 + 33, yc(e) + 4, num(e, 4, lang) + '  ' + t[key], LEVEL_COLOR[key], 10))
    b.append(text(270, 302, t['foot'], GREY, 10.5, 'middle'))
    return b


# ---------------------------------------------------------------- figure 2
TXT2 = {
    'en': dict(title='Bose–Einstein condensation of the ideal gas', frac='condensed fraction n_{0}/n',
               half='T_{{c}}/2:  {v}', helium='He-4:  {v} T_{{c}}', xlab='T / T_{c}',
               right='T_{c} against the density', nlab='density n (m^{−3})', he='He-4', rb='Rb-87',
               hept='{v} K', rbpt='{v} nK', meas='measured {v} K',
               foot='pink: the measured λ point of helium, {a} K, on the scale of the ideal {b} K'),
    'sr': dict(title='Бозе–Ајнштајнова кондензација идеалног гаса', frac='кондензовани удео n_{0}/n',
               half='T_{{c}}/2:  {v}', helium='He-4:  {v} T_{{c}}', xlab='T / T_{c}',
               right='T_{c} према густини', nlab='густина n (m^{−3})', he='He-4', rb='Rb-87',
               hept='{v} K', rbpt='{v} nK', meas='измерено {v} K',
               foot='ружичасто: измерена λ-тачка хелијума, {a} K, на скали идеалних {b} K'),
}


def fig_condensate(lang):
    t = TXT2[lang]
    b = [text(270, 26, t['title'], WHITE, 14, 'middle', True)]
    # left panel: the fraction against T/T_c
    x0, x1, y0, y1 = 52.0, 256.0, 84.0, 244.0
    X = lambda s: x0 + (x1 - x0) * s / 1.3
    Y = lambda u: y1 - (y1 - y0) * u
    b.append(frame(x0 - 34, y0 - 34, x1 + 12, y1 + 40))
    b.append(text((x0 + x1) / 2 - 10, y0 - 16, t['frac'], WHITE, 11, 'middle'))
    b.append(line((X(0), Y(0)), (X(1.3), Y(0)), GREY, 0.9))
    b.append(line((X(0), Y(0)), (X(0), Y(1.06)), GREY, 0.9))
    for s, lab in ((0, '0'), (0.5, num(0.5, 1, lang)), (1.0, '1')):
        b.append(line((X(s), Y(0)), (X(s), Y(0) + 4), GREY, 0.9))
        b.append(text(X(s), Y(0) + 16, lab, GREY, 10, 'middle'))
    for u, lab in ((0.5, num(0.5, 1, lang)), (1.0, '1')):
        b.append(line((X(0) - 4, Y(u)), (X(0), Y(u)), GREY, 0.9))
        b.append(text(X(0) - 7, Y(u) + 4, lab, GREY, 10, 'end'))
    b.append(text(X(1.3), Y(0) + 30, t['xlab'], WHITE, 10.5, 'end'))
    b.append(line((X(1), Y(0)), (X(1), Y(1.0)), GREY, 0.6, dash='2 4', opacity=0.7))
    pts = [(X(k / 200), Y(fraction(k / 200))) for k in range(0, 261)]
    b.append(poly(pts, BLUE, 2.2))
    lam = HE_LAMBDA / HE_TC
    b.append(line((X(lam), Y(0)), (X(lam), Y(fraction(lam))), PINK, 1.4, dash='4 3'))
    b.append(dot((X(lam), Y(fraction(lam))), 3.4, PINK))
    b.append(text(X(lam) - 9, Y(0.17), t['helium'].format(v=num(lam, 2, lang)), PINK, 10.5, 'end'))
    b.append(dot((X(0.5), Y(fraction(0.5))), 3.8, GOLD))
    b.append(text(X(0.5) + 9, Y(fraction(0.5)) - 5, t['half'].format(v=num(fraction(0.5), 3, lang)), GOLD, 10.5))
    # right panel: the critical temperature against the density, logarithmic axes
    u0, u1, v0, v1 = 330.0, 508.0, 84.0, 244.0
    lo_n, hi_n, lo_t, hi_t = 18.0, 30.0, -8.0, 2.5
    U = lambda ln: u0 + (u1 - u0) * (ln - lo_n) / (hi_n - lo_n)
    V = lambda lt: v1 - (v1 - v0) * (lt - lo_t) / (hi_t - lo_t)
    b.append(frame(u0 - 40, v0 - 34, u1 + 14, v1 + 40))
    b.append(text((u0 + u1) / 2 - 12, v0 - 16, t['right'], WHITE, 11, 'middle'))
    b.append(line((U(lo_n), V(lo_t)), (U(hi_n), V(lo_t)), GREY, 0.9))
    b.append(line((U(lo_n), V(lo_t)), (U(lo_n), V(hi_t)), GREY, 0.9))
    for ln in (18, 22, 26, 30):
        b.append(line((U(ln), V(lo_t)), (U(ln), V(lo_t) + 4), GREY, 0.9))
        b.append(text(U(ln), V(lo_t) + 16, '10^{%d}' % ln, GREY, 10, 'middle'))
    for lt, lab in ((-6, '1 μK'), (-3, '1 mK'), (0, '1 K')):
        b.append(line((U(lo_n) - 4, V(lt)), (U(lo_n), V(lt)), GREY, 0.9))
        b.append(line((U(lo_n), V(lt)), (U(hi_n), V(lt)), GREY, 0.4, dash='2 5', opacity=0.5))
        b.append(text(U(lo_n) - 7, V(lt) + 4, lab, GREY, 10, 'end'))
    b.append(text(U(hi_n), V(lo_t) + 30, t['nlab'], WHITE, 10.5, 'end'))
    for mass, color in ((HE_MASS, BLUE), (RB_MASS, PURPLE)):
        seg = [(U(ln), V(math.log10(bose_tc(mass * AMU, 10 ** ln)))) for ln in (lo_n, hi_n)]
        b.append(line(seg[0], seg[1], color, 1.8))
    p_he = (U(math.log10(HE_N)), V(math.log10(HE_TC)))
    p_la = (U(math.log10(HE_N)), V(math.log10(HE_LAMBDA)))
    p_rb = (U(math.log10(GAS_DENSITY)), V(math.log10(RB_TC)))
    b.append(dot(p_he, 3.8, GOLD))
    b.append(ring(p_la, 3.2, PINK, 1.4))
    b.append(dot(p_rb, 3.8, GOLD))
    b.append(text(p_he[0] - 8, p_he[1] - 8, t['hept'].format(v=num(HE_TC, 2, lang)), GOLD, 10.5, 'end'))
    b.append(text(u1 - 6, p_he[1] - 22, t['meas'].format(v=num(HE_LAMBDA, 2, lang)), PINK, 10.5, 'end'))
    b.append(text(p_rb[0] + 8, p_rb[1] + 14, t['rbpt'].format(v=num(RB_TC * 1e9, 0, lang)), GOLD, 10.5))
    b.append(text(U(21.2), V(math.log10(bose_tc(HE_MASS * AMU, 10 ** 21.2))) - 9, t['he'], BLUE, 10.5, 'end'))
    b.append(text(U(25.6), V(math.log10(bose_tc(RB_MASS * AMU, 10 ** 25.6))) + 16, t['rb'], PURPLE, 10.5))
    b.append(text(270, 304, t['foot'].format(a=num(HE_LAMBDA, 3, lang), b=num(HE_TC, 3, lang)), GREY, 10.5,
                  'middle'))
    return b


if __name__ == '__main__':
    checks()
    for lang in ('en', 'sr'):
        write('qm_helium_staircase', lang, fig_staircase(lang))
        write('qm_bose_condensate', lang, fig_condensate(lang))
    print('qm_examples_atoms: every number of the lesson checked; wrote qm_helium_staircase_{en,sr}.svg and '
          f'qm_bose_condensate_{{en,sr}}.svg to {OUT}')
