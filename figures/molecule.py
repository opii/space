#!/usr/bin/env python3
"""Figures and numbers of lesson `many_particle_born_oppenheimer` (many particles and Born-Oppenheimer: a molecule in numbers).

    python3 figures/molecule.py <out_dir>

Writes curves_{en,sr}.svg (the energy of the electron of the hydrogen molecular ion as a function of the
distance of the two protons: two orbitals, and the Ritz method in spheroidal coordinates, with the first
vibrational levels) and exchange_{en,sr}.svg (two particles in a box: the distribution of their separation
for distinguishable particles, for a symmetric and for an antisymmetric state).
Every number quoted on the page is computed and asserted here. Atomic units, unless a unit is named.
"""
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



HARTREE_EV = 27.211386246            # eV
HARTREE_CM = 219474.6314             # 1/cm
A0 = 0.529177210544                  # angstrom
T_AU = 0.024188843266                # fs
M_P = 1836.152673426                 # proton mass over electron mass
M_D = 3670.482967655                 # deuteron mass over electron mass
E_BENCH = -1.1026342145              # electronic energy of H2+ at R = 2 (literature value)


def simpson(f, lo, hi, n):
    h = (hi - lo) / n
    return h / 3 * (f(lo) + f(hi) + 4 * sum(f(lo + (2 * k - 1) * h) for k in range(1, n // 2 + 1))
                    + 2 * sum(f(lo + 2 * k * h) for k in range(1, n // 2)))


def golden(f, lo, hi, tol=1e-9):
    g = (math.sqrt(5) - 1) / 2
    a, b = hi - g * (hi - lo), lo + g * (hi - lo)
    fa, fb = f(a), f(b)
    while hi - lo > tol:
        if fa < fb:
            hi, b, fb = b, a, fa
            a = hi - g * (hi - lo)
            fa = f(a)
        else:
            lo, a, fa = a, b, fb
            b = lo + g * (hi - lo)
            fb = f(b)
    return (lo + hi) / 2


# ---------------------------------------------------------------- two orbitals (LCAO)
def lcao(r):
    """Overlap, Coulomb and exchange integrals of two 1s orbitals at the distance r, and the two energies."""
    s = math.exp(-r) * (1 + r + r * r / 3)
    j = (1 - (1 + r) * math.exp(-2 * r)) / r
    k = (1 + r) * math.exp(-r)
    return s, j, k, -0.5 + 1 / r - (j + k) / (1 + s), -0.5 + 1 / r - (j - k) / (1 - s)


def check_lcao():
    r = 2.0
    s, j, k, ep, em = lcao(r)
    top = 1 + 40 / r
    s_num = r ** 3 / 4 * simpson(lambda x: math.exp(-r * x) * (2 * x * x - 2 / 3), 1, top, 4000)
    k_num = r * r * simpson(lambda x: x * math.exp(-r * x), 1, top, 4000)
    inner = lambda x: simpson(lambda e: (x + e) * math.exp(-r * (x + e)), -1, 1, 200)
    j_num = r * r / 2 * simpson(inner, 1, top, 2000)
    assert close(s, s_num, 1e-8) and close(k, k_num, 1e-8) and close(j, j_num, 1e-7)
    assert close(s, 0.5865, 5e-5) and close(j, 0.4725, 5e-5) and close(k, 0.4060, 5e-5)
    assert close(ep, -0.5538, 5e-5) and close(em, -0.1609, 5e-5)
    r_min = golden(lambda x: lcao(x)[3], 1.5, 4.0)
    e_min = lcao(r_min)[3]
    assert close(r_min, 2.49, 0.005) and close(e_min, -0.5648, 5e-5)
    assert close((-0.5 - e_min) * HARTREE_EV, 1.76, 0.005)
    return r_min, e_min


# ---------------------------------------------------------------- the Ritz method in spheroidal coordinates
IMAX, JMAX = 4, 5                    # 5 powers of t = xi - 1, 6 powers of eta: 30 functions


class Ritz:
    """One electron and two protons at the distance R; basis e^(-alpha t) t^i eta^(2j + par), t = xi - 1.

    With xi = (r_a + r_b)/R and eta = (r_a - r_b)/R the three quadratic forms are, per 2 pi,
      norm      (R^3/8) int (xi^2 - eta^2) f g,
      potential -(R^2/2) int xi f g,
      kinetic   (R/4) int [(xi^2 - 1) f_xi g_xi + (1 - eta^2) f_eta g_eta],
    and every integral is a rational number: int_0^inf t^n e^(-2 alpha t) dt = n!/(2 alpha)^(n+1),
    int_-1^1 eta^q d eta = 2/(q + 1). The matrices are built and orthonormalized (L D L^T) in exact fractions;
    floats enter only in the last, well-conditioned eigenvalue problem."""
    cache = {}

    @classmethod
    def get(cls, alpha, par):
        if (alpha, par) not in cls.cache:
            cls.cache[(alpha, par)] = cls(alpha, par)
        return cls.cache[(alpha, par)]

    def __init__(self, alpha, par):
        a2 = 2 * alpha
        fact = [Fr(1)]
        for n in range(1, 2 * IMAX + 3):
            fact.append(fact[-1] * n)
        A = [fact[n] / a2 ** (n + 1) for n in range(2 * IMAX + 3)]
        B = lambda q: Fr(2, q + 1)
        idx = [(i, 2 * j + par) for i in range(IMAX + 1) for j in range(JMAX + 1)]
        n = self.n = len(idx)
        N = [[None] * n for _ in range(n)]
        V = [[None] * n for _ in range(n)]
        T = [[None] * n for _ in range(n)]
        for p, (i, e) in enumerate(idx):
            for q, (i2, e2) in enumerate(idx):
                m, s = i + i2, e + e2
                N[p][q] = (A[m] + 2 * A[m + 1] + A[m + 2]) * B(s) - A[m] * B(s + 2)
                V[p][q] = -(A[m] + A[m + 1]) * B(s)
                kx = alpha * alpha * (A[m + 2] + 2 * A[m + 1]) - alpha * (i + i2) * (A[m + 1] + 2 * A[m])
                if i and i2:
                    kx += i * i2 * (A[m] + 2 * A[m - 1])
                ke = e * e2 * (B(s - 2) - B(s)) * A[m] if e and e2 else Fr(0)
                T[p][q] = (kx * B(s) + ke) / 2
        L = [[Fr(0)] * n for _ in range(n)]
        D = [Fr(0)] * n
        for i in range(n):
            for j in range(i + 1):
                s = N[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
                if i == j:
                    assert s > 0
                    D[i], L[i][i] = s, Fr(1)
                else:
                    L[i][j] = s / D[j]
        inv = [[Fr(0)] * n for _ in range(n)]
        for j in range(n):
            inv[j][j] = Fr(1)
            for i in range(j + 1, n):
                inv[i][j] = -sum(L[i][k] * inv[k][j] for k in range(j, i))
        root = [math.sqrt(float(d)) for d in D]

        def transform(M):
            X = [[sum(inv[i][k] * M[k][j] for k in range(i + 1)) for j in range(n)] for i in range(n)]
            C = [[0.0] * n for _ in range(n)]
            for i in range(n):
                for j in range(i + 1):
                    c = sum(X[i][k] * inv[j][k] for k in range(j + 1))
                    C[i][j] = C[j][i] = float(c) / (root[i] * root[j])
            return C
        self.ct, self.cv = transform(T), transform(V)

    def energy(self, r, upper):
        """Lowest eigenvalue of the electronic Hamiltonian (inverse iteration below the upper bound)."""
        n, a, b = self.n, 4 / (r * r), 4 / r
        c = [[a * self.ct[i][j] + b * self.cv[i][j] for j in range(n)] for i in range(n)]
        shift = upper - 0.5
        l = [[0.0] * n for _ in range(n)]
        for i in range(n):
            for j in range(i + 1):
                s = c[i][j] - (shift if i == j else 0.0) - sum(l[i][k] * l[j][k] for k in range(j))
                if i == j:
                    assert s > 0
                    l[i][i] = math.sqrt(s)
                else:
                    l[i][j] = s / l[j][j]
        x = [1.0] * n
        for _ in range(25):
            y = [0.0] * n
            for i in range(n):
                y[i] = (x[i] - sum(l[i][k] * y[k] for k in range(i))) / l[i][i]
            z = [0.0] * n
            for i in reversed(range(n)):
                z[i] = (y[i] - sum(l[k][i] * z[k] for k in range(i + 1, n))) / l[i][i]
            norm = math.sqrt(sum(v * v for v in z))
            x = [v / norm for v in z]
        cx = [sum(c[i][k] * x[k] for k in range(n)) for i in range(n)]
        return sum(x[i] * cx[i] for i in range(n))


def electronic(r, par, alpha=None):
    """Total energy (electron plus the repulsion 1/R of the protons) of the lowest state of the given parity."""
    upper = lcao(r)[3 + par] - 1 / r
    if alpha is None:
        p = r * math.sqrt(-upper / 2)
        alpha = Fr(min(8, max(2, round(2 * p))), 2)
    return Ritz.get(alpha, par).energy(r, upper) + 1 / r


def sturm_levels(mu, rs, es, count):
    """The lowest levels of -(1/2mu) d^2/dR^2 + E(R) on a uniform grid (second differences, bisection)."""
    h = rs[1] - rs[0]
    diag = [1 / (mu * h * h) + e for e in es]
    off2 = (1 / (2 * mu * h * h)) ** 2

    def below(lam):
        cnt, d = 0, 1.0
        for k, a in enumerate(diag):
            d = a - lam - (off2 / d if k else 0.0)
            if d == 0.0:
                d = 1e-300
            if d < 0:
                cnt += 1
        return cnt
    out = []
    for v in range(count):
        lo, hi = min(es), -0.5
        assert below(hi) > v
        for _ in range(60):
            mid = (lo + hi) / 2
            if below(mid) > v:
                hi = mid
            else:
                lo = mid
        out.append((lo + hi) / 2)
    return out


def check_molecule():
    a15 = Fr(3, 2)
    e2 = electronic(2.0, 0, a15)
    assert close(e2, E_BENCH + 0.5, 5e-6), e2
    f = lambda r: electronic(r, 0, a15)
    r0 = golden(f, 1.8, 2.2, 1e-7)
    e0 = f(r0)
    h = 0.02
    k = (-f(r0 - 2 * h) + 16 * f(r0 - h) - 30 * e0 + 16 * f(r0 + h) - f(r0 + 2 * h)) / (12 * h * h)
    de = -0.5 - e0
    assert close(r0, 1.997, 0.002) and close(de * HARTREE_EV, 2.793, 0.002)
    out = {'e2': e2, 'r0': r0, 'e0': e0, 'k': k, 'de': de}
    for name, m in (('H', M_P), ('D', M_D)):
        mu = m / 2
        eps = mu ** -0.25
        omega = math.sqrt(k / mu)
        assert rel(omega, eps ** 2 * math.sqrt(k), 1e-12)
        rot = 1 / (2 * mu * r0 * r0)
        assert rel(rot, eps ** 4 / (2 * r0 * r0), 1e-12)
        width = math.sqrt(1 / (2 * mu * omega))
        assert rel(width, eps / (math.sqrt(2) * k ** 0.25), 1e-12)
        speed = math.sqrt(omega / (2 * mu))
        assert rel(speed, eps ** 3 * k ** 0.25 / math.sqrt(2), 1e-12)
        out[name] = {'mu': mu, 'eps': eps, 'omega': omega, 'rot': rot, 'width': width, 'speed': speed}
    rs = [1.0 + 0.02 * i for i in range(161)]
    es = [f(r) for r in rs]
    out['grid'] = (rs, es)
    for name, m in (('H', M_P), ('D', M_D)):
        lv = sturm_levels(m / 2, rs, es, 4)
        out[name]['levels'] = lv
        out[name]['d0'] = -0.5 - lv[0]
    hh = out['H']
    assert close(hh['eps'], 0.1817, 5e-5) and close(hh['omega'] * HARTREE_CM, 2323, 12)
    assert hh['levels'][1] - hh['levels'][0] < hh['omega']          # the curve widens upward
    assert close(hh['d0'] * HARTREE_EV, 2.65, 0.006)
    assert close(out['D']['omega'] / hh['omega'], math.sqrt(M_P / M_D), 1e-12)
    return out


def curves():
    """The two exact curves and the two curves of two orbitals on a grid of distances."""
    rs = [0.6 + 0.1 * i for i in range(60)]
    ritz_g = [electronic(r, 0) for r in rs]
    ritz_u = [electronic(r, 1) for r in rs]
    for r, g, u in zip(rs, ritz_g, ritz_u):
        assert g <= lcao(r)[3] + 1e-9 and u <= lcao(r)[4] + 1e-9, r   # the larger space gives the lower energy
    return rs, ritz_g, ritz_u


# ---------------------------------------------------------------- two particles in a box
def psi(n, x):
    return math.sqrt(2) * math.sin(n * math.pi * x)


def separation(s, sign):
    """Density of s = x1 - x2: sign 0 for distinguishable particles, +1 symmetric, -1 antisymmetric."""
    lo, hi = max(0.0, s), min(1.0, 1.0 + s)
    if hi - lo < 1e-12:
        return 0.0

    def f(x):
        a, b = psi(1, x) * psi(2, x - s), psi(2, x) * psi(1, x - s)
        return a * a if sign == 0 else 0.5 * (a + sign * b) ** 2
    return simpson(f, lo, hi, 200)


def check_box():
    pi2 = math.pi ** 2
    x2 = lambda n: 1 / 3 - 1 / (2 * n * n * pi2)
    x12 = -16 / (9 * pi2)
    assert close(simpson(lambda x: x * x * psi(2, x) ** 2, 0, 1, 2000), x2(2), 1e-9)
    assert close(simpson(lambda x: x * psi(1, x) * psi(2, x), 0, 1, 2000), x12, 1e-9)
    dist = x2(1) + x2(2) - 0.5
    assert close(dist, 1 / 6 - 5 / (8 * pi2), 1e-12)
    ms = {0: dist, 1: dist - 2 * x12 ** 2, -1: dist + 2 * x12 ** 2}
    for sign, value in ms.items():
        assert close(simpson(lambda s: separation(s, sign), -1, 1, 400), 1, 1e-6)
        assert close(simpson(lambda s: s * s * separation(s, sign), -1, 1, 400), value, 1e-6)
    assert close(separation(0, -1), 0, 1e-12) and close(separation(0, 1), 2 * separation(0, 0), 1e-9)
    assert close(separation(0, 0), 1, 1e-9)
    assert close(ms[0], 0.1033, 5e-5) and close(ms[1], 0.0384, 5e-5) and close(ms[-1], 0.1682, 5e-5)
    assert close((ms[1] + ms[-1]) / 2, ms[0], 1e-12)
    rms = {sign: math.sqrt(v) for sign, v in ms.items()}
    assert close(rms[0], 0.321, 5e-4) and close(rms[1], 0.196, 5e-4) and close(rms[-1], 0.410, 5e-4)
    return ms, rms


def check_counts():
    comb = math.comb
    assert 3 * (3 + 10) == 39 and 3 * (12 + 42) == 162          # water, benzene
    assert 3 * 3 - 6 == 3 and 3 * 12 - 6 == 30 and 3 * 2 - 5 == 1
    for d in range(1, 9):
        assert d * d == comb(d + 1, 2) + comb(d, 2)
        assert d ** 3 == comb(d + 2, 3) + comb(d, 3) + 2 * d * (d * d - 1) // 3
    assert (comb(5, 2), comb(4, 2)) == (10, 6) and (comb(4, 3), comb(2, 3), 2 * 2 * 3 // 3) == (4, 0, 4)
    assert close(12 * 1822.888486 - 6, 21869, 1)                 # the nucleus of carbon-12, in electron masses
    assert (comb(4, 3), comb(6, 3), 2 * 4 * 15 // 3) == (4, 20, 40) and 4 + 20 + 40 == 4 ** 3
    assert close(0.01 * HARTREE_EV, 0.27, 0.005) and close(0.1 ** 4 / 8 * HARTREE_EV * 1e3, 0.34, 0.005)
    d_h, d_d = 1 / (2 * M_P), 1 / (2 * M_D)                       # hydrogen and deuterium
    assert close(d_h * 1e4, 2.723, 5e-4) and close(d_d * 1e4, 1.362, 5e-4)
    assert close((d_h - d_d) * HARTREE_EV * 1e3, 3.70, 0.005)
    x = 1 / M_P                                                   # the hydrogen atom as the smallest molecule
    exact, clamped, diagonal = -1 / (2 * (1 + x)), -0.5, x / 2
    assert close(exact - (clamped + diagonal), -x * x / (2 * (1 + x)), 1e-15)
    assert close(diagonal * HARTREE_EV * 1e3, 7.41, 0.005) and close(x * x / 2 * HARTREE_EV * 1e6, 4.04, 0.01)
    return diagonal, exact - (clamped + diagonal)


# ---------------------------------------------------------------- figures
TXT = {
    'en': {'c_title': 'H_{2}^{+}: the energy of the electron is the potential of the two protons',
           'ritz': 'Ritz method, 30 functions', 'lcao': 'two orbitals', 'bond': 'bonding',
           'anti': 'antibonding', 'limit': 'H + p', 'levels': 'vibrational levels',
           'xr': 'R / a_{0}', 'ye': 'E / hartree',
           'x_title': 'Two particles in a box of width L: how far apart are they?',
           'rms': 'root mean square of s = x_{1} − x_{2}', 'sym': 'symmetric (bosons)',
           'dist': 'distinguishable', 'asym': 'antisymmetric (fermions)', 'mirror': 'mirror x_{1} = x_{2}',
           'xs': 's / L'},
    'sr': {'c_title': 'H_{2}^{+}: енергија електрона је потенцијал два протона',
           'ritz': 'Рицов метод, 30 функција', 'lcao': 'две орбитале', 'bond': 'везивна',
           'anti': 'антивезивна', 'limit': 'H + p', 'levels': 'вибрациони нивои',
           'xr': 'R / a_{0}', 'ye': 'E / хартри',
           'x_title': 'Две честице у кутији ширине L: колико су далеко једна од друге?',
           'rms': 'корен средњег квадрата од s = x_{1} − x_{2}', 'sym': 'симетрично (бозони)',
           'dist': 'различиве', 'asym': 'антисиметрично (фермиони)', 'mirror': 'огледало x_{1} = x_{2}',
           'xs': 's / L'},
}


def fig_curves(lang, mol, grid):
    T = TXT[lang]
    x0, x1, y0, y1, e_lo, e_hi = 62, 505, 58, 272, -0.66, -0.27
    X = lambda r: x0 + (r - 0.5) / 6 * (x1 - x0)
    Y = lambda e: y1 - (e - e_lo) / (e_hi - e_lo) * (y1 - y0)

    def clipped(rs, es):
        pts = []
        for k, (r, e) in enumerate(zip(rs, es)):
            if e <= e_hi:
                if not pts and k and es[k - 1] > e_hi:
                    w = (e_hi - es[k - 1]) / (e - es[k - 1])
                    pts.append((X(rs[k - 1] + w * (r - rs[k - 1])), Y(e_hi)))
                pts.append((X(r), Y(e)))
        return pts
    rs, ritz_g, ritz_u = grid
    body = [text(30, 36, T['c_title'], WHITE, 12)]
    body.append(line((x0, y1), (x1, y1), GREY, 1))
    body.append(line((x0, y0), (x0, y1), GREY, 1))
    for r in range(1, 7):
        body.append(line((X(r), y1), (X(r), y1 + 4), GREY, 1))
        body.append(text(X(r), y1 + 16, str(r), GREY, 10, anchor='middle'))
    for e in (-0.6, -0.5, -0.4, -0.3):
        body.append(line((x0 - 4, Y(e)), (x0, Y(e)), GREY, 1))
        body.append(text(x0 - 7, Y(e) + 3.5, num(e, lang, 1), GREY, 10, anchor='end'))
    body.append(text(x1, y1 + 30, T['xr'], GREY, 10, anchor='end'))
    body.append(text(x0 - 34, y0 - 8, T['ye'], GREY, 10))
    body.append(line((x0, Y(-0.5)), (x1, Y(-0.5)), GREY, 1, dash='4 4'))
    body.append(text(x1 - 4, Y(-0.5) + 14, T['limit'], GREY, 10, anchor='end'))
    body.append(polyline(clipped(rs, [lcao(r)[3] for r in rs]), BLUE, 1.1, dash='5 4', opacity=0.8))
    body.append(polyline(clipped(rs, [lcao(r)[4] for r in rs]), PINK, 1.1, dash='5 4', opacity=0.8))
    body.append(polyline(clipped(rs, ritz_g), BLUE, 2))
    body.append(polyline(clipped(rs, ritz_u), PINK, 2))
    grs, ges = mol['grid']
    for lv in mol['H']['levels']:
        inside = [r for r, e in zip(grs, ges) if e <= lv]
        body.append(line((X(inside[0]), Y(lv)), (X(inside[-1]), Y(lv)), GOLD, 0.9))
    body.append(dot((X(mol['r0']), Y(mol['e0'])), 2.6, GOLD))
    label = f"R_{{0}} = {num(mol['r0'], lang, 2)} a_{{0}} · E = {num(mol['e0'], lang, 4)}"
    body.append(text(X(mol['r0']) + 2, Y(mol['e0']) + 17, label, GOLD, 10, anchor='middle'))
    body.append(text(X(2.3), Y(mol['H']['levels'][3]) - 7, T['levels'], GOLD, 10, anchor='middle'))
    body.append(text(X(4.2), Y(-0.535) + 16, T['bond'], BLUE, 10))
    body.append(text(X(3.25), Y(-0.37), T['anti'], PINK, 10))
    body.append(line((330, 74), (356, 74), WHITE, 2))
    body.append(text(362, 77.5, T['ritz'], WHITE, 10))
    body.append(line((330, 90), (356, 90), WHITE, 1.1, dash='5 4'))
    body.append(text(362, 93.5, T['lcao'], WHITE, 10))
    write('curves', lang, body)


def fig_exchange(lang, rms):
    T = TXT[lang]
    X = lambda s: 280 + 215 * s
    Y = lambda p: 262 - 86 * p
    body = [text(30, 36, T['x_title'], WHITE, 12)]
    body.append(line((X(-1), 262), (X(1), 262), GREY, 1))
    for s in (-1, -0.5, 0, 0.5, 1):
        body.append(line((X(s), 262), (X(s), 266), GREY, 1))
        body.append(text(X(s), 279, num(s, lang, 1), GREY, 10, anchor='middle'))
    body.append(text(X(1), 296, T['xs'], GREY, 10, anchor='end'))
    body.append(line((X(0), 62), (X(0), 262), GREY, 1, dash='4 4'))
    body.append(text(X(0) + 8, 70, T['mirror'], GREY, 10))
    ss = [-1 + k / 100 for k in range(201)]
    for sign, color, width, dash in ((0, GREY, 1.4, '5 4'), (1, BLUE, 2, None), (-1, PINK, 2, None)):
        body.append(polyline([(X(s), Y(separation(s, sign))) for s in ss], color, width, dash=dash))
    body.append(text(58, 74, T['rms'], GREY, 10))
    for row, (sign, key, color) in enumerate(((-1, 'asym', PINK), (1, 'sym', BLUE), (0, 'dist', GREY))):
        body.append(text(58, 92 + 16 * row, f"{T[key]} · {num(rms[sign], lang, 3)} L", color, 10))
    write('exchange', lang, body)


def main():
    r_lcao, e_lcao = check_lcao()
    ms, rms = check_box()
    diagonal, left = check_counts()
    mol = check_molecule()
    grid = curves()
    assert 0.6 < (-0.5 - e_lcao) / mol['de'] < 2 / 3              # two orbitals: less than two thirds of the binding
    hh, dd = mol['H'], mol['D']
    assert close((hh['levels'][0] - mol['e0']) * HARTREE_EV, 0.1425, 5e-5)
    assert close((dd['levels'][0] - mol['e0']) * HARTREE_EV, 0.1011, 5e-5)
    assert close(hh['omega'] * HARTREE_EV / 2, 0.1441, 5e-5) and close(hh['omega'], 0.01059, 5e-6)
    assert close(hh['d0'], 0.09740, 5e-6) and close(dd['d0'] * HARTREE_EV, 2.692, 5e-4)
    assert close(1 / hh['omega'], 94, 0.5) and close(1 / hh['speed'], 416, 0.5) and close(hh['width'], 0.227, 5e-4)
    assert close(2 * math.pi / hh['omega'] * T_AU, 14.35, 0.05) and close(mol['k'], 0.1030, 5e-5)
    assert close(hh['rot'] * 1e4, 1.365, 5e-4) and close(mol['r0'] * A0, 1.057, 5e-4)
    for lang in ('en', 'sr'):
        fig_curves(lang, mol, grid)
        fig_exchange(lang, rms)
    s, j, k, ep, em = lcao(2.0)
    print(f'two orbitals at R = 2: S = {s:.4f}, J = {j:.4f}, K = {k:.4f}, E+ = {ep:.4f}, E- = {em:.4f}')
    print(f'two orbitals: minimum at R = {r_lcao:.3f}, E = {e_lcao:.4f}, D_e = {(-0.5 - e_lcao) * HARTREE_EV:.3f} eV')
    print(f"Ritz: E(2) = {mol['e2']:.7f} (literature {E_BENCH + 0.5:.7f}); antibonding E(2) = {electronic(2.0, 1):.5f}")
    print(f"minimum R0 = {mol['r0']:.4f} a0 = {mol['r0'] * A0:.4f} A, E0 = {mol['e0']:.6f}, "
          f"D_e = {mol['de']:.5f} hartree = {mol['de'] * HARTREE_EV:.4f} eV, k = {mol['k']:.5f}, sqrt k = {math.sqrt(mol['k']):.4f}")
    for name in ('H', 'D'):
        m = mol[name]
        lv = m['levels']
        print(f"{name}2+: mu = {m['mu']:.3f}, eps = {m['eps']:.5f}, eps^2 = {m['eps'] ** 2:.5f}, eps^3 = {m['eps'] ** 3:.6f}, "
              f"eps^4 = {m['eps'] ** 4:.3e}")
        print(f"   omega = {m['omega']:.6f} hartree = {m['omega'] * HARTREE_EV:.4f} eV = {m['omega'] * HARTREE_CM:.1f} /cm; "
              f"B = {m['rot']:.4e} hartree = {m['rot'] * HARTREE_EV * 1e3:.3f} meV = {m['rot'] * HARTREE_CM:.2f} /cm")
        print(f"   width = {m['width']:.4f} a0 ({100 * m['width'] / mol['r0']:.1f} % of R0), speed = {m['speed']:.5f} = 1/{1 / m['speed']:.0f}, "
              f"period = {2 * math.pi / m['omega'] * T_AU:.2f} fs, periods ratio = {1 / m['omega']:.1f}")
        print(f"   levels: {', '.join(f'{x:.5f}' for x in lv)}; first step = {(lv[1] - lv[0]) * HARTREE_EV:.4f} eV = "
              f"{(lv[1] - lv[0]) * HARTREE_CM:.1f} /cm; zero point = {(lv[0] - mol['e0']) * HARTREE_EV:.4f} eV; "
              f"D_0 = {m['d0'] * HARTREE_EV:.4f} eV")
    print(f"ratios D/H: omega {mol['D']['omega'] / mol['H']['omega']:.5f}, B {mol['D']['rot'] / mol['H']['rot']:.5f}")
    print(f"box: mean squares {ms[1]:.4f}, {ms[0]:.4f}, {ms[-1]:.4f}; rms {rms[1]:.4f}, {rms[0]:.4f}, {rms[-1]:.4f}")
    print(f'hydrogen atom: diagonal term {diagonal:.4e} hartree = {diagonal * HARTREE_EV * 1e3:.3f} meV; '
          f'left over {left:.3e} hartree = {left * HARTREE_EV * 1e6:.2f} micro-eV; electron period {2 * math.pi * T_AU:.4f} fs')


if __name__ == '__main__':
    main()
