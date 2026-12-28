"""Figures for lesson `schwarzschild_kerr_relativity` (Schwarzschild and Kerr: Einstein's equation, orbits and light in numbers).

Figure 1 (orbits_*.svg). Left: the effective potential of the radial motion in Schwarzschild's
field, V / c^2 = -1/(2x) + l^2/(2x^2) - l^2/(2x^3) with x = r / r_s and l = L / (r_s c), for
l = sqrt 3, 2 and 2.3, with its circular orbits, and Newton's potential for l = 2.3. Right: the
bound orbit with p = 10 r_s and e = 0.4, integrated from u'' + u = 1/(2 l^2) + (3/2) u^2 by the
Runge-Kutta method of order four; the turn of the perihelion is compared with the closed formula
(a complete elliptic integral, computed by the arithmetic-geometric mean).

Figure 2 (light_*.svg): light rays of several impact parameters b, integrated from
u'' + u = (3/2) u^2. Rays with b > b_c = (3 sqrt 3 / 2) r_s escape, the others end on the horizon;
the deflection of every escaping ray is compared with the exact integral.

Figure 3 (kerr_*.svg). Left: a ring of dust in free fall in Schwarzschild's field after the
proper time tau with sqrt(kappa) c tau = 0.5, from Jacobi's equation: stretched along the radius by
cosh(sqrt 2 * 0.5), squeezed across by cos 0.5. Right: the section of Kerr's solution with
a = 0.45 r_s through the axis, in the coordinates X = sqrt(r^2 + a^2) sin(theta), Z = r cos(theta):
the two horizons, the ergosurface and the ring.

The script also recomputes the curvature of the metrics of the page by automatic differentiation
of the second order (Schwarzschild's and Kerr's metrics are Ricci-flat, the six sectional
curvatures, Kretschmann's scalar, the two combinations of the Ricci tensor that solve the static
problem, the form of Eddington and Finkelstein) and checks every number of the worked examples
and of the exercises.

Usage: python3 figures/schwarzschild.py <out_dir>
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
BG = '#050811'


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


def dot(p, r, color, stroke=None, fill=None):
    s = f' stroke="{stroke}" stroke-width="1.3"' if stroke else ''
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{fill or color}"{s}/>'


def ring(p, r, color, width, dash=None, fill='none', fill_opacity=None):
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    extra += f' fill-opacity="{fill_opacity}"' if fill_opacity else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="{fill}" stroke="{color}" '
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


def rk4(f, s, h):
    k1 = f(s)
    k2 = f(tuple(x + h / 2 * k for x, k in zip(s, k1)))
    k3 = f(tuple(x + h / 2 * k for x, k in zip(s, k2)))
    k4 = f(tuple(x + h * k for x, k in zip(s, k3)))
    return tuple(x + h / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(s, k1, k2, k3, k4))


def close(a, b, tol):
    return abs(a - b) <= tol


def rel(a, b, tol):
    return abs(a - b) <= tol * abs(b)


# ------------------------------------------------------------------ 0. curvature by automatic differentiation
class Jet:
    """A value with its gradient and its Hessian in n coordinates."""
    __slots__ = ('v', 'g', 'h')

    def __init__(self, v, g, h):
        self.v, self.g, self.h = v, g, h

    @staticmethod
    def const(c, n):
        return Jet(float(c), [0.0] * n, [[0.0] * n for _ in range(n)])

    @staticmethod
    def var(x, i, n):
        g = [0.0] * n
        g[i] = 1.0
        return Jet(float(x), g, [[0.0] * n for _ in range(n)])

    def _lift(self, o):
        return o if isinstance(o, Jet) else Jet.const(o, len(self.g))

    def __add__(self, o):
        o = self._lift(o)
        n = len(self.g)
        return Jet(self.v + o.v, [self.g[i] + o.g[i] for i in range(n)],
                   [[self.h[i][j] + o.h[i][j] for j in range(n)] for i in range(n)])
    __radd__ = __add__

    def __neg__(self):
        n = len(self.g)
        return Jet(-self.v, [-x for x in self.g], [[-self.h[i][j] for j in range(n)] for i in range(n)])

    def __sub__(self, o):
        return self + (-self._lift(o))

    def __rsub__(self, o):
        return self._lift(o) + (-self)

    def __mul__(self, o):
        o = self._lift(o)
        n = len(self.g)
        return Jet(self.v * o.v, [self.g[i] * o.v + self.v * o.g[i] for i in range(n)],
                   [[self.h[i][j] * o.v + self.g[i] * o.g[j] + self.g[j] * o.g[i] + self.v * o.h[i][j]
                     for j in range(n)] for i in range(n)])
    __rmul__ = __mul__

    def fn(self, f, f1, f2):
        n = len(self.g)
        return Jet(f, [f1 * self.g[i] for i in range(n)],
                   [[f2 * self.g[i] * self.g[j] + f1 * self.h[i][j] for j in range(n)] for i in range(n)])

    def recip(self):
        return self.fn(1 / self.v, -1 / self.v ** 2, 2 / self.v ** 3)

    def __truediv__(self, o):
        return self * self._lift(o).recip()

    def __rtruediv__(self, o):
        return self._lift(o) * self.recip()

    def __pow__(self, k):
        out = self
        for _ in range(k - 1):
            out = out * self
        return out


def jsin(a):
    return a.fn(math.sin(a.v), math.cos(a.v), -math.sin(a.v))


def jcos(a):
    return a.fn(math.cos(a.v), -math.sin(a.v), -math.cos(a.v))


def jexp(a):
    e = math.exp(a.v)
    return a.fn(e, e, e)


def inverse(m):
    n = len(m)
    a = [list(map(float, row)) + [1.0 if i == j else 0.0 for j in range(n)] for i, row in enumerate(m)]
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(a[r][c]))
        a[c], a[p] = a[p], a[c]
        d = a[c][c]
        a[c] = [x / d for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0.0:
                f = a[r][c]
                a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return [row[n:] for row in a]


def curvature(metric, x):
    """The metric is a function of the list of coordinate jets. Returns g, its inverse, the
    Riemann tensor with all indices down, Riem[r][s][m][v] = g(e_r, R(e_m, e_v) e_s), the Ricci
    tensor Ric[s][v] = sum of ginv[r][m] Riem[r][s][m][v], and Kretschmann's scalar."""
    n = len(x)
    X = [Jet.var(x[i], i, n) for i in range(n)]
    G = [[e if isinstance(e, Jet) else Jet.const(e, n) for e in row] for row in metric(X)]
    g = [[G[a][b].v for b in range(n)] for a in range(n)]
    dg = [[[G[a][b].g[c] for c in range(n)] for b in range(n)] for a in range(n)]
    ddg = [[[[G[a][b].h[c][d] for d in range(n)] for c in range(n)] for b in range(n)] for a in range(n)]
    gi = inverse(g)
    R = range(n)
    low = [[[0.5 * (dg[l][v][m] + dg[l][m][v] - dg[m][v][l]) for v in R] for m in R] for l in R]
    gam = [[[sum(gi[k][l] * low[l][m][v] for l in R) for v in R] for m in R] for k in R]
    riem = [[[[0.0] * n for _ in R] for _ in R] for _ in R]
    for r in R:
        for s in R:
            for m in R:
                for v in R:
                    t = 0.5 * (ddg[r][v][s][m] + ddg[s][m][r][v] - ddg[r][m][s][v] - ddg[s][v][r][m])
                    t += sum(low[l][s][m] * gam[l][r][v] - low[l][s][v] * gam[l][r][m] for l in R)
                    riem[r][s][m][v] = t
    ric = [[sum(gi[r][m] * riem[r][s][m][v] for r in R for m in R) for v in R] for s in R]
    up = riem
    for pos in range(4):
        new = [[[[0.0] * n for _ in R] for _ in R] for _ in R]
        for a in R:
            for b in R:
                for c in R:
                    for d in R:
                        idx = [a, b, c, d]
                        tot = 0.0
                        for e in R:
                            j = idx[:]
                            j[pos] = e
                            tot += gi[idx[pos]][e] * up[j[0]][j[1]][j[2]][j[3]]
                        new[a][b][c][d] = tot
        up = new
    kret = sum(riem[a][b][c][d] * up[a][b][c][d] for a in R for b in R for c in R for d in R)
    return dict(g=g, ginv=gi, riem=riem, ricci=ric, kretschmann=kret)


def diag(a, b, c, d):
    return [[a, 0, 0, 0], [0, b, 0, 0], [0, 0, c, 0], [0, 0, 0, d]]


def schwarzschild(X):
    """Coordinates (ct, r, theta, phi), units r_s = 1."""
    _, r, th, _ = X
    f = 1 - 1 / r
    return diag(-f, 1 / f, r * r, r * r * jsin(th) ** 2)


def kerr(a):
    """Boyer and Lindquist's form, coordinates (ct, r, theta, phi), units r_s = 1."""
    def metric(X):
        _, r, th, _ = X
        s2 = jsin(th) ** 2
        rho2 = r * r + a * a * jcos(th) ** 2
        delta = r * r - r + a * a
        g = diag(-(1 - r / rho2), rho2 / delta, rho2, (r * r + a * a + r * a * a * s2 / rho2) * s2)
        g[0][3] = g[3][0] = -(r * a * s2 / rho2)
        return g
    return metric


def eddington_finkelstein(X):
    """Coordinates (v, r, theta, phi) with v = ct + r + ln(r - 1), units r_s = 1."""
    _, r, th, _ = X
    g = diag(-(1 - 1 / r), 0, r * r, r * r * jsin(th) ** 2)
    g[0][1] = g[1][0] = 1
    return g


def check_curvature():
    # Schwarzschild: Ricci-flat; the six sectional curvatures; Kretschmann's scalar
    for r in (1.7, 3.0, 10.0):
        c = curvature(schwarzschild, [0.3, r, 1.1, 0.4])
        g, rm = c['g'], c['riem']
        kappa = 1 / (2 * r ** 3)
        assert max(abs(x) for row in c['ricci'] for x in row) < 1e-12
        assert rel(c['kretschmann'], 12 / r ** 6, 1e-10) and rel(c['kretschmann'], 48 * kappa ** 2, 1e-10)
        sec = {(a, b): rm[a][b][a][b] / (g[a][a] * g[b][b]) for a in range(4) for b in range(a + 1, 4)}
        assert rel(sec[(0, 1)], 2 * kappa, 1e-10) and rel(sec[(2, 3)], 2 * kappa, 1e-10)
        for pair in ((0, 2), (0, 3), (1, 2), (1, 3)):
            assert rel(sec[pair], -kappa, 1e-10)
        assert close(sum(sec.values()), 0, 1e-12)
    # the static ansatz -A dT^2 + B dr^2 + r^2 dOmega^2 with two arbitrary functions
    r0 = 1.9
    rj = Jet.var(r0, 0, 1)
    A = 1 + 0.3 * jsin(rj) / rj
    B = jexp(0.2 * rj) + 0.1 * rj
    a0, a1, b0, b1 = A.v, A.g[0], B.v, B.g[0]

    def ansatz(X):
        _, r, th, _ = X
        return diag(-(1 + 0.3 * jsin(r) / r), jexp(0.2 * r) + 0.1 * r, r * r, r * r * jsin(th) ** 2)
    ric = curvature(ansatz, [0.0, r0, 0.8, 0.2])['ricci']
    assert close(ric[0][0] / a0 + ric[1][1] / b0, (a1 / a0 + b1 / b0) / (r0 * b0), 1e-12)
    assert close(ric[2][2], 1 - 1 / b0 - r0 / (2 * b0) * (a1 / a0 - b1 / b0), 1e-12)
    assert close(ric[3][3], math.sin(0.8) ** 2 * ric[2][2], 1e-12)
    # with A B = 1 the two remaining components are R_thth = 1 - (r A)' and R_00 = A (r A)'' / (2 r)
    def one(X):
        _, r, th, _ = X
        a = 1 - 1 / r + 0.05 * r * r
        return diag(-a, 1 / a, r * r, r * r * jsin(th) ** 2)
    ric = curvature(one, [0.0, r0, 0.8, 0.2])['ricci']
    assert close(ric[2][2], -0.15 * r0 ** 2, 1e-12)
    assert close(ric[0][0], (1 - 1 / r0 + 0.05 * r0 ** 2) * 0.3 * r0 / (2 * r0), 1e-12)
    # Kerr: Ricci-flat, Kretschmann = 48 Re(Psi_2^2), the dragging rate
    for a in (0.3, 0.45, 0.5):
        for r, th in ((1.6, 0.7), (3.0, 1.3), (0.62, 0.5)):
            c = curvature(kerr(a), [0.0, r, th, 0.0])
            assert max(abs(x) for row in c['ricci'] for x in row) < 1e-10
            psi2 = -0.5 / complex(r, -a * math.cos(th)) ** 3
            assert rel(c['kretschmann'], 48 * (psi2 * psi2).real, 1e-8)
            u = a * math.cos(th)
            rho6 = (r * r + u * u) ** 3
            assert close(psi2.real, -0.5 * r * (r * r - 3 * u * u) / rho6, 1e-12)
            assert close(psi2.imag, -0.5 * u * (3 * r * r - u * u) / rho6, 1e-12)
            g = c['g']
            delta = r * r - r + a * a
            omega = r * a / ((r * r + a * a) ** 2 - a * a * delta * math.sin(th) ** 2)
            assert close(-g[0][3] / g[3][3], omega, 1e-12)
    # where Re(Psi_2) = 0, that is r^2 = 3 a^2 cos^2(theta), Kretschmann's scalar is negative
    a, th = 0.45, 0.3
    r = math.sqrt(3) * a * math.cos(th)
    k = curvature(kerr(a), [0.0, r, th, 0.0])['kretschmann']
    assert k < 0 and rel(k, -48 * (0.5 * a * math.cos(th) * 8 * (a * math.cos(th)) ** 2
                                   / (4 * (a * math.cos(th)) ** 2) ** 3) ** 2, 1e-8)
    assert r > (1 + math.sqrt(1 - 4 * a * a)) / 2                         # outside the horizon
    # Eddington and Finkelstein: Ricci-flat and regular on the horizon r = 1
    c = curvature(eddington_finkelstein, [0.0, 1.0, 1.1, 0.0])
    assert max(abs(x) for row in c['ricci'] for x in row) < 1e-12 and rel(c['kretschmann'], 12.0, 1e-10)
    g = c['g']
    assert g[0][0] == 0.0 and g[0][1] == 1.0


# ------------------------------------------------------------------ 1. constants and the numbers of the page
C = 299792458.0
G = 6.67430e-11
GM_SUN, GM_EARTH, GM_JUPITER = 1.32712440018e20, 3.986004418e14, 1.26686534e17
R_SUN, R_JUPITER = 6.957e8, 7.1492e7
AU, PC, DAY = 1.495978707e11, 3.0856775814913673e16, 86400.0
ARCSEC = math.pi / 648000
RS_SUN = 2 * GM_SUN / C ** 2
B_C = 1.5 * math.sqrt(3)


def potential(l, x):
    return -1 / (2 * x) + l * l / (2 * x * x) - l * l / (2 * x ** 3)


def circular(l):
    """The radii of the two circular orbits, the unstable one first (l^2 > 3)."""
    s = l * math.sqrt(max(l * l - 3, 0.0))
    return l * l - s, l * l + s


def agm(a, b):
    for _ in range(40):
        a, b = (a + b) / 2, math.sqrt(a * b)
    return a


def advance_exact(mu, p, e):
    """The turn of the perihelion in one radial period: an elliptic integral of the first kind."""
    w = 1 - 2 * mu * (3 - e) / p
    k2 = (4 * mu * e / p) / w
    return 4 * (math.pi / (2 * agm(1.0, math.sqrt(1 - k2)))) / math.sqrt(w) - 2 * math.pi


def deflection(b, n=20000):
    """The exact deflection of a ray of the impact parameter b > b_c (units r_s = 1)."""
    def f(u):
        return u ** 3 - u ** 2 + 1 / b ** 2
    lo, hi = 0.0, 2 / 3
    assert f(hi) < 0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
    u2 = (lo + hi) / 2
    bb = u2 - 1
    cc = u2 * bb

    def g(s):
        u = u2 * (1 - s * s)
        return 2 * math.sqrt(u2) / math.sqrt(-(u * u + bb * u + cc))
    h = 1.0 / n
    tot = g(0) + g(1) + sum((4 if i % 2 else 2) * g(i * h) for i in range(1, n))
    return 2 * tot * h / 3 - math.pi


def check_numbers():
    # Einstein's constant and the curvature that water makes
    assert rel(8 * math.pi * G / C ** 4, 2.0766e-43, 1e-4)
    r00 = 4 * math.pi * G * 1000.0 / C ** 2
    assert rel(r00, 9.332e-24, 1e-4) and rel(1 / math.sqrt(r00), 3.2735e11, 1e-4)
    assert rel(1 / math.sqrt(r00) / AU, 2.188, 1e-3)
    assert rel(1 / math.sqrt(4 * math.pi * G * 1000.0), 1091.9, 1e-4)
    # Schwarzschild radii, clocks, the fall from the horizon to the centre
    rs_earth, rs_sgr = 2 * GM_EARTH / C ** 2, RS_SUN * 4.297e6
    assert rel(RS_SUN, 2953.25, 1e-6) and rel(rs_earth, 8.870e-3, 1e-4)
    assert rel(rs_sgr, 1.2690e10, 1e-4) and rel(rs_sgr / AU, 0.0848, 1e-3)
    assert rel(RS_SUN / R_SUN, 4.245e-6, 1e-3)
    assert rel(RS_SUN / (2 * R_SUN) * 365.25 * DAY, 66.98, 1e-3)          # seconds lost in a year on the Sun
    assert rel(2 / 3 * RS_SUN / C, 6.567e-6, 1e-3) and rel(2 / 3 * rs_sgr / C, 28.22, 1e-3)
    # the innermost stable circular orbit
    assert all(close(a, 3.0, 1e-12) for a in circular(math.sqrt(3)))
    assert all(close(a, b, 1e-12) for a, b in zip(circular(2.0), (2.0, 6.0)))
    assert close(potential(2.0, 2.0), 0.0, 1e-15)                          # the marginally bound orbit
    assert close(1 + 2 * potential(math.sqrt(3), 3.0), 8 / 9, 1e-15)
    assert rel(1 - math.sqrt(8 / 9), 0.05719, 1e-3)
    f1 = C ** 3 / (2 * math.pi * 6 ** 1.5 * GM_SUN)
    assert rel(f1, 2198.6, 1e-4) and rel(f1 / 10, 219.86, 1e-4) and rel(3 * 10 * RS_SUN, 88.60e3, 1e-4)
    for x in (3.0, 4.5, 10.0):                                             # Kepler's third law holds exactly
        l2 = x * x / (2 * x - 3)
        e2 = 1 + 2 * potential(math.sqrt(l2), x)
        assert close(l2 / x ** 4 * (1 - 1 / x) ** 2 / e2, 1 / (2 * x ** 3), 1e-15)
        assert close(e2, 2 * (x - 1) ** 2 / (x * (2 * x - 3)), 1e-14)
        # the speed that a static observer measures: v / c = 1 / sqrt(2 (x - 1))
        v2 = l2 / x ** 2 / (e2 / (1 - 1 / x))
        assert close(v2, 1 / (2 * (x - 1)), 1e-14)
    # the perihelion: Mercury, Venus, the Earth
    mu = GM_SUN / C ** 2
    table = {}
    for name, a, e, period in (('Mercury', 0.387098 * AU, 0.205630, 87.9691), ('Venus', 0.723332 * AU, 0.006772, 224.701),
                               ('Earth', 1.00000102 * AU, 0.0167086, 365.256363)):
        p = a * (1 - e * e)
        first = 6 * math.pi * mu / p
        assert rel(advance_exact(mu, p, e), first, 2e-7)
        table[name] = (first / ARCSEC, first / ARCSEC * 36525 / period)
    assert rel(table['Mercury'][0], 0.103517, 1e-5) and rel(table['Mercury'][1], 42.981, 1e-4)
    assert rel(0.387098 * AU * (1 - 0.205630 ** 2), 5.546e10, 1e-4)
    assert rel(table['Mercury'][0] * ARCSEC, 5.019e-7, 1e-3)
    assert rel(3 * mu / (0.387098 * AU * (1 - 0.205630 ** 2)), 8.0e-8, 1e-2)   # the size of the new term
    assert rel(0.723332 * AU * (1 - 0.006772 ** 2), 1.0820e11, 1e-4) and rel(table['Venus'][0] * ARCSEC, 2.572e-7, 1e-3)
    assert rel(36525 / 224.701, 162.55, 1e-4)
    assert rel(36525 / 87.9691, 415.20, 1e-4)
    assert rel(table['Venus'][0], 0.05306, 1e-3) and rel(table['Venus'][1], 8.625, 1e-3)
    assert rel(table['Earth'][1], 3.839, 1e-3)
    # light: the Sun, Jupiter, strong fields, the shadow of Sagittarius A*
    sun = 4 * GM_SUN / (C ** 2 * R_SUN)
    assert rel(sun, 8.490e-6, 1e-4) and rel(sun / ARCSEC, 1.7512, 1e-4) and rel(sun / ARCSEC / 2, 0.8756, 1e-4)
    assert rel(4 * GM_JUPITER / (C ** 2 * R_JUPITER), 7.887e-8, 1e-3)
    assert rel(deflection(R_SUN / RS_SUN) / ARCSEC, 1.7512, 1e-4)
    assert rel(4 * GM_JUPITER / (C ** 2 * R_JUPITER) / ARCSEC * 1e3, 16.27, 1e-3)
    assert rel(math.degrees(deflection(7.0)), 21.07, 1e-3) and rel(math.degrees(2 / 7), 16.37, 1e-3)
    assert rel(math.degrees(deflection(3.0)), 98.51, 1e-3)
    assert close((1 - 1 / 1.5) / 1.5 ** 2, 4 / 27, 1e-15) and close(B_C ** 2, 27 / 4, 1e-12)
    shadow = 2 * B_C * rs_sgr / (8277 * PC)
    assert rel(shadow / ARCSEC * 1e6, 53.25, 1e-3) and rel(shadow, 2.582e-10, 1e-3)
    assert rel(2 * B_C * rs_sgr, 6.594e10, 1e-3) and rel(rs_sgr / (8277 * PC), 4.969e-11, 1e-3)
    assert rel(rs_sgr / (8277 * PC) / ARCSEC * 1e6, 10.25, 1e-3) and rel(2 * rs_sgr / (8277 * PC) / ARCSEC * 1e6, 20.5, 1e-3)
    # Kerr: a black hole of ten solar masses
    rs10 = 10 * RS_SUN
    for spin, rplus, hertz in ((0.9, 0.71794, 1012.7), (1.0, 0.5, 1615.6), (0.6, 0.9, 538.5)):
        a = spin * rs10 / 2
        rp = (rs10 + math.sqrt(rs10 ** 2 - 4 * a * a)) / 2
        om = a * C / (rs10 * rp)
        assert rel(rp / rs10, rplus, 1e-4) and rel(om / (2 * math.pi), hertz, 1e-4)
        assert rel(om, a * C / (rp * rp + a * a), 1e-12)
    assert close(0.6 / 2 / 0.9, 1 / 3, 1e-15) and rel(C / (3 * rs10), 3383.8, 1e-4)
    assert rel(rs10, 29.53e3, 1e-3) and rel(0.71794 * rs10, 21.20e3, 1e-3) and rel(0.62679 * C / rs10, 6362.7, 1e-4)
    assert rel((1 + math.sqrt(1 - 4 * 0.09 * 0.25)) / 2, 0.97697, 1e-5)
    # exercises: the clocks of the satellites, the radial distance, Jupiter, Venus
    grav = GM_EARTH * (1 / 6.371e6 - 1 / 2.6560e7) / C ** 2 * DAY * 1e6
    vel = GM_EARTH / 2.6560e7 / (2 * C ** 2) * DAY * 1e6
    assert rel(grav, 45.72, 1e-3) and rel(vel, 7.21, 1e-3) and rel(grav - vel, 38.5, 1e-3)
    assert rel(GM_EARTH * (1 / 6.371e6 - 1 / 2.6560e7) / C ** 2, 5.291e-10, 1e-3)
    assert rel(GM_EARTH / 2.6560e7 / (2 * C ** 2), 8.349e-11, 1e-3) and rel(C * (grav - vel) * 1e-6, 11.54e3, 1e-3)

    def length(r):
        return math.sqrt(r * (r - 1)) + math.log(math.sqrt(r) + math.sqrt(r - 1))
    assert rel(length(3) - length(2), 1.3001, 1e-4)
    n = 200000
    assert rel(sum(1 / math.sqrt(1 - 1 / (2 + (i + 0.5) / n)) for i in range(n)) / n, length(3) - length(2), 1e-9)
    return table


# ------------------------------------------------------------------ 2. figure 1: the potential and a rosette
P_ORBIT, E_ORBIT = 10.0, 0.4
L_ORBIT = P_ORBIT / math.sqrt(2 * P_ORBIT - 3 - E_ORBIT ** 2)
TURNS = 3


def orbit(turns, h=0.0005):
    """u(phi) from the perihelion on; returns the points and the angles of the perihelia."""
    def f(s):
        return (s[1], -s[0] + 1 / (2 * L_ORBIT ** 2) + 1.5 * s[0] ** 2)
    s, phi = ((1 + E_ORBIT) / P_ORBIT, 0.0), 0.0
    pts, peri = [(phi, s[0])], [0.0]
    while len(peri) <= turns:
        t = rk4(f, s, h)
        if s[1] > 0 >= t[1]:
            peri.append(phi + h * s[1] / (s[1] - t[1]))
        s, phi = t, phi + h
        pts.append((phi, s[0]))
    return pts, peri


def check_orbit():
    pts, peri = orbit(TURNS)
    exact = advance_exact(0.5, P_ORBIT, E_ORBIT)
    for a, b in zip(peri, peri[1:]):
        assert close(b - a - 2 * math.pi, exact, 1e-7)
    us = [u for _, u in pts]
    assert close(max(us), (1 + E_ORBIT) / P_ORBIT, 1e-9) and close(min(us), (1 - E_ORBIT) / P_ORBIT, 1e-7)
    # the same orbit from the energy equation: the three roots of the cubic add up to 1 / r_s
    u1, u2 = (1 - E_ORBIT) / P_ORBIT, (1 + E_ORBIT) / P_ORBIT
    u3 = 1 - u1 - u2
    assert close(u1 * u2 + u1 * u3 + u2 * u3, 1 / L_ORBIT ** 2, 1e-15)
    first = 6 * math.pi * 0.5 / P_ORBIT
    assert close(math.degrees(first), 54.0, 1e-9) and close(math.degrees(exact), 70.546, 1e-3)
    return pts, peri, exact


def fig_orbits(lang, pts, peri, exact, mercury):
    sr = lang == 'sr'
    b = [text(146, 30, 'ефективни потенцијал' if sr else 'the effective potential', WHITE, 13, 'middle', True),
         text(410, 30, 'орбита која се не затвара' if sr else 'an orbit that does not close', WHITE, 13, 'middle', True)]
    X0, SX, Y0, SY = 36, 16.0, 150, 1000.0

    def P(x, v):
        return (X0 + SX * (x - 1), Y0 - SY * v)
    b.append(line(P(1, 0), P(15.2, 0), GREY, 1))
    b.append(line(P(1, 0.1), P(1, -0.105), GREY, 1, '3 3'))
    b.append(text(P(15.2, 0)[0] - 2, P(0, 0)[1] - 7, 'r / r_{s}', GREY, 11, 'end'))
    b.append(text(6, P(0, 0.1)[1] - 2, 'V / c^{2}', GREY, 11))
    for x in (3, 6, 9, 12, 15):
        b.append(line(P(x, 0.003), P(x, -0.003), GREY, 1))
        b.append(text(P(x, 0)[0], P(0, 0)[1] + 14, str(x), GREY, 10, 'middle'))
    for v in (0.05, -0.05, -0.1):
        b.append(line(P(1, v), P(1.25, v), GREY, 1))
        b.append(text(P(1, 0)[0] - 4, P(0, v)[1] + 3.5, num(v, lang), GREY, 9.5, 'end'))
    b.append(text(P(1, 0)[0] - 4, P(0, 0)[1] + 3.5, '0', GREY, 9.5, 'end'))
    l3 = 2.3
    xs = [1 + i / 40 for i in range(569)]
    newton = [P(x, -1 / (2 * x) + l3 * l3 / (2 * x * x)) for x in xs if -0.105 <= -1 / (2 * x) + l3 * l3 / (2 * x * x) <= 0.1]
    b.append(polyline(newton, GREY, 1.1, '4 3'))
    for l, color in ((math.sqrt(3), PINK), (2.0, GOLD), (l3, BLUE)):
        b.append(polyline([P(x, potential(l, x)) for x in xs if -0.105 <= potential(l, x) <= 0.1], color, 2))
        inner, outer = circular(l)
        if outer - inner > 1e-9:
            b.append(dot(P(inner, potential(l, inner)), 3.4, color, color, BG))
        b.append(dot(P(outer, potential(l, outer)), 3.6, color, BG))
    lx, ly = 158, 66
    for k, (lab, color, dash) in enumerate((('ℓ = ' + num(l3, lang, 1), BLUE, None), ('ℓ = 2', GOLD, None),
                                            ('ℓ = √3', PINK, None),
                                            (('Њутн, ' if sr else 'Newton, ') + 'ℓ = ' + num(l3, lang, 1), GREY, '4 3'))):
        b.append(line((lx, ly + 16 * k - 3.5), (lx + 20, ly + 16 * k - 3.5), color, 1.1 if dash else 2, dash))
        b.append(text(lx + 26, ly + 16 * k, lab, color, 10.5))
    b.append(text(146, 268, '● стабилна кружна орбита   ○ нестабилна' if sr
                  else '● stable circular orbit   ○ unstable one', WHITE, 10.5, 'middle'))
    b.append(text(146, 286, 'ℓ = L / (r_{s}c);   ℓ = √3: последња стабилна, r = 3r_{s}' if sr
                  else 'ℓ = L / (r_{s}c);   ℓ = √3: the last stable one, r = 3r_{s}', PINK, 10.5, 'middle'))
    # right: the rosette
    cx, cy, sc = 410, 152, 5.3

    def Q(phi, u):
        return (cx + sc * math.cos(phi) / u, cy - sc * math.sin(phi) / u)
    b.append(text(410, 48, 'испрекидано: Њутнова елипса истих p и e' if sr
                  else 'dashed: Newton\'s ellipse of the same p and e', GREY, 10, 'middle'))
    newton = [Q(t, (1 + E_ORBIT * math.cos(t)) / P_ORBIT) for t in (i * math.pi / 180 for i in range(361))]
    b.append(polyline(newton, GREY, 1, '4 3'))
    b.append(polyline([Q(phi, u) for phi, u in pts[::20] + pts[-1:]], BLUE, 1.6))
    k = int(2.6 / 0.0005)                                   # an arrow head on the first arc
    b += arrow(Q(*pts[k]), Q(*pts[k + 300]), BLUE, 1.6, 7.0)
    b.append(ring((cx, cy), sc, PINK, 1.2, fill='#000000'))
    for k, ang in enumerate(peri):
        tip = Q(ang, (1 + E_ORBIT) / P_ORBIT)
        b.append(line(Q(ang, 1 / 1.6), tip, GOLD, 0.9, '2 3'))
        b.append(dot(tip, 3, GOLD, BG))
        lab = Q(ang + 0.42, 1 / 4.1)
        b.append(text(lab[0], lab[1] + 4, 'P_{%d}' % (k + 1), GOLD, 10, 'middle'))
    deg = math.degrees(exact)
    b.append(text(410, 268, ('p = 10r_{s},  e = ' + num(E_ORBIT, lang, 1) + ':  Δφ = ' + num(deg, lang, 1) + '°')
                  + (' по обиласку' if sr else ' per orbit'), GOLD, 10.5, 'middle'))
    b.append(text(410, 286, ('Меркур: ' if sr else 'Mercury: ') + num(mercury, lang, 4) + '″'
                  + (' по обиласку' if sr else ' per orbit'), GREY, 10.5, 'middle'))
    write('orbits', lang, b)
    return deg


# ------------------------------------------------------------------ 3. figure 2: light rays
def ray(b, h=0.0005, window=None):
    """A ray that comes from the left at the height b. Returns its points (x, y), its end ('out'
    or 'in') and the total angle swept (None if the ray was cut at the window)."""
    def f(s):
        return (s[1], -s[0] + 1.5 * s[0] ** 2)
    s, psi, pts = (0.0, 1 / b), 0.0, []
    while True:
        t = rk4(f, s, h)
        if t[0] >= 1.0:                                   # the horizon
            end = psi + h * (1.0 - s[0]) / (t[0] - s[0])
            pts.append((-math.cos(end), math.sin(end)))
            return pts, 'in', end
        if t[0] <= 0.0:                                   # back at infinity
            return pts, 'out', psi + h * s[0] / (s[0] - t[0])
        s, psi = t, psi + h
        x, y = -math.cos(psi) / s[0], math.sin(psi) / s[0]
        if window is None or (window[0] <= x <= window[1] and window[2] <= y <= window[3]):
            pts.append((x, y))
        elif pts and s[1] < 0:                            # it left the window on the way out
            pts.append((x, y))
            return pts, 'out', None


RAYS_OUT = (7.0, 6.0, 5.0, 4.0, 3.0)
RAYS_IN = (2.0, 1.0)
B_NEAR = 2.5985


def check_light():
    angles = {}
    for b in RAYS_OUT + (B_NEAR,):
        _, end, total = ray(b)
        assert end == 'out'
        d = total - math.pi
        assert close(d, deflection(b, 200000 if b == B_NEAR else 20000), 2e-5 if b == B_NEAR else 1e-6)
        angles[b] = math.degrees(d)
    for b in RAYS_IN:
        assert ray(b)[1] == 'in'
    assert B_C < B_NEAR < B_C + 5e-4 and angles[B_NEAR] > 360
    assert close(angles[7.0], 21.07, 5e-3) and close(angles[3.0], 98.51, 5e-3)
    return angles


def fig_light(lang, angles):
    sr = lang == 'sr'
    cx, cy, sc = 362, 178, 19.0
    win = (-(cx - 26) / sc, (537 - cx) / sc, -(317 - cy) / sc, (cy - 36) / sc)

    def P(p):
        return (cx + sc * p[0], cy - sc * p[1])
    b = [text(270, 24, 'светлост поред црне рупе' if sr else 'light past a black hole', WHITE, 13, 'middle', True)]
    b.append(line((26, cy), (cx - sc, cy), GREY, 0.8, '2 4'))
    for bb in RAYS_IN:
        pts, _, _ = ray(bb, window=win)
        b.append(polyline([P(p) for p in pts[::8] + pts[-1:]], PINK, 1.3))
    for bb in RAYS_OUT:
        pts, _, _ = ray(bb, window=win)
        b.append(polyline([P(p) for p in pts[::8] + pts[-1:]], BLUE, 1.4))
    pts, _, _ = ray(B_NEAR, window=win)
    b.append(polyline([P(p) for p in pts[::4] + pts[-1:]], GOLD, 1.5))
    b.append(ring((cx, cy), 1.5 * sc, GOLD, 1, '3 3'))
    b.append(ring((cx, cy), sc, WHITE, 1.4, fill='#000000'))
    b.append(text(6, 38, 'b / r_{s}', GREY, 10))
    for bb in RAYS_OUT + RAYS_IN:
        b.append(text(20, cy - sc * bb + 3.5, num(bb, lang, 0), BLUE if bb in RAYS_OUT else PINK, 9.5, 'end'))
    b.append(text(20, cy - sc * B_C + 3.5, 'b_{c}', GOLD, 9.5, 'end'))
    b.append(text(20, cy + 3.5, '0', GREY, 9.5, 'end'))
    # the deflection of every escaping ray, written above it where it comes in
    for bb in RAYS_OUT:
        b.append(text(60, cy - sc * bb - 4, 'δ = ' + num(angles[bb], lang, 1) + '°', BLUE, 9.5))
    x0 = 30
    b.append(text(x0, 222, 'b &gt; b_{c}: зрак одлази, скренут за δ' if sr
                  else 'b &gt; b_{c}: the ray escapes, turned by δ', BLUE, 10.5))
    b.append(text(x0, 240, 'b_{c} = (3√3/2) r_{s} ≈ ' + num(B_C, lang, 3) + ' r_{s}: зрак се намотава' if sr
                  else 'b_{c} = (3√3/2) r_{s} ≈ ' + num(B_C, lang, 3) + ' r_{s}: the ray winds', GOLD, 10.5))
    b.append(text(x0, 254, 'на кружницу r = 1,5 r_{s} (испрекидано)' if sr
                  else 'onto the circle r = 1.5 r_{s} (dashed)', GOLD, 10.5))
    b.append(text(x0, 272, 'b &lt; b_{c}: зрак завршава на хоризонту r = r_{s}' if sr
                  else 'b &lt; b_{c}: the ray ends on the horizon r = r_{s}', PINK, 10.5))
    b.append(text(x0, 296, 'златни зрак: b = ' + num(B_NEAR, lang, 4) + ' r_{s}, δ = ' + num(angles[B_NEAR], lang, 1) + '°' if sr
                  else 'the gold ray: b = ' + num(B_NEAR, lang, 4) + ' r_{s}, δ = ' + num(angles[B_NEAR], lang, 1) + '°',
                  GREY, 10))
    write('light', lang, b)


# ------------------------------------------------------------------ 4. figure 3: tides and Kerr's black hole
S_TIDE = 0.5
A_KERR = 0.45


def check_tide_kerr():
    along, across = math.cosh(math.sqrt(2) * S_TIDE), math.cos(S_TIDE)
    assert close(along, 1.2606, 5e-5) and close(across, 0.8776, 5e-5)
    assert close(along * across ** 2, 0.9708, 5e-5)
    for s in (0.05, 0.1):                                  # the volume: 1 - s^4 / 2 + ...
        assert close((math.cosh(math.sqrt(2) * s) * math.cos(s) ** 2 - 1) / s ** 4, -0.5, 5e-3)
    root = math.sqrt(1 - 4 * A_KERR ** 2)
    rp, rm = (1 + root) / 2, (1 - root) / 2
    assert close(rp, 0.71794, 5e-6) and close(rm, 0.28206, 5e-6) and close(rp * rm, A_KERR ** 2, 1e-15)
    for th in (0.0, 0.6, math.pi / 2):                     # the ergosurface: g_tt = 0, outside the horizon
        re = (1 + math.sqrt(1 - 4 * A_KERR ** 2 * math.cos(th) ** 2)) / 2
        assert close(re * re - re + A_KERR ** 2 * math.cos(th) ** 2, 0, 1e-15) and rp - 1e-15 <= re <= 1
    # the dragging rate on the horizon does not depend on the latitude
    for th in (0.3, 1.0, math.pi / 2):
        assert close(rp * A_KERR / ((rp * rp + A_KERR ** 2) ** 2), A_KERR / rp, 1e-12)
    return along, across, rp, rm


def fig_kerr(lang, along, across, rp, rm):
    sr = lang == 'sr'
    b = [text(138, 30, 'Шварцшилд: плима' if sr else 'Schwarzschild: the tide', WHITE, 13, 'middle', True),
         text(405, 30, 'Кер: пресек кроз осу' if sr else 'Kerr: a section through the axis', WHITE, 13, 'middle', True)]
    # left: a ring of dust in free fall; the mass is below
    cx, cy, r0 = 128, 152, 62.0
    b.append(ring((cx, cy), r0, GREY, 1, '4 3'))
    ell = [(cx + r0 * across * math.cos(t), cy - r0 * along * math.sin(t)) for t in (i * math.pi / 90 for i in range(181))]
    b.append(polyline(ell, BLUE, 1.8))
    for k in range(12):
        t = k * math.pi / 6
        p = (cx + r0 * math.cos(t), cy - r0 * math.sin(t))
        q = (cx + r0 * across * math.cos(t), cy - r0 * along * math.sin(t))
        if math.hypot(q[0] - p[0], q[1] - p[1]) > 5:
            b += arrow(p, q, GOLD, 1.2, 4.5)
        b.append(dot(p, 2, GREY))
        b.append(dot(q, 2.6, BLUE, BG))
    b.append(dot((cx, cy), 2.2, WHITE))
    b.append(text(cx + 8, cy - r0 * along - 6, '+2κ', GOLD, 11))
    b.append(text(cx + r0 + 6, cy + 4, '−κ', GOLD, 11))
    b += arrow((232, 108), (232, 196), GREY, 1.2, 6)
    b.append(text(232, 212, 'M', GREY, 11, 'middle'))
    b.append(text(232, 100, 'r', GREY, 11, 'middle'))
    b.append(text(138, 268, ('√κ · cτ = ' + num(S_TIDE, lang, 1) + ':   ×' + num(along, lang) + (' дуж r,   ×' if sr else ' along r,   ×')
                             + num(across, lang) + (' попречно' if sr else ' across')), BLUE, 10.5, 'middle'))
    b.append(text(138, 286, ('запремина ×' if sr else 'the volume ×') + num(along * across ** 2, lang, 3)
                  + (': без промене до реда τ^{2}' if sr else ': no change to the order τ^{2}'), GREY, 10.5, 'middle'))
    # right: Kerr, a = 0.45 r_s
    kx, ky, sc = 405, 152, 86.0
    a = A_KERR

    def K(r, th):
        return (kx + sc * math.sqrt(r * r + a * a) * math.sin(th), ky - sc * r * math.cos(th))
    ts = [i * math.pi / 180 for i in range(361)]
    ergo = [K((1 + math.sqrt(1 - 4 * a * a * math.cos(t) ** 2)) / 2, t) for t in ts]
    b.append(polyline(ergo, GOLD, 1.6, fill=GOLD, fill_opacity=0.16))
    b.append(polyline([K(rp, t) for t in ts], PINK, 1.8, fill='#000000'))
    b.append(polyline([K(rm, t) for t in ts], PURPLE, 1.3, '4 3'))
    b.append(line((kx, ky - 96), (kx, ky + 80), GREY, 0.9, '2 4'))
    b.append(line(K(0, -math.pi / 2), K(0, math.pi / 2), GREY, 1))
    for sgn in (-1, 1):
        b.append(dot(K(0, sgn * math.pi / 2), 3, WHITE))
    # the sense of the rotation: an arc around the axis
    arc = [(kx + 13 * math.cos(t), ky - 86 + 4.5 * math.sin(t)) for t in (math.radians(d) for d in range(200, 521, 8))]
    b.append(polyline(arc[:-2], GREY, 1.1))
    b += arrow(arc[-4], arc[-1], GREY, 1.1, 5)
    # labels with leaders
    pe = K((1 + math.sqrt(1 - 4 * a * a * math.cos(1.05) ** 2)) / 2, 1.05)
    b.append(line(pe, (pe[0] + 14, pe[1] - 22), GOLD, 0.8))
    b.append(text(pe[0] + 16, pe[1] - 26, 'ергоповрш' if sr else 'the ergosurface', GOLD, 10.5, 'middle'))
    ph = K(rp, -0.75)
    b.append(line(ph, (ph[0] - 16, ph[1] - 26), PINK, 0.8))
    b.append(text(ph[0] - 18, ph[1] - 30, 'хоризонт r_{+}' if sr else 'the horizon r_{+}', PINK, 10.5, 'middle'))
    pi_ = K(rm, math.pi + 0.5)
    b.append(line(pi_, (pi_[0] - 40, ky + 84), PURPLE, 0.8))
    b.append(text(pi_[0] - 42, ky + 96, 'унутрашњи хоризонт r_{−}' if sr else 'the inner horizon r_{−}', PURPLE, 10.5, 'middle'))
    pr = K(0, math.pi / 2)
    b.append(line(pr, (pr[0] + 44, ky + 84), WHITE, 0.8))
    b.append(text(pr[0] + 52, ky + 96, 'прстен, r = 0' if sr else 'the ring, r = 0', WHITE, 10.5, 'middle'))
    b.append(text(405, 268, 'a = ' + num(a, lang) + ' r_{s}:   r_{+} = ' + num(rp, lang, 3) + ' r_{s},   r_{−} = ' + num(rm, lang, 3)
                  + ' r_{s}', PINK, 10.5, 'middle'))
    b.append(text(405, 286, 'у златној области ништа не може да мирује' if sr
                  else 'in the gold region nothing can stand still', GOLD, 10.5, 'middle'))
    write('kerr', lang, b)


if __name__ == '__main__':
    check_curvature()
    table = check_numbers()
    pts, peri, exact = check_orbit()
    angles = check_light()
    along, across, rp, rm = check_tide_kerr()
    for lang in ('en', 'sr'):
        deg = fig_orbits(lang, pts, peri, exact, table['Mercury'][0])
        fig_light(lang, angles)
        fig_kerr(lang, along, across, rp, rm)
    print(f'figures written to {OUT}; rosette: {deg:.2f} degrees per orbit (first order 54.00); deflections: '
          + ', '.join(f'b = {k}: {v:.2f}' for k, v in angles.items())
          + f'; tide: x{along:.4f} along, x{across:.4f} across; Kerr: r+ = {rp:.5f}, r- = {rm:.5f}')
