#!/usr/bin/env python3
"""Figures of lesson `tensor_calculus_examples` (tensor calculus by examples).

  tensor_rotating_frame   a free particle in the inertial frame (a straight line) and the same motion
                          in the rotating frame, integrated from the geodesic equation with the
                          Christoffel symbols and compared with the rotated straight line; at one
                          point the centrifugal and the Coriolis acceleration
  tensor_tidal_field      a ring of free particles in Schwarzschild's field (Jacobi's equation:
                          stretched by cosh along the radius, squeezed by cos across it) next to
                          the same ring in a gravitational wave of the polarization +

The script also recomputes, by automatic differentiation, the Christoffel symbols, the Riemann and
Ricci tensors and the scalars of the five metrics of the page (the rotating frame, Rindler's frame,
Schwarzschild, the flat expanding universe, a plane wave), and checks every number of the text.

Usage: python3 figures/tensor_examples.py <out_dir>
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

G_N = 6.67430e-11          # m^3 kg^-1 s^-2
C = 299792458.0            # m/s
AU = 1.495978707e11        # m
LY = C * 365.25 * 86400    # m
MPC = 3.0856775814913673e22
GYR = 1e9 * 365.25 * 86400
M_PROTON = 1.67262192e-27


# ------------------------------------------------------------------ drawing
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


def ring(p, rx, ry, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <ellipse cx="{p[0]:.2f}" cy="{p[1]:.2f}" rx="{rx:.2f}" ry="{ry:.2f}" fill="none" '
            f'stroke="{color}" stroke-width="{width}"{extra}/>')


def poly(pts, color, width, dash=None, opacity=None, fill='none'):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return ('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
            + f'" fill="{fill}" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
              f'stroke-linejoin="round"{extra}/>')


def arrow(p, q, color, width, head=6.0):
    """A segment from p to q with a filled head at q."""
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    ux, uy = dx / n, dy / n
    base = (q[0] - head * ux, q[1] - head * uy)
    left = (base[0] - 0.45 * head * uy, base[1] + 0.45 * head * ux)
    right = (base[0] + 0.45 * head * uy, base[1] - 0.45 * head * ux)
    return [line(p, base, color, width), poly([q, left, right, q], color, 0.6, fill=color)]


def check_labels(name, lang):
    """Every label stays inside the viewBox (width estimated at 0.52 em per character, 0.56 em in bold)."""
    for x, y, s, size, anchor, bold in LABELS:
        plain = re.sub(r'[\^_]\{([^}]*)\}', r'\1', s)
        w = (0.56 if bold else 0.52) * size * len(plain)
        x0 = x - w if anchor == 'end' else (x - w / 2 if anchor == 'middle' else x)
        assert 4 <= x0 and x0 + w <= W - 4 and size <= y <= H - 4, (name, lang, s, x0, x0 + w, y)


def write(name, lang, body):
    check_labels(name, lang)
    LABELS.clear()
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def num(x, digits, lang):
    s = f'{x:.{digits}f}'.replace('-', '−')
    return s.replace('.', ',') if lang == 'sr' else s


def close(a, b, tol):
    return abs(a - b) <= tol


def rel(a, b, tol):
    return abs(a - b) <= tol * abs(b)


# ------------------------------------------------------------------ curvature by automatic differentiation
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


def jpow(a, p):
    return a.fn(a.v ** p, p * a.v ** (p - 1), p * (p - 1) * a.v ** (p - 2))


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
    Christoffel symbols gam[k][i][j], the Riemann tensor with all indices down,
    riem[l][k][i][j] = g(e_l, R(e_i, e_j) e_k), the mixed one up[l][k][i][j] = R^l_{kij}, the Ricci
    tensor ric[k][j] = R^i_{kij}, the scalar curvature and Kretschmann's scalar."""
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
    up1 = [[[[sum(gi[l][r] * riem[r][k][i][j] for r in R) for j in R] for i in R] for k in R] for l in R]
    ric = [[sum(up1[i][k][i][j] for i in R) for j in R] for k in R]
    scal = sum(gi[k][j] * ric[k][j] for k in R for j in R)
    full = riem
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
                            tot += gi[idx[pos]][e] * full[j[0]][j[1]][j[2]][j[3]]
                        new[a][b][c][d] = tot
        full = new
    kret = sum(riem[a][b][c][d] * full[a][b][c][d] for a in R for b in R for c in R for d in R)
    return dict(g=g, ginv=gi, gam=gam, riem=riem, up=up1, ricci=ric, scalar=scal, kretschmann=kret)


def nonzero(gam, tol=1e-12):
    n = len(gam)
    return {(k, i, j): gam[k][i][j] for k in range(n) for i in range(n) for j in range(i, n)
            if abs(gam[k][i][j]) > tol}


def maxabs4(t):
    return max(abs(x) for a in t for b in a for c in b for x in c)


# ------------------------------------------------------------------ the five metrics
def rotating(c, om):
    """Coordinates (t, r, phi, z)."""
    def metric(X):
        r = X[1]
        return [[-(c * c - om * om * r * r), 0, om * r * r, 0], [0, 1, 0, 0],
                [om * r * r, 0, r * r, 0], [0, 0, 0, 1]]
    return metric


def rindler(c, g):
    """Coordinates (t, x, y, z)."""
    def metric(X):
        nn = 1 + g * X[1] / c ** 2
        return [[-(c * c) * nn * nn, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    return metric


def schwarzschild(c, rs):
    """Coordinates (t, r, theta, phi), with t in seconds."""
    def metric(X):
        r, th = X[1], X[2]
        a = 1 - rs / r
        return [[-(c * c) * a, 0, 0, 0], [0, 1 / a, 0, 0], [0, 0, r * r, 0], [0, 0, 0, r * r * jsin(th) ** 2]]
    return metric


def flrw(c, p):
    """Coordinates (t, x, y, z); the scale factor is a = t^p."""
    def metric(X):
        a2 = jpow(X[0], 2 * p)
        return [[-(c * c), 0, 0, 0], [0, a2, 0, 0], [0, 0, a2, 0], [0, 0, 0, a2]]
    return metric


def wave(c, eps, om):
    """Coordinates (t, x, y, z); h = eps sin(om (t - z/c))."""
    def metric(X):
        h = eps * jsin(om * (X[0] - X[3] / c))
        return [[-(c * c), 0, 0, 0], [0, 1 + h, 0, 0], [0, 0, 1 - h, 0], [0, 0, 0, 1]]
    return metric


def check_metrics():
    # --- the rotating frame: five symbols, no curvature; the speed of light drops out of the symbols
    for c in (1.0, 3.0):
        om, r = 0.7, 1.3
        cv = curvature(rotating(c, om), [0.4, r, 0.9, -0.2])
        want = {(1, 0, 0): -om * om * r, (1, 0, 2): -om * r, (1, 2, 2): -r, (2, 0, 1): om / r, (2, 1, 2): 1 / r}
        got = nonzero(cv['gam'])
        assert set(got) == set(want), got
        assert all(close(got[k], want[k], 1e-12) for k in want)
        assert maxabs4(cv['riem']) < 1e-12
        gi = cv['ginv']
        assert close(gi[0][0], -1 / c ** 2, 1e-12) and close(gi[0][2], om / c ** 2, 1e-12)
        assert close(gi[2][2], 1 / r ** 2 - om ** 2 / c ** 2, 1e-12)
    # --- Rindler: two symbols, no curvature
    c, g, x = 2.0, 0.9, 0.6
    cv = curvature(rindler(c, g), [0.3, x, 0.1, 0.2])
    nn = 1 + g * x / c ** 2
    got = nonzero(cv['gam'])
    assert set(got) == {(1, 0, 0), (0, 0, 1)}
    assert close(got[(1, 0, 0)], g * nn, 1e-12) and close(got[(0, 0, 1)], g / c ** 2 / nn, 1e-12)
    assert maxabs4(cv['riem']) < 1e-12
    # --- Schwarzschild with t in seconds: nine symbols, the tides, Ricci zero, Kretschmann
    c, rs, r, th = 1.7, 1.0, 3.2, 0.8
    cv = curvature(schwarzschild(c, rs), [0.0, r, th, 0.5])
    a = 1 - rs / r
    want = {(1, 0, 0): c * c * a * rs / (2 * r * r), (0, 0, 1): rs / (2 * r * r * a),
            (1, 1, 1): -rs / (2 * r * r * a), (1, 2, 2): -(r - rs), (1, 3, 3): -(r - rs) * math.sin(th) ** 2,
            (2, 1, 2): 1 / r, (2, 3, 3): -math.sin(th) * math.cos(th), (3, 1, 3): 1 / r,
            (3, 2, 3): math.cos(th) / math.sin(th)}
    got = nonzero(cv['gam'])
    assert set(got) == set(want), got
    assert all(close(got[k], want[k], 1e-12) for k in want)
    kappa = rs / (2 * r ** 3)
    assert close(cv['up'][1][0][1][0], -c * c * rs * a / r ** 3, 1e-12)          # R^r_trt
    assert close(cv['up'][2][0][2][0], c * c * rs * a / (2 * r ** 3), 1e-12)     # R^theta_t theta t
    assert close(cv['riem'][0][1][0][1] / (c * c * a * (1 / a)), -2 * kappa, 1e-12)
    assert close(cv['riem'][0][2][0][2] / (c * c * a * r * r), kappa, 1e-12)
    assert close(cv['riem'][1][2][1][2] / (r * r / a), -kappa, 1e-12)
    assert close(cv['riem'][2][3][2][3] / (r ** 4 * math.sin(th) ** 2), 2 * kappa, 1e-12)
    assert max(abs(v) for row in cv['ricci'] for v in row) < 1e-12
    assert rel(cv['kretschmann'], 12 * rs ** 2 / r ** 6, 1e-10) and rel(cv['kretschmann'], 48 * kappa ** 2, 1e-10)
    # --- the flat expanding universe, a = t^p
    for p in (2 / 3, 1 / 2, 1.3):
        c, t = 1.9, 2.3
        cv = curvature(flrw(c, p), [t, 0.1, 0.2, 0.3])
        a, a1, a2 = t ** p, p * t ** (p - 1), p * (p - 1) * t ** (p - 2)
        got = nonzero(cv['gam'])
        assert set(got) == {(0, 1, 1), (0, 2, 2), (0, 3, 3), (1, 0, 1), (2, 0, 2), (3, 0, 3)}
        assert close(got[(0, 1, 1)], a * a1 / c ** 2, 1e-12) and close(got[(1, 0, 1)], a1 / a, 1e-12)
        assert close(cv['up'][0][1][0][1], a * a2 / c ** 2, 1e-12)               # R^t_xtx
        assert close(cv['up'][1][0][1][0], -a2 / a, 1e-12)                        # R^x_txt
        assert close(cv['up'][2][1][2][1], a1 ** 2 / c ** 2, 1e-12)              # R^y_xyx
        assert close(cv['ricci'][0][0], -3 * a2 / a, 1e-12)
        assert close(cv['ricci'][1][1], (a * a2 + 2 * a1 ** 2) / c ** 2, 1e-12)
        assert close(cv['scalar'], 6 * (a2 / a + a1 ** 2 / a ** 2) / c ** 2, 1e-12)
        gtt = cv['ricci'][0][0] - 0.5 * cv['scalar'] * (-c * c)
        gxx = cv['ricci'][1][1] - 0.5 * cv['scalar'] * a * a
        assert close(gtt, 3 * a1 ** 2 / a ** 2, 1e-12)
        assert close(gxx, -(2 * a * a2 + a1 ** 2) / c ** 2, 1e-12)
        if p == 2 / 3:
            assert close(a1 / a, 2 / (3 * t), 1e-12) and close(a2 / a, -2 / (9 * t * t), 1e-12)
            assert close(gxx, 0, 1e-12)                                           # dust: no pressure
            assert close(cv['scalar'], 4 / (3 * c * c * t * t), 1e-12)
        if p == 1 / 2:
            assert close(cv['scalar'], 0, 1e-12)                                  # radiation: R = 0
    # --- the plane wave: the exact component and its linear part
    c, om = 1.3, 2.1
    for eps in (1e-1, 1e-3, 1e-5):
        t, z = 0.37, 0.11
        cv = curvature(wave(c, eps, om), [t, 0.2, -0.4, z])
        ph = om * (t - z / c)
        h, h1, h2 = eps * math.sin(ph), eps * om * math.cos(ph), -eps * om ** 2 * math.sin(ph)
        exact = -h2 / 2 + h1 ** 2 / (4 * (1 + h))
        assert close(cv['riem'][0][1][0][1], exact, 1e-12)                        # R_txtx
        assert close(cv['riem'][0][2][0][2], h2 / 2 + h1 ** 2 / (4 * (1 - h)), 1e-12)   # R_tyty
        assert abs(cv['riem'][0][1][0][1] + h2 / 2) <= h1 ** 2 / 2
        assert close(cv['up'][1][0][1][0], exact / (1 + h), 1e-12)                # R^x_txt
        rtt = h * h2 / (1 - h * h) + h1 ** 2 * (1 + h * h) / (2 * (1 - h * h) ** 2)
        assert close(cv['ricci'][0][0], rtt, 1e-12) and abs(rtt) < 6 * eps ** 2
        assert all(abs(cv['gam'][i][0][0]) < 1e-15 for i in range(4))             # rest stays rest
        assert abs(cv['scalar']) < 12 * eps ** 2 * om ** 2 / c ** 2               # no term of the first order
        assert cv['kretschmann'] < 60 * eps ** 3 * om ** 4 / c ** 4 + 1e-13      # no term of the order eps^2


# ------------------------------------------------------------------ the geodesic of the rotating frame
OMEGA = 2.0
X0, Y0, U0, V0 = -0.9, 0.3, 1.0, 0.0
T_END = 1.8
T_FORCE = 0.15


def inertial(t):
    return X0 + U0 * t, Y0 + V0 * t


def to_rotating(t, X, Y):
    c, s = math.cos(OMEGA * t), math.sin(OMEGA * t)
    return c * X + s * Y, -s * X + c * Y


def geodesic_rhs(state):
    """(r, phi, r', phi') along a geodesic of the rotating frame, with the Christoffel symbols."""
    r, ph, r1, p1 = state
    g_r_tt, g_r_tp, g_r_pp = -OMEGA ** 2 * r, -OMEGA * r, -r
    g_p_tr, g_p_rp = OMEGA / r, 1 / r
    r2 = -g_r_tt - 2 * g_r_tp * p1 - g_r_pp * p1 * p1
    p2 = -2 * g_p_tr * r1 - 2 * g_p_rp * r1 * p1
    return (r1, p1, r2, p2)


def rk4(f, s, h):
    k1 = f(s)
    k2 = f(tuple(s[i] + h / 2 * k1[i] for i in range(len(s))))
    k3 = f(tuple(s[i] + h / 2 * k2[i] for i in range(len(s))))
    k4 = f(tuple(s[i] + h * k3[i] for i in range(len(s))))
    return tuple(s[i] + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(len(s)))


def rotating_path(n=3600):
    """Integrates the geodesic equation and compares every point with the rotated straight line."""
    x, y = to_rotating(0.0, X0, Y0)
    r, ph = math.hypot(x, y), math.atan2(y, x)
    # initial velocity in the rotating frame: v = V - omega J x
    vx, vy = U0 + OMEGA * y, V0 - OMEGA * x
    r1 = (x * vx + y * vy) / r
    p1 = (x * vy - y * vx) / r ** 2
    s = (r, ph, r1, p1)
    h = T_END / n
    pts = [(x, y)]
    energy0 = 0.5 * (r1 ** 2 + r ** 2 * p1 ** 2) - 0.5 * OMEGA ** 2 * r ** 2
    moment0 = r ** 2 * (p1 + OMEGA)
    for k in range(1, n + 1):
        s = rk4(geodesic_rhs, s, h)
        px, py = s[0] * math.cos(s[1]), s[0] * math.sin(s[1])
        ex, ey = to_rotating(k * h, *inertial(k * h))
        assert math.hypot(px - ex, py - ey) < 1e-9, (k, px - ex, py - ey)
        en = 0.5 * (s[2] ** 2 + s[0] ** 2 * s[3] ** 2) - 0.5 * OMEGA ** 2 * s[0] ** 2
        assert close(en, energy0, 1e-9) and close(s[0] ** 2 * (s[3] + OMEGA), moment0, 1e-9)
        pts.append((px, py))
    assert close(moment0, X0 * V0 - Y0 * U0, 1e-12)               # the angular momentum of the inertial frame
    assert close(energy0, 0.5 * (U0 ** 2 + V0 ** 2) - OMEGA * (X0 * V0 - Y0 * U0), 1e-12)
    return pts


def rotating_forces(t):
    """Position, velocity, centrifugal and Coriolis acceleration in the rotating frame at time t."""
    X, Y = inertial(t)
    x, y = to_rotating(t, X, Y)
    c, s = math.cos(OMEGA * t), math.sin(OMEGA * t)
    vx = c * U0 + s * V0 + OMEGA * y
    vy = -s * U0 + c * V0 - OMEGA * x
    cen = (OMEGA ** 2 * x, OMEGA ** 2 * y)
    cor = (2 * OMEGA * vy, -2 * OMEGA * vx)
    # the sum is the second derivative of the position, by a central difference
    e = 1e-4
    xa, ya = to_rotating(t - e, *inertial(t - e))
    xb, yb = to_rotating(t + e, *inertial(t + e))
    ax, ay = (xa - 2 * x + xb) / e ** 2, (ya - 2 * y + yb) / e ** 2
    assert close(ax, cen[0] + cor[0], 1e-5) and close(ay, cen[1] + cor[1], 1e-5)
    return (x, y), (vx, vy), cen, cor


# ------------------------------------------------------------------ the numbers of the text
def check_numbers():
    # --- the rotating Earth and a centrifuge
    om_e = 2 * PI / 86164.0905
    assert rel(om_e, 7.2921e-5, 1e-5)
    r_eq = 6.378137e6
    assert rel(om_e ** 2 * r_eq, 0.03392, 1e-3) and rel(om_e ** 2 * r_eq / 9.780, 0.00347, 2e-3)
    assert rel(om_e * r_eq, 465.1, 1e-3)
    assert rel(C / om_e, 4.111e12, 1e-3) and rel(C / om_e / AU, 27.48, 1e-3)
    assert rel(2 * om_e * 250.0, 0.03646, 1e-3)                  # an aircraft flying east at 250 m/s
    assert rel((om_e + 250.0 / r_eq) ** 2 * r_eq - om_e ** 2 * r_eq, 0.03646 + 250.0 ** 2 / r_eq, 1e-3)
    assert rel(250.0 ** 2 / r_eq, 0.0098, 1e-2)
    om_c = 15000 * 2 * PI / 60
    assert rel(om_c, 1570.8, 1e-4) and rel(om_c ** 2 * 0.08, 1.974e5, 1e-3)
    assert rel(om_c ** 2 * 0.08 / 9.80665, 20130, 1e-3) and rel(om_c * 0.08, 125.7, 1e-3)
    assert rel(C / om_c, 1.9085e5, 1e-3) and rel(2 * om_c * 1e-3, 3.14, 1e-2)
    assert rel((om_c * 0.08 / C) ** 2, 1.76e-13, 1e-2)
    assert rel((3.986004418e14 / om_e ** 2) ** (1 / 3), 4.2164e7, 1e-4)      # the geostationary radius
    assert rel(C * 0.033 / (2 * PI), 1.5746e6, 1e-3)                      # the light cylinder of a 33 ms pulsar
    # --- exercise: a circle in the rotating frame run at -2 omega needs the inward force m omega^2 r
    om, r = 0.7, 1.3
    assert close(om ** 2 * r + 2 * om * r * (-2 * om) + r * (2 * om) ** 2, om ** 2 * r, 1e-15)
    # --- a body at rest in the inertial frame: the three terms of the radial equation
    om, r = 0.7, 1.3
    assert close(om ** 2 * r + 2 * om * r * (-om) + r * om ** 2, 0, 1e-15)
    # --- Rindler
    g = 9.80665
    assert rel(C ** 2 / g, 9.165e15, 1e-3) and rel(C ** 2 / g / LY, 0.9687, 1e-3)
    assert rel(g * 22.5 / C ** 2, 2.455e-15, 1e-3)
    s = g * 1.0 / C
    assert rel(s, 3.271e-8, 1e-3) and rel(5 * s * s / 12, 4.46e-16, 1e-2)
    for sv in (0.3, 1.1):                                        # N = N0 / cosh s solves the geodesic equation
        e = 1e-4
        f = lambda u: 1 / math.cosh(u)
        d1 = (f(sv + e) - f(sv - e)) / (2 * e)
        d2 = (f(sv + e) - 2 * f(sv) + f(sv - e)) / e ** 2
        assert close(d2, -f(sv) + 2 * d1 ** 2 / f(sv), 1e-6)
    # --- Schwarzschild: the Earth and the Sun
    gm_e, r_e = 3.986004418e14, 6.371e6
    gm_s, r_s = 1.32712440018e20, 6.957e8
    assert rel(gm_e / r_e ** 2, 9.820, 1e-3) and rel(gm_s / r_s ** 2, 274.2, 1e-3)
    rs_e, rs_s = 2 * gm_e / C ** 2, 2 * gm_s / C ** 2
    assert rel(rs_e, 8.870e-3, 1e-3) and rel(rs_s, 2953.3, 1e-4)
    assert rel(rs_e / r_e, 1.392e-9, 1e-3) and rel(rs_s / r_s, 4.245e-6, 1e-3)
    assert rel(2 * gm_e / r_e ** 3, 3.083e-6, 1e-3) and rel(2 * gm_e / r_e ** 3 * 2.0, 6.17e-6, 1e-3)
    assert rel(2 * gm_s / r_s ** 3, 7.883e-7, 1e-3)
    k_e = 48 * gm_e ** 2 / (C ** 4 * r_e ** 6)
    k_s = 48 * gm_s ** 2 / (C ** 4 * r_s ** 6)
    assert rel(k_e, 1.412e-44, 2e-3) and rel(k_s, 9.23e-46, 2e-3) and rel(k_e / k_s, 15.3, 1e-2)
    rho_e = gm_e / G_N / (4 * PI / 3 * r_e ** 3)
    rho_s = gm_s / G_N / (4 * PI / 3 * r_s ** 3)
    assert rel(rho_e, 5513, 1e-3) and rel(rho_s, 1410, 2e-3) and rel((rho_e / rho_s) ** 2, k_e / k_s, 1e-9)
    assert rel(math.sqrt(k_e / 48), 4 * PI / 3 * G_N * rho_e / C ** 2, 1e-9)
    assert rel(k_e ** -0.25, 9.17e10, 2e-3)                      # the length scale of the curvature at the Earth
    assert rel(C ** 2 / rs_s ** 2, 1.0305e10, 1e-3)              # the tide 2GM/r^3 at the horizon of a solar mass
    assert rel(12 / rs_s ** 4, 1.577e-13, 2e-3)
    assert rel(12 / 1.269e10 ** 4, 4.63e-40, 2e-3)               # the horizon of Sagittarius A*
    assert rel((1.269e10 / rs_s) ** 4, 3.41e26, 1e-2)
    # --- the flat expanding universe
    h0 = 70e3 / MPC
    assert rel(h0, 2.2685e-18, 1e-4)
    rho_c = 3 * h0 ** 2 / (8 * PI * G_N)
    assert rel(rho_c, 9.204e-27, 1e-3) and rel(rho_c / M_PROTON, 5.50, 2e-3)
    t0 = 2 / (3 * h0)
    assert rel(t0 / GYR, 9.31, 1e-3) and rel(1 / (6 * PI * G_N * t0 ** 2), rho_c, 1e-12)
    assert rel(4 / (3 * C ** 2 * t0 ** 2), 3 * h0 ** 2 / C ** 2, 1e-12)
    assert rel(3 * h0 ** 2 / C ** 2, 1.718e-52, 1e-3) and rel((3 * h0 ** 2 / C ** 2) ** -0.5 / LY / 1e9, 8.06, 2e-3)
    assert close(2 * (-2 / 9) + (2 / 3) ** 2, 0, 1e-15)
    # radiation, a = t^(1/2): H = 1/(2t), a''/a = -1/(4t^2), R = 0, rho = 3/(32 pi G t^2)
    assert close(-1 / 4 + (1 / 2) ** 2, 0, 1e-15) and close(3 * (1 / 2) ** 2 / 8, 3 / 32, 1e-15)
    # --- a gravitational wave
    assert rel(1e-20 * 2.5e9 / 2, 1.25e-11, 1e-12)
    hh, arm, freq = 1e-21, 4000.0, 100.0
    assert rel(hh * arm / 2, 2e-18, 1e-12) and rel(0.84e-15 / (hh * arm / 2), 420, 1e-9)
    om = 2 * PI * freq
    assert rel(0.5 * om ** 2 * hh, 1.974e-16, 1e-3) and rel(0.5 * om ** 2 * hh * arm, 7.90e-13, 1e-3)
    assert rel(0.5 * om ** 2 * hh / C ** 2, 2.196e-33, 1e-3)
    assert rel(0.5 * om ** 2 * hh / (2 * gm_e / r_e ** 3), 6.40e-11, 2e-3)
    # --- the figure of the tides: Jacobi's equation in a constant tidal field
    s = S_TIDE
    assert rel(math.cosh(math.sqrt(2) * s), 1.2094, 1e-3) and rel(math.cos(s), 0.9004, 1e-3)
    assert close(math.cosh(math.sqrt(2) * s) * math.cos(s) ** 2, 1 - s ** 4 / 2, 2e-3)


S_TIDE = 0.45
H_WAVE = 0.4


# ------------------------------------------------------------------ figure 1
T1 = {
    'en': dict(title='A free particle: straight in one frame, curved in the other',
               left='inertial frame: Γ = 0', right='rotating frame: Γ ≠ 0',
               cen='centrifugal ω^{2}r', cor='Coriolis 2ωv',
               foot='the same geodesic; the Riemann tensor is zero in both frames', turn='ω'),
    'sr': dict(title='Слободна честица: права у једном систему, крива у другом',
               left='инерцијални систем: Γ = 0', right='ротирајући систем: Γ ≠ 0',
               cen='центрифугално ω^{2}r', cor='Кориолисово 2ωv',
               foot='иста геодезијска; Риманов тензор је нула у оба система', turn='ω'),
}


def fig_rotating(lang):
    t = T1[lang]
    b = []
    pts = rotating_path()
    b.append(text(270, 26, t['title'], WHITE, 14, 'middle', True))
    rad = 100.0
    for cx, lab, col in ((140.0, t['left'], BLUE), (400.0, t['right'], PINK)):
        cy = 162.0
        b.append(ring((cx, cy), rad, rad, GREY, 1.0, opacity=0.6))
        b.append(dot((cx, cy), 2.2, GREY))
        b.append(text(cx, 50, lab, col, 12, 'middle'))
    P = lambda cx, p: (cx + rad * p[0], 162.0 - rad * p[1])
    # left: the straight line with dots at equal times
    b.append(line(P(140.0, inertial(0.0)), P(140.0, inertial(T_END)), BLUE, 2.0))
    marks = [T_END * k / 6 for k in range(7)]
    for tm in marks:
        b.append(dot(P(140.0, inertial(tm)), 3.0, WHITE))
    b += arrow(P(140.0, inertial(T_END - 0.12)), P(140.0, inertial(T_END + 0.02)), BLUE, 2.0, head=7)
    # the turning of the disc, an arc with an arrow (counter-clockwise)
    arc = [(140.0 + 112 * math.cos(a), 162.0 - 112 * math.sin(a)) for a in [PI * 1.14 + k * 0.012 for k in range(31)]]
    b.append(poly(arc, GOLD, 1.4))
    b += arrow(arc[-3], arc[-1], GOLD, 1.4, head=6)
    b.append(text(arc[15][0] - 8, arc[15][1] + 12, t['turn'], GOLD, 13, 'end'))
    # right: the integrated geodesic
    b.append(poly([P(400.0, p) for p in pts[::12]], PINK, 2.0))
    n = len(pts) - 1
    for tm in marks:
        b.append(dot(P(400.0, pts[round(tm / T_END * n)]), 3.0, WHITE))
    # the two accelerations at one point
    pos, vel, cen, cor = rotating_forces(T_FORCE)
    scale = 8.0
    p0 = P(400.0, pos)
    b += arrow(p0, (p0[0] + scale * cen[0], p0[1] - scale * cen[1]), GOLD, 1.8)
    b += arrow(p0, (p0[0] + scale * cor[0], p0[1] - scale * cor[1]), PURPLE, 1.8)
    b.append(text(292, 288, t['cen'], GOLD, 12))
    b.append(text(508, 288, t['cor'], PURPLE, 12, 'end'))
    b.append(text(270, 308, t['foot'], GREY, 11, 'middle'))
    write('tensor_rotating_frame', lang, b)
    return pos, vel, cen, cor


# ------------------------------------------------------------------ figure 2
T2 = {
    'en': dict(title='True curvature: a ring of free particles is deformed',
               left='Schwarzschild: the tide', right='gravitational wave, +',
               mass='towards the mass', sumL='2κ − κ − κ = 0', sumR='½ḧ − ½ḧ + 0 = 0',
               foot='the sum over the three axes is zero: the Ricci tensor vanishes'),
    'sr': dict(title='Права кривина: прстен слободних честица се деформише',
               left='Шварцшилд: плима', right='гравитациони талас, +',
               mass='ка маси', sumL='2κ − κ − κ = 0', sumR='½ḧ − ½ḧ + 0 = 0',
               foot='збир по три осе је нула: Ричијев тензор ишчезава'),
}


def fig_tidal(lang):
    t = T2[lang]
    b = []
    b.append(text(270, 26, t['title'], WHITE, 14, 'middle', True))
    r0 = 52.0
    cy = 160.0
    # --- left: Jacobi's equation in a constant tidal field, radial axis vertical
    cx = 140.0
    b.append(text(cx, 50, t['left'], BLUE, 12, 'middle'))
    ry = r0 * math.cosh(math.sqrt(2) * S_TIDE)
    rx = r0 * math.cos(S_TIDE)
    b.append(ring((cx, cy), r0, r0, GREY, 1.0, dash='4 3'))
    b.append(ring((cx, cy), rx, ry, BLUE, 2.0))
    for k in range(12):
        a = 2 * PI * k / 12
        b.append(dot((cx + rx * math.cos(a), cy - ry * math.sin(a)), 2.6, WHITE))
    b += arrow((cx, cy - ry - 3), (cx, cy - ry - 27), GOLD, 1.8)
    b += arrow((cx, cy + ry + 3), (cx, cy + ry + 27), GOLD, 1.8)
    b += arrow((cx - rx - 30, cy), (cx - rx - 6, cy), PINK, 1.8)
    b += arrow((cx + rx + 30, cy), (cx + rx + 6, cy), PINK, 1.8)
    b.append(text(cx + 8, cy - ry - 14, '+2κ', GOLD, 12))
    b.append(text(cx + rx + 34, cy + 4, '−κ', PINK, 12))
    b.append(text(cx + 8, cy + ry + 24, t['mass'], GREY, 11))
    b.append(text(cx, 284, t['sumL'], WHITE, 12, 'middle'))
    # --- right: the wave, at the two opposite phases
    cx = 400.0
    b.append(text(cx, 50, t['right'], PURPLE, 12, 'middle'))
    b.append(ring((cx, cy), r0, r0, GREY, 1.0, dash='4 3'))
    ax, ay = r0 * (1 + H_WAVE / 2), r0 * (1 - H_WAVE / 2)
    b.append(ring((cx, cy), ay, ax, PURPLE, 1.4, dash='2 4'))
    b.append(ring((cx, cy), ax, ay, PURPLE, 2.0))
    for k in range(12):
        a = 2 * PI * k / 12
        b.append(dot((cx + ax * math.cos(a), cy - ay * math.sin(a)), 2.6, WHITE))
    b += arrow((cx + ax + 3, cy), (cx + ax + 27, cy), GOLD, 1.8)
    b += arrow((cx - ax - 3, cy), (cx - ax - 27, cy), GOLD, 1.8)
    b += arrow((cx, cy - ax - 28), (cx, cy - ax - 4), PINK, 1.8)
    b += arrow((cx, cy + ax + 28), (cx, cy + ax + 4), PINK, 1.8)
    b.append(text(cx + ax + 8, cy - 10, '+½ḧ', GOLD, 12))
    b.append(text(cx + 8, cy - ax - 14, '−½ḧ', PINK, 12))
    b.append(text(cx, 284, t['sumR'], WHITE, 12, 'middle'))
    b.append(text(270, 306, t['foot'], GREY, 11, 'middle'))
    write('tensor_tidal_field', lang, b)


check_metrics()
check_numbers()
for lang in ('en', 'sr'):
    info = fig_rotating(lang)
    fig_tidal(lang)
pos, vel, cen, cor = info
print('tensor_examples.py: all checks passed; 4 files written to', OUT)
print('  rotating frame at t = 0.15: r = %.3f, |v| = %.3f, centrifugal %.3f, Coriolis %.3f'
      % (math.hypot(*pos), math.hypot(*vel), math.hypot(*cen), math.hypot(*cor)))
