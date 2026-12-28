#!/usr/bin/env python3
"""Figures and numbers of lesson `thurston_geometries` (Thurston's eight geometries).

    python3 figures/thurston.py <out_dir>

Everything the page states in numbers is computed and asserted here:
  * the frame method: the curvature of a left-invariant metric from the brackets of an orthonormal
    frame (Koszul's formula), in exact fractions, and Milnor's formulas for the unimodular groups;
  * the same curvatures once more from the metric in coordinates, by numerical differentiation;
  * Nil: the lift of a loop rises by the enclosed area, geodesics are helices over circles, and
    the helix that is shorter than the vertical segment;
  * Sol: the eight maps that fix the origin, the family e^{2z}dx^2 + e^{2az}dy^2 + dz^2 and the
    torus bundle of the cat map;
  * the regular dodecahedron of hyperbolic space: its dihedral angle as a function of its size,
    the right-angled one and the one of Seifert and Weber.
Writes fingerprints_{en,sr}.svg and nil_sol_{en,sr}.svg.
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


PHI = (1 + math.sqrt(5)) / 2


def simpson(f, a, b, n):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if k % 2 else 2) * f(a + k * h) for k in range(1, n)))


# ------------------------------------------------------------------ the frame method, exact
def bracket_table(rules):
    """rules[(i, j)] = {k: value} means [e_i, e_j] = sum_k value e_k; the table is made antisymmetric."""
    c = [[[Fr(0)] * 3 for _ in range(3)] for _ in range(3)]
    for (i, j), vec in rules.items():
        for k, v in vec.items():
            c[i][j][k] += Fr(v)
            c[j][i][k] -= Fr(v)
    return c


def koszul(c):
    """g[i][k][j] = <nabla_{e_i} e_j, e_k> for an orthonormal left-invariant frame."""
    return [[[(c[i][j][k] - c[j][k][i] + c[k][i][j]) / 2 for j in range(3)] for k in range(3)] for i in range(3)]


def mat_mul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def curvature_ops(c):
    """ops[i, j][k][l] = <R(e_i, e_j) e_l, e_k>, R(X, Y) = [nabla_X, nabla_Y] - nabla_[X, Y]."""
    g = koszul(c)
    ops = {}
    for i in range(3):
        for j in range(3):
            ab, ba = mat_mul(g[i], g[j]), mat_mul(g[j], g[i])
            ops[i, j] = [[ab[k][l] - ba[k][l] - sum(c[i][j][m] * g[m][k][l] for m in range(3))
                          for l in range(3)] for k in range(3)]
    return ops


def sectional(c):
    ops = curvature_ops(c)
    return ops[0, 1][0][1], ops[0, 2][0][2], ops[1, 2][1][2]


def ricci(c):
    ops = curvature_ops(c)
    return [[sum(ops[i, j][i][l] for i in range(3)) for l in range(3)] for j in range(3)]


def milnor(l1, l2, l3):
    """[e_2, e_3] = l1 e_1, [e_3, e_1] = l2 e_2, [e_1, e_2] = l3 e_3."""
    return bracket_table({(1, 2): {0: l1}, (2, 0): {1: l2}, (0, 1): {2: l3}})


def sol_family(a):
    """Frame e^{-z} d_x, e^{-az} d_y, d_z of the metric e^{2z}dx^2 + e^{2az}dy^2 + dz^2."""
    return bracket_table({(2, 0): {0: -1}, (2, 1): {1: -Fr(a)}})


def eps(i, j, k):
    return Fr((i - j) * (j - k) * (k - i), 2)


def check_frames():
    for lam in ((Fr(2), Fr(-3), Fr(5)), (Fr(1, 3), Fr(7, 2), Fr(-4, 5)), (Fr(1), Fr(1), Fr(-1))):
        c = milnor(*lam)
        mu = [sum(lam) / 2 - x for x in lam]
        g = koszul(c)
        for i in range(3):
            for k in range(3):
                for j in range(3):
                    assert g[i][k][j] == mu[i] * eps(i, j, k)          # nabla_{e_i} = mu_i L_i
        k12, k13, k23 = sectional(c)
        assert k12 == lam[2] * mu[2] - mu[0] * mu[1]
        assert k13 == lam[1] * mu[1] - mu[0] * mu[2]
        assert k23 == lam[0] * mu[0] - mu[1] * mu[2]
        ric = ricci(c)
        assert [ric[i][i] for i in range(3)] == [2 * mu[1] * mu[2], 2 * mu[0] * mu[2], 2 * mu[0] * mu[1]]
        assert all(ric[i][j] == 0 for i in range(3) for j in range(3) if i != j)
    table = {'su2': (2, 2, 2), 'sl2': (1, 1, -1), 'e2': (1, 1, 0), 'sol': (1, -1, 0), 'nil': (0, 0, 1),
             'r3': (0, 0, 0)}
    expect = {'su2': (1, 1, 1), 'sl2': (Fr(-7, 4), Fr(1, 4), Fr(1, 4)), 'e2': (0, 0, 0), 'sol': (1, -1, -1),
              'nil': (Fr(-3, 4), Fr(1, 4), Fr(1, 4)), 'r3': (0, 0, 0)}
    out = {}
    for name, lam in table.items():
        out[name] = sectional(milnor(*lam))
        assert out[name] == expect[name], name
    # Nil, step by step as in the text
    g = koszul(milnor(0, 0, 1))
    half = Fr(1, 2)
    assert g[0][2][1] == half and g[1][2][0] == -half          # nabla_1 e_2 = e_3/2, nabla_2 e_1 = -e_3/2
    assert g[0][1][2] == -half and g[2][1][0] == -half         # nabla_1 e_3 = -e_2/2 = nabla_3 e_1
    assert g[1][0][2] == half and g[2][0][1] == half           # nabla_2 e_3 = e_1/2 = nabla_3 e_2
    ric = ricci(milnor(0, 0, 1))
    assert [ric[i][i] for i in range(3)] == [-half, -half, half] and sum(ric[i][i] for i in range(3)) == -half
    ric = ricci(milnor(1, 1, -1))
    assert [ric[i][i] for i in range(3)] == [Fr(-3, 2), Fr(-3, 2), half]
    # the family of Sol
    for a in (1, 0, -1, Fr(1, 2), 2, -3):
        a = Fr(a)
        assert sectional(sol_family(a)) == (-a, -1, -a * a)
        ric = ricci(sol_family(a))
        assert [ric[i][i] for i in range(3)] == [-1 - a, -a - a * a, -1 - a * a]
        assert all(ric[i][j] == 0 for i in range(3) for j in range(3) if i != j)
    assert sectional(sol_family(-1)) == (1, -1, -1) and sectional(sol_family(1)) == (-1, -1, -1)
    assert sectional(sol_family(0)) == (0, -1, 0)
    ric = ricci(sol_family(-1))
    assert [ric[i][i] for i in range(3)] == [0, 0, -2]
    return out


# ------------------------------------------------------------- curvature from coordinates, numeric
def inv3(m):
    a, b, c = m
    det = (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
           + a[2] * (b[0] * c[1] - b[1] * c[0]))
    cof = [[(b[1] * c[2] - b[2] * c[1]), -(a[1] * c[2] - a[2] * c[1]), (a[1] * b[2] - a[2] * b[1])],
           [-(b[0] * c[2] - b[2] * c[0]), (a[0] * c[2] - a[2] * c[0]), -(a[0] * b[2] - a[2] * b[0])],
           [(b[0] * c[1] - b[1] * c[0]), -(a[0] * c[1] - a[1] * c[0]), (a[0] * b[1] - a[1] * b[0])]]
    return [[x / det for x in row] for row in cof]


def christoffel(metric, p, h=1e-5):
    """gam[k][i][j] = Gamma^k_{ij}, by central differences of the metric."""
    dg = []
    for k in range(3):
        q1, q2 = list(p), list(p)
        q1[k] += h
        q2[k] -= h
        g1, g2 = metric(q1), metric(q2)
        dg.append([[(g1[i][j] - g2[i][j]) / (2 * h) for j in range(3)] for i in range(3)])
    gi = inv3(metric(p))
    return [[[0.5 * sum(gi[k][l] * (dg[i][l][j] + dg[j][l][i] - dg[l][i][j]) for l in range(3))
              for j in range(3)] for i in range(3)] for k in range(3)]


def sectional_num(metric, p, u, v, h=1e-3):
    gam = christoffel(metric, p)
    dgam = []
    for i in range(3):
        q1, q2 = list(p), list(p)
        q1[i] += h
        q2[i] -= h
        a, b = christoffel(metric, q1), christoffel(metric, q2)
        dgam.append([[[(a[k][j][l] - b[k][j][l]) / (2 * h) for l in range(3)] for j in range(3)]
                     for k in range(3)])

    def riem(k, l, i, j):                      # R(d_i, d_j) d_l = riem(k, l, i, j) d_k
        return (dgam[i][k][j][l] - dgam[j][k][i][l]
                + sum(gam[k][i][m] * gam[m][j][l] - gam[k][j][m] * gam[m][i][l] for m in range(3)))

    g = metric(p)
    w = [sum(riem(k, l, i, j) * u[i] * v[j] * v[l] for i in range(3) for j in range(3) for l in range(3))
         for k in range(3)]
    return dotg(g, w, u) / (dotg(g, u, u) * dotg(g, v, v) - dotg(g, u, v) ** 2)


def dotg(g, a, b):
    return sum(g[i][j] * a[i] * b[j] for i in range(3) for j in range(3))


def metric_nil(p):
    x = p[0]
    return [[1.0, 0.0, 0.0], [0.0, 1.0 + x * x, -x], [0.0, -x, 1.0]]


def metric_sol(a):
    return lambda p: [[math.exp(2 * p[2]), 0.0, 0.0], [0.0, math.exp(2 * a * p[2]), 0.0], [0.0, 0.0, 1.0]]


def metric_s2r(p):
    return [[1.0, 0.0, 0.0], [0.0, math.sin(p[0]) ** 2, 0.0], [0.0, 0.0, 1.0]]


def check_coordinates():
    p = (0.7, -0.4, 0.3)
    e1, e2, e3 = (1.0, 0.0, 0.0), (0.0, 1.0, p[0]), (0.0, 0.0, 1.0)
    g = metric_nil(p)
    for a, b, want in ((e1, e1, 1), (e2, e2, 1), (e3, e3, 1), (e1, e2, 0), (e1, e3, 0), (e2, e3, 0)):
        assert close(dotg(g, a, b), want, 1e-12)                 # the frame is orthonormal
    for (a, b), want in (((e1, e2), -0.75), ((e1, e3), 0.25), ((e2, e3), 0.25)):
        assert close(sectional_num(metric_nil, p, a, b), want, 2e-5)
    x, y, z = (1.0, 0.0, 0.0), (0.0, 1.0, 0.0), (0.0, 0.0, 1.0)
    for a in (-1.0, 1.0, 0.0, 0.5):
        q = (0.2, -0.5, 0.3)
        for (u, v), want in (((x, y), -a), ((x, z), -1.0), ((y, z), -a * a)):
            assert close(sectional_num(metric_sol(a), q, u, v), want, 5e-5), (a, want)
    q = (1.1, 0.4, 0.2)
    for (u, v), want in (((x, y), 1.0), ((x, z), 0.0), ((y, z), 0.0)):
        assert close(sectional_num(metric_s2r, q, u, v), want, 2e-5)


def geodesic(metric, p, v, t_end, steps):
    def f(state):
        gam = christoffel(metric, state[:3])
        w = state[3:]
        return w + [-sum(gam[k][i][j] * w[i] * w[j] for i in range(3) for j in range(3)) for k in range(3)]

    state, h = list(p) + list(v), t_end / steps
    for _ in range(steps):
        k1 = f(state)
        k2 = f([s + h / 2 * k for s, k in zip(state, k1)])
        k3 = f([s + h / 2 * k for s, k in zip(state, k2)])
        k4 = f([s + h * k for s, k in zip(state, k3)])
        state = [s + h / 6 * (a + 2 * b + 2 * c + d) for s, a, b, c, d in zip(state, k1, k2, k3, k4)]
    return state


# ------------------------------------------------------------------------------------- Nil
def heis(g, h):
    return (g[0] + h[0], g[1] + h[1], g[2] + h[2] + g[0] * h[1])


def check_nil():
    out = {}
    for r in (1.0, 0.6, 2.0):                                    # the lift of a circle
        dz = simpson(lambda t: (r * math.cos(t)) ** 2, 0.0, 2 * math.pi, 2000)
        assert close(dz, math.pi * r * r, 1e-9)

        def zf(t):
            return r * r / 2 * (t + math.sin(t) * math.cos(t))

        assert close(zf(2 * math.pi) - zf(0.0), math.pi * r * r, 1e-12)
        for t in (0.3, 1.9, 4.4):
            assert close((zf(t + 1e-5) - zf(t - 1e-5)) / 2e-5, (r * math.cos(t)) ** 2, 1e-7)
    a, b = Fr(3, 2), Fr(5, 7)                                   # the group
    assert heis(heis(heis((a, 0, 0), (0, b, 0)), (-a, 0, 0)), (0, -b, 0)) == (0, 0, a * b)
    g, h, k = (Fr(1, 2), Fr(-3), Fr(2, 5)), (Fr(4), Fr(1, 3), Fr(-1)), (Fr(-2, 7), Fr(5), Fr(3))
    assert heis(heis(g, h), k) == heis(g, heis(h, k))
    t = Fr(3, 4)

    def dil(p):
        return (t * p[0], t * p[1], t * t * p[2])

    assert heis(dil(g), dil(h)) == dil(heis(g, h))

    def sym(p):
        return p[2] - p[0] * p[1] / 2

    assert sym(heis(g, h)) == sym(g) + sym(h) + (g[0] * h[1] - g[1] * h[0]) / 2
    # left translation keeps dz - x dy: velocity (p, q, r) at (x, y, z) goes to (p, q, r + a q) at x + a
    x, p_, q_, r_ = Fr(2, 3), Fr(1), Fr(-2), Fr(5, 2)
    assert (r_ + a * q_) - (a + x) * q_ == r_ - x * q_
    # a geodesic: unit speed, fibre momentum c
    c = 1 / math.sqrt(2)
    vh = math.sqrt(1 - c * c)
    period = 2 * math.pi / c
    end = geodesic(metric_nil, (0.0, 0.0, 0.0), (vh, 0.0, c), period, 2400)
    assert close(end[0], 0.0, 1e-6) and close(end[1], 0.0, 1e-6) and close(end[2], 3 * math.pi, 1e-6)
    assert close(end[3], vh, 1e-6) and close(end[5], c, 1e-6)
    assert close(period, 2 * math.sqrt(2) * math.pi, 1e-12) and period < 3 * math.pi
    st = geodesic(metric_nil, (0.0, 0.0, 0.0), (vh, 0.0, c), period / 3, 800)
    assert close(st[5] - st[0] * st[4], c, 1e-7)                      # z' - x y' is conserved
    assert close(math.hypot(st[0], st[1] - vh / c), vh / c, 1e-6)     # the projection is a circle
    assert close(math.hypot(st[3], st[4]), vh, 1e-7)
    for rho in (0.3, 1.0, 2.5):
        height = 2 * math.pi + math.pi * rho * rho
        length = 2 * math.pi * math.sqrt(1 + rho * rho)
        assert close(length, 2 * math.sqrt(math.pi * (height - math.pi)), 1e-12) and length < height
    out['helix'] = period
    out['vertical'] = 3 * math.pi
    return out


# ------------------------------------------------------------------------------------- Sol
def check_sol():
    out = {}
    g = metric_sol(-1.0)
    p = (0.3, -0.8, 0.45)
    u, v = (0.3, 1.1, -0.7), (-0.9, 0.2, 0.5)
    maps = []
    for sx in (1, -1):
        for sy in (1, -1):
            maps.append((lambda q, sx=sx, sy=sy: (sx * q[0], sy * q[1], q[2]),
                         [[sx, 0, 0], [0, sy, 0], [0, 0, 1]]))
            maps.append((lambda q, sx=sx, sy=sy: (sx * q[1], sy * q[0], -q[2]),
                         [[0, sx, 0], [sy, 0, 0], [0, 0, -1]]))
    assert len(maps) == 8

    def push(d, w):
        return [sum(d[i][j] * w[j] for j in range(3)) for i in range(3)]

    for f, d in maps:
        assert close(dotg(g(f(p)), push(d, u), push(d, v)), dotg(g(p), u, v), 1e-12)
        assert f((0, 0, 0)) == (0, 0, 0)
    a, b, c0 = 0.7, -1.3, 0.4                                   # a left translation

    def left(q):
        return (a + math.exp(-c0) * q[0], b + math.exp(c0) * q[1], c0 + q[2])

    d = [[math.exp(-c0), 0, 0], [0, math.exp(c0), 0], [0, 0, 1]]
    assert close(dotg(g(left(p)), push(d, u), push(d, v)), dotg(g(p), u, v), 1e-12)

    def mul(s, t):
        return (s[0] + math.exp(-s[2]) * t[0], s[1] + math.exp(s[2]) * t[1], s[2] + t[2])

    s1, s2, s3 = (0.2, 0.5, -0.3), (1.1, -0.4, 0.8), (-0.6, 0.9, 0.25)
    assert all(close(x, y, 1e-12) for x, y in zip(mul(mul(s1, s2), s3), mul(s1, mul(s2, s3))))
    lam = (3 + math.sqrt(5)) / 2                                # the cat map
    assert close(lam * lam - 3 * lam + 1, 0.0, 1e-12) and close(lam, PHI ** 2, 1e-12)
    assert close(lam * (3 - math.sqrt(5)) / 2, 1.0, 1e-12)
    assert close(lam, 2.618, 5e-4) and close(math.log(lam), 0.9624, 5e-5)
    v1, v2 = (PHI, 1.0), (-1.0, PHI)                            # eigenvectors of (2 1; 1 1)
    assert close(2 * v1[0] + v1[1], lam * v1[0], 1e-12) and close(v1[0] + v1[1], lam * v1[1], 1e-12)
    assert close(2 * v2[0] + v2[1], v2[0] / lam, 1e-12) and close(v1[0] * v2[0] + v1[1] * v2[1], 0.0, 1e-12)

    def glue(q):
        return (lam * q[0], q[1] / lam, q[2] - math.log(lam))

    d = [[lam, 0, 0], [0, 1 / lam, 0], [0, 0, 1]]
    assert close(dotg(g(glue(p)), push(d, u), push(d, v)), dotg(g(p), u, v), 1e-12)
    lam2 = 2 + math.sqrt(3)                                     # exercise: (3 2; 1 1)
    assert 3 * 1 - 2 * 1 == 1 and close(lam2 * lam2 - 4 * lam2 + 1, 0.0, 1e-12)
    assert close(lam2, 3.732, 5e-4) and close(math.log(lam2), 1.317, 5e-4)
    width = 100.0                                               # exercise: the short cut
    depth = math.log(width / 2)
    short = 2 * depth + width * math.exp(-depth)
    dist = 2 * math.asinh(width / 2)
    assert close(depth, 3.91, 5e-3) and close(short, 9.82, 5e-3) and close(dist, 9.21, 5e-3)
    assert dist < short < width
    for hh in (depth - 0.01, depth + 0.01):
        assert 2 * hh + width * math.exp(-hh) > short
    assert close(math.cosh(dist), 1 + width * width / 2, 1e-6)
    for zz in (-0.7, 0.7):
        assert close(math.exp(zz) * math.exp(-zz), 1.0, 1e-12)
    assert close(math.exp(0.7), 2.01, 5e-3) and close(math.exp(-0.7), 0.50, 5e-3)
    out['lam'], out['height'] = lam, math.log(lam)
    return out


# -------------------------------------------------------------- the hyperbolic dodecahedron
def lor(a, b):
    return -a[0] * b[0] + a[1] * b[1] + a[2] * b[2] + a[3] * b[3]


def dodecahedron():
    v = [(sx, sy, sz) for sx in (1, -1) for sy in (1, -1) for sz in (1, -1)]
    for a in (1, -1):
        for b in (1, -1):
            v += [(0, a / PHI, b * PHI), (a / PHI, b * PHI, 0), (a * PHI, 0, b / PHI)]
    axes = []
    for a in (1, -1):
        for b in (1, -1):
            axes += [(a, 0, b * PHI), (0, a * PHI, b), (a * PHI, b, 0)]
    faces = []
    for f in axes:
        order = sorted(range(20), key=lambda i: -sum(f[k] * v[i][k] for k in range(3)))
        faces.append(set(order[:5]))
    return v, axes, faces


def dihedral(radius, v, faces):
    """The dihedral angle of the regular dodecahedron with vertices at the distance `radius`."""
    ch, sh = math.cosh(radius), math.sinh(radius)
    pts = [(ch,) + tuple(sh * x / math.sqrt(3) for x in w) for w in v]
    i = 0
    j = min((k for k in range(1, 20)), key=lambda k: sum((v[0][m] - v[k][m]) ** 2 for m in range(3)))
    f1, f2 = [f for f in faces if i in f and j in f]
    a = next(k for k in f1 if k not in (i, j))
    b = next(k for k in f2 if k not in (i, j))
    mid = [x + y for x, y in zip(pts[i], pts[j])]
    n = math.sqrt(-lor(mid, mid))
    mid = [x / n for x in mid]
    t = [y - x for x, y in zip(pts[i], pts[j])]
    t = [x + lor(t, mid) * m for x, m in zip(t, mid)]
    n = math.sqrt(lor(t, t))
    t = [x / n for x in t]

    def into(q):
        w = [x + lor(q, mid) * m for x, m in zip(q, mid)]
        w = [x - lor(w, t) * y for x, y in zip(w, t)]
        n = math.sqrt(lor(w, w))
        return [x / n for x in w]

    angle = math.acos(lor(into(pts[a]), into(pts[b])))
    edge = math.acosh(-lor(pts[i], pts[j]))
    return angle, edge


def check_dodecahedron():
    out = {}
    v, axes, faces = dodecahedron()
    assert len(v) == 20 and all(close(sum(x * x for x in w), 3.0, 1e-12) for w in v)
    assert len(faces) == 12 and all(sum(1 for f in faces if i in f) == 3 for i in range(20))
    cos2a = (5 + 2 * math.sqrt(5)) / 15
    f = axes[0]
    top = max(sum(f[k] * w[k] for k in range(3)) for w in v) / math.sqrt(3 * sum(x * x for x in f))
    assert close(top * top, cos2a, 1e-12)
    for radius in (0.05, 0.4, 1.0, 2.0, 5.0):
        ang, _ = dihedral(radius, v, faces)
        t2 = cos2a * math.tanh(radius) ** 2
        assert close(math.cos(ang), (t2 - 1 / math.sqrt(5)) / (1 - t2), 1e-9)
    assert close(math.degrees(dihedral(1e-4, v, faces)[0]), math.degrees(math.acos(-1 / math.sqrt(5))), 1e-5)
    assert close(math.degrees(math.acos(-1 / math.sqrt(5))), 116.57, 5e-3)
    assert close(math.degrees(dihedral(18.0, v, faces)[0]), 60.0, 1e-6)
    for name, target, cosh_edge in (('right', 90.0, PHI), ('sw', 72.0, (3 + 2 * math.sqrt(5)) / 2)):
        lo, hi = 0.01, 10.0
        for _ in range(80):
            m = (lo + hi) / 2
            if math.degrees(dihedral(m, v, faces)[0]) > target:
                lo = m
            else:
                hi = m
        ang, edge = dihedral(lo, v, faces)
        assert close(math.cosh(edge), cosh_edge, 1e-9)
        out[name] = (lo, edge, math.tanh(lo) ** 2)
    assert close(out['right'][2], 3 * (math.sqrt(5) - 2), 1e-9)
    assert close(out['right'][0], 1.2265, 5e-5) and close(out['right'][1], 1.0613, 5e-5)
    assert close(out['sw'][1], 1.9928, 5e-5)
    s = math.sqrt(5)                                            # the algebra checked in Lean
    assert close((5 + 2 * s) / 15 * 3 * (s - 2), 1 / s, 1e-12)
    assert close((1 - 3 * (s - 2) * s / 3) / (1 - 3 * (s - 2)), (1 + s) / 2, 1e-12)
    return out


def check_counts():
    assert (3 + 3, 3 + 1, 3 + 0) == (6, 4, 3) and 3 + 4 + 1 == 8
    assert 6 - 3 == 3 and 3 - 1 == 2
    # exercise: SU(2) and the group of motions of the plane in Milnor's formula
    assert sectional(milnor(2, 2, 2)) == (1, 1, 1) and sectional(milnor(1, 1, 0)) == (0, 0, 0)
    # exercise: the triangle (0,0), (1,0), (0,1) lifts by its area 1/2; the hypotenuse x = 1 - t, y = t
    assert close(simpson(lambda t: (1 - t) * 1.0, 0.0, 1.0, 10), 0.5, 1e-12)
    # genus two with K = -1: area 4 pi
    assert close(-2 * math.pi * (2 - 2 * 2), 4 * math.pi, 1e-12)


# --------------------------------------------------------------------------------- figures
TXT = {
    'en': {'f1_title': 'Eight geometries, three sectional curvatures each',
           'f1_gold': 'the plane (e_{1}, e_{2}) across e_{3}', 'f1_blue': 'the two planes through e_{3}',
           'f2_nil': 'Nil: a loop lifts by its area', 'f2_rule': 'horizontal curve: dz = x dy',
           'f2_sol': 'Sol: the area of a square is kept', 'f2_area': 'length × width = 1 at every height'},
    'sr': {'f1_title': 'Осам геометрија, по три секционе кривине',
           'f1_gold': 'раван (e_{1}, e_{2}) попречна на e_{3}', 'f1_blue': 'две равни кроз e_{3}',
           'f2_nil': 'Nil: петља подиже за своју површину', 'f2_rule': 'хоризонтална крива: dz = x dy',
           'f2_sol': 'Sol: површина квадрата се чува', 'f2_area': 'дужина × ширина = 1 на свакој висини'},
}


def fig_fingerprints(lang, data):
    t = TXT[lang]
    x0, dx = 96.0, 57.5

    def yk(k):
        return 166 - 50 * float(k)

    body = [text(270, 30, t['f1_title'], WHITE, 14, 'middle', True)]
    for lo, hi, name in ((0, 2, 'SO(3)'), (3, 6, 'SO(2)'), (7, 7, '{e}')):
        xa, xb = x0 + dx * lo - 22, x0 + dx * hi + 22
        body.append(line((xa, 66), (xb, 66), GREY, 1.2))
        body.append(text((xa + xb) / 2, 59, name, GREY, 11, 'middle'))
    for k in (1, 0, -1):
        body.append(line((70, yk(k)), (522, yk(k)), GREY, 0.6, opacity=0.7 if k == 0 else 0.35))
        body.append(text(62, yk(k) + 4, num(k, lang, 0), GREY, 11, 'end'))
    body.append(text(62, 92, 'K', WHITE, 12, 'end'))
    for i, (name, ks) in enumerate(data):
        x = x0 + dx * i
        k12, k13, k23 = ks
        body.append(line((x, 80), (x, 262), GREY, 0.5, dash='2 4', opacity=0.5))
        body.append(dot((x - 9, yk(k13)), 3.6, BLUE))
        body.append(dot((x + 9, yk(k23)), 3.6, BLUE))
        body.append(dot((x, yk(k12)), 4.6, GOLD))
        body.append(text(x, 284, name, WHITE, 12, 'middle'))
        if name == 'SL_{2}':
            body.append(polyline([(x - 13 + s / 2, 271.5 - 1.6 * math.sin(2 * math.pi * s / 32))
                                  for s in range(33)], WHITE, 1.0))
        if k12.denominator != 1:
            body.append(text(x + 8, yk(k12) + 4, f'−{-k12.numerator}/{k12.denominator}', GOLD, 10))
        if k13.denominator != 1:
            body.append(text(x + 16, yk(k13) + 4, f'{k13.numerator}/{k13.denominator}', BLUE, 10))
    body.append(dot((74, 306), 4.6, GOLD))
    body.append(text(84, 310, t['f1_gold'], WHITE, 11))
    body.append(dot((300, 306), 3.6, BLUE))
    body.append(dot((311, 306), 3.6, BLUE))
    body.append(text(321, 310, t['f1_blue'], WHITE, 11))
    write('fingerprints', lang, body)


def fig_nil_sol(lang):
    t = TXT[lang]
    cx, cy, s, sz = 118.0, 262.0, 58.0, 48.0

    def pr(x, y, z):
        return (cx + s * (x + 0.45 * y), cy - sz * z - s * 0.32 * y)

    def zf(a):
        return 0.5 * (a + math.sin(a) * math.cos(a))

    body = [text(18, 40, t['f2_nil'], WHITE, 13, bold=True)]
    angles = [2 * math.pi * k / 160 for k in range(161)]
    body.append(polyline([pr(math.cos(a), math.sin(a), 0.0) for a in angles], GREY, 1.2, dash='4 3'))
    for k in range(1, 8):
        a = 2 * math.pi * k / 8
        body.append(line(pr(math.cos(a), math.sin(a), 0.0), pr(math.cos(a), math.sin(a), zf(a)), PINK, 0.6,
                         opacity=0.4))
    body.append(polyline([pr(math.cos(a), math.sin(a), zf(a)) for a in angles], PINK, 2.0))
    start, end = pr(1.0, 0.0, 0.0), pr(1.0, 0.0, zf(2 * math.pi))
    assert close(zf(2 * math.pi), math.pi, 1e-12)
    body.append(line(start, end, GOLD, 1.4, dash='3 3'))
    body += [dot(start, 3, WHITE), dot(end, 3, PINK)]
    mid = (start[1] + end[1]) / 2
    body.append(text(end[0] + 8, mid - 3, 'Δz = πr^{2}', GOLD, 11))
    body.append(text(end[0] + 8, mid + 12, '= ' + num(math.pi, lang), GOLD, 11))
    body.append(text(pr(0, 0, 0)[0], pr(0, 0, 0)[1] + 4, 'r = 1', GREY, 10, 'middle'))
    body.append(text(18, 304, t['f2_rule'], GREY, 11))
    body.append(line((276, 24), (276, 300), GREY, 0.6, opacity=0.4))
    cx2, cy2, s2, sz2 = 392.0, 178.0, 44.0, 88.0

    def qr(x, y, z):
        return (cx2 + s2 * (x + 0.45 * y), cy2 - sz2 * z - s2 * 0.32 * y)

    body.append(text(292, 40, t['f2_sol'], WHITE, 13, bold=True))
    body.append(line(qr(0, 0, -0.98), qr(0, 0, 1.0), GREY, 0.8, dash='2 4'))
    body.append(text(qr(0, 0, 1.0)[0] + 6, qr(0, 0, 1.0)[1] + 8, 'z', GREY, 11))
    for z, col in ((-0.7, BLUE), (0.0, WHITE), (0.7, PINK)):
        a, b = math.exp(z) / 2, math.exp(-z) / 2
        body.append(polyline([qr(-a, -b, z), qr(a, -b, z), qr(a, b, z), qr(-a, b, z)], col, 1.6, fill=col,
                             fill_opacity=0.14))
        body.append(text(294, qr(0, 0, z)[1] + 4, 'z = ' + num(z, lang, 1), col, 11))
        body.append(text(452, qr(0, 0, z)[1] + 4, f'{num(2 * a, lang)} × {num(2 * b, lang)}', col, 11))
    body.append(text(292, 304, t['f2_area'], GREY, 11))
    write('nil_sol', lang, body)


def main():
    frames = check_frames()
    check_coordinates()
    nil = check_nil()
    sol = check_sol()
    dod = check_dodecahedron()
    check_counts()
    one, zero = Fr(1), Fr(0)
    data = [('S^{3}', frames['su2']), ('E^{3}', frames['r3']), ('H^{3}', sectional(sol_family(1))),
            ('S^{2}×R', (one, zero, zero)), ('H^{2}×R', (-one, zero, zero)), ('Nil', frames['nil']),
            ('SL_{2}', frames['sl2']), ('Sol', frames['sol'])]
    data = [(n, tuple(Fr(x) for x in ks)) for n, ks in data]
    hk = sectional(sol_family(0))                               # H^2 x R: the plane (e_1, e_3) is the base
    assert (hk[1], hk[0], hk[2]) == (-1, 0, 0)
    for lang in ('en', 'sr'):
        fig_fingerprints(lang, data)
        fig_nil_sol(lang)
    print('frames:', {k: tuple(str(x) for x in v) for k, v in frames.items()})
    print(f"Nil: helix {nil['helix']:.4f} < vertical {nil['vertical']:.4f}")
    print(f"Sol: lambda {sol['lam']:.6f}, ln lambda {sol['height']:.6f}")
    for k, (radius, edge, th2) in dod.items():
        print(f'dodecahedron {k}: R = {radius:.5f}, edge = {edge:.5f}, tanh^2 R = {th2:.6f}, '
              f'cosh edge = {math.cosh(edge):.6f}')
    print('all checks passed')


if __name__ == '__main__':
    OUT.mkdir(parents=True, exist_ok=True)
    main()
