#!/usr/bin/env python3
"""Figures and numbers of lesson `perelman_poincare` (the Ricci flow).

    python3 figures/ricci_flow.py <out_dir>

Everything the page states in numbers is computed and asserted here:
  * the Ricci flow of a left-invariant metric on a group of dimension three is a system of three
    ordinary equations (the frame method of lesson `thurston_geometries` with Milnor's formula); it is checked against
    Koszul's formula and solved for the round and the squashed sphere, Nil, the cover of SL(2, R) and Sol;
  * the products and hyperbolic space from their metrics in coordinates, by numerical differentiation;
  * surfaces: the area law dA/dt = -4 pi chi, an egg of semi-axes 1, 1, 2, and Hamilton's cigar;
  * a neck: the flow of a rotationally symmetric metric on S^2 x S^1 by finite differences, with
    the radius of the neck against the law of the cylinder;
  * Perelman's entropy W on flat space for Gaussian densities, and the volume ratio of balls in
    (cigar) x R far from the tip.
Writes eight_flows_{en,sr}.svg and neck_{en,sr}.svg.
"""
import math
import random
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



def simpson(f, a, b, n):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if k % 2 else 2) * f(a + k * h) for k in range(1, n)))


def rk4_step(f, y, h):
    k1 = f(y)
    k2 = f([y[i] + 0.5 * h * k1[i] for i in range(len(y))])
    k3 = f([y[i] + 0.5 * h * k2[i] for i in range(len(y))])
    k4 = f([y[i] + h * k3[i] for i in range(len(y))])
    return [y[i] + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(len(y))]


def flow(f, y, t_end, steps):
    h = t_end / steps
    for _ in range(steps):
        y = rk4_step(f, y, h)
    return y


# ------------------------------------------------------------------ the frame method (lesson `thurston_geometries`)
def bracket_table(rules):
    """rules[(i, j)] = {k: value} means [e_i, e_j] = sum_k value e_k; the table is made antisymmetric."""
    c = [[[0.0] * 3 for _ in range(3)] for _ in range(3)]
    for (i, j), vec in rules.items():
        for k, v in vec.items():
            c[i][j][k] += v
            c[j][i][k] -= v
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


def ricci(c):
    ops = curvature_ops(c)
    return [[sum(ops[i, j][i][l] for i in range(3)) for l in range(3)] for j in range(3)]


SU2, NIL, SL2, SOL, E2 = (2, 2, 2), (0, 0, 1), (1, 1, -1), (1, -1, 0), (1, 1, 0)


def milnor_lambda(l, g):
    """The frame E has [E_2, E_3] = l1 E_1, [E_3, E_1] = l2 E_2, [E_1, E_2] = l3 E_3 and |E_i|^2 = g_i;
    the orthonormal frame e_i = E_i / sqrt(g_i) then has the constants lambda_i = l_i g_i / sqrt(g_1 g_2 g_3)."""
    root = math.sqrt(g[0] * g[1] * g[2])
    return [l[i] * g[i] / root for i in range(3)]


def ricci_frame(l, g):
    """Ric(e_1) = 2 mu_2 mu_3 and cyclic, mu_i = (lambda_1 + lambda_2 + lambda_3)/2 - lambda_i (Milnor 1976)."""
    lam = milnor_lambda(l, g)
    mu = [0.5 * sum(lam) - x for x in lam]
    return [2 * mu[1] * mu[2], 2 * mu[0] * mu[2], 2 * mu[0] * mu[1]]


def ricci_koszul(l, g):
    lam = milnor_lambda(l, g)
    return ricci(bracket_table({(1, 2): {0: lam[0]}, (2, 0): {1: lam[1]}, (0, 1): {2: lam[2]}}))


def group_flow(l):
    """dg_i/dt = -2 Ric(E_i, E_i) = -2 g_i Ric(e_i)."""
    def f(g):
        r = ricci_frame(l, g)
        return [-2 * g[i] * r[i] for i in range(3)]
    return f


def check_frames():
    rnd = random.Random(8)
    for l in (SU2, NIL, SL2, SOL, E2, (0.7, -1.3, 2.1)):
        for _ in range(3):
            g = [rnd.uniform(0.4, 2.5) for _ in range(3)]
            r1, r2 = ricci_frame(l, g), ricci_koszul(l, g)
            for i in range(3):
                for j in range(3):
                    assert close(r2[i][j], r1[i] if i == j else 0.0, 1e-12), (l, g, i, j)
    a, b, c = 1.3, 0.8, 0.6
    same = lambda u, v: all(close(x, y, 1e-12) for x, y in zip(u, v))
    assert same(group_flow(NIL)([a, b, c]), [c / b, c / a, -c * c / (a * b)])
    assert same(group_flow(SOL)([a, b, c]), [(b * b - a * a) / (b * c), (a * a - b * b) / (a * c), (a + b) ** 2 / (a * b)])
    assert same(group_flow(SU2)([a, a, c]), [-8 + 4 * c / a, -8 + 4 * c / a, -4 * c * c / (a * a)])
    assert same(group_flow(SL2)([a, a, c]), [2 + c / a, 2 + c / a, -c * c / (a * a)])
    assert same(group_flow(E2)([a, a, c]), [0, 0, 0])
    # the unit sphere S^3 = SU(2): Ric = 2 g, and Nil of lesson `thurston_geometries`: Ric = (-1/2, -1/2, 1/2)
    assert same(ricci_frame(SU2, [1, 1, 1]), [2, 2, 2])
    assert same(ricci_frame(NIL, [1, 1, 1]), [-0.5, -0.5, 0.5])
    assert same(ricci_frame(SL2, [1, 1, 1]), [-1.5, -1.5, 0.5])
    assert same(ricci_frame(SOL, [1, 1, 1]), [0, 0, -2])


def check_groups():
    out = {}
    # the round sphere: 1 - 4t
    g = flow(group_flow(SU2), [1, 1, 1], 0.2, 400)
    assert all(close(x, 0.2, 1e-9) for x in g)
    # a squashed (Berger) sphere becomes round: q = C/A obeys dq/dt = 8 q (1 - q) / A
    f = group_flow(SU2)
    a, c = 1.3, 0.6
    da, _, dc = f([a, a, c])
    q = c / a
    assert close(dc / a - c * da / a ** 2, 8 * q * (1 - q) / a, 1e-12)
    for c0 in (0.5, 1.5):
        y, t, marks = [1.0, 1.0, c0], 0.0, {}
        while y[0] > 1e-6:
            h = 2e-3 * min(y[0], y[2])
            y = rk4_step(f, y, h)
            t += h
            for level in (0.1, 0.01):
                if level not in marks and y[0] <= level:
                    marks[level] = (t, y[2] / y[0])
        out[f'berger {c0}'] = (t, marks)
        assert abs(1 - marks[0.01][1]) < abs(1 - marks[0.1][1]) < abs(1 - c0)
        assert abs(1 - marks[0.01][1]) < 1e-3
    # Nil: A = B = (1 + 3t)^(1/3), C = (1 + 3t)^(-1/3); the volume form grows, d(ABC)/dt = C^2
    g = flow(group_flow(NIL), [1, 1, 1], 21.0, 20000)
    assert close(g[0], 4.0, 1e-8) and close(g[1], 4.0, 1e-8) and close(g[2], 0.25, 1e-9)
    for t in (0.5, 1.0, 7.0):
        g = flow(group_flow(NIL), [1, 1, 1], t, 4000)
        assert close(g[0], (1 + 3 * t) ** (1 / 3), 1e-9) and close(g[2], (1 + 3 * t) ** (-1 / 3), 1e-9)
    d = group_flow(NIL)([a, 0.8, c])
    assert close(d[0] * 0.8 * c + a * d[1] * c + a * 0.8 * d[2], c * c, 1e-12)
    out['nil 1'] = ((4.0) ** (1 / 3), 4.0 ** (-1 / 3))
    # Sol in Milnor's frame: AB is kept, A - B dies out, and with A = B the third length is 1 + 4t
    g = flow(group_flow(SOL), [1, 1, 1], 2.5, 2000)
    assert close(g[0], 1, 1e-12) and close(g[1], 1, 1e-12) and close(g[2], 11.0, 1e-9)
    g = flow(group_flow(SOL), [2.0, 0.5, 1.0], 10.0, 40000)
    assert close(g[0] * g[1], 1.0, 1e-9) and abs(g[0] - g[1]) < 0.05 and g[2] > 40, g
    out['sol skew'] = g
    # the cover of SL(2, R): the base grows like 2t, the fibre tends to a positive length
    f = group_flow(SL2)
    y, t = [1.0, 1.0, 1.0], 0.0
    at_one = None
    while t < 1e4:
        h = min(2e-3 * (1 + t), 1e4 - t)
        if at_one is None and t + h >= 1.0:
            y1 = rk4_step(f, y, 1.0 - t)
            at_one = (y1[0], y1[2])
        y = rk4_step(f, y, h)
        t += h
    out['sl2 1'] = at_one
    out['sl2 far'] = (y[0] / t, y[2])
    assert close(y[0] / t, 2.0, 2e-3) and 0.3 < y[2] < at_one[1] < 1
    return out


# ------------------------------------------------------------------ curvature from coordinates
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



def metric_h3(a):
    """a (e^{2z} (dx^2 + dy^2) + dz^2): hyperbolic space of curvature -1/a."""
    return lambda p: [[a * math.exp(2 * p[2]), 0, 0], [0, a * math.exp(2 * p[2]), 0], [0, 0, a]]


def metric_h2r(a):
    """a (e^{2z} dx^2 + dz^2) + dy^2: a hyperbolic plane of curvature -1/a times a line."""
    return lambda p: [[a * math.exp(2 * p[2]), 0, 0], [0, 1.0, 0], [0, 0, a]]


def metric_s2r(a):
    """a (dtheta^2 + sin^2 theta dphi^2) + dz^2: a sphere of curvature 1/a times a line."""
    return lambda p: [[a, 0, 0], [0, a * math.sin(p[0]) ** 2, 0], [0, 0, 1.0]]


def metric_sol(c):
    """e^{2z} dx^2 + e^{-2z} dy^2 + c dz^2."""
    return lambda p: [[math.exp(2 * p[2]), 0, 0], [0, math.exp(-2 * p[2]), 0], [0, 0, c]]


def metric_nil(a, c):
    """a (dx^2 + dy^2) + c (dz - x dy)^2."""
    return lambda p: [[a, 0, 0], [0, a + c * p[0] ** 2, -c * p[0]], [0, -c * p[0], c]]


def check_coordinates():
    """The right-hand sides -2 Ric of the model metrics, from their coordinates."""
    ex, ey, ez = [1, 0, 0], [0, 1, 0], [0, 0, 1]
    a, tol = 0.7, 2e-4
    p = [0.3, -0.2, 0.4]
    m = metric_h3(a)
    assert all(close(sectional_num(m, p, u, v), -1 / a, tol) for u, v in ((ex, ey), (ex, ez), (ey, ez)))
    assert close(-2 * a * (-2 / a), 4, 1e-12)                   # d(a)/dt = 4: a = 1 + 4t
    m = metric_h2r(a)
    assert close(sectional_num(m, p, ex, ez), -1 / a, tol)
    assert close(sectional_num(m, p, ex, ey), 0, tol) and close(sectional_num(m, p, ey, ez), 0, tol)
    m = metric_s2r(a)
    q = [1.1, 0.5, 0.2]
    assert close(sectional_num(m, q, ex, ey), 1 / a, tol)
    assert close(sectional_num(m, q, ex, ez), 0, tol) and close(sectional_num(m, q, ey, ez), 0, tol)
    c = 1.9
    m = metric_sol(c)
    kxz, kyz, kxy = (sectional_num(m, p, ex, ez), sectional_num(m, p, ey, ez), sectional_num(m, p, ex, ey))
    assert close(kxz, -1 / c, tol) and close(kyz, -1 / c, tol) and close(kxy, 1 / c, tol)
    assert close(-2 * c * (kxz + kyz), 4, 1e-3) and close(kxz + kxy, 0, 1e-3)   # dc/dt = 4, the rest stands
    a, c = 1.3, 0.6
    m = metric_nil(a, c)
    e2 = [0, 1, p[0]]
    k12, k13, k23 = sectional_num(m, p, ex, e2), sectional_num(m, p, ex, ez), sectional_num(m, p, e2, ez)
    assert close(k12, -3 * c / (4 * a * a), tol) and close(k13, c / (4 * a * a), tol) and close(k23, c / (4 * a * a), tol)
    assert close(-2 * a * (k12 + k13), c / a, 1e-3) and close(-2 * c * (k13 + k23), -c * c / (a * a), 1e-3)
    # an Einstein metric is only rescaled: the sphere S^n of radius r0 lives r0^2 / (2 (n - 1))
    for n, life in ((2, 0.5), (3, 0.25), (4, 1 / 6)):
        assert close(1.0 / (2 * (n - 1)), life, 1e-12)
    # scalar curvature: R' >= (2/n) R^2 gives R(t) >= R0 / (1 - (2/n) R0 t), with equality on the round sphere
    n, r0, t = 3, 1.0, 0.1
    assert close(n * (n - 1) / (r0 ** 2 - 2 * (n - 1) * t), 6 / (1 - 2 / n * 6 * t), 1e-12)
    assert close(n / (2 * 6.0), 0.25, 1e-12)


# ------------------------------------------------------------------ surfaces and the cigar
def check_surfaces():
    out = {}
    a, c = 1.0, 2.0                                              # an egg: semi-axes 1, 1, 2
    speed = lambda u: math.sqrt(a * a * math.cos(u) ** 2 + c * c * math.sin(u) ** 2)
    gauss = lambda u: c * c / (a * a * math.cos(u) ** 2 + c * c * math.sin(u) ** 2) ** 2
    area = simpson(lambda u: 2 * math.pi * a * math.sin(u) * speed(u), 0, math.pi, 2000)
    total = simpson(lambda u: gauss(u) * 2 * math.pi * a * math.sin(u) * speed(u), 0, math.pi, 2000)
    e = math.sqrt(1 - a * a / (c * c))
    assert rel(area, 2 * math.pi * a * a * (1 + c / (a * e) * math.asin(e)), 1e-9)
    assert rel(total, 4 * math.pi, 1e-9)                        # Gauss-Bonnet, chi = 2
    u, h = 0.8, 1e-4                                            # K of a surface of revolution, numerically
    rho, z = (lambda s: a * math.sin(s)), (lambda s: c * math.cos(s))
    d1 = lambda f: (f(u + h) - f(u - h)) / (2 * h)
    d2 = lambda f: (f(u + h) - 2 * f(u) + f(u - h)) / (h * h)
    k_num = d1(z) * (d1(rho) * d2(z) - d2(rho) * d1(z)) / (rho(u) * (d1(rho) ** 2 + d1(z) ** 2) ** 2)
    assert close(k_num, gauss(u), 1e-5)
    out['egg'] = (area, area / (8 * math.pi), gauss(0.0), gauss(math.pi / 2))
    assert close(4 * math.pi / (8 * math.pi), 0.5, 1e-12)       # the unit sphere: 1/2, as r^2 = 1 - 2t says
    # the cigar F = 1 / (e^{4t} + x^2 + y^2): K = 2 e^{4t} / (e^{4t} + r^2) and dF/dt = Laplacian of ln F
    big = lambda x, y, t: 1 / (math.exp(4 * t) + x * x + y * y)
    for x, y, t in ((0.0, 0.0, 0.0), (0.7, -0.4, 0.0), (1.5, 2.0, 0.3), (-0.2, 0.9, -0.5)):
        h = 1e-3
        ln = lambda p, q: math.log(big(p, q, t))
        lap = (ln(x + h, y) + ln(x - h, y) + ln(x, y + h) + ln(x, y - h) - 4 * ln(x, y)) / (h * h)
        ee, r2 = math.exp(4 * t), x * x + y * y
        assert close(-lap / (2 * big(x, y, t)), 2 * ee / (ee + r2), 1e-5)
        dt = (big(x, y, t + 1e-5) - big(x, y, t - 1e-5)) / 2e-5
        assert close(dt, lap, 1e-5)
        # the same metric is the first one pulled back by the dilation by e^{-2t}
        assert close(big(x, y, t), math.exp(-4 * t) * big(math.exp(-2 * t) * x, math.exp(-2 * t) * y, 0.0), 1e-12)
    for s in (0.0, 0.5, 1.3, 3.0):                              # polar form ds^2 + tanh^2 s dtheta^2
        r = math.sinh(s)
        assert close(math.sqrt(big(r, 0, 0)) * r, math.tanh(s), 1e-12)
        k = 2 / math.cosh(s) ** 2
        assert close(2 / (1 + r * r), k, 1e-12)
        f1, f2 = -2 * math.tanh(s), -2 / math.cosh(s) ** 2      # f = -2 ln cosh s
        assert close(f2 + k, 0, 1e-12)                          # Ric + Hess f = 0 along the meridian
        assert close(math.tanh(s) / math.cosh(s) ** 2 * f1 + k * math.tanh(s) ** 2, 0, 1e-12)   # and around
    total = simpson(lambda s: 2 / math.cosh(s) ** 2 * 2 * math.pi * math.tanh(s), 0, 20, 4000)
    assert close(total, 2 * math.pi, 1e-9)
    out['cigar'] = (2.0, 2 / math.cosh(3.0) ** 2, 2 * math.pi * math.tanh(3.0))
    return out


# ------------------------------------------------------------------ a neck on S^2 x S^1
def arclength(phi, h):
    s = [0.0]
    n = len(phi)
    for j in range(n):
        s.append(s[-1] + h * 0.5 * (phi[j] + phi[(j + 1) % n]))
    return s


def neck_run(n, length, r_neck, r_bell, stop, marks=()):
    """The Ricci flow of g = phi(x)^2 dx^2 + psi(x)^2 g_{S^2} on S^2 x S^1 (x of period `length`):
        psi_t = psi_ss - (1 - psi_s^2) / psi,    phi_t = 2 phi psi_ss / psi,    d/ds = (1/phi) d/dx,
    by explicit finite differences. Returns the history (t, min psi), snapshots, and the last state."""
    h = length / n
    psi = [r_neck + (r_bell - r_neck) * math.sin(math.pi * j / n) ** 2 for j in range(n)]
    phi = [1.0] * n
    t, hist, snaps, marks = 0.0, [], [], list(marks)
    while True:
        m = min(psi)
        hist.append((t, m))
        while marks and m <= marks[0]:
            snaps.append((t, arclength(phi, h), psi[:]))
            marks.pop(0)
        if m <= stop:
            break
        dt = min(0.2 * (h * min(phi)) ** 2, 0.005 * m * m)
        dpsi, dphi = [0.0] * n, [0.0] * n
        for j in range(n):
            jp = j + 1 if j + 1 < n else 0
            sp = (psi[jp] - psi[j]) / (h * 0.5 * (phi[j] + phi[jp]))
            sm = (psi[j] - psi[j - 1]) / (h * 0.5 * (phi[j] + phi[j - 1]))
            pss = (sp - sm) / (h * phi[j])
            ps = 0.5 * (sp + sm)
            dpsi[j] = pss - (1 - ps * ps) / psi[j]
            dphi[j] = 2 * phi[j] * pss / psi[j]
        psi = [psi[j] + dt * dpsi[j] for j in range(n)]
        phi = [phi[j] + dt * dphi[j] for j in range(n)]
        t += dt
    return hist, snaps, (psi, phi)


def time_at(hist, level):
    """The first time at which min psi is at most `level` (linear interpolation in psi^2)."""
    for (t0, m0), (t1, m1) in zip(hist, hist[1:]):
        if m1 <= level < m0 or (m1 <= level and m0 == level):
            w = (m0 * m0 - level * level) / (m0 * m0 - m1 * m1)
            return t0 + w * (t1 - t0)
    raise ValueError(level)


def check_neck():
    out = {}
    # a cylinder obeys r^2 = r0^2 - 2t
    hist, _, _ = neck_run(24, 6.0, 0.5, 0.5, 0.2)
    t, m = hist[-1]
    assert close(m * m + 2 * t, 0.25, 2e-3), (t, m)
    r0, r1, length = 0.5, 1.0, 6.0
    coarse, _, _ = neck_run(240, length, r0, r1, 0.1)
    hist, snaps, (psi, phi) = neck_run(480, length, r0, r1, 0.025, marks=(0.5, 0.38, 0.22, 0.025))
    assert rel(time_at(coarse, 0.1), time_at(hist, 0.1), 2e-3)  # the grid is fine enough
    slopes = []
    for hi, lo in ((0.02, 0.005), (0.005, 0.00125)):
        slopes.append((lo - hi) / (time_at(hist, math.sqrt(lo)) - time_at(hist, math.sqrt(hi))))
    slope0 = (hist[40][1] ** 2 - hist[0][1] ** 2) / (hist[40][0] - hist[0][0])
    # at the start 2 psi psi_t = 2 psi psi_ss - 2 at the neck, psi_ss = 2 (r1 - r0) pi^2 / length^2
    assert close(slope0, 2 * r0 * 2 * (r1 - r0) * math.pi ** 2 / length ** 2 - 2, 5e-3)
    assert -2 < slopes[1] < slopes[0] < slope0 < -1.6, (slope0, slopes)     # steeper and steeper, towards -2
    t_end, m_end = hist[-1]
    pinch = t_end + m_end * m_end / -slopes[1]
    assert max(psi) > 0.8                                       # the bells are still there
    out.update(slope0=slope0, slopes=slopes, pinch=pinch, bell=max(psi), naive=r0 * r0 / 2,
               stretch=max(phi), hist=hist, snaps=snaps)
    # two bells of radius R joined by a neck of radius r: the neck (r^2/2) goes before the bells (R^2/4)
    # exactly when r < R / sqrt(2)
    assert close((1 / math.sqrt(2)) ** 2 / 2, 1.0 / 4, 1e-12)
    return out


# ------------------------------------------------------------------ entropy and collapse
def check_entropy():
    out = {}
    for n in (1, 2, 3):
        omega = 2 * math.pi ** (n / 2) / math.gamma(n / 2)
        for tau, sigma in ((1.0, 1.0), (1.0, 0.5), (0.7, 2.0)):
            u = lambda r: (4 * math.pi * sigma) ** (-n / 2) * math.exp(-r * r / (4 * sigma))
            f = lambda r: r * r / (4 * sigma) + n / 2 * math.log(sigma / tau)
            df = lambda r: r / (2 * sigma)
            w = lambda r: omega * r ** (n - 1)
            top = 14 * math.sqrt(2 * sigma)
            mass = simpson(lambda r: u(r) * w(r), 0, top, 4000)
            ent = simpson(lambda r: (tau * df(r) ** 2 + f(r) - n) * u(r) * w(r), 0, top, 4000)
            fisher = simpson(lambda r: df(r) ** 2 * u(r) * w(r), 0, top, 4000)
            rho = tau / sigma
            assert close(mass, 1, 1e-7), (n, mass)
            assert close(ent, n / 2 * (rho - 1 - math.log(rho)), 1e-7), (n, tau, sigma, ent)
            assert close(fisher, n / (2 * sigma), 1e-7)
    out['w'] = 1.5 * (2 - 1 - math.log(2))                      # n = 3, tau / sigma = 2
    # balls of radius r >= pi in S^1 (length 2 pi) x R^2, the shape of (cigar) x R far from the tip
    vol = lambda r: simpson(lambda th: math.pi * (r * r - th * th), -math.pi, math.pi, 200)
    for r in (10.0, 100.0):
        assert rel(vol(r), 2 * math.pi ** 2 * r * r - 2 * math.pi ** 4 / 3, 1e-9)
    out['ratio'] = (vol(10.0) / 1e3, vol(100.0) / 1e6, 4 * math.pi / 3)
    assert out['ratio'][1] < out['ratio'][0] < out['ratio'][2]
    out['far'] = 100 + math.acosh(math.sqrt(2) * 100)           # 2 / cosh^2(s0 - r) <= 1 / r^2 on the ball
    assert close(2 / math.cosh(out['far'] - 100) ** 2, 1e-4, 1e-12)
    return out


# ------------------------------------------------------------------ figures
TXT = {
    'en': {'f1_title': 'The eight geometries under the Ricci flow',
           'f1_legend': 'squared lengths of the frame, 0 ≤ t ≤ 1', 'f1_end': 'singular time',
           'f2_left': 'A neck pinches', 'f2_cap': 'the radius ψ of the 2-spheres along the length s',
           'f2_right': 'The neck radius, squared', 'f2_slope': 'cylinder: slope −2', 'f2_comp': 'computed'},
    'sr': {'f1_title': 'Осам геометрија под Ричијевим током',
           'f1_legend': 'квадрати дужина репера, 0 ≤ t ≤ 1', 'f1_end': 'сингуларно време',
           'f2_left': 'Врат се стеже', 'f2_cap': 'полупречник ψ 2-сфера дуж дужине s',
           'f2_right': 'Квадрат полупречника врата', 'f2_slope': 'цилиндар: нагиб −2', 'f2_comp': 'израчунато'},
}


def eight_panels(lang, groups):
    ts = [k / 100 for k in range(101)]

    def sample(l):
        pts, y, f = [(0.0, 1.0, 1.0, 1.0)], [1.0, 1.0, 1.0], group_flow(l)
        for k in range(100):
            y = flow(f, y, 0.01, 20)
            pts.append((ts[k + 1], y[0], y[1], y[2]))
        return pts

    nil, sl2 = sample(NIL), sample(SL2)
    assert close(nil[-1][1], groups['nil 1'][0], 1e-9) and close(sl2[-1][1], groups['sl2 1'][0], 1e-6)
    return [
        ('S^{3}', [(t, 1 - 4 * t, 1 - 4 * t, 1 - 4 * t) for t in ts if t <= 0.25], 'T = 1/4'),
        ('E^{3}', [(t, 1.0, 1.0, 1.0) for t in ts], '1'),
        ('H^{3}', [(t, 1 + 4 * t, 1 + 4 * t, 1 + 4 * t) for t in ts], '1 + 4t'),
        ('S^{2}×R', [(t, 1 - 2 * t, 1 - 2 * t, 1.0) for t in ts if t <= 0.5], 'T = 1/2'),
        ('H^{2}×R', [(t, 1 + 2 * t, 1 + 2 * t, 1.0) for t in ts], '1 + 2t;  1'),
        ('Nil', nil, '(1 + 3t)^{±1/3}'),
        ('SL_{2}', sl2, f'{num(sl2[-1][1], lang)};  {num(sl2[-1][3], lang)}'),
        ('Sol', [(t, 1.0, 1.0, 1 + 4 * t) for t in ts], '1;  1 + 4t'),
    ]


def fig_eight(lang, groups):
    t = TXT[lang]
    body = [text(270, 28, t['f1_title'], WHITE, 14, 'middle', True)]
    w, hgt = 104.0, 84.0
    for idx, (name, pts, note) in enumerate(eight_panels(lang, groups)):
        col, row = idx % 4, idx // 4
        x0, top = 40.0 + col * 126, 62.0 + row * 120
        bot = top + hgt
        px = lambda s: x0 + w * s
        py = lambda v: bot - hgt * v / 5.0
        body.append(text(x0 + w / 2, top - 9, name, WHITE, 12, 'middle'))
        if name == 'SL_{2}':
            body.append(polyline([(x0 + w / 2 - 13 + s / 2, top - 21.5 - 1.6 * math.sin(2 * math.pi * s / 32))
                                  for s in range(33)], WHITE, 1.0))
        body.append(line((x0, top), (x0, bot), GREY, 0.8, opacity=0.7))
        body.append(line((x0, bot), (x0 + w, bot), GREY, 0.8, opacity=0.7))
        body.append(line((x0, py(1)), (x0 + w, py(1)), GREY, 0.5, dash='2 4', opacity=0.6))
        same12 = all(abs(p[1] - p[2]) < 1e-12 for p in pts)
        same13 = all(abs(p[1] - p[3]) < 1e-12 for p in pts)
        body.append(polyline([(px(p[0]), py(p[1])) for p in pts], BLUE, 1.8))
        if not same12:
            body.append(polyline([(px(p[0]), py(p[2])) for p in pts], BLUE, 1.8))
        body.append(polyline([(px(p[0]), py(p[3])) for p in pts], GOLD, 1.8, dash='5 4' if same13 else None))
        if pts[-1][0] < 1:
            body.append(dot((px(pts[-1][0]), bot), 2.8, PINK))
        body.append(text(x0 + 7, top + 11, note, GREY, 9.5))
        body.append(text(x0, bot + 12, '0', GREY, 9.5, 'middle'))
        body.append(text(x0 + w, bot + 12, '1', GREY, 9.5, 'middle'))
        if col == 0:
            for v in (0, 1, 5):
                body.append(text(x0 - 5, py(v) + 3.5, str(v), GREY, 9.5, 'end'))
    y = 304.0
    body.append(line((44, y - 4), (64, y - 4), BLUE, 1.8))
    body.append(text(70, y, 'e_{1}, e_{2}', WHITE, 11))
    body.append(line((116, y - 4), (136, y - 4), GOLD, 1.8))
    body.append(text(142, y, 'e_{3}', WHITE, 11))
    body.append(text(176, y, t['f1_legend'], GREY, 11))
    body.append(dot((412, y - 4), 2.8, PINK))
    body.append(text(420, y, t['f1_end'], GREY, 11))
    write('eight_flows', lang, body)


def fig_neck(lang, neck):
    t = TXT[lang]
    body = [text(150, 34, t['f2_left'], WHITE, 13, 'middle', True),
            text(427, 34, t['f2_right'], WHITE, 12, 'middle', True),
            line((300, 52), (300, 292), GREY, 0.6, opacity=0.5)]
    cx, cy, sc = 150.0, 172.0, 40.0
    body.append(line((24, cy), (276, cy), GREY, 0.5, dash='2 4', opacity=0.6))
    colours = (GREY, BLUE, PURPLE, PINK)
    for k, (time, s, psi) in enumerate(neck['snaps']):
        n = len(psi)
        half = [(s[j], psi[j]) for j in range(n // 2 + 1)]
        upper = [(cx - a * sc, cy - b * sc) for a, b in reversed(half)] + [(cx + a * sc, cy - b * sc) for a, b in half[1:]]
        lower = [(x, 2 * cy - y) for x, y in upper]
        body.append(polyline(upper, colours[k], 1.6))
        body.append(polyline(lower, colours[k], 1.6))
        body.append(text(30 + 64 * k, 66, f't = {num(time, lang, 3)}', colours[k], 10.5))
    body.append(text(150, 300, t['f2_cap'], GREY, 10.5, 'middle'))
    hist, pinch = neck['hist'], neck['pinch']
    xa, xb, ya, yb = 348.0, 508.0, 250.0, 92.0
    px = lambda time: xa + (xb - xa) * time / pinch
    py = lambda v: ya + (yb - ya) * v / 0.25
    body.append(line((xa, ya), (xb + 6, ya), GREY, 0.8, opacity=0.7))
    body.append(line((xa, ya), (xa, yb - 6), GREY, 0.8, opacity=0.7))
    start = max(0.0, pinch - 0.125)
    body.append(line((px(start), py(2 * (pinch - start))), (px(pinch), py(0)), GOLD, 1.4, dash='5 4'))
    body.append(polyline([(px(a), py(b * b)) for a, b in hist[::25] + [hist[-1]]], PINK, 1.8))
    body.append(text(xa - 6, py(0.25) + 4, num(0.25, lang), GREY, 10, 'end'))
    body.append(text(xa - 6, ya + 4, '0', GREY, 10, 'end'))
    body.append(text(xa, ya + 14, '0', GREY, 10, 'middle'))
    body.append(text(px(pinch), ya + 14, num(pinch, lang, 3), GREY, 10, 'middle'))
    body.append(text((xa + xb) / 2, ya + 14, 't', WHITE, 11, 'middle'))
    body.append(text(xa + 6, yb - 2, 'ψ^{2}', WHITE, 11))
    body.append(text(xa + 10, py(0.105), t['f2_comp'], PINK, 10.5))
    body.append(text(px(start) + 36, py(0.215) + 2, t['f2_slope'], GOLD, 10.5))
    write('neck', lang, body)


def main():
    check_frames()
    groups = check_groups()
    check_coordinates()
    surf = check_surfaces()
    neck = check_neck()
    ent = check_entropy()
    for key, (life, marks) in ((k, v) for k, v in groups.items() if k.startswith('berger')):
        print(f'{key}: life {life:.5f}; C/A = {marks[0.1][1]:.5f} at A = 0.1 (t = {marks[0.1][0]:.5f}), '
              f'{marks[0.01][1]:.6f} at A = 0.01')
    print('Nil at t = 1: A = %.4f, C = %.4f' % groups['nil 1'])
    print('SL2 at t = 1: A = %.4f, C = %.4f; far: A/t = %.4f, C = %.4f' % (groups['sl2 1'] + groups['sl2 far']))
    print('Sol from (2, 0.5, 1) at t = 10: A = %.4f, B = %.4f, C = %.4f' % tuple(groups['sol skew']))
    print('egg 1, 1, 2: area %.4f, life %.4f, K from %.2f (poles) to %.2f (equator)' % surf['egg'])
    print('cigar: K(0) = %.1f, K(s = 3) = %.4f, circumference at s = 3: %.4f' % surf['cigar'])
    print('neck: pinch at t = %.4f (cylinder alone: %.4f), slopes %.3f, %.3f, %.3f, bell %.4f, stretch %.3f'
          % (neck['pinch'], neck['naive'], neck['slope0'], neck['slopes'][0], neck['slopes'][1], neck['bell'],
             neck['stretch']))
    print('snapshots at t =', ', '.join(f'{s[0]:.4f}' for s in neck['snaps']))
    print('entropy: W = %.4f for n = 3, tau/sigma = 2; ratios %.4f (r = 10), %.4f (r = 100), flat %.4f; '
          'centre beyond %.2f' % ((ent['w'],) + ent['ratio'] + (ent['far'],)))
    for lang in ('en', 'sr'):
        fig_eight(lang, groups)
        fig_neck(lang, neck)
    print('all checks passed')


if __name__ == '__main__':
    main()
