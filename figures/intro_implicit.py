#!/usr/bin/env python3
"""Figures of lesson `implicit_function_lagrange_multipliers`.

  folium_tangents           the folium of Descartes x^3 + y^3 = 3xy with its tangents at (3/2, 3/2), slope -1, at
                            (2/3, 4/3), slope 4/5, and at (4^(1/3), 2^(1/3)), vertical; the mirror y = x, the
                            asymptote x + y = -1, and the crossing of two branches at the origin
  ellipse_touching_circles  the ellipse 2x^2 + 2xy + 2y^2 = 3 with the circles around 0 of the radii 1 and sqrt(3),
                            which touch it at the points of extreme distance, the gradients of f = x^2 + y^2 and of
                            F = 2x^2 + 2xy + 2y^2 there, and a circle that crosses the ellipse at another point,
                            where the two gradients have different directions

The script also checks every number of the lesson: the system of two equations with the steps of Newton's method, the
two maps that are not one-to-one, the slopes and the parametrization of the folium, the gradients of sphere and torus,
the tip of the cone, the determinant near the identity, the skew matrices, the ellipse, the eigenvector of a symmetric
matrix, the largest product, the multiplier as a rate, Gibbs's weights with three levels, and the six exercises.

Usage: python3 figures/intro_implicit.py <out_dir>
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


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def circle(p, r, color, width, dash=None):
    e = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"{e}/>')


def arrow(p, q, color, width, head=9):
    """A segment from p to q with a filled head whose tip is q."""
    d = math.hypot(q[0] - p[0], q[1] - p[1])
    u = ((q[0] - p[0]) / d, (q[1] - p[1]) / d)
    c = (q[0] - head * u[0], q[1] - head * u[1])
    a = (c[0] - 0.42 * head * u[1], c[1] + 0.42 * head * u[0])
    b = (c[0] + 0.42 * head * u[1], c[1] - 0.42 * head * u[0])
    return [line(p, c, color, width),
            f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {a[0]:.2f} {a[1]:.2f} L {b[0]:.2f} {b[1]:.2f} Z" fill="{color}"/>']


def polyline(points, color, width, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    e = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
            f'stroke-linejoin="round"{e}/>')


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


# ---------------------------------------------------------------- small linear algebra
def near(x, shown):
    """x rounds to the number `shown`, given as a string with its decimals, for example '1.0571'."""
    unit = 10.0 ** -(len(shown.split('.')[1]) if '.' in shown else 0)
    return abs(x - float(shown)) <= unit / 2 * (1 + 1e-9)


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


def dot_(u, v):
    return sum(a * b for a, b in zip(u, v))


def norm(u):
    return math.sqrt(dot_(u, u))


def mat(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def ap(A, v):
    return [dot_(row, v) for row in A]


def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1) ** j * A[0][j] * det([r[:j] + r[j + 1:] for r in A[1:]]) for j in range(len(A)))


def inv2(A):
    d = det(A)
    return [[A[1][1] / d, -A[0][1] / d], [-A[1][0] / d, A[0][0] / d]]


def grad(f, p, h=1e-5):
    out = []
    for i in range(len(p)):
        a, b = list(p), list(p)
        a[i] += h
        b[i] -= h
        out.append((f(a) - f(b)) / (2 * h))
    return out


def root(f, a, b):
    fa = f(a)
    assert fa * f(b) < 0
    for _ in range(200):
        m = (a + b) / 2
        if f(m) * fa > 0:
            a = m
        else:
            b = m
    return (a + b) / 2


# ---------------------------------------------------------------- the numbers of the lesson
def check_inverse():
    # 1.B: the system x^2 + y = 3, x + y^2 = 5 at (1, 2)
    f = lambda p: [p[0] ** 2 + p[1], p[0] + p[1] ** 2]
    J = lambda p: [[2 * p[0], 1], [1, 2 * p[1]]]
    assert f([1, 2]) == [3, 5] and J([1, 2]) == [[2, 1], [1, 4]] and det(J([1, 2])) == 7
    B = inv2(J([1, 2]))
    assert all(close(7 * B[i][j], [[4, -1], [-1, 2]][i][j]) for i in range(2) for j in range(2))
    step = ap(B, [0.1, 0])
    assert near(step[0], '0.0571') and near(step[1], '-0.0143')
    y, p, steps = [3.1, 5], [1.0, 2.0], []
    for _ in range(6):
        r = [a - b for a, b in zip(f(p), y)]
        d = ap(inv2(J(p)), r)
        p = [a - b for a, b in zip(p, d)]
        steps.append(p)
    exact = steps[-1]
    assert norm([a - b for a, b in zip(f(exact), y)]) < 1e-14
    assert near(steps[0][0], '1.057143') and near(steps[0][1], '1.985714')
    assert near(steps[0][0], '1.0571') and near(steps[0][1], '1.9857')
    for q in (steps[1], exact):                                             # the second step has these digits right
        assert near(q[0], '1.05542') and near(q[1], '1.98610')
    err = [max(abs(a - b) for a, b in zip(s, exact)) for s in steps]
    assert near(err[0], '0.0017') and err[1] < 2e-6 and err[2] < 1e-11      # the error is squared
    # the contraction T x = x + A^-1 (y - f x) with the fixed A = Df(1, 2) halves distances near (1, 2)
    T = lambda q: [a + b for a, b in zip(q, ap(B, [u - v for u, v in zip(y, f(q))]))]
    rnd = random.Random(1)
    for _ in range(500):
        a = [1 + rnd.uniform(-.2, .2), 2 + rnd.uniform(-.2, .2)]
        b = [1 + rnd.uniform(-.2, .2), 2 + rnd.uniform(-.2, .2)]
        Ta, Tb = T(a), T(b)
        assert norm([u - v for u, v in zip(Ta, Tb)]) <= .5 * norm([u - v for u, v in zip(a, b)])
    q = [1.0, 2.0]
    for _ in range(80):
        q = T(q)
    assert norm([a - b for a, b in zip(q, exact)]) < 1e-13
    # Heron's step is Newton's step for x^2 = c
    for x, c in ((1.5, 2), (3, 7), (-2, 5)):
        assert close(x - (x * x - c) / (2 * x), (x + c / x) / 2)
    # 1.C: (e^x cos y, e^x sin y)
    g = lambda p: [math.exp(p[0]) * math.cos(p[1]), math.exp(p[0]) * math.sin(p[1])]
    for _ in range(50):
        p = [rnd.uniform(-1, 1), rnd.uniform(-3, 3)]
        D = [grad(lambda q: g(q)[i], p) for i in range(2)]
        assert close(det(D), math.exp(2 * p[0]), 1e-7)
        assert norm([a - b for a, b in zip(g(p), g([p[0], p[1] + 2 * math.pi]))]) < 1e-12
    # x + 2 x^2 sin(1/x): derivative 1 at 0, but -1 at 1/(2 pi k)
    u = lambda x: x + 2 * x * x * math.sin(1 / x) if x else 0.0
    du = lambda x: 1 + 4 * x * math.sin(1 / x) - 2 * math.cos(1 / x)
    assert abs(u(1e-6) / 1e-6 - 1) < 3e-6
    for k in (1, 10, 1000):
        x = 1 / (2 * math.pi * k)
        assert close(du(x), -1, 1e-9) and u(x * (1 + 1e-4 / k)) < u(x) < u(x * (1 - 1e-4 / k))


def folium(x, y):
    return x ** 3 + y ** 3 - 3 * x * y


C4, C2 = 4 ** (1 / 3), 2 ** (1 / 3)


def check_folium():
    rnd = random.Random(2)
    for _ in range(50):
        x, y = rnd.uniform(-2, 2), rnd.uniform(-2, 2)
        d = grad(lambda p: folium(*p), [x, y])
        assert close(d[0], 3 * (x * x - y), 1e-7) and close(d[1], 3 * (y * y - x), 1e-7)
    s = lambda x, y: -(x * x - y) / (y * y - x)
    assert folium(1.5, 1.5) == 0 and s(1.5, 1.5) == -1
    assert close(folium(2 / 3, 4 / 3), 0) and close(s(2 / 3, 4 / 3), 4 / 5)
    y = root(lambda y: folium(.67, y), 1.2, 1.4)
    assert near(4 / 3 + 4 / 5 * (.67 - 2 / 3), '1.33600') and near(y, '1.33599') and 1.33599 < y < 1.336
    # the slope against a difference along the curve
    h = 1e-5
    a, b = (root(lambda y: folium(2 / 3 + e, y), 1.2, 1.4) for e in (h, -h))
    assert close((a - b) / (2 * h), .8, 1e-7)
    # the vertical tangent
    assert close(folium(C4, C2), 0) and close(C2 ** 2, C4) and near(C4, '1.5874') and near(C2, '1.2599')
    assert abs(C4 ** 2 - C2) > 1
    # y^2 = x and the equation: y^6 + y^3 - 3y^3 = y^3 (y^3 - 2)
    for y in (0, C2):
        assert close(folium(y * y, y), 0)
    # the parametrization
    for t in (-3, -.5, 0, .3, 1, 2, 7):
        x, y = 3 * t / (1 + t ** 3), 3 * t * t / (1 + t ** 3)
        assert close(folium(x, y), 0)
    assert all(close(3 * t / (1 + t ** 3), a) and close(3 * t * t / (1 + t ** 3), b)
               for t, a, b in ((1, 1.5, 1.5), (2, 2 / 3, 4 / 3), (2 ** (-1 / 3), C4, C2)))
    # near 0: for x > 0 one point below the line y = x and one above
    for x in (.01, .1, 1):
        assert root(lambda y: folium(x, y), 0, x) < x < root(lambda y: folium(x, y), x, math.sqrt(3 * x))
    # several equations: the solution of the system of 1.B moves with the right side by the columns of the inverse
    f = lambda c: newton_system(c)
    a, b = f(3 + 1e-4), f(3 - 1e-4)
    assert close((a[0] - b[0]) / 2e-4, 4 / 7, 1e-6) and close((a[1] - b[1]) / 2e-4, -1 / 7, 1e-6)


def newton_system(c):
    x, y = 1.0, 2.0
    for _ in range(30):
        u, v = x * x + y - c, x + y * y - 5
        d = 4 * x * y - 1
        x, y = x - (2 * y * u - v) / d, y - (2 * x * v - u) / d
    return x, y


def check_level_sets():
    rnd = random.Random(3)
    # sphere: the gradient of |x|^2 is 2x
    p = [rnd.uniform(-1, 1) for _ in range(5)]
    assert all(close(a, 2 * b, 1e-7) for a, b in zip(grad(lambda x: dot_(x, x), p), p))
    # torus: the gradient has the length 2r
    R, r = 2.0, .7
    T = lambda x: (math.hypot(x[0], x[1]) - R) ** 2 + x[2] ** 2
    for _ in range(40):
        a, b = rnd.uniform(0, 7), rnd.uniform(0, 7)
        w = R + r * math.cos(b)
        x = [w * math.cos(a), w * math.sin(a), r * math.sin(b)]
        assert close(T(x), r * r) and close(norm(grad(T, x)), 2 * r, 1e-7)
    # cone: (1, 0, 1) and (1, 0, -1) lie on it, their sum does not
    K = lambda x: x[0] ** 2 + x[1] ** 2 - x[2] ** 2
    assert K([1, 0, 1]) == K([1, 0, -1]) == 0 and K([2, 0, 0]) == 4 and grad(K, [0, 0, 0]) == [0, 0, 0]
    # det(I + hH) = 1 + h tr H + O(h^2), and det(A + hH) = 1 + h tr(A^-1 H) + O(h^2) for det A = 1
    for h in (.1, .3):
        assert close(det([[1 + h, 2 * h], [3 * h, 1 - h]]), 1 - 7 * h * h)
        assert close(det([[1 + h, 0], [0, 1 + h]]), 1 + 2 * h + h * h)
    for _ in range(20):
        a, b, c = (rnd.uniform(.5, 2) for _ in range(3))
        A = [[a, b], [c, (1 + b * c) / a]]
        H = [[rnd.uniform(-1, 1) for _ in range(2)] for _ in range(2)]
        h = 1e-5
        d = (det([[A[i][j] + h * H[i][j] for j in range(2)] for i in range(2)]) -
             det([[A[i][j] - h * H[i][j] for j in range(2)] for i in range(2)])) / (2 * h)
        B = mat(inv2(A), H)
        assert close(det(A), 1) and close(d, B[0][0] + B[1][1], 1e-8)
    # trace 0: (a, b; c, -a) = c * rotation + (b + c) * shear + a * squeeze
    for a, b, c in ((1, 2, 3), (-2, .5, 4)):
        M = [[a, -c + (b + c)], [c, -a]]
        assert M == [[a, b], [c, -a]]
    # skew matrices of order 3 are cross products with w = (H21, H02, H10)
    w = [rnd.uniform(-1, 1) for _ in range(3)]
    H = [[0, -w[2], w[1]], [w[2], 0, -w[0]], [-w[1], w[0], 0]]
    x = [rnd.uniform(-1, 1) for _ in range(3)]
    cr = [w[1] * x[2] - w[2] * x[1], w[2] * x[0] - w[0] * x[2], w[0] * x[1] - w[1] * x[0]]
    assert all(close(a, b) for a, b in zip(ap(H, x), cr))
    assert [n * (n - 1) // 2 for n in (2, 3)] == [1, 3] and [n * n - 1 for n in (2, 3)] == [3, 8]


def entropy(p):
    return -sum(a * math.log(a) for a in p if a > 0)


def gibbs(E, b):
    w = [math.exp(-b * e) for e in E]
    return [a / sum(w) for a in w], sum(w)


def check_lagrange():
    rnd = random.Random(4)
    # 4.B: the ellipse 2x^2 + 2xy + 2y^2 = 3
    q = lambda x, y: 2 * x * x + 2 * x * y + 2 * y * y
    for x, y, l, f in ((math.sqrt(.5), math.sqrt(.5), 1 / 3, 1), (math.sqrt(1.5), -math.sqrt(1.5), 1, 3)):
        assert close(q(x, y), 3) and close(x * x + y * y, f) and close(f, 3 * l)
        assert close(2 * x, l * (4 * x + 2 * y)) and close(2 * y, l * (2 * x + 4 * y))
    far = [math.sqrt(3 / q(math.cos(k / 500), math.sin(k / 500))) for k in range(3142)]
    assert close(min(far), 1, 1e-5) and close(max(far), math.sqrt(3), 1e-5)
    # a symmetric matrix of order 3: climb on the sphere; at the top Ax = lx
    B = [[rnd.uniform(-1, 1) for _ in range(3)] for _ in range(3)]
    A = [[B[i][j] + B[j][i] for j in range(3)] for i in range(3)]
    v = [1.0, .2, -.3]
    for _ in range(20000):
        w = [a + .1 * b for a, b in zip(v, ap(A, v))]
        v = [a / norm(w) for a in w]
    l = dot_(v, ap(A, v))
    assert norm([a - l * b for a, b in zip(ap(A, v), v)]) < 1e-9
    for _ in range(300):
        u = [rnd.gauss(0, 1) for _ in range(3)]
        assert dot_(u, ap(A, u)) <= l * dot_(u, u) + 1e-12
    # 4.C: the largest product
    for _ in range(300):
        n = rnd.randint(2, 6)
        x = [rnd.random() for _ in range(n)]
        assert math.prod(x) <= (sum(x) / n) ** n + 1e-15
    # 4.D: the rectangle
    assert 10 ** 2 / 4 == 25 and 10 / 2 == 5 and 5.5 ** 2 == 30.25 == 11 ** 2 / 4 and 30.25 - 25 == 5.25
    # 4.E: three levels
    E = [0, 1, 2]
    p, Z = gibbs(E, math.log(2))
    assert all(close(a, b) for a, b in zip(p, (4 / 7, 2 / 7, 1 / 7))) and close(Z, 7 / 4)
    assert close(dot_(p, E), 4 / 7) and near(math.log(2), '0.6931')
    assert near(entropy(p), '0.9557') and close(entropy(p), math.log(7) - 10 / 7 * math.log(2))
    assert near(entropy([3 / 7, 4 / 7, 0]), '0.6829') and near(entropy([5 / 7, 0, 2 / 7]), '0.5983')
    for k in range(1, 100):
        t = 2 / 7 * k / 100
        s = [3 / 7 + t, 4 / 7 - 2 * t, t]
        assert close(sum(s), 1) and close(dot_(s, E), 4 / 7) and entropy(s) <= entropy(p) + 1e-15
    # S = beta U + ln Z, dS/dU = beta, and every mean between the extremes belongs to one beta
    E = [0, .3, 1.1, 2.5]
    U = lambda b: dot_(gibbs(E, b)[0], E)
    for b in (-2, -.5, .1, 1, 3):
        p, Z = gibbs(E, b)
        assert close(entropy(p), b * U(b) + math.log(Z))
        assert all(close(-math.log(a) - 1, math.log(Z) - 1 + b * e) for a, e in zip(p, E))
        h = 1e-5
        dS = entropy(gibbs(E, b + h)[0]) - entropy(gibbs(E, b - h)[0])
        assert close(dS / (U(b + h) - U(b - h)), b, 1e-6)
        assert close((U(b + h) - U(b - h)) / (2 * h), -sum(a * (e - U(b)) ** 2 for a, e in zip(p, E)), 1e-7)
    for m in (.01, .5, 1.2, 2.4):
        assert close(U(root(lambda b: U(b) - m, -60, 400)), m)


def check_exercises():
    # 1: Kepler's equation E - e sin E = M
    e = .968
    M = lambda E: E - e * math.sin(E)
    assert all(M((k + 1) / 100) > M(k / 100) for k in range(-700, 700)) and close(M(2 * math.pi), 2 * math.pi)
    for E in (0, .3, 1, 3, 5):
        h = 1e-5
        a, b = (root(lambda u: M(u) - M(E) - d, E - 1, E + 1) for d in (h, -h))
        assert close((a - b) / (2 * h) * (1 - e * math.cos(E)), 1, 1e-4)
        assert 1 / (1 - e * math.cos(E)) <= 1 / (1 - e) + 1e-12
    assert near(1 / (1 - e), '31') and close(1 / (1 - e), 31.25)
    # 2: the roots x, y as functions of their sum and their product
    for x, y in ((3, 1), (.5, -2), (1.3, 1.2)):
        J = [[1, 1], [y, x]]
        K = [[x / (x - y), -1 / (x - y)], [-y / (x - y), 1 / (x - y)]]
        P = mat(J, K)
        assert close(det(J), x - y) and all(close(P[i][j], i == j) for i in range(2) for j in range(2))
    for t in (1 + 1e-3, 1 - 1e-3):
        assert abs(t * t - 2 * t + 1 - 1e-6) < 1e-15
    # 3: x + y on xy = 1
    for k in range(1, 400):
        x = k / 50
        assert x + 1 / x >= 2 and -x - 1 / x <= -2
    # 4: light over the mirror y = 0
    way = lambda x: math.hypot(x, 1) + math.hypot(3 - x, 2)
    assert close(way(1), 3 * math.sqrt(2)) and close(math.hypot(3, 3), 3 * math.sqrt(2))
    assert all(way(k / 100) > way(1) for k in range(-300, 600) if k != 100)
    assert close(1 / math.hypot(1, 1), 2 / math.hypot(2, 2))
    # 5: two levels with the mean 4/5
    p, _ = gibbs([0, 1], -math.log(4))
    assert close(p[0], 1 / 5) and close(p[1], 4 / 5) and near(math.log(4), '1.386')
    for b in (-1.5, 0, 2):
        assert close(gibbs([0, 1], b)[0][1], 1 / (math.exp(b) + 1))
    # 6: the boosts
    e = [[1, 0], [0, -1]]
    for t in (-1, .4, 2):
        A = [[math.cosh(t), math.sinh(t)], [math.sinh(t), math.cosh(t)]]
        M = mat(mat([[A[j][i] for j in range(2)] for i in range(2)], e), A)
        assert all(close(M[i][j], e[i][j], 1e-12) for i in range(2) for j in range(2))


# ---------------------------------------------------------------- figure 1: the folium
def fig_folium(lang):
    sr = lang == 'sr'
    s, ox, oy = 78.0, 148.0, 191.0
    P = lambda x, y: (ox + s * x, oy - s * y)
    top, bottom, left, right = 48, 304, 20, 330
    body = [text(270, 30, 'Декартов лист: где је y функција од x' if sr else
                 'The folium of Descartes: where y is a function of x', WHITE, 15, 'middle', True)]
    body.append(line((left, oy), (right, oy), GREY, 1, opacity=0.6))
    body.append(line((ox, bottom), (ox, top), GREY, 1, opacity=0.6))
    body += [text(right - 2, oy + 16, 'x', GREY, 13, 'end'), text(ox - 8, top + 10, 'y', GREY, 13, 'end')]
    for k in (1, 2):
        body.append(line(P(k, -.04), P(k, .04), GREY, 1))
        body.append(text(P(k, 0)[0], oy + 16, str(k), GREY, 11, 'middle'))
    body.append(line(P(-.04, 1), P(.04, 1), GREY, 1))
    body.append(text(ox - 8, P(0, 1)[1] + 4, '1', GREY, 11, 'end'))
    # the mirror y = x
    m = min((right - ox) / s, (oy - top) / s)
    body.append(line(P(-1.15, -1.15), P(m, m), GREY, 1, '3 5', 0.8))
    body.append(text(P(m, m)[0] + 6, P(m, m)[1] + 9, 'y = x', GREY, 12))

    def curve(ts):
        pts = [P(3 * t / (1 + t ** 3), 3 * t * t / (1 + t ** 3)) for t in ts]
        return [q for q in pts if left <= q[0] <= right and top <= q[1] <= bottom]
    loop = [math.tan(math.pi / 2 * k / 400) for k in range(400)]
    body.append(polyline(curve(loop) + [P(0, 0)], BLUE, 3))
    body.append(polyline(curve([-k / 1000 for k in range(0, 800)]), BLUE, 3))
    body.append(polyline(curve([-1 / (k / 1000) for k in range(1, 800)]), BLUE, 3))
    # the tangents
    for (x, y), (u, v), c in (((1.5, 1.5), (1, -1), GOLD), ((2 / 3, 4 / 3), (1, .8), PINK), ((C4, C2), (0, 1), PURPLE)):
        k = .62 / math.hypot(u, v)
        body.append(line(P(x - k * u, y - k * v), P(x + k * u, y + k * v), c, 2.4))
        body.append(dot(P(x, y), 4.5, c))
    body.append(circle(P(0, 0), 7, WHITE, 2))
    # the legend
    x0 = 352
    rows = [(BLUE, 'x^{3} + y^{3} = 3xy', None),
            (GOLD, 'нагиб −1' if sr else 'slope −1', 'у тачки (3/2, 3/2)' if sr else 'at (3/2, 3/2)'),
            (PINK, 'нагиб 4/5' if sr else 'slope 4/5', 'у тачки (2/3, 4/3)' if sr else 'at (2/3, 4/3)'),
            (PURPLE, 'вертикална тангента' if sr else 'vertical tangent',
             'у тачки (∛4, ∛2)' if sr else 'at (∛4, ∛2)'),
            (WHITE, 'две гране се секу' if sr else 'two branches cross',
             'у тачки (0, 0)' if sr else 'at (0, 0)')]
    y = 78
    for c, a, b in rows:
        body.append(circle((x0, y - 4), 5, c, 2) if c == WHITE else line((x0 - 7, y - 4), (x0 + 7, y - 4), c, 3))
        body.append(text(x0 + 16, y, a, c, 13))
        if b:
            body.append(text(x0 + 16, y + 17, b, c, 13))
            y += 49
        else:
            y += 34
    write('folium_tangents', lang, body)


# ---------------------------------------------------------------- figure 2: the ellipse and the circles
def fig_ellipse(lang):
    sr = lang == 'sr'
    s, ox, oy = 68.0, 172.0, 180.0
    P = lambda x, y: (ox + s * x, oy - s * y)
    body = [text(270, 30, 'На крајњим растојањима кругови додирују елипсу' if sr else
                 'At the extreme distances the circles touch the ellipse', WHITE, 15, 'middle', True)]
    body.append(circle(P(0, 0), s, GREY, 1.6))
    body.append(circle(P(0, 0), s * math.sqrt(3), GREY, 1.6))
    r2 = math.sqrt(.5)
    e = lambda t: (r2 * (math.cos(t) + math.sqrt(3) * math.sin(t)), r2 * (math.cos(t) - math.sqrt(3) * math.sin(t)))
    pts = [e(2 * math.pi * k / 240) for k in range(241)]
    assert all(close(2 * x * x + 2 * x * y + 2 * y * y, 3) for x, y in pts)
    # a point where the circle crosses the ellipse
    q = e(math.radians(222))
    body.append(circle(P(0, 0), s * math.hypot(*q), GREY, 1.2, '4 5'))
    body.append(polyline([P(*p) for p in pts], BLUE, 3))
    body.append(dot(P(0, 0), 3, WHITE))
    body.append(text(ox - 8, oy + 5, '0', WHITE, 13, 'end'))
    k = .15
    for (x, y), c in (((r2, r2), WHITE), ((math.sqrt(1.5), -math.sqrt(1.5)), WHITE), (q, WHITE)):
        g, f = (4 * x + 2 * y, 2 * x + 4 * y), (2 * x, 2 * y)
        body += arrow(P(x, y), P(x + k * g[0], y + k * g[1]), PINK, 5.5, 13)
        body += arrow(P(x, y), P(x + k * f[0], y + k * f[1]), GOLD, 2.4, 9)
        body.append(dot(P(x, y), 4.5, c))
    # radii to the two extreme points
    body.append(line(P(0, 0), P(r2 * .93, r2 * .93), WHITE, 1.2, '2 4'))
    body.append(line(P(0, 0), P(1.17, -1.17), WHITE, 1.2, '2 4'))
    body.append(text(P(.30, .42)[0] - 6, P(.30, .42)[1], '1', WHITE, 13, 'end'))
    body.append(text(P(.42, -.28)[0], P(.42, -.28)[1], '√3', WHITE, 13))
    # the legend
    x0 = 326
    y = 76
    body.append(line((x0 - 7, y - 4), (x0 + 7, y - 4), BLUE, 3))
    body.append(text(x0 + 16, y, '2x^{2} + 2xy + 2y^{2} = 3', BLUE, 13))
    y += 32
    body.append(line((x0 - 7, y - 4), (x0 + 7, y - 4), GREY, 1.6))
    body.append(text(x0 + 16, y, 'кругови око 0' if sr else 'circles around 0', GREY, 13))
    y += 32
    body += arrow((x0 - 8, y - 4), (x0 + 9, y - 4), GOLD, 2.4, 9)
    body.append(text(x0 + 16, y, '∇f,  f = x^{2} + y^{2}', GOLD, 13))
    y += 27
    body += arrow((x0 - 8, y - 4), (x0 + 9, y - 4), PINK, 5, 12)
    body.append(text(x0 + 16, y, '∇F,  F = 2x^{2} + 2xy + 2y^{2}', PINK, 13))
    y += 38
    for a, b in ((('растојање 1:' if sr else 'distance 1:'), '∇f = ⅓ ∇F'),
                 (('растојање √3:' if sr else 'distance √3:'), '∇f = ∇F'),
                 (('друге тачке:' if sr else 'other points:'), '∇f ≠ λ ∇F')):
        body.append(text(x0 - 7, y, a, WHITE, 13))
        body.append(text(x0 + 92, y, b, WHITE, 13))
        y += 24
    write('ellipse_touching_circles', lang, body)


def main():
    check_inverse()
    check_folium()
    check_level_sets()
    check_lagrange()
    check_exercises()
    for lang in ('en', 'sr'):
        fig_folium(lang)
        fig_ellipse(lang)
    print('all numbers of the lesson checked; figures written to', OUT)


if __name__ == '__main__':
    main()
