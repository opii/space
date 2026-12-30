#!/usr/bin/env python3
"""Figures of lesson `differential_chain_rule_jacobian`.

  square_parallelogram  left: a grid and the square with the corner p = (1, 1/2) and the side 0.4; right: their images
                        under F(x, y) = (x^2 - y^2, 2xy), that is z -> z^2, and the parallelogram that the differential
                        DF(p) = (2 -1; 1 2) makes of the square, with its two sides as arrows
  valley_pass           level lines of f = x^3 - 3x + y^2 at the whole numbers, its gradient at the points of a grid (all
                        arrows in one scale), the valley (1, 0) and the pass (-1, 0) with the level line f = 2 that
                        crosses itself there; one scale on both axes, so right angles are right angles

The script also checks every number of the lesson: the two counterexamples at the origin, the Jacobian matrices (against
small differences), the area of the image of the square (as a polygon), the piece of a ring, the chain rule for z^2 in
polar coordinates, the derivatives by r and phi, the gradient in polar coordinates, the mixed derivatives of Peano's
function, Taylor's formula, the valley and the pass, the source field, the area under the flow of the pendulum with
friction, the means of a function over circles, and the six exercises.

Usage: python3 figures/intro_differential.py <out_dir>
"""
import math
import re
import sys
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
BACK = '#050811'
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#fbbf24'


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


def plate(x, y, w, h):
    """A dark plate under a label, so that no line runs through its letters."""
    return f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="4" fill="{BACK}" fill-opacity="0.92"/>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def arrow(p, q, color, width, head=9, opacity=None):
    """A segment from p to q with a filled head whose tip is q."""
    d = math.hypot(q[0] - p[0], q[1] - p[1])
    head = min(head, 0.6 * d)
    u = ((q[0] - p[0]) / d, (q[1] - p[1]) / d)
    c = (q[0] - head * u[0], q[1] - head * u[1])
    a = (c[0] - 0.42 * head * u[1], c[1] + 0.42 * head * u[0])
    b = (c[0] + 0.42 * head * u[1], c[1] - 0.42 * head * u[0])
    o = f' fill-opacity="{opacity}"' if opacity else ''
    return [line(p, c, color, width, opacity=opacity),
            f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {a[0]:.2f} {a[1]:.2f} L {b[0]:.2f} {b[1]:.2f} Z" fill="{color}"{o}/>']


def poly(points, color, opacity, stroke=None, width=1.8, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    e = f' stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"' if stroke else ''
    e += f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}"{e}/>'


def polyline(points, color, width, dash=None, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    e = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"{e}/>'


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


# ---------------------------------------------------------------- the numbers
def near(x, shown):
    """x rounds to the number `shown`, given as a string with its decimals, for example '5.6267'."""
    unit = 10.0 ** -(len(shown.split('.')[1]) if '.' in shown else 0)
    return abs(x - float(shown)) <= unit / 2 * (1 + 1e-9)


def close(x, y, tol):
    if isinstance(x, (int, float)):
        return abs(x - y) <= tol
    return all(close(a, b, tol) for a, b in zip(x, y))


def partial(f, j, p, h=1e-5):
    """The partial derivative by the variable j, by a central difference; numbers or tuples as values."""
    a, b = list(p), list(p)
    a[j] += h
    b[j] -= h
    u, w = f(*a), f(*b)
    if isinstance(u, (int, float)):
        return (u - w) / (2 * h)
    return tuple((s - t) / (2 * h) for s, t in zip(u, w))


def jacobian(f, p, h=1e-5):
    """Rows of the matrix whose column j is the derivative by the variable j."""
    return [list(r) for r in zip(*(partial(f, j, p, h) for j in range(len(p))))]


def grad(f, p, h=1e-5):
    return [partial(f, j, p, h) for j in range(len(p))]


def hess(f, p, h=1e-3):
    n = len(p)

    def at(*steps):
        x = list(p)
        for j, c in steps:
            x[j] += c * h
        return f(*x)
    return [[(at((i, 1), (j, 1)) - at((i, 1), (j, -1)) - at((i, -1), (j, 1)) + at((i, -1), (j, -1))) / (4 * h * h)
             for j in range(n)] for i in range(n)]


def mul(A, B):
    return [[sum(A[i][j] * B[j][k] for j in range(len(B))) for k in range(len(B[0]))] for i in range(len(A))]


def det2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def area(points):
    """The area of a polygon."""
    return abs(sum(p[0] * q[1] - q[0] * p[1] for p, q in zip(points, points[1:] + points[:1]))) / 2


def sq(x, y):
    return x * x - y * y, 2 * x * y


def polar(r, t):
    return r * math.cos(t), r * math.sin(t)


def land(x, y):
    return x ** 3 - 3 * x + y * y


def land_grad(x, y):
    return 3 * x * x - 3, 2 * y


def border(a, b, s, n=400):
    """The border of the square with the lower left corner (a, b) and the side s, counterclockwise."""
    t = [k * s / n for k in range(n)]
    return ([(a + u, b) for u in t] + [(a + s, b + u) for u in t] + [(a + s - u, b + s) for u in t] +
            [(a, b + s - u) for u in t])


def carried(v, x, t, n=2000):
    """Where the velocity x' = v(x) carries the point x in the time t (Runge and Kutta)."""
    h, x = t / n, list(x)
    for _ in range(n):
        k1 = v(*x)
        k2 = v(*(a + h / 2 * b for a, b in zip(x, k1)))
        k3 = v(*(a + h / 2 * b for a, b in zip(x, k2)))
        k4 = v(*(a + h * b for a, b in zip(x, k3)))
        x = [a + h / 6 * (p + 2 * q + 2 * r + s) for a, p, q, r, s in zip(x, k1, k2, k3, k4)]
    return x


def circle_mean(f, p, rho, n=720):
    return sum(f(p[0] + rho * math.cos(2 * math.pi * k / n), p[1] + rho * math.sin(2 * math.pi * k / n))
               for k in range(n)) / n


def check_partial():
    f = lambda x, y: x * x * y
    assert close(grad(f, (1.3, -0.7)), (2 * 1.3 * -0.7, 1.3 ** 2), 1e-8)
    f = lambda x, y: x * y / (x * x + y * y) if (x, y) != (0, 0) else 0.0
    assert grad(f, (0, 0)) == [0, 0] and f(1e-9, 1e-9) == 0.5
    for t in (0.2, 1.1, 2.5):
        assert close(f(*polar(0.01, t)), math.sin(2 * t) / 2, 1e-12)
    g = lambda x, y: x * x * y / (x * x + y * y) if (x, y) != (0, 0) else 0.0
    assert close(g(0.3 * 2, 0.3 * 5), 0.3 * g(2, 5), 1e-12) and (g(1, 0), g(0, 1), g(1, 1)) == (0, 0, 0.5)


def check_square():
    J = lambda x, y: [[2 * x, -2 * y], [2 * y, 2 * x]]
    for p in ((1, 0.5), (-0.4, 1.3)):
        assert close(jacobian(sq, p), J(*p), 1e-7) and close(det2(J(*p)), 4 * (p[0] ** 2 + p[1] ** 2), 1e-12)
        h = (0.3, -0.2)
        step = [sum(a * b for a, b in zip(r, h)) for r in J(*p)]
        assert close([a + b + c for a, b, c in zip(sq(*p), step, sq(*h))], sq(p[0] + h[0], p[1] + h[1]), 1e-12)
        assert close(math.hypot(*sq(*h)), h[0] ** 2 + h[1] ** 2, 1e-12)
        assert complex(*p) ** 2 == complex(*sq(*p))
    r, t = 1.7, 0.6
    turn = [[2 * r * math.cos(t), -2 * r * math.sin(t)], [2 * r * math.sin(t), 2 * r * math.cos(t)]]
    assert close(J(*polar(r, t)), turn, 1e-12) and close(det2(turn), 4 * r * r, 1e-12)
    # the worked example: the exact area of the image of a square, against the polygon of its border
    assert J(1, 0.5) == [[2, -1], [1, 2]] and det2(J(1, 0.5)) == 5
    for s, factor in ((0.4, None), (0.1, '5.6267'), (0.01, '5.0603')):
        exact = 5 + 6 * s + 8 * s * s / 3
        assert close(area([sq(*q) for q in border(1, 0.5, s)]) / (s * s), exact, 1e-4)
        assert factor is None or near(exact, factor)
        assert close(det2(J(1 + s / 2, 0.5 + s / 2)), 5 + 6 * s + 2 * s * s, 1e-12)
        end = [a + s * b for a, b in zip(sq(1, 0.5), (2, 1))]
        assert close(sq(1 + s, 0.5), (end[0] + s * s, end[1]), 1e-12)


def check_polar_and_chain():
    for r, t in ((2, 0.7), (0.4, 2.9)):
        J = [[math.cos(t), -r * math.sin(t)], [math.sin(t), r * math.cos(t)]]
        assert close(jacobian(polar, (r, t)), J, 1e-8) and close(det2(J), r, 1e-12)
        assert close(mul([list(c) for c in zip(*J)], J), [[1, 0], [0, r * r]], 1e-12)
        # z^2 in two ways
        S = [[2 * r, 0], [0, 2]]
        x, y = polar(r, t)
        one = mul([[2 * x, -2 * y], [2 * y, 2 * x]], J)
        two = mul([[math.cos(2 * t), -r * r * math.sin(2 * t)], [math.sin(2 * t), r * r * math.cos(2 * t)]], S)
        assert close(one, two, 1e-12) and close(det2(one), 4 * r ** 3, 1e-12) and det2(S) == 4 * r
        # the derivatives by r and phi, forth and back, and the gradient in polar coordinates
        f = lambda x, y: math.exp(0.3 * x) * math.sin(y) + x * y
        fx, fy = grad(f, (x, y))
        fr, ft = grad(lambda r, t: f(*polar(r, t)), (r, t))
        c, s = math.cos(t), math.sin(t)
        assert close((fr, ft), (c * fx + s * fy, -r * s * fx + r * c * fy), 1e-7)
        assert close((fx, fy), (c * fr - s / r * ft, s * fr + c / r * ft), 1e-7)
        assert close((fx, fy), (fr * c - ft / r * s, fr * s + ft / r * c), 1e-7)
        # d x / d r and d r / d x are both cos phi
        assert close(partial(lambda x, y: math.hypot(x, y), 0, (x, y)), c, 1e-8)
    # the piece of a ring, exactly and as a polygon
    n, (r1, r2), (a, b) = 2000, (2, 2.1), (0, 0.1)
    ring = ([polar(r1, a + k * (b - a) / n) for k in range(n + 1)] +
            [polar(r2, b - k * (b - a) / n) for k in range(n + 1)])
    assert near((r2 ** 2 - r1 ** 2) / 2 * (b - a), '0.0205') and close(area(ring), 0.0205, 1e-8)
    assert close(2.05 * 0.1 * 0.1, 0.0205, 1e-12)
    # Euler's theorem for a form of the second degree and for a square root
    for f, k in ((lambda x, y: 3 * x * x - x * y + 2 * y * y, 2), (lambda x, y: math.sqrt(x * x + 5 * y * y), 1)):
        p = (0.8, -1.7)
        assert close(sum(a * b for a, b in zip(p, grad(f, p))), k * f(*p), 1e-7)


def check_gradient():
    f = lambda x, y: x * x + 4 * y * y
    assert f(2, 1) == 8 and close(grad(f, (2, 1)), (4, 8), 1e-8)
    for y in (-1, 0.3, 1, 2):
        assert close(f(4 - 2 * y, y) - 8, 8 * (y - 1) ** 2, 1e-12)


def check_second():
    f = lambda x, y: x * y * (x * x - y * y) / (x * x + y * y) if (x, y) != (0, 0) else 0.0
    for t in (0.3, 1.9):
        assert close(f(*polar(0.7, t)), 0.49 / 4 * math.sin(4 * t), 1e-12)
        assert close((partial(f, 0, (0, t)), partial(f, 1, (t, 0))), (-t, t), 1e-8)
    fx = lambda y: partial(f, 0, (0, y), 1e-7)
    fy = lambda x: partial(f, 1, (x, 0), 1e-7)
    assert close(((fx(1e-3) - fx(-1e-3)) / 2e-3, (fy(1e-3) - fy(-1e-3)) / 2e-3), (-1, 1), 1e-6)
    # Taylor's formula: the error divided by |h|^2 falls
    g = lambda x, y: math.exp(x) * math.cos(2 * y) + x * y * y
    p, H = (0.3, 0.4), hess(lambda x, y: math.exp(x) * math.cos(2 * y) + x * y * y, (0.3, 0.4))
    assert close(H[0][1], H[1][0], 1e-6)
    old = None
    for e in (0.1, 0.05, 0.025):
        h = (e, -2 * e)
        quad = sum(h[i] * H[i][j] * h[j] for i in range(2) for j in range(2)) / 2
        err = abs(g(p[0] + h[0], p[1] + h[1]) - g(*p) - sum(a * b for a, b in zip(h, grad(g, p))) - quad) / (5 * e * e)
        assert old is None or err < 0.6 * old
        old = err
    # the valley and the pass
    assert (land(1, 0), land(-1, 0), land(-3, 0)) == (-2, 2, -18) and land_grad(1, 0) == land_grad(-1, 0) == (0, 0)
    assert close(grad(land, (0.4, 1.1)), land_grad(0.4, 1.1), 1e-7)
    for x, a in ((1, 6), (-1, -6)):
        assert close(hess(land, (x, 0)), [[a, 0], [0, 2]], 1e-6) and a * 2 == 12 * x
    for s, t in ((0.3, -0.8), (-0.6, 0.2)):
        assert close(land(1 + s, t), -2 + 3 * s * s + t * t + s ** 3, 1e-12)
        assert close(land(-1 + s, t), 2 - 3 * s * s + t * t + s ** 3, 1e-12)
    for c in (1, -1):
        assert close(hess(lambda x, y: x * x + c * y ** 4, (0, 0), 1e-4), [[2, 0], [0, 0]], 1e-6)


def check_trace():
    div = lambda v, p: sum(row[i] for i, row in enumerate(jacobian(v, p)))
    assert close((div(lambda x, y: (x, y), (0.3, 2)), div(lambda x, y: (-y, x), (0.3, 2))), (2, 0), 1e-8)
    assert close(div(lambda *x: tuple(a / math.hypot(*x) ** 3 for a in x), (0.9, -1.1, 0.4)), 0, 1e-7)
    for h in (0.1, 0.01):
        A = [[1 + 2 * h, -h], [h, 1 + 2 * h]]
        assert close(det2(A), 1 + 4 * h + 5 * h * h, 1e-12)
    source = lambda x, y: (x / (x * x + y * y), y / (x * x + y * y))
    for p in ((0.7, -1.2), (2, 0.1)):
        J, r4 = jacobian(source, p), (p[0] ** 2 + p[1] ** 2) ** 2
        assert close((J[0][0], J[1][1]), ((p[1] ** 2 - p[0] ** 2) / r4, (p[0] ** 2 - p[1] ** 2) / r4), 1e-7)
    # the ring 1 <= r <= 2 after the time 4
    assert close([math.hypot(*carried(source, (r * 0.6, r * 0.8), 4)) for r in (1, 2)], (3, math.sqrt(12)), 1e-9)
    assert near(math.sqrt(12), '3.4641') and 12 - 9 == 4 - 1
    # the pendulum with friction: the differential of the flow by small differences
    v = lambda x, y, c=0.2: (y, -math.sin(x) - c * y)
    J = jacobian(lambda x, y: tuple(carried(v, (x, y), 10)), (0.4, 0.9), 1e-4)
    assert near(math.exp(-2), '0.1353') and close(det2(J), math.exp(-2), 1e-6)
    # Liouville's formula for a field whose divergence is not constant
    w = lambda x, y: (x * y, math.cos(x))
    J = jacobian(lambda x, y: tuple(carried(w, (x, y), 1)), (0.4, 0.3), 1e-4)
    n, s = 400, 0.0
    for k in range(n + 1):
        s += (0.5 if k in (0, n) else 1) / n * carried(w, (0.4, 0.3), k / n, 100)[1]
    assert close(det2(J), math.exp(s), 1e-5)
    # the Laplacian of the landscape, and its means over circles
    lap = lambda f, p: sum(hess(f, p)[i][i] for i in range(len(p)))
    assert close((lap(land, (1, 0)), lap(land, (-1, 0))), (8, -4), 1e-5)
    for rho in (0.1, 0.7, 2):
        assert close(circle_mean(land, (1, 0), rho), -2 + 2 * rho * rho, 1e-9) and close(rho ** 2 / 4 * 8, 2 * rho ** 2, 1e-12)
    # functions of the distance
    assert close(lap(lambda x, y: math.log(math.hypot(x, y)), (0.9, -1.1)), 0, 1e-5)
    p = (0.9, -1.1)
    assert close(lap(lambda x, y: 1 / math.hypot(x, y), p), 1 / math.hypot(*p) ** 3, 1e-5)
    q = (0.9, -1.1, 0.4)
    assert close(lap(lambda x, y, z: 1 / math.hypot(x, y, z), q), 0, 1e-5)


def check_exercises():
    g = grad(lambda x, y: x * x * y, (1, 2))
    assert close(g, (4, 1), 1e-8) and close((g[0] * 3 + g[1] * 4) / 5, 3.2, 1e-8) and near(math.sqrt(17), '4.123')
    # the inversion in the plane and in space
    for p in ((0.8, 1.5), (0.8, 1.5, -0.6)):
        r2 = sum(a * a for a in p)
        J = jacobian(lambda *x: tuple(a / sum(b * b for b in x) for a in x), p)
        n = len(p)
        assert close(J, [[((i == j) - 2 * p[i] * p[j] / r2) / r2 for j in range(n)] for i in range(n)], 1e-7)
        assert n == 3 or close(det2(J), -1 / r2 ** 2, 1e-7)
    # the carousel
    w, f = 0.8, lambda t, a: math.sin(t) * math.cos(a) + t * a
    t, a = 0.5, 1.2
    new = grad(lambda t, a: f(t, a + w * t), (t, a))
    old = grad(f, (t, a + w * t))
    assert close(new, (old[0] + w * old[1], old[1]), 1e-7)
    # one valley, and yet not the lowest point
    f = lambda x, y: x * x + y * y * (1 + x) ** 3
    assert f(-2, 3) == -5 and close(hess(f, (0, 0)), [[2, 0], [0, 2]], 1e-5) and close(grad(f, (0, 0)), (0, 0), 1e-9)
    grid = [(x / 10, y / 10) for x in range(-30, 31) for y in range(-30, 31) if (x, y) != (0, 0)]
    assert all(math.hypot(*grad(f, p)) > 0.05 for p in grid)
    # powers of the distance
    for p in ((0.9, -1.1), (0.9, -1.1, 0.4)):
        n, r = len(p), math.hypot(*p)
        for k in (-1, 0.5, 2, 3, 2 - n):
            f = lambda *x: math.hypot(*x) ** k
            H = hess(f, p)
            assert close(sum(H[i][i] for i in range(n)), k * (k + n - 2) * r ** (k - 2), 1e-4)


def checks():
    check_partial()
    check_square()
    check_polar_and_chain()
    check_gradient()
    check_second()
    check_trace()
    check_exercises()


# ---------------------------------------------------------------- figure 1
def square_parallelogram(lang):
    T = {'en': ('square with the side 0.4', 'its image under F', 'under DF(p)'),
         'sr': ('квадрат странице 0,4', 'његова слика при F', 'при DF(p)')}[lang]
    x0, x1, y0, y1, s, step = 0.6, 1.6, 0.1, 1.1, 0.4, 0.1
    A = lambda x, y: (28 + 196 * (x - x0), 270 - 196 * (y - y0))
    B = lambda u, v: (352 + 69 * u, 284 - 69 * (v - 0.12))
    many = lambda a, b, n=60: [a + (b - a) * k / n for k in range(n + 1)]
    b = []
    for k in range(11):
        c = x0 + k * step
        d = y0 + k * step
        o = 0.75 if k % 2 == 0 else 0.4
        b.append(line(A(c, y0), A(c, y1), GREY, 0.8, opacity=o * 0.6))
        b.append(line(A(x0, d), A(x1, d), GREY, 0.8, opacity=o * 0.6))
        b.append(polyline([B(*sq(c, y)) for y in many(y0, y1)], GREY, 0.8, opacity=o * 0.6))
        b.append(polyline([B(*sq(x, d)) for x in many(x0, x1)], GREY, 0.8, opacity=o * 0.6))
    q = border(1, 0.5, s, 40)
    b.append(poly([A(*p) for p in q], BLUE, 0.28, BLUE, 2.2))
    b.append(poly([B(*sq(*p)) for p in q], BLUE, 0.28, BLUE, 2.2))
    P = sq(1, 0.5)
    # the corners F(p), F(p) + s(2, 1), F(p) + s(2, 1) + s(-1, 2), F(p) + s(-1, 2)
    par = [(P[0] + s * u, P[1] + s * v) for u, v in ((0, 0), (2, 1), (1, 3), (-1, 2))]
    b.append(poly([B(*p) for p in par], GOLD, 0.16, GOLD, 1.6, '5 4'))
    b += arrow(B(*P), B(*par[1]), GOLD, 2.4) + arrow(B(*P), B(*par[3]), GOLD, 2.4)
    b += [dot(A(1, 0.5), 4, WHITE), dot(B(*P), 4, WHITE)]
    a = A(1, 0.5)
    b += [plate(a[0] - 19, a[1] + 3, 14, 15), text(a[0] - 12, a[1] + 14.5, 'p', WHITE, 13, 'middle', True)]
    a = B(*P)
    b += [plate(a[0] - 34, a[1] + 5, 32, 16), text(a[0] - 18, a[1] + 17.5, 'F(p)', WHITE, 13, 'middle', True)]
    b += arrow((238, 112), (298, 112), WHITE, 1.8) + [text(266, 102, 'F', WHITE, 14, 'middle', True)]
    b.append(text(126, 54, '(x, y)', WHITE, 14, 'middle', True))
    b.append(text(420, 28, 'F(x, y) = (x² − y², 2xy)', WHITE, 14, 'middle', True))
    b.append(text(126, 298, T[0], BLUE, 12.5, 'middle'))
    b.append(text(412, 306, T[1], BLUE, 12.5, 'end'))
    b.append(text(424, 306, T[2], GOLD, 12.5))
    write('square_parallelogram', lang, b)


# ---------------------------------------------------------------- figure 2
def roots(c):
    """The real zeros of x^3 - 3x - c, by bisection between the critical points -1 and 1."""
    g = lambda x: x ** 3 - 3 * x - c
    out = []
    for a, b in ((-20, -1), (-1, 1), (1, 20)):
        if g(a) * g(b) > 0:
            continue
        for _ in range(80):
            m = (a + b) / 2
            a, b = (m, b) if g(a) * g(m) > 0 else (a, m)
        out.append((a + b) / 2)
    return out


def level(c, xmin):
    """The level line f = c as polylines: y^2 = c + 3x - x^3."""
    y = lambda x: math.sqrt(max(0.0, c + 3 * x - x ** 3))
    r = roots(c)
    parts = []
    spans = [(xmin, r[0])] + ([(r[1], r[2])] if len(r) == 3 else [])
    for k, (a, b) in enumerate(spans):
        if b <= a:
            continue
        # the points are dense where the line crosses the x-axis and stands upright: at one end or at both ends
        part = (lambda t: math.sin(math.pi / 2 * t)) if k == 0 else (lambda t: (1 - math.cos(math.pi * t)) / 2)
        up = [(x, y(x)) for x in (a + (b - a) * part(i / 400) for i in range(401))]
        parts.append(up + [(x, -u) for x, u in reversed(up)])
    return parts


def valley_pass(lang):
    words = {'en': ('valley (1, 0)', 'pass (−1, 0)'), 'sr': ('долина (1, 0)', 'превој (−1, 0)')}
    T = words[lang]
    A = lambda x, y: (270 + 100 * x, 160 - 100 * y)
    inside = lambda p, m=4: m <= p[0] <= 540 - m and m <= p[1] <= 320 - m
    b = []

    def draw(c, color, width, opacity=None):
        for part in level(c, -2.66):
            run = []
            for p in [A(*q) for q in part] + [(-1, -1)]:
                if inside(p):
                    run.append(p)
                    continue
                if len(run) > 1:
                    b.append(polyline(run, color, width, opacity=opacity))
                run = []
    # the levels lie one apart, so the lines are dense where the ground is steep
    for c in range(-10, 11):
        if c != 2:
            draw(c, BLUE, 1.1, 0.75)
    draw(2, GOLD, 2.2)
    # one unit of the gradient is 4.5 points long; the columns pass through the valley and the pass
    for x in [-2.6] + [0.4 * i - 1.8 for i in range(10)] + [2.12]:
        for y in (-1.25, -0.75, -0.25, 0.25, 0.75, 1.25):
            g = land_grad(x, y)
            p = A(x, y)
            q = (p[0] + 4.5 * g[0], p[1] - 4.5 * g[1])
            assert inside(p, 8) and inside(q, 8)
            if 4.5 * math.hypot(*g) > 3:
                b += arrow(p, q, PINK, 1.7, 7)
    v, s = A(1, 0), A(-1, 0)
    w = [max(6.6 * len(t[i]) for t in words.values()) for i in (0, 1)]   # the same plates in both languages
    b += [plate(v[0] + 8, v[1] - 9, w[0], 18), text(v[0] + 12, v[1] + 4.5, T[0], WHITE, 12.5, bold=True)]
    b += [plate(s[0] - 8 - w[1], s[1] - 9, w[1], 18), text(s[0] - 12, s[1] + 4.5, T[1], WHITE, 12.5, 'end', True)]
    b += [dot(v, 5, WHITE), dot(s, 5, WHITE)]
    b.append(text(*A(-0.62, 0.93), 'f = 2', GOLD, 12.5, 'middle', True))
    write('valley_pass', lang, b)


if __name__ == '__main__':
    checks()
    for lang in ('en', 'sr'):
        square_parallelogram(lang)
        valley_pass(lang)
    print('all numbers checked; figures written to', OUT)
