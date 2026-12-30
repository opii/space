#!/usr/bin/env python3
"""Figures of lesson `matrices_linear_maps_determinant`.

  rank_one_map    the map x -> (x1 + 2 x2)(1, 1) of rank one: every line x1 + 2 x2 = c goes to the one point (c, c),
                  drawn in the same colour; the solutions of A x = (2, 2) are the line through x0 = (2, 0) parallel to
                  the kernel, and A x = (2, -1) has no solution
  trace_volume    left: the unit square and its image under I + hA for A = (2 1; 1 1), h = 1/4, with the two layers
                  h a11 and h a22 of the first order; right: the unit square and its image after the time 1/2 in the
                  three fields x' = Ax of trace zero, with the paths of the corners: rotation, shear, squeeze, area 1
  covector_lines  the covector (1, 2) as its level lines 0, 1, ..., 6; the arrow x = (4, 1) crosses six of them, the
                  steps (1, 1) and (-2, 1) of the second basis cross three and none

The script also checks every number of the lesson, with exact fractions and with its own elimination, inverse and
Leibniz sum: the matrices of the derivative, the two mirrors, the change of basis, the worked system, the determinant of
order four and its fourteen terms, the count of operations, Cramer's rule, the ellipsoid, the trace as the speed of
volume (by small steps, against the formulas), the dual basis and the seven exercises.

Usage: python3 figures/intro_matrices.py <out_dir>
"""
import math
import random
import re
import sys
from fractions import Fraction as Fr
from itertools import permutations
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


def ring(p, r, color, width):
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="#050811" stroke="{color}" '
            f'stroke-width="{width}"/>')


def arrow(p, q, color, width, head=9):
    """A segment from p to q with a filled head whose tip is q."""
    d = math.hypot(q[0] - p[0], q[1] - p[1])
    u = ((q[0] - p[0]) / d, (q[1] - p[1]) / d)
    c = (q[0] - head * u[0], q[1] - head * u[1])
    a = (c[0] - 0.42 * head * u[1], c[1] + 0.42 * head * u[0])
    b = (c[0] + 0.42 * head * u[1], c[1] - 0.42 * head * u[0])
    return [line(p, c, color, width),
            f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {a[0]:.2f} {a[1]:.2f} L {b[0]:.2f} {b[1]:.2f} Z" fill="{color}"/>']


def poly(points, color, opacity, stroke=None, width=1.8, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    e = f' stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"' if stroke else ''
    e += f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}"{e}/>'


def polyline(points, color, width, dash=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    e = f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"{e}/>'


def matrix(x, y, rows, color, size=12, dx=22, dy=16):
    """A small matrix: x is the middle of its first column, y the base line of its first row."""
    b = [text(x + dx * j, y + dy * i, str(r[j]).replace('-', '−'), color, size, 'middle')
         for i, r in enumerate(rows) for j in range(len(r))]
    top, low, l, r = y - 0.95 * size, y + dy * (len(rows) - 1) + 0.35 * size, x - 12, x + dx * (len(rows[0]) - 1) + 12
    for e, c in ((l, -6), (r, 6)):
        b.append(f'  <path d="M {e:.2f} {top:.2f} Q {e + c:.2f} {(top + low) / 2:.2f} {e:.2f} {low:.2f}" fill="none" '
                 f'stroke="{color}" stroke-width="1.2" stroke-linecap="round"/>')
    return b


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


# ---------------------------------------------------------------- exact linear algebra
def mat(rows):
    return [[Fr(x) for x in r] for r in rows]


def identity(n):
    return mat([[int(i == j) for j in range(n)] for i in range(n)])


def mul(A, B):
    return [[sum(A[i][j] * B[j][k] for j in range(len(B))) for k in range(len(B[0]))] for i in range(len(A))]


def app(A, x):
    return [sum(a * b for a, b in zip(r, x)) for r in A]


def row(v, A):
    return [sum(v[i] * A[i][j] for i in range(len(A))) for j in range(len(A[0]))]


def dotp(u, v):
    return sum(a * b for a, b in zip(u, v))


def transpose(A):
    return [list(c) for c in zip(*A)]


def add(A, B, c=1):
    return [[a + c * b for a, b in zip(r, s)] for r, s in zip(A, B)]


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def staircase(A):
    """Gauss's elimination: the staircase, its pivots, the sign of the exchanges, the count of the operations."""
    A = [r[:] for r in mat(A)]
    m, n, top, pivots, sign, ops = len(A), len(A[0]), 0, [], 1, 0
    for j in range(n):
        p = next((i for i in range(top, m) if A[i][j] != 0), None)
        if p is None:
            continue
        if p != top:
            A[top], A[p] = A[p], A[top]
            sign = -sign
        for i in range(top + 1, m):
            c = A[i][j] / A[top][j]
            ops += 1
            for k in range(j + 1, n):
                A[i][k] -= c * A[top][k]
                ops += 1
            A[i][j] = Fr(0)
        pivots.append(j)
        top += 1
    return A, pivots, sign, ops


def rank(A):
    return len(staircase(A)[1])


def det(A):
    B, pivots, sign, _ = staircase(A)
    return sign * math.prod(B[i][i] for i in range(len(B)))


def sgn(p):
    return (-1) ** sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p)))


def terms(A):
    """The terms of Leibniz's formula: one entry a_{s(j) j} from every column j."""
    n = len(A)
    return [sgn(s) * math.prod(A[s[j]][j] for j in range(n)) for s in permutations(range(n))]


def minor(A, i, j):
    return [r[:j] + r[j + 1:] for k, r in enumerate(A) if k != i]


def adj(A):
    n = len(A)
    return [[(-1) ** (i + j) * det(minor(A, j, i)) for j in range(n)] for i in range(n)]


def inv(A):
    d = det(A)
    return [[x / d for x in r] for r in adj(A)]


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + sum((4 if k % 2 else 2) * f(a + k * h) for k in range(1, n)))


SQUARE = [(0, 0), (1, 0), (1, 1), (0, 1)]
FIELDS = [(mat([[0, -1], [1, 0]]), lambda t: [[math.cos(t), -math.sin(t)], [math.sin(t), math.cos(t)]]),
          (mat([[0, 1], [0, 0]]), lambda t: [[1, t], [0, 1]]),
          (mat([[1, 0], [0, -1]]), lambda t: [[math.exp(t), 0], [0, math.exp(-t)]])]


def area(points):
    """The oriented area of a polygon."""
    return sum(p[0] * q[1] - q[0] * p[1] for p, q in zip(points, points[1:] + points[:1])) / 2


def carried(A, x, t, n=400):
    """Where the velocity x' = Ax carries the point x in the time t (Runge and Kutta), with the whole path."""
    A, x, h, path = [[float(a) for a in r] for r in A], [float(a) for a in x], t / n, [tuple(map(float, x))]
    step = lambda u, k, c: [a + c * b for a, b in zip(u, k)]
    for _ in range(n):
        k1 = app(A, x)
        k2 = app(A, step(x, k1, h / 2))
        k3 = app(A, step(x, k2, h / 2))
        k4 = app(A, step(x, k3, h))
        x = [a + h / 6 * (p + 2 * q + 2 * r + s) for a, p, q, r, s in zip(x, k1, k2, k3, k4)]
        path.append(tuple(x))
    return x, path


def checks():
    rnd = random.Random(7)
    some = lambda m, n: mat([[rnd.randint(-5, 5) for _ in range(n)] for _ in range(m)])

    # 1.C: the solution of y'' = -y from its place and velocity, by small steps
    y0, v0 = 0.7, -1.3
    y, v, h = y0, v0, 1e-3
    for _ in range(2000):                       # Runge and Kutta, up to t = 2
        k1 = (v, -y)
        k2 = (v + h / 2 * k1[1], -(y + h / 2 * k1[0]))
        k3 = (v + h / 2 * k2[1], -(y + h / 2 * k2[0]))
        k4 = (v + h * k3[1], -(y + h * k3[0]))
        y += h / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        v += h / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
    assert abs(y - (y0 * math.cos(2) + v0 * math.sin(2))) < 1e-9

    # 2.A: the derivative on 1, x, x^2 and on cos, sin
    N, J = mat([[0, 1, 0], [0, 0, 2], [0, 0, 0]]), mat([[0, 1], [-1, 0]])
    a, b, c = Fr(3), Fr(-2), Fr(5)
    assert app(N, [a, b, c]) == [b, 2 * c, 0]
    assert mul(N, mul(N, N)) == mat([[0] * 3] * 3) and mul(N, N) != mat([[0] * 3] * 3)
    assert mul(J, J) == mat([[-1, 0], [0, -1]]) and app(J, [a, b]) == [b, -a]

    # 2.B: two products and what each of them keeps and reverses; the trace
    R, S = mat([[0, -1], [1, 0]]), mat([[1, 0], [0, -1]])
    RS, SR = mul(R, S), mul(S, R)
    assert RS == mat([[0, 1], [1, 0]]) and SR == mat([[0, -1], [-1, 0]])
    assert app(RS, [1, 1]) == [1, 1] and app(RS, [1, -1]) == [-1, 1]
    assert app(SR, [1, -1]) == [1, -1] and app(SR, [1, 1]) == [-1, -1]
    for _ in range(20):
        A, B = some(3, 4), some(4, 3)
        assert trace(mul(A, B)) == trace(mul(B, A))

    # 2.C: rank and nullity of N: 1 + 2 = 3
    assert rank(N) == 2 and app(N, [1, 0, 0]) == [0, 0, 0] and 3 - rank(N) == 1

    # 2.D: the example of the figure in the basis (1, 1), (-2, 1); a mirror in another basis
    A, P = mat([[1, 2], [1, 2]]), mat([[1, -2], [1, 1]])
    assert inv(P) == [[Fr(1, 3), Fr(2, 3)], [Fr(-1, 3), Fr(1, 3)]]
    D = mul(inv(P), mul(A, P))
    assert D == mat([[3, 0], [0, 0]])
    assert trace(A) == trace(D) == 3 and det(A) == det(D) == 0 and rank(A) == rank(D) == 1
    assert app(A, [-2, 1]) == [0, 0]
    for _ in range(20):
        Q = some(2, 2)
        if det(Q):
            M = mul(inv(Q), mul(S, Q))
            assert trace(M) == 0 and det(M) == -1

    # 3.A: the worked system
    T = mat([[1, 2, 1, 1, 4], [2, 4, 3, 1, 9], [1, 2, 2, 0, 5]])
    A, E = [r[:4] for r in T], mat([[1, 0, 0], [-2, 1, 0], [1, -1, 1]])
    U = mat([[1, 2, 1, 1, 4], [0, 0, 1, -1, 1], [0, 0, 0, 0, 0]])
    assert staircase(T)[0] == U and mul(E, T) == U and staircase(T)[1] == [0, 2]
    for s in range(-3, 4):
        for t in range(-3, 4):
            x = [3 - 2 * s - 2 * t, s, 1 + t, t]
            assert app(A, x) == [4, 9, 5]
            assert x == [u + s * v + t * w for u, v, w in zip((3, 0, 1, 0), (-2, 1, 0, 0), (-2, 0, 1, 1))]
    assert rank(A) == 2 and app(A, [-2, 1, 0, 0]) == [0, 0, 0] and app(A, [-2, 0, 1, 1]) == [0, 0, 0]
    T6 = [r[:] for r in T]
    T6[2][4] = Fr(6)
    assert mul(E, T6)[2] == [0, 0, 0, 0, 1] and rank(T6) == 3

    # 3.B: the figure: a line x1 + 2 x2 = c goes to (c, c)
    A = mat([[1, 2], [1, 2]])
    for c in range(-2, 3):
        assert all(app(A, [c - 2 * u, u]) == [c, c] for u in (Fr(-1), Fr(0), Fr(3, 2)))
    assert app(A, [2, 0]) == [2, 2] and rank([[1, 2, 2], [1, 2, -1]]) == 2 and rank([[1, 2, 2], [1, 2, 2]]) == 1

    # 4.A: orders two and three; the field with two elements; det(I + I)
    for _ in range(20):
        A = some(3, 3)
        (a, b, c), (d, e, f), (g, h, i) = A
        assert det(A) == sum(terms(A)) == a * e * i + b * f * g + c * d * h - c * e * g - b * d * i - a * f * h
        assert det([[a, b], [d, e]]) == a * e - b * d
        assert det([[2 * x for x in r] for r in A]) == 8 * det(A)
        assert sum(A[0][j] * (-1) ** j * det(minor(A, 0, j)) for j in range(3)) == det(A)
        assert mul(A, adj(A)) == [[det(A) * int(p == q) for q in range(3)] for p in range(3)]
    two = add(identity(2), identity(2))
    assert det(two) == 4 and det(identity(2)) + det(identity(2)) == 2
    odd = lambda a11, a21, a12, a22: (a11 * a22 + a21 * a12 + a11 * a12) % 2
    B2 = (0, 1)
    for p in B2:
        for q in B2:
            for u in B2:
                for v in B2:
                    assert odd(p, q, u, v) == odd(u, v, p, q)                      # the exchange (-1 = 1)
                    for w in B2:
                        for z in B2:                                               # linear in the first column
                            assert odd((p + w) % 2, (q + z) % 2, u, v) == (odd(p, q, u, v) + odd(w, z, u, v)) % 2
    assert odd(1, 0, 0, 1) == 1 and odd(1, 0, 1, 0) == 1
    plus = [s for s in permutations(range(3)) if sgn(s) == 1]
    assert sorted(plus) == [tuple((i + k) % 3 for i in range(3)) for k in range(3)]

    # 4.B: the product rule and the transposed matrix
    for _ in range(20):
        A, B = some(4, 4), some(4, 4)
        assert det(mul(A, B)) == det(A) * det(B) and det(transpose(A)) == det(A)

    # 4.C: the determinant of order four, its terms, the count
    A = mat([[0, 1, 2, 1], [1, 2, 1, 0], [2, 5, 1, 1], [1, 3, 4, 3]])
    U, pivots, sign, _ = staircase(A)
    assert U == mat([[1, 2, 1, 0], [0, 1, 2, 1], [0, 0, -3, 0], [0, 0, 0, 2]]) and sign == -1
    assert det(A) == 6 and -(1 * 1 * (-3) * 2) == 6
    t = terms(A)
    assert len(t) == 24 and sum(x != 0 for x in t) == 14 and sum(t) == 6
    assert math.factorial(20) == 2432902008176640000 and f'{math.factorial(20):.1e}' == '2.4e+18'
    for n in (4, 20):
        while True:
            A = mat([[rnd.randint(1, 99) for _ in range(n)] for _ in range(n)])
            if rank(A) == n:
                break
        assert staircase(A)[3] == (n ** 3 - n) // 3
    assert (20 ** 3 - 20) // 3 + 19 == 2679

    # 4.D: the inverse of order two and Cramer's rule
    A = mat([[2, 1], [1, 3]])
    assert inv(A) == [[Fr(3, 5), Fr(-1, 5)], [Fr(-1, 5), Fr(2, 5)]]
    d, dx, dy = det(A), det([[5, 1], [10, 3]]), det([[2, 5], [1, 10]])
    assert (d, dx, dy) == (5, 5, 15) and (dx / d, dy / d) == (1, 3) and app(A, [1, 3]) == [5, 10]

    # 4.E: the ellipsoid by slices, its box, polar coordinates
    vol = simpson(lambda z: math.pi * 3 * 2 * (1 - z * z), -1, 1)
    assert abs(vol - 8 * math.pi) < 1e-9 and f'{8 * math.pi:.2f}' == '25.13' and 6 * 4 * 2 == 48
    assert abs(8 * math.pi / 48 - math.pi / 6) < 1e-15 and abs(4 * math.pi / 3 / 8 - math.pi / 6) < 1e-15
    r, p = 1.7, 0.6
    assert abs(math.cos(p) * r * math.cos(p) + r * math.sin(p) * math.sin(p) - r) < 1e-12
    assert abs(simpson(lambda x: abs(2 * x), -1, 1) - 2) < 1e-12 and 1 - 0 == 1           # x^2 covers [0, 1] twice

    # 4.F: the determinant near the identity; the terms of Leibniz's formula in the first order
    for n in (1, 2, 3, 4):
        for _ in range(5):
            A = some(n, n)
            near = lambda h: det(add(identity(n), A, h))
            # the coefficients c_0, ..., c_n of det(I + hA) from its values at h = 0, 1, ..., n
            V = [[Fr(h) ** k for k in range(n + 1)] for h in range(n + 1)]
            c = app(inv(V), [near(Fr(h)) for h in range(n + 1)])
            assert c[0] == 1 and c[1] == trace(A) and c[n] == det(A)
            assert near(Fr(-7, 3)) == sum(c[k] * Fr(-7, 3) ** k for k in range(n + 1))
            assert abs(near(Fr(1, 10 ** 6)) - 1 - trace(A) / 10 ** 6) < Fr(1, 10 ** 8)
    for s in permutations(range(4)):
        assert s == (0, 1, 2, 3) or sum(s[j] != j for j in range(4)) >= 2
    # one entry at a time: a layer or a shear
    for i in range(3):
        for j in range(3):
            E = [[Fr(5) if (p, q) == (i, j) else Fr(0) for q in range(3)] for p in range(3)]
            assert det(add(identity(3), E, Fr(1, 7))) == (1 + Fr(5, 7) if i == j else 1)
    # a field in space, its divergence and the Jacobian determinant of x + h v(x)
    field = lambda x: [x[0] * x[1], math.sin(x[2]) + x[1] ** 2, x[0] - x[2] ** 3]
    at, e = [0.4, -0.7, 1.1], 1e-5
    def jac(G):
        c = []
        for j in range(3):
            up, dn = at[:], at[:]
            up[j] += e
            dn[j] -= e
            c.append([(a - b) / (2 * e) for a, b in zip(G(up), G(dn))])
        return transpose(c)
    det3 = lambda M: sum(terms(M))
    div = at[1] + 2 * at[1] - 3 * at[2] ** 2
    assert abs(trace(jac(field)) - div) < 1e-8
    err = [abs(det3(jac(lambda x: [a + h * b for a, b in zip(x, field(x))])) - 1 - h * div) for h in (1e-2, 5e-3)]
    assert 3.9 < err[0] / err[1] < 4.1                                                  # an error of the order h^2
    # the flow of x' = Ax in space: the box of the three carried edges has the volume e^{t tr A}
    for _ in range(3):
        A = [[rnd.uniform(-1, 1) for _ in range(3)] for _ in range(3)]
        box = transpose([carried(A, x, 0.8)[0] for x in identity(3)])
        assert abs(det3(box) - math.exp(0.8 * trace(A))) < 1e-9
    # the three fields of trace zero
    t, (c, s) = 0.5, (math.cos(0.5), math.sin(0.5))
    for A, M in FIELDS:
        assert trace(A) == 0
        for x in ((1, 0), (1, 1), (0, 1), (-2, 3)):
            assert max(abs(a - b) for a, b in zip(carried(A, x, t)[0], app(M(t), x))) < 1e-10
        assert abs(area([app(M(t), x) for x in SQUARE]) - 1) < 1e-12
    # the sum over the edges of a box, in the orders 2, 3, 4
    for n in (2, 3, 4):
        A, M = some(n, n), some(n, n)
        col = transpose(M)
        parts = [det(transpose([app(A, a) if k == j else a for k, a in enumerate(col)])) for j in range(n)]
        assert sum(parts) == trace(A) * det(M)
    # the stretch: its speed, its sum over an orthonormal basis, its mean over the circle and over the sphere
    A = mat([[2, 1, 0], [-1, 1, 3], [4, 0, 2]])
    B = [[Fr(2, 3), Fr(2, 3), Fr(1, 3)], [Fr(-2, 3), Fr(1, 3), Fr(2, 3)], [Fr(1, 3), Fr(-2, 3), Fr(2, 3)]]
    assert mul(B, transpose(B)) == identity(3) and sum(dotp(app(A, u), u) for u in B) == trace(A) == 5
    u, h = [float(x) for x in B[0]], 1e-6
    size = lambda c: math.sqrt(sum((a + c * b) ** 2 for a, b in zip(u, app(A, u))))
    assert abs((size(h) - size(-h)) / (2 * h) - dotp(app(A, u), u)) < 1e-8
    P = mat([[2, 1], [-3, 5]])
    stretch = lambda M, v: dotp(app(M, v), v)
    ring_mean = simpson(lambda p: stretch(P, (math.cos(p), math.sin(p))), 0, 2 * math.pi) / (2 * math.pi)
    assert abs(ring_mean - 3.5) < 1e-9 and trace(P) == 7
    ball_mean = simpson(lambda z: simpson(lambda p: stretch(A, (math.sqrt(max(0, 1 - z * z)) * math.cos(p),
                        math.sqrt(max(0, 1 - z * z)) * math.sin(p), z)), 0, 2 * math.pi, 40), -1, 1, 40) / (4 * math.pi)
    assert abs(ball_mean - 5 / 3) < 1e-9
    # the worked example and the figure
    A, h = mat([[2, 1], [1, 1]]), Fr(1, 4)
    M = add(identity(2), A, h)
    assert trace(A) == 3 and det(A) == 1 and [app(M, x) for x in SQUARE] == [
        [0, 0], [Fr(3, 2), Fr(1, 4)], [Fr(7, 4), Fr(3, 2)], [Fr(1, 4), Fr(5, 4)]]
    assert h * A[0][0] == Fr(1, 2) and h * A[1][1] == Fr(1, 4) and Fr(1, 2) + Fr(1, 4) == Fr('0.75')
    assert det(M) == area([app(M, x) for x in SQUARE]) == Fr('1.8125') == 1 + Fr('0.75') + Fr('0.0625')
    assert h * h * det(A) == Fr('0.0625') and det(add(identity(2), A, Fr(1, 100))) == Fr('1.0301')
    assert f'{math.exp(0.03):.5f}' == '1.03045'

    # 5.A: three covectors on a + b x + c x^2; the arrow (4, 1)
    a, b, c = Fr(3), Fr(-2), Fr(5)
    q = lambda x: a + b * x + c * x * x
    assert q(1) == dotp((1, 1, 1), (a, b, c)) and b == dotp((0, 1, 0), (a, b, c))
    assert abs(simpson(lambda x: float(q(Fr(x))), 0, 1, 20) - float(dotp((1, Fr(1, 2), Fr(1, 3)), (a, b, c)))) < 1e-9
    assert dotp((1, 2), (4, 1)) == 6 == len([k for k in range(1, 100) if k <= 6])

    # 5.C: the same number in two bases; units
    P = mat([[1, -2], [1, 1]])
    assert app(inv(P), [4, 1]) == [2, -1] and row([1, 2], P) == [3, 0] and dotp((3, 0), (2, -1)) == 6
    assert [2 * u - v for u, v in zip((1, 1), (-2, 1))] == [4, 1]
    assert dotp((1, 2), (1, 1)) == 3 and dotp((1, 2), (-2, 1)) == 0
    assert 2 * 100 == 200 and Fr(3, 100) == Fr('0.03') and Fr('0.03') * 200 == 3 * 2 == 6

    # 5.D: the test of solvability of the worked system
    A = mat([[1, 2, 1, 1], [2, 4, 3, 1], [1, 2, 2, 0]])
    assert row([1, -1, 1], A) == [0, 0, 0, 0] and 4 - 9 + 5 == 0 and 4 - 9 + 6 == 1
    assert rank(transpose(A)) == rank(A) == 2

    # the exercises
    assert det([[1, 1, 0], [1, -1, 0], [0, 0, 1]]) == -2 and det([[1, 0, 1], [1, 1, 0], [0, 1, -1]]) == 0
    H = mat([[1, 1, 1], [0, 1, 2], [0, 0, 1]])
    half = [[x / 2 for x in r] for r in mul(N, N)]
    assert H == add(add(identity(3), N), half) and det(H) == 1
    for x in range(-3, 4):
        assert dotp((1, x, x * x), app(H, [a, b, c])) == q(x + 1)
    g = app(inv([[3, 2, 1], [2, 3, 1], [1, 2, 3]]), [39, 34, 26])
    assert g == [Fr(37, 4), Fr(17, 4), Fr(11, 4)]
    for a, b, c in ((2, 3, 5), (-1, 4, 7)):
        assert det([[1, 1, 1], [a, b, c], [a * a, b * b, c * c]]) == (b - a) * (c - a) * (c - b)
    assert (3 - 2) * (5 - 2) * (5 - 3) == 6 == 1 * 3 * 2
    A = mat([[-2, 0, 0], [0, 1, 0], [0, 0, 1]])
    assert abs(det(A)) * 5 == 10 and det(inv(A)) == Fr(-1, 2) and det([[3 * x for x in r] for r in A]) == -54 == 27 * -2
    P = mat([[1, 1], [2, 3]])
    assert inv(P) == mat([[3, -1], [-2, 1]]) and row([5, 2], P) == [9, 11]
    assert [9 * u + 11 * v for u, v in zip((3, -1), (-2, 1))] == [5, 2]
    A, side = mat([[1, 2], [3, Fr(-1, 2)]]), math.sqrt(2)                              # a square drop of the area 2
    drop = lambda t: area([carried(A, [side * x for x in v], t)[0] for v in SQUARE])
    assert trace(A) == Fr(1, 2) and abs(drop(2) - 2 * math.e) < 1e-8 and f'{2 * math.e:.2f}' == '5.44'
    assert abs((drop(1e-4) - 2) / 1e-4 - 1) < 1e-3 and 1 + -1 == 0


# ---------------------------------------------------------------- the figures
def fig_rank_one(lang):
    T = {'en': {'l': 'every line …', 'r': '… goes to one point', 'no': 'no solution'},
         'sr': {'l': 'свака права …', 'r': '… иде у једну тачку', 'no': 'нема решења'}}[lang]
    u, cy = 34, 164
    L = lambda x, y: (154 + u * x, cy - u * y)
    R = lambda x, y: (420 + u * x, cy - u * y)
    colour = {-2: PURPLE, -1: BLUE, 0: WHITE, 1: PINK, 2: GOLD}
    b = [text(154, 32, T['l'], WHITE, 13, 'middle', True), text(420, 32, T['r'], WHITE, 13, 'middle', True)]
    for Z in (L, R):
        b.append(line(Z(-3, 0), Z(3, 0), GREY, 0.8, opacity=0.6))
        b.append(line(Z(0, -3), Z(0, 3), GREY, 0.8, opacity=0.6))
    # the lines x1 + 2 x2 = c, from x1 = -3 to x1 = 3
    for c, col in colour.items():
        p, q = (-3, (c + 3) / 2), (3, (c - 3) / 2)
        assert p[0] + 2 * p[1] == q[0] + 2 * q[1] == c
        b.append(line(L(*p), L(*q), col, 1.8))
        e = L(*q)
        b.append(text(e[0] + 6, e[1] + 4, f'c = {c}'.replace('-', '−'), col, 11))
    k = L(-3, 1.5)
    b.append(text(k[0] - 6, k[1] + 4, 'ker A', WHITE, 11, 'end'))
    b += arrow(L(0, 0), L(-2, 1), WHITE, 3.2, 11)
    b += arrow(L(2, 0), L(0, 1), GOLD, 3.2, 11)
    b.append(dot(L(0, 0), 3, WHITE))
    b.append(dot(L(2, 0), 3.8, GOLD))
    b.append(text(L(2.1, 0)[0], L(0, 0.3)[1], 'x_{0}', GOLD, 13))
    b.append(text(L(0.85, 0)[0], L(0, 1.0)[1], '+ (−2, 1)', GOLD, 11))
    b.append(text(L(0.45, 0)[0], L(0, 2.35)[1], 'x_{1} + 2x_{2} = c', GREY, 12))
    b += arrow((262, 96), (304, 96), WHITE, 1.6, 8)
    b.append(text(283, 86, 'A', WHITE, 14, 'middle', True))
    # the image
    b.append(line(R(-3, -3), R(3, 3), GREY, 1.4))
    b.append(text(R(-2.95, 0)[0], R(0, -1.7)[1], 'im A', GREY, 11))
    for c, col in colour.items():
        b.append(dot(R(c, c), 5, col))
    b.append(text(R(1.72, 0)[0], R(0, 2.05)[1], 'b = (2, 2)', GOLD, 12, 'end'))
    b.append(ring(R(2, -1), 4.5, GREY, 1.6))
    b.append(text(R(2, 0)[0], R(0, -1.55)[1], '(2, −1)', GREY, 11, 'middle'))
    b.append(text(R(2, 0)[0], R(0, -1.98)[1], T['no'], GREY, 11, 'middle'))
    b.append(text(270, 300, 'A(x_{0} + t(−2, 1)) = b,   x_{0} = (2, 0)', GOLD, 12.5, 'middle', True))
    return b


def fig_trace(lang):
    T = {'en': {'l': 'one small step I + hA', 'r': 'trace zero: the area stays',
                'a': 'area = 1 + h tr A + h^{2} det A', 'n': 'h = ¼:  1 + 0.75 + 0.0625 = 1.8125',
                't': 'time t = ½, area 1', 'names': ('rotation', 'shear', 'squeeze')},
         'sr': {'l': 'један мали корак I + hA', 'r': 'траг нула: површина остаје',
                'a': 'површина = 1 + h tr A + h^{2} det A', 'n': 'h = ¼:  1 + 0,75 + 0,0625 = 1,8125',
                't': 'време t = ½, површина 1', 'names': ('ротација', 'смицање', 'стискање')}}[lang]
    b = [text(146, 30, T['l'], WHITE, 13, 'middle', True), text(420, 30, T['r'], WHITE, 13, 'middle', True)]
    # left: the unit square, two layers of the first order, the image under I + hA
    A, h, u = [[2, 1], [1, 1]], 0.25, 116
    Z = lambda x, y: (36 + u * x, 252 - u * y)
    image = [(x + h * (A[0][0] * x + A[0][1] * y), y + h * (A[1][0] * x + A[1][1] * y)) for x, y in SQUARE]
    assert image == [(0, 0), (1.5, 0.25), (1.75, 1.5), (0.25, 1.25)] and area(image) == 1.8125
    right = [(1, 0), (1 + h * A[0][0], 0), (1 + h * A[0][0], 1), (1, 1)]
    top = [(0, 1), (1, 1), (1, 1 + h * A[1][1]), (0, 1 + h * A[1][1])]
    assert area(right) == 0.5 and area(top) == 0.25 and area(image) - 1 - area(right) - area(top) == h * h
    b += [line(Z(0, 0), Z(2.0, 0), GREY, 0.8, opacity=0.6), line(Z(0, 0), Z(0, 1.62), GREY, 0.8, opacity=0.6)]
    b.append(poly([Z(*p) for p in SQUARE], WHITE, 0.16))
    b.append(poly([Z(*p) for p in right], PINK, 0.42))
    b.append(poly([Z(*p) for p in top], BLUE, 0.42))
    b.append(poly([Z(*p) for p in image], GOLD, 0.0, GOLD, 2.2))
    b.append(text(*Z(0.55, 0.52), '1', WHITE, 15, 'middle', True))
    b.append(text(Z(1.25, 0)[0], Z(0, 0.52)[1], 'ha_{11} = ½', WHITE, 11.5, 'middle'))
    b.append(text(Z(0.6, 0)[0], Z(0, 1.09)[1], 'ha_{22} = ¼', WHITE, 11.5, 'middle'))
    b.append(text(Z(1.54, 0)[0], Z(0, 0.18)[1], 'e_{1} + hAe_{1}', GOLD, 11.5))
    b.append(text(Z(0.1, 0)[0], Z(0, 1.38)[1], 'e_{2} + hAe_{2}', GOLD, 11.5))
    b.append(text(146, 284, T['a'], GOLD, 12.5, 'middle', True))
    b.append(text(146, 303, T['n'], GREY, 11.5, 'middle'))
    # right: three fields of trace zero after the time 1/2
    u, t = 50, 0.5
    for (M, flow), y0, col, name in zip(FIELDS, (120, 194, 266), (PINK, BLUE, PURPLE), T['names']):
        W = lambda x, y: (350 + u * x, y0 - u * y)
        img = [app(flow(t), p) for p in SQUARE]
        assert abs(area(img) - 1) < 1e-12
        b.append(poly([W(*p) for p in SQUARE], WHITE, 0.10, GREY, 1.1, '3 3'))
        b.append(poly([W(*p) for p in img], col, 0.32, col, 1.8))
        for p in SQUARE[1:]:
            b.append(polyline([W(*app(flow(t * k / 12), p)) for k in range(13)], WHITE, 1.1))
            b.append(dot(W(*app(flow(t), p)), 2.2, WHITE))
        b.append(dot(W(0, 0), 2.6, WHITE))
        b.append(text(486, y0 - 46, name, col, 12, 'middle', True))
        b += matrix(475, y0 - 24, [[int(x) for x in r] for r in M], WHITE)
    b.append(text(420, 303, T['t'], GREY, 11.5, 'middle'))
    return b


def fig_covector(lang):
    T = {'en': 'the arrow crosses six lines', 'sr': 'стрелица пресеца шест правих'}[lang]
    u = 58
    Z = lambda x, y: (52 + u * (x + 2.5), 40 + u * (2.7 - y))
    b = [line(Z(-2.5, 0), Z(5.2, 0), GREY, 0.8, opacity=0.6), line(Z(0, -1.6), Z(0, 2.7), GREY, 0.8, opacity=0.6)]
    # the level lines x1 + 2 x2 = k inside the window
    for k in range(7):
        left = (-2.5, (k + 2.5) / 2) if (k + 2.5) / 2 <= 2.7 else (k - 5.4, 2.7)
        right = (5.2, (k - 5.2) / 2) if (k - 5.2) / 2 >= -1.6 else (k + 3.2, -1.6)
        assert abs(left[0] + 2 * left[1] - k) < 1e-9 and abs(right[0] + 2 * right[1] - k) < 1e-9
        b.append(line(Z(*left), Z(*right), PURPLE, 1.5))
        p = Z(*left)
        if left[0] == -2.5:
            b.append(text(p[0] - 5, p[1] + 3, 'φ = 0' if k == 0 else str(k), PURPLE, 12, 'end', True))
        else:
            b.append(text(p[0] - 2, p[1] - 6, str(k), PURPLE, 12, 'middle', True))
    # x = 2 (1, 1) - (-2, 1)
    b.append(line(Z(1, 1), Z(2, 2), PINK, 1.8, '5 5'))
    b.append(line(Z(2, 2), Z(4, 1), BLUE, 2.4, '6 6'))
    b += arrow(Z(0, 0), Z(-2, 1), BLUE, 3, 11)
    b += arrow(Z(0, 0), Z(1, 1), PINK, 3, 11)
    b += arrow(Z(0, 0), Z(4, 1), GOLD, 3, 12)
    for k in range(1, 7):
        x = (4 * k / 6, k / 6)
        assert abs(x[0] + 2 * x[1] - k) < 1e-12
        b.append(dot(Z(*x), 3.6, WHITE))
    b += [dot(Z(k / 3, k / 3), 2.6, WHITE) for k in range(1, 4)]
    b.append(dot(Z(0, 0), 3.2, WHITE))
    b.append(text(Z(4.12, 0)[0], Z(0, 1.12)[1], 'x = (4, 1)', GOLD, 12, 'start', True))
    b.append(text(Z(-2.35, 0)[0], Z(0, 0.55)[1], '(−2, 1)', BLUE, 12))
    b.append(text(Z(1, 1)[0] + 13, Z(1, 1)[1] + 3, '(1, 1)', PINK, 11))
    b.append(text(270, 309, f'φ(x) = 1 · 4 + 2 · 1 = 6:  {T}', GOLD, 12.5, 'middle', True))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('rank_one_map', lang, fig_rank_one(lang))
        write('trace_volume', lang, fig_trace(lang))
        write('covector_lines', lang, fig_covector(lang))
    print('all checks passed')


if __name__ == '__main__':
    main()
