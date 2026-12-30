#!/usr/bin/env python3
"""Figures of lesson `eigenvalues_quadratic_forms_conics` (eigenvalues, quadratic forms and conics).

  conic_axes        the ellipse 2x² + 2xy + 2y² = 3 with its principal axes, the inscribed circle of the
                    radius 1 and the circumscribed circle of the radius √3
  quadrics_gallery  six surfaces of the second order in a computed orthogonal projection; the lines that lie
                    on the hyperboloid of one sheet, on the cone and on the saddle are drawn as straight lines;
                    the parts that face away from the viewer are dimmed (sign of the normal)

The script also checks every number of the page.

Usage: python3 figures/intro_conics.py <out_dir>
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


def ring(p, r, color, width, dash=None):
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"{extra}/>')


def poly(points, color, opacity):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    return f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}"/>'


def polyline(points, color, width, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in points)
    o = f' stroke-opacity="{opacity}"' if opacity else ''
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


def shown(value, digits, text_):
    """The number of the page is the computed one, to the digits shown."""
    assert f'{value:.{digits}f}' == text_, (value, text_)


def mul(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]


def ap(A, x):
    return tuple(sum(a * b for a, b in zip(row, x)) for row in A)


def turn(A):
    return [list(row) for row in zip(*A)]


def det(A):
    if len(A) == 1:
        return A[0][0]
    return sum((-1) ** j * A[0][j] * det([row[:j] + row[j + 1:] for row in map(list, A[1:])]) for j in range(len(A)))


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def form(A, x):
    return dotp(x, ap(A, x))


def signature(A):
    """(p, m) of a symmetric matrix of fractions, by completing squares."""
    A = [[Fr(a) for a in row] for row in A]
    n, plus, minus = len(A), 0, 0
    while n:
        i = next((i for i in range(n) if A[i][i] != 0), None)
        if i is None:
            pair = next(((i, j) for i in range(n) for j in range(i) if A[i][j] != 0), None)
            if pair is None:
                break
            i, j = pair                                         # no square: put x_i + x_j for x_i
            P = [[Fr(r == c) + Fr(r == j and c == i) for c in range(n)] for r in range(n)]
            A = mul(mul(turn(P), A), P)
        d = A[i][i]
        plus, minus = plus + (d > 0), minus + (d < 0)
        keep = [k for k in range(n) if k != i]
        A = [[A[r][c] - A[r][i] * A[i][c] / d for c in keep] for r in keep]
        n -= 1
    return plus, minus


SPOTS = [(Fr(0), Fr(0)), (Fr(1), Fr(0)), (Fr(2), Fr(-3)), (Fr(-5, 2), Fr(7, 3))]


def checks_eigen():
    """Section 1: the characteristic equation, powers, the shear, symmetric matrices."""
    for a, b, c, d in ((2, 1, 1, 2), (4, 1, 2, 3), (1, -5, 7, 3)):
        for l in (-2, 0, 1, 3):
            assert det([[a - l, b], [c, d - l]]) == l * l - (a + d) * l + (a * d - b * c)
    A = [[2, 1], [1, 2]]
    assert ap(A, (1, 1)) == (3, 3) and ap(A, (1, -1)) == (1, -1) and det(A) == 3
    assert [l for l in range(-9, 10) if l * l - 4 * l + 3 == 0] == [1, 3]
    P = [[1, 0], [0, 1]]
    for k in range(11):
        assert [[2 * x for x in row] for row in P] == [[3 ** k + 1, 3 ** k - 1], [3 ** k - 1, 3 ** k + 1]]
        tenth, P = P, mul(P, A)
    assert tenth == [[29525, 29524], [29524, 29525]] and det(tenth) == 29525 ** 2 - 29524 ** 2 == 59049 == 3 ** 10
    S, P = [[1, 5], [0, 1]], [[1, 0], [0, 1]]
    for k in range(6):
        assert P == [[1, 5 * k], [0, 1]]
        P = mul(P, S)
    # the three types: the discriminant of l^2 - t l + 1 for a rotation, a shear and a squeeze
    for M, sign in (([[0, -1], [1, 1]], -1), ([[1, 3], [0, 1]], 0), ([[2, 1], [1, 1]], 1)):
        D = trace(M) ** 2 - 4
        assert det(M) == 1 and (D > 0) - (D < 0) == sign
    k = (3 + math.sqrt(5)) / 2
    assert close(k + 1 / k, 3) and close(k * k - 3 * k + 1, 0)
    for a, b, d in ((2, 1, 2), (5, 2, 8), (1, 2, 1), (-3, 0.5, 4)):
        root = math.sqrt((a - d) ** 2 + 4 * b * b)
        l1, l2 = (a + d + root) / 2, (a + d - root) / 2
        assert close(l1 + l2, a + d) and close(l1 * l2, a * d - b * b) and l1 > l2
        u, v = (b, l1 - a), (b, l2 - a)
        assert close(dotp(u, v), 0) and all(close(x, l1 * y) for x, y in zip(ap([[a, b], [b, d]], u), u))


def checks_forms():
    """Section 2: principal axes, extreme values, completed squares, signatures, the tests of positivity."""
    A, r2 = [[2, 1], [1, 2]], math.sqrt(2)
    for xi, eta in ((1, 0), (0, 1), (0.3, -1.7), (2.5, 0.4)):
        x, y = (xi - eta) / r2, (xi + eta) / r2
        assert close(form(A, (x, y)), 3 * xi ** 2 + eta ** 2) and close(x * x + y * y, xi ** 2 + eta ** 2)
    assert (math.sqrt(3 / 3), math.sqrt(3 / 1)) == (1, math.sqrt(3))
    x = 1 / r2                                                  # the points on the two diagonals
    assert close(form(A, (x, x)), 3) and close(math.hypot(x, x), 1)
    x = math.sqrt(1.5)
    assert close(form(A, (x, -x)), 3) and close(math.hypot(x, x), math.sqrt(3))
    values = [form(A, (math.cos(t), math.sin(t))) for t in (math.pi * k / 360 for k in range(720))]
    assert close(min(values), 1) and close(max(values), 3) and close(sum(values) / 720, (3 + 1) / 2)
    P = [[Fr(1), Fr(2)], [Fr(-1), Fr(3)]]
    for a, b, d in ((2, 1, 2), (-3, 4, 1), (5, -2, 7)):
        B = [[a, b], [b, d]]
        for x, y in SPOTS:
            assert form(B, (x, y)) == a * x * x + 2 * b * x * y + d * y * y
            assert form(B, ap(P, (x, y))) == form(mul(mul(turn(P), B), P), (x, y))
            assert form(B, (x, y)) == a * (x + Fr(b, a) * y) ** 2 + Fr(a * d - b * b, a) * y * y
        assert form(B, (1, 0)) == a and form(B, (-b, a)) == a * (a * d - b * b)
    for x, y in SPOTS:
        assert form(A, (x, y)) == 2 * (x + y / 2) ** 2 + Fr(3, 2) * y * y
    assert signature(A) == (2, 0) and signature([[1, 0], [0, -1]]) == signature([[0, 1], [1, 0]]) == (1, 1)
    C = [[1, 2], [2, 1]]
    assert form(C, (1, -1)) == 1 - 4 + 1 == -2 and det(C) == 1 - 4 == -3 and signature(C) == (1, 1)
    assert ap(C, (1, 1)) == (3, 3) and ap(C, (1, -1)) == (-1, 1)
    # Sylvester's test on a matrix of order three that passes and on one that does not
    for B, sig in (([[2, 1, 0], [1, 2, 1], [0, 1, 2]], (3, 0)), ([[1, 2, 0], [2, 1, 1], [0, 1, 5]], (2, 1))):
        corners = [det([row[:k] for row in B[:k]]) for k in (1, 2, 3)]
        assert signature(B) == sig and all(c > 0 for c in corners) == (sig == (3, 0))


def conic(M, x, y):
    return form(M, (x, y, 1))


def corner(M):
    return [row[:2] for row in M[:2]]


def kind(M):
    """The row of the table in section 3.B, read from det A, det M and tr A."""
    a, m, t = det(corner(M)), det(M), trace(corner(M))
    if a > 0:
        return 'ellipse' if t * m < 0 else 'no point' if t * m > 0 else 'point'
    if a < 0:
        return 'hyperbola' if m != 0 else 'two lines'
    if m != 0:
        return 'parabola'
    s = Fr(M[0][2] ** 2 + M[1][2] ** 2 - M[2][2] * t) / t ** 2
    return ('parallel lines' if s > 0 else 'double line' if s == 0 else 'no point'), s


def checks_conics():
    """Section 3.A-B: the recipe, the invariants, the seven rows of the table, the two examples."""
    normal = [([[Fr(1, 9), 0, 0], [0, Fr(1, 4), 0], [0, 0, -1]], 'ellipse'),
              ([[1, 0, 0], [0, 1, 0], [0, 0, 1]], 'no point'), ([[1, 0, 0], [0, 2, 0], [0, 0, 0]], 'point'),
              ([[Fr(1, 4), 0, 0], [0, -1, 0], [0, 0, -1]], 'hyperbola'),
              ([[4, 0, 0], [0, -1, 0], [0, 0, 0]], 'two lines'), ([[1, 0, 0], [0, 0, -3], [0, -3, 0]], 'parabola'),
              ([[1, 0, 0], [0, 0, 0], [0, 0, -4]], ('parallel lines', 4)),
              ([[1, 0, 0], [0, 0, 0], [0, 0, 0]], ('double line', 0)),
              ([[1, 0, 0], [0, 0, 0], [0, 0, 1]], ('no point', -1))]
    c, s = Fr(3, 5), Fr(4, 5)
    T = [[c, -s, Fr(7)], [s, c, Fr(-2)], [0, 0, 1]]
    assert det(T) == 1
    for N, name in normal:
        M = mul(mul(turn(T), N), T)
        assert (det(M), det(corner(M)), trace(corner(M))) == (det(N), det(corner(N)), trace(corner(N)))
        for f in (1, -2, Fr(5, 3)):
            assert kind([[f * x for x in row] for row in M]) == kind(N) == name
    for a, b, d in ((5, 2, 8), (3, -1, 1), (-2, 4, 5)):
        th = math.atan(2 * b / (a - d)) / 2
        u, v = (math.cos(th), math.sin(th)), (-math.sin(th), math.cos(th))
        assert close(dotp(u, ap([[a, b], [b, d]], v)), 0)
    u, v = (1, 1), (-1, 1)                                      # a_11 = a_22: 45 degrees
    assert dotp(u, ap([[7, 3], [3, 7]], v)) == 0
    # the curve through the Fibonacci points
    F_ = [[1, Fr(-1, 2), 0], [Fr(-1, 2), -1, 0], [0, 0, -1]]
    assert det(corner(F_)) == Fr(-5, 4) and det(F_) == Fr(5, 4) and kind(F_) == 'hyperbola'
    assert all(conic(F_, *q) == q[0] ** 2 - q[0] * q[1] - q[1] ** 2 - 1 == 0 for q in ((2, 1), (5, 3), (13, 8)))
    # the worked example
    M = [[5, 2, -8], [2, 8, 4], [-8, 4, -16]]
    for x, y in SPOTS:
        assert conic(M, x, y) == 5 * x * x + 4 * x * y + 8 * y * y - 16 * x + 8 * y - 16
        assert conic(M, x, y) == 9 * (x * x + y * y) - (2 * x - y + 4) ** 2
    assert (det(corner(M)), trace(corner(M)), det(M)) == (36, 13, -1296) and kind(M) == 'ellipse'
    assert [l for l in range(-50, 50) if l * l - 13 * l + 36 == 0] == [4, 9]
    assert ap(corner(M), (2, -1)) == (8, -4) and ap(corner(M), (1, 2)) == (9, 18) and dotp((2, -1), (1, 2)) == 0
    r5 = math.sqrt(5)
    old = lambda xi, eta: ((2 * xi + eta) / r5, (-xi + 2 * eta) / r5)
    for xi, eta in ((0, 0), (1.3, -0.7), (-2, 5)):
        assert close(conic(M, *old(xi, eta)), 4 * xi ** 2 + 9 * eta ** 2 - 8 * r5 * xi - 16)
        assert close(conic(M, *old(xi, eta)), 4 * (xi - r5) ** 2 + 9 * eta ** 2 - 36)
    assert Fr(det(M), det(corner(M))) == -36 and math.sqrt(36 / 4) == 3 and math.sqrt(36 / 9) == 2
    assert all(close(a, b) for a, b in zip(old(r5, 0), (2, -1))) and conic(M, 0, 1) == 0 == conic(M, 0, -2)


def checks_focus():
    """Section 3.C-D: focus and directrix, the polar equation, the semi-axes, the orbits."""
    for e, p in ((0.5, 3.0), (1.0, 2.0), (2.0, 3.0), (0.0167, 1.0)):
        M = [[1 - e * e, 0, e * p], [0, 1, 0], [e * p, 0, -p * p]]
        assert close(det(corner(M)), 1 - e * e) and close(det(M), -p * p)
        seen = 0
        for k in range(-179, 181, 7):
            f = math.radians(k)
            if 1 + e * math.cos(f) <= 0.05:
                continue
            r = p / (1 + e * math.cos(f))
            x, y = r * math.cos(f), r * math.sin(f)
            assert abs(r - e * abs(p / e - x)) < 1e-9 * r and x < p / e and abs(conic(M, x, y)) < 1e-9 * r * r + 1e-9
            assert p / (1 + e) <= r + 1e-12
            seen += 1
            if e < 1:
                a = p / (1 - e * e)
                b = a * math.sqrt(1 - e * e)
                assert close((x + e * a) ** 2 / a ** 2 + y ** 2 / b ** 2, 1)
                assert close(r + math.hypot(x + 2 * e * a, y), 2 * a) and close(p, b * b / a)
                assert close(e * a, math.sqrt(a * a - b * b), 1e-7)
                assert close(p / (1 + e), a * (1 - e)) and close(p / (1 - e), a * (1 + e))
            elif e == 1:
                assert abs(y * y - 2 * p * (p / 2 - x)) < 1e-9 * r * r + 1e-9
            else:
                a = p / (e * e - 1)
                b = a * math.sqrt(e * e - 1)
                assert abs((x - e * a) ** 2 / a ** 2 - y ** 2 / b ** 2 - 1) < 1e-9 * r * r
                assert abs(math.hypot(x - 2 * e * a, y) - r - 2 * a) < 1e-9 * r and close(e * a, math.hypot(a, b))
        assert seen > 30
    # the ellipse of section 3.B: the focus is the origin, the directrix 2x - y + 4 = 0
    a, b, e, gap = 3, 2, math.sqrt(5) / 3, 4 / math.sqrt(5)
    assert close(math.sqrt(a * a - b * b) / a, e) and close(e * gap, b * b / a) and close(math.hypot(2, -1), e * a)
    # the orbit of the Earth, in millions of kilometres; NASA's table: 147.095 and 152.100
    a, e = 149.6, 0.0167
    shown(1 - e, 4, '0.9833'), shown(1 + e, 4, '1.0167')
    shown(a * (1 - e), 1, '147.1'), shown(a * (1 + e), 1, '152.1')
    assert abs(a * (1 - e) - 147.095) < 0.01 and abs(a * (1 + e) - 152.100) < 0.01
    shown(e * a, 1, '2.5'), shown(a - a * math.sqrt(1 - e * e), 3, '0.021')
    # Halley's comet and 3I/ATLAS, in astronomical units
    a, e = 17.93, 0.96794
    shown(a * (1 - e), 3, '0.575'), shown(a * (1 + e), 1, '35.3')
    e, q = 6.137, 1.356
    shown(1 + e, 3, '7.137'), shown(q * (1 + e), 2, '9.68')
    top = math.degrees(math.acos(-1 / e))
    shown(top, 1, '99.4'), shown(2 * 99.4 - 180, 1, '18.8'), shown(2 * math.degrees(math.asin(1 / e)), 1, '18.8')
    assert close(2 * top - 180, 2 * math.degrees(math.asin(1 / e)))


def quadric(A, b, k, x):
    return form(A, x) + 2 * dotp(b, x) + k


def whole(A, b, k):
    return [list(A[i]) + [b[i]] for i in range(3)] + [list(b) + [k]]


def bend(A, b, k, x):
    """The curvature -det M / |Ax + b|^4 at a point of the surface."""
    assert quadric(A, b, k, x) == 0
    m = tuple(u + v for u, v in zip(ap(A, x), b))
    return -Fr(det(whole(A, b, k))) / Fr(dotp(m, m)) ** 2


def diag(a, b, c):
    return [[a, 0, 0], [0, b, 0], [0, 0, c]]


# the table of section 4.A with a = b = c = 1: the squares, the linear part b, the constant k, a point of the surface
# where A x + b is not zero (None for the plain types), the straight lines through it
Z0, ZL = (0, 0, 0), (0, 0, -1)
TYPES = {
    'ellipsoid': ((1, 1, 1), Z0, -1, (1, 0, 0), 0), 'point': ((1, 1, 1), Z0, 0, None, None),
    'nothing, three squares': ((1, 1, 1), Z0, 1, None, None),
    'hyperboloid of one sheet': ((1, 1, -1), Z0, -1, (1, 0, 0), 2), 'cone': ((1, 1, -1), Z0, 0, (3, 4, 5), 1),
    'hyperboloid of two sheets': ((1, 1, -1), Z0, 1, (0, 0, 1), 0),
    'elliptic cylinder': ((1, 1, 0), Z0, -1, (1, 0, 0), 1), 'line': ((1, 1, 0), Z0, 0, None, None),
    'nothing, two squares': ((1, 1, 0), Z0, 1, None, None), 'elliptic paraboloid': ((1, 1, 0), ZL, 0, (0, 0, 0), 0),
    'hyperbolic cylinder': ((1, -1, 0), Z0, -1, (1, 0, 0), 1), 'two planes that meet': ((1, -1, 0), Z0, 0, None, None),
    'saddle': ((1, -1, 0), ZL, 0, (0, 0, 0), 2),
    'two parallel planes': ((1, 0, 0), Z0, -1, None, None), 'double plane': ((1, 0, 0), Z0, 0, None, None),
    'nothing, one square': ((1, 0, 0), Z0, 1, None, None), 'parabolic cylinder': ((1, 0, 0), ZL, 0, (0, 0, 0), 1)}


def checks_types():
    """Section 4.A: seventeen types, told apart by two signatures; the worked example."""
    assert len(TYPES) == 17 and sum(t[3] is None for t in TYPES.values()) == 8
    pairs = set()
    for s, b, k, x, lines in TYPES.values():
        A = diag(*s)
        one, two = signature(A), signature(whole(A, b, k))
        pairs.add(min((one, two), (one[::-1], two[::-1])))      # a factor -1 exchanges plus and minus
        if x is None:
            continue
        # the straight lines through the point x: the zeros of the form on the tangent plane
        m = tuple(u + v for u, v in zip(ap(A, x), b))
        assert quadric(A, b, k, x) == 0 and any(m)
        i = next(i for i in range(3) if m[i] != 0)
        basis = [tuple(m[i] * (r == j) - m[j] * (r == i) for r in range(3)) for j in range(3) if j != i]
        G = [[dotp(u, ap(A, v)) for v in basis] for u in basis]
        assert all(dotp(m, u) == 0 for u in basis) and any(any(row) for row in G)
        assert (0 if det(G) > 0 else 1 if det(G) == 0 else 2) == lines
        D, K = det(whole(A, b, k)), bend(A, b, k, x)
        assert (D > 0, D == 0, D < 0) == (lines == 2, lines == 1, lines == 0) == (K < 0, K == 0, K > 0)
    assert len(pairs) == 17                                     # no two of them are the same
    assert {n for n, t in TYPES.items() if det(whole(diag(*t[0]), t[1], t[2])) < 0} == {
        'ellipsoid', 'hyperboloid of two sheets', 'elliptic paraboloid'}
    # xy + yz + zx = k
    h = Fr(1, 2)
    A = [[0, h, h], [h, 0, h], [h, h, 0]]
    for s, t in SPOTS:
        for z in (Fr(1), Fr(-3, 4)):
            x, y = s + t, s - t
            assert form(A, (x, y, z)) == x * y + y * z + z * x == (s + z) ** 2 - t * t - z * z
            assert s * s - t * t + 2 * s * z == (s + z) ** 2 - t * t - z * z
    assert ap(A, (1, 1, 1)) == (1, 1, 1) and ap(A, (1, -1, 0)) == (-h, h, 0) and ap(A, (1, 1, -2)) == (-h, -h, 1)
    assert signature(A) == (1, 2)
    names = {signature(whole(diag(*t[0]), t[1], t[2])): n for n, t in TYPES.items() if t[0] == (1, 1, -1)}
    minus = [[-x for x in row] for row in A]
    for k, name in ((1, 'hyperboloid of two sheets'), (0, 'cone'), (-1, 'hyperboloid of one sheet')):
        assert names[signature(whole(minus, Z0, k))] == name    # -(xy + yz + zx) + k = 0
    for t in range(-4, 5):
        assert form(A, (t, 0, 0)) == form(A, (0, t, 0)) == form(A, (0, 0, t)) == 0 and form(A, (1, -1, t)) == -1
    axes_ = [dotp(u, (1, 1, 1)) for u in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    assert len(set(axes_)) == 1


def checks_lines():
    """Section 4.B: the straight lines of the saddle and of the hyperboloid, the threads."""
    saddle, one = ([[1, 0, 0], [0, -1, 0], [0, 0, 0]], (0, 0, Fr(-1, 2)), 0), (diag(1, 1, -1), Z0, -1)
    S = lambda x, y: x * x - y * y
    for x, y in SPOTS:
        z = S(x, y)
        for t in (Fr(-2), Fr(1, 3), Fr(5)):
            assert z + 2 * (x - y) * t == S(x + t, y + t) and z + 2 * (x + y) * t == S(x + t, y - t)
    assert S(2, 1) == 3 and 2 * (2 - 1) == 2 and 2 * (2 + 1) == 6
    assert [S(*q) for q in ((3, 2), (3, 0))] == [9 - 4, 9 - 0] == [3 + 2, 3 + 6] == [5, 9]
    for x, y, z in ((1, 1, 1), (1, 0, 0), (Fr(5, 3), 0, Fr(4, 3)), (Fr(1), Fr(7, 2), Fr(-7, 2))):
        assert quadric(*one, (x, y, z)) == 0
        for d in ((x * z - y, y * z + x, x * x + y * y), (x * z + y, y * z - x, x * x + y * y)):
            for t in (Fr(-2), Fr(1, 3), Fr(5)):
                assert quadric(*one, tuple(a + t * b for a, b in zip((x, y, z), d))) == 0
            assert dotp(ap(one[0], (x, y, z)), d) == 0 == form(one[0], d)       # the two conditions of the theorem
    m = tuple(u + v for u, v in zip(ap(saddle[0], (2, 1, 3)), saddle[1]))
    assert all(dotp(m, d) == 0 == form(saddle[0], d) for d in ((1, 1, 2), (1, -1, 6)))
    for al in (0.2, 0.7, 1.3):
        for th in (0.0, 2.1):
            low, high = (math.cos(th - al), math.sin(th - al)), (math.cos(th + al), math.sin(th + al))
            for s in (-1, -0.4, 0, 0.8, 1):
                x, y = ((1 - s) / 2 * a + (1 + s) / 2 * b for a, b in zip(low, high))
                assert close(x * x + y * y, math.cos(al) ** 2 + s * s * math.sin(al) ** 2)


def checks_curvature():
    """Section 4.C: tangent planes and curvatures."""
    for x0, y0 in SPOTS:
        for x, y in SPOTS:
            for g in (1, -1):
                z0 = x0 * x0 + g * y0 * y0
                plane = z0 + 2 * x0 * (x - x0) + 2 * g * y0 * (y - y0)
                assert x * x + g * y * y - plane == (x - x0) ** 2 + g * (y - y0) ** 2
    # the graph of a form as a graph and as a surface of the second order
    for a, b, d in ((1, 0, 1), (1, 0, -1), (2, 3, -1), (0, Fr(1, 2), 0)):
        A = [[a, b, 0], [b, d, 0], [0, 0, 0]]
        half = (0, 0, Fr(-1, 2))
        for x, y in SPOTS:
            z = a * x * x + 2 * b * x * y + d * y * y
            zx, zy = 2 * (a * x + b * y), 2 * (b * x + d * y)
            K = Fr(4 * (a * d - b * b)) / (1 + zx * zx + zy * zy) ** 2
            assert K == Fr(2 * a * 2 * d - (2 * b) ** 2) / (1 + zx * zx + zy * zy) ** 2 == bend(A, half, 0, (x, y, z))
            if (a, b, d) == (1, 0, -1):
                assert K == Fr(-4) / (1 + 4 * x * x + 4 * y * y) ** 2 < 0
        assert bend(A, half, 0, (0, 0, 0)) == 4 * (a * d - b * b)
    bowl, saddle, half = diag(1, 1, 0), diag(1, -1, 0), (0, 0, Fr(-1, 2))
    assert bend(bowl, half, 0, Z0) == 4 and bend(saddle, half, 0, Z0) == -4
    assert det(whole(bowl, half, 0)) == Fr(-1, 4) and dotp(half, half) ** 2 == Fr(1, 16)
    for R, x in ((3, (1, 2, 2)), (7, (2, -3, 6))):
        assert dotp(x, x) == R * R and det(whole(diag(1, 1, 1), Z0, -R * R)) == -R * R
        assert bend(diag(1, 1, 1), Z0, -R * R, x) == Fr(R * R, R ** 4) == Fr(1, R * R)


def checks_exercises():
    """Section 8."""
    A = [[4, 1], [2, 3]]
    assert trace(A) == 7 and det(A) == 10 and [l for l in range(-20, 20) if l * l - 7 * l + 10 == 0] == [2, 5]
    assert ap(A, (1, 1)) == (5, 5) and ap(A, (1, -2)) == (2, -4) and dotp((1, 1), (1, -2)) == -1
    for c in (Fr(-2), Fr(-19, 10), Fr(0), Fr(19, 10), Fr(2), Fr(3)):
        assert (det([[1, c], [c, 4]]) > 0) == (4 - c * c > 0) == (-2 < c < 2)
    for x, y in SPOTS:
        assert x * x + 4 * x * y + 4 * y * y == (x + 2 * y) ** 2
    M = [[1, 1, 1], [1, 1, -1], [1, -1, 0]]
    assert det(corner(M)) == 0 and det(M) == -4 and kind(M) == 'parabola'
    r2 = math.sqrt(2)
    for xi, eta in ((0.7, -1.2), (2.0, 0.5)):
        x, y = (xi - eta) / r2, (xi + eta) / r2
        assert close(conic(M, x, y), 2 * xi ** 2 - 2 * r2 * eta)
        assert close(form([[1, 2], [2, 1]], (x, y)), 3 * xi ** 2 - eta ** 2)
    assert Fr(3, 1 + 2) == 1 and close(math.degrees(math.acos(-0.5)), 120)
    x, B = (1, 1, 1), diag(1, 1, -1)
    assert (1 * 1 - 1, 1 * 1 + 1, 2) == (0, 2, 2) and (1 * 1 + 1, 1 * 1 - 1, 2) == (2, 0, 2)
    assert all(quadric(B, Z0, -1, q) == 0 for t in range(-3, 4) for q in ((1, 1 + t, 1 + t), (1 + t, 1, 1 + t)))
    assert det(whole(B, Z0, -1)) == 1 and ap(B, x) == (1, 1, -1) and dotp((1, 1, -1), (1, 1, -1)) ** 2 == 9
    assert bend(B, Z0, -1, x) == Fr(-1, 9)


def checks():
    checks_eigen()
    checks_forms()
    checks_conics()
    checks_focus()
    checks_types()
    checks_lines()
    checks_curvature()
    checks_exercises()


# ---------------------------------------------------------------- the ellipse and its axes

def fig_axes(lang):
    T = {'en': {'new': 'in the turned axes', 'semi': 'semi-axis', 'in': 'inscribed circle: radius 1',
                'out': 'circumscribed circle: radius √3', 'rule': 'larger eigenvalue, shorter axis'},
         'sr': {'new': 'у окренутим осама', 'semi': 'полуоса', 'in': 'уписани круг: полупречник 1',
                'out': 'описани круг: полупречник √3', 'rule': 'већа сопствена вредност, краћа оса'}}[lang]
    cx, cy, sc = 164, 160, 77
    Z = lambda x, y: (cx + sc * x, cy - sc * y)
    r2, r3 = math.sqrt(2), math.sqrt(3)
    old = lambda xi, eta: ((xi - eta) / r2, (xi + eta) / r2)
    b = [line(Z(-1.95, 0), Z(1.95, 0), GREY, 0.9, opacity=0.7), line(Z(0, -1.95), Z(0, 1.95), GREY, 0.9, opacity=0.7)]
    b.append(text(Z(1.95, 0)[0] - 1, cy - 7, 'x', GREY, 12))
    b.append(text(cx + 7, Z(0, 1.95)[1] + 9, 'y', GREY, 12))
    pts = [old(math.cos(t), r3 * math.sin(t)) for t in (2 * math.pi * k / 120 for k in range(120))]
    for x, y in pts:
        assert close(2 * x * x + 2 * x * y + 2 * y * y, 3)
        assert 1 - 1e-9 <= math.hypot(x, y) <= r3 + 1e-9
    b.append(poly([Z(*p) for p in pts], GOLD, 0.10))
    b.append(ring((cx, cy), sc * r3, PURPLE, 1.3, '5 4'))
    b.append(ring((cx, cy), sc, BLUE, 1.3, '5 4'))
    b.append(line(Z(*old(-1.45, 0)), Z(*old(1.45, 0)), GOLD, 1.3))
    b.append(line(Z(*old(0, -1.95)), Z(*old(0, 1.95)), PINK, 1.3))
    b.append(polyline([Z(*p) for p in pts + pts[:1]], WHITE, 2.2))
    for s in (1, -1):
        b.append(dot(Z(*old(s, 0)), 3.6, GOLD))
        b.append(dot(Z(*old(0, s * r3)), 3.6, PINK))
    b.append(text(Z(*old(1.45, 0))[0] + 5, Z(*old(1.45, 0))[1] + 1, 'ξ', GOLD, 14, bold=True))
    b.append(text(Z(*old(0, 1.95))[0] - 13, Z(*old(0, 1.95))[1] + 2, 'η', PINK, 14, bold=True))
    x = 326
    b.append(text(x, 50, '2x² + 2xy + 2y² = 3', WHITE, 15, bold=True))
    b.append(text(x, 74, T['new'], GREY, 12))
    b.append(text(x, 96, '3ξ² + η² = 3', WHITE, 15, bold=True))
    b.append(text(x, 130, 'λ_{1} = 3,   u_{1} = (1, 1)/√2', GOLD, 12.5))
    b.append(text(x, 149, T['semi'] + ' √(3/3) = 1', GOLD, 12.5))
    b.append(text(x, 178, 'λ_{2} = 1,   u_{2} = (−1, 1)/√2', PINK, 12.5))
    b.append(text(x, 197, T['semi'] + ' √(3/1) = √3', PINK, 12.5))
    b.append(text(x, 228, T['in'], BLUE, 12))
    b.append(text(x, 247, T['out'], PURPLE, 12))
    b.append(text(x, 280, T['rule'], WHITE, 11.5))
    return b


# ---------------------------------------------------------------- the gallery of surfaces

def view(az, el):
    """The unit vector towards a viewer with the given azimuth and height, in degrees."""
    az, el = math.radians(az), math.radians(el)
    return (math.cos(el) * math.cos(az), math.cos(el) * math.sin(az), math.sin(el))


VIEW, VIEW_S = view(28, 20), view(74, 37)


def project(p, v=VIEW):
    """Orthogonal projection onto the plane orthogonal to the unit vector v."""
    c = math.hypot(v[0], v[1])
    right, up = (-v[1] / c, v[0] / c, 0), (-v[2] * v[0] / c, -v[2] * v[1] / c, c)
    assert close(dotp(right, v), 0) and close(dotp(up, v), 0) and close(dotp(right, up), 0) and close(dotp(up, up), 1)
    return dotp(p, right), dotp(p, up)


def dotp(u, v):
    return sum(a * b for a, b in zip(u, v))


def runs(points, facing):
    """Cuts a line of points of a surface where the surface turns away from the viewer."""
    out, cur, state = [], [points[0]], facing(points[0]) >= 0
    for p in points[1:]:
        s = facing(p) >= 0
        cur.append(p)
        if s != state:
            out.append((cur, state))
            cur, state = [p], s
    out.append((cur, state))
    return [(c, s) for c, s in out if len(c) > 1]


def draw(points, facing, place, color, width, straight=False):
    """The line on the page: the front in full, the back dimmed."""
    out = []
    for c, front in runs(points, facing):
        q = [place(project(p)) for p in (c if not straight else (c[0], c[-1]))]
        out.append((front, polyline(q, color, width if front else 0.8 * width, None if front else 0.28)))
    return out


def fig_gallery(lang):
    T = {'en': {'names': ['hyperboloid of one sheet', 'cone', 'hyperboloid of two sheets', 'ellipsoid',
                          'elliptic paraboloid', 'saddle'],
                'leg': 'blue: K &gt; 0 · pink: K &lt; 0 · gold and purple: straight lines on the surface'},
         'sr': {'names': ['једнограни хиперболоид', 'конус', 'двограни хиперболоид', 'елипсоид',
                          'елиптички параболоид', 'седло'],
                'leg': 'плаво: K &gt; 0 · ружичасто: K &lt; 0 · златно и љубичасто: праве на површи'}}[lang]
    eqs = ['x² + y² − z² = 1', 'x² + y² − z² = 0', 'x² + y² − z² = −1', 'x²/4 + y²/2 + z² = 1', 'z = x² + y²',
           'z = x² − y²']
    front, back, b = [], [], []

    def add(items):
        for f, s in items:
            (front if f else back).append(s)

    def cell(k, scale, lift=0.0):
        cx, cy = 90 + 180 * (k % 3), 66 + 146 * (k // 3)
        return lambda q: (cx + scale * q[0], cy - scale * (q[1] - lift))
    circle = lambda r, z, n=60: [(r * math.cos(2 * math.pi * j / n), r * math.sin(2 * math.pi * j / n), z)
                                 for j in range(n + 1)]
    H = 1.35
    # x² + y² − z² = c: the outer normal is (x, y, −z)
    normal = lambda p: dotp((p[0], p[1], -p[2]), VIEW)
    # 1. one sheet: rings and both families of lines, x = cos θ ∓ t sin θ, y = sin θ ± t cos θ, z = t
    pl = cell(0, 25)
    for z in (-H, 0, H):
        add(draw(circle(math.sqrt(1 + z * z), z), normal, pl, PINK, 1.3))
    N = 14
    for sgn, col in ((1, GOLD), (-1, PURPLE)):
        for j in range(N):
            th = 2 * math.pi * j / N
            L = [(math.cos(th) - sgn * t * math.sin(th), math.sin(th) + sgn * t * math.cos(th), t)
                 for t in (-H + 2 * H * i / 60 for i in range(61))]
            for p in L:
                assert close(p[0] ** 2 + p[1] ** 2 - p[2] ** 2, 1)
            add(draw(L, normal, pl, col, 0.9, True))
    # 2. the cone and its lines through the vertex
    pl = cell(1, 25)
    for z in (-H, -H / 2, H / 2, H):
        add(draw(circle(abs(z), z), normal, pl, GREY, 1.1))
    for j in range(N):
        th = 2 * math.pi * j / N
        for sg in (1, -1):
            L = [(sg * t * math.cos(th), sg * t * math.sin(th), sg * t) for t in (H * i / 40 + 1e-6 for i in range(41))]
            for p in L:
                assert close(p[0] ** 2 + p[1] ** 2 - p[2] ** 2, 0)
            add(draw(L, normal, pl, GOLD, 0.9, True))
    # 3. two sheets: rings and hyperbolas
    pl = cell(2, 25)
    top = 1.75
    for sg in (1, -1):
        for z in (1.15, 1.45, top):
            add(draw(circle(math.sqrt(z * z - 1), sg * z), normal, pl, BLUE, 1.1))
        for j in range(12):
            th = 2 * math.pi * j / 12
            R = math.sqrt(top * top - 1)
            L = [(r * math.cos(th), r * math.sin(th), sg * math.sqrt(1 + r * r))
                 for r in (R * i / 24 for i in range(25))]
            for p in L:
                assert close(p[0] ** 2 + p[1] ** 2 - p[2] ** 2, -1)
            add(draw(L, normal, pl, BLUE, 0.9))
    # 4. the ellipsoid x²/4 + y²/2 + z² = 1
    pl = cell(3, 38)
    nor = lambda p: dotp((p[0] / 4, p[1] / 2, p[2]), VIEW)
    A, B = 2, math.sqrt(2)
    for z in (-0.75, -0.4, 0, 0.4, 0.75):
        r = math.sqrt(1 - z * z)
        L = [(A * r * math.cos(2 * math.pi * j / 60), B * r * math.sin(2 * math.pi * j / 60), z) for j in range(61)]
        for p in L:
            assert close(p[0] ** 2 / 4 + p[1] ** 2 / 2 + p[2] ** 2, 1)
        add(draw(L, nor, pl, BLUE, 1.1))
    for j in range(12):
        th = 2 * math.pi * j / 12
        L = [(A * math.cos(th) * math.cos(s), B * math.sin(th) * math.cos(s), math.sin(s))
             for s in (-math.pi / 2 + math.pi * i / 40 for i in range(41))]
        add(draw(L, nor, pl, BLUE, 0.9))
    # 5. the bowl z = x² + y²; its upper side faces the viewer inside
    pl = cell(4, 45, 0.62)
    nor = lambda p: dotp((2 * p[0], 2 * p[1], -1), VIEW)
    for z in (0.15, 0.4, 0.75, 1.2):
        add(draw(circle(math.sqrt(z), z), nor, pl, BLUE, 1.1))
    for j in range(12):
        th = 2 * math.pi * j / 12
        L = [(r * math.cos(th), r * math.sin(th), r * r) for r in (math.sqrt(1.2) * i / 30 for i in range(31))]
        add(draw(L, nor, pl, BLUE, 0.9))
    # 6. the saddle z = x² − y² = (x − y)(x + y) over the square |x − y| ≤ c, |x + y| ≤ c
    pl = cell(5, 70, -0.16)
    c, M, v = 0.75, 10, VIEW_S

    def hidden(p):
        """Does the surface meet the ray from its point p to the viewer once more, inside the square?"""
        x, y, z = p
        lin, quad = v[2] - 2 * x * v[0] + 2 * y * v[1], v[1] ** 2 - v[0] ** 2
        t = -lin / quad
        X, Y, Z = x + t * v[0], y + t * v[1], z + t * v[2]
        assert close(Z, X * X - Y * Y, 1e-7)
        return t > 1e-6 and max(abs(X - Y), abs(X + Y)) <= c + 1e-9

    def saddle_line(L, col, width):
        for part, vis in runs(L, lambda p: -1 if hidden(p) else 1):
            (front if vis else back).append(polyline([pl(project(p, v)) for p in part], col,
                                                     width if vis else 0.8 * width, None if vis else 0.28))
    for j in range(M + 1):
        u = -c + 2 * c * j / M
        for fam, col in ((0, GOLD), (1, PURPLE)):
            L = []
            for t in (-c + 2 * c * i / 80 for i in range(81)):
                p_, q_ = (u, t) if fam == 0 else (t, u)          # p = x − y, q = x + y
                x, y = (p_ + q_) / 2, (q_ - p_) / 2
                assert close(p_ * q_, x * x - y * y)
                L.append((x, y, p_ * q_))
            q = [pl(project(p, v)) for p in (L[0], L[-1])]
            for p in L:                                           # the image of the line is straight
                w = pl(project(p, v))
                assert abs((w[0] - q[0][0]) * (q[1][1] - q[0][1]) - (w[1] - q[0][1]) * (q[1][0] - q[0][0])) < 1e-6
            for part, vis in runs(L, lambda p: -1 if hidden(p) else 1):
                w = 1.8 if j == M // 2 else 0.9
                (front if vis else back).append(polyline([pl(project(p, v)) for p in (part[0], part[-1])], col,
                                                         w if vis else 0.8 * w, None if vis else 0.28))
    for pts in ([(t, 0, t * t) for t in (-c + 2 * c * i / 40 for i in range(41))],
                [(0, t, -t * t) for t in (-c + 2 * c * i / 40 for i in range(41))]):
        saddle_line(pts, PINK, 1.5)
    front.append(dot(pl(project((0, 0, 0), v)), 2.6, WHITE))
    b += back + front
    for k in range(6):
        cx, y0 = 90 + 180 * (k % 3), 130 + 146 * (k // 3)
        b.append(text(cx, y0, T['names'][k], WHITE, 11, 'middle', True))
        b.append(text(cx, y0 + 14, eqs[k], GREY, 10.5, 'middle'))
    b.append(text(270, 309, T['leg'], GREY, 10, 'middle'))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('conic_axes', lang, fig_axes(lang))
        write('quadrics_gallery', lang, fig_gallery(lang))
    print('all checks passed')


if __name__ == '__main__':
    main()
