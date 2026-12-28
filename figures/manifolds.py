#!/usr/bin/env python3
"""Figures of lesson `manifolds_differential_forms` (manifolds and differential forms).

  circle_charts   the unit circle with its two stereographic charts: the point (4/5, 3/5) is seen
                     from the north pole at t = 2 and from the south pole at s = 1/2 = 1/t
  stokes_cells    the rectangle [0, 3] x [0, 2] cut into six unit cells for the form
                     -y dx + x dy: every cell has the circulation 2, the inner edges cancel and
                     the boundary gives 0 + 6 + 6 + 0 = 12

The script also checks the numbers of the page: the charts of the circle and of the sphere, the
transition maps, the Jacobian of the inversion, the polar chart, the wedge product, the exterior
derivative of the worked forms, Green's formula on rectangles (numerically), the angle form, the
count of forms, the Betti numbers and the flux of a point charge.

Usage: python3 figures/manifolds.py <out_dir>
"""
import math
import re
import sys
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
W, H = 540, 320
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24'
LABELS = []  # (x, y, plain text, size, anchor) of every label, for the check of the viewBox


def rich(s, size):
    parts = re.split(r'([\^_])\{([^}]*)\}', s)
    out = parts[0]
    for k in range(1, len(parts), 3):
        d = 0.42 * size if parts[k] == '^' else -0.28 * size
        out += f'<tspan dy="{-d:.1f}" font-size="{0.72 * size:.1f}">{parts[k + 1]}</tspan>'
        out += f'<tspan dy="{d:.1f}">{parts[k + 2]}</tspan>'
    return out


def text(x, y, s, color, size, anchor='start', bold=False):
    LABELS.append((x, y, re.sub(r'[\^_]\{([^}]*)\}', r'\1', s), size, anchor))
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


def rect(x, y, w, h, color, opacity):
    return (f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="4" fill="{color}" '
            f'fill-opacity="{opacity}" stroke="{color}" stroke-opacity="0.55" stroke-width="1"/>')


def arrow(p, q, color, width, head=6.0, opacity=None):
    """a segment from p to q with a computed arrow head at q"""
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    ux, uy = dx / n, dy / n
    a = (q[0] - head * ux + 0.5 * head * uy, q[1] - head * uy - 0.5 * head * ux)
    b = (q[0] - head * ux - 0.5 * head * uy, q[1] - head * uy + 0.5 * head * ux)
    o = f' fill-opacity="{opacity}"' if opacity else ''
    return [line(p, (q[0] - 0.6 * head * ux, q[1] - 0.6 * head * uy), color, width, None, opacity),
            f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {a[0]:.2f} {a[1]:.2f} L {b[0]:.2f} {b[1]:.2f} Z" fill="{color}"{o}/>']


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def labels_inside(name):
    """every label, with a generous estimate of its width, stays inside the viewBox"""
    for x, y, s, size, anchor in LABELS:
        w = 0.62 * size * len(s)
        x0 = x if anchor == 'start' else x - w if anchor == 'end' else x - w / 2
        assert 4 <= x0 and x0 + w <= W - 4, (name, s, x0, x0 + w)
        assert size <= y <= H - 4, (name, s, y)
    LABELS.clear()


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


# ---- the mathematics of the page ----

def circle_inverse(t):
    return 2 * t / (t * t + 1), (t * t - 1) / (t * t + 1)


def sphere_inverse(u, v):
    q = u * u + v * v + 1
    return 2 * u / q, 2 * v / q, (u * u + v * v - 1) / q


def integrate(f, a, b, n=2000):
    """the midpoint rule"""
    h = (b - a) / n
    return h * sum(f(a + (k + 0.5) * h) for k in range(n))


def boundary_integral(P, Q, a1, b1, a2, b2):
    """the integral of P dx + Q dy along the boundary of a rectangle, anticlockwise"""
    return (integrate(lambda x: P(x, a2), a1, b1) + integrate(lambda y: Q(b1, y), a2, b2)
            - integrate(lambda x: P(x, b2), a1, b1) - integrate(lambda y: Q(a1, y), a2, b2))


def double_integral(g, a1, b1, a2, b2, n=300):
    hx, hy = (b1 - a1) / n, (b2 - a2) / n
    return hx * hy * sum(g(a1 + (i + 0.5) * hx, a2 + (j + 0.5) * hy) for i in range(n) for j in range(n))


def checks():
    # the charts of the circle; the point of the first figure
    for t in (-3.0, -0.4, 0.5, 2.0, 7.0):
        x, y = circle_inverse(t)
        assert close(x * x + y * y, 1) and close(x / (1 - y), t) and close(x / (1 + y), 1 / t)
    x, y = circle_inverse(2.0)
    assert close(x, 0.8) and close(y, 0.6) and close(x / (1 + y), 0.5)
    x, y = 0.6, 0.8                                    # exercise 1
    assert close(x / (1 - y), 3) and close(x / (1 + y), 1 / 3)
    # the charts of the sphere; the worked point
    for u, v in ((1.0, 1.0), (0.3, -2.0), (-1.5, 0.2)):
        x, y, z = sphere_inverse(u, v)
        r2 = u * u + v * v
        assert close(x * x + y * y + z * z, 1)
        assert close(x / (1 - z), u) and close(y / (1 - z), v)
        assert close(x / (1 + z), u / r2) and close(y / (1 + z), v / r2)
        # the inversion is its own inverse, and its Jacobian has the determinant -1/|u|^4
        uu, vv = u / r2, v / r2
        assert close(uu / (uu * uu + vv * vv), u) and close(vv / (uu * uu + vv * vv), v)
        det = ((v * v - u * u) * (u * u - v * v) - 4 * u * u * v * v) / r2 ** 4
        assert close(det, -1 / r2 ** 2)
    assert sphere_inverse(1.0, 1.0) == (2 / 3, 2 / 3, 1 / 3)
    assert close((2 / 3) / (1 + 1 / 3), 0.5)
    # the projective plane: the line through (1, 2, 4)
    a, b = 1 / 4, 2 / 4
    assert (b / a, 1 / a) == (2.0, 4.0)
    # the rule of Leibniz at (1, 2) along (3, 4)
    h = 1e-6
    f = lambda t: (1 + 3 * t) * (2 + 4 * t)
    assert close((f(h) - f(-h)) / (2 * h), 10, 1e-6) and 1 * 4 + 2 * 3 == 10
    # the polar chart
    for r, th in ((2.0, 0.7), (0.5, 2.9)):
        c, s = math.cos(th), math.sin(th)
        assert close(c * (r * c) - (-r * s) * s, r)
        assert close(2 * (r * c) * c + 2 * (r * s) * s, 2 * r)
        # the angle form pulled back: on a vector (a, b) in (r, theta) it gives b
        a, b = 0.37, -1.2
        dx, dy = c * a - r * s * b, s * a + r * c * b
        assert close((-(r * s) * dx + (r * c) * dy) / (r * r), b)
    # exercise 2: d/d theta at (0, 2) applied to x + y^2
    assert (-2.0) * 1 + 0.0 * (2 * 2) == -2
    # the bracket of X = x y d/dx and Y = y d/dy is -x y d/dx: check on f = x^2 y + sin(x) y^2
    def bracket_on_f(x, y, d=1e-4):
        fx = lambda x, y: 2 * x * y + math.cos(x) * y * y
        fy = lambda x, y: x * x + 2 * math.sin(x) * y
        Yf = lambda x, y: y * fy(x, y)
        Xf = lambda x, y: x * y * fx(x, y)
        XYf = x * y * (Yf(x + d, y) - Yf(x - d, y)) / (2 * d)
        YXf = y * (Xf(x, y + d) - Xf(x, y - d)) / (2 * d)
        return XYf - YXf, -x * y * fx(x, y)
    for x, y in ((0.7, 1.3), (-1.1, 0.4)):
        lhs, rhs = bracket_on_f(x, y)
        assert close(lhs, rhs, 1e-6)
    # wedge products are determinants
    assert 1 * 4 - 2 * 3 == -2 and 2 * 3 - (-1) * 1 == 7
    # the exterior derivative of x^2 y dx + x y^3 dy at (1, 2), and d(df) = 0 for x^3 y^2
    x, y = 1.0, 2.0
    assert y ** 3 - x ** 2 == 7 and 6 * x * x * y - 6 * x * x * y == 0
    # Green's formula, numerically
    cases = [(lambda x, y: -y, lambda x, y: x, lambda x, y: 2.0, (0, 3, 0, 2), 12.0),
             (lambda x, y: 0.0, lambda x, y: x * y, lambda x, y: y, (0, 3, 0, 2), 3 * 2 ** 2 / 2),
             (lambda x, y: x * y, lambda x, y: x * x, lambda x, y: x, (0, 2, 0, 1), 2.0),
             (lambda x, y: x * x * y, lambda x, y: x * y ** 3, lambda x, y: y ** 3 - x * x, (0, 1, 0, 2), None)]
    for P, Q, dw, (a1, b1, a2, b2), value in cases:
        lhs, rhs = double_integral(dw, a1, b1, a2, b2), boundary_integral(P, Q, a1, b1, a2, b2)
        assert close(lhs, rhs, 1e-4), (lhs, rhs)
        if value is not None:
            assert close(lhs, value, 1e-4)
    # the worked example side by side: 0 + 6 + 6 + 0 = 12, six cells of 2
    sides = cell_sides(0, 3, 0, 2)
    assert [round(v, 9) for v in sides] == [0, 6, 6, 0] and close(sum(sides), 12)
    assert close(sum(sum(cell_sides(i, i + 1, j, j + 1)) for i in range(3) for j in range(2)), 12)
    assert all(close(sum(cell_sides(i, i + 1, j, j + 1)), 2) for i in range(3) for j in range(2))
    # exercise 4: 0 + 4 - 2 - 0 = 2
    assert 0 + 4 - 2 - 0 == 2
    # the angle form: closed, with the integral 2 pi over the circle, 0 over a circle that misses the origin
    w = lambda x, y, dx, dy: (-y * dx + x * dy) / (x * x + y * y)
    turn = integrate(lambda t: w(math.cos(t), math.sin(t), -math.sin(t), math.cos(t)), 0, 2 * math.pi)
    assert close(turn, 2 * math.pi, 1e-9)
    twice_back = integrate(lambda t: w(math.cos(-t), math.sin(-t), math.sin(-t), -math.cos(-t)), 0, 4 * math.pi)
    assert close(twice_back, -4 * math.pi, 1e-9)
    away = integrate(lambda t: w(3 + math.cos(t), math.sin(t), -math.sin(t), math.cos(t)), 0, 2 * math.pi)
    assert close(away, 0, 1e-9)
    for x, y in ((0.3, 0.9), (-2.0, 1.0)):
        d = 1e-5
        Qx = ((x + d) / ((x + d) ** 2 + y * y) - (x - d) / ((x - d) ** 2 + y * y)) / (2 * d)
        Py = (-(y + d) / (x * x + (y + d) ** 2) + (y - d) / (x * x + (y - d) ** 2)) / (2 * d)
        assert close(Qx, Py, 1e-6) and close(Qx, (y * y - x * x) / (x * x + y * y) ** 2, 1e-6)
    # counting forms and Betti numbers
    assert math.comb(4, 2) == 6 and math.comb(3, 2) == 3 and math.comb(5, 2) == 10
    assert all(sum(math.comb(n, k) for k in range(n + 1)) == 2 ** n for n in range(8))
    assert 1 - 0 + 1 == 2 and 1 - 2 + 1 == 0 and 1 - 3 + 3 - 1 == 0
    # orientation: the gluing maps of the cylinder and of the Möbius band
    assert 1 * 1 - 0 * 0 == 1 and 1 * (-1) - 0 * 0 == -1
    # the flux of one elementary charge
    flux = 1.602176634e-19 / 8.8541878128e-12
    assert close(flux, 1.81e-8, 0.005e-8)
    print('flux of an elementary charge', flux, 'V m')


def cell_sides(a1, b1, a2, b2):
    """bottom, right, top, left for the form -y dx + x dy, the boundary run anticlockwise"""
    P, Q = (lambda x, y: -y), (lambda x, y: x)
    return (integrate(lambda x: P(x, a2), a1, b1, 50), integrate(lambda y: Q(b1, y), a2, b2, 50),
            -integrate(lambda x: P(x, b2), a1, b1, 50), -integrate(lambda y: Q(a1, y), a2, b2, 50))


def num(v, lang):
    s = f'{v + 0.0:g}'
    return s.replace('.', ',') if lang == 'sr' else s


# ---- figure 1: the two charts of the circle ----

def fig_charts(lang):
    T = {'en': 'Two charts of the circle', 'sr': 'Две карте круга'}[lang]
    LN = {'en': 'from N:  t = x / (1 − y)', 'sr': 'из N:  t = x / (1 − y)'}[lang]
    LS = {'en': 'from S:  s = x / (1 + y)', 'sr': 'из S:  s = x / (1 + y)'}[lang]
    TR = {'en': 'transition:  s = 1 / t', 'sr': 'прелаз:  s = 1 / t'}[lang]
    PL = {'en': 'P = (0.8, 0.6)', 'sr': 'P = (0,8; 0,6)'}[lang]
    U, CX, CY = 92.0, 215.0, 172.0
    S = lambda x, y: (CX + U * x, CY - U * y)
    t = 2.0
    px, py = circle_inverse(t)
    s = px / (1 + py)
    assert close(s, 1 / t) and close(px, 0.8) and close(py, 0.6)
    # the three points N, P, (t, 0) are on one line, and so are S, P, (s, 0)
    assert close((px - 0) * (0 - 1) - (py - 1) * (t - 0), 0)
    assert close((px - 0) * (0 + 1) - (py + 1) * (s - 0), 0)
    b = [text(270, 30, T, WHITE, 15, 'middle', True)]
    b.append(line(S(-1.75, 0), S(3.05, 0), GREY, 1.2))
    b.append(ring(S(0, 0), U, WHITE, 1.6))
    for k in (-1, 1, 2, 3):
        b.append(line(S(k, -0.03), S(k, 0.03), GREY, 1))
    b.append(line(S(0, 1), S(t, 0), BLUE, 1.8))
    b.append(line(S(0, -1), S(px, py), PINK, 1.8))
    b.append(dot(S(0, 1), 3.5, BLUE))
    b.append(dot(S(0, -1), 3.5, PINK))
    b.append(dot(S(px, py), 4, GOLD))
    b.append(dot(S(t, 0), 4, BLUE))
    b.append(dot(S(s, 0), 4, PINK))
    b.append(text(S(0, 1)[0] - 10, S(0, 1)[1] - 6, 'N', BLUE, 13, 'end', True))
    b.append(text(S(0, -1)[0] - 10, S(0, -1)[1] + 14, 'S', PINK, 13, 'end', True))
    b.append(text(S(px, py)[0] + 9, S(px, py)[1] - 8, PL, GOLD, 12, 'start', True))
    b.append(text(S(t, 0)[0], S(t, 0)[1] + 20, 't = 2', BLUE, 13, 'middle', True))
    b.append(text(S(s, 0)[0] - 9, S(s, 0)[1] - 9, 's = 1/2', PINK, 13, 'end', True))
    b.append(text(S(3.05, 0)[0], S(3.05, 0)[1] - 8, 'y = 0', GREY, 11, 'end'))
    b.append(text(322, 232, LN, BLUE, 12))
    b.append(text(322, 252, LS, PINK, 12))
    b.append(text(322, 276, TR, GOLD, 13, 'start', True))
    return b


# ---- figure 2: the cells of Green's formula ----

def fig_cells(lang):
    T = {'en': 'Inner edges cancel, the boundary is left', 'sr': 'Унутрашње ивице се потиру, остаје руб'}[lang]
    FORM = 'ω = −y dx + x dy,  dω = 2 dx ∧ dy'
    CELLS = {'en': 'cells: 6 · 2 = 12', 'sr': 'ћелије: 6 · 2 = 12'}[lang]
    EDGE = {'en': 'boundary: 0 + 6 + 6 + 0 = 12', 'sr': 'руб: 0 + 6 + 6 + 0 = 12'}[lang]
    U, X0, Y0 = 90.0, 135.0, 264.0
    S = lambda x, y: (X0 + U * x, Y0 - U * y)
    sides = [round(v, 9) for v in cell_sides(0, 3, 0, 2)]
    assert sides == [0, 6, 6, 0]
    b = [text(270, 28, T, WHITE, 15, 'middle', True)]
    b.append(text(270, 48, FORM, GREY, 12, 'middle'))
    # cells: a rounded loop of four arrows in each, and its circulation
    m = 0.17
    for i in range(3):
        for j in range(2):
            c = sum(cell_sides(i, i + 1, j, j + 1))
            assert close(c, 2)
            b.append(rect(S(i, j + 1)[0] + 3, S(i, j + 1)[1] + 3, U - 6, U - 6, PURPLE, 0.10))
            corners = [(i + m, j + m), (i + 1 - m, j + m), (i + 1 - m, j + 1 - m), (i + m, j + 1 - m)]
            for k in range(4):
                p, q = corners[k], corners[(k + 1) % 4]
                # shorten both ends so that the four arrows do not touch
                d = (q[0] - p[0], q[1] - p[1])
                p2 = (p[0] + 0.12 * d[0], p[1] + 0.12 * d[1])
                q2 = (q[0] - 0.12 * d[0], q[1] - 0.12 * d[1])
                b += arrow(S(*p2), S(*q2), BLUE, 1.3, 5.0)
            cx, cy = S(i + 0.5, j + 0.5)
            b.append(text(cx, cy + 5, num(c, lang), GOLD, 15, 'middle', True))
    # on every inner edge the two neighbouring cells run in opposite directions: the integrals cancel
    for i in range(2):
        for j in range(2):
            right_of_left = cell_sides(i, i + 1, j, j + 1)[1]
            left_of_right = cell_sides(i + 1, i + 2, j, j + 1)[3]
            assert close(right_of_left + left_of_right, 0) and close(right_of_left, i + 1)
    for i in range(3):
        top_of_lower = cell_sides(i, i + 1, 0, 1)[2]
        bottom_of_upper = cell_sides(i, i + 1, 1, 2)[0]
        assert close(top_of_lower + bottom_of_upper, 0) and close(top_of_lower, 1)
    # the outer boundary, anticlockwise
    ring_pts = [(0, 0), (3, 0), (3, 2), (0, 2)]
    for k in range(4):
        p, q = ring_pts[k], ring_pts[(k + 1) % 4]
        b.append(line(S(*p), S(*q), PINK, 2.6))
        mid = ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
        d = ((q[0] - p[0]), (q[1] - p[1]))
        n = math.hypot(*d)
        tip = (mid[0] + 0.09 * d[0] / n, mid[1] + 0.09 * d[1] / n)
        tail = (mid[0] - 0.09 * d[0] / n, mid[1] - 0.09 * d[1] / n)
        b += arrow(S(*tail), S(*tip), PINK, 2.6, 9.0)
    lab = [(S(1.5, 0)[0], S(1.5, 0)[1] + 20, 'middle'), (S(3, 1)[0] + 12, S(3, 1)[1] + 5, 'start'),
           (S(1.5, 2)[0], S(1.5, 2)[1] - 9, 'middle'), (S(0, 1)[0] - 12, S(0, 1)[1] + 5, 'end')]
    for (x, y, anchor), v in zip(lab, sides):
        b.append(text(x, y, num(v, lang), PINK, 14, anchor, True))
    b.append(text(S(0, 0)[0] - 6, S(0, 0)[1] + 16, '(0, 0)', GREY, 11, 'end'))
    b.append(text(S(3, 2)[0] + 6, S(3, 2)[1] - 6, '(3, 2)', GREY, 11, 'start'))
    b.append(text(180, 306, CELLS, GOLD, 12.5, 'middle'))
    b.append(text(370, 306, EDGE, PINK, 12.5, 'middle'))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('circle_charts', lang, fig_charts(lang))
        labels_inside('circle_charts')
        write('stokes_cells', lang, fig_cells(lang))
        labels_inside('stokes_cells')
    for name in ('circle_charts', 'stokes_cells'):
        en = (OUT / f'{name}_en.svg').read_text(encoding='utf-8')
        sr = (OUT / f'{name}_sr.svg').read_text(encoding='utf-8')
        strip = lambda s: re.sub(r'>[^<>]*</text>', '></text>', re.sub(r'<tspan[^>]*>[^<]*</tspan>', '', s))
        assert strip(en) == strip(sr), name   # the two languages differ only in the text of the labels
    print('figures written to', OUT)
    print('all checks passed')


if __name__ == '__main__':
    main()
