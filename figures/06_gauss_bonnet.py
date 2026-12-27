"""Figures for page 06 (Gauss-Bonnet at work: area is defect).

Figure 1 (06_defect_*.svg): the half-plane with the metric (dx^2 + dy^2) / y^2. Left: the triangle
with one vertex at infinity, above the unit half-circle between x = -cos(alpha) and x = cos(beta);
its area, the integral of the strips dx / sqrt(1 - x^2), is pi - alpha - beta. Right: a triangle ABC
with three ordinary vertices as the difference ACD - BCD of two such triangles, with D at infinity.
The script integrates both areas numerically and compares them with the defects.

Figure 2 (06_polygons_*.svg): three polygons of the hyperbolic plane on Poincare's disc, each with
the tiling that its mirrors generate: the ideal triangle (area pi) with its inscribed circle, the
right-angled pentagon (area pi / 2) and the octagon with the angles pi / 4 (area 4 pi), whose sides
carry the word of the surface of genus two. The script integrates the areas in polar coordinates
and measures the angles.

Figure 3 (06_girard_*.svg): Girard's theorem on the sphere. A triangle, its three great circles, its
antipodal triangle and the lune of the angle alpha. The script computes the angles, integrates the
area and checks alpha + beta + gamma - pi = area / R^2 (also by l'Huilier's formula), and the same
for Gauss's triangle Hoher Hagen - Brocken - Inselsberg (69, 85, 107 km: about 14.9 seconds of arc).

Usage: python3 figures/06_gauss_bonnet.py <out_dir>
"""
import math
import sys
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24'


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{s}</text>'


def polyline(points, color, width, dash=None, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{extra}/>')


def polygon(points, color, opacity):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + ' Z'
    return f'  <path d="{d}" fill="{color}" fill-opacity="{opacity}" stroke="none"/>'


def line(p, q, color, width, dash=None, opacity=None):
    return polyline([p, q], color, width, dash, opacity)


def circle(p, r, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" stroke-width="{width}"{extra}/>'


def dot(p, r, color, stroke=None):
    s = f' stroke="{stroke}" stroke-width="1"' if stroke else ''
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"{s}/>'


def num(x, lang, digits=2):
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def simpson(f, a, b, n=2000):
    h = (b - a) / n
    return h / 3 * (f(a) + f(b) + 4 * sum(f(a + (2 * i - 1) * h) for i in range(1, n // 2 + 1))
                    + 2 * sum(f(a + 2 * i * h) for i in range(1, n // 2)))


# ---------------------------------------------------------------- 1. the half-plane: area is defect
ALPHA, BETA = math.radians(60), math.radians(45)
TA, TB, TC = (0.0, 1.0), (0.0, 2.6), (1.25, 1.35)        # the triangle of the right panel


def geodesic(p, q):
    """Centre (on the axis) and radius of the half-circle through p and q, x_p != x_q."""
    c = (q[0] ** 2 + q[1] ** 2 - p[0] ** 2 - p[1] ** 2) / (2 * (q[0] - p[0]))
    return c, math.hypot(p[0] - c, p[1])


def tangent(p, q):
    """Unit tangent at p of the geodesic from p to q."""
    if abs(p[0] - q[0]) < 1e-12:
        return (0.0, 1.0 if q[1] > p[1] else -1.0)
    c, r = geodesic(p, q)
    t = (-p[1] / r, (p[0] - c) / r)
    return t if t[0] * (q[0] - p[0]) + t[1] * (q[1] - p[1]) > 0 else (-t[0], -t[1])


def angle(u, v):
    return math.acos(max(-1.0, min(1.0, u[0] * v[0] + u[1] * v[1])))


def check_defect():
    # the strip above the height c has the area 1 / c per unit of x
    for c in (0.3, 1.0, 2.5):
        top = 4000.0
        assert abs(simpson(lambda y: 1 / y ** 2, c, top, 400000) - (1 / c - 1 / top)) < 1e-6
    # one vertex at infinity: the angles at the two finite vertices are alpha and beta
    A, B = (-math.cos(ALPHA), math.sin(ALPHA)), (math.cos(BETA), math.sin(BETA))
    assert abs(angle((0, 1), tangent(A, B)) - ALPHA) < 1e-12
    assert abs(angle((0, 1), tangent(B, A)) - BETA) < 1e-12
    # the area: x = sin(t) removes the singularity; for alpha = beta = 0 the integral is pi
    area = simpson(lambda t: 1.0, math.asin(-math.cos(ALPHA)), math.asin(math.cos(BETA)))
    assert abs(area - (math.pi - ALPHA - BETA)) < 1e-12
    direct = simpson(lambda x: 1 / math.sqrt(1 - x * x), -math.cos(ALPHA), math.cos(BETA), 20000)
    assert abs(direct - (math.pi - ALPHA - BETA)) < 1e-9
    assert abs(math.asin(1.0) - math.asin(-1.0) - math.pi) < 1e-15
    # the triangle ABC of the right panel: angles, and the area as the difference of two strips
    al = angle(tangent(TA, TB), tangent(TA, TC))
    be = angle(tangent(TB, TA), tangent(TB, TC))
    ga = angle(tangent(TC, TA), tangent(TC, TB))
    th = angle((0, 1), tangent(TC, TB))
    (c1, r1), (c2, r2) = geodesic(TA, TC), geodesic(TB, TC)
    lower = lambda x: math.sqrt(r1 ** 2 - (x - c1) ** 2)
    upper = lambda x: math.sqrt(r2 ** 2 - (x - c2) ** 2)
    area = simpson(lambda x: 1 / lower(x) - 1 / upper(x), TA[0], TC[0], 4000)
    assert abs(area - (math.pi - al - be - ga)) < 1e-9
    acd = simpson(lambda x: 1 / lower(x), TA[0], TC[0], 4000)
    bcd = simpson(lambda x: 1 / upper(x), TA[0], TC[0], 4000)
    assert abs(acd - (math.pi - al - (ga + th))) < 1e-9 and abs(bcd - (math.pi - (math.pi - be) - th)) < 1e-9
    # the ideal triangle: distance from the top of one side to another, and the inscribed circle
    assert abs(math.asinh(1.0) - math.log(1 + math.sqrt(2))) < 1e-15
    rho = math.log(3) / 2
    assert abs(math.sqrt(3) * math.cosh(rho) - 2) < 1e-12 and abs(math.sqrt(3) * math.sinh(rho) - 1) < 1e-12
    return al, be, ga, th, area


def arc_points(c, r, x0, x1, n=60):
    """Points of the half-circle with the centre (c, 0) between the abscissas x0 and x1."""
    a0, a1 = math.acos((x0 - c) / r), math.acos((x1 - c) / r)
    return [(c + r * math.cos(a0 + i * (a1 - a0) / n), r * math.sin(a0 + i * (a1 - a0) / n)) for i in range(n + 1)]


def angle_mark(P, at, u, v, rad, color):
    """A small arc at the point `at` from the direction u to the direction v (mathematical axes)."""
    a0, a1 = math.atan2(u[1], u[0]), math.atan2(v[1], v[0])
    d = (a1 - a0 + math.pi) % (2 * math.pi) - math.pi
    c = P(*at)
    return polyline([(c[0] + rad * math.cos(a0 + d * i / 12), c[1] - rad * math.sin(a0 + d * i / 12))
                     for i in range(13)], color, 1.3)


def fig_defect(lang, al, be, ga, th, area):
    L = {
        'en': dict(t1='one vertex at infinity', t2='any triangle is a difference', inf='to ∞',
                   c1='area = π − α − β', c2='ABC = ACD − BCD:  area = π − α − β − γ', d='D = ∞',
                   ar='area', df='defect'),
        'sr': dict(t1='једно теме у бесконачности', t2='сваки троугао је разлика', inf='ка ∞',
                   c1='површина = π − α − β', c2='ABC = ACD − BCD:  површина = π − α − β − γ', d='D = ∞',
                   ar='површина', df='дефект'),
    }[lang]
    b = []
    # ---- left panel
    S, X0, Y0, top = 76.0, 128.0, 258.0, 2.86
    P = lambda x, y: (X0 + S * x, Y0 - S * y)
    A, B = (-math.cos(ALPHA), math.sin(ALPHA)), (math.cos(BETA), math.sin(BETA))
    arc = arc_points(0.0, 1.0, A[0], B[0])
    b.append(polygon([P(*A), P(A[0], top), P(B[0], top)] + [P(*p) for p in reversed(arc)], BLUE, 0.16))
    for i in range(1, 8):
        x = A[0] + (B[0] - A[0]) * i / 8
        b.append(line(P(x, math.sqrt(1 - x * x)), P(x, top), WHITE, 0.6, None, 0.22))
    b.append(line(P(-1.45, 0), P(1.45, 0), GREY, 1.0, '5 4'))
    b.append(polyline([P(math.cos(math.pi * i / 90), math.sin(math.pi * i / 90)) for i in range(91)], GREY, 1.0, '3 3'))
    for x in (-1.0, 1.0):
        b.append(line(P(x, 0), P(x, top), GREY, 1.0, '3 3'))
    for p in (A, B):
        b.append(line(P(p[0], 0), P(*p), GREY, 0.8, '2 3'))
        b.append(line(P(*p), P(p[0], top), BLUE, 2.2))
    b.append(polyline([P(*p) for p in arc], BLUE, 2.2))
    b.append(angle_mark(P, A, (0, 1), tangent(A, B), 15, GOLD))
    b.append(angle_mark(P, B, (0, 1), tangent(B, A), 15, GOLD))
    b.append(text(P(*A)[0] + 7, P(*A)[1] - 20, 'α', GOLD, 12))
    b.append(text(P(*B)[0] - 15, P(*B)[1] - 20, 'β', GOLD, 12))
    b.append(dot(P(*A), 3.2, WHITE))
    b.append(dot(P(*B), 3.2, WHITE))
    b.append(text(P(*A)[0] - 8, P(*A)[1] + 4, 'A', WHITE, 11, 'end'))
    b.append(text(P(*B)[0] + 8, P(*B)[1] + 4, 'B', WHITE, 11))
    mid = (P(*A)[0] + P(*B)[0]) / 2
    b.append(text(mid, P(0, top)[1] + 16, L['inf'], BLUE, 11, 'middle'))
    b.append(text(mid, 118, L['ar'], WHITE, 11, 'middle'))
    b.append(text(mid, 134, 'π − α − β', WHITE, 12, 'middle', True))
    for x, s in ((-1.0, '−1'), (A[0], '−cos α'), (B[0], 'cos β'), (1.0, '1')):
        b.append(text(P(x, 0)[0], Y0 + 15, s, GREY, 10, 'middle'))
    b.append(text(X0, 22, L['t1'], WHITE, 12, 'middle', True))
    b.append(text(X0, 302, L['c1'], WHITE, 11, 'middle'))
    # ---- right panel
    S, X0, top = 60.0, 346.0, 3.62
    P = lambda x, y: (X0 + S * x, Y0 - S * y)
    (c1, r1), (c2, r2) = geodesic(TA, TC), geodesic(TB, TC)
    ac, bc = arc_points(c1, r1, TA[0], TC[0]), arc_points(c2, r2, TB[0], TC[0])
    b.append(polygon([P(*TB), P(0, top), P(TC[0], top)] + [P(*p) for p in reversed(bc)], BLUE, 0.13))
    b.append(polygon([P(*p) for p in ac] + [P(*p) for p in reversed(bc)], PINK, 0.30))
    b.append(line(P(-0.75, 0), P(2.6, 0), GREY, 1.0, '5 4'))
    b.append(line(P(*TB), P(0, top), BLUE, 1.6, '5 4'))
    b.append(line(P(*TC), P(TC[0], top), BLUE, 1.6, '5 4'))
    b.append(line(P(*TA), P(*TB), PINK, 2.4))
    b.append(polyline([P(*p) for p in ac], PINK, 2.4))
    b.append(polyline([P(*p) for p in bc], PINK, 2.4))
    b.append(angle_mark(P, TA, tangent(TA, TB), tangent(TA, TC), 14, GOLD))
    b.append(angle_mark(P, TB, tangent(TB, TA), tangent(TB, TC), 14, GOLD))
    b.append(angle_mark(P, TC, tangent(TC, TA), tangent(TC, TB), 15, GOLD))
    b.append(angle_mark(P, TC, tangent(TC, TB), (0, 1), 21, WHITE))
    b.append(text(P(*TA)[0] + 8, P(*TA)[1] - 17, 'α', GOLD, 12))
    b.append(text(P(*TB)[0] + 6, P(*TB)[1] + 24, 'β', GOLD, 12))
    b.append(text(P(*TC)[0] - 27, P(*TC)[1] - 1, 'γ', GOLD, 12))
    b.append(text(P(*TC)[0] - 13, P(*TC)[1] - 25, 'φ', WHITE, 12))
    for p, s, dx, dy, anc in ((TA, 'A', -8, 5, 'end'), (TB, 'B', -8, 4, 'end'), (TC, 'C', 8, 6, 'start')):
        b.append(dot(P(*p), 3.2, WHITE))
        b.append(text(P(*p)[0] + dx, P(*p)[1] + dy, s, WHITE, 11, anc))
    b.append(text((P(0, 0)[0] + P(TC[0], 0)[0]) / 2, P(0, top)[1] + 16, L['d'], BLUE, 11, 'middle'))
    deg = lambda x: num(math.degrees(x), lang, 1) + '°'
    for i, s in enumerate((f'α = {deg(al)}', f'β = {deg(be)}', f'γ = {deg(ga)}', f'φ = {deg(th)}',
                           f'{L["df"]} {num(area, lang, 3)}')):
        b.append(text(446, 96 + 17 * i, s, GREY if i < 4 else WHITE, 10.5))
    b.append(text(402, 22, L['t2'], WHITE, 12, 'middle', True))
    b.append(text(402, 302, L['c2'], WHITE, 11, 'middle'))
    write('06_defect', lang, b)


# ---------------------------------------------------------------- 2. polygons on Poincare's disc
def disc_geodesic(p, q):
    """The circle orthogonal to the unit circle through p and q: (centre, radius), or None for a diameter."""
    det = p[0] * q[1] - p[1] * q[0]
    if abs(det) < 1e-9:
        return None
    k1, k2 = (p[0] ** 2 + p[1] ** 2 + 1) / 2, (q[0] ** 2 + q[1] ** 2 + 1) / 2
    c = ((k1 * q[1] - k2 * p[1]) / det, (p[0] * k2 - q[0] * k1) / det)
    return c, math.sqrt(c[0] ** 2 + c[1] ** 2 - 1)


def reflect(z, p, q):
    g = disc_geodesic(p, q)
    if g is None:                                    # mirror in a diameter
        n = math.hypot(*p) or math.hypot(*q)
        u = (p[0] / n, p[1] / n) if math.hypot(*p) > 1e-9 else (q[0] / n, q[1] / n)
        d = z[0] * u[0] + z[1] * u[1]
        return (2 * d * u[0] - z[0], 2 * d * u[1] - z[1])
    c, r = g
    dx, dy = z[0] - c[0], z[1] - c[1]
    k = r * r / (dx * dx + dy * dy)
    return (c[0] + k * dx, c[1] + k * dy)


def regular(n, interior, phase):
    """Vertices of the regular n-gon with the given interior angle; returns (vertices, R, r_in)."""
    R = math.acosh(1 / (math.tan(math.pi / n) * math.tan(interior / 2)))
    rin = math.acosh(math.cos(interior / 2) / math.sin(math.pi / n))
    e = math.tanh(R / 2)
    return [(e * math.cos(phase + 2 * math.pi * k / n), e * math.sin(phase + 2 * math.pi * k / n)) for k in range(n)], R, rin


def tiling(start, depth, limit=None):
    """The tiles reached from `start` by at most `depth` mirrors in sides; with `limit`, tiles whose
    vertices all lie beyond that Euclidean radius are left out."""
    key = lambda poly: tuple(sorted((round(x, 5), round(y, 5)) for x, y in poly))
    seen, layer, out = {key(start)}, [start], [start]
    for _ in range(depth):
        nxt = []
        for poly in layer:
            for i in range(len(poly)):
                p, q = poly[i], poly[(i + 1) % len(poly)]
                img = [reflect(z, p, q) for z in poly]
                k = key(img)
                if k in seen or (limit is not None and min(math.hypot(*z) for z in img) > limit):
                    continue
                seen.add(k)
                nxt.append(img)
        out += nxt
        layer = nxt
    return out


def polar_area(poly, singular=False):
    """Hyperbolic area of a polygon that is star-shaped about 0: the integral of 2 rho^2 / (1 - rho^2)."""
    total = 0.0
    for i in range(len(poly)):
        p, q = poly[i], poly[(i + 1) % len(poly)]
        c, _ = disc_geodesic(p, q)
        a0, a1 = math.atan2(p[1], p[0]), math.atan2(q[1], q[0])
        a1 = a0 + ((a1 - a0 + math.pi) % (2 * math.pi) - math.pi)

        def dens(a):
            ce = c[0] * math.cos(a) + c[1] * math.sin(a)
            rho = ce - math.sqrt(max(ce * ce - 1.0, 0.0))
            return 2 * rho * rho / (1 - rho * rho)
        if not singular:
            total += simpson(dens, a0, a1, 400)
        else:                                        # ideal vertices: a = end -/+ u^2 tames the root singularity
            m, w = (a0 + a1) / 2, math.sqrt(abs(a1 - a0) / 2)
            sg = 1 if a1 > a0 else -1
            n = 20000
            for j in range(n):                       # midpoint rule in u
                u = (j + 0.5) * w / n
                total += 2 * u * (w / n) * (dens(a0 + sg * u * u) + dens(a1 - sg * u * u))
    return abs(total)


def vertex_angle(poly, i):
    v, a, c = poly[i], poly[i - 1], poly[(i + 1) % len(poly)]

    def tan_at(v, other):
        g = disc_geodesic(v, other)
        if g is None:
            d = (other[0] - v[0], other[1] - v[1])
        else:
            cc, _ = g
            d = (-(v[1] - cc[1]), v[0] - cc[0])
            if d[0] * (other[0] - v[0]) + d[1] * (other[1] - v[1]) < 0:
                d = (-d[0], -d[1])
        n = math.hypot(*d)
        return (d[0] / n, d[1] / n)
    return angle(tan_at(v, a), tan_at(v, c))


IDEAL = [(math.cos(math.radians(90 + 120 * k)), math.sin(math.radians(90 + 120 * k))) for k in range(3)]
PENTA, R5, RIN5 = regular(5, math.pi / 2, math.pi / 2)
OCTA, R8, RIN8 = regular(8, math.pi / 4, math.pi / 8)


def check_polygons():
    for i in range(5):
        assert abs(vertex_angle(PENTA, i) - math.pi / 2) < 1e-9
    for i in range(8):
        assert abs(vertex_angle(OCTA, i) - math.pi / 4) < 1e-9
    assert abs(polar_area(PENTA) - math.pi / 2) < 1e-7                     # (5 - 2) pi - 5 pi / 2
    assert abs(polar_area(OCTA) - 4 * math.pi) < 1e-6                      # (8 - 2) pi - 8 pi / 4
    assert abs(polar_area(IDEAL, True) - math.pi) < 2e-3                   # the ideal triangle
    assert abs(math.cosh(R8) - (3 + 2 * math.sqrt(2))) < 1e-12 and abs(math.tanh(R8 / 2) - 2 ** -0.25) < 1e-12
    assert abs(math.cosh(R5) - 1 / math.tan(math.pi / 5)) < 1e-12
    # the inscribed circle of the ideal triangle: Euclidean radius 2 - sqrt(3), hyperbolic radius log(3) / 2
    c, r = disc_geodesic(IDEAL[0], IDEAL[1])
    near = math.hypot(*c) - r
    assert abs(near - (2 - math.sqrt(3))) < 1e-12 and abs(2 * math.atanh(near) - math.log(3) / 2) < 1e-12
    # the triangle (2, 3, 7) and Hurwitz's number
    assert abs(math.pi * (1 - 1 / 2 - 1 / 3 - 1 / 7) - math.pi / 42) < 1e-15
    assert abs(4 * math.pi * (3 - 1) / (2 * math.pi / 42) - 168) < 1e-9     # Klein's quartic, genus 3
    # no triple (p, q, r) of mirrors' angles pi/p, pi/q, pi/r gives a smaller positive defect
    best = min((1 - 1 / p - 1 / q - 1 / r, (p, q, r)) for p in range(2, 60) for q in range(p, 60)
               for r in range(q, 400) if 1 - 1 / p - 1 / q - 1 / r > 1e-12)
    assert best[1] == (2, 3, 7) and abs(best[0] - 1 / 42) < 1e-15


def arc_d(P, scale, p, q):
    """The path data of the side from p to q: an arc of the circle orthogonal to the unit circle."""
    g = disc_geodesic(p, q)
    a, c = P(*p), P(*q)
    if g is None:
        return f'M {a[0]:.1f} {a[1]:.1f} L {c[0]:.1f} {c[1]:.1f}'
    cen, r = g
    cs = P(*cen)
    cross = (a[0] - cs[0]) * (c[1] - cs[1]) - (a[1] - cs[1]) * (c[0] - cs[0])
    return f'M {a[0]:.1f} {a[1]:.1f} A {r * scale:.1f} {r * scale:.1f} 0 0 {1 if cross > 0 else 0} {c[0]:.1f} {c[1]:.1f}'


def svg_arcs(P, scale, sides, color, width, opacity=None):
    op = f' stroke-opacity="{opacity}"' if opacity else ''
    d = ' '.join(arc_d(P, scale, p, q) for p, q in sides)
    return f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"{op}/>'


def side_points(p, q, n=24):
    g = disc_geodesic(p, q)
    if g is None:
        return [(p[0] + (q[0] - p[0]) * i / n, p[1] + (q[1] - p[1]) * i / n) for i in range(n + 1)]
    c, r = g
    a0, a1 = math.atan2(p[1] - c[1], p[0] - c[0]), math.atan2(q[1] - c[1], q[0] - c[0])
    a1 = a0 + ((a1 - a0 + math.pi) % (2 * math.pi) - math.pi)
    return [(c[0] + r * math.cos(a0 + (a1 - a0) * i / n), c[1] + r * math.sin(a0 + (a1 - a0) * i / n)) for i in range(n + 1)]


def fig_polygons(lang):
    L = {
        'en': dict(t=('ideal triangles', 'right-angled pentagons', 'octagon, angles 45°'),
                   a=('angles 0, 0, 0:  area π', 'four meet at a corner', 'eight corners, one point'),
                   b=('inscribed circle: r = ½ ln 3', 'area 3π − 5·π/2 = π/2', 'area 6π − 8·π/4 = 4π'),
                   c=('every tile: area π', 'every tile: area π/2', 'glued: genus two, χ = −2')),
        'sr': dict(t=('идеални троуглови', 'правоугли петоуглови', 'осмоугао, углови 45°'),
                   a=('углови 0, 0, 0:  површина π', 'четири у сваком темену', 'осам темена, једна тачка'),
                   b=('уписани круг: r = ½ ln 3', 'површина 3π − 5·π/2 = π/2', 'површина 6π − 8·π/4 = 4π'),
                   c=('свака плочица: површина π', 'свака плочица: површина π/2', 'залепљен: род два, χ = −2')),
    }[lang]
    b = []
    RD, CY = 82.0, 128.0
    for k, (start, depth, limit, col) in enumerate(((IDEAL, 4, None, PINK), (PENTA, 4, 0.955, BLUE),
                                                    (OCTA, 1, None, PURPLE))):
        cx = 96.0 + 174.0 * k
        P = lambda x, y, cx=cx: (cx + RD * x, CY - RD * y)
        tiles = tiling(start, depth, limit)
        outline = []
        for i in range(len(start)):
            outline += side_points(start[i], start[(i + 1) % len(start)])[:-1]
        b.append(polygon([P(*z) for z in outline], col, 0.22))
        edges = {}
        for t in tiles[1:]:
            for i in range(len(t)):
                p, q = t[i], t[(i + 1) % len(t)]
                kk = tuple(sorted(((round(p[0], 4), round(p[1], 4)), (round(q[0], 4), round(q[1], 4)))))
                edges.setdefault(kk, (p, q))
        b.append(svg_arcs(P, RD, list(edges.values()), GREY, 0.7, 0.75))
        b.append(svg_arcs(P, RD, [(start[i], start[(i + 1) % len(start)]) for i in range(len(start))], col, 2.0))
        b.append(circle((cx, CY), RD, WHITE, 1.2))
        if k == 0:
            b.append(circle((cx, CY), RD * (2 - math.sqrt(3)), GOLD, 1.4, '3 3'))
        if k == 2:                                   # the word of the surface of genus two
            for i, s in enumerate(('a', 'b', 'a⁻¹', 'b⁻¹', 'c', 'd', 'c⁻¹', 'd⁻¹')):
                a = math.pi / 8 + math.pi / 8 + 2 * math.pi * i / 8
                rr = 0.50 * RD
                b.append(text(cx + rr * math.cos(a), CY - rr * math.sin(a) + 3.5, s, WHITE, 9.5, 'middle'))
        b.append(text(cx, 26, L['t'][k], WHITE, 11.5, 'middle', True))
        b.append(text(cx, 240, L['a'][k], WHITE, 10.5, 'middle'))
        b.append(text(cx, 258, L['b'][k], GOLD if k == 0 else WHITE, 10.5, 'middle'))
        b.append(text(cx, 276, L['c'][k], GREY, 10.5, 'middle'))
    write('06_polygons', lang, b)


# ---------------------------------------------------------------- 3. Girard's theorem
def unit(v):
    n = math.sqrt(sum(x * x for x in v))
    return tuple(x / n for x in v)


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def dot3(u, v):
    return sum(a * b for a, b in zip(u, v))


def sph(colat, lon):
    return (math.sin(colat) * math.cos(lon), math.sin(colat) * math.sin(lon), math.cos(colat))


SA = sph(0.0, 0.0)
SB = sph(math.radians(62), math.radians(-38))
SC = sph(math.radians(74), math.radians(34))


def corner(p, q, r):
    """The angle at p of the spherical triangle p, q, r."""
    tq, tr = unit(cross(cross(p, q), p)), unit(cross(cross(p, r), p))
    return math.acos(dot3(tq, tr))


def check_girard():
    al, be, ga = corner(SA, SB, SC), corner(SB, SC, SA), corner(SC, SA, SB)
    excess = al + be + ga - math.pi
    # the area: A is the pole, so the triangle is 0 <= colatitude <= colat(lon) of the side BC
    n = unit(cross(SB, SC))
    colat = lambda lon: math.atan2(-n[2], n[0] * math.cos(lon) + n[1] * math.sin(lon)) % math.pi
    assert abs(colat(math.radians(-38)) - math.radians(62)) < 1e-12 and abs(colat(math.radians(34)) - math.radians(74)) < 1e-12
    area = simpson(lambda lon: 1 - math.cos(colat(lon)), math.radians(-38), math.radians(34), 2000)
    assert abs(area - excess) < 1e-10
    # l'Huilier's formula, from the sides alone
    a, b, c = math.acos(dot3(SB, SC)), math.acos(dot3(SC, SA)), math.acos(dot3(SA, SB))
    s = (a + b + c) / 2
    lh = 4 * math.atan(math.sqrt(math.tan(s / 2) * math.tan((s - a) / 2) * math.tan((s - b) / 2) * math.tan((s - c) / 2)))
    assert abs(lh - excess) < 1e-12
    # lunes: 2 (2 alpha + 2 beta + 2 gamma) = 4 pi + 4 area
    assert abs(2 * (2 * al + 2 * be + 2 * ga) - (4 * math.pi + 4 * area)) < 1e-9
    # the octant
    assert abs(3 * math.pi / 2 - math.pi - 4 * math.pi / 8) < 1e-15
    # Gauss's triangle Hoher Hagen - Brocken - Inselsberg: sides 69, 85, 107 km, R = 6371 km
    x, y, z, R = 69.0, 85.0, 107.0, 6371.0
    s = (x + y + z) / 2
    heron = math.sqrt(s * (s - x) * (s - y) * (s - z))
    arcsec = math.degrees(heron / R ** 2) * 3600
    s2 = s / R
    lh = 4 * math.atan(math.sqrt(math.tan(s2 / 2) * math.tan((s2 - x / R) / 2) * math.tan((s2 - y / R) / 2) * math.tan((s2 - z / R) / 2)))
    assert abs(heron - 2929.4) < 0.1 and abs(arcsec - 14.89) < 0.01 and abs(math.degrees(lh) * 3600 - arcsec) < 0.001
    return al, be, ga, area, arcsec


def fig_girard(lang, al, be, ga, area):
    deg = lambda x: num(math.degrees(x), lang, 1) + '°'
    L = {
        'en': dict(t='three pairs of lunes cover the sphere', la='lunes at A: area 2 · 2αR²',
                   lb='lunes at B: area 2 · 2βR²', lc='lunes at C: area 2 · 2γR²',
                   lt='the triangle and its antipode lie in all three',
                   l4='4R²(α + β + γ) = 4πR² + 4 · area', l5='area = R²(α + β + γ − π)',
                   n1=f'here α = {deg(al)}, β = {deg(be)}, γ = {deg(ga)}',
                   n2=f'excess {deg(al + be + ga - math.pi)} = {num(area, lang, 4)} = area / R²'),
        'sr': dict(t='три пара двоуглова покривају сферу', la='двоуглови у A: површина 2 · 2αR²',
                   lb='двоуглови у B: површина 2 · 2βR²', lc='двоуглови у C: површина 2 · 2γR²',
                   lt='троугао и његов антипод леже у сва три',
                   l4='4R²(α + β + γ) = 4πR² + 4 · површина', l5='површина = R²(α + β + γ − π)',
                   n1=f'овде је α = {deg(al)}, β = {deg(be)}, γ = {deg(ga)}',
                   n2=f'ексцес {deg(al + be + ga - math.pi)} = {num(area, lang, 4)} = површина / R²'),
    }[lang]
    # the view: an orthonormal frame (right, up, towards the eye)
    eye = unit(sph(math.radians(52), math.radians(2)))
    right = unit(cross((0, 0, 1), eye))
    up = cross(eye, right)
    RS, CX, CY = 122.0, 142.0, 164.0
    proj = lambda p: (CX + RS * dot3(p, right), CY - RS * dot3(p, up))
    height = lambda p: dot3(p, eye)

    def segment(p, q, n=40):
        w = math.acos(dot3(p, q))
        t = unit(cross(cross(p, q), p))
        return [tuple(p[i] * math.cos(w * k / n) + t[i] * math.sin(w * k / n) for i in range(3)) for k in range(n + 1)]

    def visible(points):
        """The part of a closed spherical polygon that faces the eye, as screen points: the polygon is
        cut along the limb, and the limb is followed the short way between an exit and the next entry."""
        n = len(points)
        start = next((i for i in range(n) if height(points[i]) > 0), None)
        if start is None:
            return []
        out, last_exit = [], None
        for k in range(n + 1):
            p, q = points[(start + k) % n], points[(start + k + 1) % n]
            hp, hq = height(p), height(q)
            if hp > 0:
                out.append(proj(p))
            if (hp > 0) != (hq > 0):
                m = unit(tuple(p[i] + (q[i] - p[i]) * hp / (hp - hq) for i in range(3)))
                ang = math.atan2(dot3(m, up), dot3(m, right))
                if hp > 0:
                    out.append(proj(m))
                    last_exit = ang
                else:
                    d = (ang - last_exit + math.pi) % (2 * math.pi) - math.pi
                    out += [(CX + RS * math.cos(last_exit + d * j / 24), CY - RS * math.sin(last_exit + d * j / 24))
                            for j in range(1, 25)]
        return out
    b = []
    b.append(f'  <circle cx="{CX}" cy="{CY}" r="{RS}" fill="#0b1220" stroke="none"/>')
    # the eight regions cut out by the three great circles; a pair of lunes is the triangle, its
    # antipode and two opposite regions of one colour
    total = 0.0
    for sa in (1, -1):
        for sb in (1, -1):
            for sc in (1, -1):
                va, vb, vc = (tuple(sg * x for x in v) for sg, v in ((sa, SA), (sb, SB), (sc, SC)))
                total += corner(va, vb, vc) + corner(vb, vc, va) + corner(vc, va, vb) - math.pi
                if (sa, sb, sc) in ((1, 1, 1), (-1, -1, -1)):
                    col, op = PINK, 0.42
                else:
                    lone = [i for i, sg in enumerate((sa, sb, sc)) if (sa, sb, sc).count(sg) == 1][0]
                    col, op = (GOLD, BLUE, PURPLE)[lone], 0.20
                pts = visible(segment(va, vb)[:-1] + segment(vb, vc)[:-1] + segment(vc, va)[:-1])
                if pts:
                    b.append(polygon(pts, col, op))
    assert abs(total - 4 * math.pi) < 1e-9                                  # the eight regions fill the sphere
    # the three great circles, the part that faces the eye
    for p, q in ((SA, SB), (SA, SC), (SB, SC)):
        t = unit(cross(cross(p, q), p))
        g = [tuple(p[i] * math.cos(2 * math.pi * k / 240) + t[i] * math.sin(2 * math.pi * k / 240) for i in range(3))
             for k in range(241)]
        first = next(i for i in range(240) if height(g[i]) <= 0 < height(g[i + 1]))
        run = [g[(first + 1 + k) % 240] for k in range(240) if height(g[(first + 1 + k) % 240]) > 0]
        b.append(polyline([proj(x) for x in run], WHITE, 1.0, None, 0.7))
    b.append(f'  <circle cx="{CX}" cy="{CY}" r="{RS}" fill="none" stroke="{WHITE}" stroke-width="1.3"/>')
    tri = segment(SA, SB)[:-1] + segment(SB, SC)[:-1] + segment(SC, SA)[:-1]
    assert all(height(p) > 0 for p in tri)
    b.append(polyline([proj(p) for p in tri + [tri[0]]], PINK, 2.4))
    for p, s, dx, dy in ((SA, 'A', 0, -9), (SB, 'B', -12, 6), (SC, 'C', 12, 7)):
        b.append(dot(proj(p), 3.2, WHITE))
        b.append(text(proj(p)[0] + dx, proj(p)[1] + dy, s, WHITE, 11.5, 'middle', True))
    cen = unit(tuple(SA[i] + SB[i] + SC[i] for i in range(3)))
    for p, s in ((SA, 'α'), (SB, 'β'), (SC, 'γ')):
        m = unit(tuple(0.74 * p[i] + 0.26 * cen[i] for i in range(3)))
        b.append(text(proj(m)[0], proj(m)[1] + 4, s, WHITE, 12, 'middle'))
    # the text
    x0 = 286
    b.append(text(x0, 40, L['t'], WHITE, 12, 'start', True))
    for i, (col, key, op) in enumerate(((GOLD, 'la', 0.55), (BLUE, 'lb', 0.55), (PURPLE, 'lc', 0.6), (PINK, 'lt', 0.7))):
        y = 62 + 21 * i
        b.append(f'  <rect x="{x0}" y="{y}" width="12" height="12" fill="{col}" fill-opacity="{op}"/>')
        b.append(text(x0 + 19, y + 10, L[key], WHITE, 10.5))
    b.append(text(x0, 172, L['l4'], WHITE, 11.5))
    b.append(text(x0, 197, L['l5'], GOLD, 12.5, 'start', True))
    b.append(text(x0, 240, L['n1'], GREY, 10.5))
    b.append(text(x0, 258, L['n2'], GREY, 10.5))
    write('06_girard', lang, b)


AL, BE, GA, TH, AREA = check_defect()
check_polygons()
SAL, SBE, SGA, SAREA, ARCSEC = check_girard()
for lang in ('en', 'sr'):
    fig_defect(lang, AL, BE, GA, TH, AREA)
    fig_polygons(lang)
    fig_girard(lang, SAL, SBE, SGA, SAREA)
print(f'figures written to {OUT}; triangle ABC: angles {math.degrees(AL):.2f}, {math.degrees(BE):.2f}, '
      f'{math.degrees(GA):.2f} deg, area {AREA:.4f}; sphere: excess {math.degrees(SAREA):.2f} deg; '
      f'Gauss: {ARCSEC:.2f} arcsec; octagon R = {R8:.4f}, pentagon R = {R5:.4f}')
