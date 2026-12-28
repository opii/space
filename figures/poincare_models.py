"""Lesson `poincare_curves`: Poincaré's models (EN and SR).

Figure 1 (maps_*.svg): the four curves of lesson `ehg_epicycles_epispheres` (through one point P with one tangent, geodesic
curvatures 0, 3/5, 1, 5/3) on three maps of the hyperbolic plane. On the hyperboloid they are the
sections x2 = -kappa (x0 - 1); with z = (x1 + i x2)/(1 + x0), k = (x1, x2)/x0, w = (x1 + i)/(x0 - x2):
  Poincaré's disc: the circle kappa |z|^2 = -Im z (centre -i/(2 kappa), radius 1/(2 kappa));
  Klein's disc:    the ellipse kappa^2 k1^2 + (kappa^2 + 1) k2^2 = -2 kappa k2;
  the half-plane:  the circle with the centre i kappa/(kappa + 1) and the radius 1/(kappa + 1).

Figure 2 (escher_*.svg): the skeleton of the white lines of M. C. Escher's "Circle Limit III"
(the curves only): the tiling 3.4.3.4.3.4 by triangles and squares whose sides are arcs of
equidistant curves of curvature kappa = sinh(ln 2 / 4), three through every vertex under 60 degrees
(H. S. M. Coxeter, Leonardo 12 (1979), 19-25). Insets: one side with its chord, and one end on the
absolute, which the curve meets at omega = arccos kappa = 79.97 degrees.

Usage: python3 figures/poincare_models.py <out_dir>
"""
import cmath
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
LN2 = math.log(2.0)
CURVES = ((0.0, WHITE), (3 / 5, PURPLE), (1.0, BLUE), (5 / 3, PINK))


# ---------------------------------------------------------------- the hyperboloid and its maps
def mink(x, y):
    return -x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def lift(z):
    """The point of the hyperboloid above the point z of Poincaré's disc."""
    q = 1.0 - abs(z) ** 2
    return ((1.0 + abs(z) ** 2) / q, 2.0 * z.real / q, 2.0 * z.imag / q)


def disc(x):
    return complex(x[1], x[2]) / (1.0 + x[0])


def klein(x):
    return complex(x[1], x[2]) / x[0]


def half(x):
    return complex(x[1], 1.0) / (x[0] - x[2])


def section(kappa, x1):
    """The point of the section x2 = -kappa (x0 - 1) with the given x1 (the branch through (1, 0, 0))."""
    a, b, c = 1.0 - kappa ** 2, 2.0 * kappa ** 2, -(1.0 + x1 ** 2 + kappa ** 2)
    if abs(a) < 1e-12:
        x0 = -c / b
    else:
        r = math.sqrt(b * b - 4 * a * c)
        x0 = min(t for t in ((-b + r) / (2 * a), (-b - r) / (2 * a)) if t >= 1.0 - 1e-12)
    return (x0, x1, -kappa * (x0 - 1.0))


def poly(pts, color, width, dash=None, opacity=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' opacity="{opacity}"' if opacity else ''
    return (f'  <polyline points="{" ".join(f"{x:.1f},{y:.1f}" for x, y in pts)}" fill="none" '
            f'stroke="{color}" stroke-width="{width}"{d}{o}/>')


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{s}</text>'


def circle(x, y, r, color, width=None, fill=None, dash=None, opacity=None):
    f = f'fill="{fill}"' if fill else 'fill="none"'
    s = f' stroke="{color}" stroke-width="{width}"' if width else ''
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' opacity="{opacity}"' if opacity else ''
    return f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="{r:.1f}" {f}{s}{d}{o}/>'


def arc_path(c, r, p1, p2, pm, color, width, dash=None, opacity=None):
    """SVG arc of the circle (c, r), in screen coordinates, from p1 to p2 through pm."""
    t1, t2, tm = (math.atan2(p[1] - c[1], p[0] - c[0]) for p in (p1, p2, pm))
    d12, d1m = (t2 - t1) % (2 * math.pi), (tm - t1) % (2 * math.pi)
    sweep, extent = (1, d12) if d1m < d12 else (0, 2 * math.pi - d12)
    large = 1 if extent > math.pi else 0
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' opacity="{opacity}"' if opacity else ''
    return (f'  <path d="M {p1[0]:.1f} {p1[1]:.1f} A {r:.1f} {r:.1f} 0 {large} {sweep} {p2[0]:.1f} {p2[1]:.1f}" '
            f'fill="none" stroke="{color}" stroke-width="{width}"{d}{o}/>')


# ---------------------------------------------------------------- Figure 1
def checks1():
    for kappa, _ in CURVES:
        for x1 in (-2.5, -0.7, 0.0, 0.4, 1.9):
            if kappa > 1 and abs(x1) > 1.0 / math.sqrt(kappa ** 2 - 1) - 1e-9:
                continue
            x = section(kappa, x1)
            assert abs(mink(x, x) + 1) < 1e-9
            z, k, w = disc(x), klein(x), half(x)
            assert abs(kappa * abs(z) ** 2 + z.imag) < 1e-9
            assert abs(kappa ** 2 * k.real ** 2 + (kappa ** 2 + 1) * k.imag ** 2 + 2 * kappa * k.imag) < 1e-9
            assert abs(abs(w - 1j * kappa / (kappa + 1)) - 1 / (kappa + 1)) < 1e-9
            # the same distance from P = (1, 0, 0) on the four maps
            d = math.acosh(x[0])
            assert abs(abs(z) - math.tanh(d / 2)) < 1e-9 and abs(abs(k) - math.tanh(d)) < 1e-9
            assert abs(math.acosh(1 + abs(w - 1j) ** 2 / (2 * w.imag)) - d) < 1e-7
            # the law of the tangent and the chord of lesson `ehg_epicycles_epispheres`: sin(beta) = kappa tanh(c/2)
            if abs(x1) > 1e-9:
                assert abs(math.sqrt(max(0.0, 1 - (x[1] / math.sinh(d)) ** 2)) - kappa * math.tanh(d / 2)) < 1e-7
    # the numbers printed on the page
    assert abs(1 / math.tanh(LN2) - 5 / 3) < 1e-12 and abs(math.tanh(LN2) - 3 / 5) < 1e-12
    assert abs(2 * math.atanh(1 / 3) - LN2) < 1e-12            # base of the equidistant in the disc
    assert abs(2 * math.atanh(0.6) - 2 * LN2) < 1e-12          # far point of the circle in the disc
    assert abs(math.tanh(2 * LN2) - 15 / 17) < 1e-12           # ... and in Klein's disc
    x = (3.0, 2.0, -2.0)                                       # the point of the worked example
    assert abs(mink(x, x) + 1) < 1e-12 and x[2] == -(x[0] - 1)
    assert abs(disc(x) - (0.5 - 0.5j)) < 1e-12 and abs(klein(x) - (2 - 2j) / 3) < 1e-12
    assert abs(half(x) - (0.4 + 0.2j)) < 1e-12
    assert abs(1 + 2 * abs(disc(x)) ** 2 / (1 - abs(disc(x)) ** 2) - 3) < 1e-12
    assert abs(1 / math.sqrt(1 - abs(klein(x)) ** 2) - 3) < 1e-12
    assert abs(1 + abs(half(x) - 1j) ** 2 / (2 * half(x).imag) - 3) < 1e-12


L1 = {
    'en': dict(title='THE SAME FOUR CURVES ON THREE MAPS · κ = 0, 3/5, 1, 5/3',
               t1='Poincaré’s disc: circles', t2='Klein’s disc: a chord, ellipses', t3='Half-plane: circles',
               abs='absolute', g0='line · κ = 0 · meets the absolute at 90°',
               g1='equidistant curve · κ = 3/5 = cos ω', g2='horocycle · κ = 1 · touches the absolute',
               g3='circle · κ = 5/3 · stays inside'),
    'sr': dict(title='ИСТЕ ЧЕТИРИ КРИВЕ НА ТРИ КАРТЕ · κ = 0, 3/5, 1, 5/3',
               t1='Поенкареов диск: кругови', t2='Клајнов диск: тетива, елипсе', t3='Полураван: кругови',
               abs='апсолута', g0='права · κ = 0 · сече апсолуту под 90°',
               g1='еквидистанта · κ = 3/5 = cos ω', g2='орицикл · κ = 1 · додирује апсолуту',
               g3='круг · κ = 5/3 · остаје унутра'),
}


def fig1(lang):
    T = L1[lang]
    s = [SVG_OPEN, text(20, 27, T['title'], GREY, 11, bold=True)]
    R, CY = 80.0, 152.0
    c1, c2, c3 = 96.0, 270.0, 446.0
    for x in (183.0, 357.0):
        s.append(f'  <line x1="{x}" y1="40" x2="{x}" y2="246" stroke="rgba(148,163,184,0.20)" stroke-width="1.1"/>')
    for cx, key in ((c1, 't1'), (c2, 't2'), (c3, 't3')):
        s.append(text(cx, 52, T[key], GOLD, 10, 'middle', True))
    # ---- Poincaré's disc ----
    P = lambda z: (c1 + R * z.real, CY - R * z.imag)
    s.append(circle(c1, CY, R, GREY, 1.3))
    # the base of the equidistant: the line with the same ends (centre -5i/3, radius 4/3)
    e1, e2 = complex(-0.8, -0.6), complex(0.8, -0.6)
    s.append(arc_path(P(-5j / 3), R * 4 / 3, P(e1), P(e2), P(-1j / 3), PURPLE, 1.0, '4 3', '0.75'))
    s.append(poly([P(-1), P(1)], WHITE, 2.0))
    s.append(arc_path(P(-5j / 6), R * 5 / 6, P(e1), P(e2), P(0), PURPLE, 2.0))
    s.append(circle(*P(-0.5j), R * 0.5, BLUE, 2.0))
    s.append(circle(*P(-0.3j), R * 0.3, PINK, 2.0))
    s.append(text(P(e2)[0] + 4, P(e2)[1] + 12, 'ω', PURPLE, 10, bold=True))
    # ---- Klein's disc ----
    K = lambda k: (c2 + R * k.real, CY - R * k.imag)
    s.append(circle(c2, CY, R, GREY, 1.3))
    s.append(poly([K(e1), K(e2)], PURPLE, 1.0, '4 3', '0.75'))            # the base is the chord k2 = -3/5
    s.append(poly([K(-1), K(1)], WHITE, 2.0))
    for kappa, col in CURVES[1:]:
        a, b = 1.0 / math.sqrt(kappa ** 2 + 1), kappa / (kappa ** 2 + 1)
        pts = [K(complex(a * math.cos(2 * math.pi * j / 360), -b + b * math.sin(2 * math.pi * j / 360)))
               for j in range(361)]
        if kappa < 1:
            # the arc through P is the equidistant; the rest of the ellipse is its twin beyond the base
            t0 = math.asin((-kappa + b) / b)
            j0 = int(round(math.degrees(t0)))
            up = [K(complex(a * math.cos(math.radians(j)), -b + b * math.sin(math.radians(j))))
                  for j in range(j0, 181 - j0)]
            dn = [K(complex(a * math.cos(math.radians(j)), -b + b * math.sin(math.radians(j))))
                  for j in range(180 - j0, 361 + j0)]
            s.append(poly(dn, col, 1.0, '2 3', '0.7'))
            s.append(poly(up, col, 2.0))
        else:
            s.append(poly(pts, col, 2.0))
    # ---- the half-plane ----
    S, B = 80.0, CY + R
    H = lambda w: (c3 + S * w.real, B - S * w.imag)
    s.append(f'  <line x1="{c3 - 86:.1f}" y1="{B:.1f}" x2="{c3 + 86:.1f}" y2="{B:.1f}" stroke="{GREY}" '
             f'stroke-width="1.3"/>')
    s.append(text(c3 + 86, B + 12, T['abs'], GREY, 8.5, 'end'))
    s.append(arc_path(H(0), S * 0.5, H(-0.5), H(0.5), H(0.5j), PURPLE, 1.0, '4 3', '0.75'))
    s.append(arc_path(H(0), S, H(-1), H(1), H(1j), WHITE, 2.0))
    s.append(arc_path(H(0.375j), S * 0.625, H(-0.5), H(0.5), H(1j), PURPLE, 2.0))
    s.append(circle(*H(0.5j), S * 0.5, BLUE, 2.0))
    s.append(circle(*H(0.625j), S * 0.375, PINK, 2.0))
    for X, Y in (P(0), K(0), H(1j)):
        s.append(circle(X, Y, 3.2, WHITE, fill=WHITE))
        s.append(text(X + 6, Y - 7, 'P', WHITE, 10, bold=True))
    for (x, y, key, col) in ((20, 272, 'g0', WHITE), (280, 272, 'g1', PURPLE), (20, 292, 'g2', BLUE),
                             (280, 292, 'g3', PINK)):
        s.append(f'  <line x1="{x}" y1="{y - 3.5}" x2="{x + 16}" y2="{y - 3.5}" stroke="{col}" stroke-width="2.4"/>')
        s.append(text(x + 22, y, T[key], col, 9.5))
    s.append('</svg>')
    (OUT / f'maps_{lang}.svg').write_text('\n'.join(s) + '\n', encoding='utf-8')


# ---------------------------------------------------------------- Figure 2: Circle Limit III
KAPPA = math.sinh(LN2 / 4)                                         # curvature of the white curves
D = math.atanh(KAPPA)                                              # their height above the base line
ALPHA = 2 * math.atan(math.sqrt(3) / (2 * math.sqrt(2) + 1))       # angle of the geodesic triangle
BETA = 2 * math.pi / 3 - ALPHA                                     # angle of the geodesic square
SIDE = 2 * math.acosh(math.cos(math.pi / 3) / math.sin(ALPHA / 2))  # their common side
DELTA = math.pi / 6 - ALPHA / 2                                    # angle between a white arc and its chord
OMEGA = math.acos(KAPPA)                                           # angle with the absolute
RSQ = math.acosh(1.0 / math.tan(BETA / 2))                         # circumradius of the square


def rot(v, theta, z):
    """The rotation of the disc by theta about the point v."""
    u = (z - v) / (1 - v.conjugate() * z) * cmath.exp(1j * theta)
    return (u + v) / (1 + v.conjugate() * u)


def tiling(rmax):
    """The squares of the tiling 3.4.3.4.3.4 whose centres lie within the Euclidean radius rmax."""
    r = math.tanh(RSQ / 2)
    first = (0j, tuple(r * cmath.exp(1j * (math.pi / 4 + j * math.pi / 2)) for j in range(4)))
    key = lambda z: (round(z.real, 6), round(z.imag, 6))
    seen, todo, out = {key(0j)}, [first], []
    while todo:
        c, vs = todo.pop()
        out.append((c, vs))
        for v in vs:
            for th in (2 * math.pi / 3, -2 * math.pi / 3):
                c2 = rot(v, th, c)
                if abs(c2) < rmax and key(c2) not in seen:
                    seen.add(key(c2))
                    todo.append((c2, tuple(rot(v, th, u) for u in vs)))
    return out


def white_line(z1, z2, zc):
    """The equidistant of curvature KAPPA through z1, z2 that bulges towards zc: (n, e0, e1) with the
    curve x(a) = cosh D (cosh a e0 + sinh a e1) + sinh D n, x(-a*) = lift(z1), x(a*) = lift(z2)."""
    X1, X2, Xc = lift(z1), lift(z2), lift(zc)
    s, C = math.sinh(D), -mink(X1, X2)
    cr = (X1[1] * X2[2] - X1[2] * X2[1], X1[2] * X2[0] - X1[0] * X2[2], X1[0] * X2[1] - X1[1] * X2[0])
    W = (-cr[0], cr[1], cr[2])
    assert abs(mink(W, X1)) < 1e-6 * (1 + X1[0]) * (1 + X2[0]) and abs(mink(W, W) - (C * C - 1)) < 1e-6 * C * C
    a = -s / (1 + C)
    c = math.sqrt((1 + 2 * a * a * (1 + C)) / mink(W, W))
    best = None
    for sign in (1, -1):
        n = tuple(a * (X1[i] + X2[i]) + sign * c * W[i] for i in range(3))
        m = tuple(X1[i] + X2[i] - 2 * s * n[i] for i in range(3))
        nm = math.sqrt(-mink(m, m))
        e0 = tuple(t / nm for t in m)
        dv = tuple(X2[i] - X1[i] for i in range(3))
        nd = math.sqrt(mink(dv, dv))
        e1 = tuple(t / nd for t in dv)
        mid = tuple(math.cosh(D) * e0[i] + s * n[i] for i in range(3))
        dist = -mink(mid, Xc)
        if best is None or dist < best[0]:
            best = (dist, n, e0, e1)
    return best[1:]


def line_circle(n):
    """Euclidean centre and radius, on Poincaré's disc, of the curve <x, n> = sinh D."""
    s = math.sinh(D)
    return complex(n[1], n[2]) / (n[0] - s), math.cosh(D) / abs(n[0] - s)


def ends(m, rho):
    """The two points of the unit circle on the circle (m, rho)."""
    M = abs(m)
    t = math.acos((1 + M * M - rho * rho) / (2 * M))
    return cmath.exp(1j * (cmath.phase(m) + t)), cmath.exp(1j * (cmath.phase(m) - t))


def skeleton(rmax):
    squares = tiling(rmax)
    lines, edges = {}, []
    for c, vs in squares:
        for j in range(4):
            z1, z2 = vs[j], vs[(j + 1) % 4]
            n, e0, e1 = white_line(z1, z2, c)
            m, rho = line_circle(n)
            p, q = ends(m, rho)
            key = tuple(sorted((round(cmath.phase(p), 5), round(cmath.phase(q), 5))))
            lines.setdefault(key, (m, rho, p, q, n))
            edges.append((z1, z2, c, n, e0, e1))
    return squares, lines, edges


def checks2(squares, lines, edges):
    assert abs(KAPPA - (2 ** 0.25 - 2 ** -0.25) / 2) < 1e-15
    assert abs(KAPPA ** 2 - (3 * math.sqrt(2) - 4) / 8) < 1e-15
    assert abs(math.degrees(OMEGA) - 79.9705) < 1e-4 and abs(SIDE - 1.2833) < 1e-4
    assert abs(math.degrees(ALPHA) - 48.686) < 1e-3 and abs(math.degrees(DELTA) - 5.657) < 1e-3
    # the triangle and the square have the same side, and the law of the tangent and the chord gives KAPPA
    assert abs(math.cosh(SIDE / 2) - math.cos(math.pi / 4) / math.sin(BETA / 2)) < 1e-12
    assert abs(math.cosh(SIDE / 2) ** 2 - (1 + math.sqrt(2) / 3)) < 1e-12
    assert abs(math.sin(DELTA) - KAPPA * math.tanh(SIDE / 2)) < 1e-12
    hd = lambda z, w: math.acosh(1 + 2 * abs(z - w) ** 2 / ((1 - abs(z) ** 2) * (1 - abs(w) ** 2)))
    for z1, z2, c, n, e0, e1 in edges:
        if max(abs(z1), abs(z2)) > 0.9:
            continue
        assert abs(hd(z1, z2) - SIDE) < 1e-6
        for z in (z1, z2):                              # both ends lie on the curve <x, n> = sinh D
            assert abs(mink(lift(z), n) - math.sinh(D)) < 1e-6
        m, rho = line_circle(n)                         # ... which meets the absolute at the angle OMEGA
        assert abs(abs(1 + rho * rho - abs(m) ** 2) / (2 * rho) - KAPPA) < 1e-9
    # at a vertex of the central square: six sides, at 60 degrees
    v = squares[0][1][0]
    dirs = []
    for z1, z2, c, n, e0, e1 in edges:
        for z, sgn in ((z1, 1), (z2, -1)):
            if abs(z - v) < 1e-9:
                a = sgn * -math.asinh(math.sinh(SIDE / 2) / math.cosh(D))
                t = tuple(sgn * math.cosh(D) * (math.sinh(a) * e0[i] + math.cosh(a) * e1[i]) for i in range(3))
                h = 1e-6
                p1 = disc(tuple(lift(v)[i] + h * t[i] for i in range(3)))
                dirs.append(cmath.phase((p1 - v) / (1 - v.conjugate() * p1)))
    dirs.sort()
    assert len(dirs) == 6
    gaps = [(dirs[(i + 1) % 6] - dirs[i]) % (2 * math.pi) for i in range(6)]
    assert all(abs(g - math.pi / 3) < 1e-4 for g in gaps), gaps


L2 = {
    'en': dict(title='THE WHITE LINES OF “CIRCLE LIMIT III” ARE EQUIDISTANT CURVES',
               cap='computed skeleton: triangles and squares, 3.4.3.4.3.4',
               t1='One side: sin δ = κ tanh(c/2)', chord='chord (a line), c = 1.283', arcl='white arc',
               dl='δ = 5.66°', kl='κ = sinh(¼ ln 2) = 0.1742',
               t2='At the absolute: cos ω = κ', om='ω = 79.97°', ninety='90°', base='base line',
               white='white line', ab='absolute'),
    'sr': dict(title='БЕЛЕ ЛИНИЈЕ ГРАФИКЕ „CIRCLE LIMIT III“ СУ ЕКВИДИСТАНТЕ',
               cap='израчунати костур: троуглови и квадрати, 3.4.3.4.3.4',
               t1='Једна страница: sin δ = κ tanh(c/2)', chord='тетива (права), c = 1,283', arcl='бели лук',
               dl='δ = 5,66°', kl='κ = sinh(¼ ln 2) = 0,1742',
               t2='На апсолути: cos ω = κ', om='ω = 79,97°', ninety='90°', base='основица',
               white='бела линија', ab='апсолута'),
}


def fig2(lang, squares, lines, edges):
    T = L2[lang]
    s = [SVG_OPEN, text(20, 27, T['title'], GREY, 11, bold=True)]
    cx, cy, R = 148.0, 166.0, 118.0
    P = lambda z: (cx + R * z.real, cy - R * z.imag)
    s.append(circle(cx, cy, R, GREY, 1.2))
    # one white line is drawn in colour, with its base line
    pick = min(lines.values(), key=lambda L: abs(L[0] - line_circle(edges[0][3])[0]))
    for m, rho, p, q, n in lines.values():
        inner = m * (1 - rho / abs(m))
        if (m, rho) == (pick[0], pick[1]):
            continue
        w = 0.9 if abs(p - q) > 0.5 else (0.6 if abs(p - q) > 0.15 else 0.4)
        s.append(arc_path(P(m), R * rho, P(p), P(q), P(inner), WHITE, w, opacity='0.85'))
    m, rho, p, q, n = pick
    # its base: the line (circle orthogonal to the absolute) with the same ends
    mid = (p + q) / abs(p + q)
    mb = mid / ((p + q) / 2 / mid).real
    rb = math.sqrt(abs(mb) ** 2 - 1)
    s.append(arc_path(P(mb), R * rb, P(p), P(q), P(mb * (1 - rb / abs(mb))), PURPLE, 1.2, '4 3'))
    s.append(arc_path(P(m), R * rho, P(p), P(q), P(m * (1 - rho / abs(m))), PINK, 2.0))
    s.append(circle(cx, cy, 2.4, GOLD, fill=GOLD))
    s.append(text(cx, cy + R + 14, T['cap'], GREY, 8.5, 'middle'))
    s.append('  <line x1="290" y1="40" x2="290" y2="304" stroke="rgba(148,163,184,0.20)" stroke-width="1.1"/>')
    # ---- inset 1: one side, the chord in the middle of the disc (magnified) ----
    s.append(text(412, 52, T['t1'], GOLD, 10, 'middle', True))
    X0, Y0, U = 412.0, 104.0, 290.0
    Q = lambda z: (X0 + U * z.real, Y0 - U * z.imag)
    t = math.tanh(SIDE / 4)                                     # the chord is the segment [-t, t]
    n1, e0, e1 = white_line(complex(-t, 0), complex(t, 0), 0.5j)  # bulging upwards
    m1, r1 = line_circle(n1)
    ext = 0.115
    aL, aR = cmath.phase(complex(-t - ext, 0) - m1 + 0j), None
    # points of the circle (m1, r1) a little beyond the two vertices
    def on_circle(xr):
        return complex(xr, m1.imag + math.copysign(math.sqrt(r1 * r1 - (xr - m1.real) ** 2), -m1.imag))
    pl, pr, pmid = on_circle(-t - ext), on_circle(t + ext), on_circle(0.0)
    s.append(poly([Q(complex(-t - ext, 0)), Q(complex(t + ext, 0))], GREY, 1.2, '4 3'))
    s.append(arc_path(Q(m1), U * r1, Q(pl), Q(pr), Q(pmid), WHITE, 2.0))
    # the tangent of the arc at the left vertex
    tv = complex(-t, 0)
    rad = tv - m1
    tang = complex(-rad.imag, rad.real) / abs(rad)
    if tang.real < 0:
        tang = -tang
    assert abs(abs(math.atan2(tang.imag, tang.real)) - DELTA) < 1e-9
    s.append(poly([Q(tv), Q(tv + 0.26 * tang)], PINK, 1.3))
    for z in (complex(-t, 0), complex(t, 0)):
        s.append(circle(*Q(z), 3.0, WHITE, fill=WHITE))
    s.append(text(Q(tv)[0] + 46, Q(tv)[1] - 12, T['dl'], PINK, 9.5, bold=True))
    s.append(text(X0, Y0 + 16, T['chord'], GREY, 9, 'middle'))
    s.append(text(Q(pr)[0] + 2, Q(pr)[1] - 14, T['arcl'], WHITE, 9, 'end'))
    s.append(text(X0, Y0 + 34, T['kl'], PINK, 10, 'middle', True))
    s.append('  <line x1="302" y1="152" x2="524" y2="152" stroke="rgba(148,163,184,0.20)" stroke-width="1.1"/>')
    # ---- inset 2: an end on the absolute (the half-plane picture: the absolute is a line) ----
    s.append(text(412, 172, T['t2'], GOLD, 10, 'middle', True))
    BX, BY, LEN = 395.0, 288.0, 92.0
    s.append(f'  <line x1="306" y1="{BY}" x2="520" y2="{BY}" stroke="{GREY}" stroke-width="1.3"/>')
    s.append(text(520, BY + 12, T['ab'], GREY, 8.5, 'end'))
    s.append(poly([(BX, BY), (BX, BY - LEN)], PURPLE, 1.2, '4 3'))
    end = (BX + LEN * math.cos(OMEGA), BY - LEN * math.sin(OMEGA))
    s.append(poly([(BX, BY), end], PINK, 2.0))
    ra = 30.0
    s.append(poly([(BX + ra * math.cos(a), BY - ra * math.sin(a))
                   for a in (OMEGA * j / 24 for j in range(25))], PINK, 1.0))
    s.append(text(BX + 36, BY - 16, T['om'], PINK, 9.5, bold=True))
    s.append(poly([(BX - 9, BY), (BX - 9, BY - 9), (BX, BY - 9)], PURPLE, 1.0))
    s.append(text(BX - 14, BY - 14, T['ninety'], PURPLE, 9, 'end'))
    s.append(text(BX - 6, BY - LEN + 6, T['base'], PURPLE, 9, 'end'))
    s.append(text(end[0] + 6, end[1] + 6, T['white'], PINK, 9))
    s.append('</svg>')
    (OUT / f'escher_{lang}.svg').write_text('\n'.join(s) + '\n', encoding='utf-8')


if __name__ == '__main__':
    checks1()
    SQ, LINES, EDGES = skeleton(0.981)
    checks2(SQ, LINES, EDGES)
    for lang in ('en', 'sr'):
        fig1(lang)
        fig2(lang, SQ, LINES, EDGES)
    print(f'Generated maps_{{en,sr}}.svg and escher_{{en,sr}}.svg in {OUT} '
          f'({len(SQ)} squares, {len(LINES)} white lines; kappa = {KAPPA:.6f}, omega = {math.degrees(OMEGA):.4f} deg)')
