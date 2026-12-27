"""Page 03: the tractrix, the pseudosphere and pursuit (EN and SR).

Figure 1 (03_tractrix_*.svg): the tractrix x = a (t - tanh t), y = a / cosh t with the chain of
length a to the hand at (a t, 0), and its evolute, the catenary y = a cosh(x / a). The script checks
the chain, the direction of the velocity, the arc length s = a log cosh t with y = a exp(-s / a),
the curvature 1 / (a sinh t), the centre of curvature (a t, a cosh t) and the area pi a^2 / 4
between the curve and the axis.

Figure 2 (03_bouguer_*.svg): Bouguer's curve of pursuit. The rabbit runs up the line x = d with the
speed c, the wolf starts at the origin with the speed k c and always runs towards the rabbit. In
xi = 1 - x / d the path is y = (d / 2) [(1 - xi^(1 - 1/k)) / (1 - 1/k) - (1 - xi^(1 + 1/k)) / (1 + 1/k)].
The script integrates the chase step by step and compares it with the formula, with the capture
after the rabbit has run d k / (k^2 - 1), and with the limit d / 2 of the gap for k = 1.

Figure 3 (03_pseudosphere_*.svg): the pseudosphere drawn from its formulas, beside the strip
0 <= u < 2 pi, v >= 1 of the half-plane with the metric a^2 (du^2 + dv^2) / v^2, v = exp(s / a).
A geodesic that leaves the rim under the angle of 60 degrees is the half-circle of radius 2: it
climbs to v = 2, turns by 2 tan 60 = 198.5 degrees and returns. The script checks the length of the
geodesic, Clairaut's relation along it, the area 2 pi a^2 and the volume pi a^3 / 3 of the horn.

Figure 4 (03_chase_*.svg): the same chase in the hyperbolic plane (curvature -1 / a^2), on the
half-plane. The rabbit runs along a line, the wolf starts at the distance d0 = 1.5 a from it and is
twice as fast. Drawn: the curve of pursuit (integrated step by step), the straight run to the
meeting point, the equidistant curve of running abreast and the two limiting parallels of
Lobachevsky's angle. The script checks the first variation of the distance, the bounds
a log cosh(d0 / a) / ((k - 1) c) <= T <= d0 / ((k - 1) c) and the angle of parallelism.

Usage: python3 figures/03_pursuit.py <out_dir>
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
sech = lambda t: 1 / math.cosh(t)


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{s}</text>'


def polyline(points, color, width, dash=None, opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{extra}/>')


def line(p, q, color, width, dash=None, opacity=None):
    return polyline([p, q], color, width, dash, opacity)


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


# ---------------------------------------------------------------- 1. the tractrix
def trac(a, t):
    return (a * (t - math.tanh(t)), a * sech(t))


def check_tractrix():
    a = 1.7
    for t in (0.3, 1.0, 2.0, 3.1):
        x, y = trac(a, t)
        hand = (a * t, 0.0)
        assert abs(math.hypot(hand[0] - x, hand[1] - y) - a) < 1e-12          # the chain
        h = 1e-6
        (x1, y1), (x2, y2) = trac(a, t - h), trac(a, t + h)
        vx, vy = (x2 - x1) / (2 * h), (y2 - y1) / (2 * h)
        speed = math.hypot(vx, vy)
        assert abs(speed - a * math.tanh(t)) < 1e-6                             # the speed
        assert abs(vx * (hand[1] - y) - vy * (hand[0] - x)) < 1e-6              # velocity along the chain
        assert vx * (hand[0] - x) + vy * (hand[1] - y) > 0                      # towards the hand
        s = a * math.log(math.cosh(t))
        assert abs(y - a * math.exp(-s / a)) < 1e-12                            # y = a e^{-s/a}
        assert abs(vy / vx + y / math.sqrt(a * a - y * y)) < 1e-6               # dy/dx = -y / sqrt(a^2 - y^2)
        # curvature from three points, and the centre of curvature
        (xa, ya), (xb, yb) = trac(a, t - 1e-4), trac(a, t + 1e-4)
        d1 = ((xb - xa) / 2e-4, (yb - ya) / 2e-4)
        d2 = ((xb - 2 * x + xa) / 1e-8, (yb - 2 * y + ya) / 1e-8)
        kappa = (d1[0] * d2[1] - d1[1] * d2[0]) / math.hypot(*d1) ** 3
        assert abs(kappa - 1 / (a * math.sinh(t))) < 1e-4
        centre = (x + a * math.sinh(t) * sech(t), y + a * math.sinh(t) * math.tanh(t))
        assert abs(centre[0] - a * t) < 1e-12 and abs(centre[1] - a * math.cosh(t)) < 1e-12
    # the area between the curve and the axis: integral of y dx = a^2 tanh^2 t / cosh t dt = pi a^2 / 4
    n, T = 200000, 40.0
    area = sum(a * a * math.tanh((i + 0.5) * T / n) ** 2 * sech((i + 0.5) * T / n) for i in range(n)) * T / n
    assert abs(area - math.pi * a * a / 4) < 1e-6
    # the watch falls behind the hand by less than a log 2 of path
    assert abs((30.0 - math.log(math.cosh(30.0))) - math.log(2)) < 1e-12


def fig_tractrix(lang):
    A, X0, Y0 = 92.0, 44.0, 268.0
    P = lambda x, y: (X0 + A * x, Y0 - A * y)
    L = {
        'en': dict(l1='tractrix: the path of the watch', l2='chain of constant length a, along the tangent',
                   l3='catenary y = a·cosh(x/a): the centres of curvature',
                   l4='radius of curvature a·sinh t; its end is above the hand',
                   edge='edge of the table: the path of the hand', ex='a = 20 cm, hand at 40 cm (t = 2):',
                   w='watch at', s='path of the watch s =', chk='check: a·e^(−s/a) =', start='start'),
        'sr': dict(l1='трактриса: путања сата', l2='ланац сталне дужине a, дуж тангенте',
                   l3='ланчаница y = a·cosh(x/a): центри кривине',
                   l4='полупречник кривине a·sinh t; крај му је изнад руке',
                   edge='ивица стола: путања руке', ex='a = 20 cm, рука на 40 cm (t = 2):',
                   w='сат у тачки', s='пут сата s =', chk='провера: a·e^(−s/a) =', start='почетак'),
    }[lang]
    b = []
    b.append(line((26, Y0), (372, Y0), GREY, 1.6))
    b.append(text(199, Y0 + 36, L['edge'], GREY, 11, 'middle'))
    # the catenary and one radius of curvature
    cat = [P(i * 1.5 / 80, math.cosh(i * 1.5 / 80)) for i in range(81)]
    b.append(polyline(cat, PINK, 2))
    t1 = 1.0
    w1, c1 = P(*trac(1, t1)), P(t1, math.cosh(t1))
    b.append(line(P(t1, 0), c1, GREY, 1, '2 4'))
    b.append(line(w1, c1, PURPLE, 1.8))
    b.append(dot(c1, 3.2, PINK))
    # chains
    for k in range(0, 7):
        t = 0.5 * k
        w, h = P(*trac(1, t)), P(t, 0)
        b.append(line(w, h, GOLD, 2.2 if k == 4 else 1.2, None, None if k == 4 else '0.75'))
        b.append(dot(h, 2.6, WHITE))
    # the tractrix
    b.append(polyline([P(*trac(1, i * 3.3 / 200)) for i in range(201)], BLUE, 2.8))
    for k in range(0, 7):
        b.append(dot(P(*trac(1, 0.5 * k)), 3.4 if k == 4 else 2.6, BLUE, WHITE if k == 4 else None))
    b.append(text(X0 - 6, Y0 - A - 8, L['start'], WHITE, 11, 'middle'))
    wm, hm = P(*trac(1, 2.0)), P(2.0, 0)
    b.append(text((wm[0] + hm[0]) / 2 + 2, (wm[1] + hm[1]) / 2 - 7, 'a', GOLD, 13, 'middle', True))
    for k in (0, 2, 4, 6):
        b.append(text(P(0.5 * k, 0)[0], Y0 + 17, f't = {k // 2}', WHITE if k == 4 else GREY, 10.5, 'middle'))
    # legend
    for i, (c, key) in enumerate([(BLUE, 'l1'), (GOLD, 'l2'), (PINK, 'l3'), (PURPLE, 'l4')]):
        y = 34 + 19 * i
        b.append(line((212, y - 4), (236, y - 4), c, 2.6))
        b.append(text(244, y, L[key], WHITE, 11))
    # the worked example
    a, t = 20.0, 2.0
    x, y = trac(a, t)
    s = a * math.log(math.cosh(t))
    assert abs(math.hypot(a * t - x, y) - a) < 1e-9 and abs(a * math.exp(-s / a) - y) < 1e-9
    assert (round(x, 2), round(y, 2), round(s, 2)) == (20.72, 5.32, 26.50)
    rows = [L['ex'], f"{L['w']} ({num(x, lang)}, {num(y, lang)}) cm", f"{L['s']} {num(s, lang)} cm",
            f"{L['chk']} {num(a * math.exp(-s / a), lang)} cm"]
    for i, r in enumerate(rows):
        b.append(text(300, 140 + 18 * i, r, WHITE if i == 0 else GREY, 11, 'start', i == 0))
    write('03_tractrix', lang, b)


# ---------------------------------------------------------------- 2. Bouguer's curve of pursuit
def slope(k, u):
    return (u ** (-1 / k) - u ** (1 / k)) / 2


def height(d, k, u):
    if k == 1:
        return d / 2 * (-math.log(u) - (1 - u * u) / 2)
    return d / 2 * ((1 - u ** (1 - 1 / k)) / (1 - 1 / k) - (1 - u ** (1 + 1 / k)) / (1 + 1 / k))


def gap(d, k, u):
    return d / 2 * (u ** (1 - 1 / k) + u ** (1 + 1 / k))


def rabbit_at(d, k, u):
    """The height of the rabbit when the wolf is at u: the tangent of the path passes through it."""
    return height(d, k, u) + d * u * slope(k, u)


def chase_plane(d, k, dt=2e-5):
    """Integrate the chase in the plane (rabbit speed 1); returns the rabbit's run at the capture."""
    x, y, t = 0.0, 0.0, 0.0
    while True:
        def vel(x, y, t):
            dx, dy = d - x, t - y
            r = math.hypot(dx, dy)
            return k * dx / r, k * dy / r
        r = math.hypot(d - x, t - y)
        if r < 1e-3:
            return t + r / (k - 1)
        k1 = vel(x, y, t)
        k2 = vel(x + dt / 2 * k1[0], y + dt / 2 * k1[1], t + dt / 2)
        k3 = vel(x + dt / 2 * k2[0], y + dt / 2 * k2[1], t + dt / 2)
        k4 = vel(x + dt * k3[0], y + dt * k3[1], t + dt)
        x += dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        y += dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        t += dt


def check_bouguer():
    d = 1.0
    for k in (3.0, 2.0, 1.5):
        cap = d * k / (k * k - 1)
        assert abs(height(d, k, 1e-300) - cap) < 1e-9 and height(d, k, 1.0) == 0
        assert abs(chase_plane(d, k) - cap) < 2e-4, (k, chase_plane(d, k), cap)
        for u in (0.9, 0.5, 0.1):
            h = 1e-6
            # dy/dx = slope, with x = d (1 - u)
            assert abs(-(height(d, k, u + h) - height(d, k, u - h)) / (2 * h * d) - slope(k, u)) < 1e-6
            # the equation (d - x) y'' = sqrt(1 + y'^2) / k
            ypp = -(slope(k, u + h) - slope(k, u - h)) / (2 * h * d)
            assert abs(d * u * ypp - math.sqrt(1 + slope(k, u) ** 2) / k) < 1e-6
            # the gap is the distance to the rabbit, and the wolf has run k times as far as the rabbit
            assert abs(math.hypot(d * u, rabbit_at(d, k, u) - height(d, k, u)) - gap(d, k, u)) < 1e-12
            n = 4000
            us = [1 - (1 - u) * i / n for i in range(n + 1)]
            arc = sum(math.hypot(d * (us[i] - us[i + 1]), height(d, k, us[i + 1]) - height(d, k, us[i]))
                      for i in range(n))
            assert abs(arc - k * rabbit_at(d, k, u)) < 1e-5
    # equal speeds: the gap tends to d / 2 and the wolf never arrives
    assert abs(gap(d, 1, 1e-9) - d / 2) < 1e-9 and height(d, 1, 1e-9) > 9
    # a straight run to the meeting point is shorter by the factor sqrt(k^2 - 1) / k
    k = 2.0
    assert abs(math.hypot(d, d / math.sqrt(k * k - 1)) - k * d / math.sqrt(k * k - 1)) < 1e-12


def fig_bouguer(lang):
    D, X0, Y0 = 200.0, 62.0, 282.0
    P = lambda x, y: (X0 + D * x, Y0 - D * y)
    L = {
        'en': dict(wolf='wolf', rabbit='rabbit', cap='caught at', never='k = 1: never caught; the gap tends to d/2',
                   straight='straight run, k = 2:', t1='rabbit: speed c, up the line',
                   t2='wolf: speed k·c, always towards the rabbit', t3='caught after the rabbit has run',
                   t4='d·k / (k² − 1)', sight='lines of sight (k = 2)'),
        'sr': dict(wolf='вук', rabbit='зец', cap='ухваћен на', never='k = 1: никад ухваћен; размак тежи d/2',
                   straight='право трчање, k = 2:', t1='зец: брзина c, уз праву',
                   t2='вук: брзина k·c, увек ка зецу', t3='ухваћен пошто зец претрчи',
                   t4='d·k / (k² − 1)', sight='правци погледа (k = 2)'),
    }[lang]
    b = []
    xr = X0 + D
    b.append(line((xr, Y0), (xr, 18), BLUE, 2.2))
    b.append(f'  <path d="M {xr - 5:.1f} 26 L {xr:.1f} 16 L {xr + 5:.1f} 26" fill="none" stroke="{BLUE}" stroke-width="2.2"/>')
    b.append(line((X0, Y0 + 12), (xr, Y0 + 12), GREY, 1))
    for x in (X0, xr):
        b.append(line((x, Y0 + 8), (x, Y0 + 16), GREY, 1))
    b.append(text((X0 + xr) / 2, Y0 + 27, 'd', WHITE, 13, 'middle', True))
    b.append(text(X0, Y0 + 27, L['wolf'], WHITE, 11, 'middle'))
    b.append(text(xr, Y0 + 27, L['rabbit'], WHITE, 11, 'middle'))
    # lines of sight for k = 2
    for u in (0.8, 0.6, 0.4, 0.2):
        b.append(line(P(1 - u, height(1, 2, u)), P(1, rabbit_at(1, 2, u)), GREY, 0.9, '3 3'))
    # the straight run for k = 2
    hs = 1 / math.sqrt(3)
    b.append(line(P(0, 0), P(1, hs), WHITE, 1.4, '6 4'))
    b.append(dot(P(1, hs), 3, WHITE))
    # the curves
    for k, c in ((1.0, GREY), (1.5, PURPLE), (2.0, PINK), (3.0, GOLD)):
        pts = []
        for i in range(0, 241):
            u = max((1 - i / 240) ** 3, 1e-12)
            p = P(1 - u, height(1, k, u))
            if p[1] < 20:
                break
            pts.append(p)
        b.append(polyline(pts, c, 2.4))
        if k > 1:
            b.append(dot(P(1, k / (k * k - 1)), 3.6, c, WHITE))
    b.append(dot(P(0, 0), 4, WHITE))
    b.append(dot(P(1, 0), 4, BLUE))
    # labels on the right of the line
    lab = lambda y, s, c: b.append(text(xr + 12, y, s, c, 11))
    for k, c in ((1.5, PURPLE), (2.0, PINK), (3.0, GOLD)):
        cap = k / (k * k - 1)
        lab(P(1, cap)[1] + 4, f"k = {num(k, lang, 1) if k != int(k) else int(k)}: {L['cap']} {num(cap, lang, 3)} d", c)
    lab(P(1, hs)[1] + 15, f"{L['straight']} {num(hs, lang, 3)} d", WHITE)
    lab(80, L['never'], GREY)
    lab(252, L['sight'], GREY)
    for i, key in enumerate(('t1', 't2', 't3', 't4')):
        b.append(text(22, 36 + 17 * i, L[key], WHITE if i < 2 else GREY, 11, 'start', i == 3))
    write('03_bouguer', lang, b)


# ---------------------------------------------------------------- 3. the pseudosphere and the strip
BETA = math.radians(60)


def geodesic_strip(n=120):
    """The geodesic that leaves the rim v = 1 under the angle BETA: a half-circle of radius 1 / cos BETA
    centred at (pi, 0); the points with v >= 1, from the left end to the right end."""
    R = 1 / math.cos(BETA)
    phi1 = math.asin(1 / R)
    return [(math.pi + R * math.cos(math.pi - phi1 - i * (math.pi - 2 * phi1) / n),
             R * math.sin(math.pi - phi1 - i * (math.pi - 2 * phi1) / n)) for i in range(n + 1)]


def check_pseudosphere():
    a = 1.3
    # area and volume of one horn
    n, S = 400000, 60.0 * a
    area = sum(2 * math.pi * a * math.exp(-(i + 0.5) * S / n / a) for i in range(n)) * S / n
    assert abs(area - 2 * math.pi * a * a) < 1e-6
    n, T = 200000, 40.0
    vol = sum(math.pi * (a * sech((i + 0.5) * T / n)) ** 2 * a * math.tanh((i + 0.5) * T / n) ** 2
              for i in range(n)) * T / n
    assert abs(vol - math.pi * a ** 3 / 3) < 1e-6
    # K = -r''/r for r = a e^{-s/a}, and the principal curvatures
    s, h = 0.7, 1e-4
    r = lambda s: a * math.exp(-s / a)
    assert abs(-(r(s + h) - 2 * r(s) + r(s - h)) / h ** 2 / r(s) + 1 / a ** 2) < 1e-6
    t = 0.9
    assert abs(-(1 / (a * math.sinh(t))) * (math.sinh(t) / a) + 1 / a ** 2) < 1e-12
    # the geodesic: length, turn, Clairaut
    pts = geodesic_strip(20000)
    length = sum(math.hypot(q[0] - p[0], q[1] - p[1]) / ((p[1] + q[1]) / 2) for p, q in zip(pts, pts[1:]))
    assert abs(length - 2 * math.log(math.tan(math.pi / 4 + BETA / 2))) < 1e-6
    assert abs(length - 2 * math.asinh(math.tan(BETA))) < 1e-6
    assert abs((pts[-1][0] - pts[0][0]) - 2 * math.tan(BETA)) < 1e-9
    assert abs(max(p[1] for p in pts) - 1 / math.cos(BETA)) < 1e-6
    for p, q in zip(pts[::2000], pts[1::2000]):
        cos_with_parallel = abs(q[0] - p[0]) / math.hypot(q[0] - p[0], q[1] - p[1])
        assert abs((1 / p[1]) * cos_with_parallel - math.cos(BETA)) < 1e-3       # r cos(angle) = a cos BETA
    # two opposite points of the rim: the geodesic is shorter than the arc of the rim
    assert abs(2 * math.asinh(math.pi / 2) - 2.4668) < 1e-4 and 2 * math.asinh(math.pi / 2) < math.pi
    # the triangle between two meridians and the geodesic: area = defect = 2 BETA (curvature -1)
    R, phi1 = 1 / math.cos(BETA), math.asin(math.cos(BETA))
    n = 200000
    area = sum(R * math.sin(phi1 + (i + 0.5) * (math.pi - 2 * phi1) / n) * (math.pi - 2 * phi1) / n
               / (R * math.sin(phi1 + (i + 0.5) * (math.pi - 2 * phi1) / n)) for i in range(n))
    assert abs(area - 2 * BETA) < 1e-9


def fig_pseudosphere(lang):
    L = {
        'en': dict(t1='the pseudosphere', t2='the same horn on the half-plane', rim='rim: length 2πa',
                   mer='meridians: lines with a common end', par='parallels: horocycles, curvature 1/a',
                   geo='a geodesic: leaves the rim at 60°, returns', tip='to the tip: v → ∞', v0='v = 0',
                   v1='v = 1', vv='v = e^(s/a)', glue='the sides u = 0 and u = 2π are one meridian',
                   apex='v = 2'),
        'sr': dict(t1='псеудосфера', t2='исти рог у полуравни', rim='руб: дужина 2πa',
                   mer='меридијани: праве са заједничким крајем', par='паралеле: орицикли, кривина 1/a',
                   geo='геодезијска: са руба под 60°, па назад', tip='ка врху: v → ∞', v0='v = 0',
                   v1='v = 1', vv='v = e^(s/a)', glue='стране u = 0 и u = 2π су један меридијан',
                   apex='v = 2'),
    }[lang]
    b = []
    A, CX, CY, PSI = 80.0, 66.0, 150.0, math.radians(27)

    def horn(t, theta):
        """Screen point and whether the surface faces the viewer, at the parameter t and the angle theta
        (theta = u - pi, so that the meridian u = pi is the nearest one)."""
        x, r = t - math.tanh(t), sech(t)
        Y, Z = r * math.cos(theta), r * math.sin(theta)
        front = sech(t) * math.sin(PSI) + math.tanh(t) * math.cos(theta) * math.cos(PSI) > 0
        return (CX + A * (x * math.cos(PSI) - Y * math.sin(PSI)), CY - A * Z), front

    def draw(samples, color, width):
        """Split a sampled curve into runs that face the viewer and runs that do not."""
        runs, cur, state = [], [], None
        for p, f in samples:
            if state is None or f == state:
                cur.append(p)
            else:
                runs.append((state, cur))
                cur = [cur[-1], p]
            state = f
        runs.append((state, cur))
        back = [polyline(c, color, width * 0.7, None, '0.28') for f, c in runs if not f and len(c) > 1]
        front = [polyline(c, color, width) for f, c in runs if f and len(c) > 1]
        return back, front

    back, front = [], []
    tmax = 3.7
    for j in range(12):                                             # meridians
        th = j * math.pi / 6
        bk, fr = draw([horn(tmax * (i / 70) ** 1.5, th) for i in range(71)], GREY, 1.0)
        back += bk
        front += fr
    for s in (0.5, 1.0, 1.5, 2.0, 2.5, 3.0):                        # parallels, equally spaced in s
        t = math.acosh(math.exp(s))
        bk, fr = draw([horn(t, i * 2 * math.pi / 96) for i in range(97)], BLUE, 1.2)
        back += bk
        front += fr
    bk, fr = draw([horn(1e-9, i * 2 * math.pi / 120) for i in range(121)], PINK, 2.4)   # the rim
    back += bk
    front += fr
    geo = geodesic_strip()
    bk, fr = draw([horn(math.acosh(max(v, 1.0)), u - math.pi) for u, v in geo], GOLD, 2.6)
    b += back + front + bk + fr
    for u, v in (geo[0], geo[-1]):
        b.append(dot(horn(math.acosh(max(v, 1.0)), u - math.pi)[0], 3, GOLD))
    b.append(text(140, 26, L['t1'], WHITE, 13, 'middle', True))
    # the strip
    S, UX, VY = 34.0, 306.0, 246.0
    Q = lambda u, v: (UX + S * u, VY - S * v)
    vtop = 5.75
    for j in range(13):
        u = j * math.pi / 6
        b.append(line(Q(u, 1), Q(u, vtop), PINK if j in (0, 12) else GREY, 1.6 if j in (0, 12) else 0.9,
                      None, None if j in (0, 12) else '0.8'))
    for s in (0.5, 1.0, 1.5):
        b.append(line(Q(0, math.exp(s)), Q(2 * math.pi, math.exp(s)), BLUE, 1.2))
    b.append(line(Q(0, 1), Q(2 * math.pi, 1), PINK, 2.4))
    b.append(line(Q(-0.25, 0), Q(2 * math.pi + 0.25, 0), GREY, 1, '4 4'))
    R = 1 / math.cos(BETA)
    lower = [Q(math.pi + R * math.cos(i * math.pi / 120), R * math.sin(i * math.pi / 120)) for i in range(121)]
    b.append(polyline(lower, GOLD, 1, '3 4', '0.7'))
    b.append(polyline([Q(u, v) for u, v in geo], GOLD, 2.6))
    b.append(dot(Q(math.pi, 0), 2.6, GOLD))
    for u, v in (geo[0], geo[-1]):
        b.append(dot(Q(u, v), 3, GOLD))
    b.append(text(Q(math.pi, vtop)[0], 26, L['t2'], WHITE, 13, 'middle', True))
    b.append(text(Q(math.pi, vtop)[0], Q(0, vtop)[1] - 6, L['tip'], GREY, 10.5, 'middle'))
    b.append(text(Q(0, 0)[0], VY + 15, 'u = 0', GREY, 10.5, 'middle'))
    b.append(text(Q(2 * math.pi, 0)[0] + 9, VY + 15, 'u = 2π', GREY, 10.5, 'end'))
    b.append(text(Q(math.pi, 0)[0], VY + 15, L['v0'], GREY, 10.5, 'middle'))
    b.append(text(UX - 8, Q(0, 1)[1] + 4, L['v1'], PINK, 10.5, 'end'))
    b.append(text(UX - 8, Q(0, math.exp(1))[1] + 4, 's = a', BLUE, 10.5, 'end'))
    b.append(text(Q(math.pi, 2)[0], Q(0, 2)[1] - 7, L['apex'], GOLD, 10.5, 'middle'))
    # legend
    for i, (c, key) in enumerate([(PINK, 'rim'), (GREY, 'mer'), (BLUE, 'par'), (GOLD, 'geo')]):
        x, y = (20, 286 + 18 * (i - 0)) if i < 2 else (20, 286 + 18 * (i - 2))
        if i >= 2:
            x = 282
        b.append(line((x, y - 4), (x + 18, y - 4), c, 2.4))
        b.append(text(x + 24, y, L[key], WHITE, 10.5))
    write('03_pseudosphere', lang, b)


# ---------------------------------------------------------------- 4. the chase in the hyperbolic plane
def hdist(p, q):
    return math.acosh(1 + ((p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2) / (2 * p[1] * q[1]))


def toward(p, q):
    """The unit vector (in the metric of the half-plane) at p of the geodesic from p to q, as a
    Euclidean vector: its Euclidean length is the height of p."""
    (u, v), (u2, v2) = p, q
    if abs(u - u2) < 1e-12:
        return (0.0, v if v2 > v else -v)
    c = (u * u + v * v - u2 * u2 - v2 * v2) / (2 * (u - u2))
    tx, ty = -v, u - c
    if math.atan2(v2, u2 - c) < math.atan2(v, u - c):
        tx, ty = -tx, -ty
    n = math.hypot(tx, ty)
    return (v * tx / n, v * ty / n)


def chase_hyperbolic(d0, k, dt=2e-4, record=None, eps=2e-3):
    """Rabbit: the line u = 0, from (0, 1) upwards at the speed 1 (a = 1). Wolf: from the point at the
    distance d0 on the perpendicular through (0, 1), at the speed k. Returns the rabbit's run."""
    w, t = (math.tanh(d0), sech(d0)), 0.0
    assert abs(hdist(w, (0.0, 1.0)) - d0) < 1e-12
    prev = None
    while True:
        rab = (0.0, math.exp(t))
        rho = hdist(w, rab)
        if record is not None:
            record.append(w)
        if prev is not None:
            # first variation: the gap closes at the rate between k - 1 and k + 1
            rate = (prev - rho) / dt
            assert k - 1 - 1e-3 < rate < k + 1 + 1e-3, rate
        prev = rho
        if rho < eps:
            return t + rho / (k - 1)

        def vel(w, t):
            e = toward(w, (0.0, math.exp(t)))
            return (k * e[0], k * e[1])
        k1 = vel(w, t)
        k2 = vel((w[0] + dt / 2 * k1[0], w[1] + dt / 2 * k1[1]), t + dt / 2)
        k3 = vel((w[0] + dt / 2 * k2[0], w[1] + dt / 2 * k2[1]), t + dt / 2)
        k4 = vel((w[0] + dt * k3[0], w[1] + dt * k3[1]), t + dt)
        w = (w[0] + dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]),
             w[1] + dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1]))
        t += dt


def straight_hyperbolic(d0, k):
    """The rabbit's run h until a wolf that runs straight to the meeting point arrives:
    cosh(k h) = cosh(d0) cosh(h), solved by bisection."""
    lo, hi = 0.0, 50.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if math.cosh(k * mid) < math.cosh(d0) * math.cosh(mid):
            lo = mid
        else:
            hi = mid
    return lo


D0, K = 1.5, 2.0


def check_chase():
    # the angle of parallelism and the cost of running abreast
    for d in (1.0, 2.0, 3.0):
        Pi = 2 * math.atan(math.exp(-d))
        assert abs(math.cos(Pi) - math.tanh(d)) < 1e-12
        # the equidistant through the point at the distance d: the ray from the origin; its speed
        # against the speed of the foot on the line is cosh d
        w = (math.tanh(d), sech(d))
        h = 1e-6
        w2 = (w[0] * math.exp(h), w[1] * math.exp(h))
        assert abs(hdist(w, w2) / h - math.cosh(d)) < 1e-4
        assert abs(hdist(w2, (0.0, math.exp(h))) - d) < 1e-9
        # hyperbolic Pythagoras and the excess of the hypotenuse over the leg
        for s in (0.5, 2.0, 8.0):
            rho = hdist(w, (0.0, math.exp(s)))
            assert abs(math.cosh(rho) - math.cosh(d) * math.cosh(s)) < 1e-9 * math.cosh(rho)
            assert s + math.log(math.cosh(d)) <= rho + 1e-12 <= s + d + 1e-12
        assert abs(hdist(w, (0.0, math.exp(40.0))) - 40.0 - math.log(math.cosh(d))) < 1e-9
    assert (round(math.degrees(2 * math.atan(math.exp(-1.0))), 1),
            round(math.degrees(2 * math.atan(math.exp(-3.0))), 2)) == (40.4, 5.70)
    # the same integrator on a known case: far up the half-plane is nearly flat, but here we simply
    # compare the two strategies with the bounds from the first variation
    hs = straight_hyperbolic(D0, K)
    hp = chase_hyperbolic(D0, K)
    lower, upper = math.log(math.cosh(D0)) / (K - 1), D0 / (K - 1)
    assert lower <= hs <= hp <= upper, (lower, hs, hp, upper)
    assert abs(math.cosh(K * hs) - math.cosh(D0) * math.cosh(hs)) < 1e-9
    # the closed form of the straight run for k = 2: cosh h = (c + sqrt(c^2 + 8)) / 4, c = cosh d0
    c = math.cosh(D0)
    assert abs(math.cosh(hs) - (c + math.sqrt(c * c + 8)) / 4) < 1e-9
    # the table of the page (k = 2): the rabbit's run for the straight run and for the pursuit
    for d, straight, pursuit in ((1.0, 0.609, 0.685), (1.5, 0.969, 1.058), (3.0, 2.319, 2.354)):
        assert abs(straight_hyperbolic(d, 2.0) - straight) < 5e-4
        hp_d = chase_hyperbolic(d, 2.0)
        assert abs(hp_d - pursuit) < 5e-4 and abs(chase_hyperbolic(d, 2.0, 1e-4, None, 3e-4) - hp_d) < 2e-5
        assert math.log(math.cosh(d)) <= straight_hyperbolic(d, 2.0) <= hp_d <= d
    return hs, hp


def fig_chase(lang, hs, hp):
    S, UX, VY = 62.0, 96.0, 288.0
    Q = lambda u, v: (UX + S * u, VY - S * v)
    Pi = math.degrees(2 * math.atan(math.exp(-D0)))
    L = {
        'en': dict(l1='rabbit: runs up a line at the speed c', l2='wolf at the speed 2c: curve of pursuit',
                   l3='wolf: straight run to the meeting point', l4='equidistant: running abreast at d₀',
                   l5=f'limiting parallels: cone of aim, Π = {num(Pi, lang, 1)}°',
                   n0='d₀ = 1.5a, wolf twice as fast.', n1='The rabbit runs before it is caught:',
                   n2=f'straight run {num(hs, lang)}a (plane: {num(D0 / math.sqrt(3), lang)}a)',
                   n3=f'pursuit {num(hp, lang)}a (plane: {num(D0 * 2 / 3, lang)}a)',
                   n4=f'between the bounds {num(math.log(math.cosh(D0)), lang)}a and {num(D0, lang)}a',
                   edge='v = 0: infinitely far', d0='d₀'),
        'sr': dict(l1='зец: трчи уз праву брзином c', l2='вук брзином 2c: крива потере',
                   l3='вук: право трчање до места сусрета', l4='еквидистанта: трчање упоредо на d₀',
                   l5=f'граничне паралеле: конус циљања, Π = {num(Pi, lang, 1)}°',
                   n0='d₀ = 1,5a, вук двапут бржи.', n1='Зец претрчи пре него што је ухваћен:',
                   n2=f'право трчање {num(hs, lang)}a (раван: {num(D0 / math.sqrt(3), lang)}a)',
                   n3=f'потера {num(hp, lang)}a (раван: {num(D0 * 2 / 3, lang)}a)',
                   n4=f'између граница {num(math.log(math.cosh(D0)), lang)}a и {num(D0, lang)}a',
                   edge='v = 0: бесконачно далеко', d0='d₀'),
    }[lang]
    b = []
    W = (math.tanh(D0), sech(D0))
    vtop = 4.25
    b.append(line(Q(-1.3, 0), Q(3.1, 0), GREY, 1.2, '5 4'))
    b.append(text(Q(0.8, 0)[0], VY + 16, L['edge'], GREY, 10.5, 'middle'))
    # the cone of aim at W: between the two limiting parallels, Pi on each side of the perpendicular
    wq = Q(*W)
    a1, a2 = math.pi / 2, math.pi / 2 + 2 * math.radians(Pi)
    assert abs(a2 - (math.atan2(W[1], W[0] - 1 / (2 * W[0])) + math.pi / 2)) < 1e-9
    assert abs((a1 + a2) / 2 - (math.atan2(W[1], W[0]) + math.pi / 2)) < 1e-9
    wedge = [wq] + [(wq[0] + 34 * math.cos(a1 + i * (a2 - a1) / 20), wq[1] - 34 * math.sin(a1 + i * (a2 - a1) / 20))
                    for i in range(21)]
    b.append('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in wedge) + f' Z" fill="{GOLD}" fill-opacity="0.22"/>')
    # limiting parallels through W: the vertical line and the half-circle through the origin
    b.append(line(Q(*W), Q(W[0], vtop), GOLD, 1.1, '2 4'))
    c = 1 / (2 * W[0])
    phiW = math.atan2(W[1], W[0] - c)
    b.append(polyline([Q(c + c * math.cos(phiW + i * (math.pi - phiW) / 60), c * math.sin(phiW + i * (math.pi - phiW) / 60))
                       for i in range(61)], GOLD, 1.1, '2 4'))
    # the equidistant through W
    b.append(line(Q(0, 0), Q(2.9, 2.9 * W[1] / W[0]), PURPLE, 1.4, '6 4'))
    # the perpendicular from W to the line
    phi0 = math.atan2(W[1], W[0])
    b.append(polyline([Q(math.cos(phi0 + i * (math.pi / 2 - phi0) / 40), math.sin(phi0 + i * (math.pi / 2 - phi0) / 40))
                       for i in range(41)], GREY, 1.2))
    b.append(text(Q(0.21, 1.1)[0], Q(0.21, 1.1)[1], L['d0'], GREY, 11, 'middle'))
    # the rabbit's line
    b.append(line(Q(0, 0), Q(0, vtop), BLUE, 2.2))
    top = Q(0, vtop)
    b.append(f'  <path d="M {top[0] - 5:.1f} {top[1] + 9:.1f} L {top[0]:.1f} {top[1] - 1:.1f} L {top[0] + 5:.1f} {top[1] + 9:.1f}" fill="none" stroke="{BLUE}" stroke-width="2.2"/>')
    # the straight run
    m = (0.0, math.exp(hs))
    cc = (W[0] ** 2 + W[1] ** 2 - m[1] ** 2) / (2 * W[0])
    rr = math.hypot(W[0] - cc, W[1])
    pa, pb = math.atan2(W[1], W[0] - cc), math.atan2(m[1], -cc)
    arc = [(cc + rr * math.cos(pa + i * (pb - pa) / 80), rr * math.sin(pa + i * (pb - pa) / 80)) for i in range(81)]
    length = sum(math.hypot(q[0] - p[0], q[1] - p[1]) / ((p[1] + q[1]) / 2) for p, q in zip(arc, arc[1:]))
    assert abs(length - K * hs) < 1e-3
    b.append(polyline([Q(*p) for p in arc], WHITE, 1.5, '6 4'))
    # the curve of pursuit
    rec = []
    assert abs(chase_hyperbolic(D0, K, 2e-4, rec) - hp) < 1e-9
    plen = sum(hdist(p, q) for p, q in zip(rec, rec[1:]))
    assert abs(plen - K * hp) < 1e-2
    b.append(polyline([Q(*p) for p in rec[::20]] + [Q(0, math.exp(hp))], PINK, 2.6))
    b.append(dot(Q(*m), 3.2, WHITE))
    b.append(dot(Q(0, math.exp(hp)), 3.8, PINK, WHITE))
    b.append(dot(Q(0, 1), 3.6, BLUE))
    b.append(dot(Q(*W), 3.8, WHITE))
    b.append(text(Q(*W)[0] + 9, Q(*W)[1] + 13, {'en': 'wolf', 'sr': 'вук'}[lang], WHITE, 11))
    b.append(text(Q(0, 1)[0] - 9, Q(0, 1)[1] + 4, {'en': 'rabbit', 'sr': 'зец'}[lang], WHITE, 11, 'end'))
    # legend and numbers
    for i, (col, key, dash) in enumerate([(BLUE, 'l1', None), (PINK, 'l2', None), (WHITE, 'l3', '6 4'),
                                          (PURPLE, 'l4', '6 4'), (GOLD, 'l5', '2 4')]):
        y = 36 + 19 * i
        b.append(line((278, y - 4), (300, y - 4), col, 2.2, dash))
        b.append(text(306, y, L[key], WHITE, 10))
    for i, key in enumerate(('n0', 'n1', 'n2', 'n3', 'n4')):
        b.append(text(306, 152 + 18 * i, L[key], WHITE if i < 2 else GREY, 10, 'start', i == 0))
    write('03_chase', lang, b)


check_tractrix()
check_bouguer()
check_pseudosphere()
HS, HP = check_chase()
for lang in ('en', 'sr'):
    fig_tractrix(lang)
    fig_bouguer(lang)
    fig_pseudosphere(lang)
    fig_chase(lang, HS, HP)
print(f'figures written to {OUT}; hyperbolic chase d0 = {D0}a, k = {K:g}: straight run {HS:.4f}a, '
      f'pursuit {HP:.4f}a (plane: {D0 / math.sqrt(3):.4f}a, {D0 * 2 / 3:.4f}a)')
