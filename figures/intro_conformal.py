#!/usr/bin/env python3
"""Figures of lesson `conformal_maps_riemann_dirichlet`.

  conformal_wing         left the plane of z with the circle through 1 about c = -0.1 + 0.1i and the lines of the flow
                         around it with the whirl 0.2; right their images under Joukowski's map z + 1/z, a wing
  conformal_half_rims    left the unit disc whose upper rim has the temperature 1 and whose lower rim has 0, with the
                         curves of equal temperature; right the same curves in the half-plane, where they are rays

The script also checks every number of the lesson: mirrors and their products, Moebius maps, the cross-ratio, the motions
of the disc, two steps of 1/2, Joukowski's map, the whirl of the wing, the field of a ribbon, the zeros of two
polynomials, the strip, Poisson's kernel and formula, two half-circles and the six exercises.

Usage: python3 figures/intro_conformal.py <out_dir>
"""
import cmath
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


# ---------------------------------------------------------------- checks of the lesson
def near(x, shown):
    """x rounds to the number `shown`, given as a string with its decimals, for example '1.0571'."""
    unit = 10.0 ** -(len(shown.split('.')[1]) if '.' in shown else 0)
    return abs(x - float(shown)) <= unit / 2 * (1 + 1e-9)


def along(f, gamma, a, b, n=4000):
    """The integral of f along the path gamma from the time a to the time b (rule of the midpoints of the chords)."""
    h, s = (b - a) / n, 0j
    for k in range(n):
        p, q = gamma(a + k * h), gamma(a + (k + 1) * h)
        s += f(gamma(a + (k + 0.5) * h)) * (q - p)
    return s


def round_circle(f, c, r, n=2000):
    """The integral over the circle, by equal steps of the angle; exact to rounding for a function analytic near it."""
    s = 0j
    for k in range(n):
        e = r * cmath.exp(2j * math.pi * k / n)
        s += f(c + e) * 1j * e
    return s * 2 * math.pi / n


def close(z, w, tol=1e-9):
    return abs(z - w) < tol


def mirror(c, r, z):
    return c + r * r / (z - c).conjugate()


def turn(a, z):
    return (z - a) / (1 - a.conjugate() * z)


def distance(z, w):
    return math.acosh(1 + 2 * abs(z - w) ** 2 / ((1 - abs(z) ** 2) * (1 - abs(w) ** 2)))


def cross(z1, z2, z3, z4):
    return (z3 - z1) * (z4 - z2) / ((z3 - z2) * (z4 - z1))


def joukowski(z):
    return z + 1 / z


def zeros(f, df, r):
    """The number of zeros in the disc of the radius r about 0, by the integral of f'/f."""
    n = round_circle(lambda z: df(z) / f(z), 0, r) / (2j * math.pi)
    assert close(n, round(n.real), 1e-8)
    return round(n.real)


def kernel(w, e):
    return (1 - abs(w) ** 2) / abs(e - w) ** 2


def poisson(w, u, n=4000):
    return sum(kernel(w, e) * u(e) for e in (cmath.exp(2j * math.pi * (k + 0.5) / n) for k in range(n))) / n


C = -0.1 + 0.1j
R = abs(1 - C)
GAMMA = 2 * C.imag


def speed(zeta):
    """F'(zeta) for the flow around the circle with the whirl GAMMA."""
    return 1 - R * R / zeta ** 2 + 1j * GAMMA / zeta


def stream(zeta):
    """Im F(zeta); constant along a line of the flow."""
    return zeta.imag - R * R * zeta.imag / abs(zeta) ** 2 + GAMMA * math.log(abs(zeta))


def half_rims(w):
    return 0.5 + math.atan(2 * w.imag / (1 - abs(w) ** 2)) / math.pi


def checks():
    rnd = random.Random(7)
    point = lambda s=2.0: complex(rnd.uniform(-s, s), rnd.uniform(-s, s))
    pi = math.pi
    for _ in range(40):
        # mirrors and Moebius maps
        z, c, r, q = point(), point(), rnd.uniform(0.3, 2), rnd.uniform(0.3, 2)
        m = mirror(c, r, z)
        assert close(abs(m - c) * abs(z - c), r * r) and close(mirror(c, r, m), z)
        assert close(mirror(0, q, mirror(0, r, z)), (q / r) ** 2 * z, 1e-8)
        assert close(mirror(0, 1, z).conjugate(), 1 / z)
        al = rnd.uniform(0, 3)
        assert close(cmath.exp(1j * al) * z.conjugate().conjugate(), cmath.exp(1j * al) * z)
        a, b, cc, d = point(), point(), point(), point()
        mo = lambda t: (a * t + b) / (cc * t + d)
        assert close(mo(z), (b * cc - a * d) / cc ** 2 / (z + d / cc) + a / cc, 1e-7)
        p = [point() for _ in range(4)]
        assert close(cross(*p), cross(*map(mo, p)), 1e-5 * (1 + abs(cross(*p))))
        # the motions of the disc
        a, z, w = point(0.7), point(0.7), point(0.7)
        assert close(1 - abs(turn(a, z)) ** 2,
                     (1 - abs(a) ** 2) * (1 - abs(z) ** 2) / abs(1 - a.conjugate() * z) ** 2)
        assert close(turn(-a, turn(a, z)), z) and close(distance(turn(a, z), turn(a, w)), distance(z, w), 1e-6)
        # Joukowski's map
        t, rr = rnd.uniform(0, 2 * pi), rnd.uniform(1.05, 3)
        e = cmath.exp(1j * t)
        assert close(joukowski(rr * e), complex((rr + 1 / rr) * math.cos(t), (rr - 1 / rr) * math.sin(t)))
        assert close(joukowski(z) - 2, (z - 1) ** 2 / z, 1e-8)
        assert close(stream(R * e), GAMMA * math.log(R))
        zz = rr * e
        assert close(1 / abs(zz - 1 / zz), 1 / math.sqrt(abs(joukowski(zz) ** 2 - 4)), 1e-8)
        # Poisson's kernel: the stretching of the rim, the chord, the polar form, the horocycle
        dt = 1e-6
        assert close(abs(turn(w, e * cmath.exp(1j * dt)) - turn(w, e)) / dt, kernel(w, e), 1e-4 * kernel(w, e) + 1e-6)
        u = (w - e) / abs(w - e)
        far = e - 2 * (e.conjugate() * u).real * u
        assert close(abs(far), 1) and close(abs(far - w) / abs(e - w), kernel(w, e), 1e-7)
        rad, phi = abs(w), cmath.phase(w)
        assert close((1 - rad ** 2) / (1 - 2 * rad * math.cos(t - phi) + rad ** 2), kernel(w, e), 1e-8)
        k = kernel(w, e)
        assert close(abs(w - e * k / (k + 1)), 1 / (k + 1), 1e-8)
    # worked examples of parts 1 and 2
    cayley = lambda z: (z - 1j) / (z + 1j)
    assert close(cayley(0), -1) and close(cayley(1), -1j) and close(cayley(-1), 1j) and close(abs(cayley(5.3)), 1)
    w = 0.3 + 0.4j
    assert close(cayley(1j * (1 + w) / (1 - w)), w)
    assert close(turn(-0.5 + 0j, 0.5), 0.8)
    assert close(distance(0, 0.5), math.log(3)) and close(distance(0, 0.8), 2 * math.log(3))
    # part 3
    assert close(2.5 ** 2 - 1.5 ** 2, 4)
    assert close(R ** 2, 1.22) and near(R, '1.105') and close(GAMMA, 0.2) and close(speed(1 - C), 0)
    assert abs(-1 - C) < R
    # part 4
    quintic = (lambda z: z ** 5 + 3 * z + 1, lambda z: 5 * z ** 4 + 3)
    assert zeros(*quintic, 1) == 1 and zeros(*quintic, 2) == 5
    assert near(quintic[0](-0.34), '-0.025') and near(quintic[0](-0.33), '0.006')
    quartic = (lambda z: z ** 4 - 5 * z + 1, lambda z: 4 * z ** 3 - 5)
    assert zeros(*quartic, 1) == 1 and zeros(*quartic, 2) == 4
    # part 5: the strip
    strip = lambda z: cayley(cmath.exp(z))
    assert close(strip(0.5j * pi), 0) and close(abs(strip(1.3)), 1) and close(abs(strip(-0.4 + 1j * pi)), 1)
    assert abs(strip(0.7 + 2j)) < 1
    # part 6
    assert close(kernel(0.5, 1), 3) and close(kernel(0.5, -1), 1 / 3)
    w = 0.4 - 0.5j
    assert close(poisson(w, lambda e: cmath.exp(e).real), cmath.exp(w).real)
    step = lambda e: 1.0 if e.imag > 0 else 0.0
    for w in (0.2 + 0.3j, -0.6 - 0.1j, 0.5j):
        assert close(poisson(w, step), half_rims(w), 1e-4)
        assert close(half_rims(w), 0.5 + cmath.phase((1 + w) / (1 - w)) / pi)
    y = math.sqrt(2) - 1
    assert near(y, '0.414') and close(half_rims(1j * y), 0.75) and close(math.atan(y), pi / 8)
    # the exercises
    for y in (-3.0, 0.2, 1.7):
        assert close(abs(mirror(0, 1, 0.5 + 1j * y) - 1), 1)
    f = lambda z: (2 * z - 1) / (2 - z)
    assert close(f(0.3j), turn(0.5 + 0j, 0.3j)) and close(f(0), -0.5)
    assert close((f(0.5 + 1e-6) - f(0.5 - 1e-6)) / 2e-6, 4 / 3, 1e-6)
    assert close(3 + 1 / 3, 10 / 3) and close(3 - 1 / 3, 8 / 3) and close(100 / 9 - 64 / 9, 4)
    q = (1 + 1j) / math.sqrt(2)
    assert close(q * q, 1j) and close(cayley(q * q), 0)
    assert close((1 - 0.5) / (1 + 0.5), 1 / 3)


# ---------------------------------------------------------------- the figures
def flow_line(y0, left=-4.2, right=4.2, h=0.01):
    """A line of the flow, from the left edge, by the method of Runge and Kutta with the unit speed."""
    def v(s):
        d = speed(s).conjugate()
        return d / abs(d)
    s, out = complex(left, y0), []
    level = stream(s)
    while s.real < right and len(out) < 4000:
        out.append(s + C)
        k1 = v(s)
        k2 = v(s + h / 2 * k1)
        k3 = v(s + h / 2 * k2)
        k4 = v(s + h * k3)
        s += h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    assert abs(stream(s) - level) < 1e-3 and s.real >= right, (y0, s, stream(s) - level)
    return out


def pieces(points, inside, every=9):
    """The parts of a polyline that lie in a panel, with every ninth point kept."""
    out, run = [], []
    for k, p in enumerate(points):
        if inside(p):
            run.append(p)
        elif run:
            out.append(run)
            run = []
    if run:
        out.append(run)
    return [r[::every] + [r[-1]] for r in out if len(r) > every]


def wing(lang):
    t = {'en': ('plane of z', 'plane of w = z + 1/z', 'the circle through 1', 'the wing',
                'The lines of the flow leave the edge smoothly: whirl \u03b3 = 0.2'),
         'sr': ('раван z', 'раван w = z + 1/z', 'кружница кроз 1', 'крило',
                'Линије тока глатко напуштају ивицу: вртлог \u03b3 = 0,2')}[lang]
    lx, ly, ls = 122, 160, 52
    rx, ry, rs = 398, 160, 41
    left = lambda z: (lx + ls * z.real, ly - ls * z.imag)
    right = lambda z: (rx + rs * z.real, ry - rs * z.imag)
    inl = lambda p: 14 <= p[0] <= 230 and 44 <= p[1] <= 276
    inr = lambda p: 266 <= p[0] <= 526 and 44 <= p[1] <= 276
    body = [f'  <rect x="12" y="42" width="220" height="236" rx="10" fill="#0b1220" stroke="{GREY}" '
            'stroke-opacity="0.35"/>',
            f'  <rect x="264" y="42" width="264" height="236" rx="10" fill="#0b1220" stroke="{GREY}" '
            'stroke-opacity="0.35"/>']
    for k in range(-13, 14):
        path = flow_line(0.32 * k + 0.05)
        for run in pieces([left(z) for z in path], inl):
            body.append(polyline(run, BLUE, 1.1))
        for run in pieces([right(joukowski(z)) for z in path], inr):
            body.append(polyline(run, BLUE, 1.1))
    # the circles and the wing
    unit = [left(cmath.exp(2j * math.pi * k / 72)) for k in range(73)]
    rim = [C + R * cmath.exp(1j * (cmath.phase(1 - C) + 2 * math.pi * k / 180)) for k in range(181)]
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in map(left, rim)) + ' Z'
    body.append(f'  <path d="{d}" fill="#3b1a2e" stroke="{PINK}" stroke-width="2.2"/>')
    body.append(polyline(unit, GREY, 1.2, '4 4'))
    image = [joukowski(z) for z in rim]
    assert close(image[0], 2, 1e-9) and -2.1 < min(w.real for w in image) < -2.0
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in map(right, image)) + ' Z'
    body.append(f'  <path d="{d}" fill="#3b1a2e" stroke="{PINK}" stroke-width="2.2" stroke-linejoin="round"/>')
    for z, s, dx, dy, a in ((1, '1', -6, 15, 'end'), (-1, '\u22121', 7, 15, 'start')):
        p = left(complex(z))
        body += [dot(p, 3.4, GOLD), text(p[0] + dx, p[1] + dy, s, GOLD, 12, a, True)]
    p = left(C)
    body += [dot(p, 2.8, WHITE), text(p[0] + 6, p[1] - 5, 'c', WHITE, 12)]
    p = right(2 + 0j)
    body += [dot(p, 3.4, GOLD), text(p[0] + 7, p[1] - 3, '2', GOLD, 11, 'start', True)]
    body += arrow((236, 160), (260, 160), WHITE, 1.8)
    body += [text(122, 30, t[0], WHITE, 13, 'middle', True), text(396, 30, t[1], WHITE, 13, 'middle', True),
             text(122, 293, t[2], PINK, 11.5, 'middle'), text(396, 293, t[3], PINK, 11.5, 'middle'),
             text(270, 312, t[4], WHITE, 12, 'middle')]
    write('conformal_wing', lang, body)


def blend(s):
    """A colour between blue (temperature 0) and pink (temperature 1)."""
    a, b = (0x38, 0xbd, 0xf8), (0xf4, 0x72, 0xb6)
    return '#' + ''.join(f'{round(x + s * (y - x)):02x}' for x, y in zip(a, b))


def rims(lang):
    t = {'en': ('the disc', 'the half-plane', 'temperature 1', 'temperature 0', 'Curves of equal temperature: arcs become rays'),
         'sr': ('круг', 'полураван', 'температура 1', 'температура 0', 'Криве једнаке температуре: лукови постају полуправе')}[lang]
    cx, cy, rr = 142, 162, 104
    ox, oy, unit, length = 352, 162, 62, 122
    disc = lambda w: (cx + rr * w.real, cy - rr * w.imag)
    half = lambda z: (ox + unit * z.real, oy - unit * z.imag)
    body = []
    for j in range(1, 8):
        u = j / 8
        col = blend(u)
        wide = 2.4 if j in (4, 6) else 1.4
        ang = math.pi * (u - 0.5)
        # the ray z = s e^{i ang} comes from w = (z - 1)/(z + 1)
        pts = []
        for k in range(-24, 25):
            z = math.exp(k / 5) * cmath.exp(1j * ang)
            w = (z - 1) / (z + 1)
            assert close(half_rims(w), u)
            if j != 4:
                slope = math.tan(ang)
                assert close(abs(w + 1j / slope), math.sqrt(1 + 1 / slope ** 2), 1e-9)
            pts.append(disc(w))
        body.append(polyline([disc(-1)] + pts + [disc(1)], col, wide))
        e = cmath.exp(1j * ang)
        body.append(line((ox, oy), (ox + length * e.real, oy - length * e.imag), col, wide))
        tip = (ox + (length + 13) * e.real, oy - (length + 13) * e.imag + 4)
        name = {1: '1/8', 2: '1/4', 3: '3/8', 4: '1/2', 5: '5/8', 6: '3/4', 7: '7/8'}[j]
        body.append(text(tip[0], tip[1], name, col, 11, 'middle', j in (4, 6)))
    for j, name in ((2, '1/4'), (4, '1/2'), (6, '3/4')):
        y = math.tan(math.pi * (j / 8 - 0.5) / 2)
        p = disc(1j * y)
        body.append(text(p[0] - 30, p[1] - (9 if j == 2 else 5), name, blend(j / 8), 11, 'middle', True))
    arc = lambda a, b: [disc(cmath.exp(1j * (a + (b - a) * k / 90))) for k in range(91)]
    body += [polyline(arc(0, math.pi), PINK, 4), polyline(arc(math.pi, 2 * math.pi), BLUE, 4),
             line((ox, oy), (ox, oy - length), PINK, 4), line((ox, oy), (ox, oy + length), BLUE, 4)]
    w = 1j * (math.sqrt(2) - 1)
    z = (1 + w) / (1 - w)
    assert close(z, cmath.exp(0.25j * math.pi))
    body += [dot(disc(w), 4, GOLD), dot(half(z), 4, GOLD), dot(disc(0), 3.4, WHITE), dot(half(1), 3.4, WHITE)]
    body += [dot(disc(-1), 3.4, WHITE), dot(disc(1), 3.4, WHITE), dot((ox, oy), 3.4, WHITE)]
    body += [text(cx - rr - 8, cy + 4, '\u22121', WHITE, 12, 'end'), text(cx + rr + 8, cy + 4, '1', WHITE, 12),
             text(cx, cy - rr - 9, t[2], PINK, 12, 'middle', True), text(cx, cy + rr + 19, t[3], BLUE, 12, 'middle', True)]
    body += arrow((272, 118), (330, 118), WHITE, 1.8)
    body += [text(301, 108, '(1+w)/(1\u2212w)', WHITE, 11, 'middle'),
             text(cx, 26, t[0], WHITE, 13, 'middle', True), text(430, 26, t[1], WHITE, 13, 'middle', True),
             text(270, 309, t[4], WHITE, 12.5, 'middle')]
    write('conformal_half_rims', lang, body)


if __name__ == '__main__':
    checks()
    for lang in ('en', 'sr'):
        wing(lang)
        rims(lang)
    print('all checks of the lesson hold; 4 figures written to', OUT)
