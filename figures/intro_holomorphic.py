#!/usr/bin/env python3
"""Figures of lesson `complex_numbers_holomorphic_functions`.

  holomorphic_square_grid   the net of squares with the step 1/4 on [0, 3/2]^2 and its image under w = z^2: the lines
                            x = a and y = a become parabolas with the common focus 0; one square and its image in gold
  stereographic_section     the unit sphere and the plane of the complex numbers cut by the vertical plane through the
                            real axis, with the lines from the north pole through 1/2, 2 and -3 and the points where
                            they meet the sphere

The script also checks every number of the lesson: the cube roots of 8i, the points on the sphere and the circle of the
plane X = Z, the three mirrors, cos(10i), the quotients of the counterexample, the spiral, the parabolas and circles of
the grids, the conjugates, the harmonic functions, the corner, and the six exercises.

Usage: python3 figures/intro_holomorphic.py <out_dir>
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


def P(z):
    n = abs(z) ** 2
    return (2 * z.real / (n + 1), 2 * z.imag / (n + 1), (n - 1) / (n + 1))


def same(p, q, tol=1e-12):
    return all(abs(a - b) < tol for a, b in zip(p, q))


def checks():
    rnd = random.Random(7)
    sample = [complex(rnd.uniform(-3, 3), rnd.uniform(-3, 3)) for _ in range(200)]
    # 1.A
    s3 = math.sqrt(3)
    roots = [2 * cmath.exp(1j * (math.pi / 2 + 2 * math.pi * k) / 3) for k in range(3)]
    for r, shown in zip(roots, (s3 + 1j, -s3 + 1j, -2j)):
        assert abs(r - shown) < 1e-12 and abs(r ** 3 - 8j) < 1e-12
    assert abs(sum(roots)) < 1e-12
    # 1.B
    assert same(P(1 + 2j), (1 / 3, 2 / 3, 2 / 3)) and abs((1 / 3 + 2j / 3) / (1 - 2 / 3) - (1 + 2j)) < 1e-12
    for z in sample:
        X, Y, Z = P(z)
        assert abs(X * X + Y * Y + Z * Z - 1) < 1e-12 and abs((X + 1j * Y) / (1 - Z) - z) < 1e-9
        t = 2 / (abs(z) ** 2 + 1)
        assert same((X, Y, Z), (t * z.real, t * z.imag, 1 - t))
        a, b, c, d = (rnd.uniform(-1, 1) for _ in range(4))
        lhs = (a * X + b * Y + c * Z - d) * (abs(z) ** 2 + 1)
        assert abs(lhs - ((c - d) * abs(z) ** 2 + 2 * a * z.real + 2 * b * z.imag - (c + d))) < 1e-9
        assert same(P(z.conjugate()), (X, -Y, Z)) and same(P(1 / z.conjugate()), (X, Y, -Z), 1e-9)
        assert same(P(1 / z), (X, -Y, -Z), 1e-9) and same(P(-1 / z.conjugate()), (-X, -Y, -Z), 1e-9)
        assert (abs(z) < 1) == (Z < 0)
    for k in range(12):
        z = 1 + math.sqrt(2) * cmath.exp(2j * math.pi * k / 12)
        assert abs(P(z)[0] - P(z)[2]) < 1e-12
    # 2.A
    assert near(cmath.cos(10j).real, '11013.23') and abs(cmath.cos(10j).imag) < 1e-9
    # 2.B
    f = lambda z: z ** 5 / abs(z) ** 4 if z else 0
    assert abs(f(0.01 * (1 + 1j)) / (0.01 * (1 + 1j)) + 1) < 1e-12 and abs(f(0.01) / 0.01 - 1) < 1e-12
    assert abs(f(0.3j) - 0.3j) < 1e-15
    # 2.C
    c = -0.1 + 1j
    m = abs(cmath.exp(2 * math.pi * c))
    assert near(m, '0.5335') and near(m * m, '0.2846') and near(0.5335 ** 2, '0.2846')
    assert near(math.exp(-0.2 * math.pi), '0.5335') and near(math.exp(-0.4 * math.pi), '0.2846')
    # 3.B
    for a in (0.25, 0.5, 1.0, -0.75):
        for t in (-2.0, -0.3, 0.4, 1.7):
            w = complex(a, t) ** 2
            assert abs(w.real - (a * a - w.imag ** 2 / (4 * a * a))) < 1e-12 and abs(abs(w) - (2 * a * a - w.real)) < 1e-12
            w = complex(t, a) ** 2
            assert abs(w.real - (w.imag ** 2 / (4 * a * a) - a * a)) < 1e-12 and abs(abs(w) - (w.real + 2 * a * a)) < 1e-12
            assert abs(abs(1 / complex(a, t) - 1 / (2 * a)) - 1 / (2 * abs(a))) < 1e-12
            assert abs(abs(1 / complex(t, a) + 0.5j / a) - 1 / (2 * abs(a))) < 1e-12
    w = 1 / (1 + 1j)
    assert abs(w - (1 - 1j) / 2) < 1e-15 and abs((w - 0.5) + 0.5j) < 1e-15 and abs((w + 0.5j) - 0.5) < 1e-15
    # 3.C, 4.A: derivatives of Log and of the square root; the conjugates
    h = 1e-6
    for z in sample[:40]:
        if abs(z.imag) > 0.1:
            assert abs((cmath.log(z + h) - cmath.log(z - h)) / (2 * h) - 1 / z) < 1e-6
            assert abs((cmath.sqrt(z + h) - cmath.sqrt(z - h)) / (2 * h) - 1 / (2 * cmath.sqrt(z))) < 1e-6
        x, y = z.real, z.imag
        assert abs(z ** 3 - complex(x ** 3 - 3 * x * y * y, 3 * x * x * y - y ** 3)) < 1e-9
        assert abs(z * z - complex(x * x - y * y, 2 * x * y)) < 1e-12
        # 4.C: the Laplacian of u o f by second differences, u = x^2 + 3y^2 (Laplacian 8), f = z^2
        u = lambda w: w.real ** 2 + 3 * w.imag ** 2
        k = 1e-3
        lap = (u((z + k) ** 2) + u((z - k) ** 2) + u((z + 1j * k) ** 2) + u((z - 1j * k) ** 2) - 4 * u(z ** 2)) / k ** 2
        assert abs(lap - abs(2 * z) ** 2 * 8) < 1e-3
        assert abs(math.hypot(2 * y, 2 * x) - 2 * abs(z)) < 1e-12
    # exercises
    for s in (1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j):
        assert abs(s ** 4 + 4) < 1e-12
    assert same(P(3 + 4j), (3 / 13, 4 / 13, 12 / 13)) and same(P(3 + 4j), (6 / 26, 8 / 26, 24 / 26))
    assert abs(-1 / (3 - 4j) + (3 + 4j) / 25) < 1e-15
    for k in (-1, 0, 2):
        assert abs(cmath.exp(complex(math.log(2), math.pi / 2 + 2 * math.pi * k)) - 2j) < 1e-12
    assert abs(cmath.phase(complex(1, s3)) / math.pi - 1 / 3) < 1e-15


# ---------------------------------------------------------------- figure 1
def square_grid(lang):
    L = (lambda en, sr: en) if lang == 'en' else (lambda en, sr: sr)
    ax, ay, sa = 38, 272, 142           # left panel: origin and scale
    bx, by, sb = 402, 272, 47           # right panel
    A = lambda z: (ax + sa * z.real, ay - sa * z.imag)
    B = lambda z: (bx + sb * z.real, by - sb * z.imag)
    m, step, top = 6, 0.25, 1.5
    out = []
    # the gold square and its image
    x0, y0 = 1.0, 0.5
    corners = [complex(x0, y0), complex(x0 + step, y0), complex(x0 + step, y0 + step), complex(x0, y0 + step)]
    rim = []
    for p, q in zip(corners, corners[1:] + corners[:1]):
        rim += [p + (q - p) * t / 12 for t in range(12)]
    for M, pts in ((A, rim), (B, [z * z for z in rim])):
        d = 'M ' + ' L '.join('{:.2f} {:.2f}'.format(*M(z)) for z in pts) + ' Z'
        out.append(f'  <path d="{d}" fill="{GOLD}" fill-opacity="0.55" stroke="{GOLD}" stroke-width="1.6"/>')
    for k in range(1, m + 1):
        a = k * step
        out.append(line(A(complex(a, 0)), A(complex(a, top)), BLUE, 1.3))
        out.append(line(A(complex(0, a)), A(complex(top, a)), PINK, 1.3))
        out.append(polyline([B(complex(a, top * t / 40) ** 2) for t in range(41)], BLUE, 1.3))
        out.append(polyline([B(complex(top * t / 40, a) ** 2) for t in range(41)], PINK, 1.3))
    # the axes
    out.append(line(A(0), A(complex(top, 0)), PINK, 2.6))
    out.append(line(A(0), A(complex(0, top)), BLUE, 2.6))
    out.append(line(B(0), B(complex(top ** 2, 0)), PINK, 2.6))
    out.append(line(B(0), B(complex(-top ** 2, 0)), BLUE, 2.6))
    out.append(dot(A(0), 3.6, WHITE))
    out.append(dot(B(0), 3.6, WHITE))
    out += [text(38, 34, L('the plane of z', 'раван z'), WHITE, 14, bold=True),
            text(402, 34, L('the plane of w = z²', 'раван w = z²'), WHITE, 14, 'middle', True),
            text(ax - 4, ay + 18, '0', GREY, 12, 'middle'),
            text(ax + sa, ay + 18, '1', GREY, 12, 'middle'),
            text(ax - 9, ay - sa + 4, 'i', GREY, 12, 'end'),
            text(bx, by + 18, '0', GREY, 12, 'middle'),
            text(bx + 2 * sb, by + 18, '2', GREY, 12, 'middle'),
            text(bx - 2 * sb, by + 18, '−2', GREY, 12, 'middle'),
            text(ax + 0.62 * sa, ay + 34, L('90° at 0', '90° у 0'), WHITE, 12, 'middle'),
            text(bx, by + 34, L('180° at 0', '180° у 0'), WHITE, 12, 'middle')]
    out += arrow((262, 160), (292, 160), WHITE, 2)
    out.append(text(277, 150, 'z²', WHITE, 13, 'middle'))
    return out


# ---------------------------------------------------------------- figure 2
def section(lang):
    L = (lambda en, sr: en) if lang == 'en' else (lambda en, sr: sr)
    cx, cy, s = 296, 176, 84
    M = lambda X, Z: (cx + s * X, cy - s * Z)
    N = M(0, 1)
    out = [line((18, cy), (524, cy), GREY, 1.6), circle((cx, cy), s, BLUE, 2.2)]
    pts = [(-3.0, '−3', 'P(−3)', PINK), (0.5, '½', 'P(½)', GOLD), (2.0, '2', 'P(2)', PURPLE)]
    for z, name, pname, col in pts:
        X, _, Z = P(complex(z, 0))
        assert abs(X * X + Z * Z - 1) < 1e-12
        end = M(z, 0) if abs(z) > 1 else M(X, Z)
        out.append(line(N, end, col, 1.8))
        out.append(dot(M(z, 0), 4, WHITE))
        out.append(dot(M(X, Z), 5, col))
    assert same(P(-3 + 0j), (-0.6, 0, 0.8)) and same(P(0.5 + 0j), (0.8, 0, -0.6)) and same(P(2 + 0j), (0.8, 0, 0.6))
    out += [dot(M(1, 0), 4, WHITE), dot(M(0, 0), 3, GREY), dot(N, 5.5, WHITE)]
    out += [text(N[0], N[1] - 13, 'N = ∞', WHITE, 14, 'middle', True),
            text(M(-3, 0)[0], cy + 20, '−3', WHITE, 13, 'middle'),
            text(M(0, 0)[0] - 4, cy + 18, '0', GREY, 12, 'end'),
            text(M(0.5, 0)[0] - 4, cy + 20, '½', WHITE, 13, 'end'),
            text(M(1, 0)[0] + 9, cy + 20, '1', WHITE, 13),
            text(M(2, 0)[0], cy + 20, '2', WHITE, 13, 'middle'),
            text(M(-0.6, 0.8)[0] - 8, M(-0.6, 0.8)[1] - 9, 'P(−3)', PINK, 13, 'end'),
            text(M(0.8, 0.6)[0] + 10, M(0.8, 0.6)[1] - 5, 'P(2)', PURPLE, 13),
            text(M(0.8, -0.6)[0] + 10, M(0.8, -0.6)[1] + 12, 'P(½)', GOLD, 13),
            text(524, cy - 9, L('real axis', 'реална оса'), GREY, 12, 'end'),
            text(24, 226, L('coordinates (X, Z):', 'координате (X, Z):'), GREY, 12),
            text(24, 247, 'P(−3) = (−3/5, 4/5)', PINK, 13),
            text(24, 267, 'P(½) = (4/5, −3/5)', GOLD, 13),
            text(24, 287, 'P(2) = (4/5, 3/5)', PURPLE, 13),
            text(516, 287, L('outside goes up, inside goes down', 'споља иде горе, изнутра доле'), WHITE, 12, 'end')]
    return out


checks()
for lang in ('en', 'sr'):
    write('holomorphic_square_grid', lang, square_grid(lang))
    write('stereographic_section', lang, section(lang))
print('ok')
