#!/usr/bin/env python3
"""Figures of lesson `bundles_connection` (bundles with a connection).

  latitude_holonomy  the angle by which a vector returns turned after one lap around the parallel
                        at the angle θ₀ from the pole of the unit sphere, 2π(1 − cos θ₀): the area of
                        the cap, with four marked parallels
  cylinder_mobius    the cylinder and the Möbius band as bundles of segments over a circle, each
                        with a section: a constant one, and one that must cross zero

The script also checks the numbers of the page: the Hopf map at (3/5, 4i/5) and its connection,
transport around a parallel and around a strip over a horocycle (integrated numerically from the
Christoffel symbols), the change of frame on the sphere, the flux through a rectangle in two gauges,
the small loop of rotations, the curvature of the three polar metrics, the flux quantum.

Usage: python3 figures/bundles.py <out_dir>
"""
import cmath
import math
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
W, H = 540, 320


def rich(s, size):
    parts = re.split(r'([\^_])\{([^}]*)\}', s)
    out = parts[0]
    for k in range(1, len(parts), 3):
        d = 0.42 * size if parts[k] == '^' else -0.28 * size
        out += f'<tspan dy="{-d:.1f}" font-size="{0.72 * size:.1f}">{parts[k + 1]}</tspan>'
        out += f'<tspan dy="{d:.1f}">{parts[k + 2]}</tspan>'
    return out


def text(x, y, s, color, size, anchor='start', bold=False):
    # every label must stay inside the viewBox: a generous estimate of the width of the string
    plain = re.sub(r'[\^_]\{([^}]*)\}', r'\1', s)
    width = (0.64 if bold else 0.6) * size * len(plain)
    left = {'start': x, 'middle': x - width / 2, 'end': x - width}[anchor]
    assert 4 <= left and left + width <= W - 4, ('label leaves the viewBox', s, left, left + width)
    assert size <= y <= H - 4, ('label leaves the viewBox', s, y)
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def polyline(points, color, width, opacity=None, dash=None):
    d = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in points)
    o = (f' stroke-opacity="{opacity}"' if opacity else '') + (f' stroke-dasharray="{dash}"' if dash else '')
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{o}/>')


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


def num(x, digits, lang):
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s


# ---------- small linear algebra ----------

def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def expm(A, terms=40):
    n = len(A)
    out = [[float(i == j) for j in range(n)] for i in range(n)]
    term = [row[:] for row in out]
    for k in range(1, terms):
        term = [[x / k for x in row] for row in mul(term, A)]
        out = [[out[i][j] + term[i][j] for j in range(n)] for i in range(n)]
    return out


def scale(c, A):
    return [[c * x for x in row] for row in A]


def rk4(f, v, t0, t1, steps):
    """integrate v' = f(t, v) for a vector v"""
    h = (t1 - t0) / steps
    t = t0
    for _ in range(steps):
        k1 = f(t, v)
        k2 = f(t + h / 2, [v[i] + h / 2 * k1[i] for i in range(len(v))])
        k3 = f(t + h / 2, [v[i] + h / 2 * k2[i] for i in range(len(v))])
        k4 = f(t + h, [v[i] + h * k3[i] for i in range(len(v))])
        v = [v[i] + h / 6 * (k1[i] + 2 * k2[i] + 2 * k3[i] + k4[i]) for i in range(len(v))]
        t += h
    return v


def hopf(z, w):
    return 2 * z * w.conjugate(), abs(z) ** 2 - abs(w) ** 2


def checks():
    # --- the Hopf map (§1.E)
    zeta, x3 = hopf(0.6 + 0j, 0.8j)
    assert close(zeta.real, 0) and close(zeta.imag, -0.96) and close(x3, -0.28)
    assert close(0.96 ** 2 + 0.28 ** 2, 1)
    for th in (0.3, 1.1, 2.5):
        u = cmath.exp(1j * th)
        a, b = hopf(u * 0.6, u * 0.8j)
        assert close(abs(a - zeta), 0) and close(b, x3)
    # the section (cos(θ/2), sin(θ/2) e^{-iφ}) lies over (sin θ e^{iφ}, cos θ)
    for th, ph in ((0.7, 0.4), (2.0, 3.3)):
        a, b = hopf(complex(math.cos(th / 2)), math.sin(th / 2) * cmath.exp(-1j * ph))
        assert close(abs(a - math.sin(th) * cmath.exp(1j * ph)), 0) and close(b, math.cos(th))
    # the transition function z/|z| = (ζ/|ζ|) (w/|w|)
    z, w = 0.6 * cmath.exp(0.9j), 0.8 * cmath.exp(-0.4j)
    zt, _ = hopf(z, w)
    assert close(abs(z / abs(z) - zt / abs(zt) * w / abs(w)), 0)
    # its connection α = Im(z̄ dz + w̄ dw) along the section over a parallel: -(1 - cos θ)/2 per radian
    th = math.acos(0.8)
    n = 20000
    total = 0.0
    for k in range(n):
        p0, p1 = 2 * math.pi * k / n, 2 * math.pi * (k + 1) / n
        w0, w1 = math.sin(th / 2) * cmath.exp(-1j * p0), math.sin(th / 2) * cmath.exp(-1j * p1)
        total += ((w0 + w1).conjugate() / 2 * (w1 - w0)).imag
    assert close(total, -math.pi * (1 - 0.8), 1e-6)
    print('Hopf: (0.6, 0.8i) ->', zeta, x3, '; integral of alpha around cos = 0.8:', round(total, 5),
          '= -pi/5 =', round(-math.pi / 5, 5))

    # --- the sphere: change of frame (§2.C) and curvature (§4.A)
    for th in (0.5, 1.2, 2.2):
        s, c = math.sin(th), math.cos(th)
        Ath = [[0, 0], [0, c / s]]
        Aph = [[0, -s * c], [c / s, 0]]
        g, gi, dg = [[1, 0], [0, s]], [[1, 0], [0, 1 / s]], [[0, 0], [0, c]]
        new_th = [[mul(mul(g, Ath), gi)[i][j] - mul(dg, gi)[i][j] for j in range(2)] for i in range(2)]
        new_ph = mul(mul(g, Aph), gi)
        assert all(close(new_th[i][j], 0) for i in range(2) for j in range(2))
        assert close(new_ph[0][1], -c) and close(new_ph[1][0], c) and close(new_ph[0][0], 0)
        dAph = [[0, -(c * c - s * s)], [-1 / s ** 2, 0]]
        comm = [[mul(Ath, Aph)[i][j] - mul(Aph, Ath)[i][j] for j in range(2)] for i in range(2)]
        Fm = [[dAph[i][j] + comm[i][j] for j in range(2)] for i in range(2)]
        assert close(Fm[0][1], s * s) and close(Fm[1][0], -1) and close(Fm[0][0], 0) and close(Fm[1][1], 0)
        Fo = mul(mul(g, Fm), gi)
        assert close(Fo[0][1], s) and close(Fo[1][0], -s)

    # --- transport around a parallel, from the Christoffel symbols (§3.B)
    def lap(th):
        s, c = math.sin(th), math.cos(th)
        f = lambda t, v: [s * c * v[1], -(c / s) * v[0]]   # V' = -A_φ V in the coordinate basis
        v = rk4(f, [0.0, 1 / s], 0, 2 * math.pi, 4000)      # the unit vector due east
        return v[0], v[1] * s                                # back in the orthonormal frame
    for th in (math.acos(0.8), math.pi / 3, math.pi / 2, 2.0):
        a, b = lap(th)
        om = 2 * math.pi * (1 - math.cos(th))
        # the matrix of Bundles.latitude_holonomy applied to (0, 1): (-sin Ω, cos Ω)
        assert close(a, -math.sin(om), 1e-8) and close(b, math.cos(om), 1e-8)
        E = expm(scale(2 * math.pi * math.cos(th), [[0, 1], [-1, 0]]))
        assert close(E[0][1], a, 1e-8) and close(E[1][1], b, 1e-8)
    om = 2 * math.pi * 0.2
    assert close(2 * math.pi * 0.8, 5.027, 5e-4) and close(om, 1.257, 5e-4) and close(math.degrees(om), 72)
    assert close(math.degrees(math.acos(0.8)), 36.87, 5e-3)
    a, b = lap(math.pi / 3)
    assert close(a, 0, 1e-8) and close(b, -1, 1e-8)        # at 60° the vector returns reversed
    print('parallel cos = 0.8: against the frame', round(2 * math.pi * 0.8, 4), ' holonomy', round(om, 4))

    # --- the strip over the horocycle y = 1 (§4.D): 0 ≤ x ≤ L, 1 ≤ y ≤ Y, counter-clockwise
    L, Y = 2.0, 2.0
    def side(v, x0, y0, x1, y1):
        dx, dy = x1 - x0, y1 - y0
        def f(t, v):
            y = y0 + t * dy
            # Γ^x_{xy} = -1/y, Γ^y_{xx} = 1/y, Γ^y_{yy} = -1/y
            return [-(-1 / y) * (dx * v[1] + dy * v[0]), -((1 / y) * dx * v[0] + (-1 / y) * dy * v[1])]
        return rk4(f, v, 0, 1, 4000)
    v = [1.0, 0.0]
    for seg in ((0, 1, L, 1), (L, 1, L, Y), (L, Y, 0, Y), (0, Y, 0, 1)):
        v = side(v, *seg)
    area = L * (1 - 1 / Y)
    assert close(area, 1.0)
    assert close(v[0], math.cos(-area), 1e-8) and close(v[1], math.sin(-area), 1e-8)
    assert close(math.degrees(1.0), 57.3, 0.01)
    print('strip over the horocycle: area', area, ' vector returns as', [round(t, 6) for t in v])
    # along the horocycle alone the rate is 1
    v = side([1.0, 0.0], 0, 1, 1.0, 1)
    assert close(v[0], math.cos(1), 1e-9) and close(v[1], -math.sin(1), 1e-9)

    # --- flux through a rectangle in two gauges (§4.B)
    B, a, b = 2.0, 3.0, 0.5
    def loop(P, Q, n=2000):
        tot = 0.0
        for k in range(n):
            t = (k + 0.5) / n
            tot += P(a * t, 0) * a / n + Q(a, b * t) * b / n - P(a * t, b) * a / n - Q(0, b * t) * b / n
        return tot
    sym = loop(lambda x, y: -B / 2 * y, lambda x, y: B / 2 * x)
    lan = loop(lambda x, y: -B * y, lambda x, y: 0.0)
    assert close(sym, 3.0, 1e-9) and close(lan, 3.0, 1e-9) and close(B * a * b, 3.0)
    ph = cmath.exp(3j)
    assert close(ph.real, -0.990, 5e-4) and close(ph.imag, 0.141, 5e-4)
    print('rectangle: symmetric', sym, ' Landau', lan, ' phase', ph)

    # --- a small loop of rotations (§4.C): A_x = L_x, A_y = L_y, F_xy = L_z
    Lx = [[0, 0, 0], [0, 0, -1], [0, 1, 0]]
    Ly = [[0, 0, 1], [0, 0, 0], [-1, 0, 0]]
    Lz = [[0, -1, 0], [1, 0, 0], [0, 0, 0]]
    comm = [[mul(Lx, Ly)[i][j] - mul(Ly, Lx)[i][j] for j in range(3)] for i in range(3)]
    assert comm == Lz
    for eps in (0.1, 0.05):
        # steps x, y, -x, -y; each step is e^{-εA}, the latest on the left
        P = mul(mul(expm(scale(eps, Ly)), expm(scale(eps, Lx))), mul(expm(scale(-eps, Ly)), expm(scale(-eps, Lx))))
        err = max(abs(P[i][j] - (float(i == j) - eps ** 2 * Lz[i][j])) for i in range(3) for j in range(3))
        assert err < 1.2 * eps ** 3, err
        print('small loop eps =', eps, ': P[0][1] =', round(P[0][1], 6), ' eps^2 =', eps ** 2, ' error', round(err, 6))
    P = mul(mul(expm(scale(0.1, Ly)), expm(scale(0.1, Lx))), mul(expm(scale(-0.1, Ly)), expm(scale(-0.1, Lx))))
    assert close(P[0][1], 0.01, 1e-3) and close(P[1][0], -0.01, 1e-3)
    assert close(math.degrees(0.01), 0.57, 5e-3)

    # --- K = -f''/f for the three polar metrics (§2.B)
    h = 1e-4
    for f, K in ((math.sin, 1), (lambda r: r, 0), (math.sinh, -1)):
        r = 0.8
        f2 = (f(r + h) - 2 * f(r) + f(r - h)) / h ** 2
        assert close(-f2 / f(r), K, 1e-6)

    # --- a section of the Möbius band changes sign (§1.C)
    sec = lambda phi: 0.7 * math.cos(phi / 2)
    assert close(sec(2 * math.pi), -sec(0)) and close(sec(math.pi), 0)

    # --- the flux quantum (§5)
    hP, e = 6.62607015e-34, 1.602176634e-19
    assert close(hP / e, 4.136e-15, 1e-18) and close(hP / e / 2, 2.068e-15, 1e-18)
    print('h/e =', hP / e, 'Wb')
    print('all checks passed')


def fig_holonomy(lang):
    T = {'en': 'One lap around a parallel of the sphere', 'sr': 'Један круг по паралели сфере'}[lang]
    XL = {'en': 'angle θ_{0} from the pole', 'sr': 'угао θ_{0} од пола'}[lang]
    YL = {'en': 'turn = area of the cap', 'sr': 'заокрет = површина капе'}[lang]
    notes = {
        'en': ('returns reversed', 'equator: returns unchanged', 'the whole sphere'),
        'sr': ('враћа се обрнут', 'екватор: враћа се исти', 'цела сфера'),
    }[lang]
    X0, X1, Y0, Y1 = 70, 500, 268, 62
    sx = lambda deg: X0 + (X1 - X0) * deg / 180
    sy = lambda om: Y0 + (Y1 - Y0) * om / (4 * math.pi)
    omega = lambda deg: 2 * math.pi * (1 - math.cos(math.radians(deg)))
    b = [text(270, 32, T, WHITE, 15, 'middle', True)]
    b.append(line((X0, Y0), (X1, Y0), GREY, 1.2))
    b.append(line((X0, Y0), (X0, Y1 - 8), GREY, 1.2))
    for om, lab in ((math.pi, 'π'), (2 * math.pi, '2π'), (3 * math.pi, '3π'), (4 * math.pi, '4π')):
        b.append(line((X0, sy(om)), (X1, sy(om)), GREY, 0.5, '2 5', 0.5))
        b.append(text(X0 - 8, sy(om) + 4, lab, GREY, 11, 'end'))
    for deg in (0, 30, 60, 90, 120, 150, 180):
        b.append(line((sx(deg), Y0), (sx(deg), Y0 + 4), GREY, 1))
        b.append(text(sx(deg), Y0 + 18, f'{deg}°', GREY, 11, 'middle'))
    b.append(text(285, 308, XL, GREY, 12, 'middle'))
    b.append(text(X0 + 8, Y1 - 6, YL, GREY, 12))
    pts = [(sx(d / 2), sy(omega(d / 2))) for d in range(361)]
    b.append(polyline(pts, GOLD, 2.4))
    b.append(text(X0 + 24, 112, '2π(1 − cos θ_{0})', GOLD, 13, 'start', True))
    d0 = math.degrees(math.acos(0.8))
    assert close(omega(d0), 0.4 * math.pi) and close(omega(60), math.pi) and close(omega(90), 2 * math.pi)
    assert close(omega(180), 4 * math.pi)
    marks = ((d0, BLUE, f'{num(d0, 1, lang)}°: 72°', 10, 14, 'start'),
             (60, PINK, f'60°: π, {notes[0]}', 10, 6, 'start'),
             (90, WHITE, f'90°: 2π, {notes[1]}', -16, -16, 'end'),
             (180, PURPLE, f'4π, {notes[2]}', -8, 84, 'end'))
    for deg, col, lab, dx, dy, anchor in marks:
        p = (sx(deg), sy(omega(deg)))
        b.append(line((p[0], Y0), p, col, 0.8, '3 4', 0.7))
        b.append(dot(p, 4, col))
        b.append(text(p[0] + dx, p[1] + dy, lab, col, 11.5, anchor, True))
    return b


def fig_bands(lang):
    T = {'en': 'Two bundles of segments over a circle', 'sr': 'Два раслојења дужи над кругом'}[lang]
    names = {'en': ('cylinder', 'Möbius band'), 'sr': ('цилиндар', 'Мебијусова трака')}[lang]
    trans = {'en': ('transitions +1, +1', 'transitions +1, −1'), 'sr': ('прелази +1, +1', 'прелази +1, −1')}[lang]
    secs = {'en': ('a section without zeros', 'every section has a zero'),
            'sr': ('пресек без нула', 'сваки пресек има нулу')}[lang]
    base = {'en': 'base', 'sr': 'база'}[lang]
    fibre = {'en': 'fibre', 'sr': 'влакно'}[lang]
    R, HH, tilt = 88.0, 30.0, math.radians(62)   # tilt of the axis of the circle from the line of sight
    cy = 150.0

    def proj(cx, x, y, z):
        return (cx + x, cy - (y * math.cos(tilt) + z * math.sin(tilt)))

    def cyl(phi, t):
        return (R * math.cos(phi), R * math.sin(phi), t)

    def mob(phi, t):
        r = R + t * math.cos(phi / 2)
        return (r * math.cos(phi), r * math.sin(phi), t * math.sin(phi / 2))

    b = [text(270, 32, T, WHITE, 15, 'middle', True)]
    n = 48
    for k, (cx, surf, sec, col) in enumerate(((140.0, cyl, lambda phi: 0.55 * HH, BLUE),
                                              (398.0, mob, lambda phi: 0.7 * HH * math.cos(phi / 2), PINK))):
        # the gluing: the fibre over 2π is the fibre over 0, with the sign of the transition
        sign = 1 if k == 0 else -1
        for t in (-HH, 0.3 * HH, HH):
            p, q = surf(0.0, t), surf(2 * math.pi, sign * t)
            assert all(close(p[i], q[i], 1e-9) for i in range(3))
        assert close(sec(2 * math.pi), sign * sec(0.0))
        for j in range(n):
            phi = 2 * math.pi * j / n
            b.append(line(proj(cx, *surf(phi, -HH)), proj(cx, *surf(phi, HH)), GREY, 0.8, None, 0.55))
        for t in (-HH, HH):
            b.append(polyline([proj(cx, *surf(2 * math.pi * j / 180, t)) for j in range(181)], GREY, 1.1, 0.8))
        b.append(polyline([proj(cx, *surf(2 * math.pi * j / 180, 0.0)) for j in range(181)], GOLD, 1.8))
        b.append(polyline([proj(cx, *surf(2 * math.pi * j / 180, sec(2 * math.pi * j / 180))) for j in range(181)],
                          col, 2.4))
        # one fibre, marked
        phi0 = math.radians(300)
        b.append(line(proj(cx, *surf(phi0, -HH)), proj(cx, *surf(phi0, HH)), WHITE, 2))
        if k == 1:
            zero = proj(cx, *surf(math.pi, 0.0))
            assert close(sec(math.pi), 0)
            b.append(dot(zero, 4.5, WHITE))
        b.append(text(cx, 238, names[k], col, 14, 'middle', True))
        b.append(text(cx, 258, trans[k], GREY, 12, 'middle'))
        b.append(text(cx, 278, secs[k], col, 12, 'middle'))
    p = proj(140.0, *cyl(math.radians(300), -HH))
    b.append(text(p[0] + 6, p[1] + 14, fibre, WHITE, 11))
    p = proj(140.0, *cyl(math.radians(200), 0.0))
    b.append(text(p[0] - 8, p[1] + 16, base, GOLD, 11, 'end'))
    b.append(text(270, 304, {'en': 'gold: the base circle · white: one fibre · colour: a section',
                             'sr': 'златно: круг базе · бело: једно влакно · у боји: пресек'}[lang], GREY, 11, 'middle'))
    return b


def main():
    checks()
    for lang in ('en', 'sr'):
        write('latitude_holonomy', lang, fig_holonomy(lang))
        write('cylinder_mobius', lang, fig_bands(lang))


if __name__ == '__main__':
    main()
