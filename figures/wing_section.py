#!/usr/bin/env python3
"""Figures of lesson `wing_section_circulation_lift` (the wing section).

  wing_flow     the streamlines past the Joukowski section of the introductory course at 8 degrees, without
                circulation (the flow turns round the sharp edge) and with Kutta's circulation
  wing_balance  the balance of an aeroplane: the lifts of wing and tail, the neutral point and the centre of gravity

The streamlines are integrated in the plane of the circle and carried over by z = ζ + 1/ζ.
The script also checks every number of the page.

Usage: python3 figures/wing_section.py <out_dir>
"""
import cmath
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
W, H = 540, 320
LABELS = []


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
    LABELS.append((x, y, s, size, anchor))
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def poly(pts, fill, stroke, width, fop=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts) + ' Z'
    o = f' fill-opacity="{fop}"' if fop else ''
    return f'  <path d="{d}" fill="{fill}"{o} stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"/>'


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(b))


def check_labels(name):
    for x, y, s, size, anchor in LABELS:
        plain = re.sub(r'[\^_]\{([^}]*)\}', r'\1', s)
        w = 0.6 * size * len(plain)
        x0 = x - (w if anchor == 'end' else w / 2 if anchor == 'middle' else 0)
        assert 2 <= x0 and x0 + w <= W - 2 and size <= y <= H - 3, (name, s, x0, x0 + w, y)
    LABELS.clear()


def path(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
    return f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round"{extra}/>'


def arrow(p, q, color, width):
    ang = math.atan2(q[1] - p[1], q[0] - p[0])
    a1 = (q[0] - 7 * math.cos(ang - 0.45), q[1] - 7 * math.sin(ang - 0.45))
    a2 = (q[0] - 7 * math.cos(ang + 0.45), q[1] - 7 * math.sin(ang + 0.45))
    return [line(p, q, color, width), line(q, a1, color, width), line(q, a2, color, width)]


C0 = complex(-0.1, 0.1)          # the centre of the circle (the wing of the introductory course)
R0 = abs(1 - C0)                 # its radius: the circle passes through 1
BETA = math.atan2(0.1, 1.1)      # 1 - c = R e^{-i beta}
RHO_AIR = 1.225


def velocity(zeta, alpha, gamma, U=1.0):
    """The complex velocity W(ζ) of the flow past the circle: stream at the angle alpha, circulation gamma."""
    d = zeta - C0
    return U * (cmath.exp(-1j * alpha) - R0 ** 2 * cmath.exp(1j * alpha) / d ** 2) + gamma / (2j * math.pi * d)


def kutta(alpha, U=1.0):
    return -4 * math.pi * U * R0 * math.sin(alpha + BETA)


def jouk(zeta):
    return zeta + 1 / zeta


def chord():
    xs = [jouk(C0 + R0 * cmath.exp(1j * 2 * math.pi * k / 200000)).real for k in range(200000)]
    return max(xs) - min(xs)


def streamline(start, alpha, gamma, h=0.01, nmax=2600):
    e = cmath.exp(1j * alpha)
    pts, z = [start], start
    for _ in range(nmax):
        def f(q):
            w = velocity(q, alpha, gamma)
            a = abs(w)
            return w.conjugate() / a if a > 1e-9 else 0
        k1 = f(z)
        k2 = f(z + h / 2 * k1)
        k3 = f(z + h / 2 * k2)
        k4 = f(z + h * k3)
        z = z + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        if abs(z - C0) < R0 * 1.0002:
            z = C0 + (z - C0) / abs(z - C0) * R0 * 1.0002
        pts.append(z)
        if ((z - C0) / e).real > 6.5:
            break
    return pts


def checks():
    K = {}
    assert abs(R0 - 1.10454) < 5e-6 and abs(R0 ** 2 - 1.22) < 1e-12
    assert abs(math.degrees(BETA) - 5.1944) < 5e-5
    assert close(R0 * math.sin(BETA), 0.1) and close(R0 * math.cos(BETA), 1.1)
    c = chord()
    K['chord'] = c
    assert abs(c - 4.03360) < 5e-6
    # Kutta's circulation puts a stagnation point at the trailing edge ζ = 1
    for deg in (0, 5, 8):
        a = math.radians(deg)
        assert abs(velocity(1 + 0j, a, kutta(a))) < 1e-12
    assert close(kutta(0), -0.4 * math.pi)
    cl = lambda deg: 8 * math.pi * R0 * math.sin(math.radians(deg) + BETA) / c
    assert abs(cl(0) - 0.6231) < 5e-5 and abs(cl(5) - 1.2181) < 5e-5
    assert close(8 * math.pi * 0.1, 2.5133, 1e-4)
    assert abs(8 * math.pi * (1.1 * math.sin(math.radians(5)) + 0.1 * math.cos(math.radians(5))) - 4.9131) < 5e-4
    assert abs(4 * R0 / c - 1.0953) < 5e-5
    assert abs(cl(-math.degrees(BETA))) < 1e-12
    # the force from Blasius' formula, numerically, against rho U Gamma
    a = math.radians(5)
    g = kutta(a)
    n = 4000
    tot = 0
    for k in range(n):
        th = 2 * math.pi * (k + 0.5) / n
        zeta = C0 + 3 * cmath.exp(1j * th)
        tot += velocity(zeta, a, g) ** 2 * 3j * cmath.exp(1j * th) * 2 * math.pi / n
    F = 0.5j * tot                          # X - iY for rho = 1
    assert abs(F - 1j * g * cmath.exp(-1j * a)) < 1e-9
    lift = (F.conjugate() * cmath.exp(-1j * (a + math.pi / 2))).real
    drag = (F.conjugate() * cmath.exp(-1j * a)).real
    assert abs(drag) < 1e-9 and close(lift, -g, 1e-9)
    # the flat plate
    for deg, val in ((2, 0.21928), (5, 0.54762), (10, 1.09106)):
        assert abs(2 * math.pi * math.sin(math.radians(deg)) - val) < 5e-6
    assert abs(2 * math.pi * math.radians(5) - 0.5483) < 5e-5
    assert abs(2 * math.pi * math.pi / 180 - 0.1097) < 5e-5
    # quarter chord: moment / lift of the load (1 + cos θ) dθ at x = (c/2)(1 - cos θ)
    m = sum((1 - math.cos(t)) * (1 + math.cos(t)) for t in [math.pi * (k + 0.5) / 20000 for k in range(20000)]) / 2
    s = sum((1 + math.cos(t)) for t in [math.pi * (k + 0.5) / 20000 for k in range(20000)])
    assert abs(m / s - 0.25) < 1e-9
    # lift per metre of span
    U, cc, deg = 60.0, 1.5, 4
    Lp = 0.5 * RHO_AIR * U ** 2 * cc * 2 * math.pi * math.sin(math.radians(deg))
    assert abs(Lp - 1449.7) < 0.05 and abs(Lp / (RHO_AIR * U) - 19.72) < 0.005
    assert close(Lp / (RHO_AIR * U), math.pi * cc * U * math.sin(math.radians(deg)))
    assert abs(math.sin(math.radians(4)) - 0.069756) < 5e-7
    assert abs(0.5 * RHO_AIR * U ** 2 - 2205) < 1e-9
    assert abs(Lp / 9.80665 - 147.8) < 0.05
    # the spinning cylinder
    Rc, Uc, vs = 0.5, 10.0, 20.0
    G = 2 * math.pi * Rc * vs
    assert abs(G - 62.83) < 0.005 and close(G / (4 * math.pi * Uc * Rc), 1.0)
    assert abs(RHO_AIR * Uc * G - 769.7) < 0.05
    assert abs(math.degrees(math.asin(0.5)) - 30) < 1e-9
    # Karman-Trefftz
    assert close((2 - 1.9) * 180, 18)
    # balance
    xn = (80 * 2 + 9 * 6.5) / 89
    assert abs(xn - 2.455) < 5e-4 and abs((xn - 2.30) / 1.5 - 0.103) < 5e-4
    assert abs((xn - 2.55) / 1.5 + 0.063) < 5e-4
    K['xn'] = xn
    # exercises
    assert abs(2 * math.pi * math.sin(math.radians(3)) - 0.3288) < 5e-5
    assert abs(0.5 * RHO_AIR * 50 ** 2 * 2 * 2 * math.pi * math.sin(math.radians(3)) - 1007.1) < 0.1
    assert abs(RHO_AIR * 40 * 30 - 1470) < 1e-9
    assert abs(math.degrees(math.asin(30 / (4 * math.pi * 40 * 0.2))) - 17.4) < 0.05
    assert close((90 * 1.8 + 12 * 7.0) / 102, 2.4118, 1e-4)
    return K


def fig_flow(lang, K):
    L = {'en': dict(title='The same section at 8°, without and with circulation',
                    a='Γ = 0: the flow turns round the sharp edge', b="Kutta's Γ: the flow leaves the edge smoothly",
                    s='stagnation points'),
         'sr': dict(title='Исти пресек под 8°, без циркулације и са њом',
                    a='Γ = 0: струја обилази оштру ивицу', b='Кутино Γ: струја глатко напушта ивицу',
                    s='зауставне тачке')}[lang]
    out = [SVG_OPEN, text(270, 24, L['title'], WHITE, 14, 'middle', True)]
    alpha = math.radians(8)
    e = cmath.exp(1j * alpha)
    sc, xc = 70.0, 270.0
    foil = [jouk(C0 + R0 * cmath.exp(1j * 2 * math.pi * k / 400)) for k in range(401)]
    for row, gamma, label in ((0, 0.0, L['a']), (1, kutta(alpha), L['b'])):
        yc = 114 + row * 134
        top, bot = yc - 54, yc + 54

        def P(z):
            return (xc + sc * z.real, yc - sc * z.imag)

        for k in range(-14, 15):
            start = C0 - 6.5 * e + 1j * e * (k * 0.22 + 0.05)
            pts = [P(jouk(z)) for z in streamline(start, alpha, gamma)]
            seg = []
            for p in pts:
                if 12 <= p[0] <= 528 and top <= p[1] <= bot:
                    seg.append(p)
                else:
                    if len(seg) > 1:
                        out.append(path(seg[::3] + [seg[-1]], BLUE, 0.9, opacity=0.85))
                    seg = []
            if len(seg) > 1:
                out.append(path(seg[::3] + [seg[-1]], BLUE, 0.9, opacity=0.85))
        out.append(poly([P(z) for z in foil], '#1e293b', WHITE, 1.4))
        s0 = gamma / (4 * math.pi * R0)
        for th in (alpha + math.asin(s0), alpha + math.pi - math.asin(s0)):
            zs = C0 + R0 * cmath.exp(1j * th)
            assert abs(velocity(zs * (1 + 0j), alpha, gamma)) < 1e-9
            out.append(dot(P(jouk(zs)), 3.2, PINK))
        out.append(text(22, top - 6, label, GOLD if row else PINK, 11.5, bold=True))
    out.append(text(518, 54, L['s'], PINK, 10.5, 'end'))
    out.append('</svg>')
    write('wing_flow', lang, out)


def fig_balance(lang, K):
    L = {'en': dict(title='The balance of an aeroplane: G ahead of the neutral point N',
                    w='lift of the wing', t='lift of the tail', g='weight', n='N: where the growth of lift acts',
                    ship='the ship: G below the metacentre M', air='the aeroplane: G ahead of N',
                    note='A gust raises the angle: the extra lift at N, behind G, turns the nose down again.'),
         'sr': dict(title='Равнотежа авиона: G испред неутралне тачке N',
                    w='узгон крила', t='узгон репа', g='тежина', n='N: где делује прираштај узгона',
                    ship='брод: G испод метацентра M', air='авион: G испред N',
                    note='Удар ветра повећа угао: додатни узгон у N, иза G, поново спушта нос.')}[lang]
    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    x0, sc, yb = 60.0, 60.0, 170.0
    X = lambda x: x0 + sc * x
    xw, xt, xg, xn = 2.0, 6.5, 2.30, K['xn']
    # the body
    out.append(path([(X(0.2), yb), (X(7.2), yb)], WHITE, 5))
    out.append(path([(X(1.4), yb), (X(2.9), yb)], BLUE, 9))
    out.append(path([(X(6.2), yb), (X(7.0), yb)], BLUE, 7))
    out.extend(arrow((X(xw), yb - 6), (X(xw), yb - 86), BLUE, 2.2))
    out.extend(arrow((X(xt), yb - 6), (X(xt), yb - 34), BLUE, 2.2))
    out.extend(arrow((X(xg), yb + 6), (X(xg), yb + 70), GOLD, 2.2))
    out.extend(arrow((X(xn), yb - 6), (X(xn), yb - 58), PINK, 1.6))
    out.append(dot((X(xg), yb), 4, GOLD))
    out.append(dot((X(xn), yb), 4, PINK))
    out.append(text(X(xg) - 8, yb + 24, 'G', GOLD, 13, 'end', True))
    out.append(text(X(xn) + 8, yb + 20, 'N', PINK, 13, bold=True))
    out.append(text(X(xw) - 8, yb - 90, L['w'], BLUE, 11, 'end'))
    out.append(text(X(xt) + 8, yb - 40, L['t'], BLUE, 11, 'end'))
    out.append(text(X(xg) - 8, yb + 68, L['g'], GOLD, 11, 'end'))
    out.append(text(X(xn) + 10, yb - 56, L['n'], PINK, 11))
    out.append(text(516, yb + 44, L['air'], WHITE, 11.5, 'end', True))
    out.append(text(516, yb + 62, L['ship'], GREY, 11.5, 'end'))
    out.append(text(270, 304, L['note'], GREY, 10.8, 'middle'))
    out.append('</svg>')
    write('wing_balance', lang, out)


def write(name, lang, out):
    check_labels(f'{name}_{lang}')
    body = '\n'.join(out)
    assert '\n\n' not in body
    (OUT / f'{name}_{lang}.svg').write_text(body + '\n', encoding='utf-8')


def main():
    K = checks()
    for lang in ('en', 'sr'):
        fig_flow(lang, K)
        fig_balance(lang, K)
    print('wing_section: numbers checked, 4 figures written to', OUT)


if __name__ == '__main__':
    main()
