"""Lesson `ehg_epicycles_epispheres`: epicycles as curves of constant curvature (EN and SR).

Figure 1 (epicycles_*.svg): the four curves through one point P with one tangent and the
geodesic curvatures 0, 3/5, 1, 5/3 (a line, an equidistant of height ln 2, a horocycle, a circle
of radius ln 2).
  Left: the half-plane model, P = (0, 1). The curves are the Euclidean circles with the centre
        (0, h) and the radius rho = 1 - h, and kappa = h / rho.
  Right: the hyperboloid x0^2 - x1^2 - x2^2 = 1 seen along the x1 axis, P = (1, 0, 0). The curves
        are the sections by the planes x2 = -kappa (x0 - 1), seen edge-on; kappa = 1 is the plane
        parallel to the light cone.

Figure 2 (curvature_*.svg): kappa = coth r and tanh d against the distance, with the common
limit 1, and Gauss's equation K = kappa^2 - 1 for the epispheres: 1/sinh^2 r and -1/cosh^2 d,
with the common limit 0.

Usage: python3 figures/epicycles.py <out_dir>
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
LN2 = math.log(2.0)
# the four curves: (kappa, colour); kappa = h / rho with h + rho = 1
CURVES = ((0.0, WHITE), (3 / 5, PURPLE), (1.0, BLUE), (5 / 3, PINK))


def hdist(p, q):
    """Hyperbolic distance in the upper half-plane."""
    (x1, y1), (x2, y2) = p, q
    return math.acosh(1.0 + ((x1 - x2) ** 2 + (y1 - y2) ** 2) / (2.0 * y1 * y2))


def centre(kappa):
    """Euclidean centre height h and radius rho of the curve through (0, 1) with curvature kappa."""
    h = kappa / (1.0 + kappa)
    return h, 1.0 - h


def curvature_at_top(h, rho):
    """Geodesic curvature at the top of the Euclidean circle with the centre (0, h), radius rho,
    computed from the conformal factor: kappa_g = y (kappa_0 + (d/dn) ln y) with the unit normal
    pointing down (towards the centre) and y = h + rho at the top."""
    y = h + rho
    return y * (1.0 / rho) - 1.0


def checks():
    for kappa, _ in CURVES:
        h, rho = centre(kappa)
        assert abs(h + rho - 1.0) < 1e-12 and abs(h / rho - kappa) < 1e-12
        assert abs(curvature_at_top(h, rho) - kappa) < 1e-12
    # the circle: Euclidean centre 5/8, radius 3/8 = hyperbolic circle of radius ln 2 about (0, 1/2)
    h, rho = centre(5 / 3)
    assert abs(h - 5 / 8) < 1e-12 and abs(rho - 3 / 8) < 1e-12
    for k in range(12):
        t = 2 * math.pi * k / 12
        assert abs(hdist((0.0, 0.5), (rho * math.cos(t), h + rho * math.sin(t))) - LN2) < 1e-9
    assert abs(1 / math.tanh(LN2) - 5 / 3) < 1e-12 and abs(math.tanh(LN2) - 3 / 5) < 1e-12
    # the equidistant: centre 3/8, radius 5/8; its base is the semicircle of radius 1/2, at the distance ln 2
    h, rho = centre(3 / 5)
    assert abs(h - 3 / 8) < 1e-12 and abs(rho - 5 / 8) < 1e-12
    assert abs(math.sqrt(rho ** 2 - h ** 2) - 0.5) < 1e-12
    for t in (0.2, 0.9, 1.6, 2.4):
        q = (rho * math.cos(t), h + rho * math.sin(t))
        # distance from q to the geodesic x^2 + y^2 = 1/4: sinh d = (x^2 + y^2 - 1/4) / (2 * (1/2) * y)
        d = math.asinh((q[0] ** 2 + q[1] ** 2 - 0.25) / q[1])
        assert abs(d - LN2) < 1e-9
    # the horocycle: centre 1/2, radius 1/2, tangent to the boundary
    assert centre(1.0) == (0.5, 0.5)
    # hyperboloid: the plane x2 = -kappa (x0 - 1) meets the profile again at x0 = (k^2 + 1)/(k^2 - 1) = cosh(2 r)
    k = 5 / 3
    x0 = (k * k + 1) / (k * k - 1)
    assert abs(x0 - math.cosh(2 * LN2)) < 1e-12 and abs(x0 ** 2 - (k * (x0 - 1)) ** 2 - 1) < 1e-12
    # Gauss numbers
    assert abs(1 / math.sinh(LN2) ** 2 - 16 / 9) < 1e-12 and abs(1 / math.cosh(LN2) ** 2 - 16 / 25) < 1e-12


def poly(pts, color, width, dash=None, opacity=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' opacity="{opacity}"' if opacity else ''
    return (f'  <polyline points="{" ".join(f"{x:.1f},{y:.1f}" for x, y in pts)}" fill="none" '
            f'stroke="{color}" stroke-width="{width}"{d}{o}/>')


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{s}</text>'


L1 = {
    'en': dict(title='FOUR CURVES THROUGH P WITH ONE TANGENT · κ = 0, 3/5, 1, 5/3',
               t1='Half-plane: κ = h/ρ', t2='Hyperboloid from the side: tilt κ',
               cone='light cone', y0='y = 0',
               g0='line · h/ρ = 0/1', g1='equidistant, d = ln 2 · (3/8)/(5/8) = 3/5',
               g2='horocycle · (1/2)/(1/2) = 1', g3='circle, r = ln 2 · (5/8)/(3/8) = 5/3'),
    'sr': dict(title='ЧЕТИРИ КРИВЕ КРОЗ P СА ЈЕДНОМ ТАНГЕНТОМ · κ = 0, 3/5, 1, 5/3',
               t1='Полураван: κ = h/ρ', t2='Хиперболоид са стране: нагиб κ',
               cone='светлосни конус', y0='y = 0',
               g0='права · h/ρ = 0/1', g1='еквидистанта, d = ln 2 · (3/8)/(5/8) = 3/5',
               g2='орицикл · (1/2)/(1/2) = 1', g3='круг, r = ln 2 · (5/8)/(3/8) = 5/3'),
}


def fig1(lang):
    T = L1[lang]
    s = [SVG_OPEN, text(20, 27, T['title'], GREY, 11, bold=True)]
    s.append('  <line x1="278" y1="40" x2="278" y2="262" stroke="rgba(148,163,184,0.20)" stroke-width="1.1"/>')
    # ---- left: the half-plane ----
    cx, B, S, W = 141.0, 250.0, 150.0, 0.84
    P = lambda x, y: (cx + S * x, B - S * y)
    s.append(text(cx, 50, T['t1'], GOLD, 10.5, 'middle', True))
    s.append(f'  <line x1="{cx - S * W:.1f}" y1="{B:.1f}" x2="{cx + S * W:.1f}" y2="{B:.1f}" stroke="{GREY}" '
             f'stroke-width="1.4" stroke-dasharray="3 3"/>')
    s.append(text(cx - S * W, B + 11, T['y0'], GREY, 8.5))
    # the common normal x = 0 (a line of all four pencils) and the common tangent at P
    s.append(poly([P(0, 0), P(0, 1)], GREY, 1.0, '2 3'))
    s.append(poly([P(-0.42, 1), P(0.42, 1)], GREY, 1.0, '2 3'))
    # the base of the equidistant: the semicircle of radius 1/2
    s.append(poly([P(0.5 * math.cos(math.pi * k / 120), 0.5 * math.sin(math.pi * k / 120)) for k in range(121)],
                  PURPLE, 1.0, '4 3', '0.75'))
    for kappa, col in CURVES:
        h, rho = centre(kappa)
        pts = []
        for k in range(721):
            t = 2 * math.pi * k / 720
            x, y = rho * math.cos(t), h + rho * math.sin(t)
            if y >= 0.0 and abs(x) <= W:
                pts.append(P(x, y))
            elif pts:
                s.append(poly(pts, col, 2.2))
                pts = []
        if pts:
            s.append(poly(pts, col, 2.2))
        X, Y = P(0, h)
        s.append(f'  <circle cx="{X:.1f}" cy="{Y:.1f}" r="2.6" fill="{col}"/>')
    for h, lab in ((5 / 8, 'h = 5/8'), (1 / 2, '1/2'), (3 / 8, '3/8')):
        X, Y = P(0, h)
        s.append(text(X + 6, Y + 3, lab, GREY, 8.5))
    X, Y = P(0, 1)
    s.append(f'  <circle cx="{X:.1f}" cy="{Y:.1f}" r="3.6" fill="{WHITE}"/>')
    s.append(text(X + 7, Y - 6, 'P', WHITE, 10.5, bold=True))
    # ---- right: the hyperboloid from the side ----
    X0, Y0, U, TOP = 436.0, 250.0, 62.0, 2.42
    Q = lambda x2, x0: (X0 + U * x2, Y0 - U * x0)
    s.append(text(410, 50, T['t2'], GOLD, 10.5, 'middle', True))
    s.append(poly([Q(-2.02, 0), Q(1.5, 0)], GREY, 1.0))
    s.append(poly([Q(0, 0), Q(0, 1)], GREY, 1.0, '2 3'))
    s.append(poly([Q(0, 0), Q(-2.02, 2.02)], GREY, 1.1, '5 4'))
    s.append(poly([Q(0, 0), Q(1.5, 1.5)], GREY, 1.1, '5 4'))
    s.append(text(Q(1.5, 0)[0], Q(1.5, 0)[1] - 6, 'x₂', GREY, 9, 'end'))
    s.append(text(Q(0, 0.45)[0] + 6, Q(0, 0.45)[1], 'x₀', GREY, 9))
    s.append(text(Q(-2.02, 0)[0] + 2, Y0 - 12, T['cone'], GREY, 8.5))
    s.append(poly([Q(-2.02 + 3.52 * k / 200, math.sqrt(1 + (-2.02 + 3.52 * k / 200) ** 2)) for k in range(201)],
                  GOLD, 2.0))
    ends = {}
    for kappa, col in CURVES:
        if kappa > 1.0:
            t = 2.0 / (kappa * kappa - 1.0)          # back on the hyperboloid
        else:
            t = TOP - 1.0
        ends[kappa] = Q(-kappa * t, 1.0 + t)
        s.append(poly([Q(0, 1), ends[kappa]], col, 2.2))
    X, Y = ends[5 / 3]
    s.append(f'  <circle cx="{X:.1f}" cy="{Y:.1f}" r="2.8" fill="{PINK}"/>')
    for kappa, lab in ((0.0, 'κ = 0'), (3 / 5, '3/5'), (1.0, '1')):
        X, Y = ends[kappa]
        s.append(text(X, Y - 5, lab, dict(CURVES_BY)[kappa], 9, 'middle', True))
    X, Y = Q(-1.42, 1.0 + 1.42 * 0.6)
    s.append(text(X, Y - 7, '5/3', PINK, 9, 'middle', True))
    X, Y = Q(0, 1)
    s.append(f'  <circle cx="{X:.1f}" cy="{Y:.1f}" r="3.6" fill="{WHITE}"/>')
    s.append(text(X + 7, Y + 12, 'P', WHITE, 10.5, bold=True))
    # ---- legend ----
    for (x, y, key, col) in ((20, 282, 'g0', WHITE), (270, 282, 'g1', PURPLE), (20, 301, 'g2', BLUE), (270, 301, 'g3', PINK)):
        s.append(f'  <line x1="{x}" y1="{y - 3.5}" x2="{x + 16}" y2="{y - 3.5}" stroke="{col}" stroke-width="2.4"/>')
        s.append(text(x + 22, y, T[key], col, 9.5))
    s.append('</svg>')
    (OUT / f'epicycles_{lang}.svg').write_text('\n'.join(s) + '\n', encoding='utf-8')


CURVES_BY = [(k, c) for k, c in CURVES]

L2 = {
    'en': dict(title='THE HOROCYCLE AND THE HOROSPHERE ARE COMMON LIMITS · K = κ² − 1',
               t1='Epicycle: curvature κ', t2='Episphere: curvature K',
               a='κ = coth r', b='κ = tanh d', c='κ = 1', A='K = 1/sinh² r', Bm='K = −1/cosh² d', C='K = 0',
               ax='r, d'),
    'sr': dict(title='ОРИЦИКЛ И ОРИСФЕРА СУ ЗАЈЕДНИЧКЕ ГРАНИЦЕ · K = κ² − 1',
               t1='Епицикл: кривина κ', t2='Еписфера: кривина K',
               a='κ = coth r', b='κ = tanh d', c='κ = 1', A='K = 1/sinh² r', Bm='K = −1/cosh² d', C='K = 0',
               ax='r, d'),
}


def fig2(lang):
    T = L2[lang]
    s = [SVG_OPEN, text(20, 27, T['title'], GREY, 11, bold=True)]
    s.append('  <line x1="270" y1="40" x2="270" y2="304" stroke="rgba(148,163,184,0.20)" stroke-width="1.1"/>')
    TMAX = 3.0

    def panel(x0, title, lo, hi, curves, level, marks, labels):
        w, top, bot = 205.0, 70.0, 276.0
        PX = lambda t: x0 + w * t / TMAX
        PY = lambda v: bot - (bot - top) * (v - lo) / (hi - lo)
        s.append(text(x0 + w / 2, 52, title, GOLD, 10.5, 'middle', True))
        s.append(poly([(x0, top - 6), (x0, bot), (x0 + w + 6, bot)], GREY, 1.0))
        if lo < 0:
            s.append(poly([(x0, PY(0)), (x0 + w + 6, PY(0))], GREY, 0.8, '2 3'))
        for t in (1, 2, 3):
            s.append(poly([(PX(t), bot), (PX(t), bot + 4)], GREY, 1.0))
            s.append(text(PX(t), bot + 15, str(t), GREY, 8.5, 'middle'))
        s.append(text(PX(2.5), bot + 15, T['ax'], GREY, 8.5, 'middle'))
        for v in range(math.ceil(lo), math.floor(hi) + 1):
            s.append(poly([(x0 - 4, PY(v)), (x0, PY(v))], GREY, 1.0))
            s.append(text(x0 - 7, PY(v) + 3, str(v).replace('-', '−'), GREY, 8.5, 'end'))
        s.append(poly([(x0, PY(level)), (x0 + w, PY(level))], BLUE, 1.6, '5 4'))
        for f, col in curves:
            pts = [(PX(TMAX * k / 600), PY(f(TMAX * k / 600))) for k in range(1, 601) if lo <= f(TMAX * k / 600) <= hi]
            s.append(poly(pts, col, 2.2))
        s.append(poly([(PX(LN2), bot), (PX(LN2), PY(marks[0][0]))], GREY, 0.9, '2 3'))
        s.append(text(PX(LN2), bot + 15, 'ln 2', GREY, 8.5, 'middle'))
        for v, lab, col, dy in marks:
            s.append(f'  <circle cx="{PX(LN2):.1f}" cy="{PY(v):.1f}" r="3.2" fill="{col}"/>')
            s.append(text(PX(LN2) + 7, PY(v) + dy, lab, col, 9, bold=True))
        for t, v, lab, col in labels:
            s.append(text(PX(t), PY(v), lab, col, 9.5, bold=True))

    panel(40.0, T['t1'], 0.0, 3.0,
          ((lambda t: 1 / math.tanh(t), PINK), (math.tanh, PURPLE)), 1.0,
          ((5 / 3, '5/3', PINK, -4), (3 / 5, '3/5', PURPLE, 13)),
          ((1.15, 2.35, T['a'], PINK), (1.75, 0.55, T['b'], PURPLE), (2.3, 1.13, T['c'], BLUE)))
    panel(305.0, T['t2'], -1.0, 3.0,
          ((lambda t: 1 / math.sinh(t) ** 2, PINK), (lambda t: -1 / math.cosh(t) ** 2, PURPLE)), 0.0,
          ((16 / 9, '16/9', PINK, -4), (-16 / 25, '−16/25', PURPLE, 13)),
          ((1.0, 2.2, T['A'], PINK), (1.55, -0.6, T['Bm'], PURPLE), (2.3, 0.17, T['C'], BLUE)))
    s.append('</svg>')
    (OUT / f'curvature_{lang}.svg').write_text('\n'.join(s) + '\n', encoding='utf-8')


if __name__ == '__main__':
    checks()
    for lang in ('en', 'sr'):
        fig1(lang)
        fig2(lang)
    print('Generated epicycles_{en,sr}.svg and curvature_{en,sr}.svg in', OUT)
