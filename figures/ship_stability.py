#!/usr/bin/env python3
"""Figures of lesson `ship_stability_curves_large_angles` (stability at large angles).

  ship_curves     the section of the pontoon 10 m × 4.5 m at the draught 2.5 m with its F-curve (centres of
                  buoyancy), its M-curve (centres of curvature of the F-curve) and the waterline at 20°
  ship_arms       the curves h (righting arm), e (its integral) and m (its derivative) of the pontoon,
                  computed by clipping, with the wall-sided formula beside h
  beam_equilibria the angle at which a square beam floats, against its relative density

The hydrostatics of a polygonal section is computed by clipping the polygon with the plane of the water
at equal area. The script also checks every number of the page.

Usage: python3 figures/ship_stability.py <out_dir>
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


def area_centroid(pts):
    a = cx = cy = 0.0
    n = len(pts)
    for i in range(n):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % n]
        w = x0 * y1 - x1 * y0
        a += w
        cx += (x0 + x1) * w
        cy += (y0 + y1) * w
    a /= 2
    if abs(a) < 1e-15:
        return 0.0, (0.0, 0.0)
    return abs(a), (cx / (6 * a), cy / (6 * a))


def clip(pts, n, d):
    """The part of the polygon with p·n <= d, and the two ends of the cut."""
    out, cut = [], []
    m = len(pts)
    tol = 1e-12
    for i in range(m):
        p, q = pts[i], pts[(i + 1) % m]
        fp = p[0] * n[0] + p[1] * n[1] - d
        fq = q[0] * n[0] + q[1] * n[1] - d
        if fp <= tol:
            out.append(p)
        if abs(fp) <= tol:
            cut.append(p)
        if (fp < -tol and fq > tol) or (fq < -tol and fp > tol):
            t = fp / (fp - fq)
            x = (p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1]))
            out.append(x)
            cut.append(x)
    if len(cut) > 2:
        cut = list(max(((a, b) for a in cut for b in cut), key=lambda ab: math.dist(ab[0], ab[1])))
    return out, cut


def float_at(pts, phi, target):
    """Heel phi (radians, the side y > 0 goes down): returns F, C (middle of the waterline), its length."""
    n = (-math.sin(phi), math.cos(phi))
    ds = [p[0] * n[0] + p[1] * n[1] for p in pts]
    lo, hi = min(ds), max(ds)
    for _ in range(200):
        mid = (lo + hi) / 2
        a, _c = area_centroid(clip(pts, n, mid)[0])
        if a < target:
            lo = mid
        else:
            hi = mid
    d = (lo + hi) / 2
    poly, cut = clip(pts, n, d)
    a, f = area_centroid(poly)
    c = ((cut[0][0] + cut[1][0]) / 2, (cut[0][1] + cut[1][1]) / 2)
    w = math.hypot(cut[0][0] - cut[1][0], cut[0][1] - cut[1][1])
    return f, c, w, cut


def curves(pts, target, g, phi):
    f, c, w, cut = float_at(pts, phi, target)
    s, co = math.sin(phi), math.cos(phi)
    h = (f[0] - g[0]) * co + (f[1] - g[1]) * s
    rise = (f[0] - g[0]) * s - (f[1] - g[1]) * co
    r = w ** 3 / (12 * target)
    m = (f[0] - r * s, f[1] + r * co)
    return dict(F=f, C=c, w=w, h=h, rise=rise, r=r, M=m, m=r - rise, cut=cut)

BOX = [(-5.0, 0.0), (5.0, 0.0), (5.0, 4.5), (-5.0, 4.5)]
AREA, A0, GM0 = 25.0, 10 / 3, 19 / 12
G = (0.0, 3.0)
SQ = [(-0.5, 0.0), (0.5, 0.0), (0.5, 1.0), (-0.5, 1.0)]


def pont(deg, g=G):
    return curves(BOX, AREA, g, math.radians(deg))


def checks():
    r0 = pont(0)['rise']
    assert close(r0, 1.75) and close(pont(0)['r'], A0) and close(pont(0)['m'], GM0)
    # the wall-sided range: the parabola, its radius, the arm, the potential
    for deg in (5, 10, 15, 20, 21.8):
        p = math.radians(deg)
        t, c = math.tan(p), math.cos(p)
        q = pont(deg)
        assert close(q['F'][0], A0 * t, 1e-7) and close(q['F'][1], 1.25 + A0 / 2 * t * t, 1e-7)
        assert close(q['r'], A0 / c ** 3, 1e-7)                      # cos cubed, not squared
        assert close(q['h'], (GM0 + A0 / 2 * t * t) * math.sin(p), 1e-7)
        assert close(q['rise'] - r0, GM0 * (1 - c) + A0 / 2 * (1 - c) ** 2 / c, 1e-7)
        assert close(q['m'], GM0 * c + A0 * t * t / c + A0 / 2 * t * t * c, 1e-6)
        assert close(math.hypot(q['C'][0], q['C'][1] - 2.5), 0, 1e-7)   # the waterlines pass through one point
    assert close(math.degrees(math.atan(0.4)), 21.80, 1e-3)
    assert close(pont(15)['h'], 0.4408, 1e-3) and close(GM0 * math.sin(math.radians(15)), 0.4098, 1e-3)
    assert close(pont(21.8)['h'], 0.687, 1e-3) and close(1.85 * math.sin(math.atan(0.4)), pont(math.degrees(math.atan(0.4)))['h'], 1e-6)
    # h is the derivative of e, m the derivative of h, at every angle
    for deg in (12, 30, 47, 64):
        eps = 1e-5
        d = math.degrees(eps)
        assert close((pont(deg + d)['rise'] - pont(deg - d)['rise']) / (2 * eps), pont(deg)['h'], 1e-5)
        assert close((pont(deg + d)['h'] - pont(deg - d)['h']) / (2 * eps), pont(deg)['m'], 1e-4)
    # the whole curve of the arm
    grid = [x / 20 for x in range(1, 1800)]
    hs = [(pont(x)['h'], x) for x in grid]
    hmax, amax = max(hs)
    van = max(x for h, x in hs if h > 0)
    assert close(hmax, 0.900, 1e-3) and close(amax, 32.1, 3e-3) and close(van, 68.4, 2e-3), (hmax, amax, van)
    e30, e40 = pont(30)['rise'] - r0, pont(40)['rise'] - r0
    assert close(e30, 0.238, 2e-3) and close(e40, 0.392, 2e-3) and close(e40 - e30, 0.153, 3e-3)
    assert e30 > 0.055 and e40 > 0.09 and e40 - e30 > 0.03 and pont(30)['h'] > 0.20 and amax > 25
    assert close(pont(30)['h'], 0.892, 1e-3)
    # a sudden constant arm: the tangent from the origin to the e-curve
    kd, ad = max(((pont(x)['rise'] - r0) / math.radians(x), x) for x in grid if x > 1)
    assert close(kd, 0.592, 1e-3) and close(ad, 49.9, 5e-3) and close(kd / hmax, 0.658, 2e-3), (kd, ad)
    assert close(pont(ad)['h'], kd, 2e-3)                       # at the point of tangency the slope is the arm
    # a heeling arm of 0.25 m: slowly and at once
    ks = 0.25
    st = min((abs(pont(x)['h'] - ks), x) for x in grid if x < amax)[1]
    dy = min((abs(pont(x)['rise'] - r0 - ks * math.radians(x)), x) for x in grid if 2 < x < 40)[1]
    assert close(st, 8.85, 1e-2) and close(dy, 17.35, 5e-3), (st, dy)
    # circular frames: the greatest sudden arm over the greatest slow arm
    kc, ac = max(((1 - math.cos(x / 1000)) / (x / 1000), x / 1000) for x in range(1, 3142))
    assert close(kc, 0.7246, 1e-4) and close(ac, 2.331, 1e-3) and close(math.tan(ac / 2), ac, 2e-3)
    assert close(math.sin(ac), kc, 1e-4)
    # a negative metacentric height: the centre of gravity 4.8 m above the keel
    n = 4.8 - 1.25 - A0
    assert close(n, 13 / 60) and close(2 * n / A0, 0.13)
    loll = math.degrees(math.atan(math.sqrt(0.13)))
    assert close(loll, 19.83, 1e-3)
    assert abs(pont(loll, (0, 4.8))['h']) < 1e-9 and close(pont(loll, (0, 4.8))['m'], 0.4607, 1e-3)
    assert close(2 * n / math.cos(math.radians(loll)), 0.4607, 1e-3)
    # the square beam
    def beam_angle(s):
        g = (0.0, 0.5)
        vals = [(curves(SQ, s, g, math.radians(x / 10))['rise'], x / 10) for x in range(0, 451)]
        return min(vals)[1]
    r1 = (3 - math.sqrt(3)) / 6
    assert beam_angle(0.15) == 0 and beam_angle(0.20) == 0 and beam_angle(0.30) == 45 and beam_angle(0.5) == 45
    assert close(beam_angle(0.23), math.degrees(math.atan(math.sqrt(0.1252))), 5e-3)
    assert close(math.degrees(math.atan(math.sqrt(0.1252))), 19.49, 1e-3)
    assert close(beam_angle(0.25), math.degrees(math.atan(0.5)), 5e-3) and close(math.degrees(math.atan(0.5)), 26.57, 1e-3)
    assert 26.5 < beam_angle(0.27) < 45
    assert close(9 / 32, 0.28125) and close(r1, 0.2113, 1e-3)
    # the chord that cuts a constant area from a right angle touches a hyperbola at its middle
    p, q = 0.8, 0.5
    assert close(-(p * q / 4) / (p / 2) ** 2, -q / p)
    return dict(r0=r0, hmax=hmax, amax=amax, van=van, kd=kd, ad=ad, beam=beam_angle)


def fig_curves(lang):
    L = {'en': dict(title='The F-curve and its evolute, the M-curve', f='F-curve', m='M-curve',
                    wl='waterline at 20°', note='pontoon 10 m × 4.5 m, draught 2.5 m; heel from −80° to 80°',
                    normal='the buoyancy is the normal of the F-curve'),
         'sr': dict(title='F-крива и њена еволута, M-крива', f='F-крива', m='M-крива',
                    wl='водна линија при 20°', note='понтон 10 m × 4,5 m, газ 2,5 m; нагиб од −80° до 80°',
                    normal='потисак је нормала F-криве')}[lang]
    sc, ox, oy = 33.0, 270.0, 272.0

    def P(p):
        return (ox + sc * p[0], oy - sc * p[1])

    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    out.append(poly([P(p) for p in BOX], WHITE, WHITE, 1.5, 0.05))
    out.append(line(P((-5, 2.5)), P((5, 2.5)), BLUE, 1, '4 3'))
    out.append(line(P((0, 0)), P((0, 6.4)), GREY, 1, '2 3'))
    angs = [x / 2 for x in range(-160, 161)]
    fpts = [P(pont(a)['F']) for a in angs]
    mpts = [P(pont(a)['M']) for a in angs]
    out.append('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in fpts) + f'" fill="none" stroke="{BLUE}" stroke-width="2.2"/>')
    out.append('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in mpts) + f'" fill="none" stroke="{PINK}" stroke-width="2.2"/>')
    q = pont(20)
    out.append(line(P(q['cut'][0]), P(q['cut'][1]), GOLD, 1.8))
    out.append(line(P(q['F']), P(q['M']), PURPLE, 1.6))
    for p, c in ((q['F'], BLUE), (q['M'], PINK), (G, GOLD), (pont(0)['F'], BLUE), (pont(0)['M'], PINK)):
        out.append(dot(P(p), 3.2, c))
    f30, m30, f0, m0, g = P(q['F']), P(q['M']), P(pont(0)['F']), P(pont(0)['M']), P(G)
    out.append(text(f30[0] + 7, f30[1] + 14, 'F_{φ}', BLUE, 12))
    out.append(text(m30[0] - 8, m30[1] - 4, 'M_{φ}', PINK, 12, 'end'))
    out.append(text(f0[0] - 8, f0[1] + 15, 'F_{o}', BLUE, 12, 'end'))
    out.append(text(m0[0] + 8, m0[1] + 14, 'M_{o}', PINK, 12))
    out.append(text(g[0] - 8, g[1] + 4, 'G', GOLD, 12, 'end'))
    out.append(text(30, 70, L['f'], BLUE, 12, bold=True))
    out.append(text(30, 88, L['m'], PINK, 12, bold=True))
    out.append(text(30, 106, L['wl'], GOLD, 12))
    out.append(text(510, 70, L['normal'], PURPLE, 11, 'end'))
    out.append(text(270, 304, L['note'], GREY, 11, 'middle'))
    out.append('</svg>')
    write('ship_curves', lang, out)


def fig_arms(lang, K):
    L = {'en': dict(title='The arm h, its integral e and its derivative m', ws='wall-sided formula',
                    x='angle of heel', note='pontoon, G 3 m above the keel; metres, and m·rad for e',
                    tan='tangent from the origin: sudden arm'),
         'sr': dict(title='Крак h, његов интеграл e и његов извод m', ws='формула за усправна ребра',
                    x='угао нагиба', note='понтон, G 3 m изнад кобилице; метри, и m·rad за e',
                    tan='тангента из почетка: нагли крак')}[lang]
    x0, x1, yz, sy = 60.0, 500.0, 168.0, 50.0

    def X(a):
        return x0 + (x1 - x0) * a / 80

    def Y(v):
        return yz - sy * v

    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    out.append(line((x0, Y(0)), (x1, Y(0)), GREY, 1.2))
    out.append(line((x0, Y(-2.1)), (x0, Y(2.4)), GREY, 1.2))
    for a in range(0, 81, 10):
        out.append(line((X(a), Y(0) - 3), (X(a), Y(0) + 3), GREY, 1))
        out.append(text(X(a), Y(0) + 15, f'{a}°', GREY, 10, 'middle'))
    for v in (-2, -1, 1, 2):
        out.append(line((x0 - 3, Y(v)), (x0 + 3, Y(v)), GREY, 1))
        out.append(text(x0 - 7, Y(v) + 4, str(v).replace('-', '−'), GREY, 10, 'end'))
    angs = [x / 2 for x in range(0, 161)]
    r0 = K['r0']

    def path(vals, color, w, dash=None):
        d = 'M ' + ' L '.join(f'{X(a):.2f} {Y(v):.2f}' for a, v in vals)
        ds = f' stroke-dasharray="{dash}"' if dash else ''
        return f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{w}"{ds}/>'

    out.append(path([(a, pont(a)['m']) for a in angs], PURPLE, 2))
    out.append(path([(a, pont(a)['rise'] - r0) for a in angs], BLUE, 2))
    out.append(path([(a, pont(a)['h']) for a in angs], GOLD, 2.4))
    ws = [(a, (GM0 + A0 / 2 * math.tan(math.radians(a)) ** 2) * math.sin(math.radians(a))) for a in angs if a <= 36]
    out.append(path(ws, GOLD, 1.3, '4 3'))
    out.append(line((X(0), Y(0)), (X(K['ad'] * 1.25), Y(K['kd'] * math.radians(K['ad'] * 1.25))), PINK, 1.2, '2 3'))
    out.append(dot((X(K['ad']), Y(pont(K['ad'])['rise'] - r0)), 3, PINK))
    out.append(dot((X(K['amax']), Y(K['hmax'])), 3, GOLD))
    out.append(text(X(33), Y(0.93) - 6, 'h', GOLD, 13, 'middle', True))
    out.append(text(X(72), Y(0.62) - 6, 'e', BLUE, 13, 'middle', True))
    out.append(text(X(10), Y(1.75) - 8, 'm', PURPLE, 13, 'middle', True))
    out.append(text(X(37), Y(1.9), L['ws'], GOLD, 10.5))
    out.append(text(x1, Y(1.0), L['tan'], PINK, 10.5, 'end'))
    out.append(text(x1, Y(0) + 30, L['x'], GREY, 10.5, 'end'))
    out.append(text(270, 306, L['note'], GREY, 11, 'middle'))
    out.append('</svg>')
    write('ship_arms', lang, out)


def fig_beam(lang, K):
    L = {'en': dict(title='A square beam: the angle at which it floats', x='relative density s',
                    flat='face up', corner='corner down', tilt='tilted',
                    note='0.211 and 0.789: the metacentre passes G;  9/32 and 23/32: the corner takes over'),
         'sr': dict(title='Квадратна греда: угао под којим плови', x='релативна густина s',
                    flat='страница навише', corner='теме наниже', tilt='нагнута',
                    note='0,211 и 0,789: метацентар пролази кроз G;  9/32 и 23/32: теме преузима')}[lang]
    x0, x1, y0, y1 = 70.0, 500.0, 250.0, 70.0

    def X(s):
        return x0 + (x1 - x0) * s

    def Y(a):
        return y0 - (y0 - y1) * a / 45

    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    out.append(line((x0, y0), (x1, y0), GREY, 1.2))
    out.append(line((x0, y0), (x0, y1 - 8), GREY, 1.2))
    for a in (0, 15, 30, 45):
        out.append(text(x0 - 8, Y(a) + 4, f'{a}°', GREY, 10, 'end'))
        out.append(line((x0 - 3, Y(a)), (x0 + 3, Y(a)), GREY, 1))
    for s in (0, 0.25, 0.5, 0.75, 1):
        lab = str(s).replace('.', ',' if lang == 'sr' else '.')
        out.append(text(X(s), y0 + 16, lab, GREY, 10, 'middle'))
        out.append(line((X(s), y0 - 3), (X(s), y0 + 3), GREY, 1))
    half = [(k / 400, K['beam'](k / 400)) for k in range(8, 201)]
    pts = half + [(1 - s, a) for s, a in reversed(half)]
    out.append('  <path d="M ' + ' L '.join(f'{X(s):.2f} {Y(a):.2f}' for s, a in pts) + f'" fill="none" stroke="{GOLD}" stroke-width="2.4" stroke-linejoin="round"/>')
    r1 = (3 - math.sqrt(3)) / 6
    for s in (r1, 9 / 32, 23 / 32, 1 - r1):
        out.append(line((X(s), y0), (X(s), y1), GREY, 0.8, '2 4'))
    out.append(text(X(0.105), Y(0) - 8, L['flat'], BLUE, 11, 'middle'))
    out.append(text(X(0.895), Y(0) - 8, L['flat'], BLUE, 11, 'middle'))
    out.append(text(X(0.5), Y(45) - 8, L['corner'], PINK, 11, 'middle'))
    out.append(text(X(0.19), Y(24), L['tilt'], PURPLE, 11, 'end'))
    out.append(text(x1, y0 + 32, L['x'], GREY, 10.5, 'end'))
    out.append(text(270, 302, L['note'], GREY, 10.5, 'middle'))
    out.append('</svg>')
    write('beam_equilibria', lang, out)


def write(name, lang, out):
    check_labels(f'{name}_{lang}')
    body = '\n'.join(out)
    assert '\n\n' not in body
    (OUT / f'{name}_{lang}.svg').write_text(body + '\n', encoding='utf-8')


def main():
    K = checks()
    for lang in ('en', 'sr'):
        fig_curves(lang)
        fig_arms(lang, K)
        fig_beam(lang, K)
    print('ship_stability: numbers checked, 6 figures written to', OUT)


if __name__ == '__main__':
    main()
