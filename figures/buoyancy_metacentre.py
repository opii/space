#!/usr/bin/env python3
"""Figure of lesson `buoyancy_metacentre_stability` (buoyancy and the metacentre).

  buoyancy_metacentre   left: the section of the pontoon 10 m × 2.5 m heeled by 15°, with the wedge that
                        went under, the wedge that came out, the centres of buoyancy before and after,
                        the vertical through the new one and the metacentre; right: the heights of the
                        keel, the centre of buoyancy, the centre of gravity and the metacentre on the
                        centre line, with the rise of the centre of gravity caused by a free surface

The script also checks every number of the page (the iceberg, the pontoon, the catamaran, the inclining
experiment, the tank, the crane, the turn, the period of rolling, trim, the floating beam).

Usage: python3 figures/buoyancy_metacentre.py <out_dir>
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

# the pontoon of the lesson
LP, BP, TP, KG, DEPTH = 60.0, 10.0, 2.5, 3.0, 4.5
G0 = 9.81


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


def centroid(pts):
    """Area and centroid of a polygon (the shoelace formulas)."""
    a = cx = cy = 0.0
    for i in range(len(pts)):
        x0, y0 = pts[i]
        x1, y1 = pts[(i + 1) % len(pts)]
        w = x0 * y1 - x1 * y0
        a += w
        cx += (x0 + x1) * w
        cy += (y0 + y1) * w
    a /= 2
    return abs(a), (cx / (6 * a), cy / (6 * a))


def checks():
    # the iceberg
    assert close(917 / 1025, 0.8946, 1e-4)
    # the pontoon
    V = LP * BP * TP
    assert V == 1500
    bm = Fr(10) ** 2 / (12 * Fr(5, 2))
    bml = Fr(60) ** 2 / (12 * Fr(5, 2))
    gm = Fr(5, 4) + bm - 3
    assert bm == Fr(10, 3) and bml == 120 and gm == Fr(19, 12)
    assert close(float(gm), 1.5833, 1e-4)
    # the centre of buoyancy of the heeled section, by the shoelace formula, against the parabola
    for deg in (5, 15, 25):
        tau = math.tan(math.radians(deg))
        under = [(-5, -2.5), (5, -2.5), (5, 5 * tau), (-5, -5 * tau)]
        area, (yf, zf) = centroid(under)
        assert close(area, 25.0)
        assert close(yf, float(bm) * tau) and close(zf, -1.25 + float(bm) / 2 * tau ** 2)
    # the righting moment at 5 degrees, in kN m
    m5 = G0 * 1500 * float(gm) * math.radians(5)
    assert close(m5, 2033, 1e-3), m5
    # the catamaran: two hulls 60 × 2 with centre lines 8 m apart against one hull 60 × 4
    mono = Fr(60 * 4 ** 3, 12)
    cat = 2 * (Fr(60 * 2 ** 3, 12) + 60 * 2 * 4 ** 2)
    assert mono == 320 and cat == 3920 and cat / mono == Fr(49, 4)
    # the inclining experiment
    t = Fr(10 * 8) / (1500 * gm)
    assert t == Fr(16, 475)
    assert close(math.degrees(math.atan(float(t))), 1.929, 1e-3)
    # the tank 20 × 8
    loss = Fr(20 * 8 ** 3, 12) / 1500
    assert loss == Fr(128, 225) and close(float(loss), 0.5689, 1e-3)
    assert close(float(gm - loss), 1.0144, 1e-4) and close(float(loss / 4), 0.1422, 1e-3)
    assert close(float(gm - loss / 4), 1.441, 1e-3)
    # rolling
    j = 0.35 * BP
    t1 = 2 * math.pi * j / math.sqrt(G0 * float(gm))
    t2 = 2 * math.pi * j / math.sqrt(G0 * float(gm - loss))
    assert close(t1, 5.58, 1e-3) and close(t2, 6.97, 1e-3), (t1, t2)
    assert close(t2 / t1, math.sqrt(float(gm / (gm - loss))))
    # the turn
    phi = 6 ** 2 * (KG - TP / 2) / (G0 * 150 * float(gm))
    assert close(phi, 0.02704, 1e-3) and close(math.degrees(phi), 1.55, 3e-3)
    # the crane
    assert Fr(20 * 11, 1500) == Fr(11, 75) and close(11 / 75, 0.1467, 1e-3)
    assert close(1500 * float(gm) / 20, 118.75)          # the rope length that takes all the height away
    # trim
    gml = Fr(5, 4) + bml - 3
    psi = Fr(10 * 40) / (1500 * gml)
    assert gml == Fr(473, 4) and close(float(psi), 0.002255, 1e-3) and close(60 * float(psi), 0.1353, 1e-3)
    # the floating beam of square section
    r1, r2 = (3 - math.sqrt(3)) / 6, (3 + math.sqrt(3)) / 6
    assert close(r1, 0.2113, 1e-3) and close(r2, 0.7887, 1e-3)
    for s in (0.1, 0.2, 0.22, 0.5, 0.78, 0.8, 0.95):
        h = s / 2 + 1 / (12 * s) - 0.5
        assert (h > 0) == (s < r1 or s > r2)
    assert close(0.5 / 2 + 1 / (12 * 0.5) - 0.5, -1 / 12)
    # the plank 0.30 × 0.05 of density 0.5
    assert close(0.5 * 0.05 / 2 + 0.30 ** 2 / (12 * 0.5 * 0.05) - 0.05 / 2, 0.2875)
    return float(bm), float(gm), float(loss)


def figure(lang, bm, gm, loss):
    L = {
        'en': dict(title='The wedge moves the centre of buoyancy; the metacentre stays',
                   water='water', wedge_in='wedge under', wedge_out='wedge out',
                   arm='righting arm', right='Heights on the centre line (m)',
                   k='K · keel', f='F_{o} · centre of buoyancy', g='G · centre of gravity',
                   m='M_{o} · metacentre', fs='G with a free surface', gm='metacentric height',
                   note='pontoon 10 m × 2.5 m, heel 15°'),
        'sr': dict(title='Клин помера тежиште истиснућа; метацентар остаје',
                   water='вода', wedge_in='уроњени клин', wedge_out='изроњени клин',
                   arm='крак стабилитета', right='Висине на централној линији (m)',
                   k='K · кобилица', f='F_{o} · тежиште истиснућа', g='G · тежиште масе',
                   m='M_{o} · метацентар', fs='G са слободном површином', gm='метацентарска висина',
                   note='понтон 10 m × 2,5 m, нагиб 15°'),
    }[lang]
    phi = math.radians(15)
    tau = math.tan(phi)
    sc, ox, oy = 21.0, 150.0, 172.0

    def P(y, z):
        """Ship coordinates (origin: the middle of the upright waterline) to the picture, water level."""
        ye = y * math.cos(phi) + z * math.sin(phi)
        ze = -y * math.sin(phi) + z * math.cos(phi)
        return (ox + sc * ye, oy - sc * ze)

    out = [SVG_OPEN, text(270, 26, L['title'], WHITE, 14, 'middle', True)]
    # water
    out.append(f'  <rect x="14" y="{oy:.1f}" width="282" height="{H - oy - 40:.1f}" fill="{BLUE}" fill-opacity="0.10"/>')
    out.append(line((14, oy), (296, oy), BLUE, 1.5))
    out.append(text(20, oy + 16, L['water'], BLUE, 11))
    # hull
    hull = [P(-5, -TP), P(5, -TP), P(5, DEPTH - TP), P(-5, DEPTH - TP)]
    out.append(poly(hull, WHITE, WHITE, 1.6, 0.06))
    # wedges
    out.append(poly([P(0, 0), P(5, 0), P(5, 5 * tau)], PINK, PINK, 1, 0.45))
    out.append(poly([P(0, 0), P(-5, 0), P(-5, -5 * tau)], GOLD, GOLD, 1, 0.45))
    out.append(line(P(-5, 0), P(5, 0), GREY, 1, '4 3'))
    # centre line
    out.append(line(P(0, -TP), P(0, 3.4), GREY, 1, '2 3'))
    f0 = P(0, -TP / 2)
    ff = P(bm * tau, -TP / 2 + bm / 2 * tau ** 2)
    mo = P(0, -TP / 2 + bm)
    g = P(0, KG - TP)
    # the vertical through the new centre of buoyancy, up to the centre line and a little beyond
    out.append(line((ff[0], ff[1] + 6), (ff[0], mo[1] - 22), PURPLE, 1.6))
    # the righting arm: from G horizontally to that vertical
    out.append(line(g, (ff[0], g[1]), GOLD, 2.2))
    for p, c in ((f0, BLUE), (ff, PURPLE), (mo, PINK), (g, GOLD)):
        out.append(dot(p, 3.2, c))
    out.append(text(f0[0] - 8, f0[1] + 4, 'F_{o}', BLUE, 12, 'end'))
    out.append(text(ff[0] + 7, ff[1] + 12, 'F_{φ}', PURPLE, 12))
    out.append(text(mo[0] - 8, mo[1] + 2, 'M_{o}', PINK, 12, 'end'))
    out.append(text(g[0] - 8, g[1] + 4, 'G', GOLD, 12, 'end'))
    out.append(text(ff[0] + 8, g[1] - 5, L['arm'], GOLD, 10.5))
    wi = P(4.2, 0.55)
    wo = P(-4.2, -0.55)
    out.append(text(wi[0] + 18, wi[1] + 20, L['wedge_in'], PINK, 10.5, 'middle'))
    out.append(text(wo[0] - 4, wo[1] - 24, L['wedge_out'], GOLD, 10.5, 'middle'))
    out.append(text(155, 300, L['note'], GREY, 11, 'middle'))
    # right panel: the heights
    out.append(text(418, 56, L['right'], WHITE, 11.5, 'middle', True))
    x0, yb, s2 = 336.0, 286.0, 40.0

    def Y(z):
        return yb - s2 * z

    out.append(line((x0, Y(0)), (x0, Y(4.75)), GREY, 1.4))
    rows = [(0.0, L['k'], GREY), (TP / 2, L['f'], BLUE), (KG, L['g'], GOLD),
            (KG + loss, L['fs'], PURPLE), (TP / 2 + bm, L['m'], PINK)]
    for z, lab, c in rows:
        out.append(line((x0 - 5, Y(z)), (x0 + 5, Y(z)), c, 2))
        out.append(dot((x0, Y(z)), 3, c))
        num = f'{z:.2f}'.replace('.', ',' if lang == 'sr' else '.')
        out.append(text(x0 + 12, Y(z) + 4, f'{num}  {lab}', c, 10.5))
    # the bracket of the metacentric height
    xb = x0 - 14
    out.append(line((xb, Y(KG)), (xb, Y(TP / 2 + bm)), GOLD, 2))
    gms = f'{gm:.2f}'.replace('.', ',' if lang == 'sr' else '.')
    out.append(text(418, 78, f'{L["gm"]} {gms} m', GOLD, 10.5, 'middle'))
    out.append('</svg>')
    check_labels('buoyancy_metacentre_' + lang)
    body = '\n'.join(out)
    assert '\n\n' not in body
    (OUT / f'buoyancy_metacentre_{lang}.svg').write_text(body + '\n', encoding='utf-8')


def main():
    bm, gm, loss = checks()
    for lang in ('en', 'sr'):
        figure(lang, bm, gm, loss)
    print('buoyancy_metacentre: numbers checked, 2 figures written to', OUT)


if __name__ == '__main__':
    main()
