"""Page 09: map colouring (EN and SR).

Figure 1 (09_kempe_*.svg): the step of the five-colour theorem. A country v has five neighbours
v1..v5, in this order around it, with the colours 1..5. The chain of the colours 1 and 3 from v1 to v3
closes, through v, a curve that has v2 inside and v4 outside. The chain of the colours 2 and 4 that
starts at v2 is trapped inside; swapping 2 and 4 on it frees the colour 2 for v. The script checks that
every drawn edge joins two different colours, that the two chains alternate, and that v2 lies inside
the closed curve while v4 and v5 lie outside.

Figure 2 (09_torus_*.svg): seven colours on the torus. The hexagon with the axial coordinates (a, b)
gets the colour (a + 3b) mod 7. The rhombus spanned by the periods (3, -1) and (1, 2) is a torus of
seven hexagons. The script checks that a hexagon and its six neighbours have seven different colours,
that the periods keep the colour, and counts V = 14, E = 21, F = 7 on the quotient.

Usage: python3 figures/09_coloring.py <out_dir>
"""
import math
import sys
from fractions import Fraction
from pathlib import Path

OUT = Path(sys.argv[1] if len(sys.argv) > 1 else '.')
OUT.mkdir(parents=True, exist_ok=True)
F = 'font-family="\'Inter\', sans-serif"'
SVG_OPEN = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
            'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
            'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
WHITE, GREY, PINK, BLUE, PURPLE, GOLD, GREEN = '#e2e8f0', '#94a3b8', '#f472b6', '#38bdf8', '#a855f7', '#fbbf24', '#34d399'
DARK = '#050811'
SUB = '\u2080\u2081\u2082\u2083\u2084\u2085'


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{s}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' stroke-opacity="{opacity}"' if opacity else ''
    return (f'  <line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{color}" '
            f'stroke-width="{width}"{d}{o}/>')


def disc(p, r, fill, stroke=None, width=1.5):
    s = f' stroke="{stroke}" stroke-width="{width}"' if stroke else ''
    return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r:.1f}" fill="{fill}"{s}/>'


def path(points, fill, stroke, width, dash=None, close=True):
    d = 'M ' + ' L '.join(f'{x:.1f} {y:.1f}' for x, y in points) + (' Z' if close else '')
    da = f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <path d="{d}" fill="{fill}" stroke="{stroke}" stroke-width="{width}" stroke-linejoin="round"{da}/>'


def inside(poly, p):
    """Is the point p inside the polygon (even-odd rule)?"""
    x, y = p
    odd = False
    for i in range(len(poly)):
        (x1, y1), (x2, y2) = poly[i], poly[(i + 1) % len(poly)]
        if (y1 > y) != (y2 > y) and x < x1 + (y - y1) * (x2 - x1) / (y2 - y1):
            odd = not odd
    return odd


# ---------------------------------------------------------------- figure 1: a Kempe chain
COLOUR = {1: BLUE, 2: PINK, 3: GOLD, 4: PURPLE, 5: WHITE}
T1 = {
    'en': {'title': 'FIVE COLOURS: A KEMPE CHAIN FREES A COLOUR FOR v',
           'lines': [('chain 1\u20133 from v\u2081 to v\u2083', BLUE), ('with v: a closed curve', BLUE),
                     ('v\u2082 is inside, v\u2084 is outside', WHITE), ('chain 2\u20134 from v\u2082 is trapped:', PINK),
                     ('swap 2 \u2194 4 on it', PINK), ('\u2192 colour 2 is free for v', GOLD)],
           'in': 'inside', 'q': '?'},
    'sr': {'title': 'ПЕТ БОЈА: КЕМПЕОВ ЛАНАЦ ОСЛОБАЂА БОЈУ ЗА v',
           'lines': [('ланац 1\u20133 од v\u2081 до v\u2083', BLUE), ('са v: затворена крива', BLUE),
                     ('v\u2082 је унутра, v\u2084 је напољу', WHITE), ('ланац 2\u20134 из v\u2082 је заробљен:', PINK),
                     ('замена 2 \u2194 4 на њему', PINK), ('\u2192 боја 2 је слободна за v', GOLD)],
           'in': 'унутра', 'q': '?'},
}


def fig1(lang):
    t = T1[lang]
    c = (150.0, 178.0)

    def polar(r, deg):
        a = math.radians(deg)
        return (c[0] + r * math.cos(a), c[1] - r * math.sin(a))

    v = {i + 1: polar(60.0, 90.0 - 72.0 * i) for i in range(5)}          # v1 .. v5, clockwise on the screen
    u = [polar(116.0, deg) for deg in (64.0, 28.0, -8.0, -44.0)]         # the chain of the colours 1 and 3
    w = [polar(86.0, 34.0), polar(90.0, -6.0)]                            # the chain of the colours 2 and 4
    col = {('v', i): i for i in range(1, 6)}
    col.update({('u', 0): 3, ('u', 1): 1, ('u', 2): 3, ('u', 3): 1, ('w', 0): 4, ('w', 1): 2})
    pos = {('v', i): v[i] for i in range(1, 6)}
    pos.update({('u', i): u[i] for i in range(4)})
    pos.update({('w', i): w[i] for i in range(2)})
    chain13 = [('v', 1), ('u', 0), ('u', 1), ('u', 2), ('u', 3), ('v', 3)]
    chain24 = [('v', 2), ('w', 0), ('w', 1)]
    edges = list(zip(chain13, chain13[1:])) + list(zip(chain24, chain24[1:]))
    for a, b in edges:
        assert col[a] != col[b]
    assert all({col[a], col[b]} == {1, 3} for a, b in zip(chain13, chain13[1:]))
    assert all({col[a], col[b]} == {2, 4} for a, b in zip(chain24, chain24[1:]))
    curve = [c] + [pos[k] for k in chain13]
    assert inside(curve, v[2]) and not inside(curve, v[4]) and not inside(curve, v[5])
    assert all(inside(curve, p) for p in w)

    out = [SVG_OPEN, text(24, 30, t['title'], GREY, 11.5, bold=True)]
    out.append(path(curve, 'rgba(56,189,248,0.08)', 'none', 0))
    for i in range(1, 6):
        out.append(line(c, v[i], GREY, 1.4))
    for a, b in zip(chain13, chain13[1:]):
        out.append(line(pos[a], pos[b], BLUE, 2.4))
    for a, b in zip(chain24, chain24[1:]):
        out.append(line(pos[a], pos[b], PINK, 2.2, '5 3'))
    out.append(disc(c, 11.0, DARK, GREY, 1.8))
    out.append(text(c[0], c[1] + 4, t['q'], GREY, 11, 'middle', True))
    out.append(text(c[0], c[1] + 29, 'v', WHITE, 11, 'middle', True))
    for key, p in pos.items():
        out.append(disc(p, 9.5, COLOUR[col[key]]))
        out.append(text(p[0], p[1] + 3.8, str(col[key]), DARK, 10.5, 'middle', True))
    off = {1: (-19, -6), 2: (2, 25), 3: (-2, 26), 4: (-20, 12), 5: (-20, -8)}
    for i in range(1, 6):
        out.append(text(v[i][0] + off[i][0], v[i][1] + off[i][1], 'v' + SUB[i], WHITE, 11, 'middle', True))
    lab = polar(84.0, 66.0)
    out.append(text(lab[0], lab[1] + 4, t['in'], BLUE, 10, 'middle'))
    for n, (s, color) in enumerate(t['lines']):
        out.append(text(322, 92 + 26 * n + (10 if n >= 3 else 0) + (10 if n >= 5 else 0), s, color, 11.5,
                        bold=(n == 5)))
    out.append('</svg>')
    return '\n'.join(out)


# ---------------------------------------------------------------- figure 2: seven colours on the torus
SEVEN = [BLUE, PINK, GOLD, PURPLE, WHITE, GREY, GREEN]
NEIGHBOURS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)]
PERIODS = ((3, -1), (1, 2))


def colour(a, b):
    return (a + 3 * b) % 7


def torus_counts():
    """V, E, F of the map on the plane modulo the periods. Points are kept in 3 x axial coordinates."""
    (u1, u2), (w1, w2) = [(3 * a, 3 * b) for a, b in PERIODS]
    det = u1 * w2 - w1 * u2

    def key(p, q):
        alpha, beta = Fraction(p * w2 - q * w1, det), Fraction(q * u1 - p * u2, det)
        return (alpha % 1, beta % 1)

    corner = [(1, 1), (-1, 2), (-2, 1), (-1, -1), (1, -2), (2, -1)]
    vs, es, fs = set(), set(), set()
    for a in range(-6, 7):
        for b in range(-6, 7):
            fs.add(key(3 * a, 3 * b))
            pts = [(3 * a + dx, 3 * b + dy) for dx, dy in corner]
            for i, (p, q) in enumerate(pts):
                vs.add(key(p, q))
                p2, q2 = pts[(i + 1) % 6]
                es.add(key(Fraction(p + p2, 2), Fraction(q + q2, 2)))
    return len(vs), len(es), len(fs)


T2 = {
    'en': {'title': 'SEVEN COLOURS ON THE TORUS: EVERY COUNTRY TOUCHES THE OTHER SIX',
           'lines': [('bright: 7 countries,', WHITE), ('each touches the other six', GOLD),
                     ('colour = (a + 3b) mod 7', GREY), ('neighbours: \u00b11, \u00b12, \u00b13', GREY),
                     ('the rhombus is the torus:', WHITE), ('opposite sides are glued', WHITE),
                     ('V = 14, E = 21, F = 7', GREY), ('\u03c7 = 14 \u2212 21 + 7 = 0', GOLD)]},
    'sr': {'title': 'СЕДАМ БОЈА НА ТОРУСУ: СВАКА ДРЖАВА ДОДИРУЈЕ ОСТАЛИХ ШЕСТ',
           'lines': [('светло: 7 држава,', WHITE), ('свака додирује осталих шест', GOLD),
                     ('боја = (a + 3b) mod 7', GREY), ('суседи: \u00b11, \u00b12, \u00b13', GREY),
                     ('ромб је торус:', WHITE), ('наспрамне странице се лепе', WHITE),
                     ('V = 14, E = 21, F = 7', GREY), ('\u03c7 = 14 \u2212 21 + 7 = 0', GOLD)]},
}


def fig2(lang):
    t = T2[lang]
    for a in range(-5, 6):
        for b in range(-5, 6):
            assert len({colour(a, b)} | {colour(a + da, b + db) for da, db in NEIGHBOURS}) == 7
            assert all(colour(a + pa, b + pb) == colour(a, b) for pa, pb in PERIODS)
    assert torus_counts() == (14, 21, 7), torus_counts()
    s = 21.0
    wd = math.sqrt(3.0) * s
    o = (99.0, 196.0)

    def centre(a, b):
        return (o[0] + wd * (a + b / 2.0), o[1] - 1.5 * s * b)

    out = [SVG_OPEN, text(24, 30, t['title'], GREY, 11.5, bold=True)]
    flower = {(2, 0)} | {(2 + da, db) for da, db in NEIGHBOURS}       # one country of each colour
    assert len({colour(a, b) for a, b in flower}) == 7
    labels = []
    for b in range(-6, 8):
        for a in range(-8, 12):
            cx, cy = centre(a, b)
            if not (34.0 <= cx <= 326.0 and 64.0 <= cy <= 286.0):
                continue
            k = colour(a, b)
            pts = [(cx + s * math.cos(math.radians(30 + 60 * i)), cy - s * math.sin(math.radians(30 + 60 * i)))
                   for i in range(6)]
            shape = path(pts, SEVEN[k], DARK, 1.6)
            if (a, b) not in flower:
                shape = shape.replace(' stroke=', ' fill-opacity="0.42" stroke=', 1)
            out.append(shape)
            labels.append(text(cx, cy + 4, str(k + 1), DARK if (a, b) in flower else WHITE, 11, 'middle', True))
    # the rhombus of the periods, with its corners at points where three countries meet
    shift = (wd / 2.0, -s / 2.0)
    p0, p1, p3 = [(q[0] + shift[0], q[1] + shift[1]) for q in (centre(0, 0), centre(*PERIODS[0]), centre(*PERIODS[1]))]
    p2 = (p1[0] + p3[0] - p0[0], p1[1] + p3[1] - p0[1])
    out.append(path([p0, p1, p2, p3], 'none', DARK, 4.0))
    out.append(path([p0, p1, p2, p3], 'none', WHITE, 1.7, '6 3'))
    for p in (p0, p1, p2, p3):
        out.append(disc(p, 3.2, DARK, WHITE, 1.6))
    out += labels
    for n, (line_, color) in enumerate(t['lines']):
        out.append(text(350, 84 + 24 * n + (8 if n >= 2 else 0) + (8 if n >= 4 else 0) + (8 if n >= 6 else 0),
                        line_, color, 11.5, bold=(n in (1, 7))))
    out.append('</svg>')
    return '\n'.join(out)


for lang in ('en', 'sr'):
    (OUT / f'09_kempe_{lang}.svg').write_text(fig1(lang) + '\n', encoding='utf-8')
    (OUT / f'09_torus_{lang}.svg').write_text(fig2(lang) + '\n', encoding='utf-8')
print(f'Generated 09_kempe_{{en,sr}}.svg and 09_torus_{{en,sr}}.svg in {OUT} (torus map: V, E, F = {torus_counts()})')
