"""Page 10: gluing polygons into surfaces (EN and SR).

Figure 1 (10_squares_*.svg): four squares whose sides are glued in pairs, with the words
a b b^-1 a^-1 (sphere), a b a^-1 b^-1 (torus), a b a b^-1 (Klein bottle), a b a b (projective plane).
The arrows show the direction of each letter; the corners are coloured by the classes that the gluing
makes, and V, E and chi = V - E + 1 are computed from the word.

Figure 2 (10_sum_*.svg): the octagon a b a^-1 b^-1 c d c^-1 d^-1 (the surface of genus two) cut along
the diagonal e into two pentagons, a b a^-1 b^-1 e^-1 and e c d c^-1 d^-1: two tori with a hole. All the
eight corners are one point of the surface, so e is a closed curve, and
chi = (0 - 1) + (0 - 1) - 0 = -2.

Usage: python3 figures/10_gluing.py <out_dir>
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
LETTER = {0: BLUE, 1: PINK, 2: PURPLE, 3: GOLD, 4: WHITE}
NAME = 'abcde'
INV = '\u207b\u00b9'


# ---------------------------------------------------------------- the word of a polygon
def glue(word):
    """Labels of the corners after the gluing. Side i runs from the corner i to the corner i + 1."""
    m = len(word)
    lab = list(range(m))

    def union(u, v):
        a, b = lab[u], lab[v]
        for k in range(m):
            if lab[k] == b:
                lab[k] = a

    tail = lambda i, d: i if d else (i + 1) % m
    head = lambda i, d: (i + 1) % m if d else i
    orientable = True
    for i in range(m):
        for j in range(i + 1, m):
            if word[i][0] == word[j][0]:
                union(tail(i, word[i][1]), tail(j, word[j][1]))
                union(head(i, word[i][1]), head(j, word[j][1]))
                orientable = orientable and word[i][1] != word[j][1]
    return lab, orientable


def counts(word):
    lab, orientable = glue(word)
    v, e = len(set(lab)), len(word) // 2
    return v, e, v - e + 1, orientable


def show(word):
    return ' '.join(NAME[k] + ('' if d else INV) for k, d in word)


# ---------------------------------------------------------------- drawing
def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{s}</text>'


def line(p, q, color, width, dash=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{color}" '
            f'stroke-width="{width}"{d}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r:.1f}" fill="{color}"/>'


def chevron(p, q, color, t=0.5, size=5.0):
    """An arrow head on the segment pq, at the parameter t, pointing from p to q."""
    ux, uy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(ux, uy)
    ux, uy = ux / n, uy / n
    cx, cy = p[0] + t * (q[0] - p[0]) + 0.5 * size * ux, p[1] + t * (q[1] - p[1]) + 0.5 * size * uy
    a = (cx - size * ux + 0.7 * size * uy, cy - size * uy - 0.7 * size * ux)
    b = (cx - size * ux - 0.7 * size * uy, cy - size * uy + 0.7 * size * ux)
    return (f'  <polyline points="{a[0]:.1f},{a[1]:.1f} {cx:.1f},{cy:.1f} {b[0]:.1f},{b[1]:.1f}" fill="none" '
            f'stroke="{color}" stroke-width="1.8"/>')


def polygon(word, corners, class_colors, label_off=11.0, marks=True):
    """Sides with arrows and letters, corners coloured by class. corners: screen points, in the order of the word."""
    m = len(word)
    lab, _ = glue(word)
    classes = sorted(set(lab), key=lab.index)
    cx = sum(p[0] for p in corners) / m
    cy = sum(p[1] for p in corners) / m
    out = []
    for i, (k, d) in enumerate(word):
        p, q = corners[i], corners[(i + 1) % m]
        out.append(line(p, q, LETTER[k], 2.2))
        a, b = (p, q) if d else (q, p)
        out.append(chevron(a, b, LETTER[k]))
        mx, my = (p[0] + q[0]) / 2, (p[1] + q[1]) / 2
        nx, ny = mx - cx, my - cy
        n = math.hypot(nx, ny)
        if marks:
            out.append(text(mx + label_off * nx / n, my + label_off * ny / n + 3.5, NAME[k] + ('' if d else INV),
                            LETTER[k], 10.5, 'middle', True))
    for i, p in enumerate(corners):
        out.append(dot(p, 3.4, class_colors[classes.index(lab[i])]))
    return out


def regular(n, c, r, phase):
    """Corners of a regular n-gon in screen coordinates, counterclockwise as seen on the screen."""
    return [(c[0] + r * math.cos(phase + 2 * math.pi * i / n), c[1] - r * math.sin(phase + 2 * math.pi * i / n))
            for i in range(n)]


SQUARES = (
    ('sphere', [(0, True), (1, True), (1, False), (0, False)]),
    ('torus', [(0, True), (1, True), (0, False), (1, False)]),
    ('klein', [(0, True), (1, True), (0, True), (1, False)]),
    ('plane', [(0, True), (1, True), (0, True), (1, True)]),
)
T = {
    'en': {'t1': 'FOUR SQUARES, FOUR SURFACES · SIDES WITH THE SAME LETTER ARE GLUED',
           'sphere': 'sphere', 'torus': 'torus', 'klein': 'Klein bottle', 'plane': 'projective plane',
           'or': 'orientable', 'non': 'non-orientable', 'corner': 'corners of one colour become one point',
           't2': 'GENUS TWO IS A SUM OF TWO TORI · CUT ALONG e',
           'oct': 'one polygon: V = 1, E = 4, F = 1', 'hole': 'torus with a hole',
           'chi1': '\u03c7 = 0 \u2212 1', 'sum': '\u03c7 = (0 \u2212 1) + (0 \u2212 1) \u2212 0 = \u22122',
           'loop': 'e is a closed curve: its two ends are one point'},
    'sr': {'t1': 'ЧЕТИРИ КВАДРАТА, ЧЕТИРИ ПОВРШИ · СТРАНИЦЕ СА ИСТИМ СЛОВОМ СЕ ЛЕПЕ',
           'sphere': 'сфера', 'torus': 'торус', 'klein': 'Клајнова боца', 'plane': 'пројективна раван',
           'or': 'оријентабилна', 'non': 'неоријентабилна', 'corner': 'темена исте боје постају једна тачка',
           't2': 'РОД ДВА ЈЕ СУМА ДВА ТОРУСА · РЕЗ ДУЖ e',
           'oct': 'један полигон: V = 1, E = 4, F = 1', 'hole': 'торус са рупом',
           'chi1': '\u03c7 = 0 \u2212 1', 'sum': '\u03c7 = (0 \u2212 1) + (0 \u2212 1) \u2212 0 = \u22122',
           'loop': 'e је затворена крива: њена два краја су једна тачка'},
}
EXPECT = {'sphere': (3, 2, 2, True), 'torus': (1, 2, 0, True), 'klein': (1, 2, 0, False), 'plane': (2, 2, 1, False)}


def fig1(lang):
    t = T[lang]
    out = [SVG_OPEN, text(24, 30, t['t1'], GREY, 11.5, bold=True)]
    side = 84.0
    for n, (key, word) in enumerate(SQUARES):
        cx, cy = 76.0 + 129.5 * n, 132.0
        h = side / 2
        corners = [(cx - h, cy + h), (cx + h, cy + h), (cx + h, cy - h), (cx - h, cy - h)]
        v, e, c, orient = counts(word)
        assert (v, e, c, orient) == EXPECT[key], (key, v, e, c, orient)
        out += polygon(word, corners, (GOLD, WHITE, PURPLE))
        out.append(text(cx, 216, t[key], GOLD, 12, 'middle', True))
        out.append(text(cx, 234, show(word), WHITE, 11, 'middle'))
        out.append(text(cx, 252, f'V = {v}, E = {e}, F = 1', GREY, 10.5, 'middle'))
        out.append(text(cx, 270, f'\u03c7 = {c}'.replace('-', '\u2212') + ' · ' + (t['or'] if orient else t['non']),
                        BLUE if orient else PINK, 10.5, 'middle'))
    out.append(text(270, 298, t['corner'], GREY, 10.5, 'middle'))
    out.append('</svg>')
    return '\n'.join(out)


OCT = [(0, True), (1, True), (0, False), (1, False), (2, True), (3, True), (2, False), (3, False)]
LEFT = [(0, True), (1, True), (0, False), (1, False), (4, False)]
RIGHT = [(4, True), (2, True), (3, True), (2, False), (3, False)]


def fig2(lang):
    t = T[lang]
    v, e, c, orient = counts(OCT)
    assert (v, e, c, orient) == (1, 4, -2, True)
    out = [SVG_OPEN, text(24, 30, t['t2'], GREY, 11.5, bold=True)]
    # the octagon: corner 0 at the bottom, so that the cut 0-4 is vertical
    oc = regular(8, (132.0, 160.0), 92.0, -math.pi / 2)
    out.append(line(oc[0], oc[4], WHITE, 1.6, '5 4'))
    out.append(text(oc[0][0] + 7, 164, 'e', WHITE, 11, 'start', True))
    out += polygon(OCT, oc, (GOLD,))
    out.append(text(132, 290, t['oct'], GREY, 10.5, 'middle'))
    # the two halves, moved apart: the corners 0..4 of the octagon and the corners 4..8
    def moved(pts, dx, scale=0.62):
        cx, cy = 132.0, 172.0
        return [(cx + scale * (q[0] - 132.0) + dx, cy + scale * (q[1] - 160.0)) for q in pts]

    pr = moved([oc[k] for k in (0, 1, 2, 3, 4)], 300.0)     # sides a b a^-1 b^-1, then the cut from 4 to 0
    pl = moved([oc[k] for k in (4, 5, 6, 7, 0)], 212.0)     # sides c d c^-1 d^-1, then the cut from 0 to 4
    assert counts(RIGHT)[1:] == counts(LEFT)[1:]
    out += polygon(LEFT, pr, (GOLD,), label_off=10.0)
    out += polygon(OCT[4:8] + [(4, True)], pl, (GOLD,), label_off=10.0)
    for pts, color in ((pl, PURPLE), (pr, BLUE)):
        mx = sum(q[0] for q in pts) / len(pts)
        out.append(text(mx, 70, t['hole'], color, 11, 'middle', True))
        out.append(text(mx, 86, t['chi1'], GREY, 10.5, 'middle'))
    out.append(text(388, 252, t['sum'], GOLD, 12, 'middle', True))
    out.append(text(388, 272, '2 \u2212 2g = \u22122,  g = 2', WHITE, 11, 'middle'))
    out.append(text(388, 292, t['loop'], GREY, 10, 'middle'))
    out.append('</svg>')
    return '\n'.join(out)


if __name__ == '__main__':
    for lang in ('en', 'sr'):
        (OUT / f'10_squares_{lang}.svg').write_text(fig1(lang) + '\n', encoding='utf-8')
        (OUT / f'10_sum_{lang}.svg').write_text(fig2(lang) + '\n', encoding='utf-8')
    print(f'Generated 10_squares_{{en,sr}}.svg and 10_sum_{{en,sr}}.svg in {OUT} '
          f'(octagon: V, E, chi, orientable = {counts(OCT)})')
