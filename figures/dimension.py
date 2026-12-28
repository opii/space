"""Lesson `fractals`: fractals and dimension (EN and SR).

Figure 1 (sets_*.svg): three classical sets with their similarity dimension s = log N / log(1/r).
Cantor's set (five steps of removing middle thirds), Koch's curve (orders 1, 2 and 4) and Sierpinski's
triangle (order 5). The script checks Moran's equation N r^s = 1 for each of them, the total length
(2/3)^n of the Cantor intervals, the length (4/3)^n of the Koch polygon and the area (3/4)^n of the
Sierpinski triangles that it draws.

Figure 2 (curves_*.svg): three curves, each made of N pieces scaled by r and run in the time 1/N
each: Koch's curve, Sierpinski's arrowhead curve and Hilbert's curve. Such a curve is Hoelder with the
exponent alpha = log(1/r) / log N, and its image has the dimension 1/alpha. The script measures, over
all pairs of vertices of the drawn polygons, the largest value of |c(t) - c(u)| / |t - u|^alpha and
checks it against the constant 2 diam / r of the proof (for Hilbert's curve against sqrt 6).

Usage: python3 figures/dimension.py <out_dir>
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


def text(x, y, s, color, size, anchor='start', bold=False):
    b = ' font-weight="bold"' if bold else ''
    a = f' text-anchor="{anchor}"' if anchor != 'start' else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{s}</text>'


def polyline(points, color, width):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points)
    return (f'  <path d="{d}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"/>')


def num(x, lang, digits=3):
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s


# ---------------------------------------------------------------- the three sets
def cantor(n):
    """The 2^n intervals of the n-th step, as pairs (left end, length)."""
    ivs = [(0.0, 1.0)]
    for _ in range(n):
        ivs = [piece for a, l in ivs for piece in ((a, l / 3), (a + 2 * l / 3, l / 3))]
    return ivs


def koch(n):
    """The vertices of the Koch polygon of order n on the segment from (0, 0) to (1, 0)."""
    pts = [(0.0, 0.0), (1.0, 0.0)]
    c, s = math.cos(math.pi / 3), math.sin(math.pi / 3)
    for _ in range(n):
        new = [pts[0]]
        for (x1, y1), (x2, y2) in zip(pts, pts[1:]):
            dx, dy = (x2 - x1) / 3, (y2 - y1) / 3
            a, b = (x1 + dx, y1 + dy), (x1 + 2 * dx, y1 + 2 * dy)
            tip = (a[0] + dx * c - dy * s, a[1] + dx * s + dy * c)
            new += [a, tip, b, (x2, y2)]
        pts = new
    return pts


def sierpinski(n):
    """The 3^n triangles of the n-th step, in the triangle (0,0), (1,0), (1/2, sqrt(3)/2)."""
    tris = [((0.0, 0.0), (1.0, 0.0), (0.5, math.sqrt(3) / 2))]
    mid = lambda p, q: ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)
    for _ in range(n):
        tris = [t for a, b, c in tris
                for t in ((a, mid(a, b), mid(a, c)), (mid(a, b), b, mid(b, c)), (mid(a, c), mid(b, c), c))]
    return tris


def area(t):
    (x1, y1), (x2, y2), (x3, y3) = t
    return abs((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1)) / 2


def length(pts):
    return sum(math.dist(p, q) for p, q in zip(pts, pts[1:]))


def sim_dim(N, r):
    return math.log(N) / math.log(1 / r)


SETS = [(2, 1 / 3), (4, 1 / 3), (3, 1 / 2)]
for N, r in SETS:
    assert abs(N * r ** sim_dim(N, r) - 1) < 1e-12                      # Moran's equation
assert abs(sum(l for _, l in cantor(4)) - (2 / 3) ** 4) < 1e-12
assert abs(length(koch(4)) - (4 / 3) ** 4) < 1e-9
assert abs(sum(map(area, sierpinski(5))) / area(sierpinski(0)[0]) - (3 / 4) ** 5) < 1e-12

T1 = {
    'en': {'title': 'THREE SETS BETWEEN THE WHOLE DIMENSIONS',
           'names': ['Cantor\u2019s set', 'Koch\u2019s curve', 'Sierpi\u0144ski\u2019s triangle'],
           'copies': ['N = 2, r = 1/3', 'N = 4, r = 1/3', 'N = 3, r = 1/2'],
           'dim': ['s = log 2 / log 3 \u2248 ', 's = log 4 / log 3 \u2248 ', 's = log 3 / log 2 \u2248 '],
           'size': ['length (2/3)\u207f \u2192 0', 'length (4/3)\u207f \u2192 \u221e', 'area (3/4)\u207f \u2192 0']},
    'sr': {'title': 'ТРИ СКУПА ИЗМЕЂУ ЦЕЛИХ ДИМЕНЗИЈА',
           'names': ['Канторов скуп', 'Кохова крива', 'троугао Сјерпињског'],
           'copies': ['N = 2, r = 1/3', 'N = 4, r = 1/3', 'N = 3, r = 1/2'],
           'dim': ['s = log 2 / log 3 \u2248 ', 's = log 4 / log 3 \u2248 ', 's = log 3 / log 2 \u2248 '],
           'size': ['дужина (2/3)\u207f \u2192 0', 'дужина (4/3)\u207f \u2192 \u221e', 'површина (3/4)\u207f \u2192 0']},
}
COLS = [BLUE, PINK, GOLD]
X0 = [28.0, 198.0, 368.0]          # the left edge of the three panels
W = 144.0                          # their width


def fig1(lang):
    t = T1[lang]
    out = [SVG_OPEN, text(24, 32, t['title'], GREY, 12, bold=True)]
    # Cantor: the steps 0..4
    for k in range(5):
        y = 66 + 27 * k
        for a, l in cantor(k):
            out.append(f'  <rect x="{X0[0] + W * a:.2f}" y="{y:.1f}" width="{W * l:.2f}" height="11" fill="{BLUE}"/>')
    # Koch: the orders 1, 2 and 4
    for row, order in enumerate((1, 2, 4)):
        base = 100 + 48 * row
        out.append(polyline([(X0[1] + W * x, base - W * y) for x, y in koch(order)], PINK, 1.3))
    # Sierpinski: the order 5
    h = W * math.sqrt(3) / 2
    base = 62 + h
    d = ' '.join('M ' + ' L '.join(f'{X0[2] + W * x:.2f} {base - W * y:.2f}' for x, y in tri) + ' Z'
                 for tri in sierpinski(5))
    out.append(f'  <path d="{d}" fill="{GOLD}"/>')
    for i in range(3):
        cx = X0[i] + W / 2
        s = sim_dim(*SETS[i])
        out.append(text(cx, 226, t['names'][i], COLS[i], 12, 'middle', True))
        out.append(text(cx, 247, t['copies'][i], WHITE, 11.5, 'middle'))
        out.append(text(cx, 268, t['dim'][i] + num(s, lang), WHITE, 11.5, 'middle'))
        out.append(text(cx, 289, t['size'][i], GREY, 11.5, 'middle'))
    out.append('</svg>')
    return '\n'.join(out)


# ---------------------------------------------------------------- the three curves
def arrowhead(n):
    """Sierpinski's arrowhead curve of order n from (0, 0) to (1, 0), in the triangle with the apex
    (1/2, sqrt(3)/2): 3^n segments of the length 2^-n."""
    mid = lambda p, q: ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)

    def go(a, b, c, k):            # from the corner a to the corner b of the triangle a, b, c
        if k == 0:
            return [a, b]
        ab, ac, bc = mid(a, b), mid(a, c), mid(b, c)
        p1, p2, p3 = go(a, ac, ab, k - 1), go(ac, bc, c, k - 1), go(bc, b, ab, k - 1)
        return p1 + p2[1:] + p3[1:]

    return go((0.0, 0.0), (1.0, 0.0), (0.5, math.sqrt(3) / 2), n)


def hilbert_d2xy(n, d):
    """The routine of lesson `mapping_sphere_s2`: the cell with the index d on the curve of order n."""
    x = y = 0
    s = 1
    while s < 2 ** n:
        rx = (d >> 1) & 1
        ry = (d ^ rx) & 1
        if ry == 0:
            if rx == 1:
                x, y = s - 1 - x, s - 1 - y
            x, y = y, x
        x, y = x + s * rx, y + s * ry
        d >>= 2
        s *= 2
    return x, y


def hilbert(n):
    """The centres of the 4^n cells in the order of the curve, in the unit square."""
    return [((x + 0.5) / 2 ** n, (y + 0.5) / 2 ** n) for x, y in (hilbert_d2xy(n, d) for d in range(4 ** n))]


def largest_ratio(pts, times, alpha):
    best = 0.0
    for i in range(len(pts)):
        xi, yi, ti = pts[i][0], pts[i][1], times[i]
        for j in range(i + 1, len(pts)):
            q = math.hypot(pts[j][0] - xi, pts[j][1] - yi) / (times[j] - ti) ** alpha
            if q > best:
                best = q
    return best


# (name, N, r, the polygon used for the check, its times, the constant of the proof)
k5, a6, h5 = koch(5), arrowhead(6), hilbert(5)
CURVES = [
    (4, 1 / 3, k5, [i / 4 ** 5 for i in range(len(k5))], 2 * 1.0 / (1 / 3)),
    (3, 1 / 2, a6, [i / 3 ** 6 for i in range(len(a6))], 2 * 1.0 / (1 / 2)),
    (4, 1 / 2, h5, [(i + 0.5) / 4 ** 5 for i in range(len(h5))], math.sqrt(6)),
]
RATIO = []
for N, r, pts, times, const in CURVES:
    alpha = math.log(1 / r) / math.log(N)
    assert abs(1 / alpha - sim_dim(N, r)) < 1e-12
    q = largest_ratio(pts, times, alpha)
    assert q <= const + 1e-9, (N, r, q, const)
    RATIO.append(q)
assert len(a6) == 3 ** 6 + 1 and abs(length(a6) - (3 / 2) ** 6) < 1e-9
assert all(abs(math.dist(p, q) - 2 ** -5) < 1e-12 for p, q in zip(h5, h5[1:]))     # consecutive cells share a side
assert len(set(h5)) == 4 ** 5                                                       # no cell twice


def grid_quotient(n):
    """The largest (squared distance of two cells) / (difference of their indices) on the grid of order n, and where."""
    cells = [hilbert_d2xy(n, d) for d in range(4 ** n)]
    best = (0.0, 0, 0)
    for i, (xi, yi) in enumerate(cells):
        for j in range(i + 1, len(cells)):
            q = ((cells[j][0] - xi) ** 2 + (cells[j][1] - yi) ** 2) / (j - i)
            if q > best[0]:
                best = (q, i, j)
    return best


# the statement Dimension.hilbert_local of lean/SpaceLean/Dimension.lean (order three), and the next two orders
GRID = {n: grid_quotient(n) for n in (3, 4, 5)}
assert GRID[3] == (58 / 16, 5, 21) and hilbert_d2xy(3, 5) == (3, 0) and hilbert_d2xy(3, 21) == (0, 7)
assert all(q <= 6 for q, _, _ in GRID.values())
assert abs(GRID[5][0] - RATIO[2] ** 2) < 1e-9          # the same number as the ratio of the figure, squared

T2 = {
    'en': {'title': 'THREE CURVES THAT ATTAIN THE H\u00d6LDER BOUND: DIMENSION = 1/\u03b1',
           'names': ['Koch', 'Sierpi\u0144ski (arrowhead)', 'Hilbert'],
           'copies': ['N = 4, r = 1/3', 'N = 3, r = 1/2', 'N = 4, r = 1/2'],
           'alpha': ['\u03b1 = log 3 / log 4 \u2248 ', '\u03b1 = log 2 / log 3 \u2248 ', '\u03b1 = log 2 / log 4 = '],
           'dim': 'dimension 1/\u03b1 \u2248 ', 'dim2': 'dimension 1/\u03b1 = 2'},
    'sr': {'title': 'ТРИ КРИВЕ КОЈЕ ДОСТИЖУ ХЕЛДЕРОВУ ГРАНИЦУ: ДИМЕНЗИЈА = 1/\u03b1',
           'names': ['Кох', 'Сјерпињски (стрела)', 'Хилберт'],
           'copies': ['N = 4, r = 1/3', 'N = 3, r = 1/2', 'N = 4, r = 1/2'],
           'alpha': ['\u03b1 = log 3 / log 4 \u2248 ', '\u03b1 = log 2 / log 3 \u2248 ', '\u03b1 = log 2 / log 4 = '],
           'dim': 'димензија 1/\u03b1 \u2248 ', 'dim2': 'димензија 1/\u03b1 = 2'},
}


def fig2(lang):
    t = T2[lang]
    out = [SVG_OPEN, text(24, 32, t['title'], GREY, 12, bold=True)]
    # Koch, order 4
    out.append(polyline([(X0[0] + W * x, 170 - W * y) for x, y in koch(4)], PINK, 1.3))
    # arrowhead, order 6
    h = W * math.sqrt(3) / 2
    out.append(polyline([(X0[1] + W * x, 62 + h - W * y) for x, y in arrowhead(6)], GOLD, 1.0))
    # Hilbert, order 4
    side = 128.0
    out.append(polyline([(X0[2] + 8 + side * x, 62 + side - side * y) for x, y in hilbert(4)], BLUE, 1.3))
    for i in range(3):
        cx = X0[i] + W / 2
        N, r = CURVES[i][0], CURVES[i][1]
        alpha = math.log(1 / r) / math.log(N)
        out.append(text(cx, 226, t['names'][i], [PINK, GOLD, BLUE][i], 12, 'middle', True))
        out.append(text(cx, 247, t['copies'][i], WHITE, 11.5, 'middle'))
        out.append(text(cx, 268, t['alpha'][i] + (num(alpha, lang) if i < 2 else '1/2'), WHITE, 11.5, 'middle'))
        out.append(text(cx, 289, t['dim'] + num(1 / alpha, lang) if i < 2 else t['dim2'], GREY, 11.5, 'middle'))
    out.append('</svg>')
    return '\n'.join(out)


for lang in ('en', 'sr'):
    (OUT / f'sets_{lang}.svg').write_text(fig1(lang) + '\n', encoding='utf-8')
    (OUT / f'curves_{lang}.svg').write_text(fig2(lang) + '\n', encoding='utf-8')
print(f'Generated sets_{{en,sr}}.svg and curves_{{en,sr}}.svg in {OUT}')
print('largest |c(t) - c(u)| / |t - u|^alpha over the vertices: Koch (order 5) %.4f <= 6, '
      'arrowhead (order 6) %.4f <= 4, Hilbert (order 5) %.4f <= sqrt 6 = %.4f' % (*RATIO, math.sqrt(6)))
print('largest (squared distance of two cells) / (difference of their indices) on the Hilbert grids: '
      + ', '.join('order %d: %.3f (cells %d and %d)' % (n, *GRID[n]) for n in sorted(GRID)) + '; all <= 6')
