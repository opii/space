#!/usr/bin/env python3
"""Figures of lesson `fields_medal_laureates` (Fields Medal laureates).

  medals_by_congress  the number of medals at each congress, 1936-2026, and the running total
  packing_density     the density of the densest packing of equal balls in the dimensions
                         where it is proved (1, 2, 3, 8, 24), on a logarithmic scale

The script also checks the numbers of the page: the count of medals, Archimedes' two thirds, the
densities, the progressions of primes, the values of the Jones polynomial of the trefoil.

Usage: python3 figures/fields.py <out_dir>
"""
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


def ring(p, r, color, width, dash=None):
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}"{extra}/>')


def rect(x, y, w, h, color, opacity):
    return (f'  <rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{h:.1f}" rx="4" fill="{color}" '
            f'fill-opacity="{opacity}" stroke="{color}" stroke-opacity="0.55" stroke-width="1"/>')


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


MEDALS = [(1936, 2), (1950, 2), (1954, 2), (1958, 2), (1962, 2), (1966, 4), (1970, 4), (1974, 2), (1978, 4),
          (1982, 3), (1986, 3), (1990, 4), (1994, 4), (1998, 4), (2002, 2), (2006, 4), (2010, 4), (2014, 4),
          (2018, 4), (2022, 4), (2026, 4)]
DENS = [(1, 1.0), (2, math.pi / math.sqrt(12)), (3, math.pi / math.sqrt(18)), (8, math.pi ** 4 / 384),
        (24, math.pi ** 12 / math.factorial(12))]


def is_prime(n):
    return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def ball(n, r):
    return math.pi ** (n / 2) / math.gamma(n / 2 + 1) * r ** n


def checks():
    assert len(MEDALS) == 21 and sum(c for _, c in MEDALS) == 68
    r = 1.7
    assert close(4 / 3 * math.pi * r ** 3, 2 / 3 * math.pi * r ** 2 * 2 * r)
    assert close(4 * math.pi * r ** 2, 2 / 3 * (2 * math.pi * r ** 2 + 2 * math.pi * r * 2 * r))
    assert close(ball(2, 0.5) / (math.sqrt(3) / 2), DENS[1][1])
    assert close(ball(3, 0.5) / (1 / math.sqrt(2)), DENS[2][1])      # face-centred cubic, cell volume 1/sqrt 2
    assert close(ball(8, 1 / math.sqrt(2)), DENS[3][1]) and close(ball(8, 1), math.pi ** 4 / 24)
    assert close(ball(24, 1), DENS[4][1])
    print('densities', [round(d, 6) for _, d in DENS])
    assert round(DENS[1][1], 4) == 0.9069 and round(DENS[2][1], 4) == 0.7405
    assert round(DENS[3][1], 4) == 0.2537 and round(DENS[4][1], 6) == 0.001930
    assert all(is_prime(5 + 6 * k) for k in range(5)) and not is_prime(35)
    assert all(is_prime(7 + 30 * k) for k in range(6)) and not is_prime(187)
    v = lambda t: t + t ** 3 - t ** 4
    assert v(1) == 1 and v(-1) == -3 and v(2) == -6 and close(v(0.5), 0.5625)
    assert close(4 * math.pi ** 2 / 48, math.pi ** 2 / 12)
    print('pi^2/12 =', round(math.pi ** 2 / 12, 4))


def medals(lang):
    en = lang == 'en'
    b = [text(270, 30, 'Fields medals at each congress, 1936–2026' if en else
              'Филдсове медаље по конгресима, 1936–2026', WHITE, 14, 'middle', True)]
    x0, x1, yb, h = 46, 500, 262, 34
    step = (x1 - x0) / len(MEDALS)
    b.append(line((x0 - 6, yb), (x1 + 6, yb), GREY, 1))
    total, pts = 0, []
    for i, (year, c) in enumerate(MEDALS):
        x = x0 + i * step
        b.append(rect(x + 3, yb - c * h, step - 6, c * h, GOLD, 0.35))
        b.append(text(x + step / 2, yb - c * h - 5, str(c), GOLD, 10, 'middle'))
        b.append(text(x + step / 2, yb + 14, "'" + str(year)[2:], GREY, 9, 'middle'))
        total += c
        pts.append((x + step / 2, yb - total * (200 / 68)))
    for p, q in zip(pts, pts[1:]):
        b.append(line(p, q, PINK, 1.6))
    for p in pts:
        b.append(dot(p, 2.2, PINK))
    b.append(text(pts[-1][0] + 6, pts[-1][1] - 6, '68', PINK, 12, 'middle', True))
    b.append(text(60, 62, 'running total' if en else 'збир до тог конгреса', PINK, 11))
    b.append(text(60, 78, 'medals of one congress' if en else 'медаље једног конгреса', GOLD, 11))
    b.append(text(270, 300, 'no congress between 1936 and 1950' if en else
                  'између 1936. и 1950. није било конгреса', GREY, 11, 'middle'))
    return b


def packing(lang):
    en = lang == 'en'
    b = [text(270, 30, 'The densest packing of equal balls, where it is proved' if en else
              'Најгушће паковање једнаких лопти, где је доказано', WHITE, 14, 'middle', True)]
    yt, yb = 70, 262                      # density 1 at yt, density 10^-3 at yb
    Y = lambda d: yt + (yb - yt) * (-math.log10(d) / 3)
    for k in range(4):
        y = Y(10 ** -k)
        b.append(line((70, y), (510, y), GREY, 0.6, '3 4', 0.6))
        lab = '1' if k == 0 else '10^{−%d}' % k
        b.append(text(62, y + 4, lab, GREY, 10, 'end'))
    names = {1: ('line', 'права'), 2: ('hexagons', 'шестоуглови'), 3: ('cannonballs', 'ђулад'),
             8: ('E_{8}', 'E_{8}'), 24: ('Leech', 'Личова решетка')}
    colors = {1: GREY, 2: BLUE, 3: BLUE, 8: PINK, 24: PURPLE}
    for i, (n, d) in enumerate(DENS):
        x = 100 + i * 86
        y = Y(d)
        b.append(rect(x - 20, y, 40, yb + 6 - y, colors[n], 0.35))
        val = ('%.4f' % d) if n < 24 else ('%.5f' % d)
        if not en:
            val = val.replace('.', ',')
        b.append(text(x, y - 7, val if n > 1 else '1', colors[n], 11, 'middle', True))
        b.append(text(x, yb + 22, 'n = %d' % n, WHITE, 11, 'middle'))
        b.append(text(x, yb + 38, names[n][0 if en else 1], GREY, 10, 'middle'))
    return b


def inside(body):
    for m in re.finditer(r'<text x="([\d.]+)" y="([\d.]+)"[^>]*font-size="(\d+)"([^>]*)>(.*?)</text>', '\n'.join(body)):
        x, y, size = float(m.group(1)), float(m.group(2)), int(m.group(3))
        plain = re.sub(r'<[^>]+>', '', m.group(5))
        w = 0.6 * size * len(plain)
        a = m.group(4)
        lo, hi = (x - w / 2, x + w / 2) if 'middle' in a else (x - w, x) if 'end' in a else (x, x + w)
        assert lo >= 2 and hi <= 538 and 12 <= y <= 314, (plain, lo, hi, y)


checks()
for lang in ('en', 'sr'):
    for name, fn in (('medals_by_congress', medals), ('packing_density', packing)):
        body = fn(lang)
        inside(body)
        write(name, lang, body)
print('all checks passed')
