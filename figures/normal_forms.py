#!/usr/bin/env python3
"""Figures of lesson `normal_forms_jordan_schur` (normal forms).

  three_forms      the matrix A of §1.E, its Schur form T = UᵀAU and its Jordan form J = P⁻¹AP,
                      computed with exact fractions; the sums of the squares of the entries
  block_splitting  the eigenvalues of a Jordan block with ε in the corner: the eight roots for
                      n = 8, ε = 10⁻⁸, and the radius ε^(1/n) against n for ε = 10⁻¹⁶

Usage: python3 figures/normal_forms.py <out_dir>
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


# ---------------------------------------------------------------- exact matrices

def mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]


def tr(X):
    return [list(r) for r in zip(*X)]


def frob(X):
    return sum(x * x for r in X for x in r)


def inv3(M):
    """Inverse of a 3×3 matrix of fractions by the adjugate."""
    (a, b, c), (d, e, f), (g, h, i) = M
    det = a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
    adj = [[e * i - f * h, c * h - b * i, b * f - c * e],
           [f * g - d * i, a * i - c * g, c * d - a * f],
           [d * h - e * g, b * g - a * h, a * e - b * d]]
    return [[x / det for x in r] for r in adj], det


def forms():
    A = [[Fr(x) for x in r] for r in [[2, 1, -1], [2, 2, -1], [2, 0, 1]]]
    U = [[Fr(x, 3) for x in r] for r in [[1, 2, 2], [2, 1, -2], [2, -2, 1]]]
    P = [[Fr(x) for x in r] for r in [[1, 1, 0], [2, 1, 1], [2, 0, 1]]]
    one = [[Fr(int(i == j)) for j in range(3)] for i in range(3)]
    assert mul(tr(U), U) == one
    T = mul(mul(tr(U), A), U)
    Pinv, det = inv3(P)
    assert det == 1
    J = mul(mul(Pinv, A), P)
    assert T == [[2, 3, 1], [0, 2, -1], [0, 0, 1]], T
    assert J == [[2, 1, 0], [0, 2, 0], [0, 0, 1]], J
    assert frob(A) == frob(T) == 20 and frob(J) == 10
    # no diagonal form: (A - 2)(A - 1) is not zero and its square is zero
    A2 = [[A[i][j] - 2 * one[i][j] for j in range(3)] for i in range(3)]
    A1 = [[A[i][j] - one[i][j] for j in range(3)] for i in range(3)]
    N = mul(A2, A1)
    zero = [[Fr(0)] * 3 for _ in range(3)]
    assert N != zero and mul(N, N) == zero
    S = [[A[i][j] - N[i][j] for j in range(3)] for i in range(3)]
    assert mul(S, N) == mul(N, S)
    assert mul(S, P) == mul(P, [[Fr(2), 0, 0], [0, Fr(2), 0], [0, 0, Fr(1)]])
    print('forms: T = UᵀAU and J = P⁻¹AP exact; squares 20, 20, 10; N² = 0, SN = NS')
    return A, T, J


def grid(x0, y0, M, cell=30):
    out = []
    for i in range(3):
        for j in range(3):
            v = M[i][j]
            x, y = x0 + j * cell, y0 + i * cell
            if v == 0:
                out.append(dot((x + cell / 2, y + cell / 2), 1.6, GREY))
                continue
            color = GOLD if i == j else (PINK if j > i else BLUE)
            out.append(rect(x + 2, y + 2, cell - 4, cell - 4, color, 0.16))
            out.append(text(x + cell / 2, y + cell / 2 + 4.5, str(v).replace('-', '−'), color, 13, 'middle', True))
    return out


def fig_forms(lang, A, T, J):
    L = {
        'en': dict(title='One matrix, three shapes', a='the matrix A', t='Schur: T = U^{T}AU', j='Jordan: J = P^{−1}AP',
                   ta='no diagonal form', tt='U orthogonal', tj='P not orthogonal',
                   sq='sum of squares', leg1='eigenvalues 2, 2, 1', leg2='above the diagonal: the shear',
                   leg3='below the diagonal'),
        'sr': dict(title='Једна матрица, три облика', a='матрица A', t='Шур: T = U^{T}AU', j='Жордан: J = P^{−1}AP',
                   ta='нема дијагоналну форму', tt='U ортогонална', tj='P није ортогонална',
                   sq='збир квадрата', leg1='сопствене вредности 2, 2, 1', leg2='изнад дијагонале: смицање',
                   leg3='испод дијагонале'),
    }[lang]
    b = [text(270, 30, L['title'], WHITE, 15, 'middle', True)]
    xs = [45, 225, 405]
    for x, M, head, sub, s in zip(xs, [A, T, J], [L['a'], L['t'], L['j']], [L['ta'], L['tt'], L['tj']], [20, 20, 10]):
        b.append(text(x + 45, 70, head, WHITE, 12.5, 'middle', True))
        b += grid(x, 84, M)
        b.append(text(x + 45, 196, f'{L["sq"]}: {s}', GREY, 11.5, 'middle'))
        b.append(text(x + 45, 214, sub, GREY, 11.5, 'middle'))
    b.append(line((157, 129), (203, 129), GREY, 1.2, opacity=0.7))
    b.append(line((337, 129), (383, 129), GREY, 1.2, opacity=0.7))
    y = 262
    b += [rect(60, y - 10, 12, 12, GOLD, 0.16), text(78, y, L['leg1'], GOLD, 11.5),
          rect(60, y + 10, 12, 12, PINK, 0.16), text(78, y + 20, L['leg2'], PINK, 11.5),
          rect(300, y - 10, 12, 12, BLUE, 0.16), text(318, y, L['leg3'], BLUE, 11.5)]
    write('three_forms', lang, b)


# ---------------------------------------------------------------- the perturbed block

def block_power(n, eps):
    """M_n(eps)^n computed by multiplication; it must be eps times the unit matrix."""
    M = [[0.0] * n for _ in range(n)]
    for i in range(n - 1):
        M[i][i + 1] = 1.0
    M[n - 1][0] = eps
    X = [[float(i == j) for j in range(n)] for i in range(n)]
    for _ in range(n):
        X = mul(X, M)
    return X


def splitting():
    n, eps = 8, 1e-8
    X = block_power(n, eps)
    assert all(abs(X[i][j] - (eps if i == j else 0.0)) < 1e-20 for i in range(n) for j in range(n))
    roots = [eps ** (1 / n) * cmath.exp(2j * math.pi * k / n) for k in range(n)]
    assert all(abs(z ** n - eps) < 1e-18 for z in roots)
    assert abs(abs(roots[0]) - 0.1) < 1e-12
    radii = {m: 1e-16 ** (1 / m) for m in (1, 2, 4, 8, 16)}
    assert abs(radii[16] - 0.1) < 1e-12 and abs(radii[2] - 1e-8) < 1e-20
    print('splitting: M⁸ = ε·1; eight roots of radius 0.1; ε = 1e-16, n = 16 gives 0.1')
    return roots, radii


def fig_splitting(lang, roots, radii):
    L = {
        'en': dict(title='A Jordan block with ε in the corner', left='n = 8, ε = 10^{−8}', r='radius 0.1',
                   zero='ε = 0: one eigenvalue', right='ε = 10^{−16}: radius ε^{1/n}', n='order n of the block',
                   re='Re λ', im='Im λ'),
        'sr': dict(title='Жорданов блок са ε у углу', left='n = 8, ε = 10^{−8}', r='полупречник 0,1',
                   zero='ε = 0: једна сопствена вредност', right='ε = 10^{−16}: полупречник ε^{1/n}',
                   n='ред блока n', re='Re λ', im='Im λ'),
    }[lang]
    b = [text(270, 30, L['title'], WHITE, 15, 'middle', True)]
    cx, cy, R = 140, 170, 78
    b += [line((cx - 105, cy), (cx + 105, cy), GREY, 1, opacity=0.6), line((cx, cy - 100), (cx, cy + 100), GREY, 1, opacity=0.6),
          ring((cx, cy), R, PINK, 1, dash='4 4')]
    for z in roots:
        b.append(dot((cx + R * z.real / 0.1, cy - R * z.imag / 0.1), 4.5, PINK))
    b += [dot((cx, cy), 4.5, GOLD),
          text(cx + 110, cy + 14, L['re'], GREY, 11, 'end'), text(cx + 6, cy - 92, L['im'], GREY, 11),
          text(cx, 58, L['left'], WHITE, 12.5, 'middle', True),
          text(cx + R * 0.74 + 6, cy - R * 0.74 - 8, L['r'], PINK, 11.5),
          text(cx, 296, L['zero'], GOLD, 11.5, 'middle')]
    # right panel: log10 of the radius against n
    x0, x1, y0, y1 = 315, 505, 250, 90
    px = lambda n: x0 + (x1 - x0) * (n - 1) / 15
    py = lambda lg: y0 + (y1 - y0) * (lg + 16) / 16
    b += [line((x0, y0), (x1, y0), GREY, 1, opacity=0.6), line((x0, y0), (x0, y1 - 8), GREY, 1, opacity=0.6),
          text((x0 + x1) / 2, 58, L['right'], WHITE, 12.5, 'middle', True)]
    for lg in (-16, -8, -4, -2, 0):
        b.append(line((x0 - 3, py(lg)), (x1, py(lg)), GREY, 0.6, dash='2 5', opacity=0.5))
        lab = '1' if lg == 0 else f'10^{{−{-lg}}}'
        b.append(text(x0 - 7, py(lg) + 4, lab, GREY, 10.5, 'end'))
    pts = [(px(n), py(math.log10(1e-16 ** (1 / n)))) for n in range(1, 17)]
    b.append('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
             + f'" fill="none" stroke="{BLUE}" stroke-width="1.2" stroke-opacity="0.6"/>')
    for n, (x, y) in zip(range(1, 17), pts):
        b.append(dot((x, y), 3.6 if n in radii else 2.2, BLUE))
    for n in (1, 2, 4, 8, 16):
        b.append(text(px(n), y0 + 15, str(n), GREY, 10.5, 'middle'))
    b.append(text((x0 + x1) / 2, y0 + 34, L['n'], GREY, 11.5, 'middle'))
    write('block_splitting', lang, b)


def main():
    A, T, J = forms()
    roots, radii = splitting()
    for lang in ('en', 'sr'):
        fig_forms(lang, A, T, J)
        fig_splitting(lang, roots, radii)
    print('all checks passed')


if __name__ == '__main__':
    main()
