#!/usr/bin/env python3
"""Figures of lesson `linear_systems_matrix_exponential` (linear systems and the exponential of a matrix).

  phase_portraits  the flows e^{tA} of the three trace-free generators (K = 1, 0, −1): circles,
                      parallel lines, hyperbolas, computed from the closed formulas
  trace_det        the plane (trace, determinant) with the parabola of double roots and the
                      damped oscillator on it

The script also checks every number of the page: the 3×3 example against the series, Liouville's
formula, Rodrigues' formula for a helix, the transport along a parallel, damping, the transient.

Usage: python3 figures/matrix_exponential.py <out_dir>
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



def mul(X, Y):
    return [[sum(X[i][k] * Y[k][j] for k in range(len(Y))) for j in range(len(Y[0]))] for i in range(len(X))]


def expm(A, t, terms=60):
    """The series of e^{tA}, summed directly."""
    n = len(A)
    X = [[float(i == j) for j in range(n)] for i in range(n)]
    S = [r[:] for r in X]
    for k in range(1, terms):
        X = [[sum(X[i][m] * A[m][j] for m in range(n)) * t / k for j in range(n)] for i in range(n)]
        S = [[S[i][j] + X[i][j] for j in range(n)] for i in range(n)]
    return S


def det3(M):
    (a, b, c), (d, e, f), (g, h, i) = M
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(b))


def checks():
    # the 3×3 example of §2.D against the series
    A = [[2, 1, -1], [2, 2, -1], [2, 0, 1]]
    for t in (0.0, 0.3, 1.0):
        e2, e1 = math.exp(2 * t), math.exp(t)
        F = [[e2 * 1, e2 * t, -e2 * t],
             [2 * e2 - 2 * e1, e2 * (2 * t - 1) + 2 * e1, e2 * (1 - 2 * t) - e1],
             [2 * e2 - 2 * e1, e2 * (2 * t - 2) + 2 * e1, e2 * (2 - 2 * t) - e1]]
        S = expm(A, t)
        assert all(close(F[i][j], S[i][j], 1e-9) for i in range(3) for j in range(3)), t
        assert close(det3(S), math.exp(5 * t), 1e-8)
    S = expm(A, 1.0)
    col = [S[i][0] for i in range(3)]
    assert [round(x, 3) for x in col] == [7.389, 9.342, 9.342], col
    assert round(math.exp(5), 2) == 148.41
    # the cat map against e^{X+Y}
    assert round(2 * math.cosh(1), 3) == 3.086
    # two real roots
    t = 0.7
    S = expm([[0, 1], [-2, -3]], t)
    a, b = math.exp(-t), math.exp(-2 * t)
    assert all(close(x, y) for x, y in zip(S[0] + S[1], [2 * a - b, a - b, -2 * a + 2 * b, -a + 2 * b]))
    # transport along the parallel at 60° and 45°
    assert close(2 * math.pi * math.cos(math.radians(60)), math.pi)
    assert round(2 * math.pi * math.cos(math.radians(45)), 3) == 4.443
    assert round(2 * math.pi * (1 - math.cos(math.radians(45))), 3) == 1.840
    # the helix: Rodrigues against the series, and the period
    k = tau = 0.5
    w = math.hypot(k, tau)
    assert round(2 * math.pi / w, 3) == 8.886 == round(2 * math.pi * math.sqrt(2), 3)
    Af = [[0, k, 0], [-k, 0, tau], [0, -tau, 0]]
    s = 1.7
    A2 = mul(Af, Af)
    R = [[float(i == j) + math.sin(w * s) / w * Af[i][j] + (1 - math.cos(w * s)) / w ** 2 * A2[i][j]
          for j in range(3)] for i in range(3)]
    S = expm(Af, s)
    assert all(close(R[i][j], S[i][j]) for i in range(3) for j in range(3))
    # critical damping and the transient
    assert round(3 * math.exp(-2), 3) == 0.406
    S = expm([[-1, 10], [0, -2]], math.log(2))
    assert close(S[0][1], 2.5) and round(math.log(2), 3) == 0.693
    S = expm([[0, 1], [-4, -4]], 1.0)          # ω = 2, critical
    assert close(S[0][0], 3 * math.exp(-2)) and close(S[0][1], math.exp(-2))
    # the pendulum
    r = math.sqrt(9.81)
    assert round(r, 2) == 3.13 and round(math.log(2) / r, 2) == 0.22 and round(2 * math.pi / r, 1) == 2.0
    # resonance: x = t sin 2t / 4 at t = 10 has the envelope 2.5
    assert 10 / 4 == 2.5
    assert round(math.exp(-3), 4) == 0.0498
    # a saddle
    assert sorted([(-3 + 7) / 2, (-3 - 7) / 2]) == [-5, 2]
    print('checks: 3×3 example against the series, Liouville, Rodrigues, transport, damping, transient, pendulum')


def flow(K, p, t):
    """e^{tA} p for the trace-free generators of the three geometries."""
    x, y = p
    if K == 1:
        c, s = math.cos(t), math.sin(t)
        return (c * x - s * y, s * x + c * y)
    if K == 0:
        return (x + t * y, y)
    c, s = math.cosh(t), math.sinh(t)
    return (c * x + s * y, s * x + c * y)


def clip_path(pts, cx, cy, R, scale, color, width=1.4):
    out, cur = [], []
    for x, y in pts:
        if abs(x) <= R and abs(y) <= R:
            cur.append((cx + scale * x, cy - scale * y))
        else:
            if len(cur) > 1:
                out.append(cur)
            cur = []
    if len(cur) > 1:
        out.append(cur)
    return ['  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in seg)
            + f'" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"/>' for seg in out]


def head(p, q, color, size=5.0):
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    if n == 0:
        return ''
    ux, uy = dx / n, dy / n
    b = (q[0] - size * ux, q[1] - size * uy)
    l = (b[0] - 0.5 * size * uy, b[1] + 0.5 * size * ux)
    r = (b[0] + 0.5 * size * uy, b[1] - 0.5 * size * ux)
    return (f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {l[0]:.2f} {l[1]:.2f} L {r[0]:.2f} {r[1]:.2f} Z" '
            f'fill="{color}" stroke="none"/>')


def fig_portraits(lang):
    L = {
        'en': dict(title='One formula, three flows: e^{tA} = c_{K}(t)·1 + s_{K}(t)·A',
                   names=['K = 1: rotation', 'K = 0: shear', 'K = −1: boost'],
                   subs=['circles', 'parallel lines', 'hyperbolas'],
                   foot='tr A = 0,  K = det A,  s_{K}″ + K s_{K} = 0'),
        'sr': dict(title='Једна формула, три тока: e^{tA} = c_{K}(t)·1 + s_{K}(t)·A',
                   names=['K = 1: ротација', 'K = 0: смицање', 'K = −1: буст'],
                   subs=['кругови', 'паралелне праве', 'хиперболе'],
                   foot='tr A = 0,  K = det A,  s_{K}″ + K s_{K} = 0'),
    }[lang]
    b = [text(270, 30, L['title'], WHITE, 14, 'middle', True)]
    cols = [PINK, GOLD, BLUE]
    starts = {
        1: [(r, 0.0) for r in (0.35, 0.7, 1.05)],
        0: [(0.0, y) for y in (-0.9, -0.5, 0.5, 0.9)],
        -1: [(0.0, 0.35), (0.0, 0.8), (0.0, -0.35), (0.0, -0.8), (0.35, 0.0), (0.8, 0.0), (-0.35, 0.0), (-0.8, 0.0)],
    }
    for k, (K, cx) in enumerate(zip((1, 0, -1), (100, 270, 440))):
        cy, R, scale = 165, 1.25, 56
        b.append(f'  <rect x="{cx - 72}" y="{cy - 72}" width="144" height="144" rx="10" fill="none" '
                 f'stroke="{GREY}" stroke-opacity="0.35" stroke-width="1"/>')
        b += [line((cx - 70, cy), (cx + 70, cy), GREY, 0.8, opacity=0.4), line((cx, cy - 70), (cx, cy + 70), GREY, 0.8, opacity=0.4)]
        for p in starts[K]:
            ts = [-3.2 + 6.4 * i / 400 for i in range(401)] if K != 1 else [2 * math.pi * i / 200 for i in range(201)]
            pts = [flow(K, p, t) for t in ts]
            # every orbit is a level set: check the invariant of the flow
            inv = (lambda q: q[0] ** 2 + q[1] ** 2) if K == 1 else ((lambda q: q[1]) if K == 0 else (lambda q: q[0] ** 2 - q[1] ** 2))
            assert all(abs(inv(q) - inv(p)) < 1e-9 * max(1.0, abs(inv(q)), q[0] ** 2 + q[1] ** 2) for q in pts)
            b += clip_path(pts, cx, cy, R, scale, cols[k])
            t0 = 0.0
            q0, q1 = flow(K, p, t0), flow(K, p, t0 + 0.12)
            P0 = (cx + scale * q0[0], cy - scale * q0[1])
            P1 = (cx + scale * q1[0], cy - scale * q1[1])
            b.append(head(P0, P1, cols[k]))
        if K == 0:
            b.append(line((cx - 70, cy), (cx + 70, cy), GOLD, 1.6, dash='2 4'))
        if K == -1:
            b += [line((cx - 68, cy + 68), (cx + 68, cy - 68), BLUE, 1, dash='4 4', opacity=0.7),
                  line((cx - 68, cy - 68), (cx + 68, cy + 68), BLUE, 1, dash='4 4', opacity=0.7)]
        b.append(text(cx, 80, L['names'][k], cols[k], 12.5, 'middle', True))
        b.append(text(cx, 258, L['subs'][k], GREY, 11.5, 'middle'))
    b.append(text(270, 296, L['foot'], WHITE, 12, 'middle'))
    write('phase_portraits', lang, b)


def fig_plane(lang):
    L = {
        'en': dict(title='The plane of the trace τ and the determinant δ', par='δ = τ^{2}/4: double root',
                   saddle='saddle', sn='stable node', un='unstable node', ss='stable spiral', us='unstable spiral',
                   centre='centre (τ = 0)', tau='τ = tr A', delta='δ = det A', crit='critical damping',
                   osc='x″ + 2γx′ + ω^{2}x = 0:  τ = −2γ,  δ = ω^{2}'),
        'sr': dict(title='Раван трага τ и детерминанте δ', par='δ = τ^{2}/4: двоструки корен',
                   saddle='седло', sn='стабилан чвор', un='нестабилан чвор', ss='стабилна спирала',
                   us='нестабилна спирала', centre='центар (τ = 0)', tau='τ = tr A', delta='δ = det A',
                   crit='критично пригушење', osc='x″ + 2γx′ + ω^{2}x = 0:  τ = −2γ,  δ = ω^{2}'),
    }[lang]
    b = [text(270, 30, L['title'], WHITE, 15, 'middle', True)]
    cx, cy, sx, sy = 270, 205, 52, 36          # τ in [-4, 4], δ in [-2, 4.2]
    X = lambda tau: cx + sx * tau
    Y = lambda d: cy - sy * d
    b += [line((X(-4.3), Y(0)), (X(4.3), Y(0)), GREY, 1, opacity=0.7), line((X(0), Y(-2.1)), (X(0), Y(4.3)), GREY, 1, opacity=0.7)]
    pts = [(X(-4 + 8 * i / 200), Y((-4 + 8 * i / 200) ** 2 / 4)) for i in range(201)]
    b.append('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
             + f'" fill="none" stroke="{GOLD}" stroke-width="1.8"/>')
    b.append(line((X(0), Y(0)), (X(0), Y(4.2)), PURPLE, 2.2))
    b += [text(X(4.25), Y(0) + 16, L['tau'], GREY, 11, 'end'), text(X(0) - 7, Y(4.2) + 4, L['delta'], GREY, 11, 'end'),
          text(X(0), Y(-1.1), L['saddle'], PINK, 12.5, 'middle', True),
          text(X(-2.75), Y(0.55), L['sn'], BLUE, 11.5, 'middle'), text(X(2.75), Y(0.55), L['un'], BLUE, 11.5, 'middle'),
          text(X(-1.35), Y(3.0), L['ss'], WHITE, 11.5, 'middle'), text(X(1.45), Y(3.0), L['us'], WHITE, 11.5, 'middle'),
          text(X(0) + 7, Y(3.55), L['centre'], PURPLE, 11),
          text(X(2.0), Y(4.0), L['par'], GOLD, 11, 'middle')]
    # the damped oscillator with ω = 1.5: the points γ = 0.75 (spiral), 1.5 (critical), 1.9 (node)
    om = 1.5
    for g, col in ((0.75, WHITE), (1.5, GOLD), (1.9, BLUE)):
        tau, d = -2 * g, om ** 2
        K = d - tau ** 2 / 4
        assert (K > 0) == (g < om) and (abs(K) < 1e-12) == (g == om)
        b.append(dot((X(tau), Y(d)), 4, col))
    b.append(line((X(-3.8), Y(om ** 2)), (X(0), Y(om ** 2)), GREY, 0.8, dash='3 4', opacity=0.7))
    b.append(text(X(-3.0) + 8, Y(om ** 2) - 9, L['crit'], GOLD, 10.5))
    b.append(text(270, 302, L['osc'], GREY, 11, 'middle'))
    write('trace_det', lang, b)


def main():
    checks()
    for lang in ('en', 'sr'):
        fig_portraits(lang)
        fig_plane(lang)
    print('all checks passed')


if __name__ == '__main__':
    main()
