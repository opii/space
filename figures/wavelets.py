#!/usr/bin/env python3
"""Figures of lesson `wavelets_time_scale` (wavelets: time and scale).

  wavelets_time_frequency  four tilings of the time-frequency plane by sixteen boxes of equal area:
                           samples, Fourier, a window (Gabor), wavelets
  wavelets_scaling_function  left: Daubechies' scaling function and wavelet with four coefficients,
                           computed exactly at dyadic points from the scaling equation, next to
                           Haar's box; right: a signal of 256 samples made of straight pieces with a
                           jump and a corner, and its Daubechies wavelet coefficients on five scales,
                           which vanish except above the jump and the corner

The script also checks every number of the page: the Haar pyramid of eight numbers, the window of
10 ms, Daubechies' coefficients and the values of the scaling function, the Haar coefficients of a
ramp and of a step, the Mexican hat, its transform of a Gaussian and the reconstruction formula.

Usage: python3 figures/wavelets.py <out_dir>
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
W, H = 540, 320
LABELS = []

S2, S3 = math.sqrt(2), math.sqrt(3)
HD = [(1 + S3) / (4 * S2), (3 + S3) / (4 * S2), (3 - S3) / (4 * S2), (1 - S3) / (4 * S2)]   # the scaling filter
GD = [HD[3], -HD[2], HD[1], -HD[0]]                                                       # the wavelet filter
N_SIG, JUMP, KINK = 256, 77, 179       # the signal of the second figure: its length, its jump and its corner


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
    LABELS.append((x, y, s, size, anchor, bold))
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{color}" {F} font-size="{size}"{b}{a}>{rich(s, size)}</text>'


def line(p, q, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return (f'  <path d="M {p[0]:.2f} {p[1]:.2f} L {q[0]:.2f} {q[1]:.2f}" fill="none" stroke="{color}" '
            f'stroke-width="{width}" stroke-linecap="round"{extra}/>')


def dot(p, r, color):
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"/>'


def rect(x, y, w, h, color, fill_opacity=0.0, width=1.0, stroke_opacity=1.0):
    return (f'  <rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" fill="{color}" '
            f'fill-opacity="{fill_opacity:.3f}" stroke="{color}" stroke-width="{width}" '
            f'stroke-opacity="{stroke_opacity}"/>')


def poly(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return ('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
            + f'" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
              f'stroke-linejoin="round"{extra}/>')


def check_labels(name, lang):
    """Every label stays inside the viewBox (width estimated at 0.52 em per character, 0.56 em in bold)."""
    for x, y, s, size, anchor, bold in LABELS:
        plain = re.sub(r'[\^_]\{([^}]*)\}', r'\1', s)
        w = (0.56 if bold else 0.52) * size * len(plain)
        x0 = x - w if anchor == 'end' else (x - w / 2 if anchor == 'middle' else x)
        assert 4 <= x0 and x0 + w <= W - 4 and size <= y <= H - 4, (name, lang, s, x0, x0 + w, y)
    LABELS.clear()


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    check_labels(name, lang)
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def num(x, digits, lang):
    s = f'{x:.{digits}f}'.replace('-', '−')
    return s.replace('.', ',') if lang == 'sr' else s


def close(a, b, tol=1e-9):
    return abs(a - b) <= tol * max(1.0, abs(b))


# ---------------------------------------------------------------- the mathematics

def haar_step(v):
    n = len(v) // 2
    return ([(v[2 * k] + v[2 * k + 1]) / S2 for k in range(n)],
            [(v[2 * k] - v[2 * k + 1]) / S2 for k in range(n)])


def haar_inverse(s, d):
    out = []
    for a, b in zip(s, d):
        out += [(a + b) / S2, (a - b) / S2]
    return out


def daub_step(v):
    """One step of the periodic transform with Daubechies' four coefficients."""
    n = len(v)
    s = [sum(HD[m] * v[(2 * k + m) % n] for m in range(4)) for k in range(n // 2)]
    d = [sum(GD[m] * v[(2 * k + m) % n] for m in range(4)) for k in range(n // 2)]
    return s, d


def daub_inverse(s, d):
    n = 2 * len(s)
    v = [0.0] * n
    for k in range(len(s)):
        for m in range(4):
            v[(2 * k + m) % n] += HD[m] * s[k] + GD[m] * d[k]
    return v


def scaling_function(levels):
    """phi at the points i / 2^levels of [0, 3], exactly from phi(x) = sum c_k phi(2x - k)."""
    c = [S2 * h for h in HD]
    v = [0.0, (1 + S3) / 2, (1 - S3) / 2, 0.0]            # the values at 0, 1, 2, 3
    for m in range(1, levels + 1):
        half = 2 ** (m - 1)
        new = []
        for i in range(3 * 2 ** m + 1):
            tot = 0.0
            for k in range(4):
                j = i - k * half
                if 0 <= j < len(v):
                    tot += c[k] * v[j]
            new.append(tot)
        v = new
    return v


def wavelet_function(phi, levels):
    """psi(x) = c3 phi(2x) - c2 phi(2x - 1) + c1 phi(2x - 2) - c0 phi(2x - 3) at the points i / 2^levels."""
    c = [S2 * h for h in HD]
    g = [c[3], -c[2], c[1], -c[0]]
    step = 2 ** levels
    out = []
    for i in range(3 * step + 1):
        tot = 0.0
        for k in range(4):
            j = 2 * i - k * step
            if 0 <= j < len(phi):
                tot += g[k] * phi[j]
        out.append(tot)
    return out


def signal():
    """Straight pieces: a ramp, a jump at JUMP, a slow descent, a corner at KINK, the ramp again.
    The slopes agree across the ends, so the periodic signal has no other break."""
    v0 = 2 * (KINK - N_SIG) / N_SIG + (KINK - JUMP) / N_SIG
    out = []
    for n in range(N_SIG):
        if n < JUMP:
            out.append(2 * n / N_SIG)
        elif n < KINK:
            out.append(v0 - (n - JUMP) / N_SIG)
        else:
            out.append(2 * (n - N_SIG) / N_SIG)
    return out


def mexican(u):
    return (1 - u * u) * math.exp(-u * u / 2)


def midpoint(f, a, b, n):
    h = (b - a) / n
    return sum(f(a + (i + 0.5) * h) for i in range(n)) * h


def w_gauss(a, b):
    """The transform of e^{-x²/2} with the Mexican hat, in closed form."""
    q = 1 + a * a
    return math.sqrt(2 * math.pi) * a ** 2.5 * q ** -1.5 * (1 - b * b / q) * math.exp(-b * b / (2 * q))


def reconstruct(x0, a_min=1e-3, a_max=4000.0, na=700, nb=400):
    """(1/C) ∫∫ W(a, b) ψ_{a,b}(x0) da db / a², with C = π, on a logarithmic grid in a."""
    l0, l1 = math.log(a_min), math.log(a_max)
    dl = (l1 - l0) / na
    tot = 0.0
    for i in range(na):
        a = math.exp(l0 + (i + 0.5) * dl)
        B = 9 * math.sqrt(1 + a * a) + 9 * a
        db = 2 * B / nb
        sb = sum(w_gauss(a, -B + (j + 0.5) * db) * mexican((x0 + B - (j + 0.5) * db) / a) for j in range(nb)) * db
        tot += sb / math.sqrt(a) / (a * a) * a * dl
    return tot / math.pi


def checks():
    # ---- the Haar pyramid of eight numbers
    x = [4, 6, 10, 12, 8, 6, 5, 5]
    s1, d1 = haar_step(x)
    s2, d2 = haar_step(s1)
    s3, d3 = haar_step(s2)
    assert all(close(a, b * S2) for a, b in zip(s1, [5, 11, 7, 5])) and all(close(a, b * S2) for a, b in zip(d1, [-1, -1, 1, 0]))
    assert all(close(a, b) for a, b in zip(s2, [16, 12])) and all(close(a, b) for a, b in zip(d2, [-6, 2]))
    assert close(s3[0], 14 * S2) and close(d3[0], 2 * S2)
    assert round(14 * S2, 2) == 19.80 and round(2 * S2, 2) == 2.83 and round(S2, 3) == 1.414
    assert sum(v * v for v in x) == 446
    assert close(s3[0] ** 2, 392) and close(d3[0] ** 2, 8) and close(sum(v * v for v in d2), 40) and close(sum(v * v for v in d1), 6)
    assert 392 + 8 + 40 + 6 == 446 and sum(x) / 8 == 7 and close(s3[0], 7 * math.sqrt(8))
    back = haar_inverse(haar_inverse(haar_inverse(s3, d3), d2), d1)
    assert all(close(a, b) for a, b in zip(back, x))
    # keeping the four largest coefficients (14√2, −6, 2√2, 2) and dropping the four of level one
    approx = haar_inverse(haar_inverse(haar_inverse(s3, d3), d2), [0.0] * 4)
    assert all(close(a, b) for a, b in zip(approx, [5, 5, 11, 11, 7, 7, 5, 5]))
    assert close(sum((a - b) ** 2 for a, b in zip(approx, x)), 6) and round(100 * 6 / 446, 1) == 1.3 and round(100 * 440 / 446, 1) == 98.7
    # the count of the pyramid against N log₂ N
    assert sum(2 ** j for j in range(10)) == 1023 and 1024 * 10 == 10240 and 4 + 2 + 1 == 7
    # the Haar filter on the unit circle: |H|² = 1 + cos ω, |G|² = 1 − cos ω
    for om in (0.0, 0.7, math.pi / 2, 2.5, math.pi):
        Hh = abs((1 + complex(math.cos(om), -math.sin(om))) / S2) ** 2
        Gh = abs((1 - complex(math.cos(om), -math.sin(om))) / S2) ** 2
        assert close(Hh, 1 + math.cos(om)) and close(Gh, 1 - math.cos(om)) and close(Hh + Gh, 2)
    # ---- the window of 10 ms
    assert round(1 / (4 * math.pi * 0.010), 2) == 7.96 and round(1 / (4 * math.pi * 0.1), 2) == 0.80
    assert round(440 * (2 ** (1 / 12) - 1), 1) == 26.2 and round(55 * (2 ** (1 / 12) - 1), 2) == 3.27
    assert round(1000 / (4 * math.pi * 3.27), 1) == 24.3
    # ---- Daubechies' four coefficients
    assert [round(h, 4) for h in HD] == [0.4830, 0.8365, 0.2241, -0.1294]
    c = [S2 * h for h in HD]
    assert [round(v, 4) for v in c] == [0.6830, 1.1830, 0.3170, -0.1830]
    assert close(sum(HD), S2) and close(sum(h * h for h in HD), 1) and close(HD[0] * HD[2] + HD[1] * HD[3], 0, 1e-12)
    assert close(sum(GD), 0, 1e-12) and close(sum(m * GD[m] for m in range(4)), 0, 1e-12)
    assert close(sum(h * g for h, g in zip(HD, GD)), 0, 1e-12)
    assert close(HD[0] * HD[1] + HD[1] * HD[2] + HD[2] * HD[3], 9 / 16) and close(HD[0] * HD[3], -1 / 16)
    # the quadratic of the derivation: 8 c₃² − 4 c₃ − 1 = 0
    assert close(8 * c[3] ** 2 - 4 * c[3] - 1, 0, 1e-12) and close(c[3], (1 - S3) / 4) and round(S3, 3) == 1.732
    assert close(c[0], 0.5 - c[3]) and close(c[1], 1 - c[3]) and close(c[2], c[3] + 0.5)
    # the filter on the circle: |H(ω)|² = 1 + (9/8) cos ω − (1/8) cos 3ω = 2 cos⁴(ω/2) (1 + 2 sin²(ω/2))
    for om in (0.0, 0.4, 1.3, 2.2, math.pi):
        Hw = abs(sum(HD[m] * complex(math.cos(m * om), -math.sin(m * om)) for m in range(4))) ** 2
        y = math.sin(om / 2) ** 2
        assert close(Hw, 1 + 9 / 8 * math.cos(om) - math.cos(3 * om) / 8) and close(Hw, 2 * (1 - y) ** 2 * (1 + 2 * y))
        Hp = abs(sum(HD[m] * complex(math.cos(m * (om + math.pi)), -math.sin(m * (om + math.pi))) for m in range(4))) ** 2
        assert close(Hw + Hp, 2)
    # straight lines give no differences: the sequence 3, 5, 7, 9 and the sequence 0, 1, 2, 3
    assert close(sum(GD[m] * (3 + 2 * m) for m in range(4)), 0, 1e-12) and close(sum(GD[m] * m for m in range(4)), 0, 1e-12)
    q2 = sum(GD[m] * m * m for m in range(4))
    assert round(q2, 3) == -1.225 and close(q2, -math.sqrt(1.5))
    hs, hd = haar_step([3, 5, 7, 9])
    assert all(close(v, -S2) for v in hd)
    # the scaling function at the integers and the half-integers
    phi = scaling_function(7)
    P = lambda t: phi[round(t * 128)]
    assert close(P(1), (1 + S3) / 2) and close(P(2), (1 - S3) / 2) and round(P(1), 3) == 1.366 and round(P(2), 3) == -0.366
    assert close(P(0.5), (2 + S3) / 4) and close(P(1.5), 0, 1e-12) and close(P(2.5), (2 - S3) / 4)
    assert round(P(0.5), 3) == 0.933 and round(P(2.5), 3) == 0.067
    assert close(P(1), c[1] * P(1) + c[0] * P(2)) and close(P(2), c[3] * P(1) + c[2] * P(2))
    for i in range(128):                                     # the translates add up to 1 and reproduce x
        t = i / 128
        assert close(P(t) + P(t + 1) + P(t + 2), 1, 1e-9)
        assert close(sum((t + k) * P(t + k) for k in range(3)), (3 - S3) / 2, 1e-9)
    assert close(sum(phi) / 128, 1, 1e-9)                    # the integral (the end values vanish)
    psi = wavelet_function(phi, 7)
    assert close(sum(psi) / 128, 0, 1e-9) and close(sum(i / 128 * psi[i] for i in range(len(psi))) / 128, 0, 1e-9)
    assert max(phi) < 1.37 and round(max(phi), 3) == 1.366 and min(phi) > -0.37
    # ---- Haar coefficients of a ramp and of a step (cells [0, 2⁻ʲ) and a jump at the middle)
    for j in (2, 4, 6):
        h = 2.0 ** -j
        ramp = 2 ** (j / 2) * (midpoint(lambda t: t, 0, h / 2, 2000) - midpoint(lambda t: t, h / 2, h, 2000))
        jump = 2 ** (j / 2) * (0 - midpoint(lambda t: 1.0, h / 2, h, 2000))
        assert close(ramp, -2 ** (-1.5 * j) / 4) and close(jump, -2 ** (-0.5 * j) / 2)
    assert [2 ** (-1.5 * j) / 4 for j in (2, 4, 6)] == [1 / 32, 1 / 256, 1 / 2048]
    assert [2 ** (-0.5 * j) / 2 for j in (2, 4, 6)] == [1 / 4, 1 / 8, 1 / 16]
    # ---- the Mexican hat
    assert abs(midpoint(mexican, -12, 12, 20000)) < 1e-12
    assert abs(midpoint(lambda u: u * mexican(u), -12, 12, 20000)) < 1e-12
    assert close(midpoint(lambda u: mexican(u) ** 2, -12, 12, 20000), 0.75 * math.sqrt(math.pi), 1e-9)
    assert round(0.75 * math.sqrt(math.pi), 3) == 1.329
    hat = lambda w: math.sqrt(2 * math.pi) * w * w * math.exp(-w * w / 2)
    for w in (0.5, 1.0, S2, 2.0):
        assert close(midpoint(lambda u: mexican(u) * math.cos(w * u), -12, 12, 6000), hat(w), 1e-9)
    assert close(midpoint(lambda w: hat(w) ** 2 / w, 1e-12, 12, 40000), math.pi, 1e-7)       # the constant C
    assert round(hat(S2), 3) == 1.844                                                        # the peak, at ω = √2
    for a, b in ((0.1, 0.0), (1.0, 0.0), (0.5, 1.0), (2.0, 0.7)):
        direct = midpoint(lambda t: math.exp(-t * t / 2) * mexican((t - b) / a), -15, 15, 6000) / math.sqrt(a)
        assert close(direct, w_gauss(a, b), 1e-9)
    assert round(w_gauss(0.1, 0), 4) == 0.0078 and round(w_gauss(1, 0), 3) == 0.886 and close(w_gauss(1, 0), math.sqrt(math.pi) / 2)
    assert round(w_gauss(math.sqrt(5), 0), 3) == 1.275
    assert all(w_gauss(a, 0) <= w_gauss(math.sqrt(5), 0) + 1e-12 for a in (1.5, 2.0, 2.2, 2.3, 3.0, 5.0))
    assert round(w_gauss(0.01, 0) / w_gauss(0.02, 0), 3) == round(2 ** -2.5, 3) == 0.177
    r0, r1 = reconstruct(0.0), reconstruct(1.0)
    assert abs(r0 - 1) < 2e-3 and abs(r1 - math.exp(-0.5)) < 2e-3, (r0, r1)
    assert round(r0, 2) == 1.00 and round(r1, 2) == 0.61 and round(math.exp(-0.5), 4) == 0.6065
    # the transform of a unit step: W(a, b) = √a (b/a) e^{−b²/(2a²)}, largest at b = ±a
    for a in (1.0, 0.25, 1 / 16):
        for b in (-a, 0.3 * a, a, 2.5 * a):
            direct = midpoint(lambda t: mexican((t - b) / a), 0, b + 14 * a, 8000) / math.sqrt(a)
            assert close(direct, math.sqrt(a) * (b / a) * math.exp(-b * b / (2 * a * a)), 1e-5)
    assert [round(math.sqrt(a) * math.exp(-0.5), 3) for a in (1.0, 0.25, 1 / 16)] == [0.607, 0.303, 0.152]
    assert round(5 * math.exp(-12.5) * 1e5, 1) == 1.9                                        # five widths away
    # ---- the signal of the second figure and its transform
    sig = signal()
    assert close(sig[KINK - 1] - 1 / N_SIG, sig[KINK]) and close(sig[0] - 2 / N_SIG, sig[-1])   # continuous there
    jump = sig[JUMP] - (sig[JUMP - 1] + 2 / N_SIG)
    assert round(jump, 3) == -0.805
    levels, s = [], sig
    for _ in range(5):
        s, d = daub_step(s)
        levels.append(d)
    energy = sum(v * v for v in sig)
    assert close(sum(v * v for v in s) + sum(v * v for d in levels for v in d), energy)
    v = s
    for d in reversed(levels):
        v = daub_inverse(v, d)
    assert all(close(a, b, 1e-9) for a, b in zip(v, sig))
    live = []
    for lv, d in enumerate(levels, start=1):
        width = 3 * 2 ** lv - 2                    # the number of samples under one coefficient
        row = []
        for k, val in enumerate(d):
            cover = [(2 ** lv * k + i) % N_SIG for i in range(width)]
            # the break of the jump lies between JUMP − 1 and JUMP; the corner is the sample KINK − 1... KINK
            sees_jump = (JUMP - 1) in cover and JUMP in cover
            sees_kink = (KINK - 1) in cover and KINK in cover and (KINK + 0) in cover
            if not (sees_jump or sees_kink):
                assert abs(val) < 1e-12, (lv, k, val)
            row.append((val, sees_jump, sees_kink))
        live.append(row)
    # on every scale some coefficient above the jump and some above the corner is alive
    assert all(any(sj and abs(v) > 1e-3 for v, sj, sk in row) for row in live)
    assert all(any(sk and not sj and abs(v) > 1e-3 for v, sj, sk in row) for row in live)
    zero = sum(1 for row in live for v, sj, sk in row if abs(v) < 1e-12)
    total = sum(len(row) for row in live)
    assert total == 248 and zero == 222, (total, zero)
    # Haar on the same signal: every difference of the first scale sees the slope
    hs, hd = haar_step(sig)
    assert sum(1 for v in hd if abs(v) < 1e-12) == 0
    # ---- the remaining numbers of the text and the exercises
    assert round(7.96 * 2 * math.pi * 0.010, 3) == 0.500 and round(2 ** 2.5, 2) == 5.66
    e1, f1 = haar_step([3, 1, 4, 4])
    e2, f2 = haar_step(e1)
    assert close(e1[0], 2 * S2) and close(e1[1], 4 * S2) and close(f1[0], S2) and close(f1[1], 0)
    assert close(e2[0], 6) and close(f2[0], -2) and 9 + 1 + 16 + 16 == 42 == 36 + 4 + 2 + 0 and 6 / math.sqrt(4) == 3
    assert 2 ** 20 - 1 == 1048575 and 20 * 2 ** 20 == 20971520
    assert round(0.683 + 1.183 + 0.317 - 0.183, 3) == 2.000 and round(0.683 * 0.317, 4) == 0.2165 and round(1.183 * 0.183, 4) == 0.2165
    assert close(0.25 * (8 - 4), 1) and all(close(2.0 ** -j * (2.0 ** (j + 1) - 2.0 ** j), 1) for j in range(-3, 9))
    assert round(2 ** -2.5, 3) == 0.177 and close(3 * (1 / 3 + 1 / 2), 2.5)
    assert all(close(2.0 ** (j / 2) * 2.0 ** -j / 2, 2.0 ** (-j / 2 - 1)) for j in range(8))        # the height of a tent
    print('checks: Haar pyramid, window, Daubechies, scaling function, Haar coefficients, Mexican hat, '
          'reconstruction, the signal with a jump and a corner')
    return phi, psi, sig, live


# ---------------------------------------------------------------- figure 1

def tilings():
    """The boxes (t0, t1, f0, f1) of the four tilings of the unit square, sixteen each."""
    samples = [(k / 16, (k + 1) / 16, 0.0, 1.0) for k in range(16)]
    fourier = [(0.0, 1.0, k / 16, (k + 1) / 16) for k in range(16)]
    window = [(i / 4, (i + 1) / 4, k / 4, (k + 1) / 4) for i in range(4) for k in range(4)]
    wave = [(0.0, 1.0, 0.0, 1 / 16)]
    for j in range(4):                                  # the band [2^j/16, 2^{j+1}/16] holds 2^j boxes
        wave += [(k / 2 ** j, (k + 1) / 2 ** j, 2 ** j / 16, 2 ** (j + 1) / 16) for k in range(2 ** j)]
    for boxes in (samples, fourier, window, wave):
        assert len(boxes) == 16
        assert all(close((t1 - t0) * (f1 - f0), 1 / 16) for t0, t1, f0, f1 in boxes)
        assert close(sum((t1 - t0) * (f1 - f0) for t0, t1, f0, f1 in boxes), 1.0)
    # in the wavelet tiling the width in frequency over the middle frequency is the same on every band
    assert all(close((f1 - f0) / ((f0 + f1) / 2), 2 / 3) for t0, t1, f0, f1 in wave[1:])
    return samples, fourier, window, wave


def fig_tilings(lang):
    L = {
        'en': dict(title='Four ways to tile the time–frequency plane',
                   names=['samples', 'Fourier', 'window (Gabor)', 'wavelets'],
                   notes=['sharp in time', 'sharp in frequency', 'one shape of box', 'short when high'],
                   foot='sixteen boxes of equal area on every picture; one box is filled'),
        'sr': dict(title='Четири поплочавања равни време–фреквенција',
                   names=['одбирци', 'Фурије', 'прозор (Габор)', 'таласићи'],
                   notes=['оштро у времену', 'оштро у фреквенцији', 'један облик кутије', 'кратко кад је високо'],
                   foot='шеснаест кутија једнаке површине на свакој слици; једна је обојена'),
    }[lang]
    b = [text(270, 30, L['title'], WHITE, 14, 'middle', True)]
    side, top, gap, left = 112.0, 58.0, 14.0, 36.0
    colors = [WHITE, BLUE, GOLD, PINK]
    picks = [5, 11, 9, 11]                               # the filled box of each picture
    for i, boxes in enumerate(tilings()):
        x0 = left + i * (side + gap)
        col = colors[i]
        for n, (t0, t1, f0, f1) in enumerate(boxes):
            b.append(rect(x0 + side * t0, top + side * (1 - f1), side * (t1 - t0), side * (f1 - f0), col,
                          fill_opacity=0.55 if n == picks[i] else 0.06, width=0.9))
        b += [text(x0 + side / 2, top + side + 24, L['names'][i], col, 12, 'middle', True),
              text(x0 + side / 2, top + side + 41, L['notes'][i], GREY, 10.5, 'middle')]
    # the axes of the first picture
    b += [line((left - 10, top + side), (left - 10, top + 4), GREY, 0.9),
          line((left - 13, top + 10), (left - 10, top + 4), GREY, 0.9), line((left - 7, top + 10), (left - 10, top + 4), GREY, 0.9),
          text(left - 14, top + 2, 'ω', GREY, 12, 'end'),
          line((left, top + side + 8), (left + side - 4, top + side + 8), GREY, 0.9),
          line((left + side - 10, top + side + 5), (left + side - 4, top + side + 8), GREY, 0.9),
          line((left + side - 10, top + side + 11), (left + side - 4, top + side + 8), GREY, 0.9),
          text(left + side + 2, top + side + 12, 't', GREY, 12)]
    b.append(text(270, 262, 'Δt · Δω = const', WHITE, 13, 'middle'))
    b.append(text(270, 292, L['foot'], GREY, 11, 'middle'))
    write('wavelets_time_frequency', lang, b)


# ---------------------------------------------------------------- figure 2

def fig_scaling(lang, phi, psi, sig, live):
    L = {
        'en': dict(title='Four coefficients: two functions, and what they see',
                   phi='scaling function φ', haar='Haar', psi='wavelet ψ',
                   p1=f'φ(1) = {num((1 + S3) / 2, 3, lang)}', p2=f'φ(2) = {num((1 - S3) / 2, 3, lang)}',
                   sig='256 samples: straight pieces', jump='jump', kink='corner', scale='scale',
                   foot='coefficients: 222 of 248 are zero; the rest stand above the jump and the corner'),
        'sr': dict(title='Четири коефицијента: две функције и шта оне виде',
                   phi='функција скалирања φ', haar='Хар', psi='таласић ψ',
                   p1=f'φ(1) = {num((1 + S3) / 2, 3, lang)}', p2=f'φ(2) = {num((1 - S3) / 2, 3, lang)}',
                   sig='256 одбирака: праволинијски делови', jump='скок', kink='угао', scale='скала',
                   foot='коефицијенти: 222 од 248 су нула; остали стоје изнад скока и угла'),
    }[lang]
    b = [text(270, 28, L['title'], WHITE, 14, 'middle', True)]
    # ---- left: phi and psi on [0, 3]
    lx0, lx1 = 28.0, 178.0
    X = lambda t: lx0 + (lx1 - lx0) * t / 3.0
    yphi, uphi = 128.0, 46.0                              # the level 0 of phi and the height of 1
    Yp = lambda v: yphi - uphi * v
    b += [line((lx0, yphi), (lx1, yphi), GREY, 0.8, opacity=0.6)]
    for t in range(4):
        b += [line((X(t), yphi), (X(t), yphi + 3), GREY, 0.8), text(X(t), yphi + 14, str(t), GREY, 9.5, 'middle')]
    b.append(poly([(X(0), Yp(0)), (X(0), Yp(1)), (X(1), Yp(1)), (X(1), Yp(0))], GREY, 1.1, dash='4 3'))
    b.append(poly([(X(i / 128), Yp(v)) for i, v in enumerate(phi)], BLUE, 1.6))
    b += [dot((X(1), Yp(phi[128])), 2.6, WHITE), dot((X(2), Yp(phi[256])), 2.6, WHITE)]
    b += [text(lx0, 50, L['phi'], BLUE, 11, 'start', True),
          text(X(1) + 6, Yp(phi[128]) + 1, L['p1'], WHITE, 9.5), text(X(2) + 5, Yp(phi[256]) + 20, L['p2'], WHITE, 9.5),
          text(X(0.42), Yp(0.3), L['haar'], GREY, 9.5)]
    ypsi, upsi = 232.0, 26.0
    Ys = lambda v: ypsi - upsi * v
    b += [line((lx0, ypsi), (lx1, ypsi), GREY, 0.8, opacity=0.6)]
    for t in range(4):
        b += [line((X(t), ypsi), (X(t), ypsi + 3), GREY, 0.8)]
    b.append(poly([(X(i / 128), Ys(v)) for i, v in enumerate(psi)], PURPLE, 1.6))
    b.append(text(lx0, 180, L['psi'], PURPLE, 11, 'start', True))
    assert max(psi) * upsi < 52 and -min(psi) * upsi < 44
    # ---- right: the signal and the coefficients
    rx0, rx1 = 232.0, 520.0
    T = lambda n: rx0 + (rx1 - rx0) * n / N_SIG
    ysig, usig = 86.0, 42.0
    Yg = lambda v: ysig - usig * v
    b.append(line((rx0, ysig), (rx1, ysig), GREY, 0.7, opacity=0.5))
    b.append(poly([(T(n + 0.5), Yg(v)) for n, v in enumerate(sig[:JUMP])], WHITE, 1.5))
    b.append(poly([(T(n + 0.5), Yg(sig[n])) for n in range(JUMP, N_SIG)], WHITE, 1.5))
    b.append(text(rx0, 50, L['sig'], WHITE, 11, 'start', True))
    rows_top, row_h = 130.0, 26.0
    xj, xk = T(JUMP), T(KINK)
    b += [line((xj, Yg(sig[JUMP - 1])), (xj, rows_top + 5 * row_h), PINK, 0.9, dash='2 4'),
          line((xk, Yg(sig[KINK])), (xk, rows_top + 5 * row_h), GOLD, 0.9, dash='2 4'),
          text(xj + 5, Yg(sig[JUMP - 1]) + 4, L['jump'], PINK, 10.5), text(xk - 5, Yg(sig[KINK]) + 13, L['kink'], GOLD, 10.5, 'end')]
    big = max(abs(v) for row in live for v, sj, sk in row)
    for lv, row in enumerate(live, start=1):
        y = rows_top + (lv - 1) * row_h
        w = (rx1 - rx0) * 2 ** lv / N_SIG
        b.append(text(rx0 - 6, y + row_h / 2 + 4, str(2 ** lv), GREY, 10, 'end'))
        b.append(f'  <rect x="{rx0:.2f}" y="{y:.2f}" width="{rx1 - rx0:.2f}" height="{row_h - 4:.2f}" fill="none" '
                 f'stroke="{GREY}" stroke-width="0.6" stroke-opacity="0.5"/>')
        for k, (val, sj, sk) in enumerate(row):
            if abs(val) < 1e-12:
                continue
            # the coefficient k covers the samples 2^lv k … 2^lv k + 3·2^lv − 3: it is drawn at the middle cell
            centre = (2 ** lv * k + (3 * 2 ** lv - 2) / 2) % N_SIG
            xc = T(centre)
            col = PINK if sj else GOLD
            op = (abs(val) / big) ** 0.4
            b.append(f'  <rect x="{max(rx0, xc - w / 2):.2f}" y="{y + 1:.2f}" width="{min(rx1, xc + w / 2) - max(rx0, xc - w / 2):.2f}" '
                     f'height="{row_h - 6:.2f}" fill="{col}" fill-opacity="{op:.3f}" stroke="none"/>')
    b.append(text(rx0 - 6, rows_top - 6, L['scale'], GREY, 10, 'end'))
    b.append(text(270, 302, L['foot'], GREY, 10.5, 'middle'))
    write('wavelets_scaling_function', lang, b)


def main():
    phi, psi, sig, live = checks()
    for lang in ('en', 'sr'):
        fig_tilings(lang)
        fig_scaling(lang, phi, psi, sig, live)
    print('all checks passed')


if __name__ == '__main__':
    main()
