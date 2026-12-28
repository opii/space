#!/usr/bin/env python3
"""Figures of lesson `discrete_fourier_fft` (the discrete Fourier transform, the FFT and sampling).

  dft_aliasing      a tone of 5 kHz and a tone of 3 kHz with the samples taken 8000 times a second,
                    through which both pass; below, the axis of frequencies folded at the half rate
  dft_chord_filter  a chord of two tones (440 Hz and 660 Hz), its spectrum computed by the transform
                    of 400 points, and the signal after the two bins of the second tone are set to zero

The script also checks every number of the page: the tone of 440 Hz on and off a bin, leakage with
the rectangular and the Hann window, aliasing, the rate of the compact disc, the moving average, the
recursive filter, the chord, the product through the transform modulo 17, the ring of atoms, the
grating, the Gauss sums, the Riemann sum of the Gaussian and the exercises.

Usage: python3 figures/discrete_fourier.py <out_dir>
"""
import cmath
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
LABELS = []          # (x, y, string, size, anchor, bold) for the check of the viewBox

FS = 8000            # samples a second, in both figures
N_CHORD = 400        # points of the transform of the chord: bins of 20 Hz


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


def poly(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return ('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
            + f'" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
              f'stroke-linejoin="round"{extra}/>')


def head(p, q, color, size=6.0):
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    ux, uy = dx / n, dy / n
    b = (q[0] - size * ux, q[1] - size * uy)
    l = (b[0] - 0.5 * size * uy, b[1] + 0.5 * size * ux)
    r = (b[0] + 0.5 * size * uy, b[1] - 0.5 * size * ux)
    return (f'  <path d="M {q[0]:.2f} {q[1]:.2f} L {l[0]:.2f} {l[1]:.2f} L {r[0]:.2f} {r[1]:.2f} Z" '
            f'fill="{color}" stroke="none"/>')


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
    s = f'{x:.{digits}f}'
    return s.replace('.', ',') if lang == 'sr' else s


# ---------------------------------------------------------------- the mathematics
def close(a, b, tol=1e-9):
    return abs(a - b) <= tol


def dft(x):
    """X_k = ∑ x_n e^{-2πikn/N}, straight from the definition."""
    n = len(x)
    return [sum(x[j] * cmath.exp(-2j * math.pi * k * j / n) for j in range(n)) for k in range(n)]


def idft(X):
    n = len(X)
    return [sum(X[k] * cmath.exp(2j * math.pi * k * j / n) for k in range(n)) / n for j in range(n)]


def fft(x):
    """The recursion of Cooley and Tukey for a power of two: even terms, odd terms, one butterfly."""
    n = len(x)
    if n == 1:
        return list(x)
    even, odd = fft(x[0::2]), fft(x[1::2])
    out = [0j] * n
    for k in range(n // 2):
        t = cmath.exp(-2j * math.pi * k / n) * odd[k]
        out[k], out[k + n // 2] = even[k] + t, even[k] - t
    return out


def ntt(w, x, p=17):
    n = len(x)
    return [sum(x[j] * pow(w, k * j, p) for j in range(n)) % p for k in range(n)]


def movavg(M, f, fs):
    w = 2 * math.pi * f / fs
    return math.sin(M * w / 2) / (M * math.sin(w / 2))


def recursive(a, f, fs):
    w = 2 * math.pi * f / fs
    return (1 - a) / math.sqrt(1 - 2 * a * math.cos(w) + a * a)


def chord(n):
    return math.sin(2 * math.pi * 440 * n / FS) + 0.6 * math.sin(2 * math.pi * 660 * n / FS)


def checks():
    # roots of unity, orthogonality, inversion, Parseval, F^4 = 1 (N = 12)
    n = 12
    z = cmath.exp(2j * math.pi / n)
    assert close(abs(sum(z ** k for k in range(n))), 0.0)
    for j in range(n):
        for k in range(n):
            s = sum(z ** (j * m) * z ** (-k * m) for m in range(n))
            assert close(abs(s - (n if j == k else 0)), 0.0, 1e-9)
    x = [complex(math.sin(1.7 * k) + 0.3 * k, math.cos(0.9 * k * k)) for k in range(n)]
    X = dft(x)
    assert all(close(abs(a - b), 0.0, 1e-9) for a, b in zip(idft(X), x))
    assert close(sum(abs(v) ** 2 for v in X), n * sum(abs(v) ** 2 for v in x), 1e-8)
    y = x
    for _ in range(4):
        y = [v / math.sqrt(n) for v in dft(y)]
    assert all(close(abs(a - b), 0.0, 1e-9) for a, b in zip(y, x))
    twice = [v / n for v in dft(dft(x))]
    assert all(close(abs(twice[k] - x[(-k) % n]), 0.0, 1e-9) for k in range(n))
    # the transform of four points: (1, 2, 0, -1)
    X4 = dft([1, 2, 0, -1])
    want = [2, 1 - 3j, 0, 1 + 3j]
    assert all(close(abs(a - b), 0.0) for a, b in zip(X4, want))
    assert close(sum(abs(v) ** 2 for v in X4), 4 * (1 + 4 + 0 + 1)) and 4 + 10 + 0 + 10 == 24
    # a circulant matrix: the ring of six atoms, eigenvalues 4 sin²(πk/6)
    n = 6
    c = [2, -1, 0, 0, 0, -1]
    for k in range(n):
        psi = [cmath.exp(2j * math.pi * k * j / n) for j in range(n)]
        Cpsi = [sum(c[(i - j) % n] * psi[j] for j in range(n)) for i in range(n)]
        lam = 4 * math.sin(math.pi * k / n) ** 2
        assert all(close(abs(Cpsi[i] - lam * psi[i]), 0.0) for i in range(n))
        assert close(lam, sum(c[m] * cmath.exp(-2j * math.pi * k * m / n) for m in range(n)).real)
    assert [round(2 * math.sin(math.pi * k / 6), 3) for k in range(6)] == [0.0, 1.0, 1.732, 2.0, 1.732, 1.0]
    # cyclic convolution against the product of the transforms
    v, w = [1.0, 2.0, 0.0, -1.0, 3.0, 0.5], [0.5, -1.0, 2.0, 0.0, 1.0, 1.5]
    conv = [sum(v[(i - j) % n] * w[j] for j in range(n)) for i in range(n)]
    assert all(close(abs(a - b * d), 0.0) for a, b, d in zip(dft(conv), dft(v), dft(w)))
    # the recursion against the definition, and the count of operations
    x = [complex(math.sin(0.37 * k * k), math.cos(1.1 * k)) for k in range(64)]
    assert all(close(abs(a - b), 0.0, 1e-9) for a, b in zip(fft(x), dft(x)))
    cost = lambda m: 0 if m == 0 else 2 * cost(m - 1) + 2 ** m
    assert cost(3) == 24 and 8 ** 2 == 64 and cost(10) == 10240 and 1024 ** 2 == 1048576
    assert all(cost(m) == m * 2 ** m for m in range(16)) and round(1048576 / 10240) == 102
    assert cost(20) == 20971520 and 2 ** 20 == 1048576 and round(2 ** 40 / cost(20)) == 52429
    # the tone of 440 Hz, sampled 8000 times a second: 400 points put it on bin 22
    n = 400
    X = dft([math.cos(2 * math.pi * 440 * k / FS) for k in range(n)])
    big = [k for k in range(n) if abs(X[k]) > 1e-6]
    assert big == [22, 378] and close(abs(X[22]), 200.0, 1e-6) and FS / n == 20 and 440 / 20 == 22
    # 256 points: bins of 31.25 Hz, the tone at 14.08, leakage; the Hann window
    n = 256
    tone = [math.cos(2 * math.pi * 440 * k / FS) for k in range(n)]
    hann = [0.5 - 0.5 * math.cos(2 * math.pi * k / n) for k in range(n)]
    X, XH = dft(tone), dft([a * b for a, b in zip(tone, hann)])
    assert FS / n == 31.25 and close(440 / 31.25, 14.08)
    mx, mh = abs(X[14]), abs(XH[14])
    assert mx == max(abs(v) for v in X[:128]) and mh == max(abs(v) for v in XH[:128])
    assert round(mx, 1) == 127.0 and round(mh, 1) == 63.7
    db = lambda v, m: 20 * math.log10(abs(v) / m)
    assert round(abs(X[20]), 2) == 1.41 and round(abs(X[30]), 2) == 0.40
    assert round(db(X[20], mx)) == -39 and round(db(X[30], mx)) == -50
    assert round(abs(XH[20]), 3) == 0.025 and round(abs(XH[30]), 4) == 0.0012
    assert round(db(XH[20], mh)) == -68 and round(db(XH[30], mh)) == -94
    assert round(abs(XH[13]), 1) == 28.2 and round(abs(XH[15]), 1) == 35.9
    # the Hann window is three bins: a tone on a bin fills k0 and its two neighbours
    n = 400
    hann = [0.5 - 0.5 * math.cos(2 * math.pi * k / n) for k in range(n)]
    XH = dft([math.cos(2 * math.pi * 440 * k / FS) * hann[k] for k in range(n)])
    assert [k for k in range(200) if abs(XH[k]) > 1e-6] == [21, 22, 23]
    assert close(abs(XH[22]), 100.0, 1e-6) and close(abs(XH[21]), 50.0, 1e-6) and close(abs(XH[23]), 50.0, 1e-6)
    # aliasing: 5 kHz sampled at 8 kHz
    s5 = [math.cos(2 * math.pi * 5000 * k / FS) for k in range(64)]
    s3 = [math.cos(2 * math.pi * 3000 * k / FS) for k in range(64)]
    assert all(close(a, b, 1e-9) for a, b in zip(s5, s3)) and FS - 5000 == 3000 and FS / 2 == 4000
    assert [round(v, 3) + 0.0 for v in s5[:5]] == [1.0, -0.707, 0.0, 0.707, -1.0]
    assert all(close(math.sin(2 * math.pi * 5000 * k / FS), -math.sin(2 * math.pi * 3000 * k / FS), 1e-9) for k in range(64))
    assert 22 - 24 == -2 and 26 - 24 == 2
    # the compact disc
    assert 2 * 20000 < 44100 and 44100 / 2 == 22050 and 22050 - 20000 == 2050 and 44100 - 25000 == 19100
    assert 294 * 50 * 3 == 44100 and 245 * 60 * 3 == 44100 and 44100 == 2 ** 2 * 3 ** 2 * 5 ** 2 * 7 ** 2
    # the sampling series on a band-limited function: sinc²(t/2) has the band [-1/2, 1/2], sampled at T = 1
    sinc = lambda u: 1.0 if u == 0 else math.sin(math.pi * u) / (math.pi * u)
    g = lambda t: sinc(t / 2) ** 2
    series = sum(g(k) * sinc(0.3 - k) for k in range(-4000, 4001))
    assert close(series, g(0.3), 1e-6) and round(g(0.3), 4) == 0.9281
    assert round(sum(g(k) * sinc(0.3 - k) for k in range(-3, 4)), 4) == 0.9280 and close(g(1), 4 / math.pi ** 2) and g(2) < 1e-30
    # the transform as a Riemann sum: the Gaussian, T = 0.25, N = 32
    T, n = 0.25, 32
    xs = [math.exp(-math.pi * ((k if k < n // 2 else k - n) * T) ** 2) for k in range(n)]
    X = dft(xs)
    assert close(T * X[4].real, math.exp(-math.pi * 0.25), 1e-12) and round(math.exp(-math.pi / 4), 4) == 0.4559
    assert close(4 / (n * T), 0.5)
    # the moving average
    assert abs(movavg(20, 50, 1000)) < 1e-12 and round(movavg(20, 5, 1000), 3) == 0.984
    assert round(movavg(20, 25, 1000), 3) == 0.637 and round(movavg(20, 75, 1000), 3) == -0.214
    assert round(movavg(8, 50, 8000), 3) == 0.996 and abs(movavg(160, 50, 8000)) < 1e-12
    assert 1000 / 20 == 50 and 8000 / 160 == 50 and 8000 / 8 == 1000
    hum = [math.sin(2 * math.pi * 50 * k / 1000 + 0.4) + 0.5 for k in range(200)]
    out = [sum(hum[k - j] for j in range(20)) / 20 for k in range(19, 200)]
    assert all(close(v, 0.5, 1e-12) for v in out)
    for M, w in ((7, 0.83), (20, 0.1), (5, 2.9)):                 # the formula against the sum
        s = sum(cmath.exp(-1j * k * w) for k in range(M)) / M
        assert close(abs(s), abs(math.sin(M * w / 2) / (M * math.sin(w / 2))))
    # the recursive filter with a = 0.8, 1000 samples a second
    a = 0.8
    wc = math.acos(1 - (1 - a) ** 2 / (2 * a))
    assert round(1 - (1 - a) ** 2 / (2 * a), 3) == 0.975 and round(wc, 3) == 0.224
    assert round(wc * 1000 / (2 * math.pi), 1) == 35.7 and close(recursive(a, wc * 1000 / (2 * math.pi), 1000), math.sqrt(0.5))
    assert round(recursive(a, 50, 1000), 3) == 0.581 and round(recursive(a, 5, 1000), 3) == 0.990
    assert close(recursive(a, 500, 1000), 1 / 9) and close((1 - a) / (1 + a), 1 / 9) and round(1 / 9, 3) == 0.111
    assert round(3 - 2 * math.sqrt(2), 3) == 0.172 and close(1 - (1 - (3 - 2 * math.sqrt(2))) ** 2 / (2 * (3 - 2 * math.sqrt(2))), -1.0)
    tau, h = 0.004, 0.001
    assert close(tau / (tau + h), 0.8) and round(1 / (2 * math.pi * tau), 1) == 39.8
    yv, ys = 0.0, []
    for k in range(4000):                                          # the steady answer to a tone of 50 Hz
        yv = a * yv + (1 - a) * math.sin(2 * math.pi * 50 * k / 1000)
        ys.append(yv)
    amp = math.sqrt(2 * sum(v * v for v in ys[2000:]) / 2000)
    assert round(amp, 3) == 0.581
    # the chord
    x = [chord(k) for k in range(N_CHORD)]
    X = dft(x)
    assert [k for k in range(N_CHORD) if abs(X[k]) > 1e-6] == [22, 33, 367, 378]
    assert close(abs(X[22]), 200.0, 1e-6) and close(abs(X[33]), 120.0, 1e-6) and 660 / 20 == 33 and 660 / 440 == 1.5
    assert close(sum(v * v for v in x), 272.0, 1e-8) and close(sum(abs(v) ** 2 for v in X) / N_CHORD, 272.0, 1e-8)
    assert close(200 * (1 + 0.36), 272.0) and close((2 * 200 ** 2 + 2 * 120 ** 2) / 400, 272.0)
    Y = list(X)
    Y[33] = Y[367] = 0
    y = [v.real for v in idft(Y)]
    assert all(close(y[k], math.sin(2 * math.pi * 440 * k / FS), 1e-9) for k in range(N_CHORD))
    # a product through the transform modulo 17
    assert pow(2, 8, 17) == 1 and pow(2, 4, 17) == 16 and 2 * 9 % 17 == 1 and 8 * 15 % 17 == 1
    p, q = [3, 1, 2, 0, 0, 0, 0, 0], [1, 2, 1, 0, 0, 0, 0, 0]
    P, Q = ntt(2, p), ntt(2, q)
    assert P == [6, 13, 5, 3, 4, 9, 14, 4] and Q == [4, 9, 8, 13, 0, 1, 9, 15]
    R = [u * v % 17 for u, v in zip(P, Q)]
    assert R == [7, 15, 6, 5, 0, 9, 7, 9]
    r = [15 * v % 17 for v in ntt(9, R)]
    assert r == [3, 7, 7, 5, 2, 0, 0, 0] and 213 * 121 == 25773 == sum(d * 10 ** k for k, d in enumerate(r))
    E = [(3 + 2 * pow(4, k, 17)) % 17 for k in range(4)]            # the even part (3, 2, 0, 0) with the root 4
    assert E == [5, 11, 1, 12] and [(E[k] + pow(2, k, 17)) % 17 for k in range(4)] == P[:4]
    assert [(E[k] - pow(2, k, 17)) % 17 for k in range(4)] == P[4:]
    rc = idft([u * v for u, v in zip(dft(p), dft(q))])                # the same with complex roots
    assert all(close(abs(rc[k] - r[k]), 0.0) for k in range(8))
    # the grating: 600 lines a millimetre, the yellow line of sodium
    assert round(589e-9 * 600e3, 4) == 0.3534 and round(math.degrees(math.asin(589e-9 * 600e3)), 1) == 20.7
    # Gauss sums
    z = cmath.exp(2j * math.pi / 5)
    g5 = z - z ** 2 - z ** 3 + z ** 4
    assert close(abs(g5 - math.sqrt(5)), 0.0) and round(math.sqrt(5), 3) == 2.236
    assert close(abs(sum(z ** (k * k) for k in range(5)) - g5), 0.0)
    assert round(2 * math.cos(math.radians(72)), 3) == 0.618 and round(-2 * math.cos(math.radians(144)), 3) == 1.618
    z = cmath.exp(2j * math.pi / 7)
    assert close(abs(z + z ** 2 - z ** 3 + z ** 4 - z ** 5 - z ** 6 - 1j * math.sqrt(7)), 0.0)
    z = cmath.exp(2j * math.pi / 3)
    assert close(abs((z - z ** 2) ** 2 + 3), 0.0)
    chi = [0, 1, -1, -1, 1]                                         # the Legendre symbol modulo 5
    assert all(close(abs(v - math.sqrt(5) * chi[k]), 0.0) for k, v in enumerate(dft(chi)))
    # the finite uncertainty principle: a comb of 4 points among 16
    comb = [1 if k % 4 == 0 else 0 for k in range(16)]
    C = dft(comb)
    assert sum(1 for v in C if abs(v) > 1e-9) == 4 and sum(comb) == 4 and 4 * 4 == 16
    assert all(close(abs(a - b), 0.0) for a, b in zip(dft([1, 0, 1, 0]), [2, 0, 2, 0]))
    # exercises
    assert all(close(abs(a - b), 0.0) for a, b in zip(dft([1, 0, -1, 0]), [0, 2, 0, 2]))
    assert 48000 - 30000 == 18000 and 48000 / 2 == 24000
    assert 1000 / 1024 < 1 and 1024 / 1000 == 1.024 and 8000 / 1000 == 8 and 1000 / 8 == 125
    assert round(recursive(0.5, 250, 1000), 3) == 0.447 and close(recursive(0.5, 250, 1000), 0.5 / math.sqrt(1.25))
    assert ntt(4, [1, 1, 0, 0])[:4] == [2, 5, 0, 14] and pow(4, 4, 17) == 1 and pow(4, 2, 17) == 16
    sq = [v * v % 17 for v in [2, 5, 0, 14]]
    assert sq == [4, 8, 0, 9] and 4 * 13 % 17 == 1 and pow(4, 3, 17) == 13
    back = [13 * sum(sq[j] * pow(13, k * j, 17) for j in range(4)) % 17 for k in range(4)]
    assert back == [1, 2, 1, 0]
    assert close(movavg(4, 250, 1000), 0.0, 1e-12) and close(movavg(4, 500, 1000), 0.0, 1e-12) and round(movavg(4, 125, 1000), 3) == 0.653
    print('checks: roots of unity, Parseval, circulants, FFT, the tone and its leakage, the Hann window, aliasing, '
          'the compact disc, the sampling series, the moving average, the recursive filter, the chord, '
          'the product modulo 17, the grating, Gauss sums, exercises')


# ---------------------------------------------------------------- figure 1: aliasing
TXT1 = {
    'en': dict(title='ONE SET OF SAMPLES, TWO TONES', hi='5 kHz', lo='3 kHz', smp='samples, 8000 a second',
               t='t (ms)', fold='the axis of frequencies folds at half the rate', half='4 kHz = half the rate',
               rate='8 kHz', zero='0', heard='heard', sent='sent'),
    'sr': dict(title='ЈЕДНИ ОДБИРЦИ, ДВА ТОНА', hi='5 kHz', lo='3 kHz', smp='одбирци, 8000 у секунди',
               t='t (ms)', fold='оса фреквенција се пресавија на половини брзине', half='4 kHz = пола брзине',
               rate='8 kHz', zero='0', heard='чује се', sent='послато'),
}


def fig_aliasing(lang):
    L = TXT1[lang]
    left, right, mid, amp = 46, 506, 122, 52
    tmax = 1.0e-3                                                   # one millisecond: eight samples
    X = lambda t: left + (right - left) * t / tmax
    Y = lambda v: mid - amp * v
    b = [text(20, 28, L['title'], GREY, 11, 'start', True)]
    b += [line((left, mid), (right + 8, mid), GREY, 1.0, None, 0.6), head((right, mid), (right + 10, mid), GREY, 5),
          line((left, mid - amp - 10), (left, mid + amp + 10), GREY, 1.0, None, 0.6)]
    steps = 800
    hi = [(X(tmax * i / steps), Y(math.cos(2 * math.pi * 5000 * tmax * i / steps))) for i in range(steps + 1)]
    lo = [(X(tmax * i / steps), Y(math.cos(2 * math.pi * 3000 * tmax * i / steps))) for i in range(steps + 1)]
    b += [poly(hi, PINK, 1.4, None, 0.85), poly(lo, BLUE, 1.8)]
    for k in range(9):
        t = k / FS
        v5, v3 = math.cos(2 * math.pi * 5000 * t), math.cos(2 * math.pi * 3000 * t)
        assert close(v5, v3, 1e-12)                                  # both curves pass through the sample
        b += [line((X(t), mid), (X(t), Y(v5)), GOLD, 1.0, '2 3', 0.7), dot((X(t), Y(v5)), 4.0, GOLD)]
    for k in range(5):
        t = 0.25e-3 * k
        b += [line((X(t), mid + amp + 6), (X(t), mid + amp + 11), GREY, 1.0),
              text(X(t), mid + amp + 24, num(0.25 * k, 2, lang), GREY, 10, 'middle')]
    b.append(text(right + 14, mid - 9, L['t'], GREY, 10, 'end'))
    # legend
    ly = 46
    b += [line((250, ly - 4), (272, ly - 4), PINK, 1.4), text(277, ly, L['hi'], PINK, 10.5),
          line((322, ly - 4), (344, ly - 4), BLUE, 1.8), text(349, ly, L['lo'], BLUE, 10.5),
          dot((398, ly - 4), 4.0, GOLD), text(407, ly, L['smp'], GOLD, 10.5)]
    # the folded axis of frequencies
    ay, fl, fr = 262, 80, 460
    FX = lambda f: fl + (fr - fl) * f / 8000
    b += [text(270, 222, L['fold'], WHITE, 11, 'middle'),
          line((fl, ay), (fr, ay), GREY, 1.2), line((FX(4000), ay - 26), (FX(4000), ay + 8), GOLD, 1.2, '4 3')]
    for f, lab in ((0, L['zero']), (8000, L['rate'])):
        b += [line((FX(f), ay - 4), (FX(f), ay + 4), GREY, 1.2), text(FX(f), ay + 19, lab, GREY, 10, 'middle')]
    b += [dot((FX(5000), ay), 4.5, PINK), dot((FX(3000), ay), 4.5, BLUE),
          text(FX(5000), ay + 19, L['hi'], PINK, 10.5, 'middle'), text(FX(3000), ay + 19, L['lo'], BLUE, 10.5, 'middle'),
          text(FX(5000) + 8, ay - 9, L['sent'], PINK, 10), text(FX(3000) - 8, ay - 9, L['heard'], BLUE, 10, 'end'),
          text(FX(4000), ay + 36, L['half'], GOLD, 10.5, 'middle')]
    assert close(FX(4000) - FX(3000), FX(5000) - FX(4000))           # the mirror image in the half rate
    arc = [(FX(4000 + 1000 * math.cos(math.pi * i / 40)), ay - 7 - 15 * math.sin(math.pi * i / 40)) for i in range(4, 37)]
    b += [poly(arc, WHITE, 1.1, '3 3'), head(arc[-2], arc[-1], WHITE, 5.5)]
    write('dft_aliasing', lang, b)


# ---------------------------------------------------------------- figure 2: the chord
TXT2 = {
    'en': dict(title='A CHORD, ITS SPECTRUM, AND ONE TONE REMOVED', sig='the signal: 440 Hz and 660 Hz together',
               spec='the size of X_{k}: bins of 20 Hz', out='after bins 33 and 367 are set to zero: 440 Hz alone',
               b22='bin 22: 440 Hz', b33='bin 33: 660 Hz', ms='20 ms', k0='0', k50='bin 50 (1 kHz)'),
    'sr': dict(title='АКОРД, ЊЕГОВ СПЕКТАР И ЈЕДАН УКЛОЊЕН ТОН', sig='сигнал: 440 Hz и 660 Hz заједно',
               spec='величина X_{k}: бинови од 20 Hz', out='кад се бинови 33 и 367 пониште: само 440 Hz',
               b22='бин 22: 440 Hz', b33='бин 33: 660 Hz', ms='20 ms', k0='0', k50='бин 50 (1 kHz)'),
}


def fig_chord(lang):
    L = TXT2[lang]
    x = [chord(k) for k in range(N_CHORD)]
    X = dft(x)
    Y = list(X)
    Y[33] = Y[367] = 0
    y = [v.real for v in idft(Y)]
    assert all(close(y[k], math.sin(2 * math.pi * 440 * k / FS), 1e-9) for k in range(N_CHORD))
    left, right = 40, 500
    shown = 160                                                     # 160 samples are 20 ms
    assert close(shown / FS, 0.020)
    PX = lambda k: left + (right - left) * k / shown
    b = [text(20, 28, L['title'], GREY, 11, 'start', True)]

    def panel(mid, amp, data, color, label):
        out = [line((left, mid), (right, mid), GREY, 0.8, None, 0.5),
               text(left, mid - amp * 1.6 - 13, label, color, 10.5)]
        # the curve between the samples: the same two sines at a finer step
        return out + [poly([(PX(k), mid - amp * data[k]) for k in range(shown + 1)], color, 1.5)]

    b += panel(86, 17, x, WHITE, L['sig'])
    b += [text(right, 86 + 38, L['ms'], GREY, 9.5, 'end')]
    # the spectrum, bins 0 to 50
    base, top, kmax = 200, 156, 50
    KX = lambda k: left + (right - left) * k / kmax
    b += [text(left, top - 8, L['spec'], GOLD, 10.5), line((left, base), (right, base), GREY, 1.0)]
    for k in range(kmax + 1):
        hgt = (base - top) * abs(X[k]) / 200.0
        if hgt > 0.01:
            col = BLUE if k == 22 else PINK
            b += [line((KX(k), base), (KX(k), base - hgt), col, 3.0), dot((KX(k), base - hgt), 3.2, col)]
        else:
            b.append(dot((KX(k), base), 1.3, GREY))
    assert close(abs(X[22]), 200.0, 1e-6) and close(abs(X[33]), 120.0, 1e-6)
    b += [text(KX(22) - 8, top + 6, L['b22'], BLUE, 10, 'end'), text(KX(33) + 9, base - 22, L['b33'], PINK, 10),
          text(left, base + 13, L['k0'], GREY, 9.5, 'middle'), text(right, base + 13, L['k50'], GREY, 9.5, 'end')]
    b += panel(270, 17, y, BLUE, L['out'])
    b += [text(right, 270 + 34, L['ms'], GREY, 9.5, 'end')]
    write('dft_chord_filter', lang, b)


def main():
    checks()
    for lang in ('en', 'sr'):
        fig_aliasing(lang)
        fig_chord(lang)
    print('all checks passed')


if __name__ == '__main__':
    main()
