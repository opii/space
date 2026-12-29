#!/usr/bin/env python3
"""Figures of lesson `qm_concepts` (the concepts of quantum mechanics in finite dimension).

  qm_bloch_precession      the Bloch sphere in a computed parallel projection, with the circle that
                           the Bloch vector of a spin describes under H = (hbar omega / 2) sigma_z
                           (polar angle 60 degrees) and eight positions computed from the propagator;
                           on the right the three means against time over two periods
  qm_measurement_spectrum  left: Born's probabilities of the state (1, 1, 0)/sqrt 2 in the eigenbasis
                           of the x-component of a spin 1, with the mean and one standard deviation;
                           right: the product of the uncertainties of sigma_x and sigma_y against
                           Robertson's bound |<sigma_z>| along two meridians of the Bloch sphere

The script also checks every number of the page: the Bloch vector of a state, Born's probabilities,
variances, Robertson's inequality on a grid of states, the Larmor frequency of a proton, Heisenberg's
equation, the singlet and a partly entangled state, the truncated ladder.

Usage: python3 figures/qm_concepts.py <out_dir>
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
LABELS = []
PI = math.pi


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


def dot(p, r, color, opacity=None):
    extra = f' fill-opacity="{opacity}"' if opacity else ''
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{color}"{extra}/>'


def poly(pts, color, width, dash=None, opacity=None):
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    return ('  <path d="M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in pts)
            + f'" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round" '
              f'stroke-linejoin="round"{extra}/>')


def rect(x0, y0, x1, y1, color, opacity):
    return (f'  <rect x="{x0:.2f}" y="{y0:.2f}" width="{x1 - x0:.2f}" height="{y1 - y0:.2f}" '
            f'fill="{color}" fill-opacity="{opacity}"/>')


def frame(x0, y0, x1, y1):
    return (f'  <rect x="{x0:.1f}" y="{y0:.1f}" width="{x1 - x0:.1f}" height="{y1 - y0:.1f}" rx="8" '
            f'fill="none" stroke="{GREY}" stroke-width="0.8" stroke-opacity="0.45"/>')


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
I2 = [[1, 0], [0, 1]]
SX = [[0, 1], [1, 0]]
SY = [[0, -1j], [1j, 0]]
SZ = [[1, 0], [0, -1]]


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def add(A, B, c=1):
    return [[A[i][j] + c * B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def scal(c, A):
    return [[c * a for a in row] for row in A]


def dag(A):
    return [[A[j][i].conjugate() if isinstance(A[j][i], complex) else A[j][i] for j in range(len(A))]
            for i in range(len(A[0]))]


def apply(A, v):
    return [sum(A[i][k] * v[k] for k in range(len(v))) for i in range(len(A))]


def inner(u, v):
    return sum(complex(a).conjugate() * b for a, b in zip(u, v))


def expect(A, v):
    return inner(v, apply(A, v))


def trace(A):
    return sum(A[i][i] for i in range(len(A)))


def close(A, B, eps=1e-12):
    return all(abs(A[i][j] - B[i][j]) < eps for i in range(len(A)) for j in range(len(A[0])))


def state(theta, phi):
    return [math.cos(theta / 2), cmath.exp(1j * phi) * math.sin(theta / 2)]


def bloch_vector(v):
    return [expect(S, v).real for S in (SX, SY, SZ)]


def variance(A, v):
    return expect(mul(A, A), v).real - expect(A, v).real ** 2


def larmor(t):
    """The propagator exp(-i t sigma_z): the Bloch vector turns by 2t."""
    return [[cmath.exp(-1j * t), 0], [0, cmath.exp(1j * t)]]


SPIN1_X = [[0, 1 / math.sqrt(2), 0], [1 / math.sqrt(2), 0, 1 / math.sqrt(2)], [0, 1 / math.sqrt(2), 0]]
SPIN1_EIG = [(-1, [0.5, -1 / math.sqrt(2), 0.5]), (0, [1 / math.sqrt(2), 0, -1 / math.sqrt(2)]),
             (1, [0.5, 1 / math.sqrt(2), 0.5])]
PSI3 = [1 / math.sqrt(2), 1 / math.sqrt(2), 0]
BORN3 = [abs(inner(u, PSI3)) ** 2 for _, u in SPIN1_EIG]

GAMMA_P = 2.6752218708e8          # proton gyromagnetic ratio, rad / (s T), CODATA 2022
PLANCK = 6.62607015e-34           # J s
CHARGE = 1.602176634e-19          # C
FIELD = 1.5                       # T
LARMOR_HZ = GAMMA_P * FIELD / (2 * PI)

LOWER = [[0, 1, 0, 0], [0, 0, math.sqrt(2), 0], [0, 0, 0, math.sqrt(3)], [0, 0, 0, 0]]
RAISE = dag(LOWER)


def product_and_bound(theta, phi):
    v = state(theta, phi)
    prod = math.sqrt(max(variance(SX, v), 0) * max(variance(SY, v), 0))
    comm = add(mul(SX, SY), mul(SY, SX), -1)
    return prod, abs(expect(comm, v)) / 2


def checks():
    # Pauli matrices
    for S in (SX, SY, SZ):
        assert close(mul(S, S), I2) and close(dag(S), S) and trace(S) == 0
    assert close(add(mul(SX, SY), mul(SY, SX), -1), scal(2j, SZ))
    # section 1: the state (sqrt3/2, i/2)
    v = [math.sqrt(3) / 2, 0.5j]
    assert abs(inner(v, v) - 1) < 1e-12
    b = bloch_vector(v)
    assert [round(x, 3) for x in b] == [0.0, 0.866, 0.5]
    assert all(abs(x - y) < 1e-12 for x, y in zip(b, bloch_vector(state(PI / 3, PI / 2))))
    assert abs(abs(v[0]) ** 2 - 0.75) < 1e-12 and abs((1 + b[2]) / 2 - 0.75) < 1e-12
    assert abs(abs(v[1]) ** 2 - 0.25) < 1e-12
    # the same ray after a phase
    w = [cmath.exp(0.7j) * a for a in v]
    assert all(abs(x - y) < 1e-12 for x, y in zip(b, bloch_vector(w)))
    # section 2: sigma_x in the state (sqrt3/2, 1/2)
    v = state(PI / 3, 0)
    amps = [inner([1 / math.sqrt(2), 1 / math.sqrt(2)], v), inner([1 / math.sqrt(2), -1 / math.sqrt(2)], v)]
    assert [round(abs(a), 4) for a in amps] == [0.9659, 0.2588]
    probs = [abs(a) ** 2 for a in amps]
    assert [round(p, 4) for p in probs] == [0.9330, 0.0670] and abs(sum(probs) - 1) < 1e-12
    assert abs(probs[0] - probs[1] - math.sqrt(3) / 2) < 1e-12 and round(expect(SX, v).real, 3) == 0.866
    assert abs(variance(SX, v) - 0.25) < 1e-12
    # section 2: spin 1, the x-component in the state (1, 1, 0)/sqrt2
    for lam, u in SPIN1_EIG:
        assert all(abs(a - lam * c) < 1e-12 for a, c in zip(apply(SPIN1_X, u), u)) and abs(inner(u, u) - 1) < 1e-12
    assert [round(p, 4) for p in BORN3] == [0.0214, 0.25, 0.7286] and abs(sum(BORN3) - 1) < 1e-12
    mean = sum(lam * p for (lam, _), p in zip(SPIN1_EIG, BORN3))
    assert abs(mean - expect(SPIN1_X, PSI3).real) < 1e-12 and round(mean, 4) == 0.7071
    second = sum(lam ** 2 * p for (lam, _), p in zip(SPIN1_EIG, BORN3))
    assert abs(second - 0.75) < 1e-12 and abs(variance(SPIN1_X, PSI3) - 0.25) < 1e-12
    # section 3: Robertson on a grid, and the example theta = 60, phi = 45 degrees
    for i in range(0, 37):
        for j in range(0, 72):
            th, ph = PI * i / 36, 2 * PI * j / 72
            prod, bound = product_and_bound(th, ph)
            assert prod >= bound - 1e-9
            vx, vy, vz = bloch_vector(state(th, ph))
            assert abs(prod ** 2 - (1 - vx ** 2) * (1 - vy ** 2)) < 1e-9 and abs(bound - abs(vz)) < 1e-9
            assert abs(prod ** 2 - bound ** 2 - vx ** 2 * vy ** 2) < 1e-9
    vx, vy, vz = bloch_vector(state(PI / 3, PI / 4))
    assert [round(x, 3) for x in (vx, vy, vz)] == [0.612, 0.612, 0.5]
    prod, bound = product_and_bound(PI / 3, PI / 4)
    assert round(math.sqrt(1 - vx ** 2), 3) == 0.791 and abs(prod - 0.625) < 1e-12 and abs(bound - 0.5) < 1e-12
    assert abs(vx ** 2 * vy ** 2 - 9 / 64) < 1e-12 and abs(0.625 ** 2 - 0.25 - 9 / 64) < 1e-12
    prod, bound = product_and_bound(PI / 3, 0)
    assert abs(prod - 0.5) < 1e-12 and abs(bound - 0.5) < 1e-12
    # section 4: the Larmor precession; a proton at 1.5 T
    assert round(LARMOR_HZ / 1e6, 2) == 63.87
    assert round(1e9 / LARMOR_HZ, 2) == 15.66
    assert round(PLANCK * LARMOR_HZ / CHARGE * 1e6, 3) == 0.264          # micro-eV
    assert round(GAMMA_P / (2 * PI) / 1e6, 3) == 42.577
    v0 = state(PI / 3, 0)
    for k in range(17):
        t = 2 * PI * k / 16                     # omega t
        U = larmor(t / 2)
        assert close(mul(U, dag(U)), I2)
        vt = apply(U, v0)
        b = bloch_vector(vt)
        want = [math.sin(PI / 3) * math.cos(t), math.sin(PI / 3) * math.sin(t), 0.5]
        assert all(abs(x - y) < 1e-12 for x, y in zip(b, want))
        assert abs(inner(vt, vt) - 1) < 1e-12
    quarter = bloch_vector(apply(larmor(PI / 4), v0))
    assert [round(x, 3) for x in quarter] == [0.0, 0.866, 0.5]
    assert close(larmor(PI), scal(-1, I2))                               # a full turn is -1
    assert close(mul(larmor(0.3), larmor(0.5)), larmor(0.8))
    # section 5: Heisenberg's picture for H = (omega/2) sigma_z, omega = 1
    for t in (0.0, 0.4, 1.3):
        U = larmor(t / 2)
        A = mul(mul(dag(U), SX), U)
        assert close(A, add(scal(math.cos(t), SX), scal(math.sin(t), SY), -1))
        Hm = scal(0.5, SZ)
        rhs = scal(1j, add(mul(Hm, A), mul(A, Hm), -1))
        assert close(rhs, add(scal(-math.sin(t), SX), scal(math.cos(t), SY), -1))
        assert close(mul(mul(dag(U), SZ), U), SZ)
    # section 7: the singlet and a partly entangled state
    def reduced(C):
        return mul(C, dag(C))
    s = 1 / math.sqrt(2)
    rho = reduced([[0, s], [-s, 0]])
    assert close(rho, scal(0.5, I2)) and abs(trace(mul(rho, rho)) - 0.5) < 1e-12
    psi = [0, s, -s, 0]                                                   # 00, 01, 10, 11
    ZZ = [[SZ[i // 2][j // 2] * SZ[i % 2][j % 2] for j in range(4)] for i in range(4)]
    XX = [[SX[i // 2][j // 2] * SX[i % 2][j % 2] for j in range(4)] for i in range(4)]
    assert abs(expect(ZZ, psi) + 1) < 1e-12 and abs(expect(XX, psi) + 1) < 1e-12
    beta = PI / 6
    rho = reduced([[0, math.cos(beta)], [-math.sin(beta), 0]])
    assert close(rho, [[0.75, 0], [0, 0.25]]) and abs(trace(mul(rho, rho)) - 0.625) < 1e-12
    assert abs((1 + 0.5 ** 2) / 2 - 0.625) < 1e-12
    rho = reduced([[0.6 * 1, 0], [0.8 * 1, 0]])                           # the product (0.6, 0.8) x (1, 0)
    assert abs(trace(mul(rho, rho)) - 1) < 1e-12
    # section 6: two mirrors at the angle t make the propagator exp(-i t sigma_z)
    for t in (0.3, 1.1):
        bs = add(scal(math.cos(t), SX), scal(math.sin(t), SY))
        assert close(mul(bs, SX), larmor(t))
    # the exercises
    v = [0.6, 0.8j]
    b = bloch_vector(v)
    assert all(abs(x - y) < 1e-12 for x, y in zip(b, [0.0, 0.96, -0.28])) and abs(abs(v[0]) ** 2 - 0.36) < 1e-12
    assert abs(math.sqrt(variance(SZ, v) * variance(SX, v)) - 0.96) < 1e-12
    assert abs(abs(expect(add(mul(SZ, SX), mul(SX, SZ), -1), v)) / 2 - 0.96) < 1e-12
    for wt in (0.4, PI / 2):
        Ux = add(scal(math.cos(wt / 2), I2), scal(-1j * math.sin(wt / 2), SX))
        assert close(mul(Ux, dag(Ux)), I2)
        assert abs(abs(apply(Ux, [1, 0])[1]) ** 2 - math.sin(wt / 2) ** 2) < 1e-12
    assert abs(math.sin(PI / 4) ** 2 - 0.5) < 1e-12
    a3 = [[0, 1, 0], [0, 0, math.sqrt(2)], [0, 0, 0]]
    assert close(add(mul(a3, dag(a3)), mul(dag(a3), a3), -1), [[1, 0, 0], [0, 1, 0], [0, 0, -2]])
    C = scal(1 / math.sqrt(3), [[1, 1], [1, 0]])
    rho = reduced(C)
    assert close(rho, scal(1 / 3, [[2, 1], [1, 1]])) and abs(trace(rho) - 1) < 1e-12
    assert round(trace(mul(rho, rho)), 3) == 0.778 and abs(C[0][0] * C[1][1] - C[0][1] * C[1][0] + 1 / 3) < 1e-12
    # section 8: the ladder cut to four levels
    comm = add(mul(LOWER, RAISE), mul(RAISE, LOWER), -1)
    assert close(comm, [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, -3]]) and abs(trace(comm)) < 1e-12
    assert close(mul(RAISE, LOWER), [[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, 2, 0], [0, 0, 0, 3]])
    X = scal(1 / math.sqrt(2), add(LOWER, RAISE))
    P = scal(-1j / math.sqrt(2), add(LOWER, RAISE, -1))
    assert close(dag(P), P)
    X2, P2 = mul(X, X), mul(P, P)
    assert [round(X2[i][i], 6) for i in range(4)] == [0.5, 1.5, 2.5, 1.5]
    assert [round(P2[i][i].real, 6) for i in range(4)] == [0.5, 1.5, 2.5, 1.5]
    xp = add(mul(X, P), mul(P, X), -1)
    assert close(xp, scal(1j, comm))
    for n in range(4):
        e = [1 if i == n else 0 for i in range(4)]
        prod = math.sqrt(variance(X, e) * variance(P, e))
        bound = abs(expect(xp, e)) / 2
        assert prod >= bound - 1e-12
        assert abs(prod - [0.5, 1.5, 2.5, 1.5][n]) < 1e-12 and abs(bound - [0.5, 0.5, 0.5, 1.5][n]) < 1e-12
    Hm = add(scal(0.5, mul(X, X)), scal(0.5, mul(P, P)))
    assert [round(Hm[i][i].real, 6) for i in range(4)] == [0.5, 1.5, 2.5, 1.5]


# ---------------------------------------------------------------- figure 1
TXT1 = {
    'en': dict(title='Larmor precession on the Bloch sphere', ham='H = (ħω/2) σ_{z}',
               turn='after one turn: v the same, ψ → −ψ', time='ωt / 2π', means='the three means',
               proton='proton, 1.5 T: {f} MHz'),
    'sr': dict(title='Ларморова прецесија на Блоховој сфери', ham='H = (ħω/2) σ_{z}',
               turn='после једног обрта: v исто, ψ → −ψ', time='ωt / 2π', means='три средње вредности',
               proton='протон, 1,5 T: {f} MHz'),
}
AZ, EL = math.radians(25), math.radians(18)
CAM = (math.cos(EL) * math.cos(AZ), math.cos(EL) * math.sin(AZ), math.sin(EL))
E1 = (-math.sin(AZ), math.cos(AZ), 0.0)
E2 = (-math.sin(EL) * math.cos(AZ), -math.sin(EL) * math.sin(AZ), math.cos(EL))
CX, CY, RAD = 150.0, 168.0, 104.0


def proj(p):
    return (CX + RAD * sum(a * b for a, b in zip(p, E1)), CY - RAD * sum(a * b for a, b in zip(p, E2)))


def depth(p):
    return sum(a * b for a, b in zip(p, CAM))


def arc3(points, color, width):
    """A space curve: solid where it faces the camera, dashed behind."""
    out, run, front = [], [], None
    for p in points:
        f = depth(p) >= 0
        if front is None or f == front:
            run.append(p)
        else:
            run.append(p)
            out.append(poly([proj(q) for q in run], color, width, dash=None if front else '3 4',
                            opacity=None if front else 0.55))
            run = [p]
        front = f
    if len(run) > 1:
        out.append(poly([proj(q) for q in run], color, width, dash=None if front else '3 4',
                        opacity=None if front else 0.55))
    return out


def fig_bloch(lang):
    t = TXT1[lang]
    b = [text(270, 26, t['title'], WHITE, 14, 'middle', True)]
    b.append(f'  <circle cx="{CX:.2f}" cy="{CY:.2f}" r="{RAD:.2f}" fill="none" stroke="{GREY}" stroke-width="1.2"/>')
    ang = [2 * PI * k / 180 for k in range(181)]
    b += arc3([(math.cos(a), math.sin(a), 0.0) for a in ang], GREY, 1.0)
    for axis, lab in (((1.0, 0, 0), 'x'), ((0, 1.0, 0), 'y'), ((0, 0, 1.0), 'z')):
        tip = tuple(1.22 * c for c in axis)
        b.append(line(proj((0, 0, 0)), proj(tip), GREY, 0.9, opacity=0.8))
        q = proj(tuple(1.33 * c for c in axis))
        b.append(text(q[0], q[1] + 4, lab, GREY, 12, 'middle'))
    th = PI / 3
    b += arc3([(math.sin(th) * math.cos(a), math.sin(th) * math.sin(a), math.cos(th)) for a in ang], PINK, 1.8)
    v0 = state(th, 0)
    for k in range(8):
        wt = 2 * PI * k / 8
        v = bloch_vector(apply(larmor(wt / 2), v0))
        assert abs(v[0] - math.sin(th) * math.cos(wt)) < 1e-12 and abs(v[1] - math.sin(th) * math.sin(wt)) < 1e-12
        front = depth(v) >= 0
        if k == 0:
            b.append(line(proj((0, 0, 0)), proj(v), GOLD, 2.2))
            b.append(dot(proj(v), 4.5, GOLD))
        else:
            b.append(dot(proj(v), 3.2, PINK, None if front else 0.5))
    p0 = proj(bloch_vector(v0))
    b.append(text(p0[0] - 8, p0[1] + 16, 'v(0)', GOLD, 12, 'end'))
    b.append(line(proj((0, 0, 0)), proj((0, 0, math.cos(th))), GOLD, 1.0, dash='2 3'))
    b.append(text(CX, 304, t['ham'], WHITE, 12, 'middle'))
    # right panel: the three means against time
    x0, x1, y0, y1 = 318.0, 516.0, 84.0, 226.0
    b.append(frame(x0 - 14, y0 - 30, x1 + 10, y1 + 40))
    X = lambda s: x0 + (x1 - x0) * s / 2.0
    Y = lambda u: (y0 + y1) / 2 - (y1 - y0) / 2 * u
    b.append(line((X(0), Y(0)), (X(2), Y(0)), GREY, 0.8, opacity=0.7))
    for s in (0, 1, 2):
        b.append(line((X(s), Y(0) - 3), (X(s), Y(0) + 3), GREY, 0.8))
        b.append(text(X(s), y1 + 16, str(s), GREY, 10, 'middle'))
    for u in (-1, 1):
        b.append(line((X(0), Y(u)), (X(2), Y(u)), GREY, 0.5, dash='2 4', opacity=0.6))
    b.append(text(x0 - 4, Y(1) + 4, '1', GREY, 10, 'end'))
    b.append(text(x0 - 4, Y(-1) + 4, '−1', GREY, 10, 'end'))
    ss = [2 * k / 240 for k in range(241)]
    curves = [[], [], []]
    for s in ss:
        v = bloch_vector(apply(larmor(PI * s), v0))
        for c in range(3):
            curves[c].append((X(s), Y(v[c])))
    for pts, color in zip(curves, (BLUE, PURPLE, GOLD)):
        b.append(poly(pts, color, 1.8))
    b.append(text(X(0.0), y0 - 12, '⟨σ_{x}⟩', BLUE, 11))
    b.append(text(X(0.42), y0 - 12, '⟨σ_{y}⟩', PURPLE, 11))
    b.append(text(X(2.0), y0 - 12, '⟨σ_{z}⟩ = ' + num(0.5, 1, lang), GOLD, 11, 'end'))
    b.append(text((x0 + x1) / 2, y1 + 32, t['time'], WHITE, 10, 'middle'))
    b.append(text((x0 + x1) / 2 - 2, y0 - 38, t['means'], WHITE, 11, 'middle'))
    b.append(text((x0 + x1) / 2 - 2, 288, t['proton'].format(f=num(LARMOR_HZ / 1e6, 2, lang)), GREY, 11, 'middle'))
    b.append(text((x0 + x1) / 2 - 2, 306, t['turn'], PINK, 11, 'middle'))
    write('qm_bloch_precession', lang, b)


# ---------------------------------------------------------------- figure 2
TXT2 = {
    'en': dict(title='Outcomes with probabilities, and how sharp two observables can be',
               born='Born: p_{i} = |⟨u_{i}, ψ⟩|^{2}', out='outcome of S_{x} (spin 1)', mean='mean',
               rob='Δσ_{x} Δσ_{y}  against  |⟨σ_{z}⟩|', polar='polar angle θ', bound='bound; φ = 0',
               curve='φ = 45°'),
    'sr': dict(title='Исходи са вероватноћама, и колико оштре могу бити две опсервабле',
               born='Борн: p_{i} = |⟨u_{i}, ψ⟩|^{2}', out='исход за S_{x} (спин 1)', mean='средина',
               rob='Δσ_{x} Δσ_{y}  према  |⟨σ_{z}⟩|', polar='поларни угао θ', bound='граница; φ = 0',
               curve='φ = 45°'),
}


def fig_measure(lang):
    t = TXT2[lang]
    b = [text(270, 26, t['title'], WHITE, 13, 'middle', True)]
    # left: Born's probabilities
    x0, x1, base, top = 44.0, 236.0, 246.0, 84.0
    b.append(frame(x0 - 22, top - 34, x1 + 14, base + 50))
    X = lambda lam: (x0 + x1) / 2 + 68 * lam
    Y = lambda p: base - (base - top) * p
    b.append(line((x0, base), (x1, base), GREY, 0.9))
    for p in (0.25, 0.5, 0.75):
        b.append(line((x0, Y(p)), (x1, Y(p)), GREY, 0.5, dash='2 4', opacity=0.6))
    b.append(text(x0 - 3, Y(0.5) + 4, num(0.5, 1, lang), GREY, 10, 'end'))
    for (lam, _), p in zip(SPIN1_EIG, BORN3):
        b.append(rect(X(lam) - 15, Y(p), X(lam) + 15, base, BLUE, 0.55))
        b.append(line((X(lam) - 15, Y(p)), (X(lam) + 15, Y(p)), BLUE, 1.8))
        b.append(text(X(lam), Y(p) - 6, num(p, 3, lang), WHITE, 11, 'middle'))
        b.append(text(X(lam), base + 15, ('−1', '0', '1')[lam + 1], GREY, 11, 'middle'))
    mean = sum(lam * p for (lam, _), p in zip(SPIN1_EIG, BORN3))
    sd = math.sqrt(variance(SPIN1_X, PSI3))
    assert abs(sd - 0.5) < 1e-12
    ym = Y(0.93)
    b.append(line((X(mean - sd), ym), (X(mean + sd), ym), GOLD, 1.6))
    for e in (mean - sd, mean + sd):
        b.append(line((X(e), ym - 4), (X(e), ym + 4), GOLD, 1.6))
    b.append(dot((X(mean), ym), 3.4, GOLD))
    b.append(text(X(mean) - 40, ym - 9, t['mean'] + ' ' + num(mean, 3, lang) + ' ± ' + num(sd, 1, lang), GOLD, 10, 'middle'))
    b.append(text((x0 + x1) / 2, base + 33, t['out'], WHITE, 11, 'middle'))
    b.append(text((x0 + x1) / 2 - 4, top - 16, t['born'], WHITE, 11, 'middle'))
    # right: Robertson along two meridians
    x0, x1, base, top = 306.0, 508.0, 246.0, 84.0
    b.append(frame(x0 - 28, top - 34, x1 + 14, base + 50))
    X = lambda th: x0 + (x1 - x0) * th / PI
    Y = lambda u: base - (base - top) * u
    b.append(line((x0, base), (x1, base), GREY, 0.9))
    b.append(line((x0, base), (x0, top), GREY, 0.9))
    for u in (0.5, 1.0):
        b.append(line((x0, Y(u)), (x1, Y(u)), GREY, 0.5, dash='2 4', opacity=0.6))
        b.append(text(x0 - 4, Y(u) + 4, num(u, 1, lang), GREY, 10, 'end'))
    for k, lab in ((0, '0'), (0.5, '90°'), (1, '180°')):
        b.append(text(X(PI * k), base + 15, lab, GREY, 10, 'middle'))
    ths = [PI * k / 180 for k in range(181)]
    b.append(poly([(X(th), Y(product_and_bound(th, PI / 4)[1])) for th in ths], BLUE, 2.2))
    b.append(poly([(X(th), Y(product_and_bound(th, 0)[0])) for th in ths], GOLD, 1.0, dash='4 4'))
    b.append(poly([(X(th), Y(product_and_bound(th, PI / 4)[0])) for th in ths], PINK, 2.0))
    prod, bound = product_and_bound(PI / 3, PI / 4)
    b.append(line((X(PI / 3), Y(bound)), (X(PI / 3), Y(prod)), WHITE, 0.9, dash='2 3'))
    b.append(dot((X(PI / 3), Y(prod)), 3.4, PINK))
    b.append(dot((X(PI / 3), Y(bound)), 3.4, BLUE))
    b.append(text(X(PI / 3) + 7, Y(prod) - 6, num(prod, 3, lang), PINK, 10))
    b.append(text(X(PI / 3) - 7, Y(bound) + 4, num(bound, 1, lang), BLUE, 10, 'end'))
    b.append(text(X(PI / 2), Y(0.36), t['curve'], PINK, 11, 'middle'))
    b.append(text(x0 + 6, Y(0.2), t['bound'], BLUE, 11))
    b.append(text((x0 + x1) / 2, base + 33, t['polar'], WHITE, 11, 'middle'))
    b.append(text((x0 + x1) / 2 - 6, top - 16, t['rob'], WHITE, 11, 'middle'))
    write('qm_measurement_spectrum', lang, b)


checks()
for lang in ('en', 'sr'):
    fig_bloch(lang)
    fig_measure(lang)
print('qm_concepts.py: all checks passed; 4 files written to', OUT)
