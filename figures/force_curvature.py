"""SVGs for lesson `force_fields_curvature_relativity` (force fields as curvature), EN and SR.

force_fields_curvature_relativity_a: Left: three Kepler orbits with the focus at 0 and one common perihelion r0, for the eccentricities
              0.6, 1 and 1.8, that is for E < 0, E = 0 and E > 0. The curvature of Jacobi's metric
              (E + alpha / r) |dz|^2 is K = -E alpha / (2 (E r + alpha)^3): positive, zero, negative
              (asserted at the perihelion).
        Right: the same three orbits in the plane w = sqrt(z). Asserted: the ellipse with a focus at 0
              becomes an ellipse with its centre at 0 and the semi-axes sqrt(perihelion) and
              sqrt(aphelion); the parabola becomes the straight line Re w = sqrt(r0); the hyperbola
              becomes a hyperbola with its centre at 0; and |dz| = 2 |w| |dw| along every curve, so the
              metric |dz|^2 / |z| of E = 0 is 4 |dw|^2. One point at the polar angle phi = 120 degrees is
              followed to the angle phi / 2.
force_fields_curvature_relativity_b: Left: the meridian section of the equatorial slice t = const of a star of uniform density with
              R = 3 r_s, as a surface of revolution in Euclidean space: inside a cap of the sphere of
              radius sqrt(R^3 / r_s), outside Flamm's paraboloid z = 2 sqrt(r_s (r - r_s)). Asserted: the
              heights and the slopes agree at r = R, the Gaussian curvature of the surface is r_s / R^3
              inside and -r_s / (2 r^3) outside. Dashed: the sphere continued, and the paraboloid
              continued down to its throat r = r_s, which the star never reaches.
        Right: two rays with the same impact parameter b = 7 r_s. Einstein's ray is a null geodesic of
              the Schwarzschild metric, integrated numerically from u'' + u = 3 m u^2 (u = 1 / r);
              Newton's is the hyperbola of a particle that has the speed c far away. Asserted: the
              first integral is conserved, the deflections agree with the series
              4m/b + (15 pi / 4)(m/b)^2 + (128/3)(m/b)^3 and with 2 arctan(m / b), and both equal minus
              the integral of the Gaussian curvature of their metric (the optical metric, and Jacobi's
              metric with E = c^2 / 2) over the far side D of the ray, computed as the integral of
              1 - f'(r) along the ray (Gauss-Bonnet; Gibbons and Werner 2008).
force_fields_curvature_relativity_c: Left: the cylinder (line) x (circle) in an oblique projection, with three geodesics: a generator
              (no momentum around the circle) and two helices of opposite sense (asserted: straight
              lines on the unrolled cylinder). Below: the waves cos(n chi) for n = 1, 2, 3 on the circle,
              which close up because n is an integer.
        Right: two geodesics of the metric dx^2 + dy^2 + (d chi + A)^2 over the plane with the uniform
              field A = (B / 2)(-y, x), for the momenta p = +1 and p = -1 around the circle, each drawn
              in the gauge centred on its own circle. Asserted by finite differences: p is conserved and
              the acceleration of the shadow is p B (v_y, -v_x), the Lorentz force; the shadow is a
              circle, run clockwise for p > 0 and anticlockwise for p < 0, and chi advances by 3 pi per
              turn, upwards for p > 0 and downwards for p < 0.
Run:  python3 figures/force_curvature.py <out_dir>
"""
import cmath
import math
import pathlib
import re
import sys

out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
out.mkdir(parents=True, exist_ok=True)
F = "font-family=\"'Inter', sans-serif\""
HEAD = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
        'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
        'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
BLUE, PINK, GOLD, PURPLE, WHITE, GREY, DIM = '#38bdf8', '#f472b6', '#fbbf24', '#a855f7', '#e2e8f0', '#94a3b8', '#64748b'
BG = '#050811'
SEP = 'rgba(148,163,184,0.22)'


def esc(s):
    return s.replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;')


def rich(s, size):
    """Escape a label; ^{...} becomes a raised and _{...} a lowered, smaller tspan."""
    parts = re.split(r'([\^_])\{([^}]*)\}', s)
    outp = esc(parts[0])
    for k in range(1, len(parts), 3):
        d = 0.42 * size if parts[k] == '^' else -0.28 * size
        outp += f'<tspan dy="{-d:.1f}" font-size="{0.72 * size:.1f}">{esc(parts[k + 1])}</tspan>'
        outp += f'<tspan dy="{d:.1f}">{esc(parts[k + 2])}</tspan>'
    return outp


def text(x, y, s, fill=WHITE, size=11, anchor=None, weight=None, style=None):
    a = f' text-anchor="{anchor}"' if anchor else ''
    w = f' font-weight="{weight}"' if weight else ''
    st = f' font-style="{style}"' if style else ''
    return f'  <text x="{x:.1f}" y="{y:.1f}" fill="{fill}" {F} font-size="{size}"{w}{st}{a}>{rich(s, size)}</text>'


def thin(pts, tol=0.05):
    """Drop the points that lie within `tol` pixels of the chord between their kept neighbours
    (Ramer-Douglas-Peucker), so that a curve keeps its shape and the SVG stays small."""
    pts = list(pts)
    if len(pts) < 3:
        return pts
    keep = [False] * len(pts)
    keep[0] = keep[-1] = True
    stack = [(0, len(pts) - 1)]
    while stack:
        i, j = stack.pop()
        (x0, y0), (x1, y1) = pts[i], pts[j]
        dx, dy = x1 - x0, y1 - y0
        n = math.hypot(dx, dy)
        far, at = 0.0, None
        for k in range(i + 1, j):
            px, py = pts[k][0] - x0, pts[k][1] - y0
            dist = abs(px * dy - py * dx) / n if n > 1e-12 else math.hypot(px, py)
            if dist > far:
                far, at = dist, k
        if at is not None and far > tol:
            keep[at] = True
            stack += [(i, at), (at, j)]
    return [q for q, flag in zip(pts, keep) if flag]


def poly(pts, color, width=1.6, dash=None, opacity=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' stroke-opacity="{opacity}"' if opacity is not None else ''
    p = ' '.join(f'{x:.1f},{y:.1f}' for x, y in thin(pts))
    return (f'  <polyline points="{p}" fill="none" stroke="{color}" stroke-width="{width}" '
            f'stroke-linejoin="round"{d}{o}/>')


def area(pts, fill):
    p = ' '.join(f'{x:.1f},{y:.1f}' for x, y in thin(pts))
    return f'  <polygon points="{p}" fill="{fill}" stroke="none"/>'


def line(p, q, color, width=1.4, dash=None, opacity=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    o = f' stroke-opacity="{opacity}"' if opacity is not None else ''
    return (f'  <line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{color}" '
            f'stroke-width="{width}"{d}{o}/>')


def head(tip, direction, color, size=7.0):
    """Filled arrowhead with its tip at `tip`, pointing along `direction` (screen coordinates)."""
    dx, dy = direction
    n = math.hypot(dx, dy)
    dx, dy = dx / n, dy / n
    bx, by = tip[0] - size * dx, tip[1] - size * dy
    l = (bx + 0.5 * size * dy, by - 0.5 * size * dx)
    r = (bx - 0.5 * size * dy, by + 0.5 * size * dx)
    return (f'  <path d="M {tip[0]:.1f} {tip[1]:.1f} L {l[0]:.1f} {l[1]:.1f} L {r[0]:.1f} {r[1]:.1f} Z" '
            f'fill="{color}"/>')


def dot(p, color, r=3.6, hollow=False):
    if hollow:
        return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{BG}" stroke="{color}" stroke-width="1.4"/>'
    return f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r}" fill="{color}" stroke="{BG}" stroke-width="1.0"/>'


def circ(p, r, stroke, fill='none', width=1.2, dash=None):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    return (f'  <circle cx="{p[0]:.1f}" cy="{p[1]:.1f}" r="{r:.1f}" fill="{fill}" stroke="{stroke}" '
            f'stroke-width="{width}"{d}/>')


def bisect(fn, lo, hi, n=80):
    """A root of the increasing function fn between lo and hi."""
    for _ in range(n):
        mid = 0.5 * (lo + hi)
        lo, hi = (mid, hi) if fn(mid) < 0 else (lo, mid)
    return 0.5 * (lo + hi)


def deg(x, lang, digits=1):
    s = f'{math.degrees(x):.{digits}f}°'
    return s.replace('.', ',') if lang == 'sr' else s


# ====================================================================== force_fields_curvature_relativity_a: Kepler and the squaring
ECC = (0.6, 1.0, 1.8)                                    # ellipse, parabola, hyperbola
COL = (BLUE, GOLD, PINK)
CX1, CY1, QPX = 190.0, 163.0, 24.0                       # the focus on the screen, pixels per r0
CX2, CY2, WPX = 405.0, 163.0, 40.0                       # the centre of the w-plane, pixels per sqrt(r0)
YCLIP = 100.0                                            # half the height of both windows, in pixels
PHI_S = 2.0 * math.pi / 3.0                              # the polar angle of the marked point


def orbit(e, phi):
    """The Kepler conic with a focus at 0 and the perihelion r0 = 1 on the positive real axis."""
    return (1.0 + e) / (1.0 + e * math.cos(phi)) * cmath.exp(1j * phi)


def root(e, phi):
    """The branch of sqrt(orbit) that is continuous for -pi < phi < pi."""
    z = orbit(e, phi)
    return math.sqrt(abs(z)) * cmath.exp(0.5j * phi)


def zs(z):
    return (CX1 + QPX * z.real, CY1 - QPX * z.imag)


def ws(w):
    return (CX2 + WPX * w.real, CY2 - WPX * w.imag)


def phi_end(e, height, px):
    """The largest polar angle at which the curve stays inside the window."""
    if e < 1.0:
        return math.pi
    top = math.pi if e == 1.0 else math.acos(-1.0 / e)
    return bisect(lambda p: height(e, p) * px - YCLIP, 0.0, top - 1e-9)


Z_END = [phi_end(e, lambda e_, p: orbit(e_, p).imag, QPX) for e in ECC]
W_END = [phi_end(e, lambda e_, p: root(e_, p).imag, WPX) for e in ECC]
N_A = 240
Z_CURVE = [[zs(orbit(e, -pe + 2.0 * pe * k / N_A)) for k in range(N_A + 1)] for e, pe in zip(ECC, Z_END)]
W_CURVE = [[root(e, -pe + 2.0 * pe * k / N_A) for k in range(N_A + 1)] for e, pe in zip(ECC, W_END)]

# the energies (alpha = 1, r0 = 1): E = -(1 - e) / 2, and the curvature of Jacobi's metric at the perihelion
ENERGY = [-(1.0 - e) / 2.0 for e in ECC]
K_PERI = [-E / (2.0 * (E + 1.0) ** 3) for E in ENERGY]
assert K_PERI[0] > 0 and K_PERI[1] == 0 and K_PERI[2] < 0
for e, E in zip(ECC, ENERGY):                            # the speed at the perihelion: v^2 = 2 (E + 1 / r0)
    assert abs(2.0 * (E + 1.0) - (1.0 + e)) < 1e-12
Q_APH = (1.0 + ECC[0]) / (1.0 - ECC[0])                  # the aphelion of the ellipse, here 4
B2_HYP = (ECC[2] + 1.0) / (ECC[2] - 1.0)                 # the hyperbola in the w-plane: x^2 - y^2 / B2 = 1
for k in range(1, 400):
    p = -math.pi + 2.0 * math.pi * k / 400
    w = root(ECC[0], p)
    assert abs(w * w - orbit(ECC[0], p)) < 1e-12
    assert abs(w.real ** 2 + w.imag ** 2 / Q_APH - 1.0) < 1e-12          # centre at 0, semi-axes 1 and 2
    if abs(p) < 2.6:
        assert abs(root(ECC[1], p).real - 1.0) < 1e-12                   # a straight line
    if abs(p) < math.acos(-1.0 / ECC[2]) - 0.05:
        w = root(ECC[2], p)
        assert abs(w.real ** 2 - w.imag ** 2 / B2_HYP - 1.0) < 1e-9
    for e in ECC:                                        # |dz| = 2 |w| |dw| along the curve
        if e < 1.0 or abs(p) < (2.6 if e == 1.0 else math.acos(-1.0 / e) - 0.05):
            h = 1e-6
            dz = (orbit(e, p + h) - orbit(e, p - h)) / (2 * h)
            dw = (root(e, p + h) - root(e, p - h)) / (2 * h)
            assert abs(abs(dz) - 2.0 * abs(root(e, p)) * abs(dw)) < 1e-6 * (1.0 + abs(dz))
Z_S, W_S = orbit(1.0, PHI_S), root(1.0, PHI_S)
assert abs(abs(Z_S) - 4.0) < 1e-12 and abs(W_S - (1.0 + 1j * math.sqrt(3.0))) < 1e-12

LA = {
    'en': dict(title='One field, three curvatures: Kepler’s orbits and the squaring z = w^{2}',
               sub=('orbit plane z: the focus is 0', 'plane w = √z: the centre is 0'),
               cap=('one perihelion r_{0}, three speeds', 'focus → centre,  angle φ → φ/2',
                    'E = 0: parabola → straight line')),
    'sr': dict(title='Једно поље, три кривине: Кеплерове орбите и квадрирање z = w^{2}',
               sub=('раван орбите z: жижа је 0', 'раван w = √z: центар је 0'),
               cap=('један перихел r_{0}, три брзине', 'жижа → центар,  угао φ → φ/2',
                    'E = 0: парабола → права')),
}
REGIME = ('E < 0 · K > 0', 'E = 0 · K = 0', 'E > 0 · K < 0')

for lang, T in LA.items():
    s = [HEAD, text(22, 30, T['title'], GREY, 12, weight='bold')]
    s.append(line((270, 44), (270, 304), SEP, 1.2))
    s.append(text(141, 52, T['sub'][0], WHITE, 11, 'middle', 'bold'))
    s.append(text(405, 52, T['sub'][1], WHITE, 11, 'middle', 'bold'))
    # ---- left: the orbits
    s.append(line(zs(0j), zs(1 + 0j), DIM, 1.0))
    s.append(line(zs(0j), zs(Z_S), DIM, 1.0, '3 3'))
    s.append(poly([(CX1 + 11 * math.cos(PHI_S * k / 24), CY1 - 11 * math.sin(PHI_S * k / 24))
                   for k in range(25)], GREY, 1.0))
    s.append(text(CX1 + 13.5, CY1 - 11.5, 'φ', GREY, 10.5, 'middle', None, 'italic'))
    for pts, col in zip(Z_CURVE, COL):
        s.append(poly(pts, col, 2.0))
    s.append(dot(zs(0j), WHITE, 4.6))
    s.append(text(CX1 - 9, CY1 + 16, '0', WHITE, 10.5, 'middle'))
    s.append(dot(zs(1 + 0j), WHITE, 3.0))
    s.append(text(CX1 + QPX + 6, CY1 + 4, 'r_{0}', WHITE, 10.5))
    s.append(dot(zs(Z_S), GOLD, 3.4))
    aph = zs(orbit(ECC[0], math.pi))
    s.append(text(aph[0] - 6, aph[1] + 4, REGIME[0], BLUE, 10.5, 'end', 'bold'))
    s.append(text(143, 240, REGIME[1], GOLD, 10.5, 'end', 'bold'))
    s.append(text(Z_CURVE[2][-1][0] + 11, 73, REGIME[2], PINK, 10.5, None, 'bold'))
    s.append(text(141, 284, T['cap'][0], GREY, 10.5, 'middle'))
    s.append(text(141, 300, 'K = −Eα / (2(Er + α)^{3})', WHITE, 10.5, 'middle'))
    # ---- right: the same orbits in the plane w = sqrt(z)
    s.append(line(ws(0j), ws(1 + 0j), DIM, 1.0))
    s.append(line(ws(0j), ws(W_S), DIM, 1.0, '3 3'))
    s.append(poly([(CX2 + 14 * math.cos(0.5 * PHI_S * k / 24), CY2 - 14 * math.sin(0.5 * PHI_S * k / 24))
                   for k in range(25)], GREY, 1.0))
    s.append(text(CX2 + 23.5, CY2 - 11.0, 'φ/2', GREY, 9.5, 'middle', None, 'italic'))
    for curve, col in zip(W_CURVE, COL):
        for sign in (1.0, -1.0):
            s.append(poly([ws(sign * w) for w in curve], col, 2.0))
    s.append(dot(ws(0j), WHITE, 4.6))
    s.append(text(CX2 - 9, CY2 + 16, '0', WHITE, 10.5, 'middle'))
    s.append(dot(ws(1 + 0j), WHITE, 3.0))
    s.append(dot(ws(-1 + 0j), WHITE, 3.0))
    s.append(text(CX2 + WPX + 7, CY2 + 4, '√r_{0}', WHITE, 10.5))
    s.append(dot(ws(W_S), GOLD, 3.4))
    s.append(dot(ws(-W_S), GOLD, 3.0, hollow=True))
    s.append(text(405, 284, T['cap'][1], WHITE, 10.5, 'middle'))
    s.append(text(405, 300, T['cap'][2], GOLD, 10.5, 'middle', 'bold'))
    s.append('</svg>')
    (out / f'force_fields_curvature_relativity_a_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

# ====================================================================== force_fields_curvature_relativity_b, left: the slice of a star
RS, RSTAR = 1.0, 3.0                                     # the Schwarzschild radius and the radius of the star
RHAT = math.sqrt(RSTAR ** 3 / RS)                        # the radius of the sphere inside
R_MAX = 6.6
SX0, YJ, SPX = 141.0, 198.0, 17.0                        # the axis, the level of the junction, pixels per r_s


def z_in(r):
    return RHAT - math.sqrt(RHAT ** 2 - r ** 2)


Z_J = z_in(RSTAR)


def z_out(r):
    return 2.0 * math.sqrt(RS * (r - RS)) - 2.0 * math.sqrt(RS * (RSTAR - RS)) + Z_J


def gauss_rev(zf, r, h=1e-4):
    """Gaussian curvature of the surface of revolution z = zf(r): z' z'' / (r (1 + z'^2)^2)."""
    z1 = (zf(r + h) - zf(r - h)) / (2 * h)
    z2 = (zf(r + h) - 2 * zf(r) + zf(r - h)) / h ** 2
    return z1 * z2 / (r * (1 + z1 ** 2) ** 2)


assert abs(z_in(RSTAR) - z_out(RSTAR)) < 1e-12
slope_in = RSTAR / math.sqrt(RHAT ** 2 - RSTAR ** 2)
slope_out = math.sqrt(RS / (RSTAR - RS))
assert abs(slope_in - slope_out) < 1e-12                 # the two surfaces have one tangent plane at r = R
for r in (0.5, 1.5, 2.5):
    assert abs(gauss_rev(z_in, r) - RS / RSTAR ** 3) < 1e-6
for r in (3.5, 4.5, 6.0):
    assert abs(gauss_rev(z_out, r) + RS / (2.0 * r ** 3)) < 1e-6
CAP_ANGLE = math.asin(RSTAR / RHAT)                      # the polar angle of the rim of the cap
assert abs(math.degrees(CAP_ANGLE) - 35.2644) < 1e-3


def star(r, z):
    return (SX0 + SPX * r, YJ - SPX * (z - Z_J))


CAP = [star(r, z_in(abs(r))) for r in [RSTAR * k / 60 for k in range(-60, 61)]]
ARM = [star(r, z_out(r)) for r in [RSTAR + (R_MAX - RSTAR) * k / 60 for k in range(61)]]
ARM_L = [(2 * SX0 - x, y) for x, y in ARM]
THROAT = [star(r, z_out(r)) for r in [RS + (RSTAR - RS) * (k / 60) ** 2 for k in range(61)]]
THROAT_L = [(2 * SX0 - x, y) for x, y in THROAT]
MORE = [star(RHAT * math.sin(a), RHAT * (1 - math.cos(a)))
        for a in [CAP_ANGLE + (math.radians(56.0) - CAP_ANGLE) * k / 30 for k in range(31)]]
MORE_L = [(2 * SX0 - x, y) for x, y in MORE]
CENTRE = star(0.0, RHAT)

# ====================================================================== force_fields_curvature_relativity_b, right: the lens
B_IMP = 14.0                                             # the impact parameter in units of m = G M / c^2


def ray(b, cubic, step=2.0e-4):
    """Integrate u'' = -u + cubic u^2 + (1 - cubic / 3) / b^2 from u = 0, u' = 1 / b (psi = pi - phi)
    until u returns to 0. cubic = 3: light in the Schwarzschild metric. cubic = 0: Newton's particle
    with the speed c at infinity. Returns the points (psi, u) and the angle at which u = 0 again."""
    src = 0.0 if cubic else 1.0 / b ** 2

    def acc(u):
        return -u + cubic * u * u + src

    psi, u, v, pts = 0.0, 0.0, 1.0 / b, [(0.0, 0.0)]
    while True:
        k1u, k1v = v, acc(u)
        k2u, k2v = v + 0.5 * step * k1v, acc(u + 0.5 * step * k1u)
        k3u, k3v = v + 0.5 * step * k2v, acc(u + 0.5 * step * k2u)
        k4u, k4v = v + step * k3v, acc(u + step * k3u)
        un = u + step * (k1u + 2 * k2u + 2 * k3u + k4u) / 6.0
        vn = v + step * (k1v + 2 * k2v + 2 * k3v + k4v) / 6.0
        if un < 0.0:
            return pts, psi + step * u / (u - un)
        psi, u, v = psi + step, un, vn
        pts.append((psi, u))
        if cubic:                                        # the first integral u'^2 = 1/b^2 - u^2 (1 - 2u)
            assert abs(v * v - 1.0 / b ** 2 + u * u * (1.0 - 2.0 * u)) < 1e-10


def far_side(pts, end, one_minus_fprime):
    """The integral of 1 - f'(r) along the ray: minus the total curvature of the far side."""
    tot, prev = 0.0, None
    for psi, u in pts + [(end, 0.0)]:
        g = one_minus_fprime(u)
        if prev is not None:
            tot += 0.5 * (g + prev[1]) * (psi - prev[0])
        prev = (psi, g)
    return tot


EIN, EIN_END = ray(B_IMP, 3.0)
NEW, NEW_END = ray(B_IMP, 0.0)
DEFL_E, DEFL_N = EIN_END - math.pi, NEW_END - math.pi
x_ = 1.0 / B_IMP
SERIES = 4 * x_ + 15 * math.pi / 4 * x_ ** 2 + 128.0 / 3.0 * x_ ** 3
assert abs(DEFL_N - 2.0 * math.atan(1.0 / B_IMP)) < 1e-7
assert 0.0 < DEFL_E - SERIES < 3465 * math.pi / 64 * x_ ** 4 * 1.5      # the next term of the series
for psi, u in NEW[::500]:                                # Newton's ray is the exact hyperbola
    assert abs(u - ((1 - math.cos(psi)) / B_IMP ** 2 + math.sin(psi) / B_IMP)) < 1e-9
# Gauss-Bonnet: deflection = -(total curvature of the far side) = integral of (1 - f') along the ray
GB_E = far_side(EIN, EIN_END, lambda u: 1.0 - (1.0 - 3.0 * u) / math.sqrt(1.0 - 2.0 * u))
GB_N = far_side(NEW, NEW_END, lambda u: u / (1.0 + 2.0 * u))
assert abs(GB_E - DEFL_E) < 1e-6 and abs(GB_N - DEFL_N) < 1e-6
LX, LY, LPX = 405.0, 204.0, 4.2                          # the lens on the screen, pixels per m
X_L, X_R = 284.0, 528.0


def lens_pts(pts):
    res = []
    for psi, u in pts:
        if u <= 0.0:
            continue
        x, y = -math.cos(psi) / u, math.sin(psi) / u
        if X_L <= LX + LPX * x <= X_R:
            res.append((LX + LPX * x, LY - LPX * y))
    return res


EIN_PTS, NEW_PTS = lens_pts(EIN[::25]), lens_pts(NEW[::25])
Y_IN = LY - LPX * B_IMP                                  # the height of the incoming ray on the screen
assert abs(EIN_PTS[0][1] - Y_IN) < 1.0 and abs(NEW_PTS[0][1] - Y_IN) < 1.0

LBT = {
    'en': dict(title='Space near a star: a cap inside, a saddle outside, and a lens',
               sub=('the slice t = const of a uniform star', 'the far side D bends the ray'),
               inside='inside: K = r_{s}/R^{3} > 0', outside='outside: K = −r_{s}/(2r^{3}) < 0',
               cap=('drawn for R = 3r_{s}; dashed: the sphere', 'and the paraboloid, continued',
                    'b = 7r_{s}; horizon r_{s}, photon sphere 1.5r_{s}', 'for b ≫ r_{s} the ratio tends to 2'),
               newton='Newton', einstein='Einstein'),
    'sr': dict(title='Простор код звезде: капа унутра, седло споља и сочиво',
               sub=('пресек t = const униформне звезде', 'даља страна D савија зрак'),
               inside='унутра: K = r_{s}/R^{3} > 0', outside='споља: K = −r_{s}/(2r^{3}) < 0',
               cap=('нацртано за R = 3r_{s}; испрекидано:', 'сфера и параболоид, продужени',
                    'b = 7r_{s}; хоризонт r_{s}, фотонска сфера 1,5r_{s}', 'за b ≫ r_{s} однос тежи ка 2'),
               newton='Њутн', einstein='Ајнштајн'),
}

for lang, T in LBT.items():
    s = [HEAD, text(22, 30, T['title'], GREY, 12, weight='bold')]
    s.append(line((270, 44), (270, 304), SEP, 1.2))
    s.append(text(141, 52, T['sub'][0], WHITE, 11, 'middle', 'bold'))
    s.append(text(405, 52, T['sub'][1], WHITE, 11, 'middle', 'bold'))
    # ---- left: the cap and the paraboloid
    s.append(text(141, 78, T['inside'], BLUE, 10.5, 'middle', 'bold'))
    s.append(text(141, 96, T['outside'], PINK, 10.5, 'middle', 'bold'))
    s.append(line(CENTRE, star(0.0, 0.0), DIM, 1.0, '3 3'))
    s.append(line(CENTRE, star(RSTAR, Z_J), GREY, 1.0, '3 3'))
    s.append(poly(MORE, BLUE, 1.3, '4 3', 0.7))
    s.append(poly(MORE_L, BLUE, 1.3, '4 3', 0.7))
    s.append(poly(THROAT, PINK, 1.3, '4 3', 0.7))
    s.append(poly(THROAT_L, PINK, 1.3, '4 3', 0.7))
    s.append(poly(ARM, PINK, 2.2))
    s.append(poly(ARM_L, PINK, 2.2))
    s.append(poly(CAP, BLUE, 2.4))
    for sg in (1.0, -1.0):
        s.append(dot(star(sg * RSTAR, Z_J), WHITE, 3.2))
    s.append(dot(CENTRE, GREY, 2.6))
    mid = (0.5 * (CENTRE[0] + star(RSTAR, Z_J)[0]), 0.5 * (CENTRE[1] + star(RSTAR, Z_J)[1]))
    s.append(text(mid[0] + 7, mid[1] - 4, '√(R^{3}/r_{s})', GREY, 10))
    y_ax = star(RS, z_out(RS))[1] + 10.0
    s.append(line((SX0 - SPX * R_MAX, y_ax), (SX0 + SPX * R_MAX, y_ax), DIM, 1.0))
    for r, lab in ((0.0, '0'), (RS, 'r_{s}'), (RSTAR, 'R')):
        x = SX0 + SPX * r
        s.append(line((x, y_ax - 3), (x, y_ax + 3), GREY, 1.0))
        s.append(text(x, y_ax + 14, lab, GREY, 9.5, 'middle'))
    s.append(line(star(RSTAR, Z_J), (SX0 + SPX * RSTAR, y_ax), DIM, 1.0, '2 3'))
    s.append(text(SX0 + SPX * R_MAX, y_ax + 14, 'r', GREY, 9.5, 'end', None, 'italic'))
    s.append(text(141, 288, T['cap'][0], GREY, 10, 'middle'))
    s.append(text(141, 302, T['cap'][1], GREY, 10, 'middle'))
    # ---- right: the two rays and the far side
    s.append(area(EIN_PTS + [(X_R, 62.0), (X_L, 62.0)], 'rgba(244,114,182,0.11)'))
    s.append(line((X_L, Y_IN), (X_R, Y_IN), DIM, 1.0, '3 3'))
    s.append(line((X_L, LY), (LX, LY), DIM, 1.0, '3 3'))
    xb = X_L + 14.0
    s.append(line((xb, LY - 2), (xb, Y_IN + 2), GREY, 1.0))
    s.append(head((xb, Y_IN + 1), (0, -1), GREY, 5.0))
    s.append(head((xb, LY - 1), (0, 1), GREY, 5.0))
    s.append(text(xb + 6, 0.5 * (LY + Y_IN) + 4, 'b', GREY, 10.5, None, None, 'italic'))
    s.append(poly(NEW_PTS, GOLD, 1.8))
    s.append(poly(EIN_PTS, PINK, 2.2))
    s.append(head(NEW_PTS[-1], (NEW_PTS[-1][0] - NEW_PTS[-6][0], NEW_PTS[-1][1] - NEW_PTS[-6][1]), GOLD, 6.5))
    s.append(head(EIN_PTS[-1], (EIN_PTS[-1][0] - EIN_PTS[-6][0], EIN_PTS[-1][1] - EIN_PTS[-6][1]), PINK, 6.5))
    s.append(circ((LX, LY), 3.0 * LPX, GREY, 'none', 1.0, '3 3'))
    s.append(circ((LX, LY), 2.0 * LPX, WHITE, '#1e293b', 1.3))
    s.append(text(LX, LY + 3.0 * LPX + 14, 'M', WHITE, 10.5, 'middle', None, 'italic'))
    s.append(text(X_L + 60, 84, 'δ = −∬_{D} K dA', WHITE, 11.5))
    s.append(text(X_L + 60, 104, 'K < 0', PINK, 10.5, None, 'bold'))
    s.append(text(X_R - 2, Y_IN - 7, T['newton'] + ' ' + deg(DEFL_N, lang), GOLD, 10, 'end', 'bold'))
    s.append(text(X_R - 2, EIN_PTS[-1][1] + 19, T['einstein'] + ' ' + deg(DEFL_E, lang), PINK, 10, 'end', 'bold'))
    s.append(text(405, 288, T['cap'][2], GREY, 10, 'middle'))
    s.append(text(405, 302, T['cap'][3], WHITE, 10, 'middle'))
    s.append('</svg>')
    (out / f'force_fields_curvature_relativity_b_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

print('force_fields_curvature_relativity_b: sphere radius', round(RHAT, 4), 'r_s, cap angle', round(math.degrees(CAP_ANGLE), 2),
      'deg | b = 14 m: Einstein', round(math.degrees(DEFL_E), 3), 'deg, Newton', round(math.degrees(DEFL_N), 3),
      'deg, ratio', round(DEFL_E / DEFL_N, 3), '| Gauss-Bonnet:', round(math.degrees(GB_E), 3),
      round(math.degrees(GB_N), 3))

# ====================================================================== force_fields_curvature_relativity_c, left: the cylinder
CYL_X0, CYL_X1, CYL_Y, CYL_R, CYL_D = 40.0, 234.0, 110.0, 26.0, 0.34
TURNS = 2.0


def cyl(x, th):
    """Oblique projection of the point (x, R cos th, R sin th); cos th < 0 is the near half."""
    return (x + CYL_D * CYL_R * math.cos(th), CYL_Y - CYL_R * math.sin(th))


def runs(curve):
    """Split a list of (x, th) into runs on the near half and runs on the far half."""
    res, cur, near = [], [], None
    for x, th in curve:
        n = math.cos(th) < 0.0
        if near is not None and n != near:
            cur.append(cyl(x, th))
            res.append((near, cur))
            cur = []
        cur.append(cyl(x, th))
        near = n
    res.append((near, cur))
    return res


def helix(th0, sense, n=400):
    return [(CYL_X0 + (CYL_X1 - CYL_X0) * k / n, th0 + sense * 2.0 * math.pi * TURNS * k / n) for k in range(n + 1)]


HEL_P, HEL_M = helix(math.radians(150.0), 1.0), helix(math.radians(215.0), -1.0)
for hel in (HEL_P, HEL_M):                               # a straight line on the unrolled cylinder
    slopes = {round((b[1] - a[1]) / (b[0] - a[0]), 9) for a, b in zip(hel, hel[1:])}
    assert len(slopes) == 1
    assert math.cos(hel[0][1]) < 0 and math.cos(hel[-1][1]) < 0          # both ends on the near half
WAVE_X, WAVE_Y, WAVE_R, WAVE_A = (62.0, 141.0, 220.0), 205.0, 21.0, 4.6
for n in (1, 2, 3):                                      # exp(i n chi) closes up around the circle
    assert abs(cmath.exp(1j * n * 2.0 * math.pi) - 1.0) < 1e-12
assert abs(cmath.exp(1j * 1.5 * 2.0 * math.pi) - 1.0) > 1.0              # and a half-integer does not

# ====================================================================== force_fields_curvature_relativity_c, right: a uniform field
KK_R, KK_B, KK_RAD = 1.0, 1.0, 1.0                        # the radius of the circle, the field, the orbit


def kk_curve(p, t):
    """The geodesic with momentum p around the circle: (x, y, chi) at the parameter t."""
    om = -p * KK_B                                       # the angular velocity of the shadow
    chi_dot = p / KK_R ** 2 - 0.5 * KK_B * KK_RAD ** 2 * om
    return (KK_RAD * math.cos(om * t), KK_RAD * math.sin(om * t), chi_dot * t)


for p in (1.0, -1.0):
    for t in (0.3, 1.7, 4.0):
        h = 1e-4
        a, b, c = kk_curve(p, t - h), kk_curve(p, t), kk_curve(p, t + h)
        v = [(c[i] - a[i]) / (2 * h) for i in range(3)]
        acc = [(c[i] - 2 * b[i] + a[i]) / h ** 2 for i in range(3)]
        a_dot_v = 0.5 * KK_B * (b[0] * v[1] - b[1] * v[0])               # A = (B / 2)(-y, x)
        assert abs(KK_R ** 2 * (v[2] + a_dot_v) - p) < 1e-6              # the momentum around the circle
        assert abs(acc[0] - p * KK_B * v[1]) < 1e-5 and abs(acc[1] + p * KK_B * v[0]) < 1e-5   # Lorentz
        assert abs(acc[2]) < 1e-5
    turn = 2.0 * math.pi / abs(p * KK_B)
    assert abs(kk_curve(p, turn)[2] - p * 3.0 * math.pi) < 1e-12         # chi advances by 3 pi per turn
assert kk_curve(1.0, 0.1)[1] < 0 < kk_curve(-1.0, 0.1)[1]                # clockwise and anticlockwise
KX, KY0, KRX, KSQ, KCHI = (352.0, 468.0), 246.0, 38.0, 0.36, 46.0 / (3.0 * math.pi)
KTURNS = 2.5
KTOP = KTURNS * 3.0 * math.pi                      # the range of chi that is drawn


def kk_screen(cx, p, t):
    x, y, chi = kk_curve(p, t)
    if p < 0:
        chi += KTOP                                      # the falling curve starts at the top
    return (cx + KRX * x, KY0 - KSQ * KRX * y - KCHI * chi), y


def kk_runs(cx, p, n=500):
    res, cur, near = [], [], None
    for k in range(n + 1):
        pt, y = kk_screen(cx, p, KTURNS * 2.0 * math.pi * k / n)
        f = y <= 0.0
        if near is not None and f != near:
            cur.append(pt)
            res.append((near, cur))
            cur = []
        cur.append(pt)
        near = f
    res.append((near, cur))
    return res


LC = {
    'en': dict(title='Kaluza–Klein: charge is momentum around a hidden circle',
               sub=('no field: space × circle', 'over a uniform field B'),
               legend=('q > 0', 'q = 0', 'q < 0'),
               mid='once around = 2πR_{5};  winding sense = sign of q',
               cap=('the wave closes around the circle:', 'p_{χ} = nħ,   q = ne',
                    'in 5D: a geodesic, no force', 'its shadow: the circle of the Lorentz force')),
    'sr': dict(title='Калуца–Клајн: наелектрисање је импулс око скривене кружнице',
               sub=('без поља: простор × кружница', 'над униформним пољем B'),
               legend=('q > 0', 'q = 0', 'q < 0'),
               mid='једном около = 2πR_{5};  смер намотавања = знак q',
               cap=('талас се затвара око кружнице:', 'p_{χ} = nħ,   q = ne',
                    'у 5D: геодезијска линија, без силе', 'њена сенка: кружница Лоренцове силе')),
}

for lang, T in LC.items():
    s = [HEAD, text(22, 30, T['title'], GREY, 12, weight='bold')]
    s.append(line((270, 44), (270, 304), SEP, 1.2))
    s.append(text(141, 52, T['sub'][0], WHITE, 11, 'middle', 'bold'))
    s.append(text(405, 52, T['sub'][1], WHITE, 11, 'middle', 'bold'))
    # ---- left: the cylinder with three geodesics
    s.append(text(CYL_X0 - 8, 76, T['legend'][0], GOLD, 10.5, None, 'bold'))
    s.append(text(141, 76, T['legend'][1], WHITE, 10.5, 'middle', 'bold'))
    s.append(text(CYL_X1 + 8, 76, T['legend'][2], PURPLE, 10.5, 'end', 'bold'))
    half = [k * math.pi / 40 for k in range(41)]
    s.append(poly([cyl(CYL_X0, 0.5 * math.pi + a) for a in half], GREY, 1.2))
    s.append(poly([cyl(CYL_X0, -0.5 * math.pi + a) for a in half], GREY, 1.0, '3 3', 0.6))
    s.append(poly([cyl(CYL_X1, 2 * a) for a in half], GREY, 1.2))
    s.append(line(cyl(CYL_X0, 0.5 * math.pi), cyl(CYL_X1, 0.5 * math.pi), GREY, 1.2))
    s.append(line(cyl(CYL_X0, -0.5 * math.pi), cyl(CYL_X1, -0.5 * math.pi), GREY, 1.2))
    for hel, col in ((HEL_P, GOLD), (HEL_M, PURPLE)):
        for near, pts in runs(hel):
            s.append(poly(pts, col, 2.0 if near else 1.2, None if near else '3 3', None if near else 0.55))
        a, b = cyl(*hel[-8]), cyl(*hel[-1])
        s.append(head(b, (b[0] - a[0], b[1] - a[1]), col, 6.5))
    s.append(line(cyl(CYL_X0, math.pi), cyl(CYL_X1, math.pi), WHITE, 1.6))
    s.append(head(cyl(CYL_X1, math.pi), (1, 0), WHITE, 6.5))
    s.append(text(141, 156, T['mid'], GREY, 10, 'middle'))
    for n, wx in zip((1, 2, 3), WAVE_X):
        s.append(circ((wx, WAVE_Y), WAVE_R, DIM, 'none', 1.0, '3 3'))
        s.append(poly([(wx + (WAVE_R + WAVE_A * math.cos(n * a)) * math.cos(a),
                        WAVE_Y - (WAVE_R + WAVE_A * math.cos(n * a)) * math.sin(a))
                       for a in [2.0 * math.pi * k / 180 for k in range(181)]], GOLD, 1.8))
        s.append(text(wx, WAVE_Y + WAVE_R + 22, f'n = {n}', GREY, 10, 'middle'))
    s.append(text(141, 284, T['cap'][0], GREY, 10.5, 'middle'))
    s.append(text(141, 300, T['cap'][1], GOLD, 10.5, 'middle', 'bold'))
    # ---- right: two geodesics over a uniform field and their shadows
    ax = 292.0
    top = KY0 - KCHI * KTOP - 22.0
    s.append(line((ax, KY0 + 10), (ax, top + 6), GREY, 1.1))
    s.append(head((ax, top), (0, -1), GREY, 6.0))
    s.append(text(ax + 7, top + 6, 'χ', GREY, 11, None, None, 'italic'))
    for k in range(4):
        y = KY0 - KCHI * 2.0 * math.pi * k
        s.append(line((ax - 3, y), (ax + 3, y), GREY, 1.0))
        s.append(text(ax - 6, y + 3.5, '0' if k == 0 else f'{2 * k}π', GREY, 9, 'end'))
    for cx, p, col, lab in ((KX[0], 1.0, GOLD, T['legend'][0]), (KX[1], -1.0, PURPLE, T['legend'][2])):
        ring = [(cx + KRX * math.cos(a), KY0 - KSQ * KRX * math.sin(a))
                for a in [2.0 * math.pi * k / 120 for k in range(121)]]
        s.append(poly(ring, WHITE, 1.5))
        for sx in (-1.0, 1.0):
            s.append(line((cx + sx * KRX, KY0), (cx + sx * KRX, KY0 - KCHI * KTOP), DIM, 1.0, '2 3'))
        for near, pts in kk_runs(cx, p):
            s.append(poly(pts, col, 2.0 if near else 1.2, None, None if near else 0.5))
        # the direction of travel: chi rises for p > 0 and falls for p < 0
        t_end = KTURNS * 2.0 * math.pi
        a, b = kk_screen(cx, p, t_end - 0.12)[0], kk_screen(cx, p, t_end)[0]
        s.append(head(b, (b[0] - a[0], b[1] - a[1]), col, 6.5))
        front = (cx, KY0 + KSQ * KRX)                     # the nearest point of the shadow
        s.append(head((front[0] - p * 4.0, front[1]), (-p, 0), WHITE, 6.5))
        s.append(text(cx, top + 6, lab, col, 10.5, 'middle', 'bold'))
    s.append(text(405, 284, T['cap'][2], GREY, 10.5, 'middle'))
    s.append(text(405, 300, T['cap'][3], WHITE, 10.5, 'middle'))
    s.append('</svg>')
    (out / f'force_fields_curvature_relativity_c_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')

print('wrote force_fields_curvature_relativity_a/b/c (en, sr) to', out)
