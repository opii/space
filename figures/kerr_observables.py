"""Figures for lesson `pulsars_kerr_observables` (measuring a black hole: the last stable orbit, the iron line, pulsar timing).

Figure 1 (isco_*.svg). Left: the radius of the last stable circular orbit in the equatorial plane
of Kerr's black hole as a function of the spin a_* (negative a_*: the orbit turns against the hole),
with the circular orbit of light and the horizon. Right: the energy 1 - E that matter gives up on its
way to that orbit. The formulas of Bardeen, Press and Teukolsky (1972) are checked against the metric
itself: the angular velocity, the energy and the angular momentum of a circular geodesic are computed
from the derivatives of the metric, and the last stable orbit is found as the minimum of the energy.

Figure 2 (line_*.svg): the profile of a spectral line from a disc of circular orbits around a
Schwarzschild black hole, seen under 30 and 60 degrees. Every point of the disc is traced to the sky
of the observer along its light ray (the angle swept by a ray is a quadrature, inverted by a table and
checked against the integrated ray equation); a cell of the disc counts with g^3 times its emissivity
times the area of its image, g being the ratio of the observed and the emitted energy.

Figure 3 (pulsar_*.svg). Left: Shapiro's delay of the pulses of the double pulsar over one orbit.
Right: the plane of the two masses, with the curves that five measured quantities give in general
relativity; they pass through one point.

The script also checks every number of the worked examples and of the exercises.

Usage: python3 figures/kerr_observables.py <out_dir>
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
BG = '#050811'


def rich(s, size):
    """^{...} becomes a raised and _{...} a lowered, smaller tspan."""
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


def polyline(points, color, width, dash=None, opacity=None, fill='none', fill_opacity=None):
    d = 'M ' + ' L '.join(f'{x:.2f} {y:.2f}' for x, y in points) + (' Z' if fill != 'none' else '')
    extra = (f' stroke-dasharray="{dash}"' if dash else '') + (f' stroke-opacity="{opacity}"' if opacity else '')
    extra += f' fill-opacity="{fill_opacity}"' if fill_opacity else ''
    return (f'  <path d="{d}" fill="{fill}" stroke="{color}" stroke-width="{width}" stroke-linejoin="round" '
            f'stroke-linecap="round"{extra}/>')


def line(p, q, color, width, dash=None, opacity=None):
    return polyline([p, q], color, width, dash, opacity)


def dot(p, r, color, stroke=None, fill=None):
    s = f' stroke="{stroke}" stroke-width="1.3"' if stroke else ''
    return f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r}" fill="{fill or color}"{s}/>'


def ring(p, r, color, width, dash=None, fill='none', fill_opacity=None):
    extra = f' stroke-dasharray="{dash}"' if dash else ''
    extra += f' fill-opacity="{fill_opacity}"' if fill_opacity else ''
    return (f'  <circle cx="{p[0]:.2f}" cy="{p[1]:.2f}" r="{r:.2f}" fill="{fill}" stroke="{color}" '
            f'stroke-width="{width}"{extra}/>')


def arrow(p, q, color, width, head=5.0):
    """A segment from p to q with a filled head at q."""
    dx, dy = q[0] - p[0], q[1] - p[1]
    n = math.hypot(dx, dy)
    ux, uy = dx / n, dy / n
    base = (q[0] - head * ux, q[1] - head * uy)
    left = (base[0] - 0.45 * head * uy, base[1] + 0.45 * head * ux)
    right = (base[0] + 0.45 * head * uy, base[1] - 0.45 * head * ux)
    return [line(p, base, color, width), polyline([q, left, right], color, 0.6, fill=color)]


def num(x, lang, digits=2):
    s = f'{x:.{digits}f}'.replace('-', '−')
    return s.replace('.', ',') if lang == 'sr' else s


def write(name, lang, body):
    svg = '\n'.join([SVG_OPEN] + body + ['</svg>']) + '\n'
    assert '\n\n' not in svg
    (OUT / f'{name}_{lang}.svg').write_text(svg, encoding='utf-8')


def rk4(f, s, h):
    k1 = f(s)
    k2 = f(tuple(x + h / 2 * k for x, k in zip(s, k1)))
    k3 = f(tuple(x + h / 2 * k for x, k in zip(s, k2)))
    k4 = f(tuple(x + h * k for x, k in zip(s, k3)))
    return tuple(x + h / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(s, k1, k2, k3, k4))


def close(a, b, tol):
    return abs(a - b) <= tol


def rel(a, b, tol):
    return abs(a - b) <= tol * abs(b)


C = 299792458.0
GM_SUN = 1.32712440018e20
T_SUN = GM_SUN / C ** 3            # 4.925490947e-6 s
PC = 3.0856775814913673e16
YEAR = 365.25 * 86400
DAY = 86400.0
ARCSEC = math.pi / 180 / 3600
KEV0 = 6.4


# ------------------------------------------------------------------ 1. equatorial circular orbits of Kerr
# units G = M = c = 1; a is the spin with -1 <= a <= 1 (a < 0: the orbit turns against the hole)
def metric(r, a):
    """g_tt, g_tphi, g_phiphi of Kerr's metric in the equatorial plane."""
    return -(1 - 2 / r), -2 * a / r, r * r + a * a + 2 * a * a / r


def dmetric(r, a, h=1e-5):
    lo, hi = metric(r - h, a), metric(r + h, a)
    return tuple((y - x) / (2 * h) for x, y in zip(lo, hi))


def orbit_numeric(r, a):
    """Omega, E, L of the circular geodesic, straight from the metric: d/dr of g(u, u) = 0."""
    gtt, gtp, gpp = metric(r, a)
    dtt, dtp, dpp = dmetric(r, a)
    # dpp W^2 + 2 dtp W + dtt = 0, the root that turns with phi
    W = (-dtp + math.sqrt(dtp * dtp - dpp * dtt)) / dpp
    ut = 1 / math.sqrt(-(gtt + 2 * W * gtp + W * W * gpp))
    return W, -(gtt + W * gtp) * ut, (gtp + W * gpp) * ut, 1 / ut


def omega(r, a):
    return 1 / (r ** 1.5 + a)


def energy(r, a):
    return (r ** 1.5 - 2 * math.sqrt(r) + a) / (r ** 0.75 * math.sqrt(r ** 1.5 - 3 * math.sqrt(r) + 2 * a))


def momentum(r, a):
    return (r * r - 2 * a * math.sqrt(r) + a * a) / (r ** 0.75 * math.sqrt(r ** 1.5 - 3 * math.sqrt(r) + 2 * a))


def redshift_face_on(r, a):
    return math.sqrt(1 - 3 / r + 2 * a / r ** 1.5) / (1 + a / r ** 1.5)


def isco(a):
    """Bardeen, Press and Teukolsky (1972); a < 0 is the retrograde orbit."""
    z1 = 1 + (1 - a * a) ** (1 / 3) * ((1 + abs(a)) ** (1 / 3) + (1 - abs(a)) ** (1 / 3))
    z2 = math.sqrt(3 * a * a + z1 * z1)
    root = math.sqrt((3 - z1) * (3 + z1 + 2 * z2))
    return 3 + z2 - root if a >= 0 else 3 + z2 + root


def isco_numeric(a):
    """The radius where the energy of the circular orbits is least."""
    def dE(r):
        h = 1e-6 * r
        return orbit_numeric(r + h, a)[1] - orbit_numeric(r - h, a)[1]
    lo, hi = photon_orbit(a) * 1.02, 12.0
    assert dE(lo) < 0 < dE(hi)
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if dE(mid) < 0 else (lo, mid)
    return (lo + hi) / 2


def photon_orbit(a):
    return 2 * (1 + math.cos(2 / 3 * math.acos(-a)))


def horizon(a):
    return 1 + math.sqrt(1 - a * a)


def efficiency(a):
    return 1 - math.sqrt(1 - 2 / (3 * isco(a)))


def check_kerr():
    for a in (-1.0, -0.6, 0.0, 0.3, 0.5, 0.9, 0.998):
        for r in (isco(a) * 1.0001, isco(a) * 1.7, 12.0, 40.0):
            W, E, L, g = orbit_numeric(r, a)
            assert rel(W, omega(r, a), 1e-7), (a, r, W, omega(r, a))
            assert rel(E, energy(r, a), 1e-7) and rel(L, momentum(r, a), 1e-7)
            assert rel(g, redshift_face_on(r, a), 1e-7)
            # the equation of the circular orbits, (r^3 - a^2) W^2 + 2 a W - 1 = 0
            assert close((r ** 3 - a * a) * W * W + 2 * a * W - 1, 0, 1e-6)
        ri = isco(a)
        if abs(a) < 0.99:                      # near a = 1 the minimum of E is too flat for the search
            assert rel(isco_numeric(a), ri, 2e-5), (a, isco_numeric(a), ri)
        x = math.sqrt(ri)
        assert close(x ** 4 - 6 * x * x + 8 * a * x - 3 * a * a, 0, 1e-9)       # the quartic of the last stable orbit
        assert close(energy(ri, a) ** 2, 1 - 2 / (3 * ri), 1e-9)               # E^2 = 1 - 2/(3r) there
        assert close(photon_orbit(a) ** 1.5 - 3 * math.sqrt(photon_orbit(a)) + 2 * a, 0, 1e-9)
    table = {-1.0: (9.0, 0.03775), 0.0: (6.0, 0.05719), 0.5: (4.2330, 0.08212), 0.9: (2.3209, 0.15575),
             0.998: (1.2370, 0.32099), 1.0: (1.0, 0.42265)}
    for a, (ri, eta) in table.items():
        assert close(isco(a), ri, 6e-5) and close(efficiency(a), eta, 6e-6), (a, isco(a), efficiency(a))
    assert close(1 - 1 / math.sqrt(3), 0.42265, 1e-5) and close(1 - math.sqrt(25 / 27), 0.03775, 1e-5)
    # the red end of the line seen face on, 6.4 keV times the redshift on the last stable orbit
    red = {a: KEV0 * redshift_face_on(isco(a), a) for a in (0.0, 0.5, 0.9, 0.998)}
    assert close(red[0.0], KEV0 / math.sqrt(2), 1e-12) and close(red[0.0], 4.525, 1e-3)
    assert close(red[0.5], 3.857, 2e-3) and close(red[0.9], 2.374, 2e-3) and close(red[0.998], 0.593, 2e-3), red
    # frequencies for ten solar masses
    f0 = 1 / (2 * math.pi * 10 * T_SUN)
    freq = {a: f0 * omega(isco(a), a) for a in (0.0, 0.9, 0.998, 1.0)}
    assert close(freq[0.0], 219.9, 0.1) and close(freq[0.9], 728.5, 0.5) and close(freq[0.998], 1361.2, 1.0)
    assert close(freq[1.0], 1615.6, 0.1), freq
    # the speed of the last stable orbit of Schwarzschild seen by a static observer: c / 2
    return red, freq


# ------------------------------------------------------------------ 2. light from a Schwarzschild disc
B_C = 3 * math.sqrt(3)


def simpson(f, lo, hi, n=200):
    h = (hi - lo) / n
    s = f(lo) + f(hi) + 4 * sum(f(lo + (2 * k - 1) * h) for k in range(1, n // 2 + 1))
    s += 2 * sum(f(lo + 2 * k * h) for k in range(1, n // 2))
    return s * h / 3


def big_theta(th, ut):
    """The angle swept between u = 0 and u = ut sin(th) by a ray whose turning point is ut."""
    def f(t):
        s = math.sin(t)
        return math.sqrt((1 + s) / ((1 + s) - 2 * ut * (1 + s + s * s)))
    return simpson(f, 0.0, th, 120)


def sweep_table(ue, n=100):
    """(psi, b) along the family of rays that leave the radius 1/ue and reach infinity, psi increasing.
    A ray with a turning point ut is labelled by the angle th with ue = ut sin(th)."""
    def b_of(ut):
        return 1 / (ut * math.sqrt(1 - 2 * ut))
    rows = []
    for k in range(1, n + 1):                         # no turning point: 0 < b <= b_c
        b = B_C * k / n
        rows.append((simpson(lambda u: 1 / math.sqrt(1 / (b * b) - u * u * (1 - 2 * u)), 0.0, ue, 120), b))
    th0 = math.asin(3 * ue)
    for k in range(1, n + 1):                         # leaving outwards; the turning point lies beyond
        th = th0 + (math.pi / 2 - th0) * k / n
        ut = ue / math.sin(th)
        rows.append((big_theta(th, ut), b_of(ut)))
    th1 = math.asin(ue / 0.30)
    for k in range(1, n + 1):                         # leaving inwards and passing the turning point
        th = math.pi / 2 - (math.pi / 2 - th1) * k / n
        ut = ue / math.sin(th)
        rows.append((2 * big_theta(math.pi / 2, ut) - big_theta(th, ut), b_of(ut)))
    for p, q in zip(rows, rows[1:]):
        assert q[0] > p[0], (ue, p, q)
    return rows


def impact(table, psi):
    lo, hi = 0, len(table) - 1
    if psi <= table[0][0]:
        return table[0][1] * psi / table[0][0]
    assert psi <= table[hi][0], psi
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if table[mid][0] <= psi else (lo, mid)
    (p0, b0), (p1, b1) = table[lo], table[hi]
    return b0 + (b1 - b0) * (psi - p0) / (p1 - p0)


def shoot(b, psi, h=2e-4):
    """The radius that the ray of impact parameter b has at the angle psi from its direction at infinity,
    by integrating u'' + u = 3 u^2 (an independent check of the quadratures above)."""
    def f(s):
        return (s[1], -s[0] + 3 * s[0] * s[0])
    u, v, ang = 0.0, 1 / b, 0.0
    while ang < psi - 1e-12:
        step = min(h, psi - ang)
        k1 = f((u, v))
        k2 = f((u + step / 2 * k1[0], v + step / 2 * k1[1]))
        k3 = f((u + step / 2 * k2[0], v + step / 2 * k2[1]))
        k4 = f((u + step * k3[0], v + step * k3[1]))
        u += step / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        v += step / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        ang += step
    return 1 / u


def check_disc():
    # far away the ray is almost straight: b = r sin(psi) + (1 - cos(psi))^2 / sin(psi) to the first order
    tab = sweep_table(1 / 400.0)
    for psi in (0.3, 1.0, math.pi / 2, 2.2):
        b = impact(tab, psi)
        first = 400.0 * math.sin(psi) + (1 - math.cos(psi)) ** 2 / math.sin(psi)
        assert abs(b - first) < 0.08, (psi, b, first)
    assert close(impact(tab, math.pi / 2), 401.0, 0.02), impact(tab, math.pi / 2)
    # the inverted quadrature against the integrated ray, also behind the hole
    for r, psi in ((6.0, math.pi / 2), (6.0, 2.6), (10.0, 2.8), (400.0, 2.8), (30.0, 0.4), (6.0, 0.2)):
        b = impact(sweep_table(1 / r), psi)
        assert rel(shoot(b, psi), r, 2e-3), (r, psi, b, shoot(b, psi))
    return impact(sweep_table(1 / 6.0), math.pi / 2)


# ------------------------------------------------------------------ 3. pulsar timing: the post-Keplerian parameters
def pk(m1, m2, pb_days, e):
    """General relativity's values for a pulsar of mass m1 with a companion m2 (solar masses)."""
    n = 2 * math.pi / (pb_days * DAY)
    M = m1 + m2
    deg_yr = math.degrees(1) * YEAR
    return dict(
        omdot=3 * n ** (5 / 3) * (T_SUN * M) ** (2 / 3) / (1 - e * e) * deg_yr,
        gamma=e * n ** (-1 / 3) * T_SUN ** (2 / 3) * M ** (-4 / 3) * m2 * (m1 + 2 * m2),
        r=T_SUN * m2,
        pbdot=-192 * math.pi / 5 * (n * T_SUN) ** (5 / 3) * (1 + 73 / 24 * e * e + 37 / 96 * e ** 4)
              / (1 - e * e) ** 3.5 * m1 * m2 / M ** (1 / 3),
        geodetic=n ** (5 / 3) * T_SUN ** (2 / 3) * m2 * (4 * m1 + 3 * m2) / (2 * (1 - e * e) * M ** (4 / 3)) * deg_yr,
        sep=(GM_SUN * M / (n * n)) ** (1 / 3),
    )


def check_pulsars():
    assert close(T_SUN * 1e6, 4.925491, 1e-6)
    ht = pk(1.438, 1.390, 0.322997448918, 0.6171340)             # Weisberg and Huang (2016)
    assert close(ht['omdot'], 4.2266, 2e-3), ht['omdot']
    assert close(ht['pbdot'] * 1e12, -2.4025, 2e-3), ht['pbdot']
    assert close(-2.398 / (ht['pbdot'] * 1e12), 0.998, 1e-3)
    assert close(0.322997448918 * 24, 7.752, 1e-3)
    dp = pk(1.338185, 1.248868, 0.1022515592973, 0.087777023)    # pulsar A, Kramer et al. (2021)
    assert close(dp['omdot'], 16.899, 2e-3), dp['omdot']
    assert close(dp['pbdot'] * 1e12, -1.2478, 2e-3), dp['pbdot']
    assert close(dp['r'] * 1e6, 6.1513, 1e-3)
    assert close(0.1022515592973 * 24, 2.454, 1e-3)
    b = pk(1.248868, 1.338185, 0.1022515592973, 0.087777023)     # pulsar B
    assert close(b['geodetic'], 5.0734, 1e-3), b['geodetic']
    assert close(dp['geodetic'], 4.7823, 1e-3), dp['geodetic']
    s = 0.999936
    peak = -2 * 6.162 * math.log(1 - s)
    assert close(peak, 119.0, 0.2), peak
    assert close(math.degrees(math.asin(s)), 89.35, 0.01)
    merge = 3 / 8 * 0.1022515592973 * DAY / 1.247920e-12 / YEAR / 1e6
    assert close(merge, 84.1, 0.2), merge
    return ht, dp, b, peak


# ------------------------------------------------------------------ 2b. the line of a whole disc
R_IN, R_OUT, POWER = 6.0, 30.0, 3.0
G_LO, G_HI, G_BINS = 0.40, 1.30, 90


def disc_image(inc, radii, tables, nphi):
    """For the points (r, phi) of the disc: the place on the sky of the observer (to the right, up; units
    GM/c^2) and the ratio g of the observed and the emitted energy. phi = 0 is the near side, the matter
    turns towards increasing phi, and the observer sits at the angle inc from the axis of the disc."""
    sky, gs = [], []
    for r, tab in zip(radii, tables):
        row, grow = [], []
        for k in range(nphi + 1):
            ph = 2 * math.pi * k / nphi
            psi = math.acos(math.sin(inc) * math.cos(ph))
            b = impact(tab, psi)
            row.append((b * math.sin(ph) / math.sin(psi), -b * math.cos(ph) * math.cos(inc) / math.sin(psi)))
            lz = -b * math.sin(ph) * math.sin(inc) / math.sin(psi)
            grow.append(math.sqrt(1 - 3 / r) / (1 - lz / r ** 1.5))
        sky.append(row)
        gs.append(grow)
    return sky, gs


def cell_area(sky, j, k):
    q = [sky[j][k], sky[j + 1][k], sky[j + 1][k + 1], sky[j][k + 1]]
    return 0.5 * abs(sum(q[m][0] * q[(m + 1) % 4][1] - q[(m + 1) % 4][0] * q[m][1] for m in range(4)))


def line_profile(radii, sky, gs, power):
    """Photons per bin of g. A cell of the disc counts with g^3 times its emissivity r^-power times the area
    of its image; the count is spread evenly over the values of g between the least and the greatest of
    its four corners."""
    hist = [0.0] * G_BINS
    width = (G_HI - G_LO) / G_BINS
    for j in range(len(radii) - 1):
        rc = math.sqrt(radii[j] * radii[j + 1])
        for k in range(len(sky[j]) - 1):
            corner = (gs[j][k], gs[j + 1][k], gs[j + 1][k + 1], gs[j][k + 1])
            w = (sum(corner) / 4) ** 3 * rc ** (-power) * cell_area(sky, j, k)
            lo, hi = (min(corner) - G_LO) / width, (max(corner) - G_LO) / width
            assert 0 <= lo and hi < G_BINS, corner
            if hi - lo < 1e-9:
                hist[int(lo)] += w
                continue
            for m in range(int(lo), int(hi) + 1):
                hist[m] += w * (min(hi, m + 1) - max(lo, m)) / (hi - lo)
    return hist


def check_line():
    # far from the hole the image of a ring is its projection: cos(i) times the area of the ring
    far = [400.0, 430.0, 465.0, 500.0]
    sky, _ = disc_image(math.radians(60), far, [sweep_table(1 / r, 60) for r in far], 120)
    area = sum(cell_area(sky, j, k) for j in range(3) for k in range(120))
    flat_area = math.pi * (500.0 ** 2 - 400.0 ** 2) * math.cos(math.radians(60))
    assert rel(area, flat_area, 0.03), (area, flat_area)
    radii = [R_IN * (R_OUT / R_IN) ** (k / 60) for k in range(61)]
    tables = [sweep_table(1 / r, 80) for r in radii]
    # face on, every point of the ring r = 6 has g = 1/sqrt(2), and its image is a circle of radius 6.93
    sky, gs = disc_image(0.0, radii[:1], tables[:1], 8)
    assert all(close(g, 1 / math.sqrt(2), 1e-12) for g in gs[0])
    assert all(close(math.hypot(*p), 6.9321, 2e-3) for p in sky[0])
    prof = {}
    for deg in (30, 60):
        sky, gs = disc_image(math.radians(deg), radii, tables, 240)
        hist = line_profile(radii, sky, gs, POWER)
        kev = (G_HI - G_LO) / G_BINS * KEV0
        flux = [h / sum(hist) / kev for h in hist]                # the share of the photons per keV
        every = [g for row in gs for g in row]
        k = max(range(G_BINS), key=lambda m: flux[m])
        prof[deg] = dict(flux=flux, gmin=min(every), gmax=max(every),
                         peak=KEV0 * (G_LO + (k + 0.5) * (G_HI - G_LO) / G_BINS),
                         red=sum(f for m, f in enumerate(flux) if G_LO + (m + 0.5) * (G_HI - G_LO) / G_BINS < 1) * kev)
    assert close(KEV0 * prof[30]['gmin'], 3.66, 0.01) and close(KEV0 * prof[30]['gmax'], 6.70, 0.01)
    assert close(KEV0 * prof[60]['gmin'], 3.18, 0.01) and close(KEV0 * prof[60]['gmax'], 7.84, 0.01)
    assert close(prof[30]['peak'], 6.62, 0.04) and close(prof[60]['peak'], 7.58, 0.04)
    assert close(prof[30]['red'], 0.81, 0.01) and close(prof[60]['red'], 0.40, 0.01)
    ring_r = [6.0 + 2 * k for k in range(13)]
    rings = (ring_r,) + disc_image(math.radians(60), ring_r, [sweep_table(1 / r, 60) for r in ring_r], 180)
    return prof, rings


# ------------------------------------------------------------------ 4. a gyroscope on a circular orbit
def gyroscope(r, steps=2000):
    """Parallel transport along one turn of the circular orbit r of Schwarzschild's metric (G = M = c = 1)
    of the vector that starts as d/dr: its radial component at the end."""
    f = 1 - 2 / r
    ut = 1 / math.sqrt(1 - 3 / r)
    up = ut * r ** -1.5

    def rhs(s):
        return (-ut * s[1] / (r * r * f), -f / (r * r) * ut * s[0] + r * f * up * s[2], -up * s[1] / r)
    tau = 2 * math.pi * r ** 1.5 / ut                       # the proper time of one turn
    s = (0.0, 1.0, 0.0)
    for _ in range(steps):
        s = rk4(rhs, s, tau / steps)
    return s[1]


def check_gyroscope():
    for r in (6.0, 10.0, 50.0):                             # the vector turns by 2 pi sqrt(1 - 3/r) against the radius
        assert close(gyroscope(r), math.cos(2 * math.pi * math.sqrt(1 - 3 / r)), 1e-8), r
    # the formula for two masses, with a test pulsar: 3 pi G M / (c^2 a) per turn
    n = 2 * math.pi / DAY
    test = pk(1e-12, 1.0, 1.0, 0.0)['geodetic'] / (math.degrees(1) * YEAR)       # radians per second
    assert rel(test * DAY, 3 * math.pi * (T_SUN * n) ** (2 / 3), 1e-9)
    # a satellite 642 km above the Earth
    gm, r = 3.986004418e14, 6.371e6 + 6.42e5
    turn = 2 * math.pi * (1 - math.sqrt(1 - 3 * gm / (C * C * r)))
    period = 2 * math.pi * math.sqrt(r ** 3 / gm)
    arcsec = turn * YEAR / period / ARCSEC
    assert rel(turn, 3 * math.pi * gm / (C * C * r), 1e-6)
    return arcsec, period / 60, turn


# ------------------------------------------------------------------ 5. the plane of the two masses
PB_DP, E_DP, X_A = 0.1022515592973, 0.087777023, 1.415032
MEASURED = dict(omdot=16.899323, s=0.999936, r=6.162e-6, dr=0.021e-6, pbdot=-1.247920e-12, ratio=1.0714)


def bisect(f, lo, hi, n=70):
    up = f(lo) > 0
    for _ in range(n):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if (f(mid) > 0) == up else (lo, mid)
    return (lo + hi) / 2


def mass_plane():
    """m_B as a function of m_A from each measured quantity of the double pulsar, to the first order."""
    n = 2 * math.pi / (PB_DP * DAY)
    total = bisect(lambda M: pk(M / 2, M / 2, PB_DP, E_DP)['omdot'] - MEASURED['omdot'], 2.0, 3.0)
    k = X_A * n ** (2 / 3) * T_SUN ** (-1 / 3)
    curves = dict(
        omdot=lambda ma: total - ma,
        ratio=lambda ma: ma / MEASURED['ratio'],
        s=lambda ma: bisect(lambda mb: k * (ma + mb) ** (2 / 3) / mb - MEASURED['s'], 0.8, 1.8),
        pbdot=lambda ma: bisect(lambda mb: pk(ma, mb, PB_DP, E_DP)['pbdot'] - MEASURED['pbdot'], 0.8, 1.8),
    )
    band = ((MEASURED['r'] - MEASURED['dr']) / T_SUN, (MEASURED['r'] + MEASURED['dr']) / T_SUN)
    # the line of the total mass and the curve of s meet at the masses of Kramer et al. (2021)
    mb = k * total ** (2 / 3) / MEASURED['s']
    assert close(total, 2.587053, 3e-5) and close(mb, 1.248868, 5e-5) and close(total - mb, 1.338185, 5e-5), (total, mb)
    assert close(total / (1 + MEASURED['ratio']), 1.2489, 2e-4)
    assert band[0] < 1.248868 < band[1]
    gr = pk(1.338185, 1.248868, PB_DP, E_DP)
    assert rel(gr['pbdot'], MEASURED['pbdot'], 1.3e-4), gr['pbdot']
    assert abs(gr['gamma'] * 1e3 - 0.3856) < 0.0026 and abs(1.338185 / 1.248868 - MEASURED['ratio']) < 0.0011
    return curves, band, (total - mb, mb)


# ------------------------------------------------------------------ 6. the figures
TXT = {
    'en': dict(isco_title='radius of the orbit, in units of GM/c^{2}', isco='last stable orbit', light='orbit of light',
               hole='inside the horizon', against='against the spin', along='with the spin',
               eff_title='energy given up, 1 − E, in % of mc^{2}', fusion='fusion of hydrogen: {} %', at=' at ',
               disc_title='the disc on the sky of its observer, i = 60°', appr='approaching', rec='receding',
               far='far side', near='near side', rings='orbits r = 6, 8, …, 30 GM/c^{2}',
               line_title='photons per keV from a line of {} keV', energy='observed energy, keV',
               shapiro_title="Shapiro's delay of the pulses of A, in μs", phase='orbital phase of A; at 90° it is behind B',
               mass_title='the two masses, in masses of the Sun'),
    'sr': dict(isco_title='полупречник орбите, у јединицама GM/c^{2}', isco='последња стабилна орбита',
               light='орбита светлости', hole='унутар хоризонта', against='насупрот спину', along='у смеру спина',
               eff_title='предата енергија, 1 − E, у % од mc^{2}', fusion='фузија водоника: {} %', at=' за ',
               disc_title='диск на небу посматрача, i = 60°', appr='прилази', rec='одлази',
               far='даља страна', near='ближа страна', rings='орбите r = 6, 8, …, 30 GM/c^{2}',
               line_title='фотони по keV из линије од {} keV', energy='посматрана енергија, keV',
               shapiro_title='Шапирово кашњење импулса пулсара A, у μs', phase='орбитална фаза пулсара A; на 90° је иза B',
               mass_title='две масе, у масама Сунца'),
}


def frame(body, x0, x1, yb, yt):
    body.append(line((x0, yb), (x1, yb), GREY, 1))
    body.append(line((x0, yb), (x0, yt), GREY, 1))


def coloured_runs(points, values):
    """Cut a curve into the runs on which value - 1 keeps its sign; True marks value >= 1."""
    runs, cur, sign = [], [points[0]], values[0] >= 1
    for p, q, v0, v1 in zip(points, points[1:], values, values[1:]):
        if (v1 >= 1) == sign:
            cur.append(q)
            continue
        t = (1 - v0) / (v1 - v0)
        m = (p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1]))
        runs.append((sign, cur + [m]))
        cur, sign = [m, q], v1 >= 1
    runs.append((sign, cur))
    return runs


def fig_isco(lang):
    T = TXT[lang]
    body = []
    avals = [-1.0] + [math.sin(math.radians(t)) for t in range(-89, 90)] + [1.0]
    # ---- left: the radii
    x0, x1, yb, yt = 50.0, 252.0, 268.0, 56.0
    px = lambda a: x0 + (a + 1) / 2 * (x1 - x0)
    py = lambda r: yb - r / 10.0 * (yb - yt)
    body.append(text(28, 34, T['isco_title'], WHITE, 10.5))
    hor = [(px(a), py(horizon(a))) for a in avals]
    body.append(polyline([(x0, yb)] + hor + [(x1, yb)], GREY, 0.01, fill=GREY, fill_opacity=0.2))
    body.append(line((px(0), py(2)), (px(0), py(6)), GREY, 0.6, dash='2 4', opacity=0.6))
    frame(body, x0, x1, yb, yt - 4)
    for a in (-1, -0.5, 0, 0.5, 1):
        body.append(line((px(a), yb), (px(a), yb + 4), GREY, 1))
        body.append(text(px(a), yb + 16, num(a, lang, 1 if a % 1 else 0), GREY, 9.5, 'middle'))
    for r in (2, 4, 6, 8, 10):
        body.append(line((x0 - 4, py(r)), (x0, py(r)), GREY, 1))
        body.append(text(x0 - 7, py(r) + 3.5, str(r), GREY, 9.5, 'end'))
    body.append(polyline(hor, WHITE, 1.4))
    body.append(polyline([(px(a), py(photon_orbit(a))) for a in avals], GOLD, 1.7))
    body.append(polyline([(px(a), py(isco(a))) for a in avals], PINK, 2.3))
    for a, r, c, dx, dy in ((-1, 9, PINK, 8, -5), (0, 6, PINK, 7, -5), (1, 1, PINK, 7, 4),
                            (-1, 4, GOLD, 8, -5), (0, 3, GOLD, 7, -5), (0, 2, WHITE, 7, 13)):
        body.append(dot((px(a), py(r)), 3.2, c, stroke=BG))
        body.append(text(px(a) + dx, py(r) + dy, str(r), c, 10, bold=True))
    body.append(text(px(-0.56), py(8.45), T['isco'], PINK, 10))
    body.append(text(px(-0.84), py(4.7), T['light'], GOLD, 10))
    body.append(text(px(0), py(0.5), T['hole'], WHITE, 9.5, 'middle'))
    body.append(text(x0, yb + 32, T['against'], GREY, 9))
    body.append(text(x1, yb + 32, T['along'], GREY, 9, 'end'))
    body.append(text(px(0), yb + 32, 'a_{*}', WHITE, 10.5, 'middle'))
    # ---- right: the energy given up
    x0, x1 = 334.0, 512.0
    px = lambda a: x0 + (a + 1) / 2 * (x1 - x0)
    pe = lambda e: yb - e / 0.45 * (yb - yt)
    body.append(text(300, 34, T['eff_title'], WHITE, 10.5))
    body.append(line((px(0), yb), (px(0), pe(efficiency(0))), GREY, 0.6, dash='2 4', opacity=0.6))
    frame(body, x0, x1, yb, yt - 4)
    for a in (-1, -0.5, 0, 0.5, 1):
        body.append(line((px(a), yb), (px(a), yb + 4), GREY, 1))
        body.append(text(px(a), yb + 16, num(a, lang, 1 if a % 1 else 0), GREY, 9.5, 'middle'))
    for p in (10, 20, 30, 40):
        body.append(line((x0 - 4, pe(p / 100)), (x0, pe(p / 100)), GREY, 1))
        body.append(text(x0 - 7, pe(p / 100) + 3.5, f'{p} %', GREY, 9.5, 'end'))
    body.append(line((x0, pe(0.007)), (x1, pe(0.007)), GOLD, 1, dash='4 3'))
    body.append(text(x1, pe(0.007) - 6, T['fusion'].format(num(0.7, lang, 1)), GOLD, 9, 'end'))
    body.append(polyline([(px(a), pe(efficiency(a))) for a in avals], BLUE, 2.3))
    pc = lambda a: num(100 * efficiency(a), lang, 1) + ' %'
    for a, label, dx, dy, anchor in ((-1, pc(-1), 7, -9, 'start'), (0, pc(0), 0, -9, 'middle'),
                                     (0.998, pc(0.998) + T['at'] + 'a_{*} = ' + num(0.998, lang, 3), -9, 3.5, 'end'),
                                     (1, pc(1) + T['at'] + 'a_{*} = 1', -9, 3.5, 'end')):
        body.append(dot((px(a), pe(efficiency(a))), 3.2, BLUE, stroke=BG))
        body.append(text(px(a) + dx, pe(efficiency(a)) + dy, label, WHITE, 9.5, anchor))
    body.append(text(px(0), yb + 32, 'a_{*}', WHITE, 10.5, 'middle'))
    write('isco', lang, body)


def fig_line(lang, prof, rings):
    T = TXT[lang]
    body = []
    # ---- left: the image of the disc under 60 degrees
    cx, cy, sc = 134.0, 172.0, 3.45
    body.append(text(cx, 34, T['disc_title'], WHITE, 10.5, 'middle'))
    ring_r, sky, gs = rings
    top = max(y for x, y in sky[-1])
    bottom = min(y for x, y in sky[-1])
    for j, (row, grow) in enumerate(zip(sky, gs)):
        pts = [(cx + sc * x, cy - sc * y) for x, y in row]
        edge = j in (0, len(sky) - 1)
        for blue, run in coloured_runs(pts, grow):
            body.append(polyline(run, BLUE if blue else PINK, 1.7 if edge else 0.8, opacity=None if edge else 0.7))
    body.append(text(cx, cy - sc * top - 8, T['far'], GREY, 9.5, 'middle'))
    body.append(text(cx, cy - sc * bottom + 16, T['near'], GREY, 9.5, 'middle'))
    body.append(text(26, cy - sc * bottom + 34, T['appr'], BLUE, 10, bold=True))
    body.append(text(242, cy - sc * bottom + 34, T['rec'], PINK, 10, 'end', bold=True))
    body.append(text(cx, 298, T['rings'], GREY, 9, 'middle'))
    # ---- right: the line
    x0, x1, yb, yt = 300.0, 516.0, 262.0, 70.0
    px = lambda e: x0 + (e - 3.0) / 5.0 * (x1 - x0)
    peak = max(max(prof[30]['flux']), max(prof[60]['flux']))
    py = lambda f: yb - f / peak * (yb - yt)
    body.append(text(296, 34, T['line_title'].format(num(KEV0, lang, 1)), WHITE, 10.5))
    frame(body, x0, x1, yb, yt - 12)
    for e in (3, 4, 5, 6, 7, 8):
        body.append(line((px(e), yb), (px(e), yb + 4), GREY, 1))
        body.append(text(px(e), yb + 16, str(e), GREY, 9.5, 'middle'))
    body.append(line((px(KEV0), yb), (px(KEV0), yt - 12), GREY, 0.9, dash='3 3'))
    body.append(text(px(KEV0), yt - 16, num(KEV0, lang, 1), GREY, 9.5, 'middle'))
    width = (G_HI - G_LO) / G_BINS
    curves = {}
    for deg in (30, 60):
        flux = prof[deg]['flux']
        first = min(m for m, f in enumerate(flux) if f > 0)
        last = max(m for m, f in enumerate(flux) if f > 0)
        pts = [(KEV0 * (G_LO + first * width), 0.0)]
        pts += [(KEV0 * (G_LO + (m + 0.5) * width), flux[m]) for m in range(first, last + 1)]
        pts.append((KEV0 * (G_LO + (last + 1) * width), 0.0))
        curves[deg] = pts
    body.append(polyline([(px(e), py(f)) for e, f in curves[30]], GOLD, 1.6))
    for blue, run in coloured_runs([(px(e), py(f)) for e, f in curves[60]], [e / KEV0 for e, f in curves[60]]):
        body.append(polyline(run, BLUE if blue else PINK, 2.1))
    e30, f30 = max(curves[30], key=lambda p: p[1])
    e60, f60 = max(curves[60], key=lambda p: p[1])
    body.append(text(px(5.2), py(0.93 * f30), 'i = 30°', GOLD, 10, 'middle', bold=True))
    body.append(text(px(e60) + 2, py(f60) - 7, 'i = 60°', WHITE, 10, 'middle', bold=True))
    body.append(text((x0 + x1) / 2, yb + 34, T['energy'], GREY, 9.5, 'middle'))
    write('line', lang, body)


def fig_pulsar(lang, plane):
    T = TXT[lang]
    body = []
    # ---- left: Shapiro's delay over one orbit
    x0, x1, yb, yt = 42.0, 268.0, 264.0, 78.0
    px = lambda ph: x0 + ph / 360.0 * (x1 - x0)
    py = lambda d: yb - (d + 10.0) / 135.0 * (yb - yt)
    r_us, s_edge = MEASURED['r'] * 1e6, MEASURED['s']
    delay = lambda ph, s: -2 * r_us * math.log(1 - s * math.sin(math.radians(ph)))
    body.append(text(24, 34, T['shapiro_title'], WHITE, 10.5))
    frame(body, x0, x1, yb, yt - 14)
    body.append(line((x0, py(0)), (x1, py(0)), GREY, 0.6, dash='2 4', opacity=0.6))
    for ph in (0, 90, 180, 270, 360):
        body.append(line((px(ph), yb), (px(ph), yb + 4), GREY, 1))
        body.append(text(px(ph), yb + 16, f'{ph}°', GREY, 9.5, 'middle'))
    for d in (0, 50, 100):
        body.append(line((x0 - 4, py(d)), (x0, py(d)), GREY, 1))
        body.append(text(x0 - 7, py(d) + 3.5, str(d), GREY, 9.5, 'end'))
    phases = sorted(set([k * 2.0 for k in range(181)] + [60 + k * 0.25 for k in range(241)]))
    s60 = math.sin(math.radians(60))
    body.append(polyline([(px(ph), py(delay(ph, s60))) for ph in phases], BLUE, 1.5, dash='5 3'))
    body.append(polyline([(px(ph), py(delay(ph, s_edge))) for ph in phases], GOLD, 2.0))
    peak = delay(90, s_edge)
    body.append(dot((px(90), py(peak)), 3.2, GOLD, stroke=BG))
    body.append(text(px(90) + 8, py(peak) + 3.5, num(peak, lang, 0) + ' μs', GOLD, 10, bold=True))
    body.append(text(px(104), py(62), 'i = ' + num(89.35, lang, 2) + '°', GOLD, 10))
    body.append(dot((px(90), py(delay(90, s60))), 2.6, BLUE, stroke=BG))
    body.append(text(px(127), py(delay(90, s60)) - 6, 'i = 60°:  ' + num(delay(90, s60), lang, 1) + ' μs', BLUE, 10))
    body.append(text((x0 + x1) / 2, yb + 34, T['phase'], GREY, 9, 'middle'))
    # ---- right: the plane of the two masses
    curves, band, point = plane
    x0, x1, yb, yt = 326.0, 512.0, 264.0, 78.0
    a0, b0, span = 1.24, 1.15, 0.20
    px = lambda m: x0 + (m - a0) / span * (x1 - x0)
    py = lambda m: yb - (m - b0) / span * (yb - yt)
    body.append(text(304, 34, T['mass_title'], WHITE, 10.5))
    grid = [a0 + span * k / 200 for k in range(201)]

    def inside(f):
        return [(px(ma), py(f(ma))) for ma in grid if b0 <= f(ma) <= b0 + span]
    edge = inside(curves['s'])
    body.append(polyline(edge + [(x1, yb), (x0, yb)], GOLD, 0.01, fill=GOLD, fill_opacity=0.1))
    body.append(polyline([(x0, py(band[0])), (x1, py(band[0])), (x1, py(band[1])), (x0, py(band[1]))], PURPLE, 0.01,
                         fill=PURPLE, fill_opacity=0.45))
    frame(body, x0, x1, yb, yt - 6)
    for m in (1.25, 1.30, 1.35, 1.40):
        body.append(line((px(m), yb), (px(m), yb + 4), GREY, 1))
        body.append(text(px(m), yb + 16, num(m, lang, 2), GREY, 9.5, 'middle'))
    for m in (1.15, 1.20, 1.25, 1.30, 1.35):
        body.append(line((x0 - 4, py(m)), (x0, py(m)), GREY, 1))
        body.append(text(x0 - 7, py(m) + 3.5, num(m, lang, 2), GREY, 9.5, 'end'))
    body.append(polyline(inside(curves['pbdot']), GREY, 1.5))
    body.append(polyline(inside(curves['omdot']), WHITE, 1.5))
    body.append(polyline(inside(curves['ratio']), PINK, 1.5))
    body.append(polyline(edge, GOLD, 1.5))
    P = (px(point[0]), py(point[1]))
    body.append(line((P[0], P[1] - 6), (P[0], P[1] - 40), GREY, 0.7))
    body.append(dot(P, 3.4, BLUE, stroke=BG))
    body.append(text(P[0], P[1] - 45, num(point[0], lang, 4) + ('; ' if lang == 'sr' else ', ') + num(point[1], lang, 4),
                     WHITE, 9.5, 'middle', bold=True))
    body.append(text(px(1.407), py(1.193), 'dω/dt', WHITE, 10))
    body.append(text(px(1.244), py(1.283), 'dP_{b}/dt', GREY, 10))
    body.append(text(px(1.418), py(1.336), 'R', PINK, 10, 'end'))
    body.append(text(px(1.436), py(1.305), 's', GOLD, 10, 'end'))
    body.append(text(px(1.436), py(1.262), 'r', PURPLE, 10, 'end'))
    body.append(text(px(1.33), py(1.163), 'sin i &gt; 1', GOLD, 9.5, 'middle'))
    body.append(text(x1, yb + 32, 'm_{A}', WHITE, 10.5, 'end'))
    body.append(text(x0 - 2, yt - 12, 'm_{B}', WHITE, 10.5, 'middle'))
    write('pulsar', lang, body)


# ------------------------------------------------------------------ 7. the other numbers of the text
def check_text(prof):
    # the worked example of the closed form, a = 0.5
    z1 = 1 + 0.75 ** (1 / 3) * (1.5 ** (1 / 3) + 0.5 ** (1 / 3))
    z2 = math.sqrt(0.75 + z1 * z1)
    assert close(z1, 2.761, 5e-4) and close(z2, 2.894, 5e-4) and close(3 + z2 - math.sqrt((3 - z1) * (3 + z1 + 2 * z2)), 4.233, 5e-4)
    x = 2.0574
    assert abs(x ** 4 - 6 * x * x + 8 * 0.5 * x - 0.75) < 1e-3
    # the scales
    rg_sun = GM_SUN / C ** 2
    assert close(rg_sun, 1476.6, 0.1) and close(10 * rg_sun / 1e3, 14.77, 0.01) and close(10 * T_SUN * 1e6, 49.25, 0.01)
    assert rel(6.5e9 * rg_sun, 9.598e12, 1e-3) and close(6.5e9 * rg_sun / 1.495978707e11, 64.2, 0.1)
    assert close(6.5e9 * T_SUN / 3600, 8.89, 0.01)
    assert close(6 ** -1.5 / (2 * math.pi * 10 * T_SUN), 219.9, 0.1) and close(1e3 * 2 * math.pi * 6 ** 1.5 * 10 * T_SUN, 4.55, 0.01)
    # a quasar: one mass of the Sun a year
    mdot = 1.98841e30 / YEAR
    lum = efficiency(0.0) * mdot * C ** 2
    assert rel(mdot, 6.30e22, 1e-3) and rel(lum, 3.24e38, 2e-3) and rel(lum / 3.828e26, 8.46e11, 2e-3)
    # Cygnus X-1
    assert close(isco(0.9985), 1.212, 1e-3) and close(21.2 * rg_sun / 1e3, 31.3, 0.05)
    assert close(isco(0.9985) * 21.2 * rg_sun / 1e3, 37.9, 0.1) and close(6 * 21.2 * rg_sun / 1e3, 187.8, 0.1)
    # the approaching point of the inner edge and the receding point of the outer edge
    tab6, tab30 = sweep_table(1 / 6.0, 80), sweep_table(1 / 30.0, 80)
    b6, b30 = impact(tab6, math.pi / 2), impact(tab30, math.pi / 2)
    g_in = math.sqrt(0.5) / (1 - b6 * math.sin(math.radians(60)) / 6 ** 1.5)
    assert close(b6 * math.sin(math.radians(60)), 6.00, 0.01) and close(g_in, 1.195, 1e-3) and close(KEV0 * g_in, 7.65, 0.01)
    horn = {deg: KEV0 * math.sqrt(0.9) / (1 + b30 * math.sin(math.radians(deg)) / 30 ** 1.5) for deg in (30, 60)}
    assert close(prof[60]['gmin'], 0.497, 1e-3) and close(prof[60]['gmax'], 1.2245, 1e-4)
    # the two binaries
    ht = pk(1.438, 1.390, 0.322997448918, 0.6171340)
    n = 2 * math.pi / (0.322997448918 * DAY)
    assert rel(n, 2.2515e-4, 1e-4) and rel(T_SUN * 2.828, 1.3929e-5, 1e-4) and close(ht['omdot'], 4.226, 1e-3)
    assert rel(math.radians(ht['omdot']) / YEAR, 2.337e-9, 1e-3) and rel(ht['sep'], 1.949e9, 1e-3)
    per_orbit = 6 * math.pi * 2.828 * rg_sun / (ht['sep'] * (1 - 0.6171340 ** 2))
    assert rel(per_orbit, 6.52e-5, 2e-3) and close(YEAR / (0.322997448918 * DAY), 1131, 0.5)
    assert close(math.degrees(per_orbit * YEAR / (0.322997448918 * DAY)), 4.23, 0.01)
    assert close(-ht['pbdot'] * YEAR * 1e6, 75.8, 0.1) and close(ht['omdot'] / (42.98 / 3600 / 100), 35400, 100)
    assert close(-2 / 3 * ht['pbdot'] / (0.322997448918 * DAY) * ht['sep'] * YEAR, 3.53, 0.01)
    dp = pk(1.338191, 1.248851, PB_DP, E_DP)
    assert close(dp['r'] * 1e6, 6.151, 1e-3) and close(dp['gamma'] * 1e3, 0.3840, 1e-4) and close(1.338191 / 1.248851, 1.0715, 1e-4)
    assert close(dp['pbdot'] * 1e12, -1.2478, 1e-4) and close(dp['sep'] * math.cos(math.radians(89.35)) / 1e6, 9.97, 0.01)
    assert close(-2 * 6.162 * math.log(1 - math.sin(math.radians(60))), 24.8, 0.05)
    assert close(-2 * 6.162 * math.log(1 - math.sin(math.radians(85))), 68.7, 0.05)
    turn_b = pk(1.248868, 1.338185, PB_DP, E_DP)['geodetic']
    assert close(360 / turn_b, 71.0, 0.1) and close(2.58704 / 2.0714, 1.2489, 1e-4) and close(2.58704 - 2.58704 / 2.0714, 1.3381, 1e-4)
    per_orbit_b = math.radians(turn_b) / (YEAR / (PB_DP * DAY))
    assert rel(per_orbit_b, 2.48e-5, 2e-3) and close(per_orbit_b / 5.9602e-9, 4160, 10) and close(turn_b * 3600 / 6.638, 2750, 5)
    assert close(PB_DP * 24 * 60 / 97.41, 1.512, 2e-3)
    # the shadow of M87 and the exercises
    theta = 6.5e9 * rg_sun / (16.8e6 * PC)
    assert rel(16.8e6 * PC, 5.18e23, 1e-3) and rel(theta, 1.85e-11, 2e-3) and close(theta / ARCSEC * 1e6, 3.82, 0.01)
    assert close(2 * math.sqrt(27) * 3.8, 39.5, 0.02)
    assert close(2 * math.pi * 6 ** 1.5 * 6.5e9 * T_SUN / 3600, 821, 1) and close(821 / 24, 34.2, 0.05)
    xi = isco(0.9)
    assert close(xi ** 1.5, 3.536, 1e-3) and close(3 / xi, 1.2926, 1e-4) and close(1.8 / xi ** 1.5, 0.5091, 1e-4)
    assert close(math.sqrt(1 - 3 / xi + 1.8 / xi ** 1.5), 0.4653, 1e-4) and close(redshift_face_on(xi, 0.9), 0.371, 5e-4)
    return horn


def main():
    red, freq = check_kerr()
    face_on = check_disc()
    ht, dp, b, peak = check_pulsars()
    prof, rings = check_line()
    arcsec, minutes, turn = check_gyroscope()
    plane = mass_plane()
    horn = check_text(prof)
    for lang in ('en', 'sr'):
        fig_isco(lang)
        fig_line(lang, prof, rings)
        fig_pulsar(lang, plane)
    for deg in (30, 60):
        p = prof[deg]
        print(f'line under {deg} deg: g from {p["gmin"]:.4f} to {p["gmax"]:.4f}, that is {KEV0 * p["gmin"]:.2f} to '
              f'{KEV0 * p["gmax"]:.2f} keV; peak at {p["peak"]:.2f} keV; share below 6.4 keV {p["red"]:.3f}')
    print(f'image of the last stable orbit, face on: b = {face_on:.4f}')
    print(f'receding side of the outer edge: {horn[30]:.2f} keV under 30 deg, {horn[60]:.2f} keV under 60 deg')
    print(f'gyroscope 642 km above the Earth: {arcsec:.3f} arcsec per year, period {minutes:.2f} min, turn {turn:.4e} rad')
    print(f'meeting point of the mass plane: {plane[2][0]:.6f}, {plane[2][1]:.6f}; band of r: {plane[1][0]:.4f} to {plane[1][1]:.4f}')


if __name__ == '__main__':
    main()
