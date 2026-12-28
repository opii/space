"""SVG for lesson `dna_ribbons_linking`: (a) a Hopf link with its two crossing signs, (b) a closed ribbon with Lk = 2
whose twist turns into writhe.  All curves are computed in 3D and projected orthographically.

Usage: python3 make_fig.py <out_dir>      (writes dna_ribbons_linking_en.svg and dna_ribbons_linking_sr.svg)
"""
import math, pathlib, sys

out = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
F = "font-family=\"'Inter', sans-serif\""

# ----------------------------------------------------------------------------- vector helpers
def sub(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2])
def add(a, b): return (a[0]+b[0], a[1]+b[1], a[2]+b[2])
def mul(k, a): return (k*a[0], k*a[1], k*a[2])
def dot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def unit(a): n = math.sqrt(dot(a, a)); return (a[0]/n, a[1]/n, a[2]/n)

def rot(ax, ay, az):
    """Rotation matrix Rz(az) Ry(ay) Rx(ax) as a function p -> R p."""
    def f(p):
        x, y, z = p
        y, z = y*math.cos(ax) - z*math.sin(ax), y*math.sin(ax) + z*math.cos(ax)
        x, z = x*math.cos(ay) + z*math.sin(ay), -x*math.sin(ay) + z*math.cos(ay)
        x, y = x*math.cos(az) - y*math.sin(az), x*math.sin(az) + y*math.cos(az)
        return (x, y, z)
    return f

def lookat(v, up=(0.0, 0.0, 1.0)):
    """Orthographic view from direction v (toward the viewer): p -> (screen x, screen y, depth)."""
    v = unit(v); e1 = unit(cross(up, v)); e2 = cross(v, e1)
    return lambda p: (dot(p, e1), dot(p, e2), dot(p, v))

def gauss(P, dP, Q, dQ, same=False):
    tot = 0.0
    for i in range(len(P)):
        for j in range(len(Q)):
            if same and i == j:
                continue
            r = sub(P[i], Q[j]); d2 = dot(r, r)
            tot += dot(r, cross(dP[i], dQ[j])) / (d2 * math.sqrt(d2))
    return tot / (4 * math.pi)

def fmt(v): return f'{v:.1f}'.rstrip('0').rstrip('.') if abs(v - round(v, 1)) < 1e-9 else f'{v:.1f}'

# ----------------------------------------------------------------------------- (a) Hopf link
NA = 180
c1 = lambda s: (math.cos(s), math.sin(s), 0.0)
c2 = lambda t: (1 + math.cos(-t), 0.0, math.sin(-t))          # reversed so that Lk = +1
hopf_view = lookat((0.22, -0.80, 0.52))
SA, CXA, CYA = 64, 118, 150                                     # px per unit, centre of panel (a)

MID = hopf_view((0.5, 0.0, 0.0))                                # midpoint of the two centres

def proj_a(p):
    x, y, z = hopf_view(p)
    return (CXA + SA*(x - MID[0]), CYA - SA*(y - MID[1]), z)

def polyline(f, n):
    return [proj_a(f(2*math.pi*k/n)) for k in range(n)]

A1, A2 = polyline(c1, NA), polyline(c2, NA)
# Gauss integral check (in the original coordinates)
h = 2*math.pi/240
P = [c1(k*h) for k in range(240)]; Q = [c2(k*h) for k in range(240)]
dP = [sub(P[(k+1) % 240], P[k]) for k in range(240)]; dQ = [sub(Q[(k+1) % 240], Q[k]) for k in range(240)]
LK_HOPF = gauss([mul(0.5, add(P[k], P[(k+1) % 240])) for k in range(240)], dP,
                [mul(0.5, add(Q[k], Q[(k+1) % 240])) for k in range(240)], dQ)

def seg_cross(a, b):
    """All crossings between closed screen polylines a and b: (point, index_a, u, index_b, v, a_on_top, sign)."""
    res = []
    for i in range(len(a)):
        p0, p1 = a[i], a[(i+1) % len(a)]
        for j in range(len(b)):
            q0, q1 = b[j], b[(j+1) % len(b)]
            dx1, dy1 = p1[0]-p0[0], p1[1]-p0[1]
            dx2, dy2 = q1[0]-q0[0], q1[1]-q0[1]
            den = dx1*dy2 - dy1*dx2
            if abs(den) < 1e-12:
                continue
            u = ((q0[0]-p0[0])*dy2 - (q0[1]-p0[1])*dx2) / den
            v = ((q0[0]-p0[0])*dy1 - (q0[1]-p0[1])*dx1) / den
            if 0 <= u < 1 and 0 <= v < 1:
                za = p0[2] + u*(p1[2]-p0[2]); zb = q0[2] + v*(q1[2]-q0[2])
                top = za > zb
                # sign: (T_over x T_under) . (toward viewer); screen y points down, so flip dy
                to, tu = ((dx1, -dy1), (dx2, -dy2)) if top else ((dx2, -dy2), (dx1, -dy1))
                sign = 1 if to[0]*tu[1] - to[1]*tu[0] > 0 else -1
                res.append(((p0[0]+u*dx1, p0[1]+u*dy1), i, u, j, v, top, sign))
    return res

CR = seg_cross(A1, A2)
assert len(CR) == 2 and sum(c[6] for c in CR) == 2, CR
assert abs(LK_HOPF - 1) < 1e-3, LK_HOPF

def cumlen(a):
    L = [0.0]
    for i in range(len(a)):
        p, q = a[i], a[(i+1) % len(a)]
        L.append(L[-1] + math.hypot(q[0]-p[0], q[1]-p[1]))
    return L

def gapped_paths(a, gaps, half):
    """Split closed polyline a into open pieces, leaving out arc-length windows of +-half around gaps."""
    L = cumlen(a); tot = L[-1]
    def in_gap(s):
        for g in gaps:
            d = (s - g) % tot
            if d < half or d > tot - half:
                return True
        return False
    pieces, cur = [], []
    n = len(a)
    start = next(k for k in range(n) if in_gap(L[k]))  # begin inside a gap so pieces do not wrap
    for m in range(n + 1):
        k = (start + m) % n
        s = L[k] if m < n else L[k] + 0
        if in_gap(L[k]):
            if len(cur) > 1:
                pieces.append(cur)
            cur = []
        else:
            cur.append(a[k])
    if len(cur) > 1:
        pieces.append(cur)
    return pieces

L1, L2 = cumlen(A1), cumlen(A2)
gaps1 = [L1[c[1]] + c[2]*(L1[c[1]+1]-L1[c[1]]) for c in CR if not c[5]]
gaps2 = [L2[c[3]] + c[4]*(L2[c[3]+1]-L2[c[3]]) for c in CR if c[5]]
HALF = 9.0

def d_of(piece):
    return 'M' + ' L'.join(f'{p[0]:.1f} {p[1]:.1f}' for p in piece)

def arrow(a, idx, color):
    p, q = a[idx], a[(idx+3) % len(a)]
    dx, dy = q[0]-p[0], q[1]-p[1]; n = math.hypot(dx, dy); dx, dy = dx/n, dy/n
    tip = (p[0] + 6*dx, p[1] + 6*dy)
    b1 = (p[0] - 5*dx - 5*dy, p[1] - 5*dy + 5*dx)
    b2 = (p[0] - 5*dx + 5*dy, p[1] - 5*dy - 5*dx)
    return f'  <polygon points="{tip[0]:.1f},{tip[1]:.1f} {b1[0]:.1f},{b1[1]:.1f} {b2[0]:.1f},{b2[1]:.1f}" fill="{color}"/>'

# ----------------------------------------------------------------------------- (b) ribbons
def rmf(Pts, Tg, r0):
    """Rotation-minimizing (parallel) normal field by the double reflection method; r[n] = after one loop."""
    r = [r0]; n = len(Pts)
    for i in range(n):
        x0, x1 = Pts[i], Pts[(i+1) % n]; t0, t1 = Tg[i], Tg[(i+1) % n]
        v1 = sub(x1, x0); a1 = dot(v1, v1)
        rL = sub(r[-1], mul(2/a1*dot(v1, r[-1]), v1)); tL = sub(t0, mul(2/a1*dot(v1, t0), v1))
        v2 = sub(t1, tL); a2 = dot(v2, v2)
        r.append(sub(rL, mul(2/a2*dot(v2, rL), v2)) if a2 > 1e-30 else rL)
    return r

def ribbon(Xf, dXf, n, lk, fine=1):
    """Closed ribbon on axis Xf with linking number lk (parallel frame + uniform extra rotation)."""
    N = n*fine
    ts = [2*math.pi*k/N for k in range(N)]
    Xs = [Xf(t) for t in ts]; Ts = [unit(dXf(t)) for t in ts]
    h = 2*math.pi/N
    Wr = gauss(Xs, [mul(h, dXf(t)) for t in ts], Xs, [mul(h, dXf(t)) for t in ts], same=True)
    r0 = unit(cross(Ts[0], (0.0, 0.0, 1.0)))
    R = rmf(Xs, Ts, r0)
    hol = math.atan2(dot(cross(Ts[0], r0), R[-1]), dot(r0, R[-1]))
    Tw = lk - Wr
    k = round(Tw + hol/(2*math.pi))
    assert abs(Tw + hol/(2*math.pi) - k) < 1e-3, (Tw, hol)   # Wr = holonomy/2pi (mod 1)
    Phi = 2*math.pi*k - hol
    U = []
    for i in range(N):
        ph = Phi*i/N
        U.append(add(mul(math.cos(ph), R[i]), mul(math.sin(ph), cross(Ts[i], R[i]))))
    sel = range(0, N, fine)
    return [Xs[i] for i in sel], [Ts[i] for i in sel], [U[i] for i in sel], Wr, Phi/(2*math.pi)

H8 = 0.14                                         # height of the lift at the crossing of the figure-eight
circ = (lambda t: (math.cos(t), math.sin(t), 0.0), lambda t: (-math.sin(t), math.cos(t), 0.0))
eight = (lambda t: (math.cos(t), 0.5*math.sin(2*t), H8*math.sin(t)),
         lambda t: (-math.sin(t), math.cos(2*t), H8*math.cos(t)))
RC = ribbon(*circ, 120, 2, fine=5)
RE = ribbon(*eight, 150, 2, fine=5)
WR8, TW8 = RE[3], RE[4]

# independent check of Lk for the figure-eight ribbon with Gauss's integral
def lk_edges(R_, eps):
    Xs, Ts, Us = R_[0], R_[1], R_[2]
    n = len(Xs)
    E = [add(Xs[i], mul(eps, Us[i])) for i in range(n)]
    dX = [mul(0.5, sub(Xs[(i+1) % n], Xs[i-1])) for i in range(n)]
    dE = [mul(0.5, sub(E[(i+1) % n], E[i-1])) for i in range(n)]
    return gauss(Xs, dX, E, dE)
LK8 = lk_edges(RE, 0.06)
LKC = lk_edges(RC, 0.06)
assert abs(LK8 - 2) < 0.02 and abs(LKC - 2) < 0.02, (LK8, LKC)

FRONT, BACK = '#fbbf24', '#a855f7'
XC, XA, XE = 322, 397, 466                       # x of circle ribbon, arrow, figure-eight ribbon

def draw_ribbon(R_, view, S, cx, cy, w, maxlen=9):
    Xs, Ts, Us = R_[0], R_[1], R_[2]
    n = len(Xs)
    def pr(p):
        x, y, z = view(p)
        return (cx + S*x, cy - S*y, z)
    Aed = [pr(add(Xs[i], mul(w/2, Us[i]))) for i in range(n)]
    Bed = [pr(sub(Xs[i], mul(w/2, Us[i]))) for i in range(n)]
    eye = (0.0, 0.0, 1.0)
    facing = []
    for i in range(n):
        j = (i+1) % n
        nb = view(cross(add(Ts[i], Ts[j]), add(Us[i], Us[j])))   # band normal T x U, in view coordinates
        facing.append(dot(nb, eye) > 0)
    pieces, cur = [], [0]
    for i in range(1, n):
        if facing[i] == facing[cur[0]] and len(cur) < maxlen:
            cur.append(i)
        else:
            pieces.append(cur); cur = [i]
    pieces.append(cur)
    def depth(pc):
        return sum(Aed[i][2] + Bed[i][2] + Aed[(i+1) % n][2] + Bed[(i+1) % n][2] for i in pc) / (4*len(pc))
    pieces.sort(key=depth)
    s = []
    for pc in pieces:
        idx = pc + [(pc[-1]+1) % n]
        poly = [Aed[i] for i in idx] + [Bed[i] for i in reversed(idx)]
        col = FRONT if facing[pc[0]] else BACK
        s.append(f'  <polygon points="' + ' '.join(f'{p[0]:.1f},{p[1]:.1f}' for p in poly)
                 + f'" fill="{col}" stroke="{col}" stroke-width="0.5"/>')
        s.append(f'  <path d="{d_of([Aed[i] for i in idx])} {d_of([Bed[i] for i in idx])}" fill="none" '
                 f'stroke="#f8fafc" stroke-width="0.9" stroke-linecap="round" stroke-linejoin="round"/>')
    xs = [p[0] for p in Aed + Bed]; ys = [p[1] for p in Aed + Bed]
    return s, (min(xs), max(xs), min(ys), max(ys))

view_c = lookat((0.0, -0.55, 1.0), up=(0.0, 1.0, 0.0))      # circle seen from above, tilted
view_e = lookat((0.15, -0.45, 1.0), up=(1.0, 0.0, 0.0))     # figure-eight, long axis vertical

# ----------------------------------------------------------------------------- labels and assembly
TW8s, WR8s = f'{TW8:.2f}', f'{WR8:.2f}'
L = {
 'en': dict(ta='(a) HOPF LINK', tb='(b) TWIST → WRITHE', lk='Lk = ½ (+1 + 1) = 1',
            note='½ × sum of crossing signs', circle='circular axis', eight='figure-eight axis',
            both='Lk = Tw + Wr = 2 in both'),
 'sr': dict(ta='(а) ХОПФОВ ЛИНК', tb='(б) УВИЈАЊЕ → ЗАВОЈИТОСТ', lk='Lk = ½ (+1 + 1) = 1',
            note='½ × збир знакова укрштања', circle='кружна оса', eight='оса у облику осмице',
            both='Lk = Tw + Wr = 2 у оба случаја'),
}
for lang, T in L.items():
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="22" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["ta"]}</text>')
    s.append(f'  <text x="262" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["tb"]}</text>')
    s.append('  <line x1="246" y1="44" x2="246" y2="300" stroke="#1e293b" stroke-width="1.5"/>')
    # Hopf link: ring 2 below/above handled by gaps
    for a, gaps, col in ((A1, gaps1, '#38bdf8'), (A2, gaps2, '#f472b6')):
        for pc in gapped_paths(a, gaps, HALF):
            s.append(f'  <path d="{d_of(pc)}" fill="none" stroke="{col}" stroke-width="5" stroke-linecap="round" stroke-linejoin="round"/>')
    i1 = min(range(NA), key=lambda k: A1[k][0]); i2 = max(range(NA), key=lambda k: A2[k][0])
    s.append(arrow(A1, (i1 + NA//14) % NA, '#e0f2fe'))
    s.append(arrow(A2, (i2 + NA//14) % NA, '#fce7f3'))
    mx = sum(c[0][0] for c in CR) / 2; my = sum(c[0][1] for c in CR) / 2
    for (pt, i, u, j, v, top, sign) in CR:
        dx, dy = pt[0] - mx, pt[1] - my; dn = math.hypot(dx, dy); dx, dy = dx/dn, dy/dn
        s.append(f'  <circle cx="{pt[0]:.1f}" cy="{pt[1]:.1f}" r="12" fill="none" stroke="#fbbf24" stroke-width="1.2" stroke-dasharray="2 2"/>')
        s.append(f'  <text x="{pt[0] + 27*dx:.1f}" y="{pt[1] + 27*dy + 5:.1f}" fill="#fbbf24" {F} font-size="13" font-weight="bold" text-anchor="middle">+1</text>')
    s.append(f'  <text x="{CXA}" y="272" fill="#fbbf24" {F} font-size="14" font-weight="bold" text-anchor="middle">{T["lk"]}</text>')
    s.append(f'  <text x="{CXA}" y="292" fill="#94a3b8" {F} font-size="11" text-anchor="middle">{T["note"]}</text>')
    # ribbons
    rc, bc = draw_ribbon(RC, view_c, 50, XC, 136, 0.34)
    re_, be = draw_ribbon(RE, view_e, 68, XE, 136, 0.22)
    s += rc + re_
    s.append(f'  <path d="M {XA - 10} 136 L {XA + 6} 136" stroke="#e2e8f0" stroke-width="2"/>')
    s.append(f'  <polygon points="{XA + 13},136 {XA + 5},131 {XA + 5},141" fill="#e2e8f0"/>')
    dec = (lambda v: v.replace('.', ',')) if lang == 'sr' else (lambda v: v)     # decimal comma in Serbian labels
    for x, ttl, tw, wr in ((XC, T['circle'], 'Tw = 2', 'Wr = 0'), (XE, T['eight'], f'Tw ≈ {dec(TW8s)}', f'Wr ≈ {dec(WR8s)}')):
        s.append(f'  <text x="{x}" y="222" fill="#94a3b8" {F} font-size="11" text-anchor="middle">{ttl}</text>')
        s.append(f'  <text x="{x}" y="243" fill="#e2e8f0" {F} font-size="12.5" text-anchor="middle">{tw}</text>')
        s.append(f'  <text x="{x}" y="262" fill="#e2e8f0" {F} font-size="12.5" text-anchor="middle">{wr}</text>')
    s.append(f'  <text x="393" y="292" fill="#fbbf24" {F} font-size="13.5" font-weight="bold" text-anchor="middle">{T["both"]}</text>')
    s.append('</svg>')
    (out / f'dna_ribbons_linking_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print(f'Hopf Lk = {LK_HOPF:.4f}; figure-eight: Wr = {WR8:.4f}, Tw = {TW8:.4f}, Lk(edges) = {LK8:.4f}; circle Lk(edges) = {LKC:.4f}')
print('ribbon boxes', [round(v) for v in bc], [round(v) for v in be])
