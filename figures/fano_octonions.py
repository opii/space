"""Lesson `quaternions_octonions` figure: octonion multiplication on the Fano plane (computed label assignment and arrow directions)."""
import itertools, math, pathlib, sys
out = pathlib.Path(sys.argv[1])
TRIPLES = [(1, 2, 4), (2, 3, 5), (3, 4, 6), (4, 5, 7), (5, 6, 1), (6, 7, 2), (7, 1, 3)]   # e_i e_j = e_k
CX, CY, RT = 175.0, 178.0, 118.0      # triangle centre and circumradius
V1 = (CX, CY - RT); V2 = (CX - RT * math.sqrt(3) / 2, CY + RT / 2); V3 = (CX + RT * math.sqrt(3) / 2, CY + RT / 2)
mid = lambda a, b: ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
M12, M23, M31 = mid(V1, V2), mid(V2, V3), mid(V3, V1)
C = (CX, CY)
PTS = {'V1': V1, 'V2': V2, 'V3': V3, 'M12': M12, 'M23': M23, 'M31': M31, 'C': C}
LINES = [('V1', 'M12', 'V2'), ('V2', 'M23', 'V3'), ('V3', 'M31', 'V1'), ('V1', 'C', 'M23'), ('V2', 'C', 'M31'), ('V3', 'C', 'M12'), ('M12', 'M23', 'M31')]
names = list(PTS)
sol = None
for perm in itertools.permutations(names):
    phi = dict(zip(range(1, 8), perm))
    if all(any(set(phi[i] for i in t) == set(L) for L in LINES) for t in TRIPLES):
        sol = phi; break
assert sol, 'no assignment'
def cyc_equal(a, b): return any(tuple(a[k:] + a[:k]) == tuple(b) for k in range(3))
arrows = []
for t in TRIPLES:
    pts = tuple(sol[i] for i in t)
    L = next(L for L in LINES if set(L) == set(pts))
    forward = cyc_equal(list(pts), list(L))
    arrows.append((L, forward))
print('assignment', sol)
F = "font-family=\"'Inter', sans-serif\""
def arrowhead(p, d, color, size=8):
    n = math.hypot(*d); ux, uy = d[0] / n, d[1] / n
    tip = (p[0] + ux * size / 2, p[1] + uy * size / 2)
    base = (p[0] - ux * size / 2, p[1] - uy * size / 2)
    l = (base[0] - uy * size * 0.55, base[1] + ux * size * 0.55); r = (base[0] + uy * size * 0.55, base[1] - ux * size * 0.55)
    return f'<polygon points="{tip[0]:.1f},{tip[1]:.1f} {l[0]:.1f},{l[1]:.1f} {r[0]:.1f},{r[1]:.1f}" fill="{color}"/>'
COL = ['#38bdf8', '#f472b6', '#a855f7', '#fbbf24', '#34d399', '#fb923c', '#e2e8f0']
INR = RT / 2          # inscribed circle radius
L = {'en': dict(title='OCTONION MULTIPLICATION ON THE FANO PLANE', rule='e_i e_j = e_k along each line', rev='against the arrow: e_j e_i = −e_k', sq='e_i² = −1 for every i', lines='7 points · 7 lines · 3 points per line'),
     'sr': dict(title='МНОЖЕЊЕ ОКТОНИОНА НА ФАНОВОЈ РАВНИ', rule='e_i e_j = e_k дуж сваке праве', rev='супротно стрелици: e_j e_i = −e_k', sq='e_i² = −1 за свако i', lines='7 тачака · 7 правих · 3 тачке на правој')}
def sub(t):
    return t.replace('e_i', 'e<tspan dy="3" font-size="9">i</tspan><tspan dy="-3">').replace('e_j', 'e<tspan dy="3" font-size="9">j</tspan><tspan dy="-3">').replace('e_k', 'e<tspan dy="3" font-size="9">k</tspan><tspan dy="-3">')
def fix_tspans(t):
    # close the trailing open tspans produced by sub()
    return t + '</tspan>' * t.count('<tspan dy="-3">')
for lang, T in L.items():
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    for idx, (Lname, forward) in enumerate(arrows):
        color = COL[idx]
        a, b, c = (PTS[n] for n in Lname)
        if Lname == ('M12', 'M23', 'M31'):
            s.append(f'  <circle cx="{CX}" cy="{CY}" r="{INR:.1f}" fill="none" stroke="{color}" stroke-width="2"/>')
            # direction of travel M12 -> M23 -> M31 on the circle, arrow at the bottom point
            ang = lambda p: math.atan2(p[1] - CY, p[0] - CX)
            a1, a2 = ang(M12), ang(M23)
            sign = 1 if ((a2 - a1) % (2 * math.pi)) < math.pi else -1
            if not forward: sign = -sign
            th = math.pi / 2 + 0.6
            p = (CX + INR * math.cos(th), CY + INR * math.sin(th)); d = (-math.sin(th) * sign, math.cos(th) * sign)
            s.append('  ' + arrowhead(p, d, color))
        else:
            s.append(f'  <line x1="{a[0]:.1f}" y1="{a[1]:.1f}" x2="{c[0]:.1f}" y2="{c[1]:.1f}" stroke="{color}" stroke-width="2"/>')
            start, end = (a, c) if forward else (c, a)
            p = mid(mid(a, b), b) if forward else mid(mid(c, b), b)
            p = mid(start, b)
            s.append('  ' + arrowhead(p, (end[0] - start[0], end[1] - start[1]), color))
    for i, n in sol.items():
        x, y = PTS[n]
        s.append(f'  <circle cx="{x:.1f}" cy="{y:.1f}" r="11" fill="#0f172a" stroke="#e2e8f0" stroke-width="1.5"/>')
        s.append(f'  <text x="{x:.1f}" y="{y + 4:.1f}" fill="#e2e8f0" {F} font-size="11" font-weight="bold" text-anchor="middle">e<tspan dy="3" font-size="8">{i}</tspan></text>')
    x0 = 340
    s.append(f'  <text x="{x0}" y="110" fill="#fbbf24" {F} font-size="13" font-weight="bold">{fix_tspans(sub(T["rule"]))}</text>')
    s.append(f'  <text x="{x0}" y="138" fill="#e2e8f0" {F} font-size="11">{fix_tspans(sub(T["rev"]))}</text>')
    s.append(f'  <text x="{x0}" y="162" fill="#e2e8f0" {F} font-size="11">{fix_tspans(sub(T["sq"]))}</text>')
    s.append(f'  <text x="{x0}" y="200" fill="#94a3b8" {F} font-size="10.5">{T["lines"]}</text>')
    s.append('</svg>')
    (out / f'quaternions_octonions_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print('svg written')
