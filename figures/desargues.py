"""Lesson `projective_geometry` figure: a computed Desargues configuration (two triangles in perspective from O; P, Q, R collinear)."""
import pathlib, sys
out = pathlib.Path(sys.argv[1])
O = (60.0, 140.0)
DIRS = {'a': (120.0, -60.0), 'b': (200.0, 20.0), 'c': (110.0, 90.0)}
T1 = {'a': 0.4, 'b': 0.8, 'c': 0.8}      # first triangle ABC
T2 = {'a': 1.3, 'b': 1.5, 'c': 1.1}      # second triangle A'B'C'
def pt(k, t): return (O[0] + t * DIRS[k][0], O[1] + t * DIRS[k][1])
A, B, C = (pt(k, T1[k]) for k in 'abc')
A2, B2, C2 = (pt(k, T2[k]) for k in 'abc')
def meet(p1, p2, q1, q2):
    # intersection of line p1p2 with line q1q2 (homogeneous cross products)
    def line(u, v): return (u[1] - v[1], v[0] - u[0], u[0] * v[1] - u[1] * v[0])
    l1, l2 = line(p1, p2), line(q1, q2)
    x = l1[1] * l2[2] - l1[2] * l2[1]; y = l1[2] * l2[0] - l1[0] * l2[2]; w = l1[0] * l2[1] - l1[1] * l2[0]
    return (x / w, y / w)
P = meet(A, B, A2, B2); Q = meet(B, C, B2, C2); R = meet(C, A, C2, A2)
# collinearity check (should be ~0)
det = (Q[0] - P[0]) * (R[1] - P[1]) - (Q[1] - P[1]) * (R[0] - P[0])
print('P', [round(v, 1) for v in P], 'Q', [round(v, 1) for v in Q], 'R', [round(v, 1) for v in R], 'collinearity det', round(det, 6))
F = "font-family=\"'Inter', sans-serif\""
def line(p, q, color, w, dash=None, op=1.0):
    d = f' stroke-dasharray="{dash}"' if dash else ''
    return f'  <line x1="{p[0]:.1f}" y1="{p[1]:.1f}" x2="{q[0]:.1f}" y2="{q[1]:.1f}" stroke="{color}" stroke-width="{w}"{d} opacity="{op}"/>'
def ext(p, q, s):  # point beyond q on the ray p->q, factor s
    return (p[0] + s * (q[0] - p[0]), p[1] + s * (q[1] - p[1]))
def label(p, text, color, dx=6, dy=-6, size=12, bold=True):
    b = ' font-weight="bold"' if bold else ''
    return f'  <text x="{p[0] + dx:.1f}" y="{p[1] + dy:.1f}" fill="{color}" {F} font-size="{size}"{b}>{text}</text>'
L = {'en': dict(title='DESARGUES: PERSPECTIVE FROM A POINT ⇔ FROM A LINE', axis='axis of perspectivity', centre='centre'),
     'sr': dict(title='ДЕЗАРГ: ПЕРСПЕКТИВА ИЗ ТАЧКЕ ⇔ ИЗ ПРАВЕ', axis='оса перспективе', centre='центар')}
for lang, T in L.items():
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    # rays from O through the far vertices
    for V in (A2, B2, C2):
        s.append(line(O, ext(O, V, 1.08), '#64748b', 1.2))
    # extended sides (dashed) to the intersection points
    for (U, V, X) in ((A, B, P), (A2, B2, P), (B, C, Q), (B2, C2, Q), (C, A, R), (C2, A2, R)):
        s.append(line(U, X, '#94a3b8', 1, '4 4', 0.7))
    # axis through P, Q, R
    lo = min((P, Q, R), key=lambda z: z[0]); hi = max((P, Q, R), key=lambda z: z[0])
    s.append(line(ext(hi, lo, 1.12), ext(lo, hi, 1.12), '#fbbf24', 2.2))
    # triangles
    s.append(f'  <polygon points="{A[0]:.1f},{A[1]:.1f} {B[0]:.1f},{B[1]:.1f} {C[0]:.1f},{C[1]:.1f}" fill="rgba(56,189,248,0.15)" stroke="#38bdf8" stroke-width="2.2"/>')
    s.append(f'  <polygon points="{A2[0]:.1f},{A2[1]:.1f} {B2[0]:.1f},{B2[1]:.1f} {C2[0]:.1f},{C2[1]:.1f}" fill="rgba(244,114,182,0.12)" stroke="#f472b6" stroke-width="2.2"/>')
    # points and labels
    for V in (A, B, C): s.append(f'  <circle cx="{V[0]:.1f}" cy="{V[1]:.1f}" r="3.5" fill="#38bdf8"/>')
    for V in (A2, B2, C2): s.append(f'  <circle cx="{V[0]:.1f}" cy="{V[1]:.1f}" r="3.5" fill="#f472b6"/>')
    for V in (P, Q, R): s.append(f'  <circle cx="{V[0]:.1f}" cy="{V[1]:.1f}" r="4.5" fill="#fbbf24"/>')
    s.append(f'  <circle cx="{O[0]:.1f}" cy="{O[1]:.1f}" r="4.5" fill="#e2e8f0"/>')
    s.append(label(O, 'O', '#e2e8f0', -16, 4))
    s.append(label(O, T['centre'], '#94a3b8', -24, 22, 10, False))
    s.append(label(A, 'A', '#38bdf8', -4, -9)); s.append(label(B, 'B', '#38bdf8', -2, -9)); s.append(label(C, 'C', '#38bdf8', -4, 17))
    s.append(label(A2, "A′", '#f472b6', 6, -4)); s.append(label(B2, "B′", '#f472b6', 6, -6)); s.append(label(C2, "C′", '#f472b6', 6, 14))
    s.append(label(P, 'P', '#fbbf24', 8, 4)); s.append(label(Q, 'Q', '#fbbf24', 8, 4)); s.append(label(R, 'R', '#fbbf24', 8, 4))
    mid = ((P[0] + R[0]) / 2, (P[1] + R[1]) / 2)
    s.append(label(mid, T['axis'], '#fbbf24', -40, 22, 11, False))
    s.append('</svg>')
    (out / f'projective_geometry_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
