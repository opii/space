"""Lesson `riemann_zeta` figure: Chebyshev psi(x) and its explicit-formula reconstruction from the first 30 zeta zeros."""
import cmath, math, pathlib, sys
out = pathlib.Path(sys.argv[1])
GAMMAS = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062, 37.586178, 40.918719, 43.327073, 48.005151, 49.773832,
          52.970321, 56.446248, 59.347044, 60.831779, 63.010142, 65.112544, 67.079811, 69.546402, 72.067158, 75.704691,
          77.144840, 79.337375, 82.910381, 84.735493, 87.425275, 88.809111, 92.491899, 94.651344, 95.870634, 98.831194]
def psi(x):
    s = 0.0
    for n in range(2, int(x) + 1):
        m, p = n, None
        for q in range(2, n + 1):
            if m % q == 0:
                p = q; break
        while m % p == 0:
            m //= p
        if m == 1:
            s += math.log(p)
    return s
def psi_zeros(x, N=30):
    s = x - math.log(2 * math.pi) - 0.5 * math.log(1 - x ** -2)
    for g in GAMMAS[:N]:
        rho = complex(0.5, g)
        s -= 2 * (cmath.exp(rho * math.log(x)) / rho).real
    return s
# sanity check between prime powers
for x in (5.5, 10.5, 20.5, 28.5):
    print(f'x={x}: psi={psi(x):.3f}  30 zeros={psi_zeros(x):.3f}')
X0, X1, Y0, Y1 = 2.0, 30.0, 0.0, 32.0
PX0, PX1, PY0, PY1 = 60, 500, 270, 60
def sx(x): return PX0 + (x - X0) / (X1 - X0) * (PX1 - PX0)
def sy(y): return PY0 - (y - Y0) / (Y1 - Y0) * (PY0 - PY1)
# staircase path
pts, x = [], X0
xs = [X0 + i * 0.01 for i in range(int((X1 - X0) / 0.01) + 1)]
stair = []
prev = None
for x in xs:
    y = psi(x)
    if prev is not None and abs(y - prev) > 1e-9:
        stair.append((sx(x), sy(prev)))
    stair.append((sx(x), sy(y)))
    prev = y
smooth = [(sx(x), sy(psi_zeros(x))) for x in [X0 + i * 0.05 for i in range(int((X1 - X0) / 0.05) + 1)]]
def path(points):
    return 'M ' + ' L '.join(f'{a:.1f} {b:.1f}' for a, b in points)
F = "font-family=\"'Inter', sans-serif\""
L = {
 'en': dict(title='PRIMES FROM ZETA ZEROS', l1='ψ(x): jumps of log p at prime powers', l2='x − Σ over 30 zeros − …', l3='x (no zeros)'),
 'sr': dict(title='ПРОСТИ БРОЈЕВИ ИЗ НУЛА ЗЕТА ФУНКЦИЈЕ', l1='ψ(x): скокови log p у степенима простих', l2='x − Σ по 30 нула − …', l3='x (без нула)'),
}
for lang, T in L.items():
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{T["title"]}</text>')
    # axes and ticks
    s.append(f'  <line x1="{PX0}" y1="{PY0}" x2="{PX1}" y2="{PY0}" stroke="#64748b" stroke-width="1.2"/>')
    s.append(f'  <line x1="{PX0}" y1="{PY0}" x2="{PX0}" y2="{PY1 - 6}" stroke="#64748b" stroke-width="1.2"/>')
    for t in (5, 10, 15, 20, 25, 30):
        s.append(f'  <line x1="{sx(t):.1f}" y1="{PY0}" x2="{sx(t):.1f}" y2="{PY0 + 4}" stroke="#64748b"/>')
        s.append(f'  <text x="{sx(t):.1f}" y="{PY0 + 16}" fill="#64748b" {F} font-size="10" text-anchor="middle">{t}</text>')
    for t in (10, 20, 30):
        s.append(f'  <line x1="{PX0 - 4}" y1="{sy(t):.1f}" x2="{PX0}" y2="{sy(t):.1f}" stroke="#64748b"/>')
        s.append(f'  <text x="{PX0 - 8}" y="{sy(t) + 3:.1f}" fill="#64748b" {F} font-size="10" text-anchor="end">{t}</text>')
    s.append(f'  <text x="{PX1 + 8}" y="{PY0 + 4}" fill="#64748b" {F} font-size="11">x</text>')
    # curves
    s.append(f'  <line x1="{sx(X0):.1f}" y1="{sy(X0):.1f}" x2="{sx(X1):.1f}" y2="{sy(X1):.1f}" stroke="#94a3b8" stroke-width="1.2" stroke-dasharray="5 4"/>')
    s.append(f'  <path d="{path(smooth)}" fill="none" stroke="#f472b6" stroke-width="1.8"/>')
    s.append(f'  <path d="{path(stair)}" fill="none" stroke="#38bdf8" stroke-width="2.4"/>')
    # legend
    lx, ly = 78, 56
    s.append(f'  <line x1="{lx}" y1="{ly}" x2="{lx + 24}" y2="{ly}" stroke="#38bdf8" stroke-width="2.4"/>')
    s.append(f'  <text x="{lx + 32}" y="{ly + 4}" fill="#e2e8f0" {F} font-size="11">{T["l1"]}</text>')
    s.append(f'  <line x1="{lx}" y1="{ly + 20}" x2="{lx + 24}" y2="{ly + 20}" stroke="#f472b6" stroke-width="1.8"/>')
    s.append(f'  <text x="{lx + 32}" y="{ly + 24}" fill="#e2e8f0" {F} font-size="11">{T["l2"]}</text>')
    s.append(f'  <line x1="{lx}" y1="{ly + 40}" x2="{lx + 24}" y2="{ly + 40}" stroke="#94a3b8" stroke-width="1.2" stroke-dasharray="5 4"/>')
    s.append(f'  <text x="{lx + 32}" y="{ly + 44}" fill="#e2e8f0" {F} font-size="11">{T["l3"]}</text>')
    s.append('</svg>')
    (out / f'riemann_zeta_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print('svg written')
