"""Lesson `lean_concept_map` figures: concept graphs read from Mathlib.

The edges come from lean/scripts/ConceptGraph.lean (stored in figures/data/concept_edges.txt):
`A -> B` means that the definition of A uses B; `T :: A, B, ...` lists the concepts in the statement
of the theorem T. For each figure we take the reachability relation of the full graph, restrict it to
the figure's concepts, remove every edge implied by a longer path, and lay the graph out in layers.

Usage: python3 figures/concept_graph.py <out_dir> [--refresh]   (--refresh reruns Lean first)
"""
import os, pathlib, subprocess, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / 'figures' / 'data' / 'concept_edges.txt'
args = [a for a in sys.argv[1:] if not a.startswith('--')]
OUT = pathlib.Path(args[0]) if args else pathlib.Path.cwd()
if '--refresh' in sys.argv:
    env = dict(os.environ, PATH=f"{pathlib.Path.home() / '.elan' / 'bin'}:{os.environ['PATH']}")
    DATA.write_text(subprocess.run(['lake', 'env', 'lean', 'scripts/ConceptGraph.lean'], cwd=ROOT / 'lean', env=env,
                                   capture_output=True, text=True, check=True).stdout, encoding='utf-8')

edges, bridges = {}, {}
for line in DATA.read_text(encoding='utf-8').splitlines():
    if ' -> ' in line:
        a, b = line.split(' -> ')
        edges.setdefault(a, set()).add(b)
    elif ' :: ' in line:
        t, rest = line.split(' :: ')
        bridges[t] = {x.strip() for x in rest.split(',') if x.strip()}


def closure(a, seen=None):
    seen = set() if seen is None else seen
    for b in edges.get(a, ()):
        if b not in seen:
            seen.add(b)
            closure(b, seen)
    return seen


def reduced(nodes):
    """Edges among `nodes` (A uses B), without the ones implied by a longer path."""
    reach = {a: closure(a) & set(nodes) for a in nodes}
    return {(a, b) for a in nodes for b in reach[a]
            if not any(b in reach[c] for c in reach[a] if c != b)}


def layers(nodes, es):
    level = {}
    def depth(a):
        if a not in level:
            level[a] = 1 + max((depth(b) for (x, b) in es if x == a), default=-1)
        return level[a]
    for a in nodes:
        depth(a)
    # pull a concept that uses none of the others up to just below its lowest user (short edges)
    for a in nodes:
        users = [level[x] for (x, b) in es if b == a]
        if level[a] == 0 and users:
            level[a] = min(users) - 1
    return level


F = "font-family=\"'Inter', sans-serif\""
HEAD = ('<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" '
        'style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); '
        'box-shadow: 0 10px 30px rgba(0,0,0,0.5);">')
FS = 10.5


def width(label):
    return 0.6 * FS * len(label) + 16


def draw(spec, lang):
    nodes = [n for n, *_ in spec['nodes']]
    label = {n: l for n, l, _ in spec['nodes']}
    colour = {n: c for n, _, c in spec['nodes']}
    es = reduced(nodes)
    lvl = layers(nodes, es)
    top = max(lvl.values())
    y_of = {k: spec['y0'] - (spec['y0'] - spec['y1']) * k / top for k in range(top + 1)}
    pos = {}
    for k in range(top + 1):
        row = [n for n in nodes if lvl[n] == k]
        if k > 0:  # barycentre ordering: sit above the concepts you use
            row.sort(key=lambda n: sum(pos[b][0] for (a, b) in es if a == n) / max(1, sum(1 for (a, b) in es if a == n)))
        total = sum(width(label[n]) for n in row) + 18 * (len(row) - 1)
        x = 270 - total / 2
        for n in row:
            w = width(label[n])
            pos[n] = (x + w / 2, y_of[k], w)
            x += w + 18
    s = [HEAD, f'  <text x="24" y="28" fill="#94a3b8" {F} font-size="12" font-weight="bold">{spec["title"][lang]}</text>']
    for a, b in sorted(es):
        (xa, ya, _), (xb, yb, _) = pos[a], pos[b]
        s.append(f'  <line x1="{xb:.1f}" y1="{yb - 11:.1f}" x2="{xa:.1f}" y2="{ya + 11:.1f}" stroke="{colour[a]}" stroke-width="1.6" opacity="0.6"/>')
    for t, (a, b) in spec.get('bridges', {}).items():
        assert {a, b} <= bridges[t], (t, a, b, bridges[t])   # the theorem really mentions both
        (xa, ya, _), (xb, yb, _) = pos[a], pos[b]
        s.append(f'  <line x1="{xa:.1f}" y1="{ya:.1f}" x2="{xb:.1f}" y2="{yb:.1f}" stroke="#fbbf24" stroke-width="1.6" stroke-dasharray="5 4" opacity="0.85"/>')
    for (a, b), text in spec.get('notes', {}).items():
        assert (a, b) in es, (a, b)
        (xa, ya, _), (xb, yb, _) = pos[a], pos[b]
        xm, ym = (xa + xb) / 2, (ya + yb) / 2
        anchor = 'end' if xm < 270 else 'start'
        dx = -8 if anchor == 'end' else 8
        s.append(f'  <text x="{xm + dx:.1f}" y="{ym + 3:.1f}" fill="#94a3b8" {F} font-size="9.5" font-style="italic" text-anchor="{anchor}">{text[lang]}</text>')
    for n in nodes:
        x, y, w = pos[n]
        s.append(f'  <rect x="{x - w / 2:.1f}" y="{y - 11:.1f}" width="{w:.1f}" height="22" rx="7" fill="#0b1222" stroke="{colour[n]}" stroke-width="1.4"/>')
        s.append(f'  <text x="{x:.1f}" y="{y + 3.8:.1f}" fill="{colour[n]}" {F} font-size="{FS}" text-anchor="middle">{label[n]}</text>')
    s.append(f'  <text x="24" y="304" fill="#64748b" {F} font-size="10">{spec["legend"][lang]}</text>')
    s.append('</svg>')
    for n in nodes:
        x, y, w = pos[n]
        assert 8 <= x - w / 2 and x + w / 2 <= 532, (n, x, w)
    return '\n'.join(s)


BLUE, PURPLE, PINK, AMBER, GREY = '#38bdf8', '#a855f7', '#f472b6', '#fbbf24', '#e2e8f0'
FIGS = {
    'lean_concept_map_a': {
        'title': {'en': 'WHAT THE LEVI-CIVITA CONNECTION IS BUILT ON, READ FROM MATHLIB',
                  'sr': 'НА ЧЕМУ ПОЧИВА ЛЕВИ-ЧИВИТИНА КОНЕКСИЈА, ПРОЧИТАНО ИЗ MATHLIB-А'},
        'legend': {'en': 'a line: the upper concept is defined using the lower one',
                   'sr': 'линија: горњи појам је дефинисан помоћу доњег'},
        'y0': 270, 'y1': 62,
        'nodes': [('Real', 'Real', BLUE), ('MetricSpace', 'MetricSpace', BLUE),
                  ('NormedAddCommGroup', 'NormedAddCommGroup', BLUE), ('InnerProductSpace', 'InnerProductSpace', BLUE),
                  ('ChartedSpace', 'ChartedSpace', PURPLE), ('IsManifold', 'IsManifold', PURPLE),
                  ('TangentSpace', 'TangentSpace', PURPLE), ('VectorField.mlieBracket', 'mlieBracket', PURPLE),
                  ('Bundle.RiemannianMetric', 'RiemannianMetric', PINK), ('CovariantDerivative', 'CovariantDerivative', PINK),
                  ('CovariantDerivative.IsLeviCivitaConnection', 'IsLeviCivitaConnection', AMBER)],
    },
    'lean_concept_map_b': {
        'title': {'en': 'ONE EXPONENTIAL, MANY FACES, READ FROM MATHLIB',
                  'sr': 'ЈЕДНА ЕКСПОНЕНЦИЈАЛНА ФУНКЦИЈА, МНОГО ЛИЦА, ИЗ MATHLIB-А'},
        'legend': {'en': 'solid: defined using the lower concept · dashed: a theorem connects them',
                   'sr': 'пуна линија: дефинисано помоћу доњег појма · испрекидана: повезује их теорема'},
        'y0': 270, 'y1': 70,
        'nodes': [('Real', 'Real', BLUE), ('tsum', 'tsum', BLUE), ('Matrix', 'Matrix', PINK),
                  ('Quaternion', 'Quaternion', PINK), ('Complex', 'Complex', BLUE),
                  ('NormedSpace.exp', 'NormedSpace.exp', AMBER), ('Complex.exp', 'Complex.exp', AMBER),
                  ('Real.exp', 'Real.exp', PURPLE), ('Real.cos', 'Real.cos', PURPLE), ('Real.pi', 'Real.pi', PURPLE)],
        'bridges': {'Complex.exp_eq_exp_ℂ': ('Complex.exp', 'NormedSpace.exp'),
                    'Quaternion.exp_of_re_eq_zero': ('Quaternion', 'NormedSpace.exp'),
                    'Matrix.exp_diagonal': ('Matrix', 'NormedSpace.exp')},
    },
}

for name, spec in FIGS.items():
    for lang in ('en', 'sr'):
        (OUT / f'{name}_{lang}.svg').write_text(draw(spec, lang), encoding='utf-8')
for name, spec in FIGS.items():
    nodes = [n for n, *_ in spec['nodes']]
    print(name, sorted(reduced(nodes)))
