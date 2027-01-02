"""The Bridge (lesson `bridges_map`): the Reference Points and the chapters of physics that rest on them.
Left: the Reference Points in reading order, grouped by their chapter of the spine; right: the chapters of Part Two.
A line joins a Reference Point to a chapter when a lesson of that chapter cites it (a link to #rp-<key>); its width is
the number of such lessons. Everything is read from the pages by tools/refpoints.py and from the registry.
When the Reference Points become too many for one column, each node stands for a home lesson and carries the numbers
of its Reference Points ("1.1–1.2"). The numbers are the computed ones of the registry (tools/registry.py).
Usage: python3 figures/refpoints_graph.py <out_dir>     writes refpoints_graph_en.svg and refpoints_graph_sr.svg
       python3 figures/refpoints_graph.py --update      also puts the figure into work/en|sr/bridges_map.md"""
import collections, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
import refpoints   # noqa: E402
UPDATE = '--update' in sys.argv
args = [a for a in sys.argv[1:] if not a.startswith('--')]
OUT = pathlib.Path(args[0]) if args else (ROOT / 'work' if UPDATE else pathlib.Path.cwd())
reg, points, cited_by, rests, problems, warnings = refpoints.collect()
assert not problems, 'tools/refpoints.py reports problems; fix them first'
APPS = [c for c in reg.chapters if c.tier == 'applications']
SHORT = {'foundations': ('Foundations', 'Заснивање'), 'curves-surfaces': ('Curves & surfaces', 'Криве и површи'),
         'topology': ('Topology & dimension', 'Топологија и димензија'), 'connections': ('Connections & curvature', 'Конексије и кривина'),
         'models': ('Model geometries', 'Моделске геометрије'), 'projective-spinor': ('Projective & spinor', 'Пројективна и спинорска'),
         'linear-systems': ('Linear systems', 'Линеарни системи'), 'fourier': ('Fourier analysis', 'Фуријеова анализа'),
         'logarithm-primes': ('Logarithm & zeta', 'Логаритам и зета'),
         'toolkit': ('Variational toolkit', 'Варијациони апарат'), 'mechanics': ('Classical mechanics', 'Класична механика'),
         'ships-wings': ('Ships and wings', 'Брод и крило'),
         'relativity': ('Relativity', 'Релативност'), 'quantum': ('Quantum mechanics', 'Квантна механика'),
         'fields': ('Fields & gravity', 'Поља и гравитација')}
COLOUR = dict(zip((c.id for c in APPS), ('#38bdf8', '#e2e8f0', '#f472b6', '#a855f7', '#fbbf24')))
assert len(COLOUR) == len(APPS), 'more chapters of physics than colours'
MAX_SINGLE = 18
# nodes: (label, chapter id of the spine, [keys])
if len(points) <= MAX_SINGLE:
    nodes = [(reg.rp_no[key], reg.by_stem[p['en'].stem].chapter, [key]) for key, p in points.items()]
else:
    by_page = collections.OrderedDict()
    for key, p in points.items():
        by_page.setdefault(p['en'].stem, []).append(key)
    # the Reference Points of one lesson are consecutive in the numbering, so a range names them
    nodes = [(reg.rp_no[keys[0]] if len(keys) == 1 else f'{reg.rp_no[keys[0]]}–{reg.rp_no[keys[-1]]}',
              reg.by_stem[stem].chapter, keys) for stem, keys in by_page.items()]
assert all(reg.by_id[ch].tier == 'spine' and ch in SHORT for _, ch, _ in nodes), 'a Reference Point outside the spine'
n = len(nodes)
TOPY, BOTY = 70, 284
step = min(24.0, (BOTY - TOPY) / max(n - 1, 1))
y0 = (TOPY + BOTY) / 2 - step * (n - 1) / 2
node_y = [y0 + step * i for i in range(n)]
weight = collections.Counter()    # (node index, chapter of physics) -> citing lessons
for i, (_, _, keys) in enumerate(nodes):
    lessons = {stem for key in keys for stem in cited_by.get(key, [])}
    for stem in lessons:
        ch = reg.chapter_of(stem)
        if ch.tier == 'applications':
            weight[(i, ch.id)] += 1
TOP = max(weight.values()) if weight else 1
F = "font-family=\"'Inter', sans-serif\""
LX, RX = 236, 352
mid = (TOPY + BOTY) / 2
apps_y = {c.id: mid + 56 * (i - (len(APPS) - 1) / 2) for i, c in enumerate(APPS)}
TITLE = {'en': 'THE REFERENCE POINTS AND THE PHYSICS THAT RESTS ON THEM', 'sr': 'ОСЛОНЦИ И ФИЗИКА КОЈА СЕ НА ЊИХ ОСЛАЊА'}
HEAD = {'en': ('Reference Points of the spine', 'physical applications'), 'sr': ('ослонци кичме', 'физичке примене')}
NOTE = {'en': 'a line = a lesson of that chapter cites the Reference Point; width = how many lessons',
        'sr': 'линија = лекција те главе наводи ослонац; дебљина = колико лекција'}
fs = 11.5 if step >= 18 else 9.5
for k, lang in enumerate(('en', 'sr')):
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{TITLE[lang]}</text>')
    s.append(f'  <text x="{LX - 14}" y="52" fill="#94a3b8" {F} font-size="10" text-anchor="end">{HEAD[lang][0]}</text>')
    s.append(f'  <text x="{RX + 14}" y="52" fill="#94a3b8" {F} font-size="10">{HEAD[lang][1]}</text>')
    for (i, ap), w in sorted(weight.items()):
        s.append(f'  <line x1="{LX}" y1="{node_y[i]:.1f}" x2="{RX}" y2="{apps_y[ap]:.0f}" stroke="{COLOUR[ap]}" stroke-width="{1.0 + 3.0 * w / TOP:.1f}" opacity="0.65"/>')
    # groups: the chapters of the spine, with a bracket over their Reference Points
    groups = collections.OrderedDict()
    for i, (_, ch, _) in enumerate(nodes):
        groups.setdefault(ch, []).append(i)
    # the labels of neighbouring chapters keep a distance, also where a chapter has one Reference Point
    GAP = 11.5
    label_y = [(node_y[idx[0]] + node_y[idx[-1]]) / 2 for idx in groups.values()]
    for j in range(1, len(label_y)):
        label_y[j] = max(label_y[j], label_y[j - 1] + GAP)
    over = label_y[-1] - (node_y[-1] + 3)
    if over > 0:
        label_y[-1] -= over
        for j in range(len(label_y) - 2, -1, -1):
            label_y[j] = min(label_y[j], label_y[j + 1] - GAP)
    for (ch, idx), ly in zip(groups.items(), label_y):
        ya, yb = node_y[idx[0]], node_y[idx[-1]]
        bx = LX - 58
        s.append(f'  <line x1="{bx}" y1="{ya - 7:.1f}" x2="{bx}" y2="{yb + 7:.1f}" stroke="#94a3b8" stroke-width="1.2" opacity="0.7"/>')
        s.append(f'  <text x="{bx - 8}" y="{ly + 4:.1f}" fill="#94a3b8" {F} font-size="10.5" text-anchor="end">{SHORT[ch][k].replace("&", "&amp;")}</text>')
    for i, (label, _, _) in enumerate(nodes):
        y = node_y[i]
        s.append(f'  <circle cx="{LX}" cy="{y:.1f}" r="5" fill="#fbbf24"/>')
        s.append(f'  <text x="{LX - 12}" y="{y + 4:.1f}" fill="#e2e8f0" {F} font-size="{fs}" font-weight="bold" text-anchor="end">{label}</text>')
    for c in APPS:
        y = apps_y[c.id]
        s.append(f'  <circle cx="{RX}" cy="{y:.0f}" r="8" fill="{COLOUR[c.id]}"/>')
        s.append(f'  <text x="{RX + 14}" y="{y + 4:.0f}" fill="{COLOUR[c.id]}" {F} font-size="11.5" font-weight="bold">{SHORT[c.id][k].replace("&", "&amp;")}</text>')
    s.append(f'  <text x="24" y="306" fill="#94a3b8" {F} font-size="10">{NOTE[lang]}</text>')
    s.append('</svg>')
    (OUT / f'refpoints_graph_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
for i, (label, ch, _) in enumerate(nodes):
    print(f'{label:<10}{ch:<20}' + ''.join(f'{weight[(i, a.id)]:>4}' for a in APPS))
if UPDATE:
    for lang in ('en', 'sr'):
        page = ROOT / 'work' / lang / 'bridges_map.md'
        text = page.read_text(encoding='utf-8')
        svg = (OUT / f'refpoints_graph_{lang}.svg').read_text(encoding='utf-8').strip()
        mine = [m for m in re.finditer(r'<svg .*?</svg>', text, re.S) if f'>{TITLE[lang]}</text>' in m.group(0)]
        assert len(mine) == 1, f'{lang}: expected one figure titled "{TITLE[lang]}" on the Bridge'
        page.write_text(text[:mine[0].start()] + svg + text[mine[0].end():], encoding='utf-8')
    print('the Bridge updated: the figure of the Reference Points, en and sr')
