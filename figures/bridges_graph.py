"""The Bridge (lesson `bridges_map`): how the chapters of the mathematical spine and the chapters of physics are linked.
Left: the chapters of Part One; right: the chapters of Part Two. The width of a line is the number of links between the
lessons of the two chapters, in either direction, counted in work/en/*.md. Chapters, lessons and the reading order are
read from assets/site.js (tools/registry.py), so the figure follows the registry.
Usage: python3 figures/bridges_graph.py <out_dir>     writes bridges_graph_en.svg and bridges_graph_sr.svg
       python3 figures/bridges_graph.py --update      also puts the figure and the table of the same counts into
                                                         work/en/bridges_map.md and work/sr/bridges_map.md"""
import collections, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
from registry import load   # noqa: E402
UPDATE = '--update' in sys.argv
args = [a for a in sys.argv[1:] if not a.startswith('--')]
OUT = pathlib.Path(args[0]) if args else (ROOT / 'work' if UPDATE else pathlib.Path.cwd())
reg = load()
SPINE = [c for c in reg.chapters if c.tier == 'spine']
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
assert all(c.id in SHORT for c in SPINE + APPS), 'a chapter without a short label'
COLOUR = dict(zip((c.id for c in APPS), ('#38bdf8', '#e2e8f0', '#f472b6', '#a855f7', '#fbbf24')))
assert len(COLOUR) == len(APPS), 'more chapters of physics than colours'
both = collections.Counter()      # (spine chapter, chapter of physics) -> links in either direction
for lesson in reg.lessons:
    md = ROOT / 'work' / 'en' / f'{lesson.stem}.md'
    src = reg.by_id[lesson.chapter]
    for stem in re.findall(r'\]\(([a-z0-9_]+)\.html', md.read_text(encoding='utf-8')):
        if stem not in reg.by_stem:      # the course plan
            continue
        dst = reg.chapter_of(stem)
        if src.tier == 'applications' and dst.tier == 'spine':
            both[(dst.id, src.id)] += 1
        elif src.tier == 'spine' and dst.tier == 'applications':
            both[(src.id, dst.id)] += 1
F = "font-family=\"'Inter', sans-serif\""
LX, RX = 214, 336
STEP = min(32.0, (276 - 76) / max(len(SPINE) - 1, 1))     # the chapters of the spine stay inside the frame
spine_y = {c.id: round(76 + STEP * i, 1) for i, c in enumerate(SPINE)}
mid = (76 + 76 + STEP * (len(SPINE) - 1)) / 2
apps_y = {c.id: mid + 56 * (i - (len(APPS) - 1) / 2) for i, c in enumerate(APPS)}
TOP = max(both.values())
TITLE = {'en': 'HOW THE TWO PARTS ARE LINKED', 'sr': 'КАКО СУ ДВА ДЕЛА ПОВЕЗАНА'}
HEAD = {'en': ('the mathematical spine', 'physical applications'), 'sr': ('математичка кичма', 'физичке примене')}
NOTE = {'en': 'line width = number of links between the lessons of two chapters',
        'sr': 'дебљина линије = број линкова између лекција двеју глава'}
for k, lang in enumerate(('en', 'sr')):
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{TITLE[lang]}</text>')
    s.append(f'  <text x="{LX - 14}" y="52" fill="#94a3b8" {F} font-size="10" text-anchor="end">{HEAD[lang][0]}</text>')
    s.append(f'  <text x="{RX + 14}" y="52" fill="#94a3b8" {F} font-size="10">{HEAD[lang][1]}</text>')
    for (sp, ap), n in sorted(both.items()):
        if n:
            s.append(f'  <line x1="{LX}" y1="{spine_y[sp]}" x2="{RX}" y2="{apps_y[ap]:.0f}" stroke="{COLOUR[ap]}" stroke-width="{0.8 + 6.2 * n / TOP:.1f}" opacity="0.6"/>')
    for c in SPINE:
        y = spine_y[c.id]
        s.append(f'  <circle cx="{LX}" cy="{y}" r="6" fill="#e2e8f0"/>')
        s.append(f'  <text x="{LX - 14}" y="{y + 4:.1f}" fill="#e2e8f0" {F} font-size="11.5" text-anchor="end">{SHORT[c.id][k].replace("&", "&amp;")}</text>')
    for c in APPS:
        y = apps_y[c.id]
        s.append(f'  <circle cx="{RX}" cy="{y:.0f}" r="8" fill="{COLOUR[c.id]}"/>')
        s.append(f'  <text x="{RX + 14}" y="{y + 4:.0f}" fill="{COLOUR[c.id]}" {F} font-size="11.5" font-weight="bold">{SHORT[c.id][k].replace("&", "&amp;")}</text>')
    s.append(f'  <text x="24" y="302" fill="#94a3b8" {F} font-size="10">{NOTE[lang]}</text>')
    s.append('</svg>')
    (OUT / f'bridges_graph_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
for sp in SPINE:
    print(f'{sp.id:<18}' + ''.join(f'{both[(sp.id, a.id)]:>5}' for a in APPS))
if UPDATE:
    CORNER = {'en': 'Chapter of the spine', 'sr': 'Глава кичме'}
    for k, lang in enumerate(('en', 'sr')):
        page = ROOT / 'work' / lang / 'bridges_map.md'
        text = page.read_text(encoding='utf-8')
        svg = (OUT / f'bridges_graph_{lang}.svg').read_text(encoding='utf-8').strip()
        # the page has more than one figure: this one is recognized by its title
        mine = [m for m in re.finditer(r'<svg .*?</svg>', text, re.S) if f'>{TITLE[lang]}</text>' in m.group(0)]
        assert len(mine) == 1, f'{lang}: expected one figure titled "{TITLE[lang]}" on the Bridge'
        text = text[:mine[0].start()] + svg + text[mine[0].end():]
        rows = ['| ' + ' | '.join([CORNER[lang]] + [f'[{SHORT[a.id][k]}](index.html#ch-{a.id})' for a in APPS]) + ' |',
                '| :--- |' + ' :---: |' * len(APPS)]
        rows += [f'| [{getattr(s, lang)}](index.html#ch-{s.id}) | ' + ' | '.join(str(both[(s.id, a.id)]) for a in APPS) + ' |' for s in SPINE]
        lines = text.split('\n')
        first = next(i for i, line in enumerate(lines) if line.startswith(f'| {CORNER[lang]} |'))
        last = first
        while last + 1 < len(lines) and lines[last + 1].startswith('|'):
            last += 1
        page.write_text('\n'.join(lines[:first] + rows + lines[last + 1:]), encoding='utf-8')
    print('the Bridge updated: figure and table of links, en and sr')
