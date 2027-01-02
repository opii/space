"""The map of the introductory course (lesson `intro_map`): where each of its lessons leads.
Left: the lessons of Part Zero in reading order, grouped by chapter; right: the numbered chapters of the book. The
width of a line is the number of links between the lesson and the lessons of that chapter, in either direction, counted
in work/en/*.md. Lessons, chapters, numbers and the reading order are read from assets/site.js (tools/registry.py).
Usage: python3 figures/intro_graph.py <out_dir>     writes intro_graph_en.svg and intro_graph_sr.svg
       python3 figures/intro_graph.py --update      also puts the figure into work/en|sr/intro_map.md and fills the last
                                                       column of its tables of lessons: the lessons that the section
                                                       "Where the Book Uses This" of each lesson names"""
import collections, pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / 'tools'))
from registry import load   # noqa: E402
UPDATE = '--update' in sys.argv
args = [a for a in sys.argv[1:] if not a.startswith('--')]
OUT = pathlib.Path(args[0]) if args else (ROOT / 'work' if UPDATE else pathlib.Path.cwd())
HUB = 'intro_map'
reg = load()
INTRO = [c for c in reg.chapters if c.tier == 'intro']
BOOK = [c for c in reg.chapters if c.n]
LESSONS = [l for l in reg.lessons if reg.by_id[l.chapter].tier == 'intro' and l.stem != HUB]
# short names for the figure: chapters of Part Zero, its lessons, the chapters of the book
PART = {'algebra': ('Algebra', 'Алгебра'), 'analysis-one': ('Analysis 1', 'Анализа 1'), 'analysis-two': ('Analysis 2', 'Анализа 2'),
        'complex-analysis': ('Complex analysis', 'Комплексна')}
NAME = {'groups_rings_fields': ('groups, rings, fields', 'групе, прстени, поља'),
        'vectors_lines_planes': ('vectors, lines, planes', 'вектори, праве, равни'),
        'matrices_linear_maps_determinant': ('matrices, determinant', 'матрице, детерминанта'),
        'affine_maps_mirrors_shears': ('affine maps, shears', 'афина пресликавања'),
        'eigenvalues_quadratic_forms_conics': ('eigenvalues, conics', 'сопствене вредности'),
        'real_numbers_limits_continuity': ('limits, continuity', 'лимеси, непрекидност'),
        'derivative_taylor_kinematics': ('derivative, kinematics', 'извод, кинематика'),
        'integral_rules_techniques': ('integral', 'интеграл'),
        'series_uniform_convergence': ('series', 'редови'),
        'integral_shortcuts_gauss_gamma_beta': ('Gauss, Gamma, Beta', 'Гаус, Гама, Бета'),
        'metric_spaces_compactness': ('metric spaces', 'метрички простори'),
        'differential_chain_rule_jacobian': ('differential, Jacobian', 'диференцијал'),
        'implicit_function_lagrange_multipliers': ('implicit functions', 'имплицитне функције'),
        'multiple_integrals_change_of_variables': ('multiple integrals', 'вишеструки интеграли'),
        'line_surface_integrals_green_stokes': ('line, surface integrals', 'Грин, Стокс'),
        'complex_numbers_holomorphic_functions': ('holomorphic functions', 'холоморфне функције'),
        'cauchy_theorem_formula_series': ("Cauchy's theorem", 'Кошијева теорема'),
        'residues_contours': ('residues', 'резидууми'),
        'conformal_maps_riemann_dirichlet': ('conformal maps', 'конформна пресликавања')}
SHORT = {'foundations': ('Foundations', 'Заснивање'), 'curves-surfaces': ('Curves & surfaces', 'Криве и површи'),
         'topology': ('Topology & dimension', 'Топологија и димензија'), 'connections': ('Connections & curvature', 'Конексије и кривина'),
         'models': ('Model geometries', 'Моделске геометрије'), 'projective-spinor': ('Projective & spinor', 'Пројективна и спинорска'),
         'linear-systems': ('Linear systems', 'Линеарни системи'), 'fourier': ('Fourier analysis', 'Фуријеова анализа'),
         'logarithm-primes': ('Logarithm & zeta', 'Логаритам и зета'),
         'toolkit': ('Variational toolkit', 'Варијациони апарат'), 'mechanics': ('Classical mechanics', 'Класична механика'),
         'ships-wings': ('Ships and wings', 'Брод и крило'),
         'relativity': ('Relativity', 'Релативност'), 'quantum': ('Quantum mechanics', 'Квантна механика'),
         'fields': ('Fields & gravity', 'Поља и гравитација')}
assert all(l.stem in NAME for l in LESSONS) and all(c.id in SHORT for c in BOOK) and all(c.id in PART for c in INTRO), 'a label is missing'
COLOUR = dict(zip(PART, ('#38bdf8', '#fbbf24', '#f472b6', '#a855f7')))


def text_of(stem, lang='en'):
    return (ROOT / 'work' / lang / f'{stem}.md').read_text(encoding='utf-8')


def linked(text):
    """The lessons a text links to, one entry for each link."""
    text = re.sub(r'^```.*?^```$', '', text, flags=re.S | re.M)
    return [s for s in re.findall(r'\]\(([a-z0-9_]+)\.html', text) if s in reg.by_stem]


mine = {l.stem for l in LESSONS}
count = collections.Counter()      # (lesson of Part Zero, chapter of the book) -> links in either direction
for lesson in reg.lessons:
    if lesson.stem == HUB:
        continue
    for stem in linked(text_of(lesson.stem)):
        a, b = (lesson.stem, stem) if lesson.stem in mine else (stem, lesson.stem)
        if a in mine and b not in mine and reg.chapter_of(b).n:
            count[(a, reg.chapter_of(b).id)] += 1
F = "font-family=\"'Inter', sans-serif\""
LX, RX, TOPY, BOTY = 226, 356, 72, 288
n = len(LESSONS)
step = min(30.0, (BOTY - TOPY) / max(n - 1, 1))
y0 = (TOPY + BOTY) / 2 - step * (n - 1) / 2
left = {l.stem: y0 + step * i for i, l in enumerate(LESSONS)}
rstep = (BOTY - TOPY) / (len(BOOK) - 1)
right = {c.id: TOPY + rstep * i for i, c in enumerate(BOOK)}
TOP = max(count.values(), default=1)
TITLE = {'en': 'WHERE EACH LESSON OF PART ZERO LEADS', 'sr': 'КУДА ВОДИ СВАКА ЛЕКЦИЈА НУЛТОГ ДЕЛА'}
HEAD = {'en': ('the introductory course', 'the chapters of the book'), 'sr': ('уводни курс', 'главе књиге')}
NOTE = {'en': 'line width = number of links between the lesson and the chapter',
        'sr': 'дебљина линије = број линкова између лекције и главе'}
esc = lambda t: t.replace('&', '&amp;')
fs = 11 if step >= 18 else 9.4
for k, lang in enumerate(('en', 'sr')):
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{TITLE[lang]}</text>')
    s.append(f'  <text x="{LX - 12}" y="52" fill="#94a3b8" {F} font-size="10" text-anchor="end">{HEAD[lang][0]}</text>')
    s.append(f'  <text x="{RX + 14}" y="52" fill="#94a3b8" {F} font-size="10">{HEAD[lang][1]}</text>')
    for (a, b), w in sorted(count.items(), key=lambda x: x[1]):
        s.append(f'  <line x1="{LX}" y1="{left[a]:.1f}" x2="{RX}" y2="{right[b]:.1f}" stroke="{COLOUR[reg.by_stem[a].chapter]}" stroke-width="{0.6 + 3.4 * w / TOP:.1f}" opacity="0.6"/>')
    for l in LESSONS:
        y = left[l.stem]
        s.append(f'  <circle cx="{LX}" cy="{y:.1f}" r="4.5" fill="{COLOUR[l.chapter]}"/>')
        s.append(f'  <text x="{LX - 12}" y="{y + 3.6:.1f}" fill="#e2e8f0" {F} font-size="{fs}" text-anchor="end">{esc(NAME[l.stem][k])}'
                 f'<tspan fill="{COLOUR[l.chapter]}" font-weight="bold" dx="7">{reg.lesson_no(l.stem, lang)}</tspan></text>')
    for c in BOOK:
        y = right[c.id]
        s.append(f'  <circle cx="{RX}" cy="{y:.1f}" r="5" fill="#e2e8f0"/>')
        s.append(f'  <text x="{RX + 14}" y="{y + 3.8:.1f}" fill="#94a3b8" {F} font-size="10.5" font-weight="bold">{c.n}</text>')
        s.append(f'  <text x="{RX + 32}" y="{y + 3.8:.1f}" fill="#e2e8f0" {F} font-size="10.5">{esc(SHORT[c.id][k])}</text>')
    s.append(f'  <text x="24" y="310" fill="#94a3b8" {F} font-size="9.5">{NOTE[lang]}</text>')
    s.append('</svg>')
    (OUT / f'intro_graph_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
for l in LESSONS:
    print(f'{reg.lesson_no(l.stem):<7}{l.stem:<44}' + ''.join(f'{count[(l.stem, c.id)]:>4}' for c in BOOK))

# the lessons that continue a lesson of Part Zero: those its section "Where the Book Uses This" names, in reading order
order = {l.stem: i for i, l in enumerate(reg.lessons)}
uses = {}
for l in LESSONS:
    m = re.search(r'^## \S+ \d+\. Where the Book Uses This\n(.*?)(?=^## )', text_of(l.stem), re.S | re.M)
    assert m, f'{l.stem}: no section "Where the Book Uses This"'
    uses[l.stem] = sorted({s for s in linked(m.group(1)) if reg.tier_of(s) != 'intro'}, key=order.get)
if UPDATE:
    for lang in ('en', 'sr'):
        page = ROOT / 'work' / lang / f'{HUB}.md'
        text = page.read_text(encoding='utf-8')
        svg = (OUT / f'intro_graph_{lang}.svg').read_text(encoding='utf-8').strip()
        fig = [m for m in re.finditer(r'<svg .*?</svg>', text, re.S) if f'>{TITLE[lang]}</text>' in m.group(0)]
        assert len(fig) == 1, f'{lang}: expected one figure titled "{TITLE[lang]}" on the map'
        text = text[:fig[0].start()] + svg + text[fig[0].end():]
        lines, seen = text.split('\n'), []
        for i, line in enumerate(lines):
            m = re.match(r'(\| \[§\]\(([a-z0-9_]+)\.html\) \[[^\]]+\]\(\2\.html\) \| .* \| )[^|]*\|$', line)
            if m:
                seen.append(m.group(2))
                lines[i] = m.group(1) + ' · '.join(f'[§]({s}.html)' for s in uses[m.group(2)]) + ' |'
        assert seen == [l.stem for l in LESSONS], f'{lang}: the tables of the map list {seen}'
        page.write_text('\n'.join(lines), encoding='utf-8')
    print('the map of the introductory course updated: figure and tables, en and sr')
