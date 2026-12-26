"""Part V hub figure: a graph of how the bridge pages link to Parts I–IV, counted from the links in their Markdown.
Usage: python3 figures/43_bridges_graph.py <out_dir>    (reads work/en/*.md and assets/site.js)"""
import pathlib, re, sys
ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else pathlib.Path.cwd()
registry = (ROOT / 'assets' / 'site.js').read_text(encoding='utf-8')
PART_OF = {m.group(1): m.group(2) for m in re.finditer(r"file: '(\d\d)_[a-z0-9_]+\.html', part: '([IV]+)'", registry)}
BRIDGES = [('38_dg_covariant_riemann', 'Riemann tensor', 'Риманов тензор'), ('50_rotating_frames_torsion_crystals', 'Rotation & crystal torsion', 'Ротација и торзија кристала'),
           ('39_residues_contours', 'Residues', 'Резидууми'),
           ('40_riemann_zeta', 'Zeta function', 'Зета функција'), ('41_projective_geometry', 'Projective geometry', 'Пројективна геометрија'),
           ('42_quaternions_octonions', 'Quaternions & octonions', 'Кватерниони и октониони'), ('44_mapping_sphere_s2', 'Mapping the sphere', 'Мапирање сфере'),
           ('45_energy_landscapes_morse', 'Energy landscapes', 'Енергетски пејзажи'), ('46_discrete_geometry', 'Discrete geometry', 'Дискретна геометрија'),
           ('47_information_geometry', 'Information geometry', 'Информациона геометрија'), ('48_dna_ribbons_linking', 'DNA & linking', 'ДНК и уланчавање'),
           ('49_lean_concept_map', 'Lean: map of concepts', 'Lean: мапа појмова'),
           ('57_reflections_spin_quantum_jumps', 'Mirrors, spin & jumps', 'Огледала, спин и скокови'),
           ('58_local_curvature_quantum_gravity', 'ε-ball: quantum & gravity', 'ε-лопта: кванти и гравитација'),
           ('59_mirrors_transport_lie_riemann', 'Count the mirrors', 'Пребројте огледала'),
           ('60_torsion_defects_strong_sources', 'Torsion & strong sources', 'Торзија и јаки извори'),
           ('61_hyperbolic_reflections_born_oppenheimer', 'Hyperbolic mirrors', 'Хиперболичка огледала'),
           ('62_quantum_first_mirrors_fields_gravity', 'Quantum-first geometry', 'Квантно заснована геометрија'),
           ('63_force_fields_curvature_relativity', 'Forces as curvature', 'Силе као кривина')]
PARTS = [('I', 'I · Geometry & physics', 'I · Геометрија и физика', '#38bdf8'), ('II', 'II · AI', 'II · Вештачка интелигенција', '#f472b6'),
         ('III', 'III · Quantum mechanics', 'III · Квантна механика', '#a855f7'), ('IV', 'IV · Curves & surfaces', 'IV · Криве и површи', '#fbbf24')]
counts = {}
for stem, *_ in BRIDGES:
    md = (ROOT / 'work' / 'en' / f'{stem}.md')
    links = re.findall(r'\]\((\d\d)_[a-z0-9_]+\.html', md.read_text(encoding='utf-8')) if md.exists() else []
    for num in links:
        part = PART_OF.get(num)
        if part in ('I', 'II', 'III', 'IV'):
            counts[(stem, part)] = counts.get((stem, part), 0) + 1
F = "font-family=\"'Inter', sans-serif\""
PX, BX = 196, 322
part_y = {p[0]: y for p, y in zip(PARTS, (82, 142, 202, 262))}
STEP = min(23.0, 232.0 / (len(BRIDGES) - 1))   # fit every bridge between y = 50 and y = 282
bridge_y = {b[0]: 50 + i * STEP for i, b in enumerate(BRIDGES)}
TITLE = {'en': 'HOW THE BRIDGES CONNECT THE PARTS', 'sr': 'КАКО МОСТОВИ ПОВЕЗУЈУ ДЕЛОВЕ'}
NOTE = {'en': 'line width = number of links', 'sr': 'дебљина линије = број линкова'}
for k, lang in enumerate(('en', 'sr')):
    s = ['<svg viewBox="0 0 540 320" width="480" height="285" xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">']
    s.append(f'  <text x="24" y="30" fill="#94a3b8" {F} font-size="12" font-weight="bold">{TITLE[lang]}</text>')
    for (stem, part), n in sorted(counts.items()):
        colour = next(c for p, *_, c in PARTS if p == part)
        w = min(1.0 + 0.6 * n, 7.0)
        s.append(f'  <line x1="{PX}" y1="{part_y[part]}" x2="{BX}" y2="{bridge_y[stem]}" stroke="{colour}" stroke-width="{w:.1f}" opacity="0.55"/>')
    for p, en, sr, colour in PARTS:
        y = part_y[p]
        s.append(f'  <circle cx="{PX}" cy="{y}" r="9" fill="{colour}"/>')
        s.append(f'  <text x="{PX - 16}" y="{y + 4}" fill="{colour}" {F} font-size="11.5" font-weight="bold" text-anchor="end">{(en if lang == "en" else sr).replace("&", "&amp;")}</text>')
    for stem, en, sr in BRIDGES:
        y = bridge_y[stem]
        s.append(f'  <circle cx="{BX}" cy="{y}" r="5" fill="#e2e8f0"/>')
        s.append(f'  <text x="{BX + 12}" y="{y + 4}" fill="#e2e8f0" {F} font-size="11">{stem[:2]} · {(en if lang == "en" else sr).replace("&", "&amp;")}</text>')
    s.append(f'  <text x="24" y="300" fill="#64748b" {F} font-size="10">{NOTE[lang]}</text>')
    s.append('</svg>')
    (OUT / f'fig43_{lang}.svg').write_text('\n'.join(s), encoding='utf-8')
print({f'{a[:2]}-{b}': n for (a, b), n in sorted(counts.items())})
