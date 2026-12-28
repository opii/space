#!/usr/bin/env python3
"""One-time migration (2026-12-28): the chronological page numbers leave the site.

Before: a lesson was the file NN_slug.html and was cited as "page NN"; a Reference Point had the number NN.k, the
anchor #rp-NN-k and the Lean theorem RP_NN_k.
After:  a lesson is slug.html and is cited as [lesson](slug.html) or [§](slug.html), the number being computed by
the renderer from the reading order; a Reference Point has a key (two-mirrors), the anchor #rp-two-mirrors and the
Lean theorem RP_two_mirrors, and is cited as [RP](slug.html#rp-two-mirrors).

    python3 tools/migrate_slugs.py          rename the files and rewrite work/en, work/sr, assets/site.js, tools/,
                                            figures/ and lean/; writes tools/slug_map.json and prints the counts

The script was run once, on the tree of commit f85275e, and is kept as the record of what was done mechanically
(the renderer, the tools and the sentences that describe the numbering were then changed by hand). Running it on the
migrated tree does nothing: it stops when no NN_*.html page is left.
"""
import collections
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
WORK = ROOT / 'work'

# Reference Points: old number -> key (fixed for ever)
RP_KEYS = collections.OrderedDict([
    ('53.1', 'mirror-observable'), ('53.2', 'two-mirrors'), ('55.1', 'triangle-defect'),
    ('64.1', 'epicycle-curvature'), ('64.2', 'three-epispheres'), ('02.1', 'four-maps'),
    ('02.2', 'determinant-one-motion'), ('35.1', 'conformal-curvature'), ('06.1', 'gauss-bonnet-disc'),
    ('06.2', 'gauss-bonnet-closed'), ('10.1', 'euler-gluing'), ('05.1', 'holder-dimension'),
    ('44.1', 'hilbert-curve'), ('65.1', 'stokes'), ('59.1', 'holonomy-curvature'), ('50.1', 'torsion-loop'),
    ('66.1', 'small-loop'), ('56.1', 'jacobi-models'), ('56.2', 'gauss-equation-sign'), ('08.1', 'ricci-einstein'),
    ('67.1', 'longest-path'), ('68.1', 'spectral-theorem'), ('69.1', 'exponential-solution'),
    ('72.1', 'lyapunov-fence'), ('70.1', 'winding-integral'), ('30.1', 'moving-projection'),
    ('30.3', 'euler-lagrange'), ('30.4', 'liouville-symplectic'), ('30.2', 'noether-momentum')])

# figure scripts whose bare name would be meaningless or would collide
FIG_NAMES = {'02_models': 'poincare_models', '44_make_figs': 'sphere_s2_figs', '44_make_grid': 'sphere_s2_grid',
             '45_make_fig': 'energy_landscapes_fig', '47_make_fig': 'information_geometry_fig',
             '48_make_fig': 'dna_ribbons_fig', '50_make_figs': 'rotating_frames_figs', '51_56_ehg_figs': 'ehg_figs'}

SR_CASE = {'страница': 'лекција', 'странице': 'лекције', 'страници': 'лекцији', 'страницу': 'лекцију',
           'страницом': 'лекцијом', 'страницама': 'лекцијама', 'страна': 'лекција', 'стране': 'лекције',
           'страни': 'лекцији', 'страну': 'лекцију'}
count = collections.Counter()
notes = []


def cap(word, like):
    return word[0].upper() + word[1:] if like[0].isupper() else word


def git_mv(a, b):
    subprocess.run(['git', 'mv', str(a), str(b)], cwd=ROOT, check=True)


def main():
    pages = sorted(p.stem for p in ROOT.glob('[0-9][0-9]_*.html'))
    if not pages:
        sys.exit('no NN_*.html page is left: the migration has been done')
    slug = {s: s[3:] for s in pages}                      # old stem -> new stem
    by_num = {s[:2]: s[3:] for s in pages}                # old number -> new stem
    assert len(set(slug.values())) == len(slug) and 'index' not in slug.values(), 'slugs collide'
    figs = {p.stem: FIG_NAMES.get(p.stem, p.stem[3:]) for p in sorted((ROOT / 'figures').glob('[0-9][0-9]_*.py'))}
    assert len(set(figs.values())) == len(figs), 'figure scripts collide'
    rp_home = {}                                          # old number -> new stem of the home lesson
    for s in pages:
        for m in re.finditer(r'^> ⚓ \*\*Reference Point (\d\d\.\d+) · ', (WORK / 'en' / f'{s}.md').read_text(encoding='utf-8'), re.M):
            rp_home[m.group(1)] = slug[s]
    assert set(rp_home) == set(RP_KEYS), sorted(set(rp_home) ^ set(RP_KEYS))
    (ROOT / 'tools' / 'slug_map.json').write_text(json.dumps({
        'pages': {f'{a}.html': f'{b}.html' for a, b in slug.items()},
        'figure_scripts': dict({f'figures/{a}.py': f'figures/{b}.py' for a, b in figs.items()},
                               **{'figures/data/49_concept_edges.txt': 'figures/data/concept_edges.txt'}),
        'reference_points': {old: {'key': key, 'anchor': f'{rp_home[old]}.html#rp-{key}',
                                   'lean': 'RP_' + key.replace('-', '_')} for old, key in RP_KEYS.items()},
    }, indent=1, ensure_ascii=False) + '\n', encoding='utf-8')

    # ---- 1. file names
    for a, b in slug.items():
        git_mv(f'{a}.html', f'{b}.html')
        for lang in ('en', 'sr'):
            (WORK / lang / f'{a}.md').rename(WORK / lang / f'{b}.md')
    for a, b in figs.items():
        git_mv(f'figures/{a}.py', f'figures/{b}.py')
    git_mv('figures/data/49_concept_edges.txt', 'figures/data/concept_edges.txt')
    count['pages renamed'] = len(slug)
    count['figure scripts renamed'] = len(figs)

    # ---- 2. Markdown
    def rp_key(num):
        return RP_KEYS[num]

    def lean_name(m):
        key = f'{m.group(1)}.{m.group(2)}'
        if key not in RP_KEYS:
            return m.group(0)
        count['Lean names RP_NN_k'] += 1
        return 'RP_' + RP_KEYS[key].replace('-', '_')

    link_re = re.compile(r'\[([^\]\[]*)\]\((\d\d)_([a-z0-9_]+)\.html(#[^)]*)?\)')

    def link(m, lang, where):
        text, num, name, frag = m.group(1), m.group(2), m.group(3), m.group(4) or ''
        assert f'{num}_{name}' in slug, (where, m.group(0))
        f = re.match(r'^#rp-(\d\d)-(\d+)$', frag)
        if f:
            key = f'{f.group(1)}.{f.group(2)}'
            frag = f'#rp-{rp_key(key)}'
            t = re.match(r'^(RP|[Оо]слон(?:ац|ца|цу|цем)) (\d\d\.\d+)( · .+)?$', text)
            bare = re.match(r'^(\d\d\.\d+)( · .+)$', text)
            if t and t.group(2) == key:
                text = t.group(1) + (t.group(3) or '')
                count[f'{lang}: linked RP citations'] += 1
            elif bare and bare.group(1) == key:           # rows of the generated tables
                text = ('RP' if lang == 'en' else 'Ослонац') + bare.group(2)
                count[f'{lang}: RP rows of generated tables'] += 1
            else:
                notes.append(f'{where}: link to a Reference Point with the text "{text}"')
        else:
            t = re.match(r'^([Pp]age|[Сс]траниц(?:а|е|и|у|ом)|[Сс]тран(?:а|е|и|у)) (\d\d)$', text)
            if t and t.group(2) == num:
                text = 'lesson' if t.group(1) == 'page' else 'Lesson' if t.group(1) == 'Page' \
                    else cap(SR_CASE[t.group(1).lower()], t.group(1))
                count[f'{lang}: [page NN] -> [lesson]'] += 1
            elif text == num:
                text = '§'
                count[f'{lang}: [NN] -> [§]'] += 1
            elif re.search(r'\d\d', text) and re.search(r'[Pp]ages?\b|[Сс]тран', text):
                notes.append(f'{where}: by hand: [{text}]')
            count[f'{lang}: other links, file name only'] += 0 if text in ('§',) or t else 1
        return f'[{text}]({name}.html{frag})'

    keep_re = re.compile(r'(\[[^\]\[]*\]\([^)]*\)|`[^`]*`|\$\$[^$]*\$\$|\$[^$]*\$)')

    def lesson_link(word, num):
        return f'[{word}]({by_num[num]}.html)'

    def plain(seg, lang, where):
        """Citations without a link, in a piece of running text."""
        def many(m, word):
            nums = re.findall(r'\d\d', m.group(2))
            if not all(n in by_num for n in nums):
                notes.append(f'{where}: by hand: "{m.group(0)}"')
                return m.group(0)
            out, pos = '', 0
            for n in re.finditer(r'\d\d', m.group(2)):
                out += m.group(2)[pos:n.start()] + f'[§]({by_num[n.group(0)]}.html)'
                pos = n.end()
            count[f'{lang}: unlinked list of pages'] += 1
            return f'{word} {out}{m.group(2)[pos:]}'

        def one(m, word):
            if m.group(2) not in by_num:
                notes.append(f'{where}: by hand: "{m.group(0)}"')
                return m.group(0)
            count[f'{lang}: unlinked page NN'] += 1
            return lesson_link(word, m.group(2))

        def rp(m):
            if m.group(2) not in RP_KEYS:
                return m.group(0)
            count[f'{lang}: unlinked RP NN.k'] += 1
            return f'[{m.group(1)}]({rp_home[m.group(2)]}.html#rp-{RP_KEYS[m.group(2)]})'

        def rps(m):
            out, pos = '', 0
            for n in re.finditer(r'\d\d\.\d', m.group(2)):
                if n.group(0) not in RP_KEYS:
                    return m.group(0)
                out += m.group(2)[pos:n.start()] + f'[§]({rp_home[n.group(0)]}.html#rp-{RP_KEYS[n.group(0)]})'
                pos = n.end()
            count[f'{lang}: unlinked list of RPs'] += 1
            return f'{m.group(1)} {out}{m.group(2)[pos:]}'

        if lang == 'en':
            seg = re.sub(r'\b([Pp]ages) (\d\d(?:(?:, and |, | and )\d\d)+)\b',
                         lambda m: many(m, 'lessons' if m.group(1) == 'pages' else 'Lessons'), seg)
            seg = re.sub(r'\b([Pp]age) (\d\d)\b(?![.–-]\d)',
                         lambda m: one(m, 'lesson' if m.group(1) == 'page' else 'Lesson'), seg)
            seg = re.sub(r'\b(Reference Points|RPs) (\d\d\.\d(?:(?:, and |, | and )\d\d\.\d)+)(?!\d)', rps, seg)
            seg = re.sub(r'\b(RP|Reference Point) (\d\d\.\d)(?!\d)', rp, seg)
        else:
            seg = re.sub(r'\b([Сс]траниц(?:е|а|ама)) (\d\d(?:(?:, | и )\d\d)+)\b',
                         lambda m: many(m, cap(SR_CASE[m.group(1).lower()], m.group(1))), seg)
            seg = re.sub(r'\b([Сс]траниц(?:а|е|и|у|ом)) (\d\d)\b(?![.–-]\d)',
                         lambda m: one(m, cap(SR_CASE[m.group(1).lower()], m.group(1))), seg)
            seg = re.sub(r'\b([Оо]слон(?:ци|це|аца|цима)) (\d\d\.\d(?:(?:, | и )\d\d\.\d)+)(?!\d)', rps, seg)
            seg = re.sub(r'\b([Оо]слон(?:ац|ца|цу|цем)) (\d\d\.\d)(?!\d)', rp, seg)
        return seg

    def before_list(line, lang):
        """The word "pages" in front of a list of [§] links."""
        if lang == 'en':
            def f(m):
                count['en: the word before a list of [§]'] += 1
                w = m.group(1)
                new = {'page': 'lesson', 'pages': 'lessons'}[w.lower()]
                return cap(new, w) + ' '
            return re.sub(r'\b([Pp]ages?) (?=\[§\]\()', f, line)

        def g(m):
            count['sr: the word before a list of [§]'] += 1
            return cap(SR_CASE[m.group(1).lower()], m.group(1)) + ' '
        return re.sub(r'\b([Сс]траниц(?:ама|ом|а|е|и|у)) (?=\[§\]\()', g, line)

    for lang in ('en', 'sr'):
        for md in sorted((WORK / lang).glob('*.md')):
            lines = md.read_text(encoding='utf-8').split('\n')
            code = svg = False
            for i, line in enumerate(lines):
                where = f'{lang}/{md.name}:{i + 1}'
                if line.startswith('```'):
                    code = not code
                    continue
                if '<svg' in line:
                    svg = True
                if code or svg:
                    if '</svg>' in line:
                        svg = False
                    new = re.sub(r'RP_(\d\d)_(\d+)', lean_name, line)
                    if re.search(r'\b[Pp]ages? \d\d\b|страниц\w* \d\d\b|\b\d\d_[a-z0-9_]+\.html|RP \d\d\.\d|слон\w+ \d\d\.\d', new):
                        notes.append(f'{where}: inside a code block or a figure: {new.strip()[:110]}')
                    lines[i] = new
                    continue
                head = re.match(r'^(> ⚓ \*\*(?:Reference Point|Ослонац)) (\d\d\.\d+) · ', line)
                prefix = ''
                if head:
                    prefix = f'{head.group(1)} {{{RP_KEYS[head.group(2)]}}} · '
                    line = line[head.end():]
                    count[f'{lang}: heads of Reference Points'] += 1
                line = link_re.sub(lambda m: link(m, lang, where), line)
                line = re.sub(r'RP_(\d\d)_(\d+)', lean_name, line)
                parts = keep_re.split(line)
                line = ''.join(p if k % 2 else plain(p, lang, where) for k, p in enumerate(parts))
                line = before_list(line, lang)
                lines[i] = prefix + line
            md.write_text('\n'.join(lines), encoding='utf-8')

    # ---- 3. the registry: file names and the field rps
    rps_of = collections.OrderedDict()
    for old, key in RP_KEYS.items():
        rps_of.setdefault(rp_home[old], [])
    for s in pages:                                        # page order of the Reference Points
        for m in re.finditer(r'^> ⚓ \*\*Reference Point \{([a-z-]+)\} · ', (WORK / 'en' / f'{slug[s]}.md').read_text(encoding='utf-8'), re.M):
            rps_of[slug[s]].append(m.group(1))
    js = ROOT / 'assets' / 'site.js'
    text = js.read_text(encoding='utf-8')

    def entry(m):
        new = slug[f'{m.group(1)}_{m.group(2)}']
        extra = ''
        if new in rps_of:
            extra = ' rps: [' + ', '.join(f"'{k}'" for k in rps_of[new]) + '],'
        return f"{{ file: '{new}.html', chapter: '{m.group(3)}',{extra}"
    text, n = re.subn(r"\{ file: '(\d\d)_([a-z0-9_]+)\.html', chapter: '([a-z-]+)',", entry, text)
    assert n == len(slug)
    js.write_text(text, encoding='utf-8')

    # ---- 4. tools, figures, lean: file names; comments "page NN"; names of the Reference Points
    def names(text):
        text = re.sub(r'\b(\d\d_[a-z0-9_]+)\.(html|md)\b',
                      lambda m: f'{slug[m.group(1)]}.{m.group(2)}' if m.group(1) in slug else m.group(0), text)
        text = re.sub(r'\b(\d\d_[a-z0-9_]+)\.py\b',
                      lambda m: f'{figs[m.group(1)]}.py' if m.group(1) in figs else m.group(0), text)
        return text.replace('49_concept_edges.txt', 'concept_edges.txt')

    def comment_pages(text, tag):
        def many(m):
            nums = re.findall(r'\d\d', m.group(2))
            if not all(n in by_num for n in nums):
                return m.group(0)
            count[f'{tag}: "pages NN and NN" in comments'] += 1
            return cap('lessons', m.group(1)) + ' ' + re.sub(r'\d\d', lambda n: f'`{by_num[n.group(0)]}`', m.group(2))

        def one(m):
            if m.group(2) not in by_num:
                return m.group(0)
            count[f'{tag}: "page NN" in comments'] += 1
            return cap('lesson', m.group(1)) + f' `{by_num[m.group(2)]}`'
        text = re.sub(r'\b([Pp]ages) (\d\d(?:(?:, and |, | and |–)\d\d)+)\b', many, text)
        return re.sub(r'\b([Pp]age) (\d\d)\b(?![.]\d)', one, text)

    def lean_rp(text):
        text = re.sub(r'RP_(\d\d)_(\d+)', lean_name, text)

        def f(m):
            if m.group(2) not in RP_KEYS:
                return m.group(0)
            count['lean: "Reference Point NN.k" in comments'] += 1
            return f'{m.group(1)} `{RP_KEYS[m.group(2)]}`'
        return re.sub(r'\b(Reference Point|RP) (\d\d\.\d)(?!\d)', f, text)

    for f in sorted((ROOT / 'figures').glob('*.py')):
        t = f.read_text(encoding='utf-8')
        f.write_text(comment_pages(names(t), 'figures'), encoding='utf-8')
    for f in sorted((ROOT / 'tools').glob('*.py')) + sorted((ROOT / 'tools').glob('*.mjs')):
        if f.name == 'migrate_slugs.py':
            continue
        f.write_text(names(f.read_text(encoding='utf-8')), encoding='utf-8')
    lean_files = sorted((ROOT / 'lean' / 'SpaceLean').glob('*.lean')) + sorted((ROOT / 'lean' / 'scripts').glob('*.lean')) \
        + [ROOT / 'lean' / 'README.md', ROOT / 'lean' / 'SpaceLean.lean']
    for f in lean_files:
        t = f.read_text(encoding='utf-8')
        f.write_text(lean_rp(comment_pages(names(t), 'lean')), encoding='utf-8')

    for k in sorted(count):
        print(f'{count[k]:6d}  {k}')
    print(f'{len(notes)} place(s) left for the hand:')
    for n in notes:
        print('  ', n)


if __name__ == '__main__':
    main()
