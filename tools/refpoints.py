"""Reference Points (⚓): check them and build their tables for the Bridge and for the Lean map.

A Reference Point is a blockquote in its home lesson (work/en, work/sr). It has a key, fixed for ever, and no number
in the source: the renderer writes the number (the chapter, then the order among the Reference Points of the chapter)
in place of {key}.

    > ⚓ **Reference Point {two-mirrors} · Two mirrors make a motion.** <statement with hypotheses> …
    >
    > *Proof*: … *Lean, formula*: [`RP_two_mirrors`](…/ReferencePoints.lean) (…). *Physics reads it as*: … ([§](reflections_….html), §2) …

(Serbian: «Ослонац {two-mirrors} · …», «Доказ», «Lean, формула» / «није формализовано», «Физика га чита као».)
Other lessons cite it as [RP](ehg_….html#rp-two-mirrors) (Serbian [ослонцу](…)), and an application lesson lists what
it stands on under its 🧭 line:  > ⚓ **Rests on**: [RP · Two mirrors make a motion](…#rp-two-mirrors) · …

    python3 tools/refpoints.py            the list, then every problem found (exit code 1 if there is one)
    python3 tools/refpoints.py --strict   also require a "Rests on" line in every lesson of Part Two
    python3 tools/refpoints.py --update   rewrite the two generated tables (EN and SR): the Reference Points with
                                          their readers on the Bridge, and with their Lean theorems on the Lean map

What is checked: the keys of a page are the ones the registry lists for it (the field `rps` of assets/site.js), in the
same order, and no key is used twice; English and Serbian carry the same Reference Points and the same citations on
the same lines; every block has its proof, one Lean status and its readers; a Lean-backed block links the theorem
RP_<key> of lean/SpaceLean/ReferencePoints.lean and every Lean name it mentions exists in lean/SpaceLean; every
citation #rp-<key> has a target, the right file and the right name; every lesson that a block names as its reader
cites the block back; the Lean map names exactly the Reference Points with the status Lean. The Bridge and the
appendices are maps of the Reference Points, not readers: their citations are checked but not counted.
"""
import pathlib
import re
import sys
from collections import namedtuple, OrderedDict

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from registry import load, ROOT   # noqa: E402

WORK = ROOT / 'work'
LEAN = ROOT / 'lean' / 'SpaceLean'
RP_FILE_URL = 'https://github.com/opii/space/blob/main/lean/SpaceLean/ReferencePoints.lean'
MATHLIB_DOCS = 'https://leanprover-community.github.io/mathlib4_docs/'

HEAD = {'en': re.compile(r'^> ⚓ \*\*Reference Point \{([a-z0-9-]+)\} · (.+?)\.\*\* '),
        'sr': re.compile(r'^> ⚓ \*\*Ослонац \{([a-z0-9-]+)\} · (.+?)\.\*\* ')}
RESTS = {'en': re.compile(r'^> ⚓ \*\*Rests on\*\*: (.+)$'),
         'sr': re.compile(r'^> ⚓ \*\*Ослања се на\*\*: (.+)$')}
PROOF = {'en': '> *Proof*:', 'sr': '> *Доказ*:'}
READS = {'en': '*Physics reads it as*:', 'sr': '*Физика га чита као*:'}
STATUS = OrderedDict([('lean', {'en': '*Lean*:', 'sr': '*Lean*:'}),
                      ('formula', {'en': '*Lean, formula*:', 'sr': '*Lean, формула*:'}),
                      ('none', {'en': '*not formalized*:', 'sr': '*није формализовано*:'})])
STATUS_LABEL = {'lean': {'en': 'Lean', 'sr': 'Lean'},
                'formula': {'en': 'Lean, formula', 'sr': 'Lean, формула'},
                'none': {'en': 'not formalized', 'sr': 'није формализовано'}}
CITE = re.compile(r'\[([^\]]+)\]\(([a-z0-9_]+)\.html#rp-([a-z0-9-]+)\)')
# the text of a citation: a word that the renderer follows by the number, then perhaps " · Name"; or a bare §
CITE_TEXT = {'en': re.compile(r'^(?:RP|Reference Point)(?: · (.+))?$'),
             'sr': re.compile(r'^[Оо]слон(?:ац|ца|цу|цем)(?: · (.+))?$')}
PAGE_LINK = re.compile(r'\]\(([a-z0-9_]+)\.html(?:#[a-z0-9-]+)?\)')
WORD = {'en': 'RP', 'sr': 'Ослонац'}
TABLE_HEAD = {'en': '| Reference Point | Home lesson | Lean | Read by |',
              'sr': '| Ослонац | Матична лекција | Lean | Читају га |'}
LEAN_TABLE_HEAD = {'en': '| Reference Point | Theorem | Lean | Lemmas it uses |',
                   'sr': '| Ослонац | Теорема | Lean | Леме које користи |'}
LEAN_URL = 'https://github.com/opii/space/blob/main/lean/SpaceLean/'
MAPS = ('bridge', 'appendices', 'intro')   # tiers whose pages name the Reference Points without resting on them

RefPoint = namedtuple('RefPoint', 'key stem line name status lean_names readers')
Citation = namedtuple('Citation', 'stem line key')


def lean_names():
    """{name: file} for every declared name of lean/SpaceLean, with its namespace."""
    names = {}
    decl = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*'
                      r'(?:theorem|lemma|def|abbrev|structure|inductive|class)\s+([A-Za-z_][\w\'.]*)')
    for f in sorted(LEAN.glob('*.lean')):
        stack = []
        for line in f.read_text(encoding='utf-8').split('\n'):
            m = re.match(r'^(namespace|section)\s*([\w.]*)', line)
            if m:
                stack.append((m.group(1), m.group(2)))
                continue
            m = re.match(r'^end\s+([\w.]+)', line)
            if m and stack and stack[-1][1] == m.group(1):
                stack.pop()
                continue
            m = decl.match(line)
            if m:
                names['.'.join([n for kind, n in stack if kind == 'namespace'] + [m.group(1)])] = f.name
    return names


def theorem_of(key):
    return 'RP_' + key.replace('-', '_')


def key_of(theorem, keys):
    """The key of the Reference Point that a theorem RP_<key> or its companion RP_<key>_<what> belongs to."""
    hits = [k for k in keys if theorem == theorem_of(k) or theorem.startswith(theorem_of(k) + '_')]
    return max(hits, key=len) if hits else None


def rp_theorems(declared, keys):
    """{key: (theorems, lemmas)} from ReferencePoints.lean: the theorems RP_<key>… of a Reference Point and the names
    of lean/SpaceLean that their proofs use, in the order of first use."""
    out = OrderedDict()
    text = (LEAN / 'ReferencePoints.lean').read_text(encoding='utf-8')
    for para in re.split(r'\n\s*\n', text):
        lines = para.split('\n')
        start = next((i for i, l in enumerate(lines) if re.match(r'^theorem RP_\w+', l)), None)
        if start is None:
            continue
        name = re.match(r'^theorem (RP_\w+)', lines[start]).group(1)
        end = next((i for i in range(start, len(lines)) if re.search(r':=(\s+by)?\s*$', lines[i])), None)
        if end is None:
            sys.exit(f'ReferencePoints.lean: cannot find where the statement of {name} ends')
        proof = '\n'.join(lines[end + 1:])
        key = key_of(name, keys)
        if key is None:
            continue
        theorems, lemmas = out.setdefault(key, ([], []))
        theorems.append(name)
        for used in re.findall(r"[A-Za-z_][\w'.]*", proof):
            used = used.rstrip('.')
            if used in declared and not used.startswith('ReferencePoints.') and used not in lemmas:
                lemmas.append(used)
    return out


def read(lang, stem):
    return (WORK / lang / f'{stem}.md').read_text(encoding='utf-8').split('\n')


def parse_page(lang, stem, problems):
    """The Reference Points, the citations and the "Rests on" line of one page in one language."""
    lines = read(lang, stem)
    points, cites, rests = [], [], None
    for i, line in enumerate(lines):
        where = f'{lang}/{stem}.md:{i + 1}'
        m = HEAD[lang].match(line)
        if m:
            j = i
            while j + 1 < len(lines) and lines[j + 1].startswith('>'):
                j += 1
            meta = lines[j]
            status, names, readers = None, [], []
            if not meta.startswith(PROOF[lang]):
                problems.append(f'{where}: the block of {m.group(1)} does not end with a line "{PROOF[lang][2:]} …"')
            else:
                found = [s for s, mark in STATUS.items() if mark[lang] in meta]
                if len(found) != 1:
                    problems.append(f'{where}: {m.group(1)} needs exactly one Lean status ({", ".join(v[lang] for v in STATUS.values())})')
                else:
                    status = found[0]
                if READS[lang] not in meta:
                    problems.append(f'{where}: {m.group(1)} has no "{READS[lang]}"')
                else:
                    readers = sorted(set(PAGE_LINK.findall(meta.split(READS[lang], 1)[1])))
                if status:
                    part = meta.split(STATUS[status][lang], 1)[1].split(READS[lang], 1)[0]
                    # names inside a link to the Mathlib documentation are checked by tools/lean_links.py
                    part = re.sub(r'\[`[^`]+`\]\(' + re.escape(MATHLIB_DOCS) + r'[^)]*\)', '', part)
                    names = re.findall(r'`([A-Za-z_][\w\'.]*)`', part)
                    names = [n for n in names if not n.endswith('.lean')]
                    if status != 'none' and f'[`{theorem_of(m.group(1))}`]({RP_FILE_URL})' not in part:
                        problems.append(f'{where}: {m.group(1)} must link [`{theorem_of(m.group(1))}`]({RP_FILE_URL})')
            points.append(RefPoint(m.group(1), stem, i, m.group(2), status, names, readers))
        elif line.startswith('> ⚓'):
            m = RESTS[lang].match(line)
            if not m:
                problems.append(f'{where}: a ⚓ line that is neither a Reference Point nor a "Rests on" line')
            elif rests is not None:
                problems.append(f'{where}: a second "Rests on" line')
            else:
                rests = i
                if not (i >= 2 and lines[i - 1] == '' and lines[i - 2].startswith('> 🧭')):
                    problems.append(f'{where}: the "Rests on" line must stand right under the 🧭 line')
                for item in m.group(1).split(' · '):
                    # an item is one link whose text is "RP · Name"
                    pass
        for c in CITE.finditer(line):
            text, target, key = c.groups()
            cites.append((i, text, target, key))
    return points, cites, rests, lines


def collect():
    """Returns (reg, points, cites, rests, problems, warnings).

    points: {key: {'en': RefPoint, 'sr': RefPoint}} in reading order; cites: {key: [stem, …]} (pages citing it,
    reading order, the home page excluded); rests: {stem: line index}."""
    reg = load()
    problems, warnings = [], []
    declared = lean_names()
    points, cited_by, rests = OrderedDict(), {}, {}
    per_page = {}
    for lesson in reg.lessons:
        stem = lesson.stem
        en = parse_page('en', stem, problems)
        sr = parse_page('sr', stem, problems)
        per_page[stem] = (en, sr)
        # the same Reference Points on the same lines
        if [(p.key, p.line, p.status) for p in en[0]] != [(p.key, p.line, p.status) for p in sr[0]]:
            problems.append(f'{stem}: English and Serbian differ in their Reference Points (keys, lines or Lean status)')
        if sorted(p.readers for p in en[0]) != sorted(p.readers for p in sr[0]):
            problems.append(f'{stem}: English and Serbian name different readers in "Physics reads it as"')
        if [(i, t, k) for i, _, t, k in en[1]] != [(i, t, k) for i, _, t, k in sr[1]]:
            problems.append(f'{stem}: English and Serbian cite different Reference Points, or on different lines')
        if en[2] != sr[2]:
            problems.append(f'{stem}: the "Rests on" line is not on the same line in English and Serbian')
        if en[2] is not None:
            rests[stem] = en[2]
        if tuple(p.key for p in en[0]) != lesson.rps:
            problems.append(f'{stem}: the page states the Reference Points [{", ".join(p.key for p in en[0])}], '
                            f'the registry (rps in assets/site.js) lists [{", ".join(lesson.rps)}]')
        for pe, ps in zip(en[0], sr[0]):
            if not re.match(r'^[a-z0-9]+(?:-[a-z0-9]+)*$', pe.key):
                problems.append(f'en/{stem}.md:{pe.line + 1}: the key {pe.key} is not kebab-case')
            if pe.key in points:
                problems.append(f'en/{stem}.md:{pe.line + 1}: {pe.key} already stands on another page')
            points[pe.key] = {'en': pe, 'sr': ps}
            for lang, p in (('en', pe), ('sr', ps)):
                for name in p.lean_names:
                    if name not in declared and f'ReferencePoints.{name}' not in declared:
                        problems.append(f'{lang}/{stem}.md:{p.line + 1}: {p.key} names `{name}`, which lean/SpaceLean does not declare')
            if pe.status in ('lean', 'formula') and f'ReferencePoints.{theorem_of(pe.key)}' not in declared:
                problems.append(f'{stem}: {pe.key} has the status "{STATUS_LABEL[pe.status]["en"]}" but ReferencePoints.lean has no theorem {theorem_of(pe.key)}')
    # every theorem RP_… of the Lean file belongs to a block
    for name in sorted(declared):
        m = re.match(r'^ReferencePoints\.(RP_\w+)$', name)
        if not m:
            continue
        key = key_of(m.group(1), points)
        if key is None:
            problems.append(f'ReferencePoints.lean: theorem {m.group(1)} belongs to no Reference Point of a page')
        elif points[key]['en'].status == 'none':
            problems.append(f'ReferencePoints.lean: {m.group(1)} exists, but the page says "not formalized"')
    # citations
    order = [l.stem for l in reg.lessons]
    for stem in order:
        for lang, page in zip(('en', 'sr'), per_page[stem]):
            lines = page[3]
            for i, text, target, key in page[1]:
                where = f'{lang}/{stem}.md:{i + 1}'
                if key not in points:
                    problems.append(f'{where}: cites {key}, which does not exist')
                    continue
                p = points[key][lang]
                if target != p.stem:
                    problems.append(f'{where}: {key} lives on {p.stem}.html, not on {target}.html')
                m = CITE_TEXT[lang].match(text)
                in_rests = page[2] == i
                if not m:
                    if text != '§' or in_rests:
                        problems.append(f'{where}: write the citation as {"[RP](…)" if lang == "en" else "[ослонцу](…)"} or [§](…), '
                                        f'so that the renderer can number it; found "[{text}]"')
                elif m.group(1) is not None and m.group(1) != p.name:
                    problems.append(f'{where}: the name of {key} is "{p.name}", found "{m.group(1)}"')
                elif in_rests and m.group(1) is None:
                    problems.append(f'{where}: a "Rests on" item gives the name: [{WORD[lang] if lang == "en" else "ослонац"} · {p.name}]')
                if lang == 'en' and stem != p.stem and reg.tier_of(stem) not in MAPS:
                    cited_by.setdefault(key, [])
                    if stem not in cited_by[key]:
                        cited_by[key].append(stem)
    for key, p in points.items():
        readers = cited_by.get(key, [])
        if not readers:
            warnings.append(f'{key} · {p["en"].name}: no other lesson cites it yet')
        for s in p['en'].readers:
            if s not in reg.by_stem:
                problems.append(f'{p["en"].stem}: {key} names {s}.html, which is not registered')
            elif s not in readers and s != p['en'].stem:
                problems.append(f'{key} names {s}.html as a reader, but that lesson does not cite [RP]({p["en"].stem}.html#rp-{key})')
    check_lean_map(points, problems)
    return reg, points, cited_by, rests, problems, warnings


def check_lean_map(points, problems):
    """The Lean map explains the column "Lean" of its table: it lists the Reference Points with the status Lean, all
    of them and no other, in reading order."""
    for lang, start in (('en', 'The column **Lean** says'), ('sr', 'Колона **Lean** каже')):
        line = next((l for l in read(lang, 'lean_concept_map') if l.startswith(start)), '')
        listed = re.findall(r'#rp-([a-z0-9-]+)\)', line.split(STATUS['formula'][lang].rstrip(':'), 1)[0])
        proved = [key for key, p in points.items() if p[lang].status == 'lean']
        if listed != proved:
            problems.append(f'{lang}/lean_concept_map.md: "{start} …" lists the Reference Points [{", ".join(listed)}], '
                            f'the pages give the status Lean to [{", ".join(proved)}]')


def table(lang, reg, points, cited_by):
    """The Markdown table of the Bridge. Its numbers are written by the renderer: the source has none."""
    rows = [TABLE_HEAD[lang], '| :--- | :--- | :--- | :--- |']
    for key, pair in points.items():
        p = pair[lang]
        chapter = reg.chapter_of(p.stem)
        readers = ' · '.join(f'[§]({s}.html)' for s in cited_by.get(key, [])) or '—'
        rows.append(f'| ⚓ [{WORD[lang]} · {p.name}]({p.stem}.html#rp-{key}) | [§]({p.stem}.html) · '
                    f'{getattr(chapter, lang)} | {STATUS_LABEL[p.status or "none"][lang]} | {readers} |')
    return rows


def lean_table(lang, points, declared):
    """The Markdown table of the Lean map: every Reference Point with its theorems and the lemmas their proofs use."""
    theorems = rp_theorems(declared, list(points))
    rows = [LEAN_TABLE_HEAD[lang], '| :--- | :--- | :--- | :--- |']
    for key, pair in points.items():
        p = pair[lang]
        names, lemmas = theorems.get(key, ([], []))
        by_file = OrderedDict()
        for name in lemmas:
            by_file.setdefault(declared[name], []).append(name.rsplit('.', 1)[-1])
        used = '; '.join(f'[`{f}`]({LEAN_URL}{f}): ' + ', '.join(f'`{n}`' for n in ns) for f, ns in by_file.items())
        rows.append(f'| ⚓ [{WORD[lang]} · {p.name}]({p.stem}.html#rp-{key}) | '
                    f'{", ".join(f"`{n}`" for n in names) or "—"} | {STATUS_LABEL[p.status or "none"][lang]} | '
                    f'{used or "—"} |')
    return rows


def write_table(stem, head, rows_of):
    """Replace the table that starts with head[lang] on the page `stem`, in both languages."""
    for lang in ('en', 'sr'):
        f = WORK / lang / f'{stem}.md'
        lines = f.read_text(encoding='utf-8').split('\n')
        starts = [i for i, l in enumerate(lines) if l == head[lang]]
        if len(starts) != 1:
            sys.exit(f'{f}: expected one table that starts with "{head[lang]}"')
        i = j = starts[0]
        while j < len(lines) and lines[j].startswith('|'):
            j += 1
        lines[i:j] = rows_of(lang)
        f.write_text('\n'.join(lines), encoding='utf-8')
        print(f'updated the table of Reference Points in {f.relative_to(ROOT)}')


def update_pages(reg, points, cited_by):
    declared = lean_names()
    write_table('bridges_map', TABLE_HEAD, lambda lang: table(lang, reg, points, cited_by))
    write_table('lean_concept_map', LEAN_TABLE_HEAD, lambda lang: lean_table(lang, points, declared))


def main():
    strict = '--strict' in sys.argv
    reg, points, cited_by, rests, problems, warnings = collect()
    if '--update' in sys.argv:
        update_pages(reg, points, cited_by)
    else:
        for key, pair in points.items():
            p = pair['en']
            readers = ', '.join(reg.lesson_no(s) for s in cited_by.get(key, [])) or '—'
            print(f'⚓ {reg.rp_no.get(key, "?"):4} {key:24} {STATUS_LABEL[p.status or "none"]["en"]:14} {p.name}   ← {readers}')
    missing = [l.stem for l in reg.lessons if reg.tier_of(l.stem) == 'applications' and l.stem not in rests]
    if missing:
        (problems if strict else warnings).append('lessons of Part Two without a "Rests on" line: ' + ', '.join(missing))
    for w in warnings:
        print('  note:', w)
    for p in problems:
        print('  PROBLEM:', p)
    print(f'{len(points)} Reference Points, {sum(len(v) for v in cited_by.values())} citing lessons, '
          f'{len(rests)} "Rests on" lines: {len(problems)} problem(s)')
    sys.exit(1 if problems else 0)


if __name__ == '__main__':
    main()
