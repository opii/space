"""Read the registry of assets/site.js (TIERS, CHAPTERS, LESSONS) for the Python tools.

    from registry import load
    reg = load()
    reg.chapters      # [Chapter(id, tier, n, en, sr, letter)] in reading order; n is None for the bridge and the
                      # appendices, which carry a letter instead ({'en': 'B', 'sr': 'М'})
    reg.lessons       # [Lesson(stem, chapter, en, sr, rps)] in reading order (without the home page)
    reg.by_stem['hyperbolic_reflections_born_oppenheimer']   # Lesson
    reg.chapter_of(stem)        # Chapter;   reg.tier_of(stem)
    reg.lesson_no(stem, 'en')   # the number of a lesson, computed from the reading order: '9.1', 'B', 'A.2'
    reg.rp_no['two-mirrors']    # the number of a Reference Point: '1.2' (chapter, then its order in the chapter)
    reg.rp_home['two-mirrors']  # the stem of its home lesson
    reg.site['en']    # the title of the book;  reg.title_of(stem) is the <title> of a page

Run it to print the table of contents:   python3 tools/registry.py
Check the pages against it:              python3 tools/registry.py --check
    (every *.html of the repo root is registered once and exists; the course plan on the home page lists every
    chapter with its lessons in reading order, in both languages; the 🧭 line of a lesson names the chapter it is
    registered in; on the Bridge every crossing lesson stands under its own chapter, in reading order; and nothing
    of the old scheme is left: no file or link of the form NN_….html, no "page NN" or „страница NN“, no number typed
    after "RP" or „ослонац“, and every [lesson](…), [§](…) and [RP](…) points to a registered lesson or key)
"""
import pathlib
import re
import subprocess
import sys
from collections import namedtuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
Chapter = namedtuple('Chapter', 'id tier n en sr letter')
Lesson = namedtuple('Lesson', 'stem chapter en sr rps')
NUMBERED_TIERS = ('spine', 'applications')
STR = r"'((?:[^'\\]|\\.)*)'"


def _unquote(s):
    return s.replace("\\'", "'")


class Registry:
    def __init__(self, text):
        block = text[text.index('const CHAPTERS = ['):text.index('const LESSONS = [')]
        self.chapters = []
        n = 0
        for m in re.finditer(r"\{ id: '([a-z-]+)', tier: '([a-z]+)', (?:letter: \{ en: " + STR + r", sr: " + STR
                             + r" \}, )?en: " + STR + r", sr: " + STR + r" \}", block):
            num = None
            if m.group(2) in NUMBERED_TIERS:
                n += 1
                num = n
            letter = {'en': m.group(3), 'sr': m.group(4)} if m.group(3) else None
            assert (num is None) == (letter is not None), f'chapter {m.group(1)}: a number or a letter, not both'
            self.chapters.append(Chapter(m.group(1), m.group(2), num, _unquote(m.group(5)), _unquote(m.group(6)), letter))
        assert len(self.chapters) == block.count("{ id: '"), 'chapters that the parser did not read'
        lessons = text[text.index('const LESSONS = ['):text.index('// Derived from the registry')]
        found = []
        for m in re.finditer(r"\{ file: '([a-z0-9_]+)\.html', chapter: '([a-z-]+)',(?: rps: \[([^\]]*)\],)? emoji: '[^']+', hue: \d+,\s*"
                             r"en: " + STR + r", sr: " + STR + r",", lessons):
            rps = tuple(re.findall(r"'([a-z0-9-]+)'", m.group(3) or ''))
            found.append(Lesson(m.group(1), m.group(2), _unquote(m.group(4)), _unquote(m.group(5)), rps))
        ids = [c.id for c in self.chapters]
        assert all(l.chapter in ids for l in found), 'a lesson names an unknown chapter'
        # reading order: the order of the chapters, then the order of the list
        self.lessons = [l for c in self.chapters for l in found if l.chapter == c.id]
        assert len(self.lessons) == len(found) == text.count("chapter: '"), 'registry entries that the parser did not read'
        self.by_stem = {l.stem: l for l in self.lessons}
        assert len(self.by_stem) == len(self.lessons) and 'index' not in self.by_stem, 'two lessons share a file name'
        self.by_id = {c.id: c for c in self.chapters}
        m = re.search(r"\{ file: 'index\.html', chapter: null, emoji: '[^']+', hue: \d+,\s*"
                      r"en: " + STR + r", sr: " + STR + r",", lessons)
        self.home = Lesson('index', None, _unquote(m.group(1)), _unquote(m.group(2)), ())
        sites = re.findall(r"^\s*site: " + STR + r",", text, re.M)
        assert len(sites) == 2, 'expected the title of the book once per language'
        self.site = {'en': _unquote(sites[0]), 'sr': _unquote(sites[1])}
        # numbers, computed as assets/site.js computes them
        self._no = {}
        self.rp_no, self.rp_home = {}, {}
        for c in self.chapters:
            mine = [l for l in self.lessons if l.chapter == c.id]
            k = 0
            for i, l in enumerate(mine):
                if c.n is not None:
                    self._no[l.stem] = {'en': f'{c.n}.{i + 1}', 'sr': f'{c.n}.{i + 1}'}
                else:
                    bare = len(mine) == 1 and c.tier != 'intro'
                    self._no[l.stem] = {lang: c.letter[lang] if bare else f'{c.letter[lang]}.{i + 1}'
                                        for lang in ('en', 'sr')}
                for key in l.rps:
                    assert c.n is not None, f'{l.stem}: a Reference Point lives in a numbered chapter'
                    assert key not in self.rp_no, f'the Reference Point {key} is registered twice'
                    k += 1
                    self.rp_no[key] = f'{c.n}.{k}'
                    self.rp_home[key] = l.stem

    def title_of(self, stem):
        """The static <title> of a page: what assets/site.js sets for English once it runs."""
        if stem == 'index':
            return f"{self.site['en']} — {self.home.en}"
        lesson = self.by_stem.get(stem)
        return f"{lesson.en} — {self.site['en']}" if lesson else None

    def lesson_no(self, stem, lang='en'):
        return self._no[stem][lang]

    def chapter_of(self, stem):
        return self.by_id[self.by_stem[stem].chapter]

    def tier_of(self, stem):
        return self.chapter_of(stem).tier


def load():
    return Registry((ROOT / 'assets' / 'site.js').read_text(encoding='utf-8'))


def _markdown(stem, lang):
    """The Markdown of a page: the working copy if there is one, else the block inside the HTML file."""
    md = ROOT / 'work' / lang / f'{stem}.md'
    if md.exists():
        return md.read_text(encoding='utf-8')
    page = (ROOT / f'{stem}.html').read_text(encoding='utf-8')
    m = re.search(r'<script type="text/markdown" data-lang="%s">\n(.*?)</script>' % lang, page, re.S)
    return m.group(1) if m else ''


OLD_FILE = re.compile(r'\b\d\d_[a-z0-9_]+\.html\b')
LINK = re.compile(r'\[([^\]\[]*)\]\(([a-z0-9_]+)\.html(?:#([a-z0-9-]+))?\)')
LESSON_WORD = {'en': re.compile(r'^[Ll]esson$'), 'sr': re.compile(r'^[Лл]екциј(?:а|е|и|у|ом)$')}
RP_WORD = {'en': re.compile(r'^(?:RP|Reference Point)(?: · .+)?$'),
           'sr': re.compile(r'^[Оо]слон(?:ац|ца|цу|цем)(?: · .+)?$')}
# what the old scheme looked like, outside code blocks: a word for "page" or for a Reference Point, then a number
OLD_TEXT = {'en': [re.compile(r'\b[Pp]ages? \d\d\b'), re.compile(r'\b(?:RPs?|Reference Points?) \d\d?\.\d')],
            'sr': [re.compile(r'\b[Сс]траниц\w* \d\d\b'), re.compile(r'\b[Оо]слон\w* \d\d?\.\d')]}
# a word that a number must follow, with no link to compute it from
BARE = {'en': re.compile(r'\b[Ll]essons? (?:\d+|[AB]|I{1,3}|IV)\.\d'), 'sr': re.compile(r'\b[Лл]екциј\w* (?:\d+|[МД]|I{1,3}|IV)\.\d')}
# a link inside the page to the old anchor of a Reference Point, which carried a number
OLD_ANCHOR = re.compile(r'\]\(#rp-\d')
SKIP = re.compile(r'\[[^\]\[]*\]\([^)]*\)|`[^`]*`')


def is_redirect(path):
    """A redirect stub of tools/redirects.py: an old address NN_slug.html that sends the browser to slug.html."""
    return bool(re.match(r'^\d\d_', path.name)) and '<meta name="space-redirect"' in path.read_text(encoding='utf-8')


def _old_names(reg):
    """Files and links of the form NN_….html: the tracked pages, and everything in assets, tools, figures, lean."""
    problems = []
    tracked = subprocess.run(['git', 'ls-files', '--cached', '--others', '--exclude-standard'], cwd=ROOT,
                             capture_output=True, text=True, check=True).stdout.split('\n')
    for name in tracked:
        if not name or not (ROOT / name).exists():
            continue
        if '/' not in name and name.endswith('.html') and is_redirect(ROOT / name):
            continue                                       # the stubs of tools/redirects.py keep the old addresses alive
        if re.match(r'^(?:figures/|figures/data/)?\d\d_', name):
            problems.append(f'{name}: a file name with a chronological number')
        if name.split('/')[0] in ('assets', 'tools', 'figures', 'lean') and name.rsplit('.', 1)[-1] in ('js', 'css', 'py', 'mjs', 'lean', 'md', 'toml'):
            if name in ('tools/migrate_slugs.py',):       # the record of the migration quotes the old forms
                continue
            for i, line in enumerate((ROOT / name).read_text(encoding='utf-8').split('\n')):
                if OLD_FILE.search(line):
                    problems.append(f'{name}:{i + 1}: an old file name {OLD_FILE.search(line).group(0)}')
    return problems


def _citations(reg):
    """The Markdown of every page: nothing of the old scheme, and every citation can be numbered."""
    problems = []
    for lang in ('en', 'sr'):
        for md in sorted((ROOT / 'work' / lang).glob('*.md')):
            code = svg = False
            for i, line in enumerate(md.read_text(encoding='utf-8').split('\n')):
                where = f'{lang}/{md.name}:{i + 1}'
                if OLD_FILE.search(line):
                    problems.append(f'{where}: an old file name {OLD_FILE.search(line).group(0)}')
                if line.startswith('```'):
                    code = not code
                    continue
                if code:
                    continue
                if '<svg' in line:
                    svg = True
                if svg:
                    if '</svg>' in line:
                        svg = False
                    for pat in OLD_TEXT[lang]:
                        if pat.search(line):
                            problems.append(f'{where}: a figure shows an old number: "{pat.search(line).group(0)}"')
                    continue
                if OLD_ANCHOR.search(line):
                    problems.append(f'{where}: a dead link to an old anchor of a Reference Point; write [RP](file.html#rp-key)')
                for m in LINK.finditer(line):
                    text, stem, frag = m.groups()
                    if stem == 'index':
                        if text == '§' or LESSON_WORD[lang].match(text):
                            problems.append(f'{where}: the course plan has no number: {m.group(0)}')
                        continue
                    if stem not in reg.by_stem:
                        problems.append(f'{where}: a link to {stem}.html, which is not registered')
                        continue
                    if frag and frag.startswith('rp-'):
                        key = frag[3:]
                        if reg.rp_home.get(key) != stem:
                            problems.append(f'{where}: {m.group(0)}: no Reference Point "{key}" on {stem}.html')
                        elif text != '§' and not RP_WORD[lang].match(text) and not (lang == 'sr' and re.match(r'^Reference Point', text)):
                            problems.append(f'{where}: a link to a Reference Point whose text gets no number: [{text}]')
                    elif re.search(r'^(?:[Pp]ages?|[Сс]траниц\w*) \d|^\d\d$', text):
                        problems.append(f'{where}: an old citation {m.group(0)}')
                rest = SKIP.sub('⟦⟧', line)
                for pat in OLD_TEXT[lang]:
                    if pat.search(rest):
                        problems.append(f'{where}: the old scheme: "{pat.search(rest).group(0)}"')
                if BARE[lang].search(rest) and not line.startswith('> ⚓'):
                    problems.append(f'{where}: a number typed by hand, or a citation without a link: "{BARE[lang].search(rest).group(0)}"')
                if any('{%s}' % key in rest for key in reg.rp_no) \
                        and not re.match(r'^> ⚓ \*\*(?:Reference Point|Ослонац) \{', line):
                    problems.append(f'{where}: a key in braces outside the head of a Reference Point')
    return problems


def check(reg):
    problems = _old_names(reg) + _citations(reg)
    on_disk = sorted(p.stem for p in ROOT.glob('*.html') if p.stem != 'index' and not is_redirect(p))
    registered = sorted(l.stem for l in reg.lessons)
    problems += [f'{s}.html is not in the registry' for s in on_disk if s not in registered]
    problems += [f'{s}.html is registered but does not exist' for s in registered if s not in on_disk]
    for lang in ('en', 'sr'):
        plan = _markdown('index', lang)
        for c in reg.chapters:
            mine = [l for l in reg.lessons if l.chapter == c.id]
            if c.tier in ('bridge', 'appendices'):      # no table there: every lesson is linked from the plan
                problems += [f'index ({lang}): no link to {l.stem}.html' for l in mine if f']({l.stem}.html)' not in plan]
                continue
            row = next((r for r in plan.split('\n') if r.startswith(f'| [{getattr(c, lang)}](#ch-{c.id}) |')), None)
            if row is None:
                problems.append(f'index ({lang}): no row "| [{getattr(c, lang)}](#ch-{c.id}) | … |"')
                continue
            listed = re.findall(r'\[§\]\(([a-z0-9_]+)\.html\)', row.rstrip(' |').split(' | ')[-1])
            if listed != [l.stem for l in mine]:
                problems.append(f'index ({lang}): the lessons of "{c.en}" differ from the registry')
    order = {l.stem: i for i, l in enumerate(reg.lessons)}
    for lang in ('en', 'sr'):       # the Bridge: the table of crossing lessons is grouped by chapter
        current, last = None, -1
        for line in _markdown('bridges_map', lang).split('\n'):
            m = re.match(r'\| \*\*\[([^\]]+)\]\(index\.html#ch-([a-z-]+)\)\*\* \|', line)
            if m:
                current = m.group(2)
                if current not in reg.by_id or m.group(1) != getattr(reg.by_id[current], lang):
                    problems.append(f'the Bridge ({lang}): the chapter row "{m.group(1)}" differs from the registry')
                continue
            m = re.match(r'\| \[[^\]]+\]\(([a-z0-9_]+)\.html\) \| ', line)
            if m and current and m.group(1) in reg.by_stem:
                stem = m.group(1)
                if reg.by_stem[stem].chapter != current:
                    problems.append(f'the Bridge ({lang}): lesson {stem} stands under the wrong chapter')
                if order[stem] <= last:
                    problems.append(f'the Bridge ({lang}): lesson {stem} is out of reading order')
                last = order[stem]
    for l in reg.lessons:
        m = re.search(r'^> 🧭 \*\*\[[^\]]+\]\(index\.html#ch-([a-z-]+)\)\*\*', _markdown(l.stem, 'en'), re.M)
        if m and m.group(1) != l.chapter:
            problems.append(f'{l.stem}: the 🧭 line names chapter "{m.group(1)}", the registry says "{l.chapter}"')
    return problems


if __name__ == '__main__':
    reg = load()
    if '--check' in sys.argv:
        found = check(reg)
        for line in found:
            print('PROBLEM', line)
        print(f'{len(reg.lessons)} lessons checked against the registry: {len(found)} problem(s)')
        sys.exit(1 if found else 0)
    for c in reg.chapters:
        head = f'{c.n}. {c.en}' if c.n else c.en
        print(f'[{c.tier}] {head}')
        for l in reg.lessons:
            if l.chapter == c.id:
                rps = '   ⚓ ' + ', '.join(f'{reg.rp_no[k]} {k}' for k in l.rps) if l.rps else ''
                print(f'    {reg.lesson_no(l.stem):<6}{l.stem}{rps}')
    print(len(reg.lessons), 'lessons,', sum(1 for c in reg.chapters if c.n), 'numbered chapters,', len(reg.rp_no), 'Reference Points')
