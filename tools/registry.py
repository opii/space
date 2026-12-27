"""Read the registry of assets/site.js (TIERS, CHAPTERS, LESSONS) for the Python tools.

    from registry import load
    reg = load()
    reg.chapters      # [Chapter(id, tier, n, en, sr)] in reading order; n is None for the bridge and the appendices
    reg.lessons       # [Lesson(stem, num, chapter, en, sr)] in reading order (without the home page)
    reg.by_num['61']  # Lesson
    reg.chapter_of('61')   # Chapter
    reg.site['en']    # the title of the book;  reg.title_of('61_…') is the <title> of a page

Run it to print the table of contents:   python3 tools/registry.py
Check the pages against it:              python3 tools/registry.py --check
    (every NN_*.html is registered once and exists; the course plan on the home page lists every chapter with its
    lessons in reading order, in both languages; the 🧭 line of a lesson names the chapter it is registered in; on
    page 43 every crossing lesson stands under its own chapter, in reading order)
"""
import pathlib
import re
import sys
from collections import namedtuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
Chapter = namedtuple('Chapter', 'id tier n en sr')
Lesson = namedtuple('Lesson', 'stem num chapter en sr')
NUMBERED_TIERS = ('spine', 'applications')


def _unquote(s):
    return s.replace("\\'", "'")


class Registry:
    def __init__(self, text):
        block = text[text.index('const CHAPTERS = ['):text.index('const LESSONS = [')]
        self.chapters = []
        n = 0
        for m in re.finditer(r"\{ id: '([a-z-]+)', tier: '([a-z]+)', en: '((?:[^'\\]|\\.)*)', sr: '((?:[^'\\]|\\.)*)' \}", block):
            num = None
            if m.group(2) in NUMBERED_TIERS:
                n += 1
                num = n
            self.chapters.append(Chapter(m.group(1), m.group(2), num, _unquote(m.group(3)), _unquote(m.group(4))))
        lessons = text[text.index('const LESSONS = ['):text.index('// Derived from the registry')]
        found = []
        for m in re.finditer(r"\{ file: '(\d\d)_([a-z0-9_]+)\.html', chapter: '([a-z-]+)', emoji: '[^']+', hue: \d+,\s*"
                             r"en: '((?:[^'\\]|\\.)*)', sr: '((?:[^'\\]|\\.)*)',", lessons):
            found.append(Lesson(f'{m.group(1)}_{m.group(2)}', m.group(1), m.group(3), _unquote(m.group(4)), _unquote(m.group(5))))
        ids = [c.id for c in self.chapters]
        assert all(l.chapter in ids for l in found), 'a lesson names an unknown chapter'
        # reading order: the order of the chapters, then the order of the list
        self.lessons = [l for c in self.chapters for l in found if l.chapter == c.id]
        assert len(self.lessons) == len(found) == text.count("chapter: '"), 'registry entries that the parser did not read'
        self.by_num = {l.num: l for l in self.lessons}
        assert len(self.by_num) == len(self.lessons), 'two lessons share a page number'
        self.by_id = {c.id: c for c in self.chapters}
        m = re.search(r"\{ file: 'index\.html', chapter: null, emoji: '[^']+', hue: \d+,\s*"
                      r"en: '((?:[^'\\]|\\.)*)', sr: '((?:[^'\\]|\\.)*)',", lessons)
        self.home = Lesson('index', '', None, _unquote(m.group(1)), _unquote(m.group(2)))
        sites = re.findall(r"^\s*site: '((?:[^'\\]|\\.)*)',", text, re.M)
        assert len(sites) == 2, 'expected the title of the book once per language'
        self.site = {'en': _unquote(sites[0]), 'sr': _unquote(sites[1])}

    def title_of(self, stem):
        """The static <title> of a page: what assets/site.js sets for English once it runs."""
        if stem == 'index':
            return f"{self.site['en']} — {self.home.en}"
        lesson = next((l for l in self.lessons if l.stem == stem), None)
        return f"{lesson.en} — {self.site['en']}" if lesson else None

    def chapter_of(self, num):
        return self.by_id[self.by_num[num].chapter]

    def tier_of(self, num):
        return self.chapter_of(num).tier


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


def check(reg):
    problems = []
    on_disk = sorted(p.stem for p in ROOT.glob('[0-9][0-9]_*.html'))
    registered = sorted(l.stem for l in reg.lessons)
    problems += [f'{s}.html is not in the registry' for s in on_disk if s not in registered]
    problems += [f'{s}.html is registered but does not exist' for s in registered if s not in on_disk]
    for lang in ('en', 'sr'):
        plan = _markdown('index', lang)
        for c in reg.chapters:
            mine = [l for l in reg.lessons if l.chapter == c.id]
            if c.n is None:      # the bridge and the appendices: every lesson is linked from the plan
                problems += [f'index ({lang}): no link to {l.stem}.html' for l in mine if f']({l.stem}.html)' not in plan]
                continue
            row = next((r for r in plan.split('\n') if r.startswith(f'| [{getattr(c, lang)}](#ch-{c.id}) |')), None)
            if row is None:
                problems.append(f'index ({lang}): no row "| [{getattr(c, lang)}](#ch-{c.id}) | … |"')
                continue
            listed = re.findall(r'\[(\d\d)\]\((\d\d_[a-z0-9_]+)\.html\)', row.rstrip(' |').split(' | ')[-1])
            if [s for _, s in listed] != [l.stem for l in mine] or any(n != s[:2] for n, s in listed):
                problems.append(f'index ({lang}): the lessons of "{c.en}" differ from the registry')
    order = {l.num: i for i, l in enumerate(reg.lessons)}
    for lang in ('en', 'sr'):       # page 43: the table of crossing lessons is grouped by chapter
        current, last = None, -1
        for line in _markdown('43_bridges_map', lang).split('\n'):
            m = re.match(r'\| \*\*\[([^\]]+)\]\(index\.html#ch-([a-z-]+)\)\*\* \|', line)
            if m:
                current = m.group(2)
                if current not in reg.by_id or m.group(1) != getattr(reg.by_id[current], lang):
                    problems.append(f'page 43 ({lang}): the chapter row "{m.group(1)}" differs from the registry')
                continue
            m = re.match(r'\| \[[^\]]+\]\((\d\d)_[a-z0-9_]+\.html\) \| ', line)
            if m and current and m.group(1) in reg.by_num:
                num = m.group(1)
                if reg.by_num[num].chapter != current:
                    problems.append(f'page 43 ({lang}): lesson {num} stands under the wrong chapter')
                if order[num] <= last:
                    problems.append(f'page 43 ({lang}): lesson {num} is out of reading order')
                last = order[num]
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
        print(f'[{c.tier}] {head}: ' + ' · '.join(l.num for l in reg.lessons if l.chapter == c.id))
    print(len(reg.lessons), 'lessons,', sum(1 for c in reg.chapters if c.n), 'numbered chapters')
