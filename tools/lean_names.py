#!/usr/bin/env python3
"""Check the names of lean/SpaceLean that the pages quote in backticks.

    python3 tools/lean_names.py            every `Namespace.name` on a page exists; EN and SR quote the same names
    python3 tools/lean_names.py --pages    also the count of quoted names for every page
    python3 tools/lean_names.py --unused   also the theorems that no page quotes

A name counts when it is written with its namespace (`Thurston.heis_matrix`) or, for the files without a
namespace and for the theorems `RP_<key>` of the Reference Points, bare. A token `Namespace.x` whose namespace is one of ours but whose
name is not declared is an error: the page promises a theorem that Lean does not have.
"""
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from refpoints import lean_names   # noqa: E402
from registry import ROOT          # noqa: E402

TOKEN = re.compile(r'`([A-Za-z_][\w\'.₀-₉]*)`')


def quoted(text, names, spaces, bare):
    """(known names, unknown names of our namespaces) among the backticked tokens of a page."""
    text = re.sub(r'```.*?```', ' ', text, flags=re.S)
    good, bad = [], []
    for tok in TOKEN.findall(text):
        if tok in names:
            good.append(tok)
        elif tok in bare:
            good.append(bare[tok])
        elif '.' in tok and tok.split('.')[0] in spaces and not tok.endswith('.lean'):
            bad.append(tok)
    return good, bad


def main():
    names = lean_names()
    spaces = {n.split('.')[0] for n in names if '.' in n}
    bare = {n: n for n in names if '.' not in n}
    bare.update({n.split('.', 1)[1]: n for n in names if n.startswith('ReferencePoints.RP_')})
    last = {}
    for n in names:
        last.setdefault(n.rsplit('.', 1)[-1], []).append(n)
    for short, full in last.items():      # a bare name that only one declaration has (the Lean map writes them so)
        if len(full) == 1 and len(short) > 3:
            bare.setdefault(short, full[0])
    problems, used, rows = [], set(), []
    for en in sorted((ROOT / 'work' / 'en').glob('*.md')):
        sr = ROOT / 'work' / 'sr' / en.name
        g_en, b_en = quoted(en.read_text(encoding='utf-8'), names, spaces, bare)
        g_sr, b_sr = quoted(sr.read_text(encoding='utf-8'), names, spaces, bare) if sr.exists() else (g_en, [])
        for tok in sorted(set(b_en)):
            problems.append(f'{en.stem} (en): `{tok}` is not declared in lean/SpaceLean')
        for tok in sorted(set(b_sr) - set(b_en)):
            problems.append(f'{en.stem} (sr): `{tok}` is not declared in lean/SpaceLean')
        if sorted(g_en) != sorted(g_sr):
            diff = sorted(set(g_en) ^ set(g_sr)) or ['the same names, a different number of times']
            problems.append(f'{en.stem}: EN and SR quote different names: {", ".join(diff[:6])}')
        used.update(g_en)
        rows.append((en.stem, len(set(g_en))))
    if '--pages' in sys.argv:
        for stem, n in rows:
            print(f'{n:4d}  {stem}')
    theorems = [n for n in names if not n.startswith('ReferencePoints.')]
    unused = sorted(n for n in theorems if n not in used)
    if '--unused' in sys.argv:
        for n in unused:
            print('unused', n, f'({names[n]})')
    for p in problems:
        print('PROBLEM', p)
    none = [stem for stem, n in rows if n == 0]
    print(f'{len(names)} declared names, {len(used)} quoted on {len(rows) - len(none)} pages; '
          f'{len(unused)} quoted nowhere; {len(none)} pages quote none; {len(problems)} problem(s)')
    sys.exit(1 if problems else 0)


if __name__ == '__main__':
    main()
