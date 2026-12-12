"""Links from the site to Lean's Mathlib library, checked against the installed Mathlib (lean/).

  python3 tools/lean_links.py --url NAME [NAME ...]   print the documentation link of each Mathlib name
  python3 tools/lean_links.py                         check every Mathlib link in work/en and work/sr
  python3 tools/lean_links.py --live                  the same links against the live online documentation

A link has the form [`Name`](https://leanprover-community.github.io/mathlib4_docs/Path/To/Module.html#Name);
the check fails if the name is not in Mathlib or the link points to the wrong module.
Needs `lean/` set up (see CLAUDE.md, section Lean); elan's `lake` is looked up in ~/.elan/bin.
"""
import os, pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
LEAN = ROOT / 'lean'
DOCS = 'https://leanprover-community.github.io/mathlib4_docs/'
LINK = re.compile(r'\[`([^`]+)`\]\((' + re.escape(DOCS) + r')([^)#]+)\.html#([^)]+)\)')


def lookup(names):
    """name -> (module, kind) or None, from the installed Mathlib."""
    with tempfile.NamedTemporaryFile('w', suffix='.txt', delete=False) as fh:
        fh.write('\n'.join(names))
    env = dict(os.environ, NAMES_FILE=fh.name, PATH=f"{pathlib.Path.home() / '.elan' / 'bin'}:{os.environ['PATH']}")
    out = subprocess.run(['lake', 'env', 'lean', 'scripts/DocLinks.lean'], cwd=LEAN, env=env,
                         capture_output=True, text=True, check=True).stdout
    os.unlink(fh.name)
    found = {}
    for line in out.splitlines():
        parts = line.split('\t')
        if len(parts) >= 2:
            found[parts[0]] = None if parts[1] == 'MISSING' else (parts[1], parts[2] if len(parts) > 2 else '')
    return found


def url(name, module):
    return f"{DOCS}{module.replace('.', '/')}.html#{name}"


if __name__ == '__main__':
    if sys.argv[1:2] == ['--url']:
        for name, hit in lookup(sys.argv[2:]).items():
            print(f'[`{name}`]({url(name, hit[0])})' if hit else f'MISSING {name}')
        sys.exit(0)
    links = []
    for lang in ('en', 'sr'):
        for md in sorted((ROOT / 'work' / lang).glob('*.md')):
            for m in LINK.finditer(md.read_text(encoding='utf-8')):
                links.append((f'{lang}/{md.name}', m.group(1), m.group(3), m.group(4)))
    if sys.argv[1:2] == ['--live']:
        # check against the live documentation (built from Mathlib master), which is what readers open
        import urllib.request
        pages, bad = {}, 0
        for where, name, path, anchor in links:
            if path not in pages:
                try:
                    pages[path] = urllib.request.urlopen(f'{DOCS}{path}.html', timeout=30).read().decode('utf-8', 'replace')
                except Exception as exc:  # noqa: BLE001
                    pages[path] = ''
                    print(f'cannot fetch {DOCS}{path}.html: {exc}')
            if f'id="{anchor}"' not in pages[path]:
                print(f'{where}: `{name}` has no anchor in the live docs ({path})'); bad += 1
        print(f'{len(links)} Mathlib links, {len(pages)} documentation pages fetched, {bad} problems (live)')
        sys.exit(1 if bad else 0)
    found = lookup(sorted({l[1] for l in links}))
    bad = 0
    for where, name, path, anchor in links:
        hit = found.get(name)
        if hit is None:
            print(f'{where}: `{name}` is not in Mathlib'); bad += 1
        elif path != hit[0].replace('.', '/') or anchor != name:
            print(f'{where}: `{name}` should link to {url(name, hit[0])}'); bad += 1
    print(f'{len(links)} Mathlib links, {len({l[1] for l in links})} names, {bad} problems')
    sys.exit(1 if bad else 0)
