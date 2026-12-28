#!/usr/bin/env python3
"""Redirect stubs for the addresses of the old scheme (asked for by the owner on 2026-12-28).

Until 2026-12-28 the pages were NN_slug.html. For every pair old → new of tools/slug_map.json this script writes a
small file NN_slug.html in the repo root that sends the browser to slug.html, keeping ?lang=… and the fragment; an
old anchor of a Reference Point (#rp-53-2) becomes the new one (#rp-two-mirrors). A stub carries
<meta name="space-redirect" content="slug.html">, by which the other tools know it is not a lesson
(is_redirect in tools/registry.py).

    python3 tools/redirects.py            write the stubs
    python3 tools/redirects.py --check    fail if a stub is missing, stale, or points to a page that does not exist
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

STUB = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="space-redirect" content="{new}">
<meta name="robots" content="noindex">
<link rel="canonical" href="{new}">
<title>Moved to {new}</title>
<script>
(function () {{
    var rp = {rp};
    var hash = location.hash;
    if (rp[hash]) hash = rp[hash];
    location.replace('{new}' + location.search + hash);
}})();
</script>
<noscript><meta http-equiv="refresh" content="0; url={new}"></noscript>
</head>
<body>
<p>This page has moved: <a href="{new}">{new}</a>. Страница је премештена: <a href="{new}?lang=sr">{new}</a>.</p>
</body>
</html>
"""


def stubs():
    m = json.loads((ROOT / 'tools' / 'slug_map.json').read_text(encoding='utf-8'))
    out = {}
    for old, new in sorted(m['pages'].items()):
        rp = {'#rp-' + num.replace('.', '-'): '#' + v['anchor'].split('#')[1]
              for num, v in sorted(m['reference_points'].items()) if v['anchor'].split('#')[0] == new}
        out[old] = (new, STUB.format(new=new, rp=json.dumps(rp, sort_keys=True)))
    return out


def main():
    check = '--check' in sys.argv
    problems = []
    for old, (new, text) in stubs().items():
        if not (ROOT / new).exists():
            problems.append(f'{old}: the target {new} does not exist')
            continue
        f = ROOT / old
        if check:
            if not f.exists():
                problems.append(f'{old}: the stub is missing')
            elif f.read_text(encoding='utf-8') != text:
                problems.append(f'{old}: the stub is stale (run tools/redirects.py)')
        else:
            f.write_text(text, encoding='utf-8')
    print(f'{len(stubs())} redirect stubs {"checked" if check else "written"}: {len(problems)} problem(s)')
    for p in problems:
        print('  ' + p)
    sys.exit(1 if problems else 0)


if __name__ == '__main__':
    main()
