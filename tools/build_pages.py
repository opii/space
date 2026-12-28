"""Rewrite every page into the slim bilingual template.

Markdown comes from <work>/en/<stem>.md and <work>/sr/<stem>.md (see tools/extract.py). The <title> of a page comes
from the registry in assets/site.js (the label of the lesson and the title of the book); a page that is not registered
yet keeps the <title> of its stub.
Usage: python3 tools/build_pages.py [repo_dir] [work_dir]   (defaults: repo root, <repo>/work)
"""
import html
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from registry import load, is_redirect   # noqa: E402

registry = load()
repo = pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT
sp = pathlib.Path(sys.argv[2]) if len(sys.argv) > 2 else ROOT / 'work'

TEMPLATE = """<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1.0">
    <title>{title}</title>
    <meta name="description" content="A bilingual textbook of differential geometry with physical applications, for students of mathematics.">
    <meta name="theme-color" content="#f7f6f2">
    <link rel="icon" href="assets/favicon.svg" type="image/svg+xml">

    <!-- Fonts (all three families include Cyrillic) -->
    <link rel="preconnect" href="https://fonts.googleapis.com">
    <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
    <link href="https://fonts.googleapis.com/css2?family=Inter:wght@400..700&family=JetBrains+Mono:wght@400;500&family=Source+Serif+4:ital,opsz,wght@0,8..60,400..700;1,8..60,400..700&display=swap" rel="stylesheet">

    <!-- KaTeX (math) + Marked (Markdown), pinned versions -->
    <link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.8/dist/katex.min.css">
    <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.8/dist/katex.min.js"></script>
    <script defer src="https://cdn.jsdelivr.net/npm/marked@15.0.12/marked.min.js"></script>

    <!-- Shared design system + page runtime (navigation, language switch, rendering) -->
    <link rel="stylesheet" href="assets/site.css">
    <script defer src="assets/site.js"></script>
</head>
<body data-page="{page}">
    <noscript><div class="noscript">This site needs JavaScript to render its Markdown and math. · Овај сајт захтева JavaScript за приказ текста и формула.</div></noscript>

<!-- ============================ ENGLISH ============================ -->
<script type="text/markdown" data-lang="en">
{en}</script>

{sr_block}</body>
</html>
"""

SR_BLOCK = """<!-- ======================= СРПСКИ (ћирилица) ======================= -->
<script type="text/markdown" data-lang="sr">
{sr}
</script>

"""

for f in sorted(repo.glob('*.html')):
    if is_redirect(f):                          # a stub of tools/redirects.py, not a lesson
        continue
    t = f.read_text(encoding='utf-8')
    en = (sp / 'en' / (f.stem + '.md')).read_text(encoding='utf-8')
    registered = registry.title_of(f.stem)
    title = html.escape(registered, quote=False) if registered else re.search(r'<title>(.*?)</title>', t, re.S).group(1)
    sr_path = sp / 'sr' / (f.stem + '.md')
    sr_block = ''
    if sr_path.exists():
        sr = sr_path.read_text(encoding='utf-8').rstrip()
        assert '</script' not in sr.lower(), f
        sr_block = SR_BLOCK.format(sr=sr)
    out = TEMPLATE.format(title=title, page=f.name, en=en, sr_block=sr_block)
    f.write_text(out, encoding='utf-8')
    print(f'{f.name:45s} en={len(en):6d} sr={"yes" if sr_block else "--"}')
