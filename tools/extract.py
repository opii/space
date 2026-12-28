"""Copy the English and Serbian Markdown of every page into work/en/<stem>.md and work/sr/<stem>.md.

Edit the Markdown in work/, then run tools/build_pages.py to write it back into the HTML pages.
Usage: python3 tools/extract.py
"""
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
WORK = ROOT / 'work'
EN = re.compile(r'<script type="text/markdown" data-lang="en">\n(.*?)</script>', re.S)
SR = re.compile(r'<script type="text/markdown" data-lang="sr">\n(.*?)</script>', re.S)

for lang in ('en', 'sr'):
    (WORK / lang).mkdir(parents=True, exist_ok=True)
for f in sorted(ROOT.glob('*.html')):
    if '<meta name="space-redirect"' in f.read_text(encoding='utf-8'):   # a stub of tools/redirects.py
        continue
    text = f.read_text(encoding='utf-8')
    en = EN.search(text)
    assert en, f'{f.name}: no English Markdown block'
    (WORK / 'en' / f'{f.stem}.md').write_text(en.group(1), encoding='utf-8')
    sr = SR.search(text)
    if sr:
        (WORK / 'sr' / f'{f.stem}.md').write_text(sr.group(1), encoding='utf-8')
    print(f'{f.name:45s} en={len(en.group(1)):6d} sr={"yes" if sr else "--"}')
