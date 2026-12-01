# Report ASCII-art box lines whose right border column disagrees with neighbours.
import re, sys, pathlib, unicodedata
def width(s): return sum(0 if unicodedata.combining(c) else 2 if unicodedata.east_asian_width(c) in 'WF' else 1 for c in s)
for f in sys.argv[1:]:
    lines = pathlib.Path(f).read_text(encoding='utf-8').split('\n')
    inb = False; block = []; start = 0
    for i, l in enumerate(lines):
        if l.startswith('```'):
            if inb:
                # check right-edge columns of lines that end with a box char
                ends = [(start + j + 1, width(x.rstrip()), x.rstrip()[-1]) for j, x in enumerate(block) if x.rstrip() and x.rstrip()[-1] in '│┐┘┤║╗╝']
                # group consecutive lines ending with box char; flag those that differ from the mode of their group
                from collections import Counter
                if ends:
                    groups = []; g = [ends[0]]
                    for e in ends[1:]:
                        if e[0] == g[-1][0] + 1: g.append(e)
                        else: groups.append(g); g = [e]
                    groups.append(g)
                    for g in groups:
                        if len(g) < 3: continue
                        mode = Counter(w for _, w, _ in g).most_common(1)[0][0]
                        for ln, w, c in g:
                            if w != mode: print(f'{pathlib.Path(f).name}:{ln}: right edge col {w} (block mode {mode})')
                block = []
            else:
                start = i + 1
            inb = not inb
            continue
        if inb: block.append(l)
