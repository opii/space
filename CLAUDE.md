# space — guide for agents working on this site

## What this project is
**space** is a static, bilingual (English + Serbian Cyrillic) study site that visualizes abstract mathematics — taken
from nature or from pure abstraction — together with its bridges to physics and to software (example of the spirit:
the Hilbert curve on the sphere behind Google's S2 library, and through it Google Maps). The owner writes in Serbian
(Latin script, informal); answer in Serbian. The owner likes light, modern UI and dislikes dark "neon" designs.

## Site architecture
- One HTML file per page, `NN_slug.html`. The content is Markdown inside
  `<script type="text/markdown" data-lang="en">` and `<script type="text/markdown" data-lang="sr">`.
  **English is the source of truth; Serbian is a line-for-line translation.** A page without an `sr` block falls back to
  English with a notice.
- `assets/site.js` holds the registry: `PARTS` and `CHAPTERS` (reading order, emoji, hue, labels and search keywords in
  both languages), all UI strings, and the renderer. `assets/site.css` holds the design.
- Renderer: marked **15.0.12** (pinned) + KaTeX **0.16.8**. `$…$` / `$$…$$` math and whole `<svg>…</svg>` blocks are
  parked before marked runs, so Markdown never touches them. Put every `$$` block on its own line(s) with a blank line
  before and after. Never use `$` for currency without checking the page still renders.
- Parts: **I** Geometry, Topology & Physics · **II** AI & Deep Learning · **III** Quantum Mechanics: a mathematical guide
  (Gustafson & Sigal) · **IV** Differential Geometry: Curves & Surfaces (Pinkall & Gross, Open Access CC BY 4.0) ·
  **V** Bridges: Connections & Applications (pages that connect the other parts) · **VI** Euclidean & Hyperbolic
  Geometry (a guided reading of Zoran Lučić, *Euklidska i hiperbolička geometrija*, 2nd ed., Total Design & Matematički
  fakultet, Beograd 1997; nav line `> 🧭 **Part VI · Euclidean & Hyperbolic Geometry** — …`, hub `51_ehg_map.html`).
  Each part has a hub/map page. In English text use English terms; give a Serbian term of the book once, in italics
  (*orisfera*), never as code.
- Do not commit copyrighted books or PDFs (a `books/` folder was removed from history on purpose). The owner keeps
  reference books locally in `books /` (the folder name ends in a space); `.gitignore` excludes it and every `*.pdf`.
  Use them only as sources: paraphrase, cite, never copy text or figures. The Lučić PDF is a scan: PDF page = book
  page + 14 (e.g. §26 starts on book p. 204 = PDF p. 218); check the printed page number, and render pages with
  `pdftoppm -r 90 -f N -l M -png`.

## Writing style — the owner's explicit wishes
1. **Formulas are the backbone.** Every key definition, equation and theorem appears in display math with its
   hypotheses, followed by one or two plain sentences saying what it means, and a symbol list
   (`> 📌 **Parameter Index**:`) where useful. Not "for dummies" — but an average educated reader must be able to follow.
2. **Short, precise hints.** The owner especially likes `> 💡 **Intuition**: …` boxes that unlock one idea in one or two
   sentences ("a closed form integrated over a boundary only sees the special points", "the missing wedge is the
   curvature"). Keep them short, concrete and correct; use them generously.
3. **Worked examples** with concrete numbers and a sanity check (`> 💡 **Worked example**: …`).
4. **Exercises with solutions** in every page: a `## 🧪 … Check Your Understanding` section of 5–6 short questions, each
   followed by its solution in *italics*; prefer small computations over yes/no questions.
5. **Name the methods** (Feshbach–Schur, stationary phase, argument principle, …) and say why they work.
6. **Keep it simple and visual:** one vivid example per idea (circle, sphere, torus, catenoid, pendulum, qubit …);
   about 3,000–4,000 English words per page.
7. **No English words inside math.** Use symbols in formulas and explain in prose, so that EN and SR math are identical
   (e.g. write $Z(\omega) - P(\omega)$, not `\#\text{zeros}`).
8. **Accuracy first:** verify every name, date and number; never invent quotes or citations; flag book errata in a short
   note. Current events (e.g. unconfirmed proofs) go into a dated, neutral, sourced status box.
9. Do not rewrite existing chapter content unasked; fix only what the owner asked for and report other issues.
10. **Cross-link:** link related pages inside the text and add back-links at the end of the related pages
    (`> 🔗 …` or `> ➕ …` blockquote line, in EN and SR).

## Page template
```
# <emoji> <Title>

> 🧭 **Part … · …** — one line about the page. Start at the [map …](<hub>.html).

<2–4 sentence opening>

## 🧰 0. Math You Will Meet Here
* **<tool>**: one line …

---

## <emoji> 1. <Section>
### A. …      (Serbian uses А., Б., В., Г., Д., Ђ., Е., Ж., З., И.)
…
## 📊 n. Summary Table
| Concept | Formula | Meaning |
## 🧪 n+1. Check Your Understanding
* Question? — *Solution.*

> 🔗 **Connections on this site**: [Page](file.html) · …
```

## Figures
- **Computed SVG** (no hand-guessed shapes): a short Python script computes all coordinates and writes the SVG (English
  and Serbian labels). Keep every figure script in `figures/` (`python3 figures/<script>.py <out_dir>`), so figures can be
  regenerated later. Style, exactly:
  `<div style="text-align: center; margin: 2rem 0;">` + `<svg viewBox="0 0 540 320" width="480" height="285"
  xmlns="http://www.w3.org/2000/svg" style="background:#050811; border-radius:20px; border:2px solid
  rgba(56,189,248,0.3); box-shadow: 0 10px 30px rgba(0,0,0,0.5);">` … `</svg>` + `</div>`. Text: `font-family="'Inter',
  sans-serif"`; light colours (#38bdf8, #f472b6, #fbbf24, #a855f7, #e2e8f0, #94a3b8). No blank lines inside the SVG.
  Every label must stay inside the viewBox (checked automatically). The Serbian SVG is identical except the text
  between `<text>` tags.
- **ASCII diagrams** in code blocks: generate them with a script so that box/arrow characters sit in exact columns; check
  with `tools/boxcheck.py`.

## Serbian translation rules
Cyrillic, ekavian, standard university terminology. Same Markdown structure **line for line** (headings, list items,
blockquote lines, table rows, blank lines); math **byte-identical**; `###` letters in Cyrillic; names transcribed with
the original in parentheses at first mention (Риман (Riemann)); quotation marks „…“; paper/book titles stay in Latin
script; decimal comma in prose, never inside math. Do not add or drop sentences — merge any extra explanation into an
existing line.

## Adding a page — checklist
1. Write `work/en/NN_slug.md` and `work/sr/NN_slug.md` (see Tools), plus the figure script in `figures/`.
2. Create the HTML page: a stub `NN_slug.html` containing `<title>Geometry, Flow & Topology Suite - Title</title>`,
   then `python3 tools/build_pages.py` wraps the Markdown into the shared template.
3. Register it in `assets/site.js` → `CHAPTERS` (file, part, emoji, hue, en/sr label, en/sr keys) at the right place
   in the reading order.
4. Add it to the master plan (`index`: EN and SR) and to its part's hub page. For a Part V bridge, also add a row to the
   table on `43_bridges_map.html` and an entry to `BRIDGES` in `figures/43_bridges_graph.py`; that script counts the
   bridge's links to Parts I–IV, so re-run it and replace the hub's figure (its "Connects" column should match).
5. Add back-links from related pages (EN and SR).
6. Add the page's 🔷 In-Lean box (section "Lean and Mathlib" below) and run `python3 tools/lean_links.py`.
7. Validate (below) and look at every new figure.

## Tools (`tools/`)
One-time setup: `cd tools && npm install` (katex, playwright-core; Chrome expected at `/usr/bin/google-chrome`).
- `python3 tools/extract.py` — copy the EN/SR Markdown of every page into `work/en/*.md` and `work/sr/*.md`.
- `python3 tools/build_pages.py` — rebuild every HTML page from `work/` (keeps each page's `<title>`).
- `node tools/check_sr.mjs --all` (or page stems) — EN/SR structure parity, identical math, KaTeX rendering.
- `node tools/katex_en.mjs work/en/<stem>.md` — KaTeX check of one Markdown file.
- `python3 tools/boxcheck.py work/en/*.md work/sr/*.md` — ASCII box alignment.
- `python3 -m http.server 47321 --bind 127.0.0.1` (repo root) and `node tools/render_check.mjs` — headless Chrome over
  all pages × both languages: console and KaTeX errors, raw `$`, SVG labels inside the viewBox, mobile overflow at 390 px.
`work/` and `tools/node_modules/` are git-ignored.

## Lean and Mathlib (`lean/`)
The owner wants Lean to **connect related concepts**: each concept is a precise definition, and each connection is a
theorem that a computer checks. Where Mathlib stops, say so plainly; abstraction sometimes runs ahead of the tool.
- **Setup**, one time, about 8 GB: install elan (`curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh
  -sSf | sh -s -- -y --default-toolchain none`), then `cd lean && lake exe cache get && lake build`.
  `lean/.lake/` is git-ignored. `lake` lives in `~/.elan/bin`.
- **`lean/SpaceLean/*.lean`**: small verified statements used on the pages (`twelve_pentagons`, `steiner_shorter`,
  `coinFisher_eq`, …). `lake build` must pass. Link them as
  `https://github.com/opii/space/blob/main/lean/SpaceLean/<File>.lean`.
- **`lean/scripts/ConceptGraph.lean`**: walks Mathlib's definitions and prints which concept is built on which (stored in
  `figures/data/49_concept_edges.txt`; `python3 figures/49_concept_graph.py <out> --refresh` reruns it).
- **`python3 tools/lean_links.py --url Name …`**: prints the Mathlib documentation link of each name. Never type such a
  link by hand. `python3 tools/lean_links.py` without arguments checks every Mathlib link in `work/` against the
  installed Mathlib (the name exists, the module is right); `--live` checks the same links against the online
  documentation, which follows Mathlib master and is what readers open.
- **🔷 box**: every chapter page (not the hubs) ends, just above its `> 🔗`/`> ➕` lines, with one line per language:
  `> 🔷 **In Lean**: <1–3 Mathlib links with plain glosses>. Not yet in Mathlib: <…>. See the [Lean map](49_lean_concept_map.html).`
  The Serbian version is `> 🔷 **У Lean-у**: … Још није у Mathlib-у: … Погледајте [мапу Lean-а](49_lean_concept_map.html).`
  Write "not yet in Mathlib" only after grepping `lean/.lake/packages/mathlib/Mathlib`. Mathlib grows fast, so recheck
  the boxes when you update Mathlib (`lake update`, then `lake exe cache get`).
- **`python3 tools/mathlib_watch.py`**: the state of the Mathlib pull requests the site is waiting for (curvature
  tensor, Christoffel symbols, geodesics and the exponential map, Ehresmann connections, principal bundles with a
  connection, Lorentzian metrics, Frenet–Serret), whether master already has them, and which pages' 🔷 boxes still
  say "not yet". Add a topic to `WATCH` in the script when a new gap appears. Also recheck section 4 of page 49,
  which lists the gaps in prose.

## Git
Commit and push **only when the owner asks**. Branch `main` → `origin` (`github.com:opii/space`). End commit messages
with the attribution line the session provides.
