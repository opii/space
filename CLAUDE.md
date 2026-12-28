# space — guide for agents working on this site

## What this project is
**space** is a static, bilingual (English + Serbian Cyrillic) textbook, **"Differential Geometry with Physical
Applications" / „Диференцијална геометрија са физичким применама“**, written for students of mathematics: a spine of
pure mathematics (axioms and mirrors, curves and surfaces, topology, connections and curvature, model geometries,
projective and spinor geometry, variational and spectral tools), then the physics that hangs on it (mechanics,
relativity, quantum mechanics, fields), and software where it is the same mathematics (example of the spirit: the
Hilbert curve on the sphere behind Google's S2 library, and through it Google Maps). There is no AI or machine-learning
material: the owner had it removed on 2026-12-27; do not add any. The owner writes in Serbian (Latin script,
informal); answer in Serbian. The owner likes light, modern UI and dislikes dark "neon" designs.

## Site architecture
- One HTML file per page, `NN_slug.html`. The content is Markdown inside
  `<script type="text/markdown" data-lang="en">` and `<script type="text/markdown" data-lang="sr">`.
  **English is the source of truth; Serbian is a line-for-line translation.** A page without an `sr` block falls back to
  English with a notice.
- `assets/site.js` holds the registry: `TIERS` (Part One, the Bridge, Part Two, the appendices), `CHAPTERS` (id, tier,
  title in both languages) and `LESSONS` (one entry per page: file, chapter, emoji, hue, labels and search keywords in
  both languages). The reading order is the order of `CHAPTERS`, then the order of `LESSONS` inside a chapter; chapter
  numbers are computed from it, never typed. The same file holds all UI strings and the renderer; `assets/site.css`
  holds the design. `tools/registry.py` reads the registry for the Python tools.
- Renderer: marked **15.0.12** (pinned) + KaTeX **0.16.8**. `$…$` / `$$…$$` math and whole `<svg>…</svg>` blocks are
  parked before marked runs, so Markdown never touches them. Put every `$$` block on its own line(s) with a blank line
  before and after. Never use `$` for currency without checking the page still renders.
- The book has two parts and a bridge between them: see "Textbook architecture" below. The home page draws every
  chapter under the anchor `#ch-<id>` (`index.html#ch-connections`); the 🧭 line of a lesson links there, and so does
  the chapter label above its title. The old parts I–VI are gone: nothing in the text says "Part IV" any more.
- Three chapters are guided readings of books: Zoran Lučić, *Euklidska i hiperbolička geometrija*, 2nd ed., Total Design
  & Matematički fakultet, Beograd 1997 (hub `51_ehg_map.html`); Pinkall & Gross, *Differential Geometry: From Elastic
  Curves to Willmore Surfaces* (Open Access, CC BY 4.0; hub `31_dg_map.html`); Gustafson & Sigal, *Mathematical Concepts
  of Quantum Mechanics* (hub `20_qm_map.html`). In English text use English terms; give a Serbian term of the book once,
  in italics (*orisfera*), never as code.
- Do not commit copyrighted books or PDFs (a `books/` folder was removed from history on purpose). The owner keeps
  reference books locally in `books /` (the folder name ends in a space); `.gitignore` excludes it and every `*.pdf`.
  Use them only as sources: paraphrase, cite, never copy text or figures. The Lučić PDF is a scan: PDF page = book
  page + 14 (e.g. §26 starts on book p. 204 = PDF p. 218); check the printed page number, and render pages with
  `pdftoppm -r 90 -f N -l M -png`.

## Textbook architecture (approved by the owner on 2026-12-27)
Three levels: **part** (the mathematical spine; the physical applications) → **chapter** → **lesson** (one page).
- File names never change. The number `NN` of `NN_slug.html` is the lesson's permanent name ("page 61" in the text) and
  says nothing about the reading order. Numbers 04 and 16 are retired (the AI pages); new lessons get 64 and up (72 is the last one used).
- Reading order and grouping live only in the registry (`assets/site.js`). Markdown never contains a chapter number:
  name a chapter by its title, with a link.
- Words: a **lesson** is a page of the site and is cited as "page 61" („страница 61“); a **chapter** of the course is
  „глава“; a chapter of one of the three source books is "book chapter" in English and „поглавље“ in Serbian.
- No page is split. A page with both mathematics and physics sits where its centre of gravity is; in the spine its
  physics sections are short previews of the applications, and its Reference Points (below) stand at the seam.

| Chapter | Lessons in reading order |
| :--- | :--- |
| **Part One · The mathematical spine** | |
| 1 · Foundations: absolute geometry from mirrors (Lučić) | 51 map · 52 · 53 · 54 · 55 · 64 · 02 |
| 2 · Curves and surfaces (Pinkall & Gross) | 31 map · 32 · 33 · 34 · 48 · 35 · 03 · 36 · 06 · 37 · 46 |
| 3 · Topology, dimension and space-filling curves | 10 · 09 · 05 · 44 |
| 4 · Connections, torsion and curvature | 65 · 38 · 59 · 50 · 66 |
| 5 · The exponential map, the ε-ball and model geometries | 56 · 58 · 47 · 07 · 08 · 67 |
| 6 · Projective, complex and spinor geometry | 41 · 39 · 40 · 42 · 57 |
| 7 · The variational and spectral toolkit | 68 · 69 · 72 · 70 · 71 · 30 · 45 |
| **The Bridge** | 43 (the map of Reference Points) |
| **Part Two · Physical applications** | |
| 8 · Classical mechanics: forces as curvature | 17 · 18 · 63 |
| 9 · Special and general relativity | 61 · 11 · 12 |
| 10 · Quantum mechanics (Gustafson & Sigal) | 20 map · 21 · 22 · 23 · 13 · 19 · 24 · 25 · 26 · 27 · 28 |
| 11 · Fields, gauge forces and quantum gravity | 29 · 60 · 62 · 14 |
| **Appendices** | 49 (Lean map) · 15 (Fields Medal) |

Lessons **65** (manifolds and forms), **66** (bundles with a connection) and **67** (Lorentzian geometry) were written on 2026-12-28.
Lessons 70 and 71 (the logarithm; primes and congruences) were asked for by the owner on 2026-12-28; the plan is in
`work/p7/plan_books_lean.md`.
Lesson **64**, curves and surfaces from mirrors (pencils give epicycles, bundles give epispheres; Lučić §17, §19, §21,
§25, §32), is one the owner cares about in particular. Chapter 3 (topology, dimension, Sierpiński, the Hilbert curve
behind S2) is mathematics the owner wants kept, connected and improved.

## Reference Points (⚓)
A **Reference Point** (Serbian: „Ослонац“) is a named mathematical statement of the spine, with its hypotheses, on
which one physical law hangs directly. It lives in the mathematical lesson, at the seam to physics; the application
lessons cite it by number.
- **Number** `NN.k`: the permanent number of its home page, then its order on that page. Numbers are only added, never
  reused or renumbered. **Anchor**: `#rp-NN-k`.
- **In the home lesson**, one blockquote (Serbian line for line, math identical): the head with the statement and its
  hypotheses, display math on its own `> $$…$$` line between `>` lines, and a last line with the proof, the Lean status
  and the readers. Every paragraph of the block is one line of the source:
  ```
  > ⚓ **Reference Point 53.2 · Two mirrors make a motion.** Let $a$, $b$ be lines of an absolute plane. … If $a$ and $b$ meet at $O$ under the oriented angle $\varphi$ from $a$ to $b$, it is the rotation about $O$ by $2\varphi$; …
  >
  > $$\mathcal{S}_b\,\mathcal{S}_a = \mathcal{R}_{O,\,2\varphi}, \qquad \mathcal{S}_b\,\mathcal{S}_a = \mathcal{T}_{\overrightarrow{AC}}, \quad AC = 2\,AB$$
  >
  > *Proof*: Lučić, §15 (pp. 116–117), §16 and §31. *Lean, formula*: [`RP_53_2`](https://github.com/opii/space/blob/main/lean/SpaceLean/ReferencePoints.lean) checks the computation in three models: `Reflections.reflMat_mul` (…), … *Physics reads it as*: a spinor turns by half the angle of the rotation ([57](57_….html), §2); … a Lorentz boost is a pair of mirrors in the space of velocities ([61](61_….html), §1).
  ```
  Serbian: `> ⚓ **Ослонац 53.2 · Два огледала чине кретање.** … *Доказ*: … *Lean, формула*: … *Физика га чита као*: …`
- **In an application lesson**: under the nav line, after one blank line,
  `> ⚓ **Rests on**: [RP 53.2 · Two mirrors make a motion](53_….html#rp-53-2) · …`
  (Serbian `> ⚓ **Ослања се на**: [ослонац 53.2 · Два огледала чине кретање](53_….html#rp-53-2) · …`), and at the place
  of use `… by [RP 55.1](55_….html#rp-55-1) the rotation is the defect …` (Serbian `… по [ослонцу 55.1](…) …`; the
  cases ослонац, ослонца, ослонцу, ослонцем are recognized).
- **Lean status**, stated in every block without embellishment: *Lean* (the statement is proved in
  `SpaceLean/<File>.lean`), *Lean, formula* (Lean checks the computation; the geometric theorem behind it is cited from
  a book), or *not formalized* (a precise lemma with its source and what Mathlib lacks; add the topic to
  `tools/mathlib_watch.py`). Serbian: *Lean*, *Lean, формула*, *није формализовано*. A block with one of the first two
  links its theorem as ``[`RP_NN_k`](https://github.com/opii/space/blob/main/lean/SpaceLean/ReferencePoints.lean)``;
  other names of `lean/SpaceLean` stand in backticks with their namespace (`Transport.latitude_transport`), bare for
  the files without a namespace (`jacobi_sphere` of `Comparison.lean`; also Information, Exp, Cauchy, Zeta, Pentagons,
  SoapFilms, Definitions). Cite a book only as far as it was checked (a chapter, if the item number is not confirmed).
- **Machinery**:
  - the renderer (`enhance` in `assets/site.js`) gives a block the class `refpoint` and the id `rp-NN-k`, and every
    other `> ⚓` line the class `rests-on`; the styles are in `assets/site.css`;
  - `lean/SpaceLean/ReferencePoints.lean` has one theorem `RP_NN_k` for every Lean-backed Reference Point, proved from
    the lemmas of the other files (a companion is named `RP_NN_k_<what>`), so `lake build` checks the list in one place;
  - `python3 tools/refpoints.py` checks the network: numbers, EN/SR parity, one status per block, the Lean names,
    anchors and citation texts, and that every lesson a block names under "Physics reads it as" cites the block back.
    `--strict` also demands a "Rests on" line in every lesson of Part Two (the goal of phase 9). `--update` rewrites
    the two generated tables: the Reference Points with their readers on page 43 and with their theorems on page 49
    (§3.M; the lemmas are read from the proofs in `ReferencePoints.lean`);
  - `python3 figures/43_refpoints_graph.py --update` redraws the figure of page 43 (Reference Points on the left, the
    chapters of Part Two that cite them on the right). The Bridge and the appendices are maps of the Reference Points:
    their citations are checked but not counted as readers.
- **Adding a Reference Point**: write the block in the home lesson (EN and SR); add `RP_NN_k` to `ReferencePoints.lean`,
  or state *not formalized*; cite it at the place of use in every lesson the block names, and in their "Rests on"
  lines; then `lake build`, `python3 tools/refpoints.py --update`, `python3 figures/43_refpoints_graph.py --update`
  and `python3 figures/43_bridges_graph.py --update`.
- The twenty-nine so far, in reading order: 53.1, 53.2, 55.1, 64.1, 64.2, 02.1, 02.2, 35.1, 06.1, 06.2, 10.1, 05.1,
  44.1, 65.1, 59.1, 50.1, 66.1, 56.1, 56.2, 08.1, 67.1, 68.1, 69.1, 72.1, 70.1, 30.1, 30.3, 30.4, 30.2
  (`python3 tools/refpoints.py` prints them with their readers).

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
9. Do not rewrite existing chapter content unasked; fix only what the owner asked for and report other issues. (The
   rewrites the owner has asked for are listed in the roadmap below.)
10. **Cross-link:** link related pages inside the text and add back-links at the end of the related pages
    (`> 🔗 …` or `> ➕ …` blockquote line, in EN and SR).
11. **Lesson standard.** A lesson is finished when it follows the page template, has about 3,000–4,000 English words,
    states its definitions and theorems in display math with hypotheses, carries its Reference Points or cites them,
    has at least three computed examples with a sanity check, 5–6 exercises with solutions, a computed figure and the
    🔷 box, and its Serbian text matches line for line. When an old page is rewritten: keep its topic, figures, stories
    and correct formulas; write the text anew; verify every name, date and number, and remove (and report) what cannot
    be confirmed.

## Page template
```
# <emoji> <Title>

> 🧭 **[<Chapter title>](index.html#ch-<id>)** — one line about the page. (A lesson of a guided reading adds:
  Start at the [map of the book](<hub>.html).)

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
2. Register it in `assets/site.js` → `LESSONS` (file, chapter, emoji, hue, en/sr label, en/sr keys) at the right place
   in the reading order of its chapter; the emoji must not repeat one that another lesson has.
3. Create the HTML page: a stub `NN_slug.html` (`<html><head><title>x</title></head><body></body></html>` is enough),
   then `python3 tools/build_pages.py` wraps the Markdown into the shared template and takes the `<title>` from the
   registry.
4. Add its number to its chapter's row in the course plan (`index`, EN and SR) and to its chapter's hub page, if the
   chapter has one. A lesson that crosses chapters also gets a row in the table of crossing lessons on
   `43_bridges_map.html`, under its chapter. The figure and the table of link counts on that page are computed: run
   `python3 figures/43_bridges_graph.py --update` after the links between the two parts change.
   `python3 tools/registry.py --check` compares the plan, the 🧭 lines and page 43 with the registry.
   A lesson of Part Two gets its `> ⚓ **Rests on**` line and cites its Reference Points at the place of use; a lesson
   of the spine states its own (section "Reference Points"). Then `python3 tools/refpoints.py --update` and
   `python3 figures/43_refpoints_graph.py --update`.
5. Add back-links from related pages (EN and SR).
6. Add the page's 🔷 In-Lean box (section "Lean and Mathlib" below) and run `python3 tools/lean_links.py`.
7. Validate (below) and look at every new figure.

## Tools (`tools/`)
One-time setup: `cd tools && npm install` (katex, playwright-core; Chrome expected at `/usr/bin/google-chrome`).
- `python3 tools/extract.py` — copy the EN/SR Markdown of every page into `work/en/*.md` and `work/sr/*.md`.
- `python3 tools/build_pages.py` — rebuild every HTML page from `work/` (the `<title>` comes from the registry).
- `python3 tools/registry.py` — print the table of contents from the registry; with `--check`, compare the pages with
  it (every page registered once, the course plan, the 🧭 lines, the table on page 43).
- `python3 tools/refpoints.py` — the Reference Points and who cites them, then every problem found; `--strict`,
  `--update` (section "Reference Points").
- `python3 tools/lean_names.py` — every name of `lean/SpaceLean` that a page quotes in backticks with its namespace
  exists, and EN and SR quote the same names; `--pages` counts them per page, `--unused` lists the theorems that no
  page quotes. New parts name their Lean theorems in the running text, right after the statement they check.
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
  `https://github.com/opii/space/blob/main/lean/SpaceLean/<File>.lean`. `ReferencePoints.lean` restates the Reference
  Points (one theorem `RP_NN_k` each). A new file is imported in `lean/SpaceLean.lean` and gets its section on page 49
  (§3), where the number of files and the date of the last check are stated.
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
  connection, Lorentzian metrics, Frenet–Serret, the models of the hyperbolic plane, planar graphs, the box-counting
  dimension, the Euler–Lagrange equations and Noether's theorem, the Legendre transform, Poisson brackets and
  symplectic manifolds, left-invariant metrics on Lie groups, the Ricci tensor and the Ricci flow, the Jordan normal form and Schur's triangular form, the determinant of the exponential of a matrix, the winding number and the residue theorem, the logarithm of a matrix, Mertens' theorems and the logarithmic integral, Kähler and Calabi–Yau manifolds with their Chern classes, differential forms on manifolds with Stokes' theorem and de Rham cohomology, holonomy, Lyapunov stability), whether master already has them, and which pages' 🔷 boxes still say "not yet". Add a topic
  to `WATCH` in the script when a new gap appears. Also recheck section 4 of page 49, which lists the gaps in prose.

## Roadmap of the reorganization
The owner approved the plan on 2026-12-27. Every phase ends with the full validation (Tools, above); update this table
at the end of each phase, and commit or push only when the owner asks.

| Phase | What | Status |
| :--- | :--- | :--- |
| 0 | This file: architecture, Reference Points, lesson standard | done 2026-12-27 |
| 1 | AI removed: pages 04 and 16 deleted; page 47 kept as pure statistics (no Adam, no K-FAC, no embeddings; §5 is Fisher scoring); links, index, hub 43 and its figure cleaned | done 2026-12-27 |
| 2 | Registry and interface by parts and chapters (`TIERS`, `CHAPTERS`, `LESSONS`, `tools/registry.py`); nav lines name the chapter; "Part IV" and the like left the text; index rewritten as the course plan; hubs 20, 31, 51 aligned; page 43 is the Bridge (links between the two parts, computed); new title everywhere | done 2026-12-27 |
| 3 | Reference Points: renderer, `tools/refpoints.py`, `ReferencePoints.lean`, the ten flagship ones (53.1, 53.2, 55.1, 30.1, 30.2, 35.1, 56.1, 56.2, 59.1, 50.1) with their citations and nine "Rests on" lines, page 43 as their map, page 49 §3.M | done 2026-12-27 |
| 4 | Lučić: new lesson 64 (epicycles and epispheres; RP 64.1, 64.2; `Epicycles.lean`) and the rewrite of 02 (four maps of the hyperbolic plane, the motions as matrices of determinant one, Escher's equidistant curves; RP 02.1, 02.2; `Models.lean`; icon 🔮) | done 2026-12-27 |
| 5 | Topology: rewrites of 10 (quotients, connected sums, the classification of surfaces, covers, embeddings and immersions; RP 10.1; `Surfaces.lean`), 09 (Euler's count, five colours, the status of four, Heawood's bound, seven colours on the torus) and 05 (similarity and Hausdorff dimension, Cantor, Koch, Sierpiński, the Hölder bound; RP 05.1; `Dimension.lean`; icon ❄️); page 44 connected (RP 44.1, the Hilbert curve on grids) | done 2026-12-27 |
| 6 | Rewrites of first priority: 03 (the tractrix, the pseudosphere and pursuit; `Pursuit.lean`), 06 (area is defect: triangles, polygons and closed surfaces; RP 06.1, 06.2; `GaussBonnet.lean`), 17 (the action and its equation, Noether's theorem, the double pendulum, the rigid body and the top; RP 30.3; `Lagrange.lean`), 18 (the Legendre transformation, the symplectic form, Liouville's theorem, Poisson brackets and the fences of quantization; RP 30.4; `Hamilton.lean`; icon 🌊) and 11 (Einstein's equation, Schwarzschild's solution from one differential equation, orbits, light, tides and Kerr's black hole; `Schwarzschild.lean`, the second part of `Kerr.lean`; icon 🕳️); page 38 defines torsion (§3.F) | done 2026-12-27 |
| 7 | Other rewrites: 13, 19, 12, 07, 08, 14, 15; pages 39–42 get short hints and one computed example each | done 2026-12-28; 12 done 2026-12-27 (circular orbits of Kerr and the energy of the last stable one, the computed iron line, pulsar timing and the plane of two masses, the geodetic turn; third part of `Kerr.lean`), 13 done 2026-12-27 (the Thomas half from the triangle of velocities, the spin–orbit term from Dirac's equation as a Schur complement, the fine structure of hydrogen in numbers; `FineStructure.lean`; icon 🧲) and 19 done 2026-12-27 (identical particles as mirrors of the space of configurations, the two steps of Born and Oppenheimer on the hydrogen molecular ion in numbers, the fourth root, isotopes, the atom as the smallest molecule; `Molecule.lean`; icon ⚗️) and 07 done 2026-12-27 (the definition of a model geometry, the sorting by the stabilizer, Nil and Sol in numbers by the frame method, torus bundles by the trace, the right-angled dodecahedron; `Thurston.lean`; icon 🎱) and 08 done 2026-12-27 (the Ricci flow computed on the eight geometries, on surfaces and on a neck, solitons, Perelman's entropy, surgery; RP 08.1; `RicciFlow.lean`; icon 🔥); and 14 done 2026-12-28 (the zero-point energy of a string and the dimensions 26 and 10, the graviton among the states, momentum and winding on a circle with T-duality, the vacuum equation as a fixed point of the Ricci flow, Calabi–Yau hypersurfaces by their Chern classes, a status box; `Strings.lean`; "Rests on" 30.2, 70.1, 08.1); and 15 done 2026-12-28 (the rule and the two faces of the medal, all sixty-eight laureates from 1936 to 2026 in one table, ten threads into the lessons each with a computed example, a status box on what is formalized; `Fields.lean`); and the additions on 39–42 done 2026-12-28 (four or five short hints and one or two computed examples on each page, with named lemmas in `Cauchy.lean`, `Zeta.lean`, `Exp.lean` and the cross-ratio in `Models.lean`; the status box of page 40 untouched); row 7 is closed |
| 7b | Two books of the owner (Blažić & Bokan, *Uvod u diferencijalnu geometriju*; Janković & Knežević-Miljanović, *Diferencijalne jednačine II*; plan of 2026-12-27, copy in `work/p7/plan_books_lean.md`): new lessons 68 and 69 in chapter 7, then 70 and 71 (the logarithm; primes and congruences; asked for on 2026-12-28), Gauss's proof of Gauss–Bonnet on 56, 06, 36, additions on 38 and 50; every new part tied to Lean, names in the running text (`tools/lean_names.py`) | open; 68 done 2026-12-27 (three normal forms, Schur's theorem proved in Lean in every dimension, forms against operators, what coordinates can do to a metric, Petrov types as Jordan forms; RP 68.1; `NormalForms.lean`; icon 🪜) and 69 done 2026-12-28 (the exponential as the one solution of a linear system, three ways to compute it, the plane of trace and determinant with its three geometries, Jacobi fields, transport, the Frenet frame and groups as exponentials, the Jordan block in mechanics, stability; RP 69.1; `MatrixExp.lean` with Liouville's formula for the determinant proved for every real matrix; icon 🌪️) and 70 done 2026-12-28 (the logarithm as the area under 1/t, the complex logarithm with its sheets and the covering by the exponential, the integral of dz/z as a count of windings and the reason for residues, the logarithm of a matrix and the formula of Baker, Campbell and Hausdorff for Nil; RP 70.1; `Logarithm.lean`; icon 🐚) and 71 done 2026-12-28 (the count of primes against $x/\ln x$ and Li up to $10^8$, Chebyshev's weights, Mertens' formulas, congruences with Euler, Fermat, Wilson and the Chinese remainder theorem, the index as a logarithm modulo a prime, Dirichlet's theorem and the race modulo 4; no Reference Point; `Primes.lean`, where the prime number theorem and Dirichlet's theorem are Mathlib's; icon 🔢); additions on 56, 06, 36 done 2026-12-28 (Gauss's proof of the angle sum in geodesic polar coordinates on 56 §1.A, the bigon and Blažić–Bokan as a second source in RP 06.1, a pointer on 36 §2.F; `GaussBonnet.polar_triangle`, `RP_06_1_polar`), on 38 (transport along a horocycle as a matrix exponential, Blažić–Bokan §4.5–4.9 as a Serbian source) and on 50 §2 (pointer to 68, Petrov's types and the Lean names, DeTurck–Yang) done 2026-12-28; row 7b is closed |
| 7c | Lesson 72, Lyapunov stability (asked for by the owner on 2026-12-28): the definition, the test by the linear part, the direct method and Lyapunov's equation, the pendulum with friction, Lyapunov exponents and curvature; RP 72.1; `Stability.lean`; icon 🕰️ | done 2026-12-28 |
| 8 | New spine lessons 65, 66, 67 | done 2026-12-28: 65 (charts and atlases, tangent vectors, forms and the exterior derivative, Stokes' theorem on a rectangle, closed and exact forms; RP 65.1; `Manifolds.lean`; icon 🪡), 66 (bundles, the Möbius band and Hopf's map, the connection form and gauge transformations, transport as a linear system, curvature as the holonomy of a small loop, Bianchi, flat means integrable; RP 66.1; `Bundles.lean`; icon 🌾) and 67 (the Minkowski form, Sylvester's law, the reversed inequalities and the twins, boosts as exponentials and as two mirrors, the quadrics and the horizon of an accelerated clock, Lorentzian manifolds and what fails on them; RP 67.1; `Lorentz.lean`; icon ⏳) |
| 9 | Final pass: page 49, `tools/mathlib_watch.py`, the whole network of Reference Points | open; "Rests on" lines for 20, 23, 25, 26, 29 done 2026-12-28 (`refpoints.py --strict` passes: every lesson of Part Two has one) |

Decisions of the owner that are easy to forget: the status box on page 40 stays as it is; page 15 stays, as an
appendix; a rewritten old page gets an icon that no other page uses; the footer text "Generated by Antigravity" is not
to be changed without the owner's word.

## Git
Commit and push **only when the owner asks**. Branch `main` → `origin` (`github.com:opii/space`). End commit messages
with the attribution line the session provides.
