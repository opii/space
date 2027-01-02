# nakrivi.rs · Differential Geometry with Physical Applications

**„Диференцијална геометрија са физичким применама“** is a bilingual textbook (Serbian Cyrillic and English) for
students of mathematics, published as a static site at **[nakrivi.rs](https://nakrivi.rs/)**.

Двојезични уџбеник за студенте математике: уводни курс (алгебра, анализа 1 и 2, комплексна анализа), затим
математичка кичма (апсолутна геометрија из огледала, криве и површи, топологија, конексије и кривина, моделске
геометрије, пројективна и спинорска геометрија, варијациони и спектрални апарат) и физика која на њој стоји
(механика, бродови и крила, релативност, квантна механика, поља). Где је тврђење довољно мало, рачунар га проверава у Lean-у.

## What is in the repository

| Path | What it holds |
| :--- | :--- |
| `index.html`, `<slug>.html` | the course plan and one page per lesson; each page carries its text as Markdown in both languages |
| `assets/` | `site.js` (the registry of parts, chapters and lessons, and the renderer) and `site.css` (the design) |
| `lean/` | Lean 4 with Mathlib: the theorems that the lessons quote, checked by `lake build` (see `lean/README.md`) |
| `figures/` | the Python scripts that compute every figure of the site |
| `tools/` | the scripts that build the pages and check them |
| `CLAUDE.md` | the guide for everyone who works on the site: architecture, rules of writing, tools, history |

## The books behind the course

Three chapters are guided readings of one book each, and a fourth book stands behind the course as a whole:

* Zoran Lučić, *Euklidska i hiperbolička geometrija*, 2nd ed., Total Design & Matematički fakultet, Beograd 1997;
* Ulrich Pinkall & Oliver Gross, *Differential Geometry: From Elastic Curves to Willmore Surfaces*, Springer 2024
  (Open Access, CC BY 4.0);
* Stephen J. Gustafson & Israel Michael Sigal, *Mathematical Concepts of Quantum Mechanics*, 3rd ed., Springer 2020;
* Novica Blažić & Neda Bokan, *Uvod u diferencijalnu geometriju*, 2nd ed., VESTA Company & Matematički fakultet,
  Beograd 1998.

The lessons paraphrase, compute examples and cite; they do not replace the books. No book and no PDF is kept in the
repository.

## Reading, building and checking

```
python3 -m http.server 47321 --bind 127.0.0.1    # then open http://127.0.0.1:47321/
python3 tools/extract.py                         # on a fresh clone: the Markdown of every page into work/
python3 tools/build_pages.py                     # the pages again from work/en and work/sr
python3 tools/registry.py --check                # the pages against the registry
cd lean && lake exe cache get && lake build      # the Lean theorems
```

`CLAUDE.md` describes every tool and the full validation.

## Publishing

GitHub Pages serves the root of the branch `main` at nakrivi.rs (the files `CNAME` and `.nojekyll` belong to that),
so a push to `main` publishes the site.
