# space — guide for agents working on this site

## What this project is
**space** is a static, bilingual (English + Serbian Cyrillic) textbook, **"Differential Geometry with Physical
Applications" / „Диференцијална геометрија са физичким применама“**, written for students of mathematics: a spine of
pure mathematics (axioms and mirrors, curves and surfaces, topology, connections and curvature, model geometries,
projective and spinor geometry, then linear systems, Fourier analysis, the logarithm with the primes, and the
variational and spectral tools), then the physics that hangs on it (mechanics, ships and wings,
relativity, quantum mechanics, fields), and software where it is the same mathematics (example of the spirit: the
Hilbert curve on the sphere behind Google's S2 library, and through it Google Maps). In front of the spine stands an
introductory course, Part Zero (asked for by the owner on 2026-12-30): the algebra, analysis and complex analysis that
the book uses, after the courses of the Faculty of Mathematics in Belgrade. There is no AI or machine-learning
material: the owner had it removed on 2026-12-27; do not add any. The owner writes in Serbian (Latin script,
informal); answer in Serbian. The owner likes light, modern UI and dislikes dark "neon" designs.

The site has its own address: the owner bought the domain **nakrivi.rs** for it on 2027-01-02 (the name reads both
„на криви“, on the curve, and „накриви шешир“, tilt your hat), and describes the site as made first of all for readers
in Serbia, with the English text beside the Serbian. So the language of a first visit (`detectLanguage` in
`assets/site.js`; owner, 2027-01-02) is Serbian for a browser that asks for Serbian, Croatian, Bosnian or Montenegrin
and for a device in a time zone of the region (Belgrade, Podgorica, Sarajevo, Zagreb, Skopje, Ljubljana), and English
otherwise; `?lang=` in the address and a remembered choice come before that. It is published by GitHub Pages from the branch `main` of the
public repository `opii/space` (the root folder; the files `CNAME` and `.nojekyll` belong to that): **a push to `main`
publishes the site**, so push only what is validated. Do not change the visibility of the repository or the hosting
without the owner's word: every page links to the Lean files on GitHub. The ideas of another assistant that the owner
has shown (a logo, an English subtitle, a landing section) are not requests: do nothing of the kind unasked.

## Site architecture
- One HTML file per page, `slug.html` (`dg_covariant_riemann.html`): the name says what the lesson is about and
  carries no number. The prefixes `ehg_`, `dg_`, `qm_` mark the lessons of the three guided readings. The content is
  Markdown inside `<script type="text/markdown" data-lang="en">` and `<script type="text/markdown" data-lang="sr">`.
  **English is the source of truth; Serbian is a line-for-line translation.** A page without an `sr` block falls back to
  English with a notice.
- **No number is ever typed**, neither in Markdown nor in `assets/site.js`: the number of a chapter, of a lesson
  (chapter.lesson, "4.2"; the chapters of Part Zero carry Roman numerals, "I.3"; the Bridge is "B" / „М“, the
  appendices "A.1", "A.2" / „Д.1“, „Д.2“; the course plan has none) and of a Reference Point are computed from the reading order of the registry, and the renderer writes them
  into the citations (section "Citing a lesson" below). Moving a lesson in the registry renumbers everything.
- `assets/site.js` holds the registry: `TIERS` (Part Zero, Part One, the Bridge, Part Two, the appendices), `CHAPTERS`
  (id, tier, title in both languages; a letter or a Roman numeral where the tier is not numbered) and `LESSONS` (one entry per page: file, chapter, emoji, hue, labels and search keywords in
  both languages, and `rps`: the keys of the Reference Points the lesson states, in the order of the page). The reading
  order is the order of `CHAPTERS`, then the order of `LESSONS` inside a chapter; every number is computed from it
  (`lessonNo(lesson, lang)` in `site.js`, `reg.lesson_no(stem, lang)` and `reg.rp_no[key]` in `tools/registry.py`). The same file holds all UI strings and the renderer; `assets/site.css`
  holds the design. `tools/registry.py` reads the registry for the Python tools.
- Renderer: marked **15.0.12** (pinned) + KaTeX **0.16.8**. `$…$` / `$$…$$` math and whole `<svg>…</svg>` blocks are
  parked before marked runs, so Markdown never touches them. Put every `$$` block on its own line(s) with a blank line
  before and after. Never use `$` for currency without checking the page still renders.
  An inline formula keeps the brackets and the punctuation that touch it (class `keep`): no line begins with its comma.
- The text column is narrowest on a screen 1280 px wide, 648 px, because the contents panel on the right appears there
  (766 px on a screen of 1440 px). A wider formula or code block scrolls sideways, so break a long formula into rows
  (`\begin{gathered} … \\[4pt] … \end{gathered}`, or `aligned`) and keep code lines within 78 characters. A table that
  cannot shrink to 648 px becomes "tight" by itself (`fitTables` in `assets/site.js`: less padding, and long Lean names
  that break after the namespace or near the middle); a long formula in a cell takes `\allowbreak` after a comma, and a
  table with six columns of words is better turned, rows for columns.
- The book has an introductory course, two parts and a bridge between them: see "Textbook architecture" below. The home page draws every
  chapter under the anchor `#ch-<id>` (`index.html#ch-connections`); the 🧭 line of a lesson links there, and so does
  the chapter label above its title. The old parts I–VI are gone: nothing in the text says "Part IV" any more.
- Three chapters are guided readings of books: Zoran Lučić, *Euklidska i hiperbolička geometrija*, 2nd ed., Total Design
  & Matematički fakultet, Beograd 1997 (hub `ehg_map.html`); Pinkall & Gross, *Differential Geometry: From Elastic
  Curves to Willmore Surfaces* (Open Access, CC BY 4.0; hub `dg_map.html`); Gustafson & Sigal, *Mathematical Concepts
  of Quantum Mechanics* (hub `qm_map.html`). In English text use English terms; give a Serbian term of the book once,
  in italics (*orisfera*), never as code.
- A fourth book stands behind the course as a whole (owner, 2027-01-02: it must be among the references; the lectures
  of professor Novica Blažić are where the owner became interested in the themes of this course): Novica Blažić, Neda
  Bokan, *Uvod u diferencijalnu geometriju*, 2nd ed., VESTA Company & Matematički fakultet, Beograd 1998 (V + 171 pp.;
  written after the programme of the course of differential geometry for the fourth year of the Faculty of
  Mathematics). It is not a guided reading and has no hub: it is named on the course plan (`index`, section "The Books
  Behind the Course", with a table chapter of the book → lessons and one sentence on the lectures of professor Blažić,
  whose wording the owner approved), in `dg_map`, in `intro_map` §6, and by section in the lessons whose subject it
  covers ("A Serbian source for this section is …" / „Извор на српском за овај одељак је …“). Its contents:
  1 *Lokalna teorija krivih* (§1.1–1.6), 2 *Površi (lokalna teorija)* (§2.1–2.11), 3 *Globalna teorija krivih*
  (§3.1–3.4), 4 *Riemann-ove mnogostrukosti* (§4.1–4.14), 5 *Dodatak* (§5.1–5.7). Read page by page from the owner's
  photographs (`books /untitled folder`; inventories in `work/p7/books_inventory_dg{1,2,3}.md`): pp. 52–63 and 65–77
  (§2.7–2.11) and pp. 99–151 (§4.1–4.12). Of the rest only the table of contents and the preface are known, so cite
  those parts by section and title, with no number of a theorem.
- The chapter "Ships and Wings" (owner, 2027-01-02) has a Serbian source for its first three lessons: the lecture
  slides *Plovnost i stabilitet broda 1* (2010; lectures Igor Bačkalov, project exercises Milan Kalajdžić; 157 slides;
  `books /tb_plovnost_stabilitet_broda_1_201011.pdf`). The slides state no institution: name none. Read as images:
  pp. 4–7 (lines and coefficients of form), 8–22, 61–65, 68–69, 76–78; for the rest only the inventories made by
  agents exist (`work/p10/slides_p001_059.md`, `work/p10/slides_p060_157.md`; untrusted: check against the slides
  before use). Erratum: slide p. 69 has $\cos^2\varphi$ where the computation gives $\cos^3\varphi$. The notation of the
  chapter is that of the slides ($F$ centre of buoyancy, $C$ centroid of the waterplane, $M_o$, $G$, $K$, $T$ draught),
  with a glossary to the English books ($B$, $GM$, $BM$, $KB$, $KG$). The books the course names (Ribar, Biran, Lewis
  (ed.), Rawson & Tupper) and the books of aerodynamics and structures are cited by title only. The names, dates and
  numbers of the chapter that were checked on the web are in `work/p10/web_checks_2027-01-02.md`. The texts of another
  assistant that the owner pasted for this chapter were material, not a specification: Kutta's condition (a law of
  real fluids) is kept apart from the theorem of Kutta and Joukowski; nothing is said of a "jump of Gaussian curvature
  that separates the boundary layer" (the true statement is $\partial p/\partial n = \rho v^2\kappa$).
- The chapter "Quantum Mechanics" has a second book for one collection of examples (owner, 2027-01-02: „ako ima
  interesantnih primera ili nekih stvari koje smo preskocili a bitne su, obogatiti odeljak o kvantnoj mehanici“):
  N. Zettili, *Quantum Mechanics: Concepts and Applications*, 2nd ed., Wiley 2009
  (`books /Quantum Mechanics Concepts and Applications by Nouredine.pdf`; PDF page = book page + 17). It is not a
  guided reading: it is named in `qm_map` (the line "Examples with numbers") and in the lesson
  `qm_examples_spin_scattering`, whose ten examples follow its order but are computed here. Sections confirmed in the
  text of the PDF: §5.5 (p. 293), §5.6.1 (p. 295), §7.2 (p. 393), §7.3 (p. 403), §7.4 (p. 425), §10.4.2 (p. 583),
  §10.5.4 (p. 592), §11.1.1 (p. 618), §11.3 (p. 628), §11.4 (p. 631; the optical theorem p. 634), §11.5 (p. 636).
  The inventories made by agents (`work/p9/zettili_ch01_04.md`, `zettili_ch05_08.md`, `zettili_ch09_11.md`) are
  untrusted, and so are the errata they list: check against the book before use.
- Do not commit copyrighted books or PDFs (a `books/` folder was removed from history on purpose). The owner keeps
  reference books locally in `books /` (the folder name ends in a space); `.gitignore` excludes it and every `*.pdf`.
  Use them only as sources: paraphrase, cite, never copy text or figures. The Lučić PDF is a scan: PDF page = book
  page + 14 (e.g. §26 starts on book p. 204 = PDF p. 218); check the printed page number, and render pages with
  `pdftoppm -r 90 -f N -l M -png`.

## Textbook architecture (approved by the owner on 2026-12-27)
Three levels: **part** (the mathematical spine; the physical applications) → **chapter** → **lesson** (one page).
- A lesson is named by its file (`hyperbolic_reflections_born_oppenheimer.html`) and numbered by its place: lesson
  9.1 is the first lesson of chapter 9. The file name is fixed once the lesson exists (other pages link to it); the
  number changes whenever the order changes, which is why it is never typed. Until 2026-12-28 the files were
  `NN_slug.html`, with `NN` the order in which the pages happened to be written; the owner had those numbers removed
  ("what matters is what there is, not when it was introduced"). `tools/slug_map.json` maps the old names to the new
  ones (pages, figure scripts, Reference Points), and `tools/migrate_slugs.py` is the record of the migration.
- Reading order and grouping live only in the registry (`assets/site.js`). Markdown never contains a chapter number:
  name a chapter by its title, with a link.
- Words: a **lesson** is a page of the site and is cited as "lesson 9.1" („лекција 9.1“), written
  `[lesson](slug.html)`; "this page" („ова страница“) may still be said of the lesson one is reading; a **chapter** of
  the course is
  „глава“; a chapter of one of the three source books is "book chapter" in English and „поглавље“ in Serbian.
- No page is split. A page with both mathematics and physics sits where its centre of gravity is; in the spine its
  physics sections are short previews of the applications, and its Reference Points (below) stand at the seam.

| Chapter | Lessons in reading order (file names without `.html`) |
| :--- | :--- |
| **Part Zero · The introductory course** | |
| I · Algebra and linear algebra | `intro_map` · `groups_rings_fields` · `vectors_lines_planes` · `matrices_linear_maps_determinant` · `affine_maps_mirrors_shears` · `eigenvalues_quadratic_forms_conics` |
| II · Analysis 1 | `real_numbers_limits_continuity` · `derivative_taylor_kinematics` · `integral_rules_techniques` · `series_uniform_convergence` · `integral_shortcuts_gauss_gamma_beta` |
| III · Analysis 2 | `metric_spaces_compactness` · `differential_chain_rule_jacobian` · `implicit_function_lagrange_multipliers` · `multiple_integrals_change_of_variables` · `line_surface_integrals_green_stokes` |
| IV · Complex analysis | `complex_numbers_holomorphic_functions` · `cauchy_theorem_formula_series` · `residues_contours` · `conformal_maps_riemann_dirichlet` |
| **Part One · The mathematical spine** | |
| 1 · Foundations: absolute geometry from mirrors (Lučić) | `ehg_map` · `ehg_order_topology` · `ehg_congruence_pencils_bundles` · `ehg_continuity_legendre_parallel` · `ehg_hyperbolic_horosphere` · `ehg_epicycles_epispheres` · `poincare_curves` |
| 2 · Curves and surfaces (Pinkall & Gross) | `dg_map` · `dg_curves_elastica` · `dg_plane_curves` · `dg_space_curves` · `dna_ribbons_linking` · `dg_surfaces_curvature` · `pursuit_geometry` · `dg_gauss_bonnet_closed` · `gauss_bonnet` · `dg_variations_willmore` · `discrete_geometry` |
| 3 · Topology, dimension and space-filling curves | `topological_gluing` · `map_coloring` · `fractals` · `mapping_sphere_s2` |
| 4 · Connections, torsion and curvature | `manifolds_differential_forms` · `dg_covariant_riemann` · `mirrors_transport_lie_riemann` · `rotating_frames_torsion_crystals` · `bundles_connection` |
| 5 · The exponential map, the ε-ball and model geometries | `ehg_exponential_map_curvatures` · `local_curvature_quantum_gravity` · `information_geometry` · `thurston_geometries` · `perelman_poincare` · `lorentzian_geometry` |
| 6 · Projective, complex and spinor geometry | `projective_geometry` · `quaternions_octonions` · `reflections_spin_quantum_jumps` |
| 7 · Linear systems, oscillations and stability | `normal_forms_jordan_schur` · `linear_systems_matrix_exponential` · `normal_modes_small_oscillations` · `lyapunov_stability` |
| 8 · Fourier analysis and transforms | `fourier_series_transform` · `discrete_fourier_fft` · `wavelets_time_scale` · `laplace_z_transforms` |
| 9 · The logarithm, primes and the zeta function | `logarithm_inverse_exponential` · `primes_logarithm_congruences` · `riemann_zeta` |
| 10 · The variational and spectral toolkit | `qm_math_toolbox` · `energy_landscapes_morse` |
| **The Bridge** | `bridges_map` (the map of Reference Points) |
| **Part Two · Physical applications** | |
| 11 · Classical mechanics: forces as curvature | `lagrangian_mechanics_inertia` · `hamiltonian_quantum_transition` · `force_fields_curvature_relativity` |
| 12 · Ships and Wings: buoyancy, stability and lift | `buoyancy_metacentre_stability` · `ship_stability_curves_large_angles` · `hull_form_fair_lines_waves` · `wing_section_circulation_lift` · `wing_span_spar_torsion_box` |
| 13 · Special and general relativity | `hyperbolic_reflections_born_oppenheimer` · `tensor_calculus_examples` · `schwarzschild_kerr_relativity` · `pulsars_kerr_observables` |
| 14 · Quantum mechanics (Gustafson & Sigal) | `qm_map` · `qm_concepts` · `qm_foundations` · `qm_spectrum_scattering` · `qm_examples_one_particle` · `qm_atoms_perturbation` · `spin_orbit_coupling` · `qm_examples_spin_scattering` · `many_particle_born_oppenheimer` · `qm_born_oppenheimer_berry` · `qm_many_body_hvz` · `qm_mean_field_fock` · `qm_examples_atoms_many_body` · `qm_paths_semiclassics` · `qm_statistics_open_systems` · `qm_examples_tunnelling_heat_light` |
| 15 · Fields, gauge forces and quantum gravity | `qm_photons_qed_rg` · `torsion_defects_strong_sources` · `quantum_first_mirrors_fields_gravity` · `string_theory_dimensions` |
| **Appendices** | `lean_concept_map` · `fields_medal_laureates` |

`python3 tools/registry.py` prints this table from the registry, with the number of every lesson and Reference Point.

**Part Zero** („Нулти део · Уводни курс“; chapters I–IV; tier `intro`) teaches what the rest of the book takes for granted.
A statement is in it because a later lesson uses it; it ends where the lessons of the spine begin and links to them.
Its lessons follow the lesson standard, with two differences: they state no Reference Point and have no "Rests on" line
(they cite the Reference Points of the spine; `tools/refpoints.py` checks these citations and does not count them as
readers), and each has a section `## 🧭 n. Where the Book Uses This` („Где књига ово користи“) with a table: statement →
`[§](lesson.html)` with the section. The books of these courses are cited at the level of a title only. The map
`intro_map` has one test question and one table row for every lesson; `python3 figures/intro_graph.py --update`
computes its figure and the last column of its tables from the links. One lesson of Part Zero is older than it:
`residues_contours` was moved into chapter IV whole on 2027-01-01, at the owner's word, so its sections on hyperbolic
geometry and on quantum mechanics stay (no page is split). Lean covers Part Zero completely, as far as that is
possible (the owner's wish, 2026-12-30): every definition, theorem, worked example, counterexample and exercise has a
theorem in `lean/SpaceLean/Intro*.lean`, in the generality of the text (mostly Mathlib's theorem in the words of the
lesson), quoted right after the statement; what is only cited is listed under "What Lean Checks" of the lesson and in the
table of coverage of `intro_map`, §5.
The lesson `ehg_epicycles_epispheres`, curves and surfaces from mirrors (pencils give epicycles, bundles give
epispheres; Lučić §17, §19, §21, §25, §32), is one the owner cares about in particular. Chapter 3 (topology, dimension,
Sierpiński, the Hilbert curve behind S2) is mathematics the owner wants kept, connected and improved.

## Citing a lesson
The source contains no number; the renderer (`numberCitation` in `assets/site.js`) appends it.
- `[lesson](slug.html)` → "lesson 4.2". Also `[Lesson](…)` at the start of a sentence, and in Serbian the case the
  sentence needs: `[лекција](…)`, `[лекције](…)`, `[лекцији](…)`, `[лекцију](…)`, `[лекцијом](…)`, with a capital too
  → „лекције 4.2“. A fragment may follow the file (`slug.html#some-anchor`).
- `[§](slug.html)` → the bare number "4.2", for lists and tables: "lessons [§](a.html) and [§](b.html)", the rows of
  the course plan, the readers of a Reference Point "([§](x.html), §2.B)", the tables of the Bridge and of the hubs.
- A section of a lesson keeps its form after the citation: `[lesson](slug.html), §3.B` → "lesson 4.2, §3.B"
  („лекција 4.2, §3.Б“).
- A link with any other text is an ordinary link and gets no number (`[Gauss–Bonnet](gauss_bonnet.html)`); so is a
  link to anything that is not a registered lesson. The course plan (`index.html`) has no number.
- In a heading of level `##` do not put a link (the table of contents would nest it): name the lesson by its title.
- Text inside `<svg>` figures and inside code blocks is not rendered as Markdown: a figure that must show a number
  computes it in its script from `tools/registry.py`, as `figures/refpoints_graph.py` does.
- `python3 tools/registry.py --check` fails on anything of the old scheme ("page 61", „страница 61“, a number typed
  after "RP" or „ослонац“, a file or link `NN_….html`); `node tools/render_check.mjs` fails if a rendered citation is
  left without its number.

## Reference Points (⚓)
A **Reference Point** (Serbian: „Ослонац“) is a named mathematical statement of the spine, with its hypotheses, on
which one physical law hangs directly. It lives in the mathematical lesson, at the seam to physics; the application
lessons cite it by number.
- **Key**: a short name in kebab-case, fixed for ever (`two-mirrors`). The **anchor** is `#rp-<key>`, the Lean
  theorem is `RP_<key>` with underscores (`RP_two_mirrors`), and the registry lists the keys of a lesson in the field
  `rps` of its `LESSONS` entry, in the order of the page.
- **Number**: the number of its chapter, a dot, and its order among the Reference Points of that chapter in reading
  order (the order of the lessons, then the order on the page): the first of chapter 1 is 1.1. It is computed, never
  typed, and it changes when a lesson moves or a Reference Point is added before it.
- **In the home lesson**, one blockquote (Serbian line for line, math identical): the head with the key in braces,
  the statement and its hypotheses, display math on its own `> $$…$$` line between `>` lines, and a last line with the
  proof, the Lean status and the readers. Every paragraph of the block is one line of the source. The renderer puts
  the number in place of `{key}`:
  ```
  > ⚓ **Reference Point {two-mirrors} · Two mirrors make a motion.** Let $a$, $b$ be lines of an absolute plane. … If $a$ and $b$ meet at $O$ under the oriented angle $\varphi$ from $a$ to $b$, it is the rotation about $O$ by $2\varphi$; …
  >
  > $$\mathcal{S}_b\,\mathcal{S}_a = \mathcal{R}_{O,\,2\varphi}, \qquad \mathcal{S}_b\,\mathcal{S}_a = \mathcal{T}_{\overrightarrow{AC}}, \quad AC = 2\,AB$$
  >
  > *Proof*: Lučić, §15 (pp. 116–117), §16 and §31. *Lean*: [`RP_two_mirrors`](https://github.com/opii/space/blob/main/lean/SpaceLean/ReferencePoints.lean) proves for Euclid's plane and the hyperbolic plane at once, …: the products of two mirrors are the direct isometries (`Mirrors.direct_or_indirect`), … *Physics reads it as*: a spinor turns by half the angle of the rotation ([§](reflections_spin_quantum_jumps.html), §2); … a Lorentz boost is a pair of mirrors in the space of velocities ([§](hyperbolic_reflections_born_oppenheimer.html), §1).
  ```
  Serbian: `> ⚓ **Ослонац {two-mirrors} · Два огледала чине кретање.** … *Доказ*: … *Lean*: … *Физика га чита као*: …`
- **In an application lesson**: under the nav line, after one blank line,
  `> ⚓ **Rests on**: [RP · Two mirrors make a motion](ehg_congruence_pencils_bundles.html#rp-two-mirrors) · …`
  (Serbian `> ⚓ **Ослања се на**: [ослонац · Два огледала чине кретање](….html#rp-two-mirrors) · …`), rendered
  "RP 1.2 · Two mirrors make a motion"; and at the place of use
  `… by [RP](ehg_hyperbolic_horosphere.html#rp-triangle-defect) the rotation is the defect …` → "by RP 1.3" (Serbian
  `… по [ослонцу](…) …`; the cases ослонац, ослонца, ослонцу, ослонцем are recognized, with a capital too, and so is
  `[Reference Point](…)`). In a list, `[§](….html#rp-key)` gives the bare number: "ослонци [§](…) и [§](…)".
  A Reference Point is never mentioned by a typed number.
- **Lean status**, stated in every block without embellishment: *Lean* (the statement is proved in
  `SpaceLean/<File>.lean`), *Lean, formula* (Lean checks the computation; the geometric theorem behind it is cited from
  a book), or *not formalized* (a precise lemma with its source and what Mathlib lacks; add the topic to
  `tools/mathlib_watch.py`). Serbian: *Lean*, *Lean, формула*, *није формализовано*. A block with one of the first two
  links its theorem as ``[`RP_<key>`](https://github.com/opii/space/blob/main/lean/SpaceLean/ReferencePoints.lean)``;
  other names of `lean/SpaceLean` stand in backticks with their namespace (`Transport.latitude_transport`), bare for
  the files without a namespace (`jacobi_sphere` of `Comparison.lean`; also Information, Exp, Cauchy, Zeta, Pentagons,
  SoapFilms, Definitions). Cite a book only as far as it was checked (a chapter, if the item number is not confirmed).
- **Machinery**:
  - the renderer (`enhance` in `assets/site.js`) puts the number in place of `{key}`, gives the block the class
    `refpoint` and the id `rp-<key>`, and every other `> ⚓` line the class `rests-on`; the styles are in
    `assets/site.css`;
  - `lean/SpaceLean/ReferencePoints.lean` has one theorem `RP_<key>` for every Lean-backed Reference Point, proved from
    the lemmas of the other files (a companion is named `RP_<key>_<what>`), so `lake build` checks the list in one place;
  - `python3 tools/refpoints.py` checks the network: the keys against the field `rps` of the registry, EN/SR parity, one status per block, the Lean names,
    anchors and citation texts, and that every lesson a block names under "Physics reads it as" cites the block back, and that the paragraph on the column
    **Lean** of the Lean map (§3.M) lists exactly the Reference Points with the status *Lean*.
    `--strict` also demands a "Rests on" line in every lesson of Part Two (the goal of phase 9). `--update` rewrites
    the two generated tables: the Reference Points with their readers on the Bridge and with their theorems on the Lean map
    (§3.M; the lemmas are read from the proofs in `ReferencePoints.lean`);
  - `python3 figures/refpoints_graph.py --update` redraws the figure of the Bridge (Reference Points on the left, the
    chapters of Part Two that cite them on the right). The Bridge and the appendices are maps of the Reference Points:
    their citations are checked but not counted as readers. The same holds for Part Zero.
- **Adding a Reference Point**: write the block in the home lesson (EN and SR); add its key to `rps` in the
  registry; add `RP_<key>` to `ReferencePoints.lean`, or state *not formalized*; cite it at the place of use in every lesson the block names, and in their "Rests on"
  lines; then `lake build`, `python3 tools/refpoints.py --update`, `python3 figures/refpoints_graph.py --update`
  and `python3 figures/bridges_graph.py --update`.
- The thirty-two so far, by key, in reading order: `mirror-observable`, `two-mirrors`, `triangle-defect`,
  `epicycle-curvature`, `three-epispheres`, `four-maps`, `determinant-one-motion`, `conformal-curvature`,
  `gauss-bonnet-disc`, `gauss-bonnet-closed`, `euler-gluing`, `holder-dimension`, `hilbert-curve`, `stokes`,
  `holonomy-curvature`, `torsion-loop`, `small-loop`, `jacobi-models`, `gauss-equation-sign`, `ricci-einstein`,
  `longest-path`, `spectral-theorem`, `exponential-solution`, `normal-modes`,
  `lyapunov-fence`, `plancherel`, `resolvent-laplace`, `winding-integral`,
  `moving-projection`, `euler-lagrange`, `liouville-symplectic`, `noether-momentum`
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
12. **A geometric reading for every new notion** (owner, 2027-01-02: „ako uvodimo nove pojmove, potrudi se da im
    daš neki geometrijski prizvuk, gde god ima smisla … u duhu diferencijalne geometrije i geometrije uopšte“).
    When a lesson introduces a notion, give it, right after the formula, one picture from geometry, elementary or
    differential, tied to what the course already has ("a boost is a pair of mirrors", "curvature is missing
    circumference", "the potential of the second variation is the curvature"). Where no honest picture exists,
    invent none.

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
  regenerated later. A script is named after its subject, without a number (`figures/gauss_bonnet.py`,
  `figures/sphere_s2_figs.py`, `figures/ehg_figs.py` for the six figures of the Lučić lessons), and so are the SVG
  files it writes (`<name>_en.svg`, `<name>_sr.svg`). Style, exactly:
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
A name has **one spelling in the whole Serbian text** (unified on 2026-12-29 at the owner's word), so look for it in
`work/sr/` before transcribing it. The forms that had wavered: Поасон, Вајл (Weyl) but Веј (Weil), Питајевски, Бријуен,
Волис, Чебишов, Фајнман, Хоџ, Коксетер, Биркхоф, Вилант, Мопертуи, Дијамел, Дједоне, Пјизе, Детурк, Семјуел,
Дерезињски, Маркес, Невеш, неермитски; „ван Винтер (van Winter)“ is not declined.
Level sets and bundles (owner, 2027-01-02): a level set is „скуп нивоа“ (and „линија нивоа“, „крива нивоа“, „површ
нивоа“), never „нивоски скуп“ or „ниво-скуп“; a two-level system stays „двонивоски“. A bundle is „раслојење“ and its
fibre „влакно“; a foliation is „фолијација“ and its leaf „лист“; a submersion is „субмерзија“, an immersion
„имерзија“, a proper map „сопствено пресликавање“.

## Adding a page — checklist
1. Choose the slug: lower case, words joined by `_`, no number, unique, not `index` (a lesson of a guided reading
   keeps the prefix `ehg_`, `dg_` or `qm_`). Write `work/en/<slug>.md` and `work/sr/<slug>.md` (see Tools), plus the
   figure script `figures/<name>.py`. Cite other lessons as `[lesson](slug.html)` or `[§](slug.html)`, never by a number.
2. Register it in `assets/site.js` → `LESSONS` (file, chapter, `rps` if it states Reference Points, emoji, hue, en/sr
   label, en/sr keys) at the right place in the reading order of its chapter: that place is its number, and the
   lessons after it are renumbered by themselves; the emoji must not repeat one that another lesson has.
3. Create the HTML page: a stub `<slug>.html` (`<html><head><title>x</title></head><body></body></html>` is enough),
   then `python3 tools/build_pages.py` wraps the Markdown into the shared template and takes the `<title>` from the
   registry.
4. Add it as `[§](<slug>.html)` to its chapter's row in the course plan (`index`, EN and SR) and to its chapter's hub page, if the
   chapter has one. A lesson that crosses chapters also gets a row in the table of crossing lessons on
   `bridges_map.html`, under its chapter. The figure and the table of link counts on that page are computed: run
   `python3 figures/bridges_graph.py --update` after the links between the two parts change.
   `python3 tools/registry.py --check` compares the plan, the 🧭 lines and the Bridge with the registry,
   and fails on any typed number or old file name.
   A lesson of Part Two gets its `> ⚓ **Rests on**` line and cites its Reference Points at the place of use; a lesson
   of the spine states its own (section "Reference Points"). Then `python3 tools/refpoints.py --update` and
   `python3 figures/refpoints_graph.py --update`.
5. Add back-links from related pages (EN and SR).
6. Add the page's 🔷 In-Lean box (section "Lean and Mathlib" below) and run `python3 tools/lean_links.py`.
7. Validate (below) and look at every new figure.

## Tools (`tools/`)
One-time setup: `cd tools && npm install` (katex, playwright-core; Chrome expected at `/usr/bin/google-chrome`).
- `python3 tools/extract.py` — copy the EN/SR Markdown of every page into `work/en/*.md` and `work/sr/*.md` (it
  overwrites the working copies: run it only on a fresh clone, never over edits in `work/`).
- `python3 tools/build_pages.py` — rebuild every HTML page from `work/` (the `<title>` comes from the registry).
- `python3 tools/registry.py` — print the table of contents from the registry; with `--check`, compare the pages with
  it (every page registered once, the course plan, the 🧭 lines, the table on the Bridge; nothing of the old scheme:
  no `NN_….html` file or link, no "page NN", no typed number of a Reference Point; every `[lesson]`, `[§]`, `[RP]`
  link points to a registered lesson or key).
- `python3 tools/refpoints.py` — the Reference Points and who cites them, then every problem found; `--strict`,
  `--update` (section "Reference Points").
- `python3 tools/lean_names.py` — every name of `lean/SpaceLean` that a page quotes in backticks with its namespace
  exists, and EN and SR quote the same names; `--pages` counts them per page, `--unused` lists the theorems that no
  page quotes. New parts name their Lean theorems in the running text, right after the statement they check.
- `node tools/check_sr.mjs --all` (or page stems) — EN/SR structure parity, identical math, KaTeX rendering, and the
  same link targets on the same line (so that the computed numbers agree).
- `node tools/katex_en.mjs work/en/<stem>.md` — KaTeX check of one Markdown file.
- `python3 tools/boxcheck.py work/en/*.md work/sr/*.md` — ASCII box alignment.
- `python3 -m http.server 47321 --bind 127.0.0.1` (repo root) and `node tools/render_check.mjs` — headless Chrome over
  all pages × both languages: console and KaTeX errors, raw `$`, SVG labels inside the viewBox, mobile overflow at 390 px, and
  that every citation got its number (no bare "§", "lesson", "RP", „лекција“, „ослонац“, no `{key}` left visible).
- `python3 tools/redirects.py` — write the redirect stubs `NN_slug.html` of the old addresses (asked for by the owner on
  2026-12-28): each sends the browser to `slug.html`, keeps `?lang=…` and the fragment, and maps an old anchor
  `#rp-53-2` to `#rp-two-mirrors`. A stub carries `<meta name="space-redirect">`; `registry.py --check`,
  `build_pages.py` and `extract.py` skip such files. `--check` fails on a missing or stale stub. The stubs are the only
  files with a number in the name; never link to them.
- `tools/slug_map.json` and `tools/migrate_slugs.py` — the record of the migration of 2026-12-28 from `NN_slug.html`
  (old name → new name for pages and figure scripts, old number → key for Reference Points). Not to be run again.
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
  Points (one theorem `RP_<key>` each). A new file is imported in `lean/SpaceLean.lean` and gets its section on the
  Lean map (`lean_concept_map.html`, §3), where the number of files and the date of the last check are stated.
- **`lean/scripts/ConceptGraph.lean`**: walks Mathlib's definitions and prints which concept is built on which (stored in
  `figures/data/concept_edges.txt`; `python3 figures/concept_graph.py <out> --refresh` reruns it).
- **`python3 tools/lean_links.py --url Name …`**: prints the Mathlib documentation link of each name. Never type such a
  link by hand. `python3 tools/lean_links.py` without arguments checks every Mathlib link in `work/` against the
  installed Mathlib (the name exists, the module is right); `--live` checks the same links against the online
  documentation, which follows Mathlib master and is what readers open.
- **🔷 box**: every chapter page (not the hubs) ends, just above its `> 🔗`/`> ➕` lines, with one line per language:
  `> 🔷 **In Lean**: <1–3 Mathlib links with plain glosses>. Not yet in Mathlib: <…>. See the [Lean map](lean_concept_map.html).`
  The Serbian version is `> 🔷 **У Lean-у**: … Још није у Mathlib-у: … Погледајте [мапу Lean-а](lean_concept_map.html).`
  Write "not yet in Mathlib" only after grepping `lean/.lake/packages/mathlib/Mathlib`. Mathlib grows fast, so recheck
  the boxes when you update Mathlib (`lake update`, then `lake exe cache get`).
- **`python3 tools/mathlib_watch.py`**: the state of the Mathlib pull requests the site is waiting for (curvature
  tensor, Christoffel symbols, geodesics and the exponential map, Ehresmann connections, principal bundles with a
  connection, Lorentzian metrics, Frenet–Serret, the models of the hyperbolic plane, planar graphs, the box-counting
  dimension, the Euler–Lagrange equations and Noether's theorem, the Legendre transform, Poisson brackets and
  symplectic manifolds, left-invariant metrics on Lie groups, the Ricci tensor and the Ricci flow, the Jordan normal form and Schur's triangular form, the determinant of the exponential of a matrix, the winding number and the residue theorem, the logarithm of a matrix, Mertens' theorems and the logarithmic integral, Clebsch–Gordan coefficients and the Wigner–Eckart theorem with partial waves, the optical theorem and the Born series, Kähler and Calabi–Yau manifolds with their Chern classes, differential forms on manifolds with Stokes' theorem and de Rham cohomology, holonomy, Lyapunov stability, and for quantum mechanics: unbounded self-adjoint operators with the theorems of Stone and of Kato and Rellich, the essential spectrum and wave operators, density matrices with the partial trace and the Lindblad equation, trace-class operators, the Fermi golden rule and the renormalization group, the adiabatic theorem and Berry phases, Fock space, the Hartree and Gross–Pitaevskii equations, the Trotter formula with stationary phase and the path integral, Schrödinger operators with explicit potentials: Landau levels, Bloch and Floquet, the Airy function; for Part Zero: the list of the motions of the plane and their finite groups, great circles as shortest curves, row reduction, conics and quadrics with Sylvester's criterion, L'Hôpital's rule for |g| → ∞ with the osculating circle, the length of a curve as an integral, primitives of rational functions and separation of variables, Riemann's rearrangement theorem, Takagi's function and Dirichlet's integral, solutions on a whole interval, constants between two norms and space-filling curves, the Hessian test, regular level sets, Newton's method and multipliers for inequalities, foliations and Ehresmann's theorem that a proper submersion is a bundle, spherical coordinates, volume along a flow and Newton's shell theorem, the curl, surface integrals and the formulas of Green, Gauss and Stokes, Laurent's series in a ring with the theorem of Casorati and Weierstrass, Rouché's theorem, the conformal bijections of the disc, Riemann's mapping theorem and Dirichlet's problem; and the Morse lemma with the Morse inequalities, the second variation of area and the derivative of the real hyperbolic tangent; and for Ships and Wings: hydrostatics with the centre of buoyancy and the metacentre, Bézier and B-spline curves, ruled and developable surfaces and water waves, plane potential flow with Blasius' formula, the theorem of Kutta and Joukowski and the residue at infinity, vortex filaments with the law of Biot and Savart, beams and the torsion of thin-walled tubes), whether master already has them, and which pages' 🔷 boxes still say "not yet". Add a topic
  to `WATCH` in the script when a new gap appears. Also recheck section 4 of the Lean map, which lists the gaps in prose.

## Roadmap of the reorganization
The owner approved the plan on 2026-12-27. Every phase ends with the full validation (Tools, above); update this table
at the end of each phase, and commit or push only when the owner asks. The numbers in this history (lesson 64, page
47, RP 53.2, `44_make_figs.py`) are the old chronological page numbers, which left the site in phase 10; the mapping
to today's names is in `tools/slug_map.json`. The chapter numbers in the rows written before phase 16 ("chapter 7" for
the toolkit, "chapter 10" for quantum mechanics) are those of that time: since phase 16 the spine has ten chapters and
the physics began as chapters 11–14; since phase 17 it is chapters 11–15 (Ships and Wings is chapter 12).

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
| 9 | Final pass: page 49, `tools/mathlib_watch.py`, the whole network of Reference Points | done 2026-12-28: "Rests on" lines for 20, 23, 25, 26, 29 (`refpoints.py --strict` passes: every lesson of Part Two has one); the Lean map counts forty-one files and thirty Reference Points and lists the gaps of the three newest lessons in §4.A; `tools/mathlib_watch.py` run on 2026-12-28 found nothing we wait for merged into master (recheck the 🔷 boxes after the next `lake update`) |
| 7d | Lesson `laplace_z_transforms`, the Laplace and Z transforms (asked for by the owner on 2026-12-28, for differential and difference equations with initial conditions, with popular examples; convolution kept short, no information theory, entropy mentioned once): the two tables, a capacitor, an oscillator and a step, resonance, the transfer function and poles, the resolvent, Fibonacci, a loan, smoothing, $z = e^{sT}$ and Euler's step; RP `resolvent-laplace`; `Transforms.lean`; icon 🎛️ | done 2026-12-28 |
| 7e | Lesson `normal_modes_small_oscillations`, small oscillations and normal modes (asked for by the owner on 2026-12-28, with examples in relation to Born–Oppenheimer): two quadratic forms and the mass-weighted matrix, Rayleigh's quotient and min-max, coupled pendulums and beats, a chain of atoms with its two branches and the gap, zero modes from symmetry and mirrors, carbon dioxide, water, isotopes and zero-point energy against measured lines; RP `normal-modes` (a pair of forms has a basis of normal modes, proved for every positive definite matrix of masses as `NormalModes.pair_of_forms`; added on 2026-12-28 at the owner's word); `NormalModes.lean`; icon 🎸 | done 2026-12-28 |
| 7f | Three lessons of Fourier analysis (asked for by the owner on 2026-12-28; signal processing as mathematics with computed examples, no information theory, coding or compression): `fourier_series_transform` (series on the circle, the Gibbs overshoot, Euler's sum from Parseval, the transform with its three conventions, the Gaussian, uncertainty, heat, dispersion and the spreading packet, Poisson's formula with the theta function and the reciprocal lattice, Hurwitz's isoperimetric inequality; RP `plancherel`; `Fourier.lean`; icon 🌈), `discrete_fourier_fft` (characters of Z/N, circulant matrices and a ring of atoms, the FFT and a product modulo 17, aliasing and the sampling theorem, leakage and the Hann window, the moving average and the recursive filter, a chord taken apart, the Brillouin zone, Gauss sums; `DiscreteFourier.lean`; icon 📶) and `wavelets_time_scale` (Gabor's window, Haar's basis and the pyramid, two filters, multiresolution analysis, Daubechies' four coefficients, the continuous transform on the hyperbolic plane, the Mexican hat, Hölder exponents from coefficients; `Wavelets.lean`; icon 〰️) | done 2026-12-28 |
| 10 | No chronological numbers: slugs as names, lesson and Reference Point numbers computed from the reading order | done 2026-12-28 (pages `NN_slug.html` → `slug.html`, figure scripts and their SVG names without numbers; `[lesson](…)`, `[§](…)`, `[RP](…#rp-key)` numbered by the renderer; keys, anchors `#rp-<key>` and theorems `RP_<key>` for the twenty-nine Reference Points; `tools/migrate_slugs.py`, `tools/slug_map.json`; `registry.py --check` and `render_check.mjs` guard the scheme) |
| 11 | Additions asked for by the owner on 2026-12-29: integrals by residues with the branch $L$ of the logarithm; a lesson of tensor calculus by examples; Gustafson & Sigal tied to Lean lesson by lesson, with a lesson of concepts | done 2026-12-29: residues (`residues_contours` §3.D–G: the branch $L(z) = \ln\lvert z\rvert + i\varphi$ with its cut along the positive axis, the keyhole contour, the raised power $L^2$ for integrals with $\ln x$, a power instead of a logarithm and the reflection formula; `keyholeLog` and the `keyhole_…` theorems of `Cauchy.lean`; `figures/residues_keyhole.py`); `tensor_calculus_examples` (one recipe on the rotating frame in cylindrical coordinates, Rindler's frame, Schwarzschild, the flat expanding universe and a weak gravitational wave; `TensorExamples.lean`; icon 🎡); `qm_concepts` (state, observable, Born's rule, Robertson's inequality, the unitary group, Heisenberg's picture, spin as two mirrors, the partial trace, the truncated ladder and what changes in infinite dimension; `QMConcepts.lean`; icon 🎯); the nine guides to Gustafson & Sigal each got a Lean file whose theorems are named in the running text, right after the statement they check (`QMFoundations.lean`, `QMSpectrum.lean`, `QMPerturbation.lean`, `QMAdiabatic.lean`, `QMManyBody.lean`, `QMFock.lean`, `QMSemiclassics.lean`, `QMStatistics.lean`, `QMFields.lean`; the existing text was not rewritten, sentences were appended), their 🔷 boxes name the file, and `qm_map` §6 is the table of coverage: one row for each of the 27 book chapters with its lesson, what Lean checks and what is only cited (every row is *Lean, formula*: the theorems about unbounded operators are not formalized; nine topics added to `tools/mathlib_watch.py` and one item to §4.A of the Lean map, which counts fifty-five files) |
| 12 | Quantum mechanics by examples (the owner, 2026-12-29: much theory and too few solved examples that show its use; chosen: new collection lessons, physical examples with numbers and units, all three at once) | done 2026-12-29: thirty-two solved examples in three lessons of chapter 10. Each example has the same order: **Problem** → the statement of the book it uses, with a link to the guide → the computation in display math → a number with its unit → **Sanity check** (a limit, a second method or a measured value with its source) → the name of the Lean theorem right after the statement it checks. `qm_examples_one_particle` (book chapters 1–9: a spreading packet, box and quantum well, carbon monoxide, hydrogen and deuterium, a Gaussian guess, the deuteron, a barrier and the tunnelling microscope, transparent energies, Landau levels, the flux through a ring, the comb of Kronig and Penney; `QMExamplesOne.lean`; icon 🚇), `qm_examples_atoms_many_body` (chapters 10–14 and 20: helium, its integrals, the negative hydrogen ion, Zeeman, Stark, the natural width, HCl and DCl, a neutron on a cone, condensation, the Gross–Pitaevskii scales, copper; `QMExamplesAtoms.lean`; icon 🔦) and `qm_examples_tunnelling_heat_light` (chapters 16–19 and 21–23: Bohr–Sommerfeld and the bouncing neutron, alpha decay, width and lifetime, a thermal qubit, black-body radiation, an entangled pair, $T_1$ and $T_2$, photons of a laser, the $2p$ state, the Lamb shift; `QMExamplesLight.lean`; icon 📡). The text of the guides was not touched; at the place of use they have one line `> ➕ **In numbers**: …` that points to the example. The numbers come from CODATA, NIST and the papers named under **Sources**; the scripts of the figures (`figures/qm_examples_one_particle.py`, `figures/qm_examples_atoms.py`, `figures/qm_examples_light.py`) compute and assert the numbers of the text, so run them after any change of a number, and most numbers are also enclosed between two bounds in Lean |
| 13 | The introductory course, Part Zero (the owner, 2026-12-30: „uvodni kurs … analiza 1 i 2, analitička geometrija, algebra uključujući afina preslikavanja, kompleksna analiza“, after the courses of MATF; plan in `work/p8/plan_intro_course.md`, brief for one lesson in `work/p8/brief_lesson.md`) | open; stage 0 done 2026-12-30 (the five wide tables fit the column: class `tight`); stage 1, chapter I, done 2026-12-30: the tier `intro`, the map `intro_map` (`figures/intro_graph.py`; icon 🎒) and five lessons, each with its Lean file: `groups_rings_fields` (`IntroGroups.lean`; 🎠), `vectors_lines_planes` (`IntroVectors.lean`; 🏹), `matrices_linear_maps_determinant` (`IntroMatrices.lean`; the trace as the speed at which a flow changes volume, at the owner's word; 📦), `affine_maps_mirrors_shears` (`IntroAffine.lean`; 🦋) and `eigenvalues_quadratic_forms_conics` (`IntroConics.lean`; ☄️); stage 2, chapter II, done 2026-12-30: `real_numbers_limits_continuity` (`IntroLimits.lean`; 🐢), `derivative_taylor_kinematics` (`IntroDerivative.lean`; 🚀), `integral_rules_techniques` (`IntroIntegral.lean`; 🍉), `series_uniform_convergence` (`IntroSeries.lean`; 🪆) and `integral_shortcuts_gauss_gamma_beta` (`IntroGamma.lean`; 🔔); of stage 4b (the check of all Lean connections) already done: the owner's note on the inequality of the means and Gauss–Bonnet, and four Reference Points raised to *Lean*, `determinant-one-motion`, `resolvent-laplace`, `conformal-curvature` (`SurfaceMetric.lean`: Christoffel symbols, the Riemann tensor, Gauss's equation and parallel transport for a metric on a piece of the plane) and `four-maps` (the length elements as limits, both kinds of mirrors, the radii), and then `euler-lagrange` and `noether-momentum` (`Variations.lean`: the action of a Lagrangian on any normed space, Hamilton's principle, Noether's theorem for a family of maps, geodesics as critical paths, Hamilton's equations), and `liouville-symplectic` (`Flows.lean`: the derivative of a flow solves the linearized equation, small volumes grow by the integral of the divergence, Poincaré's recurrence, the Lie bracket as the gap of four short flows) and `longest-path` (`Lorentz.lean`: every dimension, every timelike curve, corners allowed) and `hilbert-curve` (`HilbertCurve.lean`: the limit curve, its best constant √6 with a short proof, the grids of every order, time as area) and `jacobi-models`, `gauss-equation-sign` and `ricci-einstein` (`Riemann.lean`: the curvature of a metric of any dimension and signature in a chart, with Koszul's formula, the symmetries of the Riemann tensor, Gauss's equation, Jacobi fields and the Ricci flow of an Einstein metric; on it `Vacuum.lean` proves Schwarzschild's theorem, with a cosmological constant too, its tides and the Ricci tensor of the flat expanding universe) and `two-mirrors` (`Mirrors.lean`: mirrors told by distances alone in Euclid's plane and in the hyperbolic plane, the three motions, pencils, epicycles; the condition on the reflection corrected: a line of the same pencil) and `holonomy-curvature`, `torsion-loop` and `small-loop` (`Loops.lean`: the solution of a differential equation to the third order, the gap of four short flows, the transport around a small parallelogram and the gap of torsion for every connection of class C², Stokes' formula for 1-forms on a surface glued from patches, and with it the phase of a line bundle, the holonomy of any region cut into patches and the Burgers vector) and `epicycle-curvature` and `three-epispheres` (`Epispheres.lean`: an epicycle or an episphere as one level of a pole, the law of the tangent and the chord with its converse, umbilic points, and the curvature −1 + κ² of an episphere in every dimension) and `gauss-bonnet-disc` and `gauss-bonnet-closed` (`GluedSurface.lean`: the theorem of Gauss and Bonnet for every surface glued from finitely many smooth patches, with a boundary or without one, orientable or not, with cone points and creases, and the discrete theorem for every mesh of triangles) and `triangle-defect` (`HyperbolicTriangle.lean`: for every triangle of the hyperbolic plane the area and the rotation left by the three translations are the defect, with hyperbolic trigonometry, angles that determine triangles and Wigner's angle from the three sides) and `stokes` (`Stokes.lean`: Stokes' theorem on Mathlib's manifolds with boundary, with the exterior derivative of a form on a manifold, the orientation and the integrals, and the boundary of a boundary); then the older lessons that quoted no Lean theorem: `dg_curves_elastica` (`Curves.lean`: the curvature in any parametrization, Fenchel's theorem and $L \cdot B \ge 2\pi^2$ in every dimension; `Elastica.lean`: the first variation, the equation of the elastic curves with its multiplier, the pendulum) and `dna_ribbons_linking` (`Linking.lean`: the area swept on the sphere by a map of a torus is a whole multiple of $4\pi$, so the linking number is a whole number that no deformation changes; `Ribbon.lean`: the theorem of Călugăreanu, White and Fuller for every closed ribbon, curves on a sphere, the ring with $n$ turns) and `ehg_order_topology` (`OrderGeometry.lean`: a plane from the axioms of order alone, Pasch's axiom, the theorem of Sylvester and Gallai, the hemisphere as a model, the parity of a ray, orientation) and `ehg_continuity_legendre_parallel` (`AbsoluteGeometry.lean`: seven forms of the parallel axiom equivalent in every absolute plane, Dedekind's theorem, the boundary ray and the angle of parallelism, the theorem of Bravais, Pythagoras by the altitude, the power of a point, inversion, Heron's formula) and `energy_landscapes_morse` (`Landscapes.lean`, 2027-01-02: the algebra of the Morse inequalities, the mountain pass of the double well, the soap film between two rings with the count of the catenoids, their areas and their stability by Jacobi's trick, avoided crossings with the probability of Landau and Zener, Witten's deformation in one variable, and the numbers of the lesson between bounds; with it stage 4b is closed); stage 3, chapter III, done 2026-12-30: `metric_spaces_compactness` (`IntroMetric.lean`; 📏), `differential_chain_rule_jacobian` (`IntroDifferential.lean`; the trace of the differential as the speed of volume; ⛷️), `implicit_function_lagrange_multipliers` (`IntroImplicit.lean`; 🎚️), `multiple_integrals_change_of_variables` (`IntroMultiple.lean`; 🥧) and `line_surface_integrals_green_stokes` (`IntroStokes.lean`: the formulas of Green, Gauss–Ostrogradsky and Stokes glued from curved pieces; 🌬️); stage 4, chapter IV, done 2026-12-30: `complex_numbers_holomorphic_functions` (`IntroHolomorphic.lean`; 🧿), `cauchy_theorem_formula_series` (`IntroCauchy.lean`, with Laurent's series and the theorem of Casorati and Weierstrass; 🛟) and `conformal_maps_riemann_dirichlet` (`IntroConformal.lean`, with Rouché's theorem, all conformal bijections of the disc and the half-plane, and Dirichlet's problem on the disc; ✈️); then the rest of 4b, a report to the owner, the lesson on the hypergeometric equation in chapter 6 (it must be tied to projective geometry through the cross-ratio), and the names of tools in "🧰 0." of the older lessons turned into links |
| 14 | Residues into Part Zero, the zeta function after the primes (the owner, 2027-01-01: „razmotri da reziduume ipak stavimo u kompleksnu analizu, pošto je sad imamo“; decided the same day: `residues_contours` between Cauchy's theorem and the conformal maps, `riemann_zeta` into chapter 7 right after `primes_logarithm_congruences`, which it uses together with the logarithm and Fourier's transform, and Lean at once) | done 2027-01-02; the move, 2027-01-01: the registry, the 🧭 lines, the course plan, the map of the introductory course (a test question, a row, the coverage, a reading path), the table of crossing lessons on the Bridge, and on `residues_contours` the sections "Where the Book Uses This" and "What Lean Checks" (the existing text was not rewritten). Nothing else moves: the other candidates carry Reference Points, which live in the spine, or are not material of the introductory courses. `IntroResidues.lean`, 2027-01-02: the residue as a limit of integrals over small circles, its rules, the residue theorem for a circle with finitely many singular points of any kind, for a closed path with corners in a convex region (each residue with its winding number, which is a whole number) and for a half-disc; closing the contour and Jordan's lemma, with $\int\cos x/(1 + x^2)\,dx = \pi/e$ and Yukawa's integral; Euler's sum from the residues of $\pi\cot\pi z/z^2$ alone; the branch $L$ with its two banks and three keyhole examples, each checked against the integral by a second method, and $\pi/\sin\pi\alpha$ through the beta function; the argument principle with poles, the residue at infinity and the sum of all residues on the sphere; Green's formula with $\partial/\partial\bar z$; the inequality of Schwarz and Pick for the derivative; the computations of §6 and the answer of every exercise. The names stand in the text after the statements; §8 of the lesson lists what stays cited (a general simple closed curve, the keyhole formula for a general rational function, Poincaré–Hopf, uniformization, Levinson's theorem). The Lean map counts ninety-five files (§3.CN) |
| 15 | The domain, the fourth book and the level sets (the owner, 2027-01-02: the domain nakrivi.rs is bought for the project; Blažić & Bokan, *Uvod u diferencijalnu geometriju*, must be among the references, „jer su mi predavanja kod profesora Blažića bila jako dobra“; and, from a brief that the owner wrote with another assistant, „нивоски“ → „скуп нивоа“ with a note on level sets as leaves and fibres: a foliation, a bundle, a singular fibre at a critical point. Decided the same day: the fourth book of the course with a table on the course plan, one sentence on the lectures, GitHub Pages from the public repository, Serbian as the language of a first visit in the region) | done 2027-01-02: this guide, the notes, the root `README.md` and the publication by GitHub Pages (`.nojekyll`, `CNAME`; the DNS records are the owner's step); row 14 closed; the terms (sixteen places in seven lessons and the keywords of one) and the note on level sets as leaves and fibres (`implicit_function_lagrange_multipliers` §3.A with a pointer from `differential_chain_rule_jacobian` §5.C; in `IntroImplicit.lean` the section "Level sets as leaves and fibres": the level sets as parallel slices near a regular point, the flow that carries one fibre onto the next, the spheres around a point, and the fibres of $x^3 - 3x + y^2$ counted piece by piece below, at and above its two critical values; Ehresmann's theorem is cited); then the book on the course plan (section "The Books Behind the Course": a paragraph that ends with the owner's sentence, and a table of five rows, book chapter → what it treats → lessons), in `dg_map`, in `intro_map` §6 and by section in five more lessons (`dg_curves_elastica`, `dg_plane_curves`, `dg_space_curves`, `dg_surfaces_curvature`, `ehg_exponential_map_curvatures`); the language of a first visit (`detectLanguage`). What stays with the owner: the DNS records of the domain and, after them, "Enforce HTTPS" in the settings of Pages |
| 16 | Chapter 7 split into four (the owner, 2027-01-02, looking at the contents of the chapter: „možda laplas, z i furije ne pripadaju ovom odeljku? Šta misliš, možda još nešto želiš da reorganizuješ. Daj mi predlog“; chosen through the dialog the same day: four chapters, and nothing more) | done 2027-01-02: the chapter "The Variational and Spectral Toolkit" had grown to thirteen lessons on four subjects, and its title described only the last two. It is now four chapters of Part One, in the same reading order: `linear-systems` (normal forms, the exponential of a matrix, normal modes, Lyapunov), `fourier` (Fourier series and transform, the discrete transform, wavelets, Laplace and Z), `logarithm-primes` (the logarithm, primes, the zeta function) and `toolkit` (the guide to the mathematical chapters of Gustafson & Sigal, and Morse theory), which stands right before the Bridge because most of the physics hangs on it. No lesson was rewritten or renamed; the numbers followed by themselves (the physics is chapters 11–14; the Reference Point `plancherel` is 8.1). Changed: the registry, the 🧭 line of eleven lessons, the course plan, the Bridge (its count of chapters, the table of crossings and the computed tables), and the three figure scripts (`figures/bridges_graph.py` now spaces the chapters by their number, `figures/refpoints_graph.py` keeps the labels of neighbouring chapters apart). Considered and not done, at the owner's word: the transforms do not go into Part Zero (two of them state Reference Points, which live in the spine, and wavelets and the FFT lean on lessons of the spine), and Quantum Mechanics and Curves and Surfaces stay one chapter each: one book, one chapter, one map |
| 17 | The chapter "Ships and Wings" (the owner, 2027-01-02: „na ono što radiš dodaj i“ a text on the design of hulls and wings, „dodati i kontekst o ovome u knjigu, naći pravo mesto i navesti neke rešene primere“; then a text on the metacentre; then „pogledaj novi pdf koji sam ubacio u books. Tamo o metacentru i stabilnosti broda ima svašta zanimljivo, a ima dosta geometrijskog konteksta“; then three items on wings that another assistant had asked about, Bredt's formulas, Prandtl's lifting line and the spar, „razmotri da razmotrimo neke od ovih stavki takođe“. Chosen through the dialog: a new chapter of five lessons; all three items on wings, briefly, in one lesson; this chapter first, then the collection after Zettili) | done 2027-01-02: chapter `ships-wings` of Part Two, right after Classical Mechanics, five lessons, each with its Lean file and a figure script that asserts every number of the text: `buoyancy_metacentre_stability` (Archimedes' law from the formula of Gauss and Ostrogradsky, the transfer of the wedge and $\overline{M_oF_o} = I_x/V$, the metacentre as a centre of curvature, two metacentres as principal axes, weights that move, free surfaces, the inclining experiment, rolling; `Buoyancy.lean`; ⛵), `ship_stability_curves_large_angles` (the F-curve, the C-curve and the M-curve as an evolute, the potential of a heeled ship as a support function, wall-sided and circular frames, a negative metacentric height, dynamic stability by equal areas, the square beam at every density; `ShipStability.lean`; 🚢), `hull_form_fair_lines_waves` (the lines of a ship and the coefficients of form, continuity of curvature, Bézier and B-spline curves, a circle as a rational curve, developable plates and the strain of a cap, the pressure across a streamline, deep-water waves, the Froude number, Kelvin's wedge from two circles, the bulb; `HullForm.lean`; 🛶), `wing_section_circulation_lift` (a plane flow as a holomorphic function, the cylinder with circulation, Blasius' formula, the theorem of Kutta and Joukowski for every flow holomorphic outside a disc, Kutta's condition at any angle of attack, the quarter chord, the neutral point of an aeroplane beside the metacentre; `WingSection.lean`; 🪁) and `wing_span_spar_torsion_box` (Helmholtz and the trailing sheet, Prandtl's lifting line with lift and induced drag as sums over sine coefficients, the ellipse as the least, the drag in terms of the span, winglets, the spar with moment as curvature, Bredt's formulas with the isoperimetric bound, closed against slit; `WingStructure.lean`; 🦅). The chapter states no Reference Point (thirty-two as before) and reads `stokes`, `spectral-theorem`, `lyapunov-fence`, `jacobi-models`, `winding-integral` and `plancherel`. Every new notion has its geometric reading (rule 12). The Lean map counts one hundred and one files; `work/p8/integrate.py` and `work/p8/mapsection.py` now spell the count up to 109 |
| 18 | A collection of examples after Zettili (the owner, 2027-01-02: „na ono sto vec radis dodaj i zadatak da pregledas novu knjigu koju sam ubacio u books … Ne treba da idemo previse u detalje, ali ako ima interesantnih primera ili nekih stvari koje smo preskocili a bitne su, obogatiti odeljak o kvantnoj mehanici“; chosen through the dialog: one new collection lesson; the book named in the map of quantum mechanics and in the lesson) | done 2027-01-02: `qm_examples_spin_scattering`, right after `spin_orbit_coupling`, ten examples in the format of phase 12, each with its picture from geometry (rule 12): a tilted Stern–Gerlach magnet (the half angle on the sphere), spin one (two spins one half), the cones of the vector model, two spins and the line of 21 cm, the Landé factor and the D lines of sodium in a field (the law of cosines), the dipole rule (parity and the triangle), the beta decay of tritium as a sudden change (an angle between two vectors), Born's approximation and Rutherford's formula (the chord of the sphere of momenta), the hard sphere with partial waves and the optical theorem (the circle of unitarity and Thales), two carbon nuclei that cannot be told apart (the mirror $\theta \mapsto \pi - \theta$). `QMExamplesSpin.lean`; `figures/qm_examples_spin_scattering.py` asserts every number; icon 🪀. The lesson rests on `mirror-observable`, `two-mirrors`, `spectral-theorem` and `plancherel`; the guides got their `> ➕ **In numbers**` lines; `qm_map` counts forty-two problems. The gradient and the length of the magnet in Example 1 are round numbers of ours (the original ones were not confirmed). The Lean map counts one hundred and two files |

Decisions of the owner that are easy to forget: the status box of the zeta lesson (`riemann_zeta.html`) stays as it is; the
Fields Medal lesson (`fields_medal_laureates.html`) stays, as an appendix; a rewritten old page gets an icon that no other page uses; the footer text "Generated by Antigravity" is not
to be changed without the owner's word; entropy stays (owner, 2026-12-29, asked about §5.E of
`qm_statistics_open_systems.html`, which follows §19.4 of Gustafson & Sigal): what was removed on 2026-12-27 is only the
material written on purpose about the mathematics behind AI, and entropy is a concept of physics too, so such sections
are not to be shortened or flagged. The book of Blažić and Bokan stays among the books of the course, and the sentence
on the lectures of professor Blažić on the course plan is the owner's (2027-01-02): do not reword it, and add nothing
about him that was not verified. Stages 5 and 6 of the introductory course (the hypergeometric lesson; the links in
the "🧰 0." lists) begin only at the owner's word (confirmed on 2027-01-02). A chapter that is the guided reading of one
book is not split, however long it grows (owner, 2027-01-02, asked about Quantum Mechanics and Curves and Surfaces), and
the lessons on Fourier, Laplace and Z stay in Part One.

## Git
Commit and push **only when the owner asks**. Branch `main` → `origin` (`github.com:opii/space`). End commit messages
with the attribution line the session provides.
