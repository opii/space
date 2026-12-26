# space — Lean project

Small statements from the site **space**, checked by Lean 4 against Mathlib, plus two scripts that read Mathlib itself:

- `SpaceLean/` — verified examples used on the pages (twelve pentagons, Steiner networks, Plateau's angle, the Fisher
  information of a coin, Euler's identity, quaternion rotations, the Cauchy formula, ζ(2) = π²/6, reflections and
  spin, comparison geometry, parallel transport by mirrors, crystal defects, hyperbolic mirrors and Born–Oppenheimer,
  the innermost orbit of a Kerr black hole, mirrors before points: the codimension ladder, the ε-ball, the mirrors of
  colour and the Planck length, forces as curvature: Jacobi's metric with Kepler's three signs, Raychaudhuri's
  focusing, the optical metric and the Lorentz force from five dimensions).
- `scripts/ConceptGraph.lean` — which concept is defined using which (the graphs on page 49).
- `scripts/DocLinks.lean` — where a Mathlib name lives (used by `../tools/lean_links.py`).

Setup (once): install [elan](https://github.com/leanprover/elan), then `lake exe cache get && lake build`.
See `../CLAUDE.md`, section "Lean and Mathlib".
