# space — Lean project

Small statements from the site **space**, checked by Lean 4 against Mathlib, plus two scripts that read Mathlib itself:

- `SpaceLean/` — verified examples used on the pages (twelve pentagons, Steiner networks, Plateau's angle, the Fisher
  information of a coin and the curvature −1/2 of the normal distributions, Euler's identity, quaternion rotations, the Cauchy formula, ζ(2) = π²/6, reflections and
  spin, comparison geometry, parallel transport by mirrors, crystal defects, hyperbolic mirrors and Born–Oppenheimer,
  the innermost orbit of a Kerr black hole with its energy, the clock of its disc and the turn of a gyroscope in orbit, its horizons, its ergosurface and the rigid turning of its horizon,
  mirrors before points: the codimension ladder, the ε-ball, the mirrors of
  colour and the Planck length, forces as curvature: Jacobi's metric with Kepler's three signs, Raychaudhuri's
  focusing, the optical metric and the Lorentz force from five dimensions, epicycles and epispheres: the curves and
  surfaces that pencils and bundles of mirrors draw, the law of the tangent and the chord, the frame equations with a
  constant curvature and the chords of the three epispheres, four maps of the hyperbolic plane: one distance on the
  hyperboloid, on Poincaré's disc, on Klein's disc and on the half-plane, mirrors as inversions, and the real
  matrices of determinant one as the motions, gluing and colouring: a surface as a word with its Euler
  characteristic, the counts behind connected sums and covers, the edge bound of a map and Heawood's number, seven
  colours on the torus, dimension: Moran's equation, the Hölder bound on the Hausdorff dimension from Mathlib, and
  the Hilbert curve on grids, the tractrix, the pseudosphere and pursuit: the chain and the catenary, the curvature
  −1/a² of the horn and its area, Bouguer's curve of pursuit, and the bound on a chase in the hyperbolic plane,
  Gauss–Bonnet at work: the area π − α − β of a triangle of the half-plane with a vertex at infinity, the ideal
  triangle of the area π, Girard's count of lunes, the octagon of the area 4π, Hurwitz's number, and the count that
  turns the formulas of the faces of a cut surface into 2πχ, Lagrangian mechanics: the first variation of the
  action by one integration by parts, the second variation of the oscillator and its sign, the computation in
  Noether's theorem, the normal modes of the double pendulum, the moments of a block, the stability of the three
  axes of a rigid body, and the momenta, the steady precession and the sleeping bound of the top, Hamiltonian
  mechanics: the Legendre transform of two kinetic energies, the linear algebra of Liouville's theorem, the rules
  of the Poisson bracket, the action of the oscillator, the canonical commutation relation with its two
  impossibility theorems, for matrices and for bounded operators, the inequality behind the uncertainty
  relation, and Groenewold's obstruction, Schwarzschild's black hole: the vacuum equation in one variable and its
  only solutions, the form of Eddington and Finkelstein, the effective potential with its circular orbits and the
  last stable one, the turn of the perihelion by the method of Lindstedt and Poincaré with bounds, the barrier
  of light at the photon sphere, and the first order of the bending of light, spin–orbit coupling: the two values of L·S, the three corrections of the fine structure of hydrogen, the Thomas half and the magic numbers of nuclei, a molecule in numbers: the swaps of identical particles, the two orbitals of the hydrogen molecular ion, the fourth root of Born and Oppenheimer and the hydrogen atom as the smallest molecule, Thurston's geometries: the brackets of the rotations and the frame method for the curvature of a
  left-invariant metric, the groups Nil and Sol, the cat map and the right-angled dodecahedron of hyperbolic space, normal forms: Schur's triangular form in every dimension, the spectral theorem for normal matrices, one matrix in its Jordan, Schur and split forms, pairs of quadratic forms and the Petrov types N and III, the Ricci flow: the factor of an Einstein metric, the three ordinary equations of a left-invariant metric with their conserved quantities, Hamilton's cigar as a steady soliton, the neck against the bells, the entropy of a Gaussian and the thin balls that no local collapsing forbids, the exponential of a matrix: its uniqueness as the solution of a linear system, the closed formulas for the plane, for Jordan blocks and for rotations, Liouville's formula for the determinant, and the bridges to Jacobi fields, parallel transport, Nil, boosts and Hamiltonian flows, the logarithm: the area under 1/t, all the values of the complex logarithm, the integral of dz/z around a closed curve as an integer multiple of 2πi, why only one term of a Laurent series has a residue, and the matrices without a real logarithm, primes and congruences: Mathlib's prime number theorem and Dirichlet's theorem restated, Chebyshev's functions as logarithms, the worked congruences, the index modulo a prime as a logarithm, and the primes in the unit classes, strings: ζ(−1) = −1/12 from Mathlib, the regulated sum in closed form, the critical dimensions 26 and 10, the counts of states of the first levels, T-duality of the spectrum on a circle, and the Chern classes of the quartic and the quintic, the Fields medals: Archimedes' sphere in a cylinder, the densities of the hexagonal, E₈ and Leech packings, progressions of primes, the Jones polynomial of the trefoil at three points, and the dimension of the moduli of surfaces)., manifolds and forms: the charts of the circle and the sphere, d∘d = 0, Green's formula on a rectangle and the angle form that is closed and not exact, bundles with a connection: Christoffel symbols of four metrics, transport as a matrix exponential, the loop integral of a field in two gauges, the Möbius band and Hopf's map, Lorentzian geometry: the reversed inequalities of Cauchy–Schwarz and of the triangle in dimensions two and four, boosts as exponentials and as pairs of mirrors, the accelerated clock and its horizon, Lyapunov stability: the definitions for a flow, the direct method with an explicit δ, decay at a rate, Lyapunov's equation in every dimension, the centre, the node, the saddle and the shear by the definitions, the energy of the pendulum with friction, and the exponents of the saddle and of Jacobi's equation, the Laplace and Z transforms: the rules of the derivative and of the shift, the two tables, the worked examples (a capacitor, an oscillator, resonance, Fibonacci, a loan), the map between the two planes and the resolvent in two cases, normal modes: a mode solves the equation, orthogonality for the masses, Rayleigh's quotient, zero modes and mirrors in every dimension, then coupled pendulums, the chain of masses, carbon dioxide, water and isotopes, Fourier analysis: the coefficients of the square and sawtooth waves, Euler's sum from Parseval's equality, the heat kernel, the algebra of the uncertainty relation and of Hurwitz's isoperimetric inequality, Mathlib's Plancherel theorem and Poisson's formula restated; the discrete transform for every N with circulant matrices, the step of the fast transform, aliasing and two filters; wavelets: the Haar step and the orthonormality of the Haar functions, Daubechies' four coefficients, the Mexican hat, tensor calculus by examples: the Christoffel symbols and the Riemann tensor of the rotating frame, of Rindler's frame, of Schwarzschild's metric, of the flat expanding universe and of a weak gravitational wave, the branch of the logarithm on the keyhole contour with the sums of residues of five real integrals, and quantum mechanics after Gustafson and Sigal in thirteen files `QM*.lean`: the concepts in finite dimension (`QMConcepts`), then one file for each guide: foundations (`QMFoundations`), spectrum and scattering (`QMSpectrum`), atoms and the Feshbach–Schur map (`QMPerturbation`), Born–Oppenheimer and the Berry phase (`QMAdiabatic`), many bodies (`QMManyBody`), mean fields and Fock space (`QMFock`), path integrals and semiclassics (`QMSemiclassics`), statistics and open systems (`QMStatistics`), photons and the renormalization group (`QMFields`), and solved examples with numbers and units: one particle (`QMExamplesOne`), atoms, molecules and many bodies (`QMExamplesAtoms`), tunnelling, heat, qubits and light (`QMExamplesLight`); they check the algebra and the finite-dimensional forms, and the theorems about unbounded operators stay cited
- `SpaceLean/SurfaceMetric.lean`, `SpaceLean/Variations.lean` and `SpaceLean/Flows.lean` — three theories that Mathlib does
  not have yet, built here from its calculus: the curvature of a metric on a piece of the plane (Christoffel symbols,
  Gauss's equation, parallel transport, Gauss–Bonnet for a coordinate rectangle); the calculus of variations on any normed
  space (the action, the Euler–Lagrange equation, Noether's theorem, geodesics, Hamilton's equations); and the flow of a
  vector field (its derivative in the starting point, Liouville's formula and theorem, Hamiltonian flows with the Poisson
  bracket, Poincaré's recurrence theorem, and the bracket of two fields as the gap of four short flows).
- `SpaceLean/Riemann.lean` and `SpaceLean/Vacuum.lean` — the geometry of a metric of any dimension and signature in a chart
  (Koszul's formula, the Riemann and Ricci tensors with their symmetries, Gauss's equation, parallel transport, geodesics,
  Jacobi fields, the Ricci flow of an Einstein metric), and on it Schwarzschild's theorem, with a cosmological constant too,
  its tides, and the Ricci tensor of the flat expanding universe.
- `SpaceLean/Loops.lean` — what a closed loop measures: the parallel transport around a small parallelogram is
  `1 - ε² F(u, v) + O(ε³)`, the parallelogram of autoparallels fails to close by `ε² T(u, v) + O(ε³)`, and around a whole
  region cut into patches a vector turns by the curvature inside.
- `SpaceLean/Epispheres.lean` — circles, horocycles, equidistant curves and their surfaces as one level of a pole: the law
  of the tangent and the chord with its converse, and the curvature `-1 + κ²` of an episphere in every dimension.
- `SpaceLean/GluedSurface.lean` — the theorem of Gauss and Bonnet for every surface glued from finitely many smooth patches:
  closed or with a boundary, orientable or not, with cone points or creases; polygons with geodesic sides, every torus,
  and the discrete theorem for a mesh of triangles.
- `SpaceLean/HyperbolicTriangle.lean` — every triangle of the hyperbolic plane: its area and the rotation left by the
  translations along its sides are the defect; the laws of sines and cosines, and Wigner's angle from the three sides.
- `SpaceLean/Stokes.lean` — Stokes' theorem on Mathlib's manifolds with boundary: forms on a manifold and their exterior
  derivative, the orientation, the integral by a partition of unity and its independence of the choice, and the theorem.
- `SpaceLean/Curves.lean` and `SpaceLean/Elastica.lean` — curves in a space of any dimension: the curvature in any
  parametrization, Fenchel's theorem and the bound `L · B ≥ 2π²`; the first variation of length and bending energy, the
  equation of the elastic curves with its multiplier, and the pendulum that their tangent is.
- `SpaceLean/Linking.lean` and `SpaceLean/Ribbon.lean` — the signed area that a map of a torus sweeps on the unit
  sphere is a whole multiple of `4π`, so Gauss's linking integral is a whole number that survives every deformation;
  the theorem of Călugăreanu, White and Fuller `Lk = Tw + Wr` for every closed ribbon, with its examples.
- `SpaceLean/OrderGeometry.lean` — a plane given by the axioms of incidence and order alone, with the theorem of
  Sylvester and Gallai, the two sides of a line, models (the Cartesian plane, a hemisphere) and counterexamples, the
  even–odd rule for polygons, orientation, and the five regular polyhedra.
- `SpaceLean/AbsoluteGeometry.lean` — continuity and the parallel axiom after Lučić's book: seven forms of the
  parallel axiom equivalent in every absolute plane, Dedekind's theorem, the boundary ray of the parallels, the
  theorem of Bravais, Pythagoras' theorem by the altitude, the power of a point, inversion and Heron's formula.
- `SpaceLean/Landscapes.lean` — energy landscapes: critical points and the algebra of the Morse inequalities, the
  mountain pass of the double well, the soap film between two rings (two catenoids, one or none; the fat one
  stable and the thin one unstable, by Jacobi's trick), avoided crossings with the probability of Landau and
  Zener, and Witten's deformation in one variable; the numbers of the lesson between bounds.
- `SpaceLean/Buoyancy.lean` — buoyancy and the metacentre: Archimedes' law from the formula of Gauss and Ostrogradsky for a body cut into blocks, the transfer of the wedge, the heeled box with its parabola of centres of buoyancy, a floating beam, weights that move, free surfaces, rolling; the numbers of the lesson between bounds.
- `SpaceLean/ShipStability.lean` — stability at large angles: the potential of a heeled ship for every curve of centres of buoyancy (the arm is its derivative; stable below the centre of curvature), wall-sided and circular frames, a negative metacentric height, dynamic stability (equal areas, the tangent from the origin), the square beam at every density.
- `SpaceLean/HullForm.lean` — the form of a hull: the coefficients of a parabolic hull, Bézier curves and the joint of a cubic B-spline, a circle as a rational curve (and no polynomial curve on a circle), developable surfaces and the strain of a spherical cap, the pressure across a streamline, the group velocity on deep water, Kelvin's angle from two circles, the amplitude of two waves and the wave resistance.
- `SpaceLean/WingSection.lean` — the wing section: the identity behind Blasius' formula, the theorem of Kutta and Joukowski for every flow holomorphic outside a disc (the force is $\rho U\Gamma$, at a right angle to the stream), the cylinder with circulation, Kutta's value of the circulation at any angle of attack, the lift coefficient, the quarter chord, the neutral point of an aeroplane; the numbers of the lesson between bounds.
- `SpaceLean/WingStructure.lean` — the whole wing: the sines are orthogonal on $[0, \pi]$, so the lift of a loading is its first coefficient and the induced drag the sum of $n A_n^2$, least for the ellipse; Glauert's integrals from their recurrence; the slope of lift and the drag in terms of the span; the beam (moment, deflection, second moment, caps); Bredt's formulas, the isoperimetric bound for the torsion constant, closed against slit; the numbers of the lesson between bounds.
- `SpaceLean/QMExamplesSpin.lean` — ten solved examples on spin, angular momentum and scattering (after Zettili): the tilted spin and its two probabilities, the rotation of spin one from the cube of its generator, the cones of the vector model, the two values of a pair of spins, the Landé factors and the ten lines of sodium, three dipole integrals, the overlap of two ground states, Rutherford's formula from the Born amplitude, the circle of unitarity with the optical theorem for a finite sum, and the factors four, two and one of identical nuclei at a right angle; the numbers between bounds.
- `SpaceLean/Mirrors.lean` and `SpaceLean/HilbertCurve.lean` — the plane built from its reflections (the three motions,
  pencils, epicycles, for Euclid's plane and the hyperbolic plane at once), and Hilbert's curve with its best constant.
- `SpaceLean/Intro*.lean` — Part Zero, the introductory course: one file for each of its lessons, with the definitions and
  theorems of the lesson stated in full (most of them are Mathlib's, restated in the words of the lesson) and with its
  worked examples. What the files do not check is listed in the lesson, under "What Lean Checks", and on the map of the
  course (`intro_map`, §5). Some of them prove what Mathlib does not have: `IntroCauchy.lean` Laurent's series and the
  theorem of Casorati and Weierstrass, `IntroConformal.lean` Rouché's theorem and the conformal bijections of the disc,
  and `IntroResidues.lean` the residue theorem (for a circle, for a closed path with corners in a convex region, where
  each residue counts with its winding number, and for a half-disc), the argument principle with poles, Jordan's lemma,
  and Euler's sum of the inverse squares from residues alone.
- `SpaceLean/ReferencePoints.lean` — the Reference Points of the textbook (⚓ on the pages, the map in lesson `bridges_map`): one
  theorem `RP_<key>` for the Reference Point with the key `<key>` (`RP_two_mirrors` for `two-mirrors`), proved from the lemmas of the other files, so that `lake build`
  checks the whole list in one place. `../tools/refpoints.py` checks that the pages and this file agree.
- `scripts/ConceptGraph.lean` — which concept is defined using which (the graphs in lesson `lean_concept_map`).
- `scripts/DocLinks.lean` — where a Mathlib name lives (used by `../tools/lean_links.py`).

Setup (once): install [elan](https://github.com/leanprover/elan), then `lake exe cache get && lake build`.
See `../CLAUDE.md`, section "Lean and Mathlib".
