import SpaceLean.Reflections
import SpaceLean.Comparison
import SpaceLean.Transport
import SpaceLean.Defects
import SpaceLean.HyperbolicQuantum
import SpaceLean.QuantumFirst
import SpaceLean.ForceCurvature
import SpaceLean.SurfaceMetric
import SpaceLean.Epicycles
import SpaceLean.Models
import SpaceLean.Surfaces
import SpaceLean.Dimension
import SpaceLean.HilbertCurve
import SpaceLean.GaussBonnet
import SpaceLean.GluedSurface
import SpaceLean.HyperbolicTriangle
import SpaceLean.Lagrange
import SpaceLean.Variations
import SpaceLean.Hamilton
import SpaceLean.Flows
import SpaceLean.RicciFlow
import SpaceLean.Riemann
import SpaceLean.NormalForms
import SpaceLean.MatrixExp
import SpaceLean.Logarithm
import SpaceLean.Manifolds
import SpaceLean.Stokes
import SpaceLean.Bundles
import SpaceLean.Lorentz
import SpaceLean.Stability
import SpaceLean.Transforms
import SpaceLean.NormalModes
import SpaceLean.Fourier
import SpaceLean.IntroAffine
import SpaceLean.Mirrors
import SpaceLean.Loops
import SpaceLean.Epispheres

/-!
# Reference Points: the statements of the spine on which the physics hangs (lesson `bridges_map`, the Bridge)

A *Reference Point* of the textbook is a named mathematical statement, with its hypotheses, on
which one physical law hangs directly. It has a key that never changes (`two-mirrors`), and on
the pages a number that follows the reading order (the chapter, then the order among the Reference
Points of the chapter); the number is computed from the registry and is not used here. This file
has one theorem `RP_<key>` (hyphens become underscores) for every Reference Point that Lean
supports, proved from the lemmas of the other files, so that `lake build` checks the whole list
in one place. A companion is named `RP_<key>_<what>`.

What a theorem here covers is said in its comment and, in the same words, in the box on the
page. *Lean* means that the statement itself is proved. *Lean, formula* means that Lean checks
the computation in a model, while the geometric theorem behind it is cited from a book, because
Mathlib has no curvature of a metric and no parallel transport yet. (For metrics on a piece of the
plane both are in `SurfaceMetric.lean`.)

| Reference Point | Lesson | Status | Theorem |
| :--- | :--- | :--- | :--- |
| `mirror-observable` · A mirror is an observable with two values | `ehg_congruence_pencils_bundles` | Lean | `RP_mirror_observable` |
| `two-mirrors` · Two mirrors make a motion | `ehg_congruence_pencils_bundles` | Lean | `RP_two_mirrors` |
| `triangle-defect` · The defect of a triangle is its area and its angle of rotation | `ehg_hyperbolic_horosphere` | Lean | `RP_triangle_defect` |
| `epicycle-curvature` · An epicycle is a curve of constant curvature | `ehg_epicycles_epispheres` | Lean | `RP_epicycle_curvature` |
| `three-epispheres` · The three epispheres carry the three geometries of constant curvature | `ehg_epicycles_epispheres` | Lean | `RP_three_epispheres` |
| `four-maps` · Four maps, one distance | `poincare_curves` | Lean | `RP_four_maps` |
| `determinant-one-motion` · Poincaré's observation: a matrix of determinant one is a motion | `poincare_curves` | Lean | `RP_determinant_one_motion` |
| `conformal-curvature` · Curvature of a conformal metric | `dg_surfaces_curvature` | Lean | `RP_conformal_curvature` |
| `gauss-bonnet-disc` · Curvature inside and turning along the edge make one full turn | `gauss_bonnet` | Lean | `RP_gauss_bonnet_disc` |
| `gauss-bonnet-closed` · The total curvature of a closed surface is fixed by its topology | `gauss_bonnet` | Lean | `RP_gauss_bonnet_closed` |
| `euler-gluing` · The Euler characteristic adds under gluing | `topological_gluing` | Lean, formula | `RP_euler_gluing` |
| `holder-dimension` · A Hölder map raises the dimension at most 1/α times | `fractals` | Lean | `RP_holder_dimension` |
| `hilbert-curve` · The Hilbert curve is continuous, onto and Hölder with the exponent ½ | `mapping_sphere_s2` | Lean | `RP_hilbert_curve` |
| `stokes` · Stokes' theorem: the integral of a derivative is an integral over the boundary | `manifolds_differential_forms` | Lean | `RP_stokes` |
| `holonomy-curvature` · Holonomy is the enclosed curvature | `mirrors_transport_lie_riemann` | Lean | `RP_holonomy_curvature` |
| `torsion-loop` · Torsion is the translation by which a loop fails to close | `rotating_frames_torsion_crystals` | Lean | `RP_torsion_loop` |
| `small-loop` · Curvature is the holonomy of a small loop | `bundles_connection` | Lean | `RP_small_loop` |
| `jacobi-models` · Jacobi's equation and the three models | `ehg_exponential_map_curvatures` | Lean | `RP_jacobi_models` |
| `gauss-equation-sign` · Gauss's equation with a sign | `ehg_exponential_map_curvatures` | Lean | `RP_gauss_equation_sign` |
| `ricci-einstein` · The Ricci flow only rescales an Einstein metric | `perelman_poincare` | Lean | `RP_ricci_einstein` |
| `longest-path` · The straight timelike path is the longest | `lorentzian_geometry` | Lean | `RP_longest_path` |
| `spectral-theorem` · A self-adjoint operator has an orthonormal basis of eigenvectors | `normal_forms_jordan_schur` | Lean | `RP_spectral_theorem` |
| `exponential-solution` · The exponential is the one solution of a linear system | `linear_systems_matrix_exponential` | Lean | `RP_exponential_solution` |
| `normal-modes` · A pair of forms has a basis of normal modes | `normal_modes_small_oscillations` | Lean | `RP_normal_modes` |
| `lyapunov-fence` · A function that does not grow along the flow fences the equilibrium | `lyapunov_stability` | Lean | `RP_lyapunov_fence` |
| `plancherel` · The Fourier transform is unitary and turns the derivative into a multiplication | `fourier_series_transform` | Lean | `RP_plancherel` |
| `resolvent-laplace` · The resolvent is the Laplace transform of the propagator | `laplace_z_transforms` | Lean | `RP_resolvent_laplace` |
| `winding-integral` · The integral of dz/z counts windings | `logarithm_inverse_exponential` | Lean | `RP_winding_integral` |
| `moving-projection` · Two nearby mirrors of a moving projection | `qm_math_toolbox` | Lean | `RP_moving_projection` |
| `euler-lagrange` · Stationary action is the Euler–Lagrange equation | `qm_math_toolbox` | Lean | `RP_euler_lagrange` |
| `liouville-symplectic` · A Hamiltonian flow keeps the symplectic form, and with it the volume | `qm_math_toolbox` | Lean | `RP_liouville_symplectic` |
| `noether-momentum` · A symmetry conserves its momentum; on a circle the momentum is an integer | `qm_math_toolbox` | Lean | `RP_noether_momentum` |
-/

open Real Matrix
open scoped NNReal

namespace ReferencePoints

/-! ## `mirror-observable` · A mirror is an observable with two values -/

section Mirror

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- **Reference Point `mirror-observable`** (Lean). An involution `S` of an algebra over `ℝ` (`S² = 1`) splits
into the two projections `P = (1 + S)/2` and `Q = (1 - S)/2`: they are idempotent, annihilate each
other, add up to `1`, and `S = P - Q` acts as `+1` on `P` and as `-1` on `Q`. Conversely every
projection `P` gives the involution `2P - 1`. -/
theorem RP_mirror_observable (S : A) (hS : S * S = 1) :
    ((1 / 2 : ℝ) • (1 + S)) * ((1 / 2 : ℝ) • (1 + S)) = (1 / 2 : ℝ) • (1 + S) ∧
    ((1 / 2 : ℝ) • (1 - S)) * ((1 / 2 : ℝ) • (1 - S)) = (1 / 2 : ℝ) • (1 - S) ∧
    ((1 / 2 : ℝ) • (1 + S)) * ((1 / 2 : ℝ) • (1 - S)) = 0 ∧
    ((1 / 2 : ℝ) • (1 - S)) * ((1 / 2 : ℝ) • (1 + S)) = 0 ∧
    (1 / 2 : ℝ) • (1 + S) + (1 / 2 : ℝ) • (1 - S) = 1 ∧
    (1 / 2 : ℝ) • (1 + S) - (1 / 2 : ℝ) • (1 - S) = S ∧
    S * ((1 / 2 : ℝ) • (1 + S)) = (1 / 2 : ℝ) • (1 + S) ∧
    S * ((1 / 2 : ℝ) • (1 - S)) = -((1 / 2 : ℝ) • (1 - S)) ∧
    ∀ P : A, P * P = P → (2 * P - 1) * (2 * P - 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun P hP => HyperbolicQuantum.mirror_sq P hP⟩
  · simp only [smul_mul_smul_comm, mul_add, add_mul, mul_one, one_mul, hS]
    module
  · simp only [smul_mul_smul_comm, mul_sub, sub_mul, mul_one, one_mul, hS]
    module
  · simp only [smul_mul_smul_comm, mul_sub, add_mul, mul_one, one_mul, hS]
    module
  · simp only [smul_mul_smul_comm, mul_add, sub_mul, mul_one, one_mul, hS]
    module
  · module
  · module
  · simp only [mul_smul_comm, mul_add, mul_one, hS]
    module
  · simp only [mul_smul_comm, mul_sub, mul_one, hS]
    module

/-- If the involution is self-adjoint, so are its two projections: the two subspaces are
orthogonal, and `S` is an observable with the values `+1` and `-1`. -/
theorem RP_mirror_observable_selfAdjoint [StarRing A] [StarModule ℝ A] (S : A) (hS : star S = S) :
    star ((1 / 2 : ℝ) • (1 + S)) = (1 / 2 : ℝ) • (1 + S) ∧
    star ((1 / 2 : ℝ) • (1 - S)) = (1 / 2 : ℝ) • (1 - S) := by
  constructor <;> simp [star_smul, hS]

end Mirror

/-! ## `two-mirrors` · Two mirrors make a motion -/

/-- **Reference Point `two-mirrors`** (Lean). `X` is an absolute plane: Euclid's plane, the
hyperbolic plane, or one of them with another unit of length. A mirror is told by distances alone:
an isometry that is not the identity and keeps two different points. (1) Every isometry is a
product of two mirrors or of three, and never both: the products of two are the direct isometries.
(2) If the lines `a`, `b` are perpendicular to the line `s` at `A` and `B`, the product carries `A`
to `C = S_b A`, `B` is the midpoint of `A C`, and `s` slides along itself by `2 A B`. (3) For lines
of one pencil, `S_b S_a = S_c S_d` exactly when the reflection in a line of the same pencil carries
`a` to `c` and `b` to `d`. -/
theorem RP_two_mirrors {X : Type*} [MetricSpace X] [Mirrors.AbsolutePlane X] :
    (∀ f : X → X, Isometry f →
      ((∃ a b, Mirrors.IsMirror a ∧ Mirrors.IsMirror b ∧ f = b ∘ a) ↔
        ¬ ∃ a b c, Mirrors.IsMirror a ∧ Mirrors.IsMirror b ∧ Mirrors.IsMirror c ∧
          f = c ∘ b ∘ a)) ∧
    (∀ a b s : X → X, Mirrors.IsMirror a → Mirrors.IsMirror b → Mirrors.IsMirror s →
      Mirrors.Perp a s → Mirrors.Perp b s →
      ∀ A B : X, a A = A ∧ s A = A → b B = B ∧ s B = B →
        b (a A) = b A ∧ (dist A B = dist B (b A) ∧ dist A (b A) = 2 * dist A B) ∧
        ∀ Z, s Z = Z → s (b (a Z)) = b (a Z) ∧ dist Z (b (a Z)) = 2 * dist A B) ∧
    (∀ P : Set (X → X), Mirrors.IsPencil P → ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
      (b ∘ a = c ∘ d ↔ ∃ m ∈ P, m '' Mirrors.axis a = Mirrors.axis c ∧
        m '' Mirrors.axis b = Mirrors.axis d)) :=
  ⟨fun _ hf => Mirrors.direct_or_indirect hf,
    fun _ _ _ ha hb hs h1 h2 _ _ hA hB => Mirrors.translation_points ha hb hs h1 h2 hA hB,
    fun _ hP _ ha _ hb _ hc _ hd => Mirrors.same_motion_iff hP ha hb hc hd⟩

/-- **What *direct* means.** In every absolute plane a product of mirrors is a product of two
exactly when their number is even. In coordinates the products of two mirrors are the isometries
that keep the orientation: in Euclid's plane the maps `z ↦ u z + v` with `|u| = 1`, in the half-plane
the maps `z ↦ (a z + b) / (c z + d)` with `a d - b c = 1`. -/
theorem RP_two_mirrors_direct {X : Type*} [MetricSpace X] [Mirrors.AbsolutePlane X] :
    (∀ l : List (X → X), (∀ m ∈ l, Mirrors.IsMirror m) → (Even l.length ↔
      ∃ a b, Mirrors.IsMirror a ∧ Mirrors.IsMirror b ∧ Mirrors.product l = b ∘ a)) ∧
    (∀ f : ℂ → ℂ, (∃ a b, Mirrors.IsMirror a ∧ Mirrors.IsMirror b ∧ f = b ∘ a) ↔
      ∃ u v : ℂ, ‖u‖ = 1 ∧ ∀ z, f z = u * z + v) ∧
    ∀ f : UpperHalfPlane → UpperHalfPlane,
      (∃ a b, Mirrors.IsMirror a ∧ Mirrors.IsMirror b ∧ f = b ∘ a) ↔
        ∃ g : SpecialLinearGroup (Fin 2) ℝ, ∀ z, f z = g • z :=
  ⟨fun _ hl => Mirrors.even_iff_two hl, fun _ => Mirrors.euclid_two_iff,
    fun _ => Mirrors.half_two_iff⟩

/-- **Euclid's plane.** Mirrors through `O` at the angles `α` and `β` make the rotation about `O` by
`2 (β - α)`; mirrors perpendicular to `s` at `A` and `B` make the translation by `2 (B - A)`. -/
theorem RP_two_mirrors_euclid {a b : ℂ → ℂ} (ha : Mirrors.IsMirror a) (hb : Mirrors.IsMirror b) :
    (∀ (O : ℂ) (α β : ℝ),
      Mirrors.axis a = {z | ∃ t : ℝ, z = O + t * Complex.exp (α * Complex.I)} →
      Mirrors.axis b = {z | ∃ t : ℝ, z = O + t * Complex.exp (β * Complex.I)} →
      ∀ z, b (a z) = O + Complex.exp ((2 * (β - α) : ℝ) * Complex.I) * (z - O)) ∧
    ∀ s, Mirrors.IsMirror s → Mirrors.Perp a s → Mirrors.Perp b s → ∀ A B : ℂ,
      a A = A ∧ s A = A → b B = B ∧ s B = B → ∀ z, b (a z) = z + 2 * (B - A) :=
  ⟨fun _ _ _ hα hβ => Mirrors.euclid_rotation ha hb hα hβ,
    fun _ hs h1 h2 _ _ hA hB => Mirrors.euclid_translation ha hb hs h1 h2 hA hB⟩

/-- **The hyperbolic plane.** In the disc coordinate at `O` (`Mirrors.polar`) mirrors through `O` at
the angles `α` and `β` make the rotation by `2 (β - α)`. Mirrors perpendicular to `s` at `A` and `B`
make, up to an isometry that carries `s` to the imaginary axis, the dilation `z ↦ e^{2d} z` with
`d = A B`. Two different mirrors with a common end `Ω` make the third motion, the horocyclic
rotation: up to an isometry `z ↦ z + 2`, it keeps no point of the plane and on the edge only `Ω`. -/
theorem RP_two_mirrors_half {a b : UpperHalfPlane → UpperHalfPlane} (ha : Mirrors.IsMirror a)
    (hb : Mirrors.IsMirror b) :
    (∀ (O : UpperHalfPlane) (α β : ℝ),
      Mirrors.axis a = {z | ∃ t : ℝ, Mirrors.polar O z = t * Complex.exp (α * Complex.I)} →
      Mirrors.axis b = {z | ∃ t : ℝ, Mirrors.polar O z = t * Complex.exp (β * Complex.I)} →
      ∀ z, Mirrors.polar O (b (a z))
        = Complex.exp ((2 * (β - α) : ℝ) * Complex.I) * Mirrors.polar O z) ∧
    (∀ s, Mirrors.IsMirror s → Mirrors.Perp a s → Mirrors.Perp b s → ∀ A B : UpperHalfPlane,
      a A = A ∧ s A = A → b B = B ∧ s B = B →
        ∃ e : UpperHalfPlane ≃ᵢ UpperHalfPlane, (∀ z, s z = z ↔ (e z).re = 0) ∧
          ∀ z, (e (b (a z)) : ℂ) = Real.exp (2 * dist A B) * e z) ∧
    (a ≠ b → ∀ Ω, Ω ∈ Mirrors.edge a → Ω ∈ Mirrors.edge b →
      (∀ z, b (a z) ≠ z) ∧ Mirrors.edge (b ∘ a) = {Ω} ∧
        ∃ e : UpperHalfPlane ≃ᵢ UpperHalfPlane, ∀ z, (e (b (a z)) : ℂ) = e z + 2) :=
  ⟨fun _ _ _ hα hβ => Mirrors.half_rotation ha hb hα hβ,
    fun _ hs h1 h2 _ _ hA hB => Mirrors.half_translation ha hb hs h1 h2 hA hB,
    fun h Ω h1 h2 => ⟨((Mirrors.three_motions ha hb h).2.2 Ω h1 h2).1,
      ((Mirrors.three_motions ha hb h).2.2 Ω h1 h2).2,
      (Mirrors.horocyclic ha hb h h1 h2).imp fun _ he z => (he z).2.2⟩⟩

/-- **The pencil, and why the reflection is taken in one of its lines.** Two different lines lie in
exactly one pencil. Two different perpendiculars `a`, `b` of a line `s` are carried by `S_s` to
themselves, and yet `S_b S_a ≠ S_a S_b`. If one of the two lines moves, `a ≠ c` or `b ≠ d`, any
mirror that carries `a` to `c` and `b` to `d` will do. -/
theorem RP_two_mirrors_pencil {X : Type*} [MetricSpace X] [Mirrors.AbsolutePlane X] :
    (∀ a b : X → X, Mirrors.IsMirror a → Mirrors.IsMirror b → a ≠ b →
      ∃! P : Set (X → X), Mirrors.IsPencil P ∧ a ∈ P ∧ b ∈ P) ∧
    (∀ a b s : X → X, Mirrors.IsMirror a → Mirrors.IsMirror b → Mirrors.IsMirror s → a ≠ b →
      Mirrors.Perp a s → Mirrors.Perp b s →
        s '' Mirrors.axis a = Mirrors.axis a ∧ s '' Mirrors.axis b = Mirrors.axis b ∧
          b ∘ a ≠ a ∘ b) ∧
    (∀ P : Set (X → X), Mirrors.IsPencil P → ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, ∀ d ∈ P,
      a ≠ c ∨ b ≠ d →
      (b ∘ a = c ∘ d ↔ ∃ m, Mirrors.IsMirror m ∧ m '' Mirrors.axis a = Mirrors.axis c ∧
        m '' Mirrors.axis b = Mirrors.axis d)) :=
  ⟨fun _ _ ha hb hab => Mirrors.one_pencil ha hb hab,
    fun _ _ _ ha hb hs hab h1 h2 => Mirrors.axis_needed ha hb hs hab h1 h2,
    fun _ hP _ ha _ hb _ hc _ hd h => Mirrors.same_motion_moved hP ha hb hc hd h⟩

/-- **The same computation with matrices**, as the physics uses it: in the Euclidean plane the
mirrors at the angles `α`, `β` give the rotation by `2(β - α)`; two point mirrors at `a`, `b` give
the translation by `2(b - a)`; in the hyperbolic plane (the hyperboloid model) two line mirrors
with a common perpendicular, at the distance `d`, give the boost of rapidity `2d`. -/
theorem RP_two_mirrors_models {G : Type*} [AddCommGroup G] :
    (∀ α β : ℝ, Reflections.reflMat β * Reflections.reflMat α
      = Reflections.rotMat (2 * (β - α))) ∧
    (∀ a b x : G, Equiv.pointReflection b (Equiv.pointReflection a x)
      = x + 2 • (b - a)) ∧
    (∀ (d : ℝ) (x : Fin 3 → ℝ),
      HyperbolicQuantum.lineMirror ![sinh d, cosh d, 0]
          (HyperbolicQuantum.lineMirror ![0, 1, 0] x)
        = (HyperbolicQuantum.boostX (2 * d)).mulVec x) :=
  ⟨Reflections.reflMat_mul, Transport.pointRefl_comp,
    HyperbolicQuantum.lineMirror_lineMirror⟩

/-! ## `triangle-defect` · The defect of a triangle is its area and its angle of rotation -/

/-- **Reference Point `triangle-defect`** (Lean). The points of the hyperbolic plane are the vectors
`⟪x, x⟫ = -1` of a space of dimension three with a symmetric form, `P`, `Q`, `R` are the corners of any
triangle, and `N` is the unit normal of the line `PQ` on the side of `R` (`HypTriangle.Tri`). The unit
of length is `k`. Then the area of the triangle is its defect `δ`, and the translations along the
sides `P → Q → R → P`, each a product of two mirrors (`HypTriangle.carry`), leave the rotation about
`P` by `-δ`, counted from the direction of `Q` toward `R`: against the sense of the walk. -/
theorem RP_triangle_defect {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {P Q R N : V} (h : HypTriangle.Tri B P Q R N) {δ : ℝ}
    (defect : δ = π - (HypTriangle.angle B P Q R + HypTriangle.angle B Q R P +
      HypTriangle.angle B R P Q)) :
    HypTriangle.areaAbout P (HypTriangle.toward B P Q) N (HypTriangle.hull P Q R) = δ ∧
      ∀ x, HypTriangle.carry B R P (HypTriangle.carry B Q R (HypTriangle.carry B P Q x)) =
        HypTriangle.spin B P (HypTriangle.toward B P Q) N (-δ) x := by
  subst defect
  exact ⟨h.area, h.around⟩

/-- Companion of `triangle-defect`: area is defect for every polygon with geodesic sides in any surface of
the constant curvature `-1 / k²`, cut into smooth patches (`Glued.Surface`), `(m - 2) π` less the sum
of the angles at its `m` corners. For a triangle this is `k² (π - α - β - γ)`. -/
theorem RP_triangle_defect_area {V ι ν : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    [DecidableEq ι] [Fintype ν] [DecidableEq ν] {B : V → V →L[ℝ] V →L[ℝ] ℝ} {r : ι → ℝ × ℝ → V}
    {vertex : ι × Fin 4 → ν} (S : Glued.Surface B r vertex) (loops : S.rim.card = S.innerᶜ.card)
    (disc : S.chi = 1) (geodesic : ∀ e ∉ S.inner, Glued.bending B (r e.1) e.2 = 0) {k : ℝ}
    (hk : k ≠ 0) (curvature : ∀ i, ∀ p ∈ IntroStokes.square, (Glued.pull B (r i)).K p = -1 / k ^ 2)
    {corners : Finset ν} (hc : corners ⊆ S.rim)
    (straight : ∀ x ∈ S.rim \ corners, Glued.angleAt B r vertex x = π) :
    ∑ i, Glued.area B (r i) =
      k ^ 2 * ((corners.card - 2) * π - ∑ x ∈ corners, Glued.angleAt B r vertex x) :=
  HypTriangle.polygon_defect S loops disc geodesic hk curvature hc straight

/-- Companion of `triangle-defect`: around a polygon `P, q 0, …, q (n + 1)` that is cut from `P` into
triangles, the defects add up. This is the axis of a gyroscope after a closed walk through the space
of velocities, in thin triangles with a corner at rest. -/
theorem RP_triangle_defect_polygon {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {P : V} (n : ℕ) {q M : ℕ → V}
    (h : ∀ i ≤ n, HypTriangle.Tri B P (q i) (q (i + 1)) (M i))
    (turn : ∀ i < n, M (i + 1) = cos (HypTriangle.angle B P (q i) (q (i + 1))) • M i -
      sin (HypTriangle.angle B P (q i) (q (i + 1))) • HypTriangle.toward B P (q i)) (x : V) :
    HypTriangle.carry B (q (n + 1)) P
        (HypTriangle.walk B q (n + 1) (HypTriangle.carry B P (q 0) x)) =
      HypTriangle.spin B P (HypTriangle.toward B P (q 0)) (M 0) (-∑ i ∈ Finset.range (n + 1),
        (π - (HypTriangle.angle B P (q i) (q (i + 1)) + HypTriangle.angle B (q i) (q (i + 1)) P +
          HypTriangle.angle B (q (i + 1)) P (q i)))) x :=
  HypTriangle.fan n h turn x

/-- Companion of `triangle-defect`: the defect is positive, and the three sides `a`, `b`, `c` give it by
`1 + cos δ = (1 + cosh a + cosh b + cosh c)² / ((1 + cosh a)(1 + cosh b)(1 + cosh c))`, Wigner's
rotation of two boosts in any directions. -/
theorem RP_triangle_defect_sides {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} {P Q R N : V} (h : HypTriangle.Tri B P Q R N) {δ : ℝ}
    (defect : δ = π - (HypTriangle.angle B P Q R + HypTriangle.angle B Q R P +
      HypTriangle.angle B R P Q)) :
    0 < δ ∧ 1 + cos δ = (1 + cosh (HypTriangle.gap B Q R) + cosh (HypTriangle.gap B R P) +
        cosh (HypTriangle.gap B P Q)) ^ 2 / ((1 + cosh (HypTriangle.gap B Q R)) *
          (1 + cosh (HypTriangle.gap B R P)) * (1 + cosh (HypTriangle.gap B P Q))) := by
  subst defect
  exact ⟨by linarith [h.defect_pos], h.wigner⟩

/-- Companion of `triangle-defect`, as the physics uses it: two perpendicular boosts of rapidities `a`,
`b` (translations of the hyperbolic plane along the legs of a right triangle) equal one boost along
the hypotenuse times a rotation, and the angle of that rotation is the defect
`π - (π/2 + A + B)` of the triangle. -/
theorem RP_triangle_defect_boosts (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HyperbolicQuantum.boostY b * HyperbolicQuantum.boostX a
        = HyperbolicQuantum.pureBoost (cosh a * cosh b) (sinh a) (cosh a * sinh b)
            * HyperbolicQuantum.rotS (HyperbolicQuantum.wignerAngle a b) ∧
      HyperbolicQuantum.wignerAngle a b
        = π / 2 - arctan (tanh a / sinh b) - arctan (tanh b / sinh a) :=
  ⟨HyperbolicQuantum.wigner_decomposition a b, HyperbolicQuantum.wignerAngle_eq_defect a b ha hb⟩

/-! ## `epicycle-curvature` · An epicycle is a curve of constant curvature -/

/-- **Reference Point `epicycle-curvature`** (Lean). The points of the hyperbolic plane are the vectors
with `⟪x, x⟫ = -1` in a space of dimension three with a symmetric form (`Epispheres.plane`), and an
epicycle is a level `⟪x, w⟫ = κ` of a pole `w` with `⟪w, w⟫ = 1 - κ²` (`Epispheres.On`). `P` and `Q`
are points of the epicycle at the distance `c > 0`, `cosh c = -⟪P, Q⟫`, and `β` is the angle at `P`
between the unit tangent `T` and the chord, which leaves `P` in the direction
`(Q - cosh c P) / sinh c`. Then `sin β = κ tanh (c/2)`, with one number `κ` for all chords. -/
theorem RP_epicycle_curvature {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ X Y, B X Y = B Y X) (hd : Module.finrank ℝ V = 3)
    {w P Q T : V} {κ c β : ℝ} (hκ : 0 ≤ κ) (hP : Epispheres.On B w κ P) (hQ : Epispheres.On B w κ Q)
    (hT : B T T = 1) (hPT : B P T = 0) (hTw : B T w = 0) (hc : 0 < c) (hβ₀ : 0 ≤ β) (hβπ : β ≤ π)
    (dist : -B P Q = cosh c) (angle : cos β = B T ((sinh c)⁻¹ • (Q - cosh c • P))) :
    sin β = κ * tanh (c / 2) :=
  Epispheres.tangent_chord hs hd hκ hP hQ hT hPT hTw hc hβ₀ hβπ dist angle

/-- Companion of `epicycle-curvature`: the three values of `κ`. The circle of radius `r` and centre `C`
has `κ = coth r`, a level of a vector on the light cone, a horocycle, `κ = 1`, the equidistant curve
at the height `d` over the line `u⊥` has `κ = tanh d`; and every epicycle is one of these. The same
holds for the epispheres of a space of any dimension. -/
theorem RP_epicycle_curvature_kinds {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} :
    (∀ (C x : V) (r : ℝ), 0 < r → B C C = -1 → B x x = -1 →
      (-B x C = cosh r ↔ Epispheres.On B (-(sinh r)⁻¹ • C) (cosh r / sinh r) x)) ∧
    (∀ (w x : V) (s : ℝ), s ≠ 0 → B w w = 0 → B x x = -1 →
      (B x w = s ↔ Epispheres.On B (s⁻¹ • w) 1 x)) ∧
    (∀ (u x : V) (d : ℝ), B u u = 1 → B x x = -1 →
      (B x u = sinh d ↔ Epispheres.On B ((cosh d)⁻¹ • u) (tanh d) x)) ∧
    (∀ (w : V) (κ : ℝ), 0 ≤ κ → B w w = 1 - κ ^ 2 →
      (κ < 1 → ∃ u d, 0 ≤ d ∧ B u u = 1 ∧ κ = tanh d ∧ w = (cosh d)⁻¹ • u) ∧
        (κ = 1 → B w w = 0) ∧
        (1 < κ → ∃ C r, 0 < r ∧ B C C = -1 ∧ κ = cosh r / sinh r ∧ w = -(sinh r)⁻¹ • C)) :=
  ⟨fun _ _ _ hr hC hx => Epispheres.sphere_iff hr hC hx,
    fun _ _ _ hs hw hx => Epispheres.horo_iff hs hw hx,
    fun _ _ _ hu hx => Epispheres.equidistant_iff hu hx, fun _ _ hκ hw => Epispheres.kinds hκ hw⟩

open Filter Topology in
/-- Companion of `epicycle-curvature`: `κ` is the limit of `2β / c` for the angles `β` that short chords
make with the tangent. -/
theorem RP_epicycle_curvature_limit {κ : ℝ} {β : ℝ → ℝ}
    (h : ∀ᶠ c in 𝓝[>] (0 : ℝ), 0 ≤ β c ∧ β c ≤ π / 2 ∧ sin (β c) = κ * tanh (c / 2)) :
    Tendsto (fun c => 2 * β c / c) (𝓝[>] 0) (𝓝 κ) :=
  Epispheres.curvature_limit h

/-- Companion of `epicycle-curvature`: the frame of an epicycle at unit speed, with the unit normal
`N = w + κP`, satisfies `P' = T`, `T' = P - κN`, `N' = κT`. In the hyperboloid `T' - P` is the
covariant acceleration (`Epispheres.covariant_acceleration`), so `κ` is the geodesic curvature, the
same at every point. -/
theorem RP_epicycle_curvature_frame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ X Y, B X Y = B Y X) (hd : Module.finrank ℝ V = 3) {w : V}
    {κ t : ℝ} {I : Set ℝ} (hI : IsOpen I) {P T T' : ℝ → V} (on : ∀ s ∈ I, Epispheres.On B w κ (P s))
    (hP : ∀ s ∈ I, HasDerivAt P (T s) s) (unit : ∀ s ∈ I, B (T s) (T s) = 1)
    (hT : ∀ s ∈ I, HasDerivAt T (T' s) s) (ht : t ∈ I) :
    Epispheres.Frame B (P t) (T t) (w + κ • P t) ∧ T' t = P t - κ • (w + κ • P t) ∧
      HasDerivAt (fun s => w + κ • P s) (κ • T t) t :=
  Epispheres.frame_equations hs hd hI on hP unit hT ht

/-- Companion of `epicycle-curvature`, the converse: a curve of class `C²` with a constant geodesic
curvature `κ`, run at unit speed over an interval, is an arc of an epicycle of the curvature `κ`,
because the vector `N - κP` does not change. -/
theorem RP_epicycle_curvature_converse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ X Y, B X Y = B Y X) (hd : Module.finrank ℝ V = 3) {κ : ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hc : IsPreconnected I) (ne : I.Nonempty) {P T N : ℝ → V}
    (fr : ∀ s ∈ I, Epispheres.Frame B (P s) (T s) (N s)) (hN : ContinuousOn N I)
    (hP : ∀ s ∈ I, HasDerivAt P (T s) s) (hT : ∀ s ∈ I, HasDerivAt T (P s - κ • N s) s) :
    ∃ w, ∀ s ∈ I, Epispheres.On B w κ (P s) :=
  Epispheres.constant_curvature hs hd hI hc ne fr hN hP hT

/-- Companion of `epicycle-curvature`, Euclid's case: on a circle of radius `R` the chord of length `c`
meets the tangent under the angle `β` with `sin β = κ c / 2`, `κ = 1 / R`. -/
theorem RP_epicycle_curvature_euclid {O P Q T : EuclideanSpace ℝ (Fin 2)} {R c β : ℝ} (hR : 0 < R)
    (hP : ‖P - O‖ = R) (hQ : ‖Q - O‖ = R) (hT : ‖T‖ = 1) (hPT : inner ℝ (P - O) T = 0)
    (hc : 0 < c) (dist : ‖Q - P‖ = c) (hβ₀ : 0 ≤ β) (hβπ : β ≤ π)
    (angle : cos β = inner ℝ T (Q - P) / c) : sin β = 1 / R * c / 2 :=
  Epispheres.euclid_tangent_chord hR hP hQ hT hPT hc dist hβ₀ hβπ angle

/-- Companion of `epicycle-curvature`: the law on the three standard curves of the hyperboloid model, the
circle of radius `r` about `(1, 0, 0)`, the horocycle and the equidistant of height `d`. -/
theorem RP_epicycle_curvature_curves :
    (∀ r φ c β : ℝ, 0 < r → 0 < c → 0 ≤ β → β ≤ π →
      -HyperbolicQuantum.mink (Epicycles.circlePt r 0) (Epicycles.circlePt r φ) = cosh c →
      cos β = HyperbolicQuantum.mink (Epicycles.circleTan 0) (Epicycles.circlePt r φ) / sinh c →
      sin β = cosh r / sinh r * tanh (c / 2)) ∧
    (∀ u c β : ℝ, 0 < c → 0 ≤ β → β ≤ π →
      -HyperbolicQuantum.mink (Epicycles.horoPt 0) (Epicycles.horoPt u) = cosh c →
      cos β = HyperbolicQuantum.mink (Epicycles.horoTan 0) (Epicycles.horoPt u) / sinh c →
      sin β = tanh (c / 2)) ∧
    (∀ d a c β : ℝ, 0 ≤ d → 0 < c → 0 ≤ β → β ≤ π →
      -HyperbolicQuantum.mink (Epicycles.equiPt d 0) (Epicycles.equiPt d a) = cosh c →
      cos β = HyperbolicQuantum.mink (Epicycles.equiTan 0) (Epicycles.equiPt d a) / sinh c →
      sin β = tanh d * tanh (c / 2)) :=
  ⟨fun _ _ _ _ hr hc h0 hπ hd ha => Epicycles.circle_tangent_chord hr hc h0 hπ hd ha,
    fun _ _ _ hc h0 hπ hd ha => Epicycles.horo_tangent_chord hc h0 hπ hd ha,
    fun _ _ _ _ hd0 hc h0 hπ hd ha => Epicycles.equi_tangent_chord hd0 hc h0 hπ hd ha⟩

/-- Companion of `epicycle-curvature`: the moving frames of the three standard curves. In the parameter of the
group that slides the curve (the arc length is `sinh r · φ`, `u`, `cosh d · a`) the frame
equations are `P' = f T`, `T' = f P - f' N`, `N' = f' T` with `f = sinh r`, `1`, `cosh d`; in
the arc length `T' = P - κ N`, `N' = κ T` with `κ = f'/f = coth r`, `1`, `tanh d`. -/
theorem RP_epicycle_curvature_curves_frame (r d φ u a : ℝ) :
    (HasDerivAt (fun t => Epicycles.circlePt r t) (sinh r • Epicycles.circleTan φ) φ ∧
      HasDerivAt Epicycles.circleTan
        (sinh r • Epicycles.circlePt r φ - cosh r • Epicycles.circleNor r φ) φ ∧
      HasDerivAt (fun t => Epicycles.circleNor r t) (cosh r • Epicycles.circleTan φ) φ) ∧
    (HasDerivAt Epicycles.horoPt (Epicycles.horoTan u) u ∧
      HasDerivAt Epicycles.horoTan (Epicycles.horoPt u - Epicycles.horoNor u) u ∧
      HasDerivAt Epicycles.horoNor (Epicycles.horoTan u) u) ∧
    (HasDerivAt (fun t => Epicycles.equiPt d t) (cosh d • Epicycles.equiTan a) a ∧
      HasDerivAt Epicycles.equiTan
        (cosh d • Epicycles.equiPt d a - sinh d • Epicycles.equiNor d a) a ∧
      HasDerivAt (fun t => Epicycles.equiNor d t) (sinh d • Epicycles.equiTan a) a) :=
  ⟨Epicycles.circle_frenet r φ, Epicycles.horo_frenet u, Epicycles.equi_frenet d a⟩

/-- An epicycle is a plane section of the hyperboloid: a mirror of the pencil with the pole `w`
keeps the level `⟪x, w⟫`, and two different points of the hyperbolic plane on one level are
mirror images of each other in a line of the pencil. -/
theorem RP_epicycle_curvature_section (w x y : Fin 3 → ℝ) :
    (∀ u : Fin 3 → ℝ, HyperbolicQuantum.mink u w = 0 →
      HyperbolicQuantum.mink (HyperbolicQuantum.lineMirror u x) w = HyperbolicQuantum.mink x w) ∧
    (HyperbolicQuantum.mink x x = -1 → HyperbolicQuantum.mink y y = -1 → 0 < x 0 → 0 < y 0 →
      x ≠ y → HyperbolicQuantum.mink x w = HyperbolicQuantum.mink y w →
      HyperbolicQuantum.mink (HyperbolicQuantum.unitNormal (y - x))
          (HyperbolicQuantum.unitNormal (y - x)) = 1 ∧
        HyperbolicQuantum.mink (HyperbolicQuantum.unitNormal (y - x)) w = 0 ∧
        HyperbolicQuantum.lineMirror (HyperbolicQuantum.unitNormal (y - x)) x = y) :=
  ⟨fun u hu => Epicycles.lineMirror_level u w x hu,
    fun hx hy ex ey hne h => Epicycles.level_mirror w x y hx hy ex ey hne h⟩

/-! ## `three-epispheres` · The three epispheres carry the three geometries of constant curvature -/

open Riemann in
/-- **Reference Point `three-epispheres`** (Lean). The points of hyperbolic space, of any dimension, are the
vectors with `⟪x, x⟫ = -1` in a space with a symmetric form `B` that is not degenerate, and `f` is
a chart of the episphere with the pole `w` and the curvature `κ` (`Epispheres.On`; `κ = coth r`, `1`,
`tanh d` by `RP_epicycle_curvature_kinds`). The unit normal `n = w + κf` changes by `Dn = κ Df`, so
every point is umbilic; and with its own distances, the metric `g'` that `B` gives to the chart, the
episphere has the constant curvature `-1 + κ²`. For the three kinds this is `1/sinh² r`, `0` and
`-1/cosh² d`. -/
theorem RP_three_epispheres {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ F + 2) {w : V} {κ : ℝ}
    {g' : F → F →L[ℝ] F →L[ℝ] ℝ} {U' : Set F} {f : F → V} (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) Set.univ f) (on : ∀ z ∈ U', Epispheres.On B w κ (f z)) :
    (∀ y ∈ U', B (w + κ • f y) (w + κ • f y) = 1 ∧ B (w + κ • f y) (f y) = 0 ∧
      (∀ X, B (w + κ • f y) (fderiv ℝ f y X) = 0) ∧
      ∀ X, fderiv ℝ (fun z => w + κ • f z) y X = κ • fderiv ℝ f y X) ∧
    HasConstCurv g' U' (-1 + κ ^ 2) ∧
    (∀ r d : ℝ, sinh r ≠ 0 →
      -1 + (cosh r / sinh r) ^ 2 = 1 / sinh r ^ 2 ∧ -1 + (1 : ℝ) ^ 2 = 0 ∧
        -1 + tanh d ^ 2 = -(1 / cosh d ^ 2)) :=
  ⟨fun _ hy => Epispheres.umbilic hs hg'.isOpen (hf.smooth.differentiableOn (by norm_num)) on hy,
    Epispheres.episphere_curvature hs hn hdim hg' hf on,
    fun r d hr => Epicycles.gauss_epispheres r d hr⟩

/-- Companion of `three-epispheres`: the section by the plane `m⊥` is an epicycle. A plane through the
normal has `⟪w, m⟫ = 0`, and the epicycle has the same pole and the same curvature `κ`; otherwise
the curvature is `κ / √(1 - ⟪w, m⟫²)`, as in the theorem of Meusnier. -/
theorem RP_three_epispheres_plane_section {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ X Y, B X Y = B Y X) {w x m : V} {κ : ℝ} (hm : B m m = 1)
    (h : Epispheres.On B w κ x) (hx : B x m = 0) (cut : B w m ^ 2 < 1) :
    B (w + κ • x) m = B w m ∧
      Epispheres.On B ((√(1 - B w m ^ 2))⁻¹ • (w - B w m • m)) (κ / √(1 - B w m ^ 2)) x ∧
      B ((√(1 - B w m ^ 2))⁻¹ • (w - B w m • m)) m = 0 :=
  Epispheres.plane_section hs hm h hx cut

/-- Companion of `three-epispheres`: a mirror of the bundle leads from a point `x` of the episphere to any
other point `y`, and the mirrors of the bundle keep the episphere. -/
theorem RP_three_epispheres_mirrors {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ X Y, B X Y = B Y X) {w x : V} {κ : ℝ}
    (hx : Epispheres.On B w κ x) :
    (∀ u, B u u = 1 → B u w = 0 → Epispheres.On B w κ (Epispheres.mirror B u x)) ∧
      ∀ y, Epispheres.On B w κ y → 1 < -B x y →
        ∃ u, B u u = 1 ∧ B u w = 0 ∧ Epispheres.mirror B u x = y :=
  ⟨fun _ hu huw => Epispheres.mirror_on hs hu huw hx,
    fun _ hy far => Epispheres.mirror_between hs hx hy far⟩

/-- Companion of `three-epispheres`, the chords. In the hyperboloid model of hyperbolic space the
Minkowski chords of the three epispheres are: on the sphere of radius `r`, `sinh r` times the
chords of the unit sphere of Euclidean space; on the horosphere, the chords of the Euclidean
plane; on the equidistant surface of height `d`, `cosh d` times the chords of the hyperbolic
plane. The synthetic theorems are Lučić, Theorems 19.1, 19.3, 32.12 and 32.14. -/
theorem RP_three_epispheres_chords :
    (∀ (r : ℝ) (n n' : Fin 3 → ℝ),
      HyperbolicQuantum.mink4 (Epicycles.spherePt r n - Epicycles.spherePt r n')
          (Epicycles.spherePt r n - Epicycles.spherePt r n')
        = sinh r ^ 2 * ((n 0 - n' 0) ^ 2 + (n 1 - n' 1) ^ 2 + (n 2 - n' 2) ^ 2)) ∧
    (∀ a b a' b' : ℝ,
      HyperbolicQuantum.mink4 (HyperbolicQuantum.horo a b - HyperbolicQuantum.horo a' b')
          (HyperbolicQuantum.horo a b - HyperbolicQuantum.horo a' b')
        = (a - a') ^ 2 + (b - b') ^ 2) ∧
    (∀ (d : ℝ) (p q : Fin 3 → ℝ),
      HyperbolicQuantum.mink4 (Epicycles.equiSurfPt d p - Epicycles.equiSurfPt d q)
          (Epicycles.equiSurfPt d p - Epicycles.equiSurfPt d q)
        = cosh d ^ 2 * HyperbolicQuantum.mink (p - q) (p - q)) :=
  ⟨Epicycles.sphere_chord, HyperbolicQuantum.horo_flat, Epicycles.equiSurf_chord⟩

/-- The section of each episphere by a plane through a line of its bundle is the epicycle of the
same kind and size (the model of Lučić, Theorem 19.1). -/
theorem RP_three_epispheres_sections (r d φ a u : ℝ) :
    Epicycles.spherePt r ![cos φ, 0, sin φ] = Epicycles.slice (Epicycles.circlePt r φ) ∧
      HyperbolicQuantum.horo u 0 = Epicycles.slice (Epicycles.horoPt u) ∧
      Epicycles.equiSurfPt d ![cosh a, sinh a, 0] = Epicycles.slice (Epicycles.equiPt d a) :=
  Epicycles.episphere_sections r d φ a u

/-! ## `four-maps` · Four maps, one distance -/

/-- **Reference Point `four-maps`** (Lean). Let `x`, `y` be points of the upper sheet of the
hyperboloid `⟪x, x⟫ = -1`, and `z = (x₁ + i x₂)/(1 + x₀)`, `k = (x₁, x₂)/x₀`,
`w = (x₁ + i)/(x₀ - x₂)` their places on Poincaré's disc, on Klein's disc and on the half-plane.
Then `-⟪x, y⟫` equals `1 + 2|z - z'|²/((1 - |z|²)(1 - |z'|²))`,
`(1 - k·k')/√((1 - |k|²)(1 - |k'|²))` and `1 + |w - w'|²/(2 Im w Im w')`, and it is the hyperbolic
cosine of the distance of Mathlib's `UpperHalfPlane`. The rest of the statement is in the three
companions below. That the disc with its mirrors satisfies the axioms of the hyperbolic plane is
Lučić, Theorem 34.5, which is cited. -/
theorem RP_four_maps (x y : Fin 3 → ℝ) (hx : Models.OnSheet x) (hy : Models.OnSheet y) :
    1 + 2 * Complex.normSq (Models.disc x - Models.disc y)
          / ((1 - Complex.normSq (Models.disc x)) * (1 - Complex.normSq (Models.disc y)))
        = -HyperbolicQuantum.mink x y ∧
    (1 - ((Models.klein x).re * (Models.klein y).re + (Models.klein x).im * (Models.klein y).im))
          / √((1 - Complex.normSq (Models.klein x)) * (1 - Complex.normSq (Models.klein y)))
        = -HyperbolicQuantum.mink x y ∧
    1 + Complex.normSq (Models.half x - Models.half y)
          / (2 * (Models.half x).im * (Models.half y).im)
        = -HyperbolicQuantum.mink x y ∧
    cosh (dist (Models.toHalf x hx) (Models.toHalf y hy)) = -HyperbolicQuantum.mink x y :=
  ⟨Models.disc_dist hx hy, Models.klein_dist hx hy, Models.half_dist hx hy,
    Models.cosh_dist_toHalf hx hy⟩

/-- **The two length elements.** `Models.ofDisc z` is the point of the sheet over the point `z` of
Poincaré's disc. When `w` comes to `z`, the distance on the sheet over Euclid's distance on the disc
tends to `2/(1 - |z|²)`; on the half-plane the limit is `1/Im τ`. Both limits are the same from
every side: the maps are conformal. The metrics with these factors have the curvature `-1`. -/
theorem RP_four_maps_metric :
    (∀ z : ℂ, ‖z‖ < 1 → Models.OnSheet (Models.ofDisc z) ∧ Models.disc (Models.ofDisc z) = z) ∧
    (∀ z : ℂ, ‖z‖ < 1 → Filter.Tendsto
      (fun w => arcosh (-HyperbolicQuantum.mink (Models.ofDisc w) (Models.ofDisc z)) / ‖w - z‖)
      (nhdsWithin z {z}ᶜ) (nhds (2 / (1 - ‖z‖ ^ 2)))) ∧
    (∀ τ : UpperHalfPlane, Filter.Tendsto
      (fun w : UpperHalfPlane => dist w τ / ‖(w : ℂ) - τ‖)
      (nhdsWithin τ {τ}ᶜ) (nhds (1 / τ.im))) ∧
    (∀ p : ℝ × ℝ, p.1 ^ 2 + p.2 ^ 2 < 1 →
      (SurfaceMetric.conformal fun q => (2 / (1 - (q.1 ^ 2 + q.2 ^ 2))) ^ 2).K p = -1) ∧
    (∀ p : ℝ × ℝ, 0 < p.2 → (SurfaceMetric.conformal fun q => (q.2⁻¹) ^ 2).K p = -1) :=
  ⟨fun _ hz => Models.ofDisc_spec hz, fun _ hz => Models.disc_length_element hz,
    Models.half_length_element, fun _ h => SurfaceMetric.K_disc h,
    fun _ h => SurfaceMetric.K_half_plane h⟩

/-- **The mirrors on the disc.** Let `⟪u, u⟫ = 1`. For `u₀ ≠ 0` the mirror in the line `u^⊥` is the
inversion in the circle with the centre `c = (u₁ + i u₂)/u₀` and the radius `√(|c|² - 1)`; that
circle is orthogonal to the unit circle, because at a common point the two radii are perpendicular.
For `u₀ = 0` the mirror is the reflection `z ↦ -e² z̄` in the diameter perpendicular to
`e = u₁ + i u₂`. -/
theorem RP_four_maps_mirror (u : Fin 3 → ℝ) (hu : HyperbolicQuantum.mink u u = 1) :
    (u 0 ≠ 0 → ∀ c : ℂ, c = ⟨u 1 / u 0, u 2 / u 0⟩ → 1 < Complex.normSq c ∧
      (∀ x, Models.OnSheet x → Models.disc (HyperbolicQuantum.lineMirror u x)
        = EuclideanGeometry.inversion c √(Complex.normSq c - 1) (Models.disc x)) ∧
      ∀ p : ℂ, Complex.normSq p = 1 → Complex.normSq (p - c) = Complex.normSq c - 1 →
        inner ℝ p (p - c) = 0) ∧
    (u 0 = 0 → ∀ x, Models.disc (HyperbolicQuantum.lineMirror u x)
        = -(⟨u 1, u 2⟩ : ℂ) ^ 2 * (starRingEnd ℂ) (Models.disc x)) := by
  refine ⟨fun h c hc => ?_, fun h x => Models.disc_lineMirror_diameter hu h⟩
  have h1 : 1 < Complex.normSq c := by
    rw [hc, Models.normSq_centre hu h]
    exact lt_add_of_pos_right 1 (by positivity)
  refine ⟨h1, fun x hx => ?_, fun p hp hpc => Models.absolute_orthogonal hp hpc⟩
  rw [Models.disc_lineMirror hu h hx, ← hc, Models.discMirror_eq_inversion h1.le]

/-- **The passages and the two radii.** `k = 2z/(1 + |z|²)` and `w = (z + i)/(iz + 1)`; a point of
the sheet at the distance `d` from `(1, 0, 0)` lies at the radius `tanh (d/2)` on Poincaré's disc
and at the radius `tanh d` on Klein's. -/
theorem RP_four_maps_maps (x : Fin 3 → ℝ) (hx : Models.OnSheet x) :
    Models.klein x = ((2 / (1 + Complex.normSq (Models.disc x)) : ℝ) : ℂ) * Models.disc x ∧
    Models.half x = (Models.disc x + Complex.I) / (Complex.I * Models.disc x + 1) ∧
    ‖Models.disc x‖
      = tanh (dist (Models.toHalf ![1, 0, 0] Models.onSheet_base) (Models.toHalf x hx) / 2) ∧
    ‖Models.klein x‖
      = tanh (dist (Models.toHalf ![1, 0, 0] Models.onSheet_base) (Models.toHalf x hx)) :=
  ⟨Models.klein_disc hx, Models.half_disc hx, Models.radii hx⟩

/-! ## `determinant-one-motion` · Poincaré's observation: a matrix of determinant one is a motion -/

/-- **Reference Point `determinant-one-motion`** (Lean). Write a vector of `ℝ^{1,2}` as the symmetric matrix
`X = !![x₀ + x₂, x₁; x₁, x₀ - x₂]`, with `det X = -⟪x, x⟫`. For a real matrix `A` of determinant
one the map `X ↦ A X Aᵀ` keeps the product `⟪·, ·⟫` and the upper sheet, on the half-plane it is
the Möbius map `w ↦ (a w + b)/(c w + d)`, and `-A` gives the same map. That every product of two
mirrors is such a map is `RP_determinant_one_motion_all`. -/
theorem RP_determinant_one_motion (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.det = 1) :
    (∀ x : Fin 3 → ℝ, (Models.symMat x).det = -HyperbolicQuantum.mink x x) ∧
    (∀ x : Fin 3 → ℝ, Models.symMat (Models.sl2Act A x) = A * Models.symMat x * Aᵀ) ∧
    (∀ x y : Fin 3 → ℝ,
      HyperbolicQuantum.mink (Models.sl2Act A x) (Models.sl2Act A y) = HyperbolicQuantum.mink x y) ∧
    (∀ x : Fin 3 → ℝ, Models.OnSheet x → Models.OnSheet (Models.sl2Act A x)) ∧
    (∀ x : Fin 3 → ℝ, Models.OnSheet x →
      Models.half (Models.sl2Act A x)
        = ((A 0 0 : ℂ) * Models.half x + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * Models.half x + (A 1 1 : ℂ))) ∧
    (∀ x : Fin 3 → ℝ, Models.sl2Act (-A) x = Models.sl2Act A x) :=
  ⟨Models.det_symMat, Models.symMat_sl2Act A, Models.sl2Act_mink hA,
    fun _ hx => Models.sl2Act_sheet hA hx, fun _ hx => Models.half_sl2Act hA hx,
    Models.sl2Act_neg A⟩

/-- **Half parameters.** The matrix `diag (e^{η/2}, e^{-η/2})` is the boost of rapidity `η` (the
translation of the hyperbolic plane by `η`), and the rotation matrix of the angle `θ/2` is the
rotation by `θ`. -/
theorem RP_determinant_one_motion_half (η θ : ℝ) (x : Fin 3 → ℝ) :
    Models.sl2Act (HyperbolicQuantum.filterMat η) x = (HyperbolicQuantum.boostY η).mulVec x ∧
    Models.sl2Act !![cos (θ / 2), sin (θ / 2); -sin (θ / 2), cos (θ / 2)] x
      = (HyperbolicQuantum.rotS θ).mulVec x :=
  ⟨Models.sl2Act_filter η x, Models.sl2Act_rot θ x⟩

/-- **Mathlib's action.** The map to `UpperHalfPlane` carries `X ↦ A X Aᵀ` to the action of
`SL(2, ℝ)` on the upper half-plane, which Mathlib proves to be isometric. -/
theorem RP_determinant_one_motion_mathlib (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (x : Fin 3 → ℝ)
    (hx : Models.OnSheet x) :
    g • Models.toHalf x hx
      = Models.toHalf (Models.sl2Act g x) (Models.sl2Act_sheet g.det_coe hx) :=
  Models.toHalf_smul g hx

/-- **Every motion, from exactly two matrices.** A mirror of the half-plane is an isometry that is not
the identity and keeps two different points (`Models.IsMirror`). The products of two mirrors are
exactly the actions of the matrices of determinant one, and two such matrices are one motion exactly
when they are equal up to the sign. -/
theorem RP_determinant_one_motion_all :
    (∀ f : UpperHalfPlane → UpperHalfPlane,
      (∃ m n, Models.IsMirror m ∧ Models.IsMirror n ∧ ∀ z, f z = n (m z)) ↔
        ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∀ z, f z = g • z) ∧
    (∀ g h : Matrix.SpecialLinearGroup (Fin 2) ℝ,
      (∀ z : UpperHalfPlane, g • z = h • z) ↔ h = g ∨ h = -g) :=
  ⟨fun _ => Models.two_mirrors_iff, Models.same_motion_iff⟩

/-- **The trace test.** For a matrix of determinant one other than `1` and `-1`: a trace of absolute
value less than `2` means one fixed point inside the plane and none on its edge (a rotation), equal
to `2` none inside and one on the edge (a horocyclic rotation), greater than `2` none inside and two
on the edge (a translation along the line between them). -/
theorem RP_determinant_one_motion_trace {g : GL (Fin 2) ℝ} (h : g.val.det = 1)
    (h1 : g ≠ 1) (h2 : g ≠ -1) :
    (|g.val.trace| < 2 ∧ (∃! z : UpperHalfPlane, g • z = z) ∧
      ∀ c : OnePoint ℝ, g • c ≠ c) ∨
    (|g.val.trace| = 2 ∧ (∀ z : UpperHalfPlane, g • z ≠ z) ∧
      ∃! c : OnePoint ℝ, g • c = c) ∨
    (2 < |g.val.trace| ∧ (∀ z : UpperHalfPlane, g • z ≠ z) ∧
      ∃ p q : OnePoint ℝ, p ≠ q ∧ ∀ c, g • c = c ↔ c = p ∨ c = q) :=
  IntroAffine.half_plane_types h h1 h2

/-! ## `moving-projection` · Two nearby mirrors of a moving projection -/

/-- **Reference Point `moving-projection`** (Lean). For a differentiable family of projections `P(s)` in a normed
algebra, with the mirrors `S(s) = 2P(s) - 1`: `P' P + P P' = P'`, `P P' P = 0`, the derivative of
`S(s) S(t)` at `s = t` is `2 [P', P]`, and `[[P', P], P] = P'`. -/
theorem RP_moving_projection {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (P : ℝ → A) (P' : A) (t : ℝ)
    (hP : ∀ s, P s * P s = P s) (hd : HasDerivAt P P' t) :
    P' * P t + P t * P' = P' ∧ P t * P' * P t = 0 ∧
      HasDerivAt (fun s => (2 * P s - 1) * (2 * P t - 1)) (2 * (P' * P t - P t * P')) t ∧
      (P' * P t - P t * P') * P t - P t * (P' * P t - P t * P') = P' := by
  have h := HyperbolicQuantum.deriv_projection P P' t hP hd
  exact ⟨h, HyperbolicQuantum.proj_deriv_offdiag (P t) P' (hP t) h,
    HyperbolicQuantum.kato_generator P P' t hP hd,
    HyperbolicQuantum.kato_intertwine (P t) P' (hP t) h⟩

/-! ## `noether-momentum` · A symmetry conserves its momentum; on a circle the momentum is an integer -/

/-- **Reference Point `noether-momentum`** (Lean). Let `L(q, q', t)` be a differentiable Lagrangian
that does not change when `q` is shifted along `e`. Then along every solution of the Euler–Lagrange
equations the momentum `∂L/∂q' · e` keeps its value. On a circle the equation `-iħ f' = p f`, that
is `f' = i (p / ħ) f`, has a solution other than zero with the period `2π` exactly when `p = n ħ`
with an integer `n`; the reason is that `e^{2πik} = 1` exactly for an integer `k`. -/
theorem RP_noether_momentum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (∀ (L : E × E × ℝ → ℝ) (e : E), Differentiable ℝ L →
      (∀ x v t (s : ℝ), L (x + s • e, v, t) = L (x, v, t)) → ∀ (φ : ℝ → E) (a b : ℝ),
        (∀ t ∈ Set.Icc a b, Variations.EulerLagrange L φ t) →
          ∀ t ∈ Set.Icc a b, Variations.momentum L φ t e = Variations.momentum L φ a e) ∧
    (∀ ħ p : ℝ, ħ ≠ 0 → ((∃ f : ℝ → ℂ, f ≠ 0 ∧ (∀ x, f (x + 2 * π) = f x) ∧
      ∀ x, HasDerivAt f (Complex.I * (p / ħ) * f x) x) ↔ ∃ n : ℤ, p = n * ħ)) ∧
    (∀ k : ℝ, Complex.exp (k * (2 * π) * Complex.I) = 1 ↔ ∃ n : ℤ, k = n) :=
  ⟨fun _ _ hL hcyc _ _ _ h => Variations.cyclic hL hcyc h,
    fun _ _ hħ => Variations.momentum_on_circle hħ, ForceCurvature.charge_quantized⟩

/-- Companion of `noether-momentum`: **Noether's theorem** for any family of maps `h_s(x) = H(s, x)`
of the class `C²` with `h_0 = id`. If it leaves the Lagrangian unchanged,
`L(h_s(x), Dh_s(x) v, t) = L(x, v, t)`, the momentum in the direction `d h_s / ds` at `s = 0` is
conserved along every solution. -/
theorem RP_noether_momentum_symmetry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E × E × ℝ → ℝ} (hL : Differentiable ℝ L) {H : ℝ × E → E} (hH : ContDiff ℝ 2 H)
    (h0 : ∀ x, H (0, x) = x)
    (hinv : ∀ s x v t, L (H (s, x), fderiv ℝ (fun y => H (s, y)) x v, t) = L (x, v, t))
    {φ : ℝ → E} (hφ : Differentiable ℝ φ) {a b : ℝ}
    (h : ∀ t ∈ Set.Icc a b, Variations.EulerLagrange L φ t) :
    ∀ t ∈ Set.Icc a b, Variations.momentum L φ t (deriv (fun s => H (s, φ t)) 0) =
      Variations.momentum L φ a (deriv (fun s => H (s, φ a)) 0) :=
  Variations.noether hL hH h0 hinv hφ h

/-- Companion of `noether-momentum`: the Hamiltonian form. If `H(e^{sA} q, e^{-sA*} p) = H(q, p)` for
every `s`, then the bracket of `H` with `Q(q, p) = ⟪p, A q⟫` is zero and `Q` is conserved along every
solution of Hamilton's equations. -/
theorem RP_noether_momentum_bracket {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {H : V × V → ℝ} (hH : Differentiable ℝ H) (A : V →L[ℝ] V)
    (hinv : ∀ (s : ℝ) (q p : V), H (NormedSpace.exp (s • A) q,
      NormedSpace.exp (s • -ContinuousLinearMap.adjoint A) p) = H (q, p)) :
    (∀ x : V × V, fderiv ℝ H x (A x.1, -ContinuousLinearMap.adjoint A x.2) = 0) ∧
      ∀ (φ : ℝ → V × V) (a b : ℝ), Differentiable ℝ φ →
        (∀ t ∈ Set.Icc a b, Variations.EulerLagrange (Variations.phaseL H) φ t) →
          ∀ t ∈ Set.Icc a b, inner ℝ (φ t).2 (A (φ t).1) = inner ℝ (φ a).2 (A (φ a).1) :=
  Variations.noether_hamiltonian hH A hinv

/-! ## `euler-lagrange` · Stationary action is the Euler–Lagrange equation -/

/-- **Reference Point `euler-lagrange`** (Lean). Let the Lagrangian `L(x, v, t)` and the path `φ`
be of the class `C²`, with values in any real normed space (`ℝᵐ` on the page). Along every variation
`ξ` of the class `C¹` that vanishes at both ends the derivative of the action is
`∫ (∂L/∂x - d/dt ∂L/∂v) · ξ dt`; and `φ` is a critical point of the action among the paths with the
same ends exactly when it solves the Euler–Lagrange equation on the whole interval. -/
theorem RP_euler_lagrange {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E × E × ℝ → ℝ} (hL : ContDiff ℝ 2 L) {φ : ℝ → E} (hφ : ContDiff ℝ 2 φ) {a b : ℝ}
    (hab : a < b) :
    (∀ ξ : ℝ → E, ContDiff ℝ 1 ξ → ξ a = 0 → ξ b = 0 →
      HasDerivAt (fun s : ℝ => Variations.action L a b (φ + s • ξ))
        (∫ t in a..b, (Variations.dX L (Variations.jet φ t) -
          deriv (Variations.momentum L φ) t) (ξ t)) 0) ∧
    ((∀ ξ : ℝ → E, ContDiff ℝ 1 ξ → ξ a = 0 → ξ b = 0 →
      HasDerivAt (fun s : ℝ => Variations.action L a b (φ + s • ξ)) 0 0) ↔
        ∀ t ∈ Set.Icc a b, Variations.EulerLagrange L φ t) :=
  ⟨fun _ hξ ha hb => Variations.first_variation isOpen_univ hL.contDiffOn hφ hξ
      (fun _ _ => Set.mem_univ _) ha hb,
    Variations.critical_iff isOpen_univ hL.contDiffOn hφ hab fun _ _ => Set.mem_univ _⟩

/-- Companion of `euler-lagrange`: a free motion. For a metric `g` of any signature, of the class
`C²` on an open set, the critical paths of `∫ g(φ', φ') / 2 dt` are the solutions of the equation of
a geodesic, with the Christoffel symbols of the first kind. -/
theorem RP_euler_lagrange_geodesic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ x u v, g x u v = g x v u) {U : Set E} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 2 g U) {φ : ℝ → E} (hφ : ContDiff ℝ 2 φ) {a b : ℝ} (hab : a < b)
    (hφU : ∀ t ∈ Set.Icc a b, φ t ∈ U) :
    (∀ ξ : ℝ → E, ContDiff ℝ 1 ξ → ξ a = 0 → ξ b = 0 →
      HasDerivAt (fun s : ℝ => Variations.action (Variations.kinetic g) a b (φ + s • ξ)) 0 0) ↔
      ∀ t ∈ Set.Icc a b, ∀ w, g (φ t) (deriv (deriv φ) t) w +
        Variations.christoffel g (φ t) (deriv φ t) (deriv φ t) w = 0 :=
  Variations.geodesic_critical hs hU hg hφ hab hφU

/-- Companion of `euler-lagrange`: Hamilton's equations `q' = ∂H/∂p`, `p' = -∂H/∂q` are the
Euler–Lagrange equations of the action `∫ (p · q' - H) dt` in the phase space. -/
theorem RP_euler_lagrange_hamilton {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {H : V × V → ℝ} (hH : Differentiable ℝ H) {φ : ℝ → V × V} (hφ : Differentiable ℝ φ) {t : ℝ} :
    Variations.EulerLagrange (Variations.phaseL H) φ t ↔
      ∀ w, inner ℝ w (deriv φ t).1 = fderiv ℝ H (φ t) (0, w) ∧
        inner ℝ (deriv φ t).2 w = -fderiv ℝ H (φ t) (w, 0) :=
  Variations.hamilton_iff hH hφ

/-! ## `liouville-symplectic` · A Hamiltonian flow keeps the symplectic form, and with it the volume -/

/-- **Reference Point `liouville-symplectic`** (Lean). Let `H` be a function of class `C²` on an open set
`U` of the phase space, and `Φ` the flow of Hamilton's equations for the points of an open set `W` and
the times of `[0, T]`. Then every `Φ t` has a derivative `M` at every point of `W`, with `Mᵀ J M = J`
and `det M = 1`, and the volume of every measurable part of `W` stays the same. Here `Matrix.J` is
Mathlib's matrix, the negative of the `J` of the page; the statement is the same for `J` and for `-J`. -/
theorem RP_liouville_symplectic {l : Type*} [DecidableEq l] [Fintype l] {H : (l ⊕ l → ℝ) → ℝ}
    {U W : Set (l ⊕ l → ℝ)} (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) (hW : IsOpen W) {T : ℝ}
    {Φ : ℝ → (l ⊕ l → ℝ) → l ⊕ l → ℝ} (hΦ : Flows.IsFlow (Flows.hamiltonField H) U W T Φ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    (∀ z ∈ W, ∃ M : Matrix (l ⊕ l) (l ⊕ l) ℝ,
      HasFDerivAt (Φ t) (LinearMap.toContinuousLinearMap M.mulVecLin) z ∧
        Mᵀ * Matrix.J l ℝ * M = Matrix.J l ℝ ∧ M.det = 1) ∧
      ∀ S ⊆ W, MeasurableSet S →
        MeasureTheory.volume (Φ t '' S) = MeasureTheory.volume S :=
  Flows.hamilton_flow hU hH hW hΦ ht

/-- Companion of `liouville-symplectic`: the flow exists. If a solution `γ` of Hamilton's equations
stays in `U` for the times of `[0, T]`, then so do the solutions from all the points of a ball around
`γ 0`; and near every point of `U` there is a flow for a short time. -/
theorem RP_liouville_symplectic_flow {l : Type*} [DecidableEq l] [Fintype l] {H : (l ⊕ l → ℝ) → ℝ}
    {U : Set (l ⊕ l → ℝ)} (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) :
    (∀ T : ℝ, 0 ≤ T → ∀ γ : ℝ → l ⊕ l → ℝ, Flows.IsSolution (Flows.hamiltonField H) U T γ →
      ∃ r > 0, ∃ Φ : ℝ → (l ⊕ l → ℝ) → l ⊕ l → ℝ,
        Flows.IsFlow (Flows.hamiltonField H) U (Metric.ball (γ 0) r) T Φ ∧
          ∀ t ∈ Set.Icc 0 T, Φ t (γ 0) = γ t) ∧
    ∀ z ∈ U, ∃ T > 0, ∃ r > 0, ∃ Φ : ℝ → (l ⊕ l → ℝ) → l ⊕ l → ℝ,
      Flows.IsFlow (Flows.hamiltonField H) U (Metric.ball z r) T Φ :=
  ⟨fun _ hT _ hγ => Flows.exists_flow hU (Flows.hamiltonField_contDiffOn hU hH) hT hγ,
    fun _ hz => Flows.exists_local_flow hU (Flows.hamiltonField_contDiffOn hU hH) hz⟩

/-- Companion of `liouville-symplectic`: the algebra of the proof. Along the linearized flow
`M' = J S M`, with `S` the symmetric matrix of the second derivatives of `H`, the derivative
`M'ᵀ J M + Mᵀ J M'` of `Mᵀ J M` is zero; the divergence `trace (J S)` of the field is zero; and a
matrix with `Mᵀ J M = J` has the determinant one (Mathlib's `SymplecticGroup.det_eq_one`). -/
theorem RP_liouville_symplectic_algebra {l : Type*} [DecidableEq l] [Fintype l]
    (M S : Matrix (l ⊕ l) (l ⊕ l) ℝ) (hS : Sᵀ = S) :
    (Matrix.J l ℝ * S * M)ᵀ * Matrix.J l ℝ * M + Mᵀ * Matrix.J l ℝ * (Matrix.J l ℝ * S * M) = 0
      ∧ Matrix.trace (Matrix.J l ℝ * S) = 0
      ∧ (Mᵀ * Matrix.J l ℝ * M = Matrix.J l ℝ → M.det = 1) :=
  ⟨Hamilton.symplectic_derivative M S hS, Hamilton.hamiltonian_trace_zero S hS,
    fun h => SymplecticGroup.det_eq_one (SymplecticGroup.mem_iff'.mpr h)⟩

/-! ## `conformal-curvature` · Curvature of a conformal metric -/

/-- **Reference Point `conformal-curvature`** (Lean). The curvature of a metric is defined from the
metric alone, by its Christoffel symbols and Gauss's equation (`SurfaceMetric.K`); for a surface
in space it is the product of the principal curvatures (`SurfaceMetric.egregium`). For factors of
the class `C²` the metric `λ² (dx² + dy²)`, `λ > 0`, has `K = -Δ ln λ / λ²`; the metric
`F (dx² + dy²)`, `F > 0`, has `K = -(1/2F) Δ ln F`; and Jacobi's metric, `F = E - V` with `V < E`,
has `K = ((E - V) ΔV + |∇V|²) / (2 (E - V)³)`. -/
theorem RP_conformal_curvature (p : ℝ × ℝ) :
    (∀ l : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 l p → 0 < l p →
      (SurfaceMetric.conformal fun q => l q ^ 2).K p =
        -(SurfaceMetric.dU (SurfaceMetric.dU fun q => log (l q)) p +
          SurfaceMetric.dV (SurfaceMetric.dV fun q => log (l q)) p) / l p ^ 2) ∧
    (∀ F : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 F p → 0 < F p →
      (SurfaceMetric.conformal F).K p =
        -(1 / (2 * F p)) * (SurfaceMetric.dU (SurfaceMetric.dU fun q => log (F q)) p +
          SurfaceMetric.dV (SurfaceMetric.dV fun q => log (F q)) p)) ∧
    (∀ (E : ℝ) (V : ℝ × ℝ → ℝ), ContDiffAt ℝ 2 V p → V p < E →
      (SurfaceMetric.conformal fun q => E - V q).K p =
        ((E - V p) * (SurfaceMetric.dU (SurfaceMetric.dU V) p +
            SurfaceMetric.dV (SurfaceMetric.dV V) p) +
          (SurfaceMetric.dU V p ^ 2 + SurfaceMetric.dV V p ^ 2)) / (2 * (E - V p) ^ 3)) :=
  ⟨fun _ hl h0 => SurfaceMetric.K_conformal_log hl h0,
    fun _ hF h0 => SurfaceMetric.K_liouville hF h0.ne',
    fun E _ hV h => SurfaceMetric.K_jacobi E hV (sub_pos.mpr h).ne'⟩

/-- Companion of `conformal-curvature`: the expression `ForceCurvature.gaussCurvConformal`, into
which the other files put the values of `F` and of its partial derivatives, is the curvature of
the metric `F (dx² + dy²)`. So the numbers of those files (the half-plane, Klein's and Poincaré's
maps, the pseudosphere, Kepler's plane, Fisher's metric, Hamilton's soliton) are curvatures. -/
theorem RP_conformal_curvature_values {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F p)
    (h0 : F p ≠ 0) :
    (SurfaceMetric.conformal F).K p =
      ForceCurvature.gaussCurvConformal (F p) (SurfaceMetric.dU F p) (SurfaceMetric.dV F p)
        (SurfaceMetric.dU (SurfaceMetric.dU F) p) (SurfaceMetric.dV (SurfaceMetric.dV F) p) :=
  SurfaceMetric.K_conformal hF h0

/-! ## `gauss-bonnet-disc` · Curvature inside and turning along the edge make one full turn -/

/-- **Reference Point `gauss-bonnet-disc`** (Lean). `S` is a surface glued from finitely many patches
(`Glued.Surface`) in a space of any dimension with a metric of the class `C²`; its rim has as many
vertices as sides (`loops`), and it is a disc: `V - E + F = 1`. Then the curvature inside, the
geodesic curvature of the rim, counted toward the disc, and the exterior angles add up to `2π`. If
the sides of the rim are geodesics, the angles inside add up to `(n - 2) π` and the curvature
inside. -/
theorem RP_gauss_bonnet_disc {V ι ν : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    [DecidableEq ι] [Fintype ν] [DecidableEq ν] {B : V → V →L[ℝ] V →L[ℝ] ℝ} {r : ι → ℝ × ℝ → V}
    {vertex : ι × Fin 4 → ν} (S : Glued.Surface B r vertex) (loops : S.rim.card = S.innerᶜ.card)
    (disc : S.chi = 1) :
    (∑ i, Glued.total B (r i) + ∑ e ∈ S.innerᶜ, Glued.bending B (r e.1) e.2 +
        ∑ x ∈ S.rim, (π - Glued.angleAt B r vertex x) = 2 * π) ∧
      ((∀ e ∉ S.inner, Glued.bending B (r e.1) e.2 = 0) →
        ∑ x ∈ S.rim, Glued.angleAt B r vertex x =
          (S.rim.card - 2) * π + ∑ i, Glued.total B (r i)) :=
  ⟨by simpa [disc] using Glued.gauss_bonnet S loops, Glued.geodesic_polygon S loops disc⟩

/-- Companion of `gauss-bonnet-disc`: a surface of any shape, with any number of closed polygons as its
rim, orientable or not. On the right side stands `2π χ`, with `χ = V - E + F`. -/
theorem RP_gauss_bonnet_disc_region {V ι ν : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] {B : V → V →L[ℝ] V →L[ℝ] ℝ}
    {r : ι → ℝ × ℝ → V} {vertex : ι × Fin 4 → ν} (S : Glued.Surface B r vertex)
    (loops : S.rim.card = S.innerᶜ.card) :
    ∑ i, Glued.total B (r i) + ∑ e ∈ S.innerᶜ, Glued.bending B (r e.1) e.2 +
      ∑ x ∈ S.rim, (π - Glued.angleAt B r vertex x) = 2 * π * S.chi :=
  Glued.gauss_bonnet S loops

/-- Companion of `gauss-bonnet-disc`, constant curvature: on a surface of the curvature `κ` the angles of
a polygon with `n` geodesic sides add up to `(n - 2) π + κ · area`. In the hyperbolic plane the
area is the defect, on the sphere the excess. -/
theorem RP_gauss_bonnet_disc_area {V ι ν : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] {B : V → V →L[ℝ] V →L[ℝ] ℝ}
    {r : ι → ℝ × ℝ → V} {vertex : ι × Fin 4 → ν} (S : Glued.Surface B r vertex)
    (loops : S.rim.card = S.innerᶜ.card) (disc : S.chi = 1)
    (geodesic : ∀ e ∉ S.inner, Glued.bending B (r e.1) e.2 = 0) {κ : ℝ}
    (hκ : ∀ i, ∀ p ∈ IntroStokes.square, (Glued.pull B (r i)).K p = κ) :
    ∑ x ∈ S.rim, Glued.angleAt B r vertex x =
      (S.rim.card - 2) * π + κ * ∑ i, Glued.area B (r i) :=
  Glued.polygon_area S loops disc geodesic hκ

/-- Companion of `gauss-bonnet-disc`: the formula of a geodesic triangle on the model surfaces. In the
half-plane (`K = -1`) the triangle above the unit half-circle between `x = -cos α` and
`x = cos β`, with a vertex at infinity, has the area `π - α - β`: its defect. Every other triangle
is a difference of two such, with the defect `π - α - β - γ`. On the sphere of the radius `R` the
count of the three pairs of lunes gives the area `R² (α + β + γ - π)`: its excess. -/
theorem RP_gauss_bonnet_disc_models :
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β ≤ π →
      ∫ x in (-cos α)..(cos β), 1 / √(1 - x ^ 2) = π - α - β) ∧
    (∀ α β γ φ : ℝ, (π - α - (γ + φ)) - (π - (π - β) - φ) = π - α - β - γ) ∧
    (∀ R A α β γ : ℝ,
      2 * (2 * α * R ^ 2) + 2 * (2 * β * R ^ 2) + 2 * (2 * γ * R ^ 2) = 4 * π * R ^ 2 + 4 * A →
        A = R ^ 2 * (α + β + γ - π)) :=
  ⟨fun _ _ hα hβ h => GaussBonnet.area_one_ideal hα hβ h, GaussBonnet.triangle_from_ideal,
    fun _ _ _ _ _ h => GaussBonnet.girard h⟩

/-- Companion of `gauss-bonnet-disc`: the discs of the radius `r` in the three geometries of the constant
curvature `1`, `0`, `-1`. The curvature inside, `K` times the area, and the turning of the rim,
its geodesic curvature `cot r`, `1/r`, `coth r` times its length, add up to `2π`. -/
theorem RP_gauss_bonnet_disc_discs (r : ℝ) :
    (sin r ≠ 0 → 1 * (2 * π * (1 - cos r)) + cos r / sin r * (2 * π * sin r) = 2 * π) ∧
    (r ≠ 0 → 0 * (π * r ^ 2) + 1 / r * (2 * π * r) = 2 * π) ∧
    (sinh r ≠ 0 → -1 * (2 * π * (cosh r - 1)) + cosh r / sinh r * (2 * π * sinh r) = 2 * π) :=
  ⟨GaussBonnet.disc_sphere r, GaussBonnet.disc_plane r, GaussBonnet.disc_hyperbolic r⟩

/-- Companion of `gauss-bonnet-disc`: Gauss's proof for a geodesic triangle with a vertex at the pole of geodesic
polar coordinates `ds² = dr² + f² dθ²`. Given Jacobi's equation `f_rr = -K f` with `f_r = 1` at
the pole along every ray, and the equation `dφ/dθ = -f_r` of the geodesic side `r = ρ(θ)`, the
curvature inside is the excess `α + β + γ - π` of the angles. -/
theorem RP_gauss_bonnet_disc_polar (K f fr : ℝ → ℝ → ℝ) (ρ φ : ℝ → ℝ) (θ₁ θ₂ α β γ : ℝ)
    (hJ : ∀ θ r, HasDerivAt (fr θ) (-(K θ r * f θ r)) r) (h0 : ∀ θ, fr θ 0 = 1)
    (hr : ∀ θ, IntervalIntegrable (fun r => K θ r * f θ r) MeasureTheory.volume 0 (ρ θ))
    (hφ : ∀ θ, HasDerivAt φ (-fr θ (ρ θ)) θ)
    (hθ : IntervalIntegrable (fun θ => fr θ (ρ θ)) MeasureTheory.volume θ₁ θ₂)
    (hα : α = θ₂ - θ₁) (hβ : β = π - φ θ₁) (hγ : γ = φ θ₂) :
    ∫ θ in θ₁..θ₂, ∫ r in (0:ℝ)..(ρ θ), K θ r * f θ r = α + β + γ - π :=
  GaussBonnet.polar_triangle K f fr ρ φ θ₁ θ₂ α β γ hJ h0 hr hφ hθ hα hβ hγ

/-- Companion of `gauss-bonnet-disc`: the theorem for every metric `E du² + 2F du dv + G dv²` of
the class `C²` and every coordinate rectangle, with its four corners. The curvature inside
(`dA = √(EG - F²) du dv`), the geodesic curvature of the four sides, run anticlockwise
(`SurfaceMetric.bend` is `κ_g ds/dt`), and the four exterior angles add up to `2π`; the angles
inside are `β` at two opposite corners and `π - β` at the other two, `β` the angle between the
coordinate lines (`SurfaceMetric.angle`). -/
theorem RP_gauss_bonnet_disc_rectangle (g : SurfaceMetric) {a₁ b₁ a₂ b₂ : ℝ}
    (hg : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, g.Regular p) :
    (∫ u in a₁..b₁, ∫ v in a₂..b₂, g.K (u, v) * √(g.W (u, v))) +
      ((∫ u in a₁..b₁, g.bend (u, a₂) (1, 0) (g.nUU (u, a₂))) +
        (∫ v in a₂..b₂, g.bend (b₁, v) (0, 1) (g.nVV (b₁, v))) -
        (∫ u in a₁..b₁, g.bend (u, b₂) (1, 0) (g.nUU (u, b₂))) -
        ∫ v in a₂..b₂, g.bend (a₁, v) (0, 1) (g.nVV (a₁, v))) +
      ((π - g.angle (a₁, a₂)) + (π - (π - g.angle (b₁, a₂))) + (π - g.angle (b₁, b₂)) +
        (π - (π - g.angle (a₁, b₂)))) = 2 * π :=
  SurfaceMetric.gauss_bonnet_rectangle g hg

/-! ## `gauss-bonnet-closed` · The total curvature of a closed surface is fixed by its topology -/

/-- **Reference Point `gauss-bonnet-closed`** (Lean). `S` is a surface glued from finitely many patches
(`Glued.Surface`), all of whose sides are glued and around all of whose vertices the patches fill
the tangent plane: a closed surface, orientable or not, in a space of any dimension with a metric
of the class `C²`. Its total curvature is `2π χ`, with `χ = V - E + F`; for the genus `g`, where
`χ = 2 - 2g`, this is `4π (1 - g)`. -/
theorem RP_gauss_bonnet_closed {V ι ν : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    [DecidableEq ι] [Fintype ν] [DecidableEq ν] {B : V → V →L[ℝ] V →L[ℝ] ℝ} {r : ι → ℝ × ℝ → V}
    {vertex : ι × Fin 4 → ν} (S : Glued.Surface B r vertex) (sides : S.inner = Finset.univ)
    (points : S.rim = ∅) :
    ∑ i, Glued.total B (r i) = 2 * π * S.chi ∧
      ∀ g : ℕ, S.chi = 2 - 2 * g → ∑ i, Glued.total B (r i) = 4 * π * (1 - g) := by
  refine ⟨Glued.closed_gauss_bonnet S sides points, fun g hg => ?_⟩
  rw [Glued.closed_gauss_bonnet S sides points, hg]
  push_cast
  ring

/-- Companion of `gauss-bonnet-closed`: cone points. If all sides are glued, but at some vertices the
angles do not fill `2π`, what is missing there counts as curvature. -/
theorem RP_gauss_bonnet_closed_cones {V ι ν : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν] {B : V → V →L[ℝ] V →L[ℝ] ℝ}
    {r : ι → ℝ × ℝ → V} {vertex : ι × Fin 4 → ν} (S : Glued.Surface B r vertex)
    (sides : S.inner = Finset.univ) :
    ∑ i, Glued.total B (r i) + ∑ x ∈ S.rim, (2 * π - Glued.angleAt B r vertex x) = 2 * π * S.chi :=
  Glued.cone_points S sides

/-- Companion of `gauss-bonnet-closed`: creases, and no space around the surface. Finitely many patches,
each with a metric of its own, only share their sides in pairs, `2E = 4F`. The curvature inside,
the geodesic curvatures of all the sides, seen from their patches, and what is missing from `2π` at
the vertices add up to `2π (V - E + F)`. If the two curvatures of every side cancel and the angles
at every vertex fill `2π`, what remains is the theorem for an abstract surface. -/
theorem RP_gauss_bonnet_closed_creases {V ι ν : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] [Fintype ν] [DecidableEq ν] {B : ι → V → V →L[ℝ] V →L[ℝ] ℝ} {r : ι → ℝ × ℝ → V}
    (hs : ∀ i x X Y, B i x X Y = B i x Y X) (h : ∀ i, Glued.IsPatch (B i) (r i))
    (vertex : ι × Fin 4 → ν) {E : ℕ} (pairs : 2 * E = 4 * Fintype.card ι) :
    ∑ i, Glued.total (B i) (r i) + ∑ i, ∑ k, Glued.bending (B i) (r i) k +
        ∑ x, (2 * π - ∑ e with vertex e = x, Glued.corner (B e.1) (r e.1) e.2) =
      2 * π * (Fintype.card ν - E + Fintype.card ι) :=
  Glued.creases hs h vertex pairs

/-- Companion of `gauss-bonnet-closed`: a map of the plane with the period `1` in both variables closes one
patch to a torus, and its total curvature is `0`, however the torus is bent and in every metric. -/
theorem RP_gauss_bonnet_closed_torus {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V → V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ x X Y, B x X Y = B x Y X) {r : ℝ × ℝ → V}
    (h : Glued.IsPatch B r) (hu : ∀ u v, r (u + 1, v) = r (u, v))
    (hv : ∀ u v, r (u, v + 1) = r (u, v)) : Glued.total B r = 0 :=
  Glued.torus hs h hu hv

/-- Companion of `gauss-bonnet-closed`: the count of the lesson, and two surfaces. If the total curvature
`C`, the `2E` corners of the faces and the sum `S` of all the angles satisfy
`C + (π · 2E - S) = 2π F`, and the angles around every vertex add up to `2π`, so that `S = 2π V`,
then `C = 2π (V - E + F)`. The round sphere of the radius `R` has the total curvature `4π`, and
the torus of revolution, where `K dA = cos v du dv`, has `0`. -/
theorem RP_gauss_bonnet_closed_count :
    (∀ V E F S C : ℝ, C + (π * (2 * E) - S) = 2 * π * F → S = 2 * π * V →
      C = 2 * π * (V - E + F)) ∧
    (∀ R : ℝ, R ≠ 0 →
      ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, 1 / R ^ 2 * (R ^ 2 * sin θ) = 4 * π) ∧
    ∫ _u in (0 : ℝ)..(2 * π), ∫ v in (0 : ℝ)..(2 * π), cos v = 0 :=
  ⟨fun _ _ _ _ _ faces vertices => GaussBonnet.triangulation_count faces vertices,
    fun R hR => GaussBonnet.sphere_total R hR, GaussBonnet.torus_total⟩

/-! ## `euler-gluing` · The Euler characteristic adds under gluing -/

/-- **Reference Point `euler-gluing`** (Lean, formula). The four counts of the statement. The cells of
`A ∪ B` are those of `A` and of `B`, with the cells of `A ∩ B` counted once, so the alternating
sums add. The connected sum of the orientable surfaces of genus `g₁` and `g₂` has the genus
`g₁ + g₂`, and the sum of `k₁` and of `k₂` projective planes is the sum of `k₁ + k₂` of them: each
hole costs one, the circle of the seam nothing. A cover with `d` sheets multiplies the count by
`d`. That the Euler characteristic does not depend on the way a space is cut into cells, and the
classification of closed surfaces, are cited on the page. -/
theorem RP_euler_gluing :
    (∀ V₁ E₁ F₁ V₂ E₂ F₂ V₀ E₀ F₀ : ℤ,
        (V₁ + V₂ - V₀) - (E₁ + E₂ - E₀) + (F₁ + F₂ - F₀)
          = (V₁ - E₁ + F₁) + (V₂ - E₂ + F₂) - (V₀ - E₀ + F₀))
      ∧ (∀ g₁ g₂ : ℤ, ((2 - 2 * g₁) - 1) + ((2 - 2 * g₂) - 1) - 0 = 2 - 2 * (g₁ + g₂))
      ∧ (∀ k₁ k₂ : ℤ, ((2 - k₁) - 1) + ((2 - k₂) - 1) - 0 = 2 - (k₁ + k₂))
      ∧ (∀ d V E F : ℤ, d * V - d * E + d * F = d * (V - E + F)) :=
  ⟨Surfaces.gluing_counts, Surfaces.connectedSum_genus, Surfaces.connectedSum_crosscaps,
    Surfaces.cover_chi⟩

open Surfaces in
/-- Companion of `euler-gluing`: the count on the words of the lesson, evaluated by Lean's kernel. The torus
`a b a⁻¹ b⁻¹` and the Klein bottle `a b a b⁻¹` have one vertex and `χ = 0`, the projective plane
`a b a b` has two vertices and `χ = 1`, and only the torus is orientable. The two sides of Dyck's
relation, `a a b b c c` and `a b a⁻¹ b⁻¹ c c`, have `χ = -1` and are not orientable. -/
theorem RP_euler_gluing_words :
    (vertices [s 0, s 1, s' 0, s' 1] = 1 ∧ chi [s 0, s 1, s' 0, s' 1] = 0
        ∧ orientable [s 0, s 1, s' 0, s' 1] = true)
      ∧ (vertices [s 0, s 1, s 0, s' 1] = 1 ∧ chi [s 0, s 1, s 0, s' 1] = 0
        ∧ orientable [s 0, s 1, s 0, s' 1] = false)
      ∧ (vertices [s 0, s 1, s 0, s 1] = 2 ∧ chi [s 0, s 1, s 0, s 1] = 1
        ∧ orientable [s 0, s 1, s 0, s 1] = false)
      ∧ (chi [s 0, s 0, s 1, s 1, s 2, s 2] = -1 ∧ chi [s 0, s 1, s' 0, s' 1, s 2, s 2] = -1
        ∧ orientable [s 0, s 0, s 1, s 1, s 2, s 2] = false
        ∧ orientable [s 0, s 1, s' 0, s' 1, s 2, s 2] = false) :=
  ⟨Surfaces.chi_torus, Surfaces.chi_klein, Surfaces.chi_projective, Surfaces.dyck⟩

/-! ## `holder-dimension` · A Hölder map raises the dimension at most 1/α times -/

/-- **Reference Point `holder-dimension`** (Lean). If `f` is Hölder with the exponent `r > 0` and the constant
`C` on a set `s` of a metric space, the Hausdorff dimension of the image `f '' s` is at most
`dimH s / r`. This is Mathlib's `HolderOnWith.dimH_image_le`, in its generality: distances may be
infinite, and the exponent is any positive number. -/
theorem RP_holder_dimension {X Y : Type*} [EMetricSpace X] [EMetricSpace Y] {C r : ℝ≥0} {f : X → Y}
    {s : Set X} (h : HolderOnWith C r f s) (hr : 0 < r) : dimH (f '' s) ≤ dimH s / r :=
  Dimension.holder_dim_le h hr

/-- Companion of `holder-dimension` for curves: a map of the segment `[0, 1]` to the plane that is Hölder with
the exponent `r` and whose image has an interior point has `r ≤ 1/2`. No curve fills a piece of
the plane with a larger exponent. -/
theorem RP_holder_dimension_curve {C r : ℝ≥0} {f : ℝ → ℝ × ℝ} (h : HolderOnWith C r f (Set.Icc 0 1))
    (hr : 0 < r) (hfill : (interior (f '' Set.Icc 0 1)).Nonempty) : (r : ℝ) ≤ 1 / 2 :=
  Dimension.holder_exponent_le_half h hr hfill

/-! ## `hilbert-curve` · The Hilbert curve is continuous, onto and Hölder with the exponent ½ -/

/-- **Reference Point `hilbert-curve`** (Lean). `HilbertCurve.polygon n` is the polygon through the
centres of the `4^n` cells in the order of the standard algorithm, `HilbertCurve.curve` is the limit
of the construction by four half-size copies. The polygons converge to the curve uniformly on
`[0, 1]`; the curve is continuous, fills the unit square, maps the interval number `k` of the length
`4^{-n}` onto one cell of the side `2^{-n}`, and satisfies `|H(s) - H(t)| ≤ √6 |s - t|^{1/2}`. -/
theorem RP_hilbert_curve :
    TendstoUniformlyOn HilbertCurve.polygon HilbertCurve.curve Filter.atTop (Set.Icc 0 1)
      ∧ ContinuousOn HilbertCurve.curve (Set.Icc 0 1)
      ∧ HilbertCurve.curve '' Set.Icc 0 1 = Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (0 : ℝ) 1
      ∧ (∀ n k : ℕ, k < 4 ^ n →
          HilbertCurve.curve '' Set.Icc ((k : ℝ) / 4 ^ n) ((k + 1) / 4 ^ n)
            = HilbertCurve.box n (Dimension.hilbert n k))
      ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖HilbertCurve.curve s - HilbertCurve.curve t‖ ≤ √6 * √|s - t| :=
  ⟨HilbertCurve.polygon_tendsto, HilbertCurve.curve_continuousOn, HilbertCurve.curve_onto,
    fun _ _ hk => HilbertCurve.curve_interval hk, fun _ hs _ ht => HilbertCurve.holder hs ht⟩

/-- Companion of `hilbert-curve`: the constant `√6` cannot be smaller, because the times `23/48` and
`25/48` attain it, and the curve has no derivative at any moment. -/
theorem RP_hilbert_curve_sharp :
    ‖HilbertCurve.curve (23 / 48) - HilbertCurve.curve (25 / 48)‖
        = √6 * √|(23 / 48 : ℝ) - 25 / 48|
      ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ¬ DifferentiableWithinAt ℝ HilbertCurve.curve (Set.Icc 0 1) t :=
  ⟨HilbertCurve.best_constant.2.2, fun _ ht => HilbertCurve.nowhere_differentiable ht⟩

/-- Companion of `hilbert-curve` on the grid, for every order `n`: the standard algorithm visits each
of the `2^n × 2^n` cells exactly once, consecutive cells share a side, and the squared distance
between the cells number `i < j` is at most `6 (j - i) - 4`. -/
theorem RP_hilbert_curve_grid (n : ℕ) :
    Set.BijOn (Dimension.hilbert n) (Set.Iio (4 ^ n)) (Set.Iio (2 ^ n) ×ˢ Set.Iio (2 ^ n))
      ∧ (∀ k, k + 1 < 4 ^ n →
          Dimension.sqDist (Dimension.hilbert n k) (Dimension.hilbert n (k + 1)) = 1)
      ∧ ∀ i j, i < j → j < 4 ^ n →
          Dimension.sqDist (Dimension.hilbert n i) (Dimension.hilbert n j) + 4 ≤ 6 * (j - i) :=
  ⟨HilbertCurve.hilbert_bijective n, HilbertCurve.adjacent n,
    fun _ _ hij hj => HilbertCurve.grid_local hij hj⟩

/-! ## `jacobi-models` · Jacobi's equation and the three models -/

/-- **Reference Point `jacobi-models`** (Lean). A metric `g` on an open set `U` of a chart, of any
dimension, with the constant sectional curvature `K`; a geodesic `γ` of unit speed, and a parallel
field `P` along `γ`, normal to `γ'`. Then `s_K(r) P(r)` is the Jacobi field that starts from zero
with the derivative `P(0)`, and there is no other. The function `s_K` solves `s'' + K s = 0`,
`s(0) = 0`, `s'(0) = 1`, and it is `sin r`, `r`, `sinh r` for `K = 1, 0, -1`. -/
theorem RP_jacobi_models {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hg : Riemann.IsMetric g U)
    {K : ℝ} (hK : Riemann.HasConstCurv g U K) {γ P : ℝ → E} {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    (hγ : Riemann.IsGeodesic g U γ (Set.Ioo a b)) (h1 : g (γ 0) (deriv γ 0) (deriv γ 0) = 1)
    (hP : Riemann.IsParallel g γ P (Set.Ioo a b)) (hn : g (γ 0) (P 0) (deriv γ 0) = 0) :
    (Riemann.IsJacobi g γ (fun r => Riemann.sK K r • P r) (Set.Ioo a b) ∧
      Riemann.Dt (Riemann.Γ g) γ (fun r => Riemann.sK K r • P r) 0 = P 0 ∧
      ∀ J, Riemann.IsJacobi g γ J (Set.Ioo a b) → J 0 = 0 →
        Riemann.Dt (Riemann.Γ g) γ J 0 = P 0 →
        ∀ r ∈ Set.Ioo a b, J r = Riemann.sK K r • P r) ∧
    (∀ r, HasDerivAt (Riemann.sK K) (Riemann.cK K r) r ∧
      HasDerivAt (Riemann.cK K) (-(K * Riemann.sK K r)) r) ∧
    (Riemann.sK K 0 = 0 ∧ Riemann.cK K 0 = 1) ∧
    ∀ r, Riemann.sK 1 r = sin r ∧ Riemann.sK 0 r = r ∧ Riemann.sK (-1) r = sinh r :=
  ⟨Riemann.jacobi_models hg hK h0 hγ h1 hP hn,
    fun r => ⟨Riemann.sK_deriv K r, Riemann.cK_deriv K r⟩,
    ⟨Riemann.sK_zero K, Riemann.cK_zero K⟩, Riemann.sK_three⟩

/-- Companion of `jacobi-models`: the geodesic circle of the radius `r`, drawn by the geodesics that
leave `p` in the directions `cos θ · u + sin θ · v`, has the length `2π |s_K(r)|`; and
`2π sin r ≤ 2π r ≤ 2π sinh r` for `r ≥ 0`. -/
theorem RP_jacobi_models_circle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hg : Riemann.IsMetric g U)
    {K : ℝ} (hK : Riemann.HasConstCurv g U K) {a b : ℝ} (h0 : (0 : ℝ) ∈ Set.Ioo a b)
    {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ 3 f (Set.univ ×ˢ Set.Ioo a b))
    (hgeo : ∀ θ, Riemann.IsGeodesic g U (fun r => f (θ, r)) (Set.Ioo a b)) {p u v : E}
    (hp : ∀ θ, f (θ, 0) = p) (hv : ∀ θ, deriv (fun r => f (θ, r)) 0 = cos θ • u + sin θ • v)
    (huu : g p u u = 1) (hvv : g p v v = 1) (huv : g p u v = 0) :
    (∀ r ∈ Set.Ioo a b, ∫ θ in (0 : ℝ)..(2 * π), √(g (f (θ, r)) (deriv (fun q => f (q, r)) θ)
      (deriv (fun q => f (q, r)) θ)) = 2 * π * |Riemann.sK K r|) ∧
    ∀ r : ℝ, 0 ≤ r → 2 * π * sin r ≤ 2 * π * r ∧ 2 * π * r ≤ 2 * π * sinh r :=
  ⟨fun _ hr => Riemann.circle_length hg hK h0 hf hgeo hp hv huu hvv huv hr,
    fun _ hr => circle_comparison hr⟩

/-- Companion of `jacobi-models`: the three functions make the three models. In geodesic polar
coordinates the metric `dr² + f² dθ²` has the curvature `K = -f_rr / f`, which is Jacobi's
equation; with `f = sin r`, `r`, `sinh r` the curvature is `1`, `0`, `-1` everywhere. -/
theorem RP_jacobi_models_metric (p : ℝ × ℝ) :
    (∀ f : ℝ × ℝ → ℝ, ContDiffAt ℝ 2 f p → f p ≠ 0 →
      (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => f q ^ 2).K p =
        -(SurfaceMetric.dU (SurfaceMetric.dU f) p / f p)) ∧
    (sin p.1 ≠ 0 →
      (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => sin q.1 ^ 2).K p = 1) ∧
    (p.1 ≠ 0 → (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => q.1 ^ 2).K p = 0) ∧
    (p.1 ≠ 0 → (SurfaceMetric.mk (fun _ => 1) (fun _ => 0) fun q => sinh q.1 ^ 2).K p = -1) :=
  ⟨fun _ hf h0 => SurfaceMetric.K_polar hf h0, SurfaceMetric.K_models p⟩

/-! ## `gauss-equation-sign` · Gauss's equation with a sign -/

/-- **Reference Point `gauss-equation-sign`** (Lean). Let `B` be a nondegenerate scalar product, of any
signature, on a space of one dimension more than the parameters, and let `f` be a piece of the
quadric `B(x, x) = ε R²`, `ε = ±1`, with the metric `g'` that it gets from `B`. Then `g'` has the
constant sectional curvature `ε/R²`, and a geodesic of unit speed from `p = f(c(0))` in the
direction `v` is `cos(s/R) p + R sin(s/R) v` for `ε = 1` and `cosh(s/R) p + R sinh(s/R) v` for
`ε = -1`. -/
theorem RP_gauss_equation_sign {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) {ε R : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hR : 0 < R) {g' : F → F →L[ℝ] F →L[ℝ] ℝ} {U : Set F} {f : F → E}
    (hg : Riemann.IsMetric g' U) (hf : Riemann.IsIsometric g' U (fun _ => B) Set.univ f)
    (hq : ∀ z ∈ U, B (f z) (f z) = ε * R ^ 2) :
    Riemann.HasConstCurv g' U (ε / R ^ 2) ∧
    ∀ (c : ℝ → F) (a b : ℝ), (0 : ℝ) ∈ Set.Ioo a b → Riemann.IsGeodesic g' U c (Set.Ioo a b) →
      g' (c 0) (deriv c 0) (deriv c 0) = 1 → ∀ s ∈ Set.Ioo a b,
      (ε = 1 → f (c s) = cos (s / R) • f (c 0) +
        (R * sin (s / R)) • deriv (fun s => f (c s)) 0) ∧
      (ε = -1 → f (c s) = cosh (s / R) • f (c 0) +
        (R * sinh (s / R)) • deriv (fun s => f (c s)) 0) := by
  refine ⟨?_, fun c a b h0 hc h1 s h => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have hc : ε * R ^ 2 ≠ 0 := by rcases hε with rfl | rfl <;> simp [hR.ne']
    have h := Riemann.quadric_curvature hs hn hc hdim hg hf hq
    have e : (ε * R ^ 2)⁻¹ = ε / R ^ 2 := by
      rcases hε with rfl | rfl <;> simp [neg_div, inv_neg]
    rwa [e] at h
  · exact Riemann.sphere_geodesic hs hn hR hdim hg hf (fun z hz => by rw [hq z hz, e, one_mul])
      h0 hc h1 s h
  · exact Riemann.shell_geodesic hs hn hR hdim hg hf
      (fun z hz => by rw [hq z hz, e, neg_one_mul]) h0 hc h1 s h

/-- Companion of `gauss-equation-sign`: every immersed piece of the quadric has such a metric. -/
theorem RP_gauss_equation_sign_metric {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {B : E →L[ℝ] E →L[ℝ] ℝ} (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) {k : ℝ} (hk : k ≠ 0) {U : Set F}
    (hU : IsOpen U) {f : F → E} (hf : ContDiffOn ℝ 3 f U) (hq : ∀ z ∈ U, B (f z) (f z) = k)
    (hi : ∀ z ∈ U, Function.Injective (fderiv ℝ f z)) :
    Riemann.IsMetric (Riemann.pullback (fun _ => B) f) U ∧
      Riemann.IsIsometric (Riemann.pullback (fun _ => B) f) U (fun _ => B) Set.univ f :=
  Riemann.quadric_metric hs hn hk hdim hU hf hq hi

/-- Companion of `gauss-equation-sign`: how far apart the geodesics of the quadric run. For a bilinear
form `B`, a point `p` and a unit direction `v ⊥ p` the two curves of the Reference Point, with
`u = s/R`, stay on `B(x, x) = ±R²`; two of them from `p` are `R sin u |v - v'|` and
`R sinh u |v - v'|` apart; and these spreads, as functions of `s`, solve `J'' + J/R² = 0` and
`J'' - J/R² = 0`. -/
theorem RP_gauss_equation_sign_spread {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)
    {p v v' : V} {R : ℝ} (hR : R ≠ 0) (hpv : B p v = 0) (hvp : B v p = 0) (hv : B v v = 1)
    (u : ℝ) :
    (B p p = R ^ 2 →
      B (cos u • p + (R * sin u) • v) (cos u • p + (R * sin u) • v) = R ^ 2) ∧
    (B p p = -R ^ 2 →
      B (cosh u • p + (R * sinh u) • v) (cosh u • p + (R * sinh u) • v) = -R ^ 2) ∧
    B ((cos u • p + (R * sin u) • v) - (cos u • p + (R * sin u) • v'))
        ((cos u • p + (R * sin u) • v) - (cos u • p + (R * sin u) • v'))
      = (R * sin u) ^ 2 * B (v - v') (v - v') ∧
    B ((cosh u • p + (R * sinh u) • v) - (cosh u • p + (R * sinh u) • v'))
        ((cosh u • p + (R * sinh u) • v) - (cosh u • p + (R * sinh u) • v'))
      = (R * sinh u) ^ 2 * B (v - v') (v - v') ∧
    (∀ s : ℝ, HasDerivAt (fun t => R * sin (t / R)) (cos (s / R)) s ∧
      HasDerivAt (fun t => cos (t / R)) (-(1 / R ^ 2) * (R * sin (s / R))) s) ∧
    (∀ s : ℝ, HasDerivAt (fun t => R * sinh (t / R)) (cosh (s / R)) s ∧
      HasDerivAt (fun t => cosh (t / R)) (1 / R ^ 2 * (R * sinh (s / R))) s) :=
  ⟨fun hp => ForceCurvature.sphere_geodesic B hp hpv hvp hv u,
    fun hp => ForceCurvature.shell_geodesic B hp hpv hvp hv u,
    ForceCurvature.sphere_spread B p v v' R u, ForceCurvature.shell_spread B p v v' R u,
    fun s => ForceCurvature.spread_sphere_jacobi hR s,
    fun s => ForceCurvature.spread_shell_jacobi hR s⟩

/-! ## `ricci-einstein` · The Ricci flow only rescales an Einstein metric -/

/-- **Reference Point `ricci-einstein`** (Lean). Let `g₀` be a metric on an open set `U` of a chart, of any
dimension and signature, with `Ric(g₀) = λ g₀`. Then `g(t) = (1 - 2λt) g₀` satisfies
`∂g/∂t = -2 Ric(g(t))` at every time with `1 - 2λt ≠ 0`; for `λ ≠ 0` the factor is zero at
`T = 1/(2λ)`; and a metric that does not move at all solves the Ricci flow exactly when its Ricci
tensor is zero. -/
theorem RP_ricci_einstein {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g₀ : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} (hg : Riemann.IsMetric g₀ U) :
    (∀ lam : ℝ, (∀ x ∈ U, Riemann.Ric g₀ x = lam • g₀ x) →
      Riemann.IsRicciFlow (fun t => (1 - 2 * lam * t) • g₀) U {t | 1 - 2 * lam * t ≠ 0}) ∧
    (∀ lam : ℝ, lam ≠ 0 → 1 - 2 * lam * (1 / (2 * lam)) = 0) ∧
    (Riemann.IsRicciFlow (fun _ => g₀) U Set.univ ↔ ∀ x ∈ U, Riemann.Ric g₀ x = 0) :=
  ⟨fun _ h => Riemann.einstein_flow hg h, fun lam => RicciFlow.einstein_life lam,
    Riemann.flow_fixed_iff hg⟩

/-- Companion of `ricci-einstein`: in a space of `n` dimensions with the constant sectional curvature `K`
the constant is `λ = (n - 1)K`, and a constant factor of the metric does not change the Ricci
tensor. -/
theorem RP_ricci_einstein_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} :
    (∀ K : ℝ, Riemann.HasConstCurv g U K →
      ∀ x ∈ U, Riemann.Ric g x = ((Module.finrank ℝ E - 1) * K) • g x) ∧
    ∀ c : ℝ, c ≠ 0 → Riemann.Ric (c • g) = Riemann.Ric g :=
  ⟨fun _ hK _ hx => hK.ric hx, fun _ hc => Riemann.Ric_smul g hc⟩

/-- Companion of `ricci-einstein`: the round sphere `Sⁿ` of the radius `r₀`, where `λ = (n - 1)/r₀²`. Its
squared radius is `r₀² - 2(n - 1)t`, and it is gone at `r₀²/(2(n - 1))`. -/
theorem RP_ricci_einstein_sphere (n r0 t : ℝ) :
    HasDerivAt (fun s : ℝ => r0 ^ 2 - 2 * (n - 1) * s) (-2 * (n - 1)) t ∧
    (n - 1 ≠ 0 → r0 ^ 2 - 2 * (n - 1) * (r0 ^ 2 / (2 * (n - 1))) = 0) :=
  ⟨RicciFlow.sphere_radius n r0 t, RicciFlow.sphere_life n r0⟩

/-! ## `spectral-theorem` · A self-adjoint operator has an orthonormal basis of eigenvectors -/

/-- **Reference Point `spectral-theorem`** (Lean). The spectral theorem: a Hermitian matrix is `U D U*` with `U`
unitary (its columns are an orthonormal basis of eigenvectors) and `D` real diagonal (the
eigenvalues). The proof is Mathlib's `Matrix.IsHermitian.spectral_theorem`. -/
theorem RP_spectral_theorem {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℂ, U ∈ Matrix.unitaryGroup n ℂ ∧ ∃ d : n → ℝ,
      A = U * diagonal (fun i => (d i : ℂ)) * star U :=
  NormalForms.spectral_hermitian A hA

/-- Companion of `spectral-theorem`, the real case: a symmetric real matrix is `U D Uᵀ` with `U` orthogonal
(principal axes, normal modes). -/
theorem RP_spectral_theorem_real {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (hA : A.IsSymm) :
    ∃ U : Matrix n n ℝ, U ∈ Matrix.orthogonalGroup n ℝ ∧ ∃ d : n → ℝ, A = U * diagonal d * Uᵀ :=
  NormalForms.spectral_symmetric A hA

/-- Companion of `spectral-theorem`, the widest case: a normal matrix (`A A* = A* A`) is unitarily diagonal, by
Schur's theorem, which is proved in `NormalForms.lean` in every dimension. -/
theorem RP_spectral_theorem_normal (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A * Aᴴ = Aᴴ * A) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, star U * U = 1 ∧ ∀ i j, i ≠ j → (star U * A * U) i j = 0 :=
  NormalForms.spectral_normal n A hA

/-! ## `exponential-solution` · The exponential is the one solution of a linear system -/

/-- **Reference Point `exponential-solution`** (Lean). In a real Banach algebra (the matrices of any order, the
bounded operators of a Banach space) the equation `Y' = A Y` with `Y(0) = 1` has the solution
`Y(t) = e^{tA}`, and no other. -/
theorem RP_exponential_solution {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] (A : 𝔸) :
    (∀ t : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A)) (A * NormedSpace.exp (t • A)) t) ∧
    NormedSpace.exp ((0 : ℝ) • A) = 1 ∧
    ∀ Y : ℝ → 𝔸, (∀ t, HasDerivAt Y (A * Y t) t) → Y 0 = 1 → ∀ t, Y t = NormedSpace.exp (t • A) :=
  ⟨MatrixExp.exp_solves A, by simp, fun Y hY h0 t => MatrixExp.exp_unique A Y hY h0 t⟩

/-- Companion of `exponential-solution`, for vectors: `y' = A y` has the one solution `y(t) = e^{tA} y(0)`. -/
theorem RP_exponential_solution_vector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (y0 : E) :
    (∀ t : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) y0)
      (A (NormedSpace.exp (t • A) y0)) t) ∧
    ∀ y : ℝ → E, (∀ t, HasDerivAt y (A (y t)) t) → y 0 = y0 →
      ∀ t, y t = NormedSpace.exp (t • A) y0 :=
  ⟨MatrixExp.exp_solves_vector A y0, fun y hy h0 t => h0 ▸ MatrixExp.exp_unique_vector A y hy t⟩

open scoped Matrix.Norms.Operator in
/-- Companion of `exponential-solution`, Liouville's formula: `det e^{A} = e^{tr A}` for every real square matrix. -/
theorem RP_exponential_solution_liouville {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    (NormedSpace.exp A).det = Real.exp A.trace :=
  MatrixExp.det_exp A

open scoped Matrix.Norms.Operator in
/-- Companion of `exponential-solution`, the plane: for a real `2 × 2` matrix of trace zero,
`e^{tA} = c(t) 1 + s(t) A` with `s' = c`, `c' = -(det A) s`: rotation, shear or boost by the sign
of the determinant, the three geometries of constant curvature. -/
theorem RP_exponential_solution_plane (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.trace = 0)
    (c s : ℝ → ℝ) (hs : ∀ t, HasDerivAt s (c t) t) (hc : ∀ t, HasDerivAt c (-A.det * s t) t)
    (hs0 : s 0 = 0) (hc0 : c 0 = 1) (t : ℝ) :
    NormedSpace.exp (t • A) = c t • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s t • A :=
  MatrixExp.exp_planar A hA c s hs hc hs0 hc0 t

/-! ## `winding-integral` · The integral of dz/z counts windings -/

/-- **Reference Point `winding-integral`** (Lean). Let `γ` be a curve in the plane with a continuous derivative
that avoids the origin. Then the integral of `γ'/γ` is a continuous logarithm along the curve,
`γ t = γ a · exp (∫ₐᵗ γ'/γ)`, and if the curve closes, `γ a = γ b`, the integral from `a` to `b`
is an integer multiple of `2πi`. -/
theorem RP_winding_integral (γ γ' : ℝ → ℂ) (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hc : Continuous γ')
    (h0 : ∀ t, γ t ≠ 0) (a b : ℝ) :
    (∀ t, γ t = γ a * Complex.exp (∫ s in a..t, γ' s / γ s)) ∧
    (γ a = γ b → ∃ n : ℤ, ∫ t in a..b, γ' t / γ t = n * (2 * Real.pi * Complex.I)) :=
  ⟨fun t => Logarithm.lift_log γ γ' hγ hc h0 a t,
    fun hab => Logarithm.winding_integer γ γ' hγ hc h0 a b hab⟩

/-- Companion of `winding-integral`: the circle about `c` run `n` times gives exactly `n`, and one turn of a
circle sees a pole inside it and not one outside. -/
theorem RP_winding_integral_circle (c w : ℂ) {R : ℝ} (hR : 0 < R) (n : ℤ) :
    (∫ θ in (0:ℝ)..2 * Real.pi * n, (R * Complex.exp (θ * Complex.I) * Complex.I) /
        (c + R * Complex.exp (θ * Complex.I) - c) = n * (2 * Real.pi * Complex.I)) ∧
    (w ∈ Metric.ball c R → (∮ z in C(c, R), (z - w)⁻¹) = 2 * Real.pi * Complex.I) ∧
    (w ∉ Metric.closedBall c R → (∮ z in C(c, R), (z - w)⁻¹) = 0) :=
  ⟨Logarithm.winding_circle c hR.ne' n, fun hw => Logarithm.circle_inside hw,
    fun hw => Logarithm.circle_outside hR.le hw⟩

/-- Companion of `winding-integral`: every logarithm of `z ≠ 0` differs from the principal one by a multiple
of `2πi`. -/
theorem RP_winding_integral_values {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    Complex.exp w = z ↔ ∃ n : ℤ, w = Complex.log z + n * (2 * Real.pi * Complex.I) :=
  Logarithm.all_logarithms hz w

/-! ## `holonomy-curvature` · Holonomy is the enclosed curvature -/

open MeasureTheory IntroStokes in
/-- **Reference Point `holonomy-curvature`** (Lean). A metric `E du² + 2F du dv + G dv²` of the class
`C²` on an open set `U` of the plane, and a region `D` cut into finitely many patches of the class
`C²` in `U` (`Loops.IsCutInto`). The boundary of `D` is the closed path of the outer sides
`e 0, …, e (n - 1)`, run with `D` on the left. A tangent vector `Z` carried parallel once around it
comes back turned by `∬_D K dA`: in an orthonormal frame, where `SurfaceMetric.frame` writes it as a
complex number, it is multiplied by `exp (i ∬_D K dA)`; `dA = √W du dv` with `W = EG - F²`. -/
theorem RP_holonomy_curvature {ι : Type*} [Fintype ι] [DecidableEq ι] (g : SurfaceMetric)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (reg : ∀ p ∈ U, g.Regular p) {D : Set (ℝ × ℝ)}
    {r : ι → ℝ × ℝ → ℝ × ℝ} (hD : Loops.IsCutInto D r) (hm : ∀ i, Set.MapsTo (r i) square U)
    {G : Gluing r} {n : ℕ} {e : ℕ → ι × Fin 4} (b : Loops.Rim G n e) {Z : ℕ → ℝ → ℝ × ℝ}
    (hZ : ∀ k < n, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      g.Parallel (edge r (e k)) (deriv (edge r (e k))) (Z k) t)
    (next : ∀ k < n, Z (k + 1) 0 = Z k 1) :
    g.frame (edge r (e 0) 0) (Z n 0) =
      Complex.exp (Complex.I * (∫ p in D, g.K p * √(g.W p) : ℝ)) *
        g.frame (edge r (e 0) 0) (Z 0 0) :=
  Loops.rim_holonomy g hU reg hD hm b hZ next

/-- Companion of `holonomy-curvature`, the example. On the unit sphere, along the latitude of colatitude
`θ`: the transported vector `(sin (s cos θ), cos (s cos θ))` solves the equations of parallel
transport `a' = cos θ · b`, `b' = -cos θ · a`, and after one lap its angle `2π - 2π cos θ` is the
area `∫₀^θ 2π sin u du` of the polar cap. -/
theorem RP_holonomy_curvature_latitude (θ : ℝ) :
    (∀ s : ℝ,
      HasDerivAt (fun s => sin (cos θ * s)) (cos θ * cos (cos θ * s)) s ∧
      HasDerivAt (fun s => cos (cos θ * s)) (-cos θ * sin (cos θ * s)) s) ∧
    2 * π - 2 * π * cos θ = ∫ u in (0 : ℝ)..θ, 2 * π * sin u :=
  ⟨fun s => Transport.latitude_transport θ s,
    Transport.holonomy_eq_cap_area θ⟩

/-- Companion of `holonomy-curvature`: one coordinate rectangle of a metric `E du² + 2F du dv + G dv²`
of the class `C²`. A tangent vector is carried parallel along the four
sides, run anticlockwise (`Z₁` along the bottom, `Z₂` up the right side, `Z₃` back along the top,
`Z₄` down the left side). It comes back turned by the angle `∬ K dA`: in an orthonormal frame,
where `SurfaceMetric.frame` writes it as a complex number, it is multiplied by `exp (i ∬ K dA)`. -/
theorem RP_holonomy_curvature_loop (g : SurfaceMetric) {a₁ b₁ a₂ b₂ : ℝ}
    (hg : ∀ p ∈ Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂, g.Regular p) {Z₁ Z₂ Z₃ Z₄ : ℝ → ℝ × ℝ}
    (h₁ : ∀ t ∈ Set.uIcc a₁ b₁, g.Parallel (fun s => (s, a₂)) (fun _ => (1, 0)) Z₁ t)
    (h₂ : ∀ t ∈ Set.uIcc a₂ b₂, g.Parallel (fun s => (b₁, s)) (fun _ => (0, 1)) Z₂ t)
    (h₃ : ∀ t ∈ Set.uIcc a₁ b₁, g.Parallel (fun s => (s, b₂)) (fun _ => (1, 0)) Z₃ t)
    (h₄ : ∀ t ∈ Set.uIcc a₂ b₂, g.Parallel (fun s => (a₁, s)) (fun _ => (0, 1)) Z₄ t)
    (c₁ : Z₂ a₂ = Z₁ b₁) (c₂ : Z₃ b₁ = Z₂ b₂) (c₃ : Z₄ b₂ = Z₃ a₁) :
    g.frame (a₁, a₂) (Z₄ a₂) =
      Complex.exp (Complex.I * (∫ u in a₁..b₁, ∫ v in a₂..b₂, g.K (u, v) * √(g.W (u, v)) : ℝ)) *
        g.frame (a₁, a₂) (Z₁ a₁) :=
  SurfaceMetric.holonomy_rectangle g hg h₁ h₂ h₃ h₄ c₁ c₂ c₃

/-! ## `torsion-loop` · Torsion is the translation by which a loop fails to close -/

open Topology Asymptotics in
/-- **Reference Point `torsion-loop`** (Lean). A linear connection with symbols `Γ` of the class `C²` in a
chart of any dimension. From `p` draw the sides `εu` and `εv`, each an autoparallel that carries the
other vector along (`Loops.IsSide`). The parallelogram with the sides in the order `v`, `u` ends at
`ε² T(u, v) + O(ε³)` from the one in the order `u`, `v`; `T(u, v) = Γ(u, v) - Γ(v, u)` is the torsion.
The integral formula is the companion `RP_torsion_loop_burgers`. -/
theorem RP_torsion_loop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : E → E →L[ℝ] E →L[ℝ] E} {p u v : E} (hΓ : ContDiffAt ℝ 2 Γ p)
    {γ₁ V₁ W₁ γ₂ V₂ W₂ γ₃ V₃ W₃ γ₄ V₄ W₄ : ℝ → ℝ → E}
    (h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Loops.IsSide Γ ε p u v (γ₁ ε) (V₁ ε) (W₁ ε))
    (h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Loops.IsSide Γ ε (γ₁ ε ε) (W₁ ε ε) (V₁ ε ε) (γ₂ ε) (V₂ ε) (W₂ ε))
    (h₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Loops.IsSide Γ ε p v u (γ₃ ε) (V₃ ε) (W₃ ε))
    (h₄ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Loops.IsSide Γ ε (γ₃ ε ε) (W₃ ε ε) (V₃ ε ε) (γ₄ ε) (V₄ ε) (W₄ ε)) :
    (fun ε => γ₄ ε ε - γ₂ ε ε - ε ^ 2 • (Γ p u v - Γ p v u)) =O[𝓝[>] 0] fun ε : ℝ => ε ^ 3 :=
  Loops.torsion_loop hΓ h₁ h₂ h₃ h₄

open MeasureTheory IntroStokes in
/-- Companion of `torsion-loop`, the Burgers vector. The connection is flat on `U`, with a parallel frame
`f` and the dual coframe `θ`. Then for every surface glued from finitely many patches the circuit
`∮ θ` around its boundary is the integral of the torsion over it, in every component `l`. -/
theorem RP_torsion_loop_burgers {ι E G : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] {Γ : E → E →L[ℝ] E →L[ℝ] E}
    {U : Set E} (hU : IsOpen U) {f : E → G →L[ℝ] E} {θ : E → E →L[ℝ] G}
    (hf : DifferentiableOn ℝ f U) (hθ : ContDiffOn ℝ 1 θ U)
    (left : ∀ x ∈ U, ∀ a, θ x (f x a) = a) (right : ∀ x ∈ U, ∀ X, f x (θ x X) = X)
    (par : ∀ x ∈ U, ∀ a X, fderiv ℝ f x X a + Γ x X (f x a) = 0) {r : ι → ℝ × ℝ → E}
    (hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p) (hm : ∀ i, Set.MapsTo (r i) square U)
    (g : Gluing r) (l : G →L[ℝ] ℝ) :
    ∑ e ∈ g.innerᶜ, Loops.along (fun x => l ∘L θ x) (edge r e) =
      ∑ i, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, l (θ (r i (u, v))
        (Γ (r i (u, v)) (ru (r i) (u, v)) (rv (r i) (u, v)) -
          Γ (r i (u, v)) (rv (r i) (u, v)) (ru (r i) (u, v)))) :=
  Loops.burgers hU hθ (fun _ hx X Y => Loops.coframe_parallel hU hf
    (hθ.differentiableOn one_ne_zero) left right par hx X Y) hr hm g l

/-- Companion of `torsion-loop`, two defects of crystals. Around a screw dislocation along the line `w`
the displacement `b φ / 2π` jumps by `b` on every circle that encloses the line,
`(b / 2πi) ∮ dz / (z - w) = b`; and two opposite disclinations of angle `Ω` at `c₁`, `c₂` leave the
translation of length `2 |sin (Ω/2)| |c₂ - c₁|`. -/
theorem RP_torsion_loop_defects :
    (∀ (b c w : ℂ) (R : ℝ), w ∈ Metric.ball c R →
      b / (2 * π * Complex.I) * (∮ z in C(c, R), (z - w)⁻¹) = b) ∧
    (∀ (Ω : ℝ) (c₁ c₂ : ℂ),
      ‖(c₂ - c₁) * (1 - Complex.exp (-Ω * Complex.I))‖ = 2 * |sin (Ω / 2)| * ‖c₂ - c₁‖) :=
  ⟨fun b c w _ hw => Defects.screw_burgers b c w hw, Defects.dipole_burgers_norm⟩

/-! ## `stokes` · Stokes' theorem: the integral of a derivative is an integral over the boundary -/

open Stokes in
open scoped Manifold ContDiff in
/-- **Reference Point `stokes`** (Lean). Stokes' theorem. `M` is a smooth manifold with boundary of the
dimension `n + 1`, in Mathlib's sense: its charts are open sets of the half-space `0 ≤ x₀`. It is
oriented by the sign of the form `Ω`, and `∂M` by the rule "outward direction first". `α` is a form of
the degree `n` and of the class `C¹` that vanishes outside a compact set `K`. Then the integral of
`dα` over `M` is the integral of `α` over `∂M`, whatever charts and partitions of unity (`P`, `P'`) are used
to compute the two sides. -/
theorem RP_stokes {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {Ω : Form (𝓡∂ (n + 1)) M (n + 1)} (hΩ : Orients Ω) {K : Set M} (hK : IsCompact K)
    {α : Form (𝓡∂ (n + 1)) M n} (hα : Smooth 1 α) (h0 : ∀ x ∉ K, α x = 0)
    (P P' : Pieces (𝓡∂ (n + 1)) K) :
    P.integral Ω (d α) = P'.boundary Ω α :=
  Stokes.stokes_boundary hΩ hK hα h0 P P'

open Stokes in
open scoped Manifold ContDiff in
/-- Companion of `stokes`: a manifold without boundary, whose charts are open sets of `ℝⁿ⁺¹`. There the
integral of a derivative is zero. -/
theorem RP_stokes_no_boundary {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Coords (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    {Ω : Form (𝓡 (n + 1)) M (n + 1)} (hΩ : Orients Ω) {K : Set M} (hK : IsCompact K)
    {α : Form (𝓡 (n + 1)) M n} (hα : Smooth 1 α) (h0 : ∀ x ∉ K, α x = 0)
    (P : Pieces (𝓡 (n + 1)) K) :
    P.integral Ω (d α) = 0 :=
  Stokes.stokes_no_boundary hΩ hK hα h0 P

open Stokes in
open scoped Manifold ContDiff in
/-- Companion of `stokes`: the integral over a manifold exists and depends on no choice. Every compact set
has finitely many charts with a smooth partition of unity, and any two such choices give a
continuous form of the top degree the same integral. -/
theorem RP_stokes_integral {n : ℕ} {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ (Coords (n + 1)) H}
    [IsManifold I ∞ M] {Ω : Form I M (n + 1)} (hΩ : Orients Ω) {K : Set M} (hK : IsCompact K) :
    Nonempty (Pieces I K) ∧ ∀ α : Form I M (n + 1),
      (∀ c, ContinuousOn (loc α c) (extChartAt I c).target) → (∀ x ∉ K, α x = 0) →
      ∀ P P' : Pieces I K, P.integral Ω α = P'.integral Ω α :=
  ⟨Stokes.pieces_exist hK, fun _ hα h0 P P' => Stokes.integral_unique hΩ hK hα h0 P P'⟩

/-- Companion of `stokes`, the second formula: Green's formula on a rectangle. For `ω = P dx + Q dy`
with differentiable coefficients and an integrable `∂Q/∂x - ∂P/∂y`, the integral of `dω` over
`[a₁, b₁] × [a₂, b₂]` is the integral of `ω` around its boundary, run anticlockwise. -/
theorem RP_stokes_green (P Q : ℝ × ℝ → ℝ) (P' Q' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ) (a₁ a₂ b₁ b₂ : ℝ)
    (hP : ∀ p, HasFDerivAt P (P' p) p) (hQ : ∀ p, HasFDerivAt Q (Q' p) p)
    (hi : MeasureTheory.IntegrableOn (fun p => Q' p (1, 0) - P' p (0, 1))
      (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂)) :
    ∫ x in a₁..b₁, ∫ y in a₂..b₂, Q' (x, y) (1, 0) - P' (x, y) (0, 1)
      = (∫ x in a₁..b₁, P (x, a₂)) + (∫ y in a₂..b₂, Q (b₁, y))
        - (∫ x in a₁..b₁, P (x, b₂)) - ∫ y in a₂..b₂, Q (a₁, y) :=
  Manifolds.green P Q P' Q' a₁ a₂ b₁ b₂ hP hQ hi

open MeasureTheory IntroStokes in
/-- Companion of `stokes`, for 1-forms on a surface. The surface is glued from finitely many patches of the
class `C²` in a normed space of any dimension, and `α` is of the class `C¹` around it: the integral of
`dα` over the surface is the integral of `α` along the outer sides. -/
theorem RP_stokes_surface {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {α : V → V →L[ℝ] ℝ} {U : Set V} (hU : IsOpen U) (hα : ContDiffOn ℝ 1 α U)
    {r : ι → ℝ × ℝ → V} (hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p)
    (hm : ∀ i, Set.MapsTo (r i) square U) (g : Gluing r) :
    ∑ i, Loops.sweep α (r i) = ∑ e ∈ g.innerᶜ, Loops.along α (edge r e) :=
  Loops.form_stokes hU hα hr hm g

open Stokes in
open scoped Manifold ContDiff in
/-- Companion of `stokes`: `d ∘ d = 0` on a manifold, and therefore the boundary of a boundary carries
nothing, `∫_∂M dβ = 0`. -/
theorem RP_stokes_closed {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace (n + 1 + 1)) M] [IsManifold (𝓡∂ (n + 1 + 1)) ∞ M]
    {Ω : Form (𝓡∂ (n + 1 + 1)) M (n + 1 + 1)} (hΩ : Orients Ω) {K : Set M} (hK : IsCompact K)
    {β : Form (𝓡∂ (n + 1 + 1)) M n} (hβ : Smooth 2 β) (h0 : ∀ x ∉ K, β x = 0)
    (P : Pieces (𝓡∂ (n + 1 + 1)) K) :
    (∀ x, d (d β) x = 0) ∧ P.boundary Ω (d β) = 0 :=
  ⟨Stokes.d_d hβ, Stokes.boundary_twice hΩ hK hβ h0 P⟩

/-- Companion of `stokes`, the example: for `ω = -y dx + x dy` on `[0, a] × [0, b]` both sides are
twice the area. -/
theorem RP_stokes_rotation (a b : ℝ) :
    (∫ _x in (0 : ℝ)..a, -(0 : ℝ)) + (∫ _y in (0 : ℝ)..b, a) - (∫ _x in (0 : ℝ)..a, -b)
        - (∫ _y in (0 : ℝ)..b, (0 : ℝ))
      = ∫ _x in (0 : ℝ)..a, ∫ _y in (0 : ℝ)..b, (2 : ℝ) :=
  Manifolds.green_rotation a b

/-! ## `small-loop` · Curvature is the holonomy of a small loop -/

open Topology Asymptotics in
/-- **Reference Point `small-loop`** (Lean). A connection `d + A` of the class `C²` on a bundle with any
normed fibre `G`, written in a frame over a chart of any dimension. The parallel transport around
the parallelogram `p → p + εu → p + εu + εv → p + εv → p` is `1 - ε² F(u, v) + O(ε³)`, with the
curvature `F = dA + A ∧ A` (`Loops.curvature`). The second formula, for a complex line, is the
companion `RP_small_loop_line`. -/
theorem RP_small_loop {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : E → E →L[ℝ] G →L[ℝ] G} {p u v : E}
    (hA : ContDiffAt ℝ 2 A p) {M₁ M₂ M₃ M₄ : ℝ → ℝ → G →L[ℝ] G}
    (h₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Loops.IsTransport A p u ε (M₁ ε))
    (h₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Loops.IsTransport A (p + ε • u) v ε (M₂ ε))
    (h₃ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Loops.IsTransport A (p + ε • u + ε • v) (-u) ε (M₃ ε))
    (h₄ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Loops.IsTransport A (p + ε • v) (-v) ε (M₄ ε)) :
    (fun ε => M₄ ε ε * M₃ ε ε * M₂ ε ε * M₁ ε ε - (1 - ε ^ 2 • Loops.curvature A p u v))
      =O[𝓝[>] 0] fun ε : ℝ => ε ^ 3 :=
  Loops.small_loop hA h₁ h₂ h₃ h₄

open MeasureTheory IntroStokes in
/-- Companion of `small-loop`, the second formula. The fibre is one complex line, `A = -iα`, and `D` is a
surface of the chart glued from finitely many patches, with the outer sides `e 0, …, e (n - 1)`. The
transport once around the boundary multiplies by `exp (i ∮ α) = exp (i ∬_D dα)`. -/
theorem RP_small_loop_line {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {α : V → V →L[ℝ] ℝ} {U : Set V} (hU : IsOpen U) (hα : ContDiffOn ℝ 1 α U)
    {r : ι → ℝ × ℝ → V} (hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p)
    (hm : ∀ i, Set.MapsTo (r i) square U) {g : Gluing r} {n : ℕ} {e : ℕ → ι × Fin 4}
    (b : Loops.Rim g n e) {Z : ℕ → ℝ → ℂ}
    (hZ : ∀ k < n, ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (Z k)
      (Complex.I * α (edge r (e k) t) (deriv (edge r (e k)) t) * Z k t) (Set.Icc 0 1) t)
    (next : ∀ k < n, Z (k + 1) 0 = Z k 1) :
    Z n 0 = Complex.exp (Complex.I *
        (∑ k ∈ Finset.range n, Loops.along α (edge r (e k)) : ℝ)) * Z 0 0 ∧
      Z n 0 = Complex.exp (Complex.I * (∑ i, Loops.sweep α (r i) : ℝ)) * Z 0 0 :=
  Loops.line_holonomy hU hα hr hm b hZ next

/-- Companion of `small-loop`, the computation in models. For the constant field `B` on the rectangle
`[0, a] × [0, b]`, the loop integral of the potential is the flux `B a b` in the symmetric gauge
and in Landau's gauge; the curvature does not see a change of gauge `dχ` (the mixed second
derivatives of `χ` agree). -/
theorem RP_small_loop_models :
    (∀ B a b : ℝ,
      (∫ _x in (0:ℝ)..a, -(B / 2) * (0:ℝ)) + (∫ _y in (0:ℝ)..b, B / 2 * a)
        - (∫ _x in (0:ℝ)..a, -(B / 2) * b) - (∫ _y in (0:ℝ)..b, B / 2 * (0:ℝ)) = B * a * b) ∧
    (∀ B a b : ℝ,
      (∫ _x in (0:ℝ)..a, -B * (0:ℝ)) - (∫ _x in (0:ℝ)..a, -B * b) = B * a * b ∧
      (∫ _x in (0:ℝ)..a, ∫ _y in (0:ℝ)..b, B) = B * a * b) ∧
    (∀ (χ : ℝ × ℝ → ℝ), ContDiff ℝ 2 χ → ∀ p : ℝ × ℝ,
      fderiv ℝ (fderiv ℝ χ) p (1, 0) (0, 1) - fderiv ℝ (fderiv ℝ χ) p (0, 1) (1, 0) = 0) :=
  ⟨Bundles.rectangle_holonomy, Bundles.rectangle_flux, Bundles.gauge_invariance⟩

/-- Companion of `small-loop`: two steps in two orders differ, to the second order, by the commutator. -/
theorem RP_small_loop_commutator {R : Type*} [Ring R] (A B : R) :
    (1 + A) * (1 + B) - (1 + B) * (1 + A) = A * B - B * A :=
  Bundles.steps_commutator A B

open scoped Matrix.Norms.Operator in
/-- Companion of `small-loop`, the sphere: one lap around the parallel of colatitude `θ` is the rotation
by `2π (1 - cos θ)`, the area of the cap. -/
theorem RP_small_loop_latitude (θ : ℝ) :
    NormedSpace.exp ((2 * π) • (cos θ • !![(0:ℝ), 1; -1, 0])) =
      !![cos (2 * π * (1 - cos θ)), -sin (2 * π * (1 - cos θ));
         sin (2 * π * (1 - cos θ)), cos (2 * π * (1 - cos θ))] ∧
    2 * π * (1 - cos θ) = ∫ u in (0 : ℝ)..θ, 2 * π * sin u :=
  Bundles.latitude_holonomy θ

/-! ## `longest-path` · The straight timelike path is the longest -/

/-- **Reference Point `longest-path`** (Lean). The form `⟨u, v⟩ = u₀ v₀ - (x, y)` on `ℝ × V`, where
`V` is any real inner product space; `V = ℝⁿ⁻¹` gives `ℝ^{1,n-1}`. The sum of two future-directed
timelike vectors is one, `⟨u, v⟩ ≥ τ(u) τ(v)`, `τ(u) + τ(v) ≤ τ(u + v)`, and equality holds in either
exactly when `u` and `v` are parallel. -/
theorem RP_longest_path {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {u v : ℝ × V}
    (hu : Lorentz.Ahead u) (hv : Lorentz.Ahead v) :
    Lorentz.Ahead (u + v) ∧
    Lorentz.proper u * Lorentz.proper v ≤ Lorentz.dot u v ∧
    Lorentz.proper u + Lorentz.proper v ≤ Lorentz.proper (u + v) ∧
    (Lorentz.dot u v = Lorentz.proper u * Lorentz.proper v ↔ v = (v.1 / u.1) • u) ∧
    (Lorentz.proper (u + v) = Lorentz.proper u + Lorentz.proper v ↔ v = (v.1 / u.1) • u) :=
  ⟨Lorentz.Ahead.add hu hv, Lorentz.product_any hu hv, Lorentz.triangle_any hu hv,
    Lorentz.product_any_eq_iff hu hv, Lorentz.triangle_any_eq_iff hu hv⟩

/-- Companion of `longest-path`, the curves: a future-directed timelike curve, with corners at
countably many places at most, takes at most the proper time of the segment between its ends, and
exactly that time when it runs along the segment, always forwards. -/
theorem RP_longest_path_curve {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {γ γ' : ℝ → ℝ × V} {a b : ℝ} (hab : a < b) (h : Lorentz.WorldLine γ γ' a b) :
    Lorentz.Ahead (γ b - γ a) ∧
    ∫ t in a..b, Lorentz.proper (γ' t) ≤ Lorentz.proper (γ b - γ a) ∧
    (∫ t in a..b, Lorentz.proper (γ' t) = Lorentz.proper (γ b - γ a) ↔
      ∃ f : ℝ → ℝ, f a = 0 ∧ f b = 1 ∧ StrictMonoOn f (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b, γ t = γ a + f t • (γ b - γ a)) :=
  ⟨(Lorentz.longest hab h).1, (Lorentz.longest hab h).2, Lorentz.longest_only hab h,
    fun ⟨_, _, _, _, hf⟩ => Lorentz.along_segment hab h hf⟩

/-- Companion of `longest-path`: the two inequalities in the coordinates of `ℝ^{1,3}`. -/
theorem RP_longest_path_four {u v : Fin 4 → ℝ} (hu : 0 < Lorentz.form4 u u) (hu0 : 0 < u 0)
    (hv : 0 < Lorentz.form4 v v) (hv0 : 0 < v 0) :
    Lorentz.form4 u u * Lorentz.form4 v v ≤ Lorentz.form4 u v ^ 2 ∧
    Lorentz.tau4 u + Lorentz.tau4 v ≤ Lorentz.tau4 (u + v) :=
  ⟨Lorentz.cauchy_schwarz_reversed4 u v hu hv, Lorentz.triangle_reversed4 hu hu0 hv hv0⟩

/-! ## `normal-modes` · A pair of forms has a basis of normal modes -/

/-- **Reference Point `normal-modes`** (Lean). Let `M` and `K` be real symmetric matrices of any order, `M`
positive definite. Then there are a matrix `A`, whose columns are the modes, and numbers `d`, the
squares of the frequencies, with `Aᵀ M A = 1` (the modes are orthonormal for `M`),
`Aᵀ K A = diag d` and `K A = M A diag d` (every column solves `K a = d M a`). -/
theorem RP_normal_modes {n : Type*} [Fintype n] [DecidableEq n] (M K : Matrix n n ℝ) (hM : M.IsSymm)
    (hK : K.IsSymm) (hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) :
    ∃ A : Matrix n n ℝ, ∃ d : n → ℝ,
      Aᵀ * M * A = 1 ∧ Aᵀ * K * A = diagonal d ∧ K * A = M * A * diagonal d :=
  NormalModes.pair_of_forms M K hM hK hpos

/-- Companion of `normal-modes`, the motion: a mode `K a = ω² M a` gives the solution `cos(ω t) a` of
`M q'' + K q = 0`. -/
theorem RP_normal_modes_solution {n : Type*} [Fintype n] (M K : Matrix n n ℝ) (a : n → ℝ) (ω : ℝ)
    (h : K *ᵥ a = (ω ^ 2) • (M *ᵥ a)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (ω * s) • a) ((-(ω * Real.sin (ω * t))) • a) t ∧
    HasDerivAt (fun s : ℝ => (-(ω * Real.sin (ω * s))) • a) ((-(ω ^ 2 * Real.cos (ω * t))) • a) t ∧
    M *ᵥ ((-(ω ^ 2 * Real.cos (ω * t))) • a) + K *ᵥ (Real.cos (ω * t) • a) = 0 :=
  NormalModes.mode_solves M K a ω h t

/-! ## `lyapunov-fence` · A function that does not grow along the flow fences the equilibrium -/

/-- **Reference Point `lyapunov-fence`** (Lean). Lyapunov's direct method with an explicit `δ`: if
`α ‖x‖² ≤ V x ≤ β ‖x‖²` and `V` does not grow along a flow `φ` on a normed space, then what
starts within `ε √(α/β)` of the origin stays within `ε`; and a function with `v' ≤ -c v` decays
like `e^{-ct}`. -/
theorem RP_lyapunov_fence {E : Type*} [NormedAddCommGroup E] (φ : ℝ → E → E) (V : E → ℝ) (α β : ℝ)
    (hα : 0 < α) (hβ : 0 < β) (hlow : ∀ x, α * ‖x‖ ^ 2 ≤ V x) (hup : ∀ x, V x ≤ β * ‖x‖ ^ 2)
    (hV : ∀ x t, 0 ≤ t → V (φ t x) ≤ V x) :
    (∀ ε : ℝ, 0 < ε → ∀ x : E, ‖x‖ < ε * Real.sqrt (α / β) → ∀ t : ℝ, 0 ≤ t → ‖φ t x‖ < ε) ∧
    (∀ (v v' : ℝ → ℝ) (c : ℝ), (∀ t, HasDerivAt v (v' t) t) →
      (∀ t, 0 ≤ t → v' t ≤ -c * v t) → ∀ t : ℝ, 0 ≤ t → v t ≤ v 0 * Real.exp (-c * t)) :=
  ⟨fun ε hε x hx t ht => Stability.lyapunov_delta φ V α β hα hβ hlow hup hV ε hε x hx t ht,
   fun v v' c hv h _ ht => Stability.lyapunov_decay v v' c hv h ht⟩

/-- Companion of `lyapunov-fence`, the energy: along `x'' = -U'(x) - b x'` the energy `v²/2 + U(x)` has the
derivative `-b v²`. -/
theorem RP_lyapunov_fence_energy (U U' : ℝ → ℝ) (hU : ∀ s, HasDerivAt U (U' s) s) (b : ℝ)
    (x v : ℝ → ℝ) (t : ℝ) (hx : HasDerivAt x (v t) t)
    (hv : HasDerivAt v (-U' (x t) - b * v t) t) :
    HasDerivAt (fun u => v u ^ 2 / 2 + U (x u)) (-b * v t ^ 2) t :=
  Stability.energy_derivative U U' hU b x v t hx hv

/-! ## `plancherel` · The Fourier transform is unitary and turns the derivative into a multiplication -/

open MeasureTheory FourierTransform in
/-- **Reference Point `plancherel`** (Lean). With `𝓕 f (ξ) = ∫ f(x) e^{-2πixξ} dx`: on `L²(ℝ)` the Fourier transform
keeps the inner product and is onto (Plancherel), and for an integrable differentiable `f` with an
integrable derivative `𝓕 (f') (ξ) = 2πiξ 𝓕 f (ξ)`. All three parts are Mathlib's theorems. -/
theorem RP_plancherel :
    (∀ f g : Lp ℂ 2 (volume : Measure ℝ), inner ℂ (𝓕 f) (𝓕 g) = inner ℂ f g) ∧
      (∀ g : Lp ℂ 2 (volume : Measure ℝ), ∃ f : Lp ℂ 2 (volume : Measure ℝ), 𝓕 f = g) ∧
      ∀ f : ℝ → ℂ, Integrable f → Differentiable ℝ f → Integrable (deriv f) →
        𝓕 (deriv f) = fun ξ : ℝ => (2 * π * Complex.I * ξ) • 𝓕 f ξ :=
  FourierAnalysis.plancherel_reference

open MeasureTheory FourierTransform in
/-- Companion of `plancherel`, every dimension: on `L²(ℝᵈ)` the transform keeps the inner product and
is onto. -/
theorem RP_plancherel_euclidean (d : ℕ) :
    (∀ f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        inner ℂ (𝓕 f) (𝓕 g) = inner ℂ f g) ∧
      ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))), 𝓕 f = g :=
  FourierAnalysis.plancherel_euclidean d

/-! ## `resolvent-laplace` · The resolvent is the Laplace transform of the propagator -/

/-- **Reference Point `resolvent-laplace`** (Lean). Let `a` be an element of a complex Banach algebra, a
square matrix or a bounded operator on a Banach space, with `‖e^{ta}‖ ≤ M e^{ωt}` for `t ≥ 0`, and let
`Re s > ω`. Then `s` is not in the spectrum of `a`, the integral converges absolutely, and
`∫₀^∞ e^{-st} e^{ta} dt = (s - a)⁻¹` (`resolvent a s` in Mathlib). -/
theorem RP_resolvent_laplace {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (a : 𝔸) {M ω : ℝ}
    (hM : ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • a)‖ ≤ M * Real.exp (ω * t))
    {s : ℂ} (hs : ω < s.re) :
    s ∉ spectrum ℂ a ∧
    MeasureTheory.IntegrableOn (fun t : ℝ =>
      Complex.exp (-s * t) • NormedSpace.exp ((t : ℂ) • a)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * t) • NormedSpace.exp ((t : ℂ) • a) =
      resolvent a s :=
  Transforms.resolvent_banach a hM hs

open scoped Matrix.Norms.Operator in
/-- **For a matrix every `ω` larger than the real parts of the eigenvalues will do**, and to the right of all
eigenvalues the transforms of the entries of `e^{tA}` are the entries of `(s - A)⁻¹`. -/
theorem RP_resolvent_laplace_matrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) :
    (∀ ω : ℝ, (∀ l ∈ spectrum ℂ A, l.re < ω) → ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ M * Real.exp (ω * t)) ∧
    ∀ s : ℂ, (∀ l ∈ spectrum ℂ A, l.re < s.re) → ∀ i j : n,
      ∫ t in Set.Ioi (0 : ℝ),
        Complex.exp (-s * t) * NormedSpace.exp ((t : ℂ) • A) i j =
      (s • (1 : Matrix n n ℂ) - A)⁻¹ i j :=
  ⟨fun _ h => MatrixExp.growth_bound A h, fun _ h i j => (Transforms.resolvent_matrix A h i j).2⟩

/-- **Two cases in the open**: a real number `a < s`, and the rotation `J = !![0, -1; 1, 0]` with `s > 0`,
where the transforms of the entries of `e^{tJ}` come from the table and form the inverse of `s - J`. -/
theorem RP_resolvent_laplace_cases :
    (∀ (a s : ℝ), a < s → Transforms.laplace (fun t => Real.exp (a * t)) s = (s - a)⁻¹) ∧
    (∀ s : ℝ, 0 < s →
      (s • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![0, -1; 1, 0]) *
        Matrix.of (fun i j =>
          Transforms.laplace (fun t => (NormedSpace.exp (t • !![(0:ℝ), -1; 1, 0])) i j) s) = 1) :=
  ⟨fun a _ hs => Transforms.resolvent_scalar a hs, fun _ hs => Transforms.resolvent_rotation hs⟩

end ReferencePoints
