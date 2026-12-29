import Mathlib
import SpaceLean.Comparison
import SpaceLean.Transport
import SpaceLean.Thurston
import SpaceLean.MatrixExp

/-!
# Bundles with a connection (lesson `bundles_connection`)

A connection is a rule for carrying the fibre of a bundle along a curve. This file checks the
computations of the lesson in the smallest models where everything is explicit.

* **Christoffel symbols.** For `ds² = dr² + f(r)² dθ²` the symbols are `Γ^r_{θθ} = -f f'` and
  `Γ^θ_{rθ} = f'/f`; they are compatible with the metric, and the curvature computed from them is
  `K = -f''/f`: `1` for `f = sin` (the sphere), `0` for `f = r` (the plane), `-1` for `f = sinh`
  (the hyperbolic plane). The half-plane `(dx² + dy²)/y²` has `Γ^x_{xy} = -1/y`, `Γ^y_{xx} = 1/y`,
  `Γ^y_{yy} = -1/y` and the curvature `-1`.
* **Parallel transport is a linear system.** Along the parallel of the sphere at the angle `θ₀`
  from the pole the equation of transport is `V' = A V` with a constant matrix; in the orthonormal
  frame `A = cos θ₀ · J`, the solution is the rotation by `s cos θ₀`, and after one lap the angle
  is the area `2π (1 - cos θ₀)` of the cap. Along the horocycle `y = 1` the rate is `1`.
* **Connection form and curvature.** For `A = P dx + Q dy` the curvature is `∂Q/∂x - ∂P/∂y`; a
  change of gauge `A + dχ` does not change it; the constant field has the potential
  `(B/2)(-y dx + x dy)`, and the holonomy around a rectangle is the flux `B a b`.
* **Matrices.** With constant coefficients `F_{xy} = [A_x, A_y]`; it turns with the gauge,
  it is not zero for the rotations of space or for Pauli's matrices, and Bianchi's identity is
  Jacobi's identity.
* **Transition functions.** The product of the transition functions around the circle does not
  depend on the trivializations; it is `-1` for the Möbius band, and every continuous section of
  the Möbius band has a zero.
* **The Hopf map** `(z, w) ↦ (2 z w̄, |z|² - |w|²)` sends the unit sphere of `ℂ²` to the unit
  sphere of `ℂ × ℝ` and is constant on the circles `(e^{iθ} z, e^{iθ} w)`.

Mathlib has fibre bundles, vector bundles, covariant derivatives, torsion and the Levi-Civita
connection (`CovariantDerivative.IsLeviCivitaConnection`), but not yet Christoffel symbols, the
curvature tensor, parallel transport, holonomy, Ehresmann connections or principal bundles; the
statements below are therefore computations in coordinates, not instances of a general theorem.
-/

open Real Matrix

namespace Bundles

/-! ## Christoffel symbols of `dr² + f(r)² dθ²` -/

/-- **Compatibility with the metric.** For `ds² = dr² + f² dθ²` the only derivative of the metric
is `∂_r g_{θθ} = 2 f f'`, and it equals `2 Γ^θ_{rθ} g_{θθ}` with `Γ^θ_{rθ} = f'/f`, and
`-2 Γ^r_{θθ}` with `Γ^r_{θθ} = -f f'`. -/
theorem polar_compatible (f : ℝ → ℝ) (f' r : ℝ) (hf : HasDerivAt f f' r) (h0 : f r ≠ 0) :
    HasDerivAt (fun r => f r ^ 2) (2 * (f' / f r) * f r ^ 2) r ∧
    2 * (f' / f r) * f r ^ 2 = -2 * (-(f r * f')) := by
  have e : 2 * (f' / f r) * f r ^ 2 = 2 * f r * f' := by field_simp
  refine ⟨?_, by rw [e]; ring⟩
  rw [e]
  exact (hf.pow 2).congr_deriv (by simp)

/-- **Curvature from the symbols.** With `Γ^r_{θθ} = -f f'` and `Γ^θ_{rθ} = f'/f` the one
component of the curvature tensor is `R^r_{θrθ} = ∂_r Γ^r_{θθ} - Γ^r_{θθ} Γ^θ_{rθ} = -f f''`, and
the Gauss curvature is `K = R^r_{θrθ} / g_{θθ} = -f''/f`. -/
theorem polar_curvature (f f' : ℝ → ℝ) (f'' r : ℝ) (hf : HasDerivAt f (f' r) r)
    (hf' : HasDerivAt f' f'' r) (h0 : f r ≠ 0) :
    HasDerivAt (fun r => -(f r * f' r)) (-(f' r * f' r + f r * f'')) r ∧
    (-(f' r * f' r + f r * f'') - -(f r * f' r) * (f' r / f r)) / f r ^ 2 = -f'' / f r := by
  refine ⟨(hf.mul hf').neg, ?_⟩
  field_simp
  ring

/-- The sphere `dθ² + sin²θ dφ²`: `Γ^θ_{φφ} = -sin θ cos θ`, `Γ^φ_{θφ} = cos θ / sin θ`, and they
are compatible with the metric. -/
theorem sphere_christoffel (θ : ℝ) (h0 : sin θ ≠ 0) :
    HasDerivAt (fun θ => sin θ ^ 2) (2 * (cos θ / sin θ) * sin θ ^ 2) θ ∧
    2 * (cos θ / sin θ) * sin θ ^ 2 = -2 * (-(sin θ * cos θ)) :=
  polar_compatible sin (cos θ) θ (hasDerivAt_sin θ) h0

/-- The curvature of the sphere, from its Christoffel symbols, is `1`. -/
theorem sphere_curvature (θ : ℝ) (h0 : sin θ ≠ 0) :
    (-(cos θ * cos θ + sin θ * -sin θ) - -(sin θ * cos θ) * (cos θ / sin θ)) / sin θ ^ 2 = 1 := by
  rw [(polar_curvature sin cos (-sin θ) θ (hasDerivAt_sin θ) (hasDerivAt_cos θ) h0).2]
  field_simp

/-- The hyperbolic plane in polar coordinates, `dr² + sinh² r dθ²`: the curvature is `-1`. -/
theorem hyperbolic_curvature (r : ℝ) (h0 : sinh r ≠ 0) :
    (-(cosh r * cosh r + sinh r * sinh r) - -(sinh r * cosh r) * (cosh r / sinh r)) / sinh r ^ 2
      = -1 := by
  rw [(polar_curvature sinh cosh (sinh r) r (hasDerivAt_sinh r) (hasDerivAt_cosh r) h0).2]
  field_simp

/-- The plane in polar coordinates, `dr² + r² dθ²`: `Γ^r_{θθ} = -r`, `Γ^θ_{rθ} = 1/r`, and the
curvature is `0`. -/
theorem plane_curvature (r : ℝ) (h0 : r ≠ 0) :
    (-((1 : ℝ) * 1 + r * 0) - -(r * 1) * (1 / r)) / r ^ 2 = 0 := by
  have h := (polar_curvature (fun r => r) (fun _ => 1) 0 r (hasDerivAt_id r)
    (hasDerivAt_const r 1) h0).2
  simpa using h

/-- **Bridge to lesson `ehg_exponential_map_curvatures`.** `K = -f''/f` is Jacobi's equation `f'' + K f = 0`: the three functions
of `jacobi_sphere`, `jacobi_plane` and `jacobi_hyperbolic` give `K = 1, 0, -1`. -/
theorem curvature_by_jacobi (r : ℝ) :
    (sin r ≠ 0 → -deriv (deriv sin) r / sin r = 1) ∧
    -deriv (deriv fun t : ℝ => t) r = 0 ∧
    (sinh r ≠ 0 → -deriv (deriv sinh) r / sinh r = -1) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · have e : deriv (deriv sin) r = -sin r := by linarith [jacobi_sphere r]
    rw [e]; field_simp
  · rw [jacobi_plane r]; simp
  · have e : deriv (deriv sinh) r = sinh r := by linarith [jacobi_hyperbolic r]
    rw [e]; field_simp

/-! ## Christoffel symbols of the half-plane -/

/-- The half-plane `(dx² + dy²)/y²`: the metric depends on `y` only, `∂_y g_{xx} = ∂_y g_{yy} =
-2/y³`, and this is `2 Γ^x_{xy} g_{xx}` with `Γ^x_{xy} = -1/y`, `2 Γ^y_{yy} g_{yy}` with
`Γ^y_{yy} = -1/y`, and `-2 Γ^y_{xx} g_{yy}` with `Γ^y_{xx} = 1/y`. -/
theorem halfplane_christoffel (y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 / y ^ 2) (2 * (-1 / y) * (1 / y ^ 2)) y ∧
    2 * (-1 / y) * (1 / y ^ 2) = -2 * (1 / y) * (1 / y ^ 2) := by
  refine ⟨?_, by ring⟩
  have h := (hasDerivAt_pow 2 y).inv (pow_ne_zero 2 hy)
  have e : (fun y : ℝ => 1 / y ^ 2) = fun y => (y ^ 2)⁻¹ := by funext y; simp
  rw [e]
  convert h using 1
  field_simp
  norm_num

/-- The curvature of the half-plane from its symbols:
`R^y_{xyx} = ∂_y Γ^y_{xx} + Γ^y_{yy} Γ^y_{xx} - Γ^y_{xx} Γ^x_{xy} = -1/y²`, and
`K = R^y_{xyx} / g_{xx} = -1`. -/
theorem halfplane_curvature (y : ℝ) (hy : y ≠ 0) :
    HasDerivAt (fun y : ℝ => 1 / y) (-1 / y ^ 2) y ∧
    (-1 / y ^ 2 + -1 / y * (1 / y) - 1 / y * (-1 / y)) / (1 / y ^ 2) = -1 := by
  constructor
  · have h := hasDerivAt_inv hy
    have e : (fun y : ℝ => 1 / y) = fun y => y⁻¹ := by funext y; simp
    rw [e]
    convert h using 1
    field_simp
  · field_simp
    ring

/-! ## Parallel transport is a linear system -/

open NormedSpace
open scoped Matrix.Norms.Operator

/-- Along the parallel `θ = θ₀` of the sphere, with the longitude as parameter, the equation of
transport `V'^k = -Γ^k_{φ j} V^j` has the constant matrix `!![0, sin θ₀ cos θ₀; -cos θ₀/sin θ₀, 0]`
in the coordinate basis. In the orthonormal frame `(e_θ, e_φ / sin θ₀)` it becomes `cos θ₀` times
the generator of rotations. -/
theorem latitude_matrix (θ : ℝ) (h0 : sin θ ≠ 0) :
    !![(1:ℝ), 0; 0, sin θ] * !![0, sin θ * cos θ; -(cos θ / sin θ), 0] * !![1, 0; 0, 1 / sin θ]
      = cos θ • !![(0:ℝ), 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- The solution of the system is the rotation by the angle `s cos θ₀` (against the frame): this is
`MatrixExp.latitude_exp`, with the matrix written as `cos θ₀ · J`. -/
theorem latitude_flow (θ s : ℝ) :
    exp (s • (cos θ • !![(0:ℝ), 1; -1, 0])) =
      !![cos (cos θ * s), sin (cos θ * s); -sin (cos θ * s), cos (cos θ * s)] := by
  have e : cos θ • !![(0:ℝ), 1; -1, 0] = !![(0:ℝ), cos θ; -cos θ, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [e, MatrixExp.latitude_exp]

/-- It is the only solution: a matrix function with `Y' = A Y`, `Y(0) = 1` is that rotation
(`MatrixExp.exp_unique`). -/
theorem latitude_unique (θ : ℝ) (Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hY : ∀ s, HasDerivAt Y ((cos θ • !![(0:ℝ), 1; -1, 0]) * Y s) s) (h0 : Y 0 = 1) (s : ℝ) :
    Y s = !![cos (cos θ * s), sin (cos θ * s); -sin (cos θ * s), cos (cos θ * s)] := by
  exact (MatrixExp.exp_unique _ Y hY h0 s).trans (latitude_flow θ s)

/-- **Holonomy of a parallel.** After one lap, `s = 2π`, the frame has turned by `2π cos θ₀`
against the vector. This is the same rotation as the turn by `Ω = 2π (1 - cos θ₀)` the other way,
and `Ω` is the area of the cap (`Transport.cap_area`). -/
theorem latitude_holonomy (θ : ℝ) :
    exp ((2 * π) • (cos θ • !![(0:ℝ), 1; -1, 0])) =
      !![cos (2 * π * (1 - cos θ)), -sin (2 * π * (1 - cos θ));
         sin (2 * π * (1 - cos θ)), cos (2 * π * (1 - cos θ))] ∧
    2 * π * (1 - cos θ) = ∫ u in (0 : ℝ)..θ, 2 * π * sin u := by
  refine ⟨?_, (Transport.cap_area θ).symm⟩
  rw [latitude_flow]
  have e : 2 * π * (1 - cos θ) = 2 * π - cos θ * (2 * π) := by ring
  rw [e, cos_two_pi_sub, sin_two_pi_sub, neg_neg]

/-- **Bridge to lesson `mirrors_transport_lie_riemann`.** The second column of the flow is the pair of functions of
`Transport.latitude_transport`, and the angle of one lap is that of `RP_holonomy_curvature`. -/
theorem latitude_bridge (θ s : ℝ) :
    exp (s • (cos θ • !![(0:ℝ), 1; -1, 0])) *ᵥ ![0, 1] = ![sin (cos θ * s), cos (cos θ * s)] ∧
    HasDerivAt (fun s => sin (cos θ * s)) (cos θ * cos (cos θ * s)) s ∧
    HasDerivAt (fun s => cos (cos θ * s)) (-cos θ * sin (cos θ * s)) s ∧
    2 * π - 2 * π * cos θ = ∫ u in (0 : ℝ)..θ, 2 * π * sin u := by
  refine ⟨?_, (Transport.latitude_transport θ s).1, (Transport.latitude_transport θ s).2,
    Transport.holonomy_eq_cap_area θ⟩
  rw [latitude_flow]
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- On the equator the matrix is zero and transport is the identity; near the pole the rate tends
to one turn per lap. -/
theorem equator_flow (s : ℝ) :
    exp (s • (cos (π / 2) • !![(0:ℝ), 1; -1, 0])) = 1 := by
  simp

/-- Along the horocycle `y = 1` of the half-plane, with `x = s`, the equation of transport is
`V'^x = -Γ^x_{xy} V^y`, `V'^y = -Γ^y_{xx} V^x`. Its matrix at the height `y` is
`!![0, 1/y; -1/y, 0]`; at `y = 1` the coordinate basis is orthonormal and the matrix is the
generator of rotations. -/
theorem horocycle_matrix :
    !![(0:ℝ), -(-1 / 1); -(1 / 1), 0] = !![(0:ℝ), 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The solution along the horocycle is the rotation by the length `s` itself
(`MatrixExp.horocycle_exp`), and it is the only one. -/
theorem horocycle_flow (Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hY : ∀ s, HasDerivAt Y (!![(0:ℝ), 1; -1, 0] * Y s) s) (h0 : Y 0 = 1) (s : ℝ) :
    Y s = !![cos s, sin s; -sin s, cos s] := by
  exact (MatrixExp.exp_unique _ Y hY h0 s).trans (MatrixExp.horocycle_exp s)

/-- Transport keeps lengths: the flow of a parallel is a matrix of determinant one whose transpose
is its inverse. -/
theorem latitude_orthogonal (θ s : ℝ) :
    (exp (s • (cos θ • !![(0:ℝ), 1; -1, 0])))ᵀ * exp (s • (cos θ • !![(0:ℝ), 1; -1, 0])) = 1 ∧
    (exp (s • (cos θ • !![(0:ℝ), 1; -1, 0]))).det = 1 := by
  rw [latitude_flow]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [sin_sq_add_cos_sq (cos θ * s)]
  · rw [Matrix.det_fin_two_of]
    nlinarith [sin_sq_add_cos_sq (cos θ * s)]

/-! ## Connection form and curvature on the plane -/

/-- The curvature of the connection form `A = P dx + Q dy` on the plane:
`F = ∂Q/∂x - ∂P/∂y`, the coefficient of `dx ∧ dy` in `dA`. -/
noncomputable def curv (P Q : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun x => Q x y) x - deriv (fun y => P x y) y

/-- The symmetric gauge `A = (B/2)(-y dx + x dy)` has the constant curvature `B`. -/
theorem curv_symmetric (B x y : ℝ) :
    curv (fun _ y => -(B / 2) * y) (fun x _ => B / 2 * x) x y = B := by
  simp only [curv]
  rw [deriv_const_mul_field, deriv_const_mul_field]
  simp

/-- Landau's gauge `A = -B y dx` has the same curvature `B`. -/
theorem curv_landau (B x y : ℝ) :
    curv (fun _ y => -B * y) (fun _ _ => 0) x y = B := by
  simp only [curv]
  rw [deriv_const_mul_field]
  simp

/-- The two gauges differ by `dχ`, `χ = (B/2) x y`: `∂χ/∂x = (B/2) y` and `∂χ/∂y = (B/2) x`. -/
theorem gauge_symmetric_landau (B x y : ℝ) :
    HasDerivAt (fun x => B / 2 * x * y) (-(B / 2) * y - -B * y) x ∧
    HasDerivAt (fun y => B / 2 * x * y) (B / 2 * x - 0) y := by
  constructor
  · have h := ((hasDerivAt_id x).const_mul (B / 2)).mul_const y
    convert h using 1
    simp; ring
  · have h := (hasDerivAt_id y).const_mul (B / 2 * x)
    convert h using 1
    simp only [id]; ring

/-- **Gauge invariance.** For a function `χ` of class `C²` on the plane the mixed second
derivatives agree, `∂_x ∂_y χ = ∂_y ∂_x χ`; so the curvature of `dχ` is zero and `A + dχ` has the
curvature of `A`. -/
theorem gauge_invariance (χ : ℝ × ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (p : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ χ) p (1, 0) (0, 1)
      - fderiv ℝ (fderiv ℝ χ) p (0, 1) (1, 0) = 0 := by
  have h := hχ.contDiffAt (x := p) |>.isSymmSndFDerivAt (by simp)
  rw [h (1, 0) (0, 1)]
  exact sub_self _

/-- The same for the curvature `curv` itself, when the gauge function is a product
`χ(x, y) = u(x) v(y)`: the form `dχ = u' v dx + u v' dy` has zero curvature. -/
theorem curv_exact (u v u' v' : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (u' x) x)
    (hv : ∀ y, HasDerivAt v (v' y) y) (x y : ℝ) :
    curv (fun x y => u' x * v y) (fun x y => u x * v' y) x y = 0 := by
  simp only [curv]
  rw [((hu x).mul_const (v' y)).deriv, ((hv y).const_mul (u' x)).deriv]
  ring

/-- **Holonomy is flux.** Around the rectangle `[0, a] × [0, b]`, counter-clockwise, the integral
of the symmetric gauge is `B a b`: the field times the area. -/
theorem rectangle_holonomy (B a b : ℝ) :
    (∫ _x in (0:ℝ)..a, -(B / 2) * (0:ℝ)) + (∫ _y in (0:ℝ)..b, B / 2 * a)
      - (∫ _x in (0:ℝ)..a, -(B / 2) * b) - (∫ _y in (0:ℝ)..b, B / 2 * (0:ℝ)) = B * a * b := by
  simp
  ring

/-- The same loop in Landau's gauge gives the same number, and both are the integral of the
curvature over the rectangle. -/
theorem rectangle_flux (B a b : ℝ) :
    (∫ _x in (0:ℝ)..a, -B * (0:ℝ)) - (∫ _x in (0:ℝ)..a, -B * b) = B * a * b ∧
    (∫ _x in (0:ℝ)..a, ∫ _y in (0:ℝ)..b, B) = B * a * b := by
  constructor
  · simp; ring
  · simp; ring

/-- **Bridge to lesson `mirrors_transport_lie_riemann`.** The loop of four magnetic translations along the sides of the rectangle
leaves exactly this phase (`Transport.magnetic_commutator`). -/
theorem rectangle_commutator (B a b : ℝ) :
    Transport.hmul B (Transport.hmul B (Transport.hmul B ((a, 0), 0) ((0, b), 0))
      (Transport.hinv ((a, 0), 0))) (Transport.hinv ((0, b), 0)) = ((0, 0), B * a * b) := by
  rw [Transport.magnetic_commutator]
  simp; ring

/-! ## Matrices: curvature is a commutator -/

/-- Two small steps in two orders differ by the commutator: the curvature `F_{xy} = [A_x, A_y]`
of a connection with constant coefficients. -/
theorem steps_commutator {R : Type*} [Ring R] (A B : R) :
    (1 + A) * (1 + B) - (1 + B) * (1 + A) = A * B - B * A := by
  noncomm_ring

/-- A change of gauge by a constant invertible `g` turns the curvature: with `A ↦ g A g⁻¹` the
commutator becomes `g [A_x, A_y] g⁻¹`. -/
theorem curvature_conj {R : Type*} [Ring R] (g h A B : R) (hg : h * g = 1) :
    (g * A * h) * (g * B * h) - (g * B * h) * (g * A * h) = g * (A * B - B * A) * h := by
  have key : ∀ X Y : R, (g * X * h) * (g * Y * h) = g * (X * Y) * h := by
    intro X Y
    calc (g * X * h) * (g * Y * h) = g * X * (h * g) * Y * h := by noncomm_ring
      _ = g * (X * Y) * h := by rw [hg]; noncomm_ring
  rw [key, key]
  noncomm_ring

/-- When the coefficients commute (one circle as the group) the curvature of a constant connection
is zero. -/
theorem curvature_abelian {R : Type*} [CommRing R] (A B : R) : A * B - B * A = 0 := by
  ring

/-- The rotations of space: the connection with `A_x = L_x`, `A_y = L_y` has the curvature `L_z`,
which is not zero (`Thurston.so3_bracket`). -/
theorem so3_curvature :
    Thurston.Lx * Thurston.Ly - Thurston.Ly * Thurston.Lx = Thurston.Lz ∧ Thurston.Lz ≠ 0 := by
  refine ⟨Thurston.so3_bracket.1, fun h => ?_⟩
  have h1 := congrFun (congrFun h 1) 0
  simp [Thurston.Lz] at h1

/-- Pauli's matrices: `[σ_x, σ_y] = 2i σ_z`; with `A_k = -(i/2) σ_k` the brackets are those of the
rotations, `[A_x, A_y] = A_z`. -/
theorem su2_curvature :
    (!![0, 1; 1, 0] * !![0, -Complex.I; Complex.I, 0]
      - !![0, -Complex.I; Complex.I, 0] * !![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
      = (2 * Complex.I) • !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Bianchi's identity** in the model with constant coefficients is Jacobi's identity:
`[A, [B, C]] + [B, [C, A]] + [C, [A, B]] = 0`, that is `[A_x, F_{yz}] + [A_y, F_{zx}] +
[A_z, F_{xy}] = 0`. -/
theorem bianchi_jacobi {R : Type*} [Ring R] (A B C : R) :
    (A * (B * C - C * B) - (B * C - C * B) * A) + (B * (C * A - A * C) - (C * A - A * C) * B)
      + (C * (A * B - B * A) - (A * B - B * A) * C) = 0 := by
  noncomm_ring

/-- The first Bianchi identity for the curvature tensor of constant curvature,
`R(X, Y)Z + R(Y, Z)X + R(Z, X)Y = 0` (`Transport.curvModel_bianchi`), together with the
antisymmetry `R(X, Y) = -R(Y, X)`. -/
theorem bianchi_first {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ℝ) (X Y Z : E) :
    Transport.curvModel K X Y Z + Transport.curvModel K Y Z X + Transport.curvModel K Z X Y = 0 ∧
    Transport.curvModel K X Y Z = -Transport.curvModel K Y X Z :=
  ⟨Transport.curvModel_bianchi K X Y Z, Transport.curvModel_antisymm K X Y Z⟩

/-! ## Bundles by transition functions: the Möbius band -/

/-- A line bundle over the circle, cut into two arcs, has two transition functions `t₁`, `t₂`
with values `±1`. A change of the two trivializations by signs `a`, `b` replaces them by
`a t₁ b` and `a t₂ b`; the product `t₁ t₂` does not change. -/
theorem transition_product (a b t₁ t₂ : ℝ) (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (a * t₁ * b) * (a * t₂ * b) = t₁ * t₂ := by
  have e : (a * t₁ * b) * (a * t₂ * b) = a ^ 2 * b ^ 2 * (t₁ * t₂) := by ring
  rw [e, ha, hb]; ring

/-- The Möbius band has the transitions `1`, `-1` (product `-1`), the cylinder `1`, `1`
(product `1`): no change of trivializations turns one into the other. -/
theorem mobius_not_trivial :
    ¬ ∃ a b : ℝ, a ^ 2 = 1 ∧ b ^ 2 = 1 ∧ a * 1 * b = 1 ∧ a * (-1) * b = 1 := by
  rintro ⟨a, b, -, -, h1, h2⟩
  linarith

/-- A section of the Möbius band over the circle is a function on `[0, 1]` whose end values are
glued with the sign `-1`. If it is continuous, it has a zero (the intermediate value theorem):
the band has no section without zeros, and so it is not the cylinder. -/
theorem mobius_section_zero (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (h : f 1 = -f 0) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, f x = 0 := by
  rcases le_total (f 0) 0 with h0 | h0
  · exact intermediate_value_Icc zero_le_one hf ⟨h0, by rw [h]; linarith⟩
  · exact intermediate_value_Icc' zero_le_one hf ⟨by rw [h]; linarith, h0⟩

/-- The same on the line: a continuous function with `f (x + 1) = -f x` has a zero. -/
theorem antiperiodic_zero (f : ℝ → ℝ) (hf : Continuous f) (h : ∀ x, f (x + 1) = -f x) :
    ∃ x, f x = 0 := by
  obtain ⟨x, -, hx⟩ := mobius_section_zero f hf.continuousOn (by simpa using h 0)
  exact ⟨x, hx⟩

/-- The cylinder has a section without zeros: the constant `1` is periodic. -/
theorem cylinder_section : ∀ x : ℝ, (fun _ : ℝ => (1:ℝ)) (x + 1) = (fun _ : ℝ => (1:ℝ)) x ∧
    (fun _ : ℝ => (1:ℝ)) x ≠ 0 := by
  intro x
  simp

/-! ## The Hopf map -/

open ComplexConjugate in
/-- The Hopf map `(z, w) ↦ (2 z w̄, |z|² - |w|²)` from `ℂ²` to `ℂ × ℝ`. -/
noncomputable def hopf (z w : ℂ) : ℂ × ℝ :=
  (2 * z * conj w, Complex.normSq z - Complex.normSq w)

/-- `|2 z w̄|² + (|z|² - |w|²)² = (|z|² + |w|²)²`: the Hopf map squares the radius. -/
theorem hopf_norm (z w : ℂ) :
    Complex.normSq (hopf z w).1 + (hopf z w).2 ^ 2 = (Complex.normSq z + Complex.normSq w) ^ 2 := by
  simp only [hopf, Complex.normSq_mul, Complex.normSq_conj]
  have h2 : Complex.normSq 2 = 4 := by norm_num [Complex.normSq_apply]
  rw [h2]; ring

/-- So it sends the unit sphere of `ℂ²` to the unit sphere of `ℂ × ℝ = ℝ³`. -/
theorem hopf_sphere (z w : ℂ) (h : Complex.normSq z + Complex.normSq w = 1) :
    Complex.normSq (hopf z w).1 + (hopf z w).2 ^ 2 = 1 := by
  rw [hopf_norm, h]; norm_num

/-- The Hopf map does not change when both coordinates are multiplied by the same number `u` of
modulus one: its fibres contain the circles `(u z, u w)`. -/
theorem hopf_invariant (u z w : ℂ) (hu : Complex.normSq u = 1) :
    hopf (u * z) (u * w) = hopf z w := by
  have h : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, hu]; simp
  refine Prod.ext ?_ ?_
  · simp only [hopf, map_mul]
    calc 2 * (u * z) * ((starRingEnd ℂ) u * (starRingEnd ℂ) w)
        = (u * (starRingEnd ℂ) u) * (2 * z * (starRingEnd ℂ) w) := by ring
      _ = 2 * z * (starRingEnd ℂ) w := by rw [h, one_mul]
  · simp only [hopf, Complex.normSq_mul, hu, one_mul]

/-- In particular for `u = e^{iθ}`: the circle group acts along the fibres. -/
theorem hopf_circle (θ : ℝ) (z w : ℂ) :
    hopf (Complex.exp (θ * Complex.I) * z) (Complex.exp (θ * Complex.I) * w) = hopf z w := by
  refine hopf_invariant _ z w ?_
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The two poles: the circle `w = 0` goes to the north pole, the circle `z = 0` to the south
pole. -/
theorem hopf_poles : hopf 1 0 = (0, 1) ∧ hopf 0 1 = (0, -1) := by
  constructor <;> simp [hopf]

/-- A first step of the converse: two points of the unit sphere with the same Hopf image have the
same `|z|` and the same `|w|`. -/
theorem hopf_fibre_moduli (z w z' w' : ℂ) (h : Complex.normSq z + Complex.normSq w = 1)
    (h' : Complex.normSq z' + Complex.normSq w' = 1) (e : hopf z w = hopf z' w') :
    Complex.normSq z = Complex.normSq z' ∧ Complex.normSq w = Complex.normSq w' := by
  have e2 : Complex.normSq z - Complex.normSq w = Complex.normSq z' - Complex.normSq w' :=
    congrArg Prod.snd e
  constructor <;> linarith

/-- A worked example: the point `(3/5, 4i/5)` of the unit sphere of `ℂ²` goes to
`(-24i/25, -7/25)`, and `(24/25)² + (7/25)² = 1`. -/
theorem hopf_example :
    hopf (3 / 5) (4 / 5 * Complex.I) = (-(24 / 25) * Complex.I, -(7 / 25)) ∧
    ((24:ℝ) / 25) ^ 2 + (7 / 25) ^ 2 = 1 := by
  refine ⟨Prod.ext ?_ ?_, by norm_num⟩
  · apply Complex.ext <;> simp [hopf, map_ofNat]
    norm_num
  · simp only [hopf, Complex.normSq_mul, Complex.normSq_I, Complex.normSq_div]
    norm_num [Complex.normSq_apply]

/-! ## The sphere: one change of frame, and the curvature as a matrix -/

/-- **A change of frame.** On the sphere the connection has, in the coordinate basis, the matrices
`A_θ = !![0, 0; 0, cos θ / sin θ]` and `A_φ = !![0, -sin θ cos θ; cos θ / sin θ, 0]`. In the
orthonormal frame, `g = diag(1, sin θ)`, the rule `A ↦ g A g⁻¹ - (dg) g⁻¹` gives `A_θ ↦ 0`: the
second term removes it. (`latitude_matrix` is the same rule for `A_φ`, where `∂_φ g = 0`.) -/
theorem sphere_gauge (θ : ℝ) (h0 : sin θ ≠ 0) :
    !![(1:ℝ), 0; 0, sin θ] * !![0, 0; 0, cos θ / sin θ] * !![1, 0; 0, 1 / sin θ]
      - !![0, 0; 0, cos θ] * !![1, 0; 0, 1 / sin θ] = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  field_simp
  ring

/-- **The curvature of the sphere as a matrix.** `F_{θφ} = ∂_θ A_φ - ∂_φ A_θ + [A_θ, A_φ]` with
`∂_θ A_φ = !![0, -(cos² θ - sin² θ); -1/sin² θ, 0]` and `∂_φ A_θ = 0` is `!![0, sin² θ; -1, 0]`:
the entries are `R^θ_{φθφ} = sin² θ` and `R^φ_{θθφ} = -1`. -/
theorem sphere_curvature_matrix (θ : ℝ) (h0 : sin θ ≠ 0) :
    !![0, -(cos θ ^ 2 - sin θ ^ 2); -(1 / sin θ ^ 2), 0]
      + (!![0, 0; 0, cos θ / sin θ] * !![0, -(sin θ * cos θ); cos θ / sin θ, 0]
        - !![0, -(sin θ * cos θ); cos θ / sin θ, 0] * !![0, 0; 0, cos θ / sin θ])
      = !![0, sin θ ^ 2; -1, 0] := by
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by linarith [sin_sq_add_cos_sq θ]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · field_simp
    ring
  · field_simp
    rw [hc]
    ring

/-- In the orthonormal frame the curvature is `sin θ` times the generator of rotations, that is
`K = 1` times the generator times the element of area `sin θ dθ dφ`. -/
theorem sphere_curvature_orthonormal (θ : ℝ) (h0 : sin θ ≠ 0) :
    !![(1:ℝ), 0; 0, sin θ] * !![0, sin θ ^ 2; -1, 0] * !![1, 0; 0, 1 / sin θ]
      = sin θ • !![(0:ℝ), 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

/-- The strip of the half-plane over the horocycle `y = 1`, between `x = 0` and `x = L` and below
`y = Y`, has the area `∫₁^Y L / y² dy = L (1 - 1/Y)`; this is the angle of the holonomy around
it, `L · 1 - L · (1/Y)`, the two horizontal sides with the rates `1` and `1/Y`. -/
theorem horocycle_strip (L Y : ℝ) (hY : 0 < Y) :
    ∫ y in (1:ℝ)..Y, L / y ^ 2 = L * 1 - L * (1 / Y) := by
  have hd : ∀ y ∈ Set.uIcc (1:ℝ) Y, HasDerivAt (fun y : ℝ => -L / y) (L / y ^ 2) y := by
    intro y hy
    have hy0 : y ≠ 0 := by
      rcases Set.mem_uIcc.mp hy with h | h <;> [exact (by linarith [h.1] : (0:ℝ) < y).ne';
        exact (by linarith [h.1] : (0:ℝ) < y).ne']
    have h := (hasDerivAt_inv hy0).const_mul (-L)
    have e : (fun y : ℝ => -L / y) = fun y => -L * y⁻¹ := by funext y; rw [div_eq_mul_inv]
    rw [e]
    convert h using 1
    field_simp
  have hc : ContinuousOn (fun y : ℝ => L / y ^ 2) (Set.uIcc 1 Y) := by
    apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
    intro y hy
    rcases Set.mem_uIcc.mp hy with h | h
    · exact pow_ne_zero 2 (by linarith [h.1] : (0:ℝ) < y).ne'
    · exact pow_ne_zero 2 (by linarith [h.1] : (0:ℝ) < y).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]
  field_simp
  ring

end Bundles
