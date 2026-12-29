/-
Manifolds and differential forms (lesson `manifolds_differential_forms`).

* Charts of the sphere: the two stereographic projections of the circle and of the sphere, their
  inverses (`circle_chart_inverse`, `sphere_chart_inverse`), the transition map as the inversion
  `t ↦ 1/t`, `u ↦ u/|u|²` (`circle_transition`, `sphere_transition`) and its smoothness away from
  the origin; Mathlib's sphere is a manifold (`sphere_is_manifold`).
* The tangent vector as a derivation: `leibniz`, `leibniz_example`; the change of chart to polar
  coordinates (`polar_jacobian_det`, `polar_chain_rule`).
* Forms in the plane by hand: `d_of_one_form`, `mixed_partials`, `d_squared_zero` (Mathlib's
  `extDeriv_extDeriv`), the angle form: closed (`angle_form_closed`), with integral `2π` over the
  circle (`angle_form_circle`), hence not exact (`angle_form_not_exact`).
* Green's formula on a rectangle: `green_rotation`, `green_xy` and the general statement `green`
  (from Mathlib's divergence theorem).
* Counting forms: `forms_dimension`, `exterior_power_dimension`, `forms_total`, the Euler
  characteristic as an alternating sum.
* Orientation: the Jacobians of the gluing maps of the cylinder and of the Möbius band.
-/
import Mathlib
import SpaceLean.Logarithm

namespace Manifolds

open intervalIntegral

/-! ## Charts of the circle and of the sphere -/

/-- The inverse of the stereographic chart from the north pole lands on the unit circle. -/
theorem circle_chart_on_circle (t : ℝ) :
    (2 * t / (t ^ 2 + 1)) ^ 2 + ((t ^ 2 - 1) / (t ^ 2 + 1)) ^ 2 = 1 := by
  have h : t ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The chart `t = x / (1 - y)` from the north pole is undone by `t ↦ (2t, t² - 1) / (t² + 1)`. -/
theorem circle_chart_inverse {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hy : y ≠ 1) :
    2 * (x / (1 - y)) / ((x / (1 - y)) ^ 2 + 1) = x ∧
      ((x / (1 - y)) ^ 2 - 1) / ((x / (1 - y)) ^ 2 + 1) = y := by
  have h1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have hx : x ^ 2 = (1 - y) * (1 + y) := by linear_combination h
  have h2 : (x / (1 - y)) ^ 2 + 1 = 2 / (1 - y) := by
    rw [div_pow, hx]; field_simp; ring
  have h3 : (x / (1 - y)) ^ 2 - 1 = 2 * y / (1 - y) := by
    rw [div_pow, hx]; field_simp; ring
  rw [h2, h3]
  constructor <;> field_simp

/-- The transition map of the circle: the chart from the south pole is `1/t`. -/
theorem circle_transition {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (hy : y ≠ 1) (hy' : y ≠ -1) :
    x / (1 + y) = (x / (1 - y))⁻¹ := by
  have h1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
  have h2 : 1 + y ≠ 0 := fun h0 => hy' (by linarith)
  have hx : x ≠ 0 := by
    rintro rfl
    have : (1 - y) * (1 + y) = 0 := by linear_combination -h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact h1 h0
    · exact h2 h0
  rw [inv_div]
  field_simp
  linear_combination h

/-- The transition map `t ↦ 1/t` is smooth away from the origin. -/
theorem circle_transition_smooth {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ ⊤ (fun s : ℝ => s⁻¹) t :=
  contDiffAt_inv ℝ ht

/-- The inverse of the stereographic chart of the sphere, `(u, v) ↦ (2u, 2v, u² + v² - 1) /
(u² + v² + 1)`, lands on the unit sphere. -/
theorem sphere_chart_on_sphere (u v : ℝ) :
    (2 * u / (u ^ 2 + v ^ 2 + 1)) ^ 2 + (2 * v / (u ^ 2 + v ^ 2 + 1)) ^ 2
      + ((u ^ 2 + v ^ 2 - 1) / (u ^ 2 + v ^ 2 + 1)) ^ 2 = 1 := by
  have h : u ^ 2 + v ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The chart `(u, v) = (x, y) / (1 - z)` from the north pole is undone by the formula above. -/
theorem sphere_chart_inverse {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hz : z ≠ 1) :
    2 * (x / (1 - z)) / ((x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 + 1) = x ∧
      2 * (y / (1 - z)) / ((x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 + 1) = y ∧
      ((x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 - 1) /
        ((x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 + 1) = z := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hx : x ^ 2 + y ^ 2 = (1 - z) * (1 + z) := by linear_combination h
  have h0 : (x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 = (1 + z) / (1 - z) := by
    rw [div_pow, div_pow, ← add_div, hx]; field_simp
  have h2 : (x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 + 1 = 2 / (1 - z) := by
    rw [h0]; field_simp; ring
  have h3 : (x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 - 1 = 2 * z / (1 - z) := by
    rw [h0]; field_simp; ring
  rw [h2, h3]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The transition map of the sphere is the inversion `u ↦ u / |u|²`: the chart from the south
pole, `(x, y) / (1 + z)`, is the chart from the north pole divided by the square of its length. -/
theorem sphere_transition {x y z : ℝ} (h : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hz : z ≠ 1) (hz' : z ≠ -1) :
    x / (1 + z) = x / (1 - z) / ((x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2) ∧
      y / (1 + z) = y / (1 - z) / ((x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2) := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h2 : 1 + z ≠ 0 := fun h0 => hz' (by linarith)
  have hx : x ^ 2 + y ^ 2 = (1 - z) * (1 + z) := by linear_combination h
  have h0 : (x / (1 - z)) ^ 2 + (y / (1 - z)) ^ 2 = (1 + z) / (1 - z) := by
    rw [div_pow, div_pow, ← add_div, hx]; field_simp
  rw [h0]
  constructor <;> field_simp

/-- The inversion is its own inverse. -/
theorem inversion_involution {u v : ℝ} (h : (u, v) ≠ (0, 0)) :
    u / (u ^ 2 + v ^ 2) / ((u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2) = u ∧
      v / (u ^ 2 + v ^ 2) / ((u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2) = v := by
  have hn : u ^ 2 + v ^ 2 ≠ 0 := by
    intro h0
    apply h
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    rw [hu, hv]
  have h0 : (u / (u ^ 2 + v ^ 2)) ^ 2 + (v / (u ^ 2 + v ^ 2)) ^ 2 = 1 / (u ^ 2 + v ^ 2) := by
    field_simp
  rw [h0]
  constructor <;> field_simp

/-- The inversion `u ↦ u / |u|²` is smooth away from the origin. -/
theorem inversion_smooth {p : ℝ × ℝ} (h : p ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun q : ℝ × ℝ => (q.1 / (q.1 ^ 2 + q.2 ^ 2), q.2 / (q.1 ^ 2 + q.2 ^ 2))) p := by
  have hn : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by
    intro h0
    apply h
    have hu : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    have hv : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    exact Prod.ext hu hv
  have hd : ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) p :=
    (contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)
  exact (contDiffAt_fst.div hd hn).prodMk (contDiffAt_snd.div hd hn)

/-- The worked point: `(u, v) = (1, 1)` is the image of `(2/3, 2/3, 1/3)`, which lies on the
sphere; seen from the south pole it has the coordinates `(1/2, 1/2)`. -/
theorem sphere_worked_point :
    ((2 / 3 : ℝ)) ^ 2 + (2 / 3) ^ 2 + (1 / 3) ^ 2 = 1 ∧
      (2 / 3 : ℝ) / (1 - 1 / 3) = 1 ∧ (2 / 3 : ℝ) / (1 + 1 / 3) = 1 / 2 ∧
      (1 : ℝ) / (1 ^ 2 + 1 ^ 2) = 1 / 2 := by
  norm_num

open scoped Manifold ContDiff in
/-- In Mathlib the unit sphere of the Euclidean space of dimension three is an analytic manifold
of dimension two; its charts are the stereographic projections. -/
theorem sphere_is_manifold :
    IsManifold (𝓡 2) ω (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  inferInstance

/-! ## The tangent vector as a derivation -/

/-- The rule of Leibniz: the derivative at `p` of a product, applied to a vector `v`. -/
theorem leibniz {f g : ℝ × ℝ → ℝ} {f' g' : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hf : HasFDerivAt f f' p) (hg : HasFDerivAt g g' p) (v : ℝ × ℝ) :
    HasFDerivAt (fun q => f q * g q) (f p • g' + g p • f') p ∧
      (f p • g' + g p • f') v = f p * g' v + g p * f' v :=
  ⟨hf.mul hg, by simp⟩

/-- The worked example: the derivative of `x y` at `(1, 2)` along `(3, 4)` is
`1 · 4 + 2 · 3 = 10`. -/
theorem leibniz_example :
    HasDerivAt (fun t : ℝ => (1 + 3 * t) * (2 + 4 * t)) 10 0 := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + 3 * t) 3 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 3).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => 2 + 4 * t) 4 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 4).const_add 2
  convert h1.mul h2 using 1
  norm_num

/-- The Jacobian of the polar chart `(r, θ) ↦ (r cos θ, r sin θ)` has determinant `r`. -/
theorem polar_jacobian_det (r θ : ℝ) :
    Matrix.det !![Real.cos θ, -r * Real.sin θ; Real.sin θ, r * Real.cos θ] = r := by
  rw [Matrix.det_fin_two_of]
  linear_combination r * Real.cos_sq_add_sin_sq θ

/-- The columns of that Jacobian are the derivatives of the chart. -/
theorem polar_jacobian_entries (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => s * Real.cos θ) (Real.cos θ) r ∧
      HasDerivAt (fun s : ℝ => s * Real.sin θ) (Real.sin θ) r ∧
      HasDerivAt (fun φ : ℝ => r * Real.cos φ) (-r * Real.sin θ) θ ∧
      HasDerivAt (fun φ : ℝ => r * Real.sin φ) (r * Real.cos θ) θ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
  · simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
  · simpa using (Real.hasDerivAt_cos θ).const_mul r
  · simpa using (Real.hasDerivAt_sin θ).const_mul r

/-- The chain rule in a concrete case: for `f = x² + y²` the derivative along `r` is
`f_x cos θ + f_y sin θ = 2r`. -/
theorem polar_chain_rule (r θ : ℝ) :
    HasDerivAt (fun s : ℝ => (s * Real.cos θ) ^ 2 + (s * Real.sin θ) ^ 2)
      (2 * (r * Real.cos θ) * Real.cos θ + 2 * (r * Real.sin θ) * Real.sin θ) r ∧
      2 * (r * Real.cos θ) * Real.cos θ + 2 * (r * Real.sin θ) * Real.sin θ = 2 * r := by
  constructor
  · have h1 := (hasDerivAt_pow 2 r).mul_const (Real.cos θ ^ 2 + Real.sin θ ^ 2)
    convert h1 using 1
    · funext s; ring
    · norm_num
      linear_combination 2 * r * Real.cos_sq_add_sin_sq θ
  · linear_combination 2 * r * Real.cos_sq_add_sin_sq θ

/-! ## Differential forms in the plane -/

/-- For `ω = x²y dx + x y³ dy` the two partial derivatives in `dω = (∂Q/∂x - ∂P/∂y) dx ∧ dy`
are `y³` and `x²`. -/
theorem d_of_one_form (x y : ℝ) :
    HasDerivAt (fun s : ℝ => s * y ^ 3) (y ^ 3) x ∧
      HasDerivAt (fun s : ℝ => x ^ 2 * s) (x ^ 2) y := by
  constructor
  · simpa using (hasDerivAt_id x).mul_const (y ^ 3)
  · simpa using (hasDerivAt_id y).const_mul (x ^ 2)

/-- `d (df) = 0` for `f = x³y²`: the partial derivatives `3x²y²` and `2x³y` have the same mixed
derivative `6x²y`. -/
theorem mixed_partials (x y : ℝ) :
    HasDerivAt (fun s : ℝ => s ^ 3 * y ^ 2) (3 * x ^ 2 * y ^ 2) x ∧
      HasDerivAt (fun s : ℝ => x ^ 3 * s ^ 2) (2 * x ^ 3 * y) y ∧
      HasDerivAt (fun s : ℝ => 3 * x ^ 2 * s ^ 2) (6 * x ^ 2 * y) y ∧
      HasDerivAt (fun s : ℝ => 2 * s ^ 3 * y) (6 * x ^ 2 * y) x := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert (hasDerivAt_pow 3 x).mul_const (y ^ 2) using 1
  · convert (hasDerivAt_pow 2 y).const_mul (x ^ 3) using 1; ring
  · convert (hasDerivAt_pow 2 y).const_mul (3 * x ^ 2) using 1; ring
  · convert ((hasDerivAt_pow 3 x).const_mul 2).mul_const y using 1; ring

open scoped ContDiff in
/-- The general fact, from Mathlib: the exterior derivative applied twice to a smooth form on
`ℝⁿ` is zero. -/
theorem d_squared_zero {n k : ℕ}
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (h : ContDiff ℝ ∞ η) : extDeriv (extDeriv η) = 0 :=
  extDeriv_extDeriv h
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)

/-- The angle form `(-y dx + x dy) / (x² + y²)` is closed away from the origin: `∂Q/∂x` and
`∂P/∂y` are both `(y² - x²) / (x² + y²)²`. -/
theorem angle_form_closed {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => s / (s ^ 2 + y ^ 2)) ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) x ∧
      HasDerivAt (fun s : ℝ => -s / (x ^ 2 + s ^ 2))
        ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y := by
  constructor
  · have hd : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    convert (hasDerivAt_id' x).div hd h using 1
    congr 1
    ring
  · have hd : HasDerivAt (fun s : ℝ => x ^ 2 + s ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    convert (hasDerivAt_neg' y).div hd h using 1
    congr 1
    ring

/-- The integral of the angle form over the unit circle `(cos θ, sin θ)` is `2π`. -/
theorem angle_form_circle :
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      (-Real.sin θ * (-Real.sin θ) + Real.cos θ * Real.cos θ)
        / (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 2 * Real.pi := by
  have h : ∀ θ : ℝ, (-Real.sin θ * (-Real.sin θ) + Real.cos θ * Real.cos θ)
      / (Real.cos θ ^ 2 + Real.sin θ ^ 2) = 1 := by
    intro θ
    rw [Real.cos_sq_add_sin_sq, div_one]
    linear_combination Real.cos_sq_add_sin_sq θ
  rw [integral_congr (fun θ _ => h θ)]
  simp

/-- The same count, from the integral of `dz / z` of lesson `logarithm_inverse_exponential`: one turn gives `2πi`. -/
theorem angle_form_from_winding :
    ∫ θ in (0 : ℝ)..2 * Real.pi * (1 : ℤ),
      ((1 : ℝ) * Complex.exp (θ * Complex.I) * Complex.I)
        / (0 + (1 : ℝ) * Complex.exp (θ * Complex.I) - 0) = (1 : ℤ) * (2 * Real.pi * Complex.I) :=
  Logarithm.winding_circle 0 one_ne_zero 1

/-- The angle form is not exact: no function on the punctured plane has it as its differential,
because the integral over the circle would then be zero. -/
theorem angle_form_not_exact :
    ¬ ∃ f : ℝ × ℝ → ℝ, ∀ p : ℝ × ℝ, p ≠ 0 →
      HasFDerivAt f ((-p.2 / (p.1 ^ 2 + p.2 ^ 2)) •
          ContinuousLinearMap.fst ℝ ℝ ℝ
        + (p.1 / (p.1 ^ 2 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  rintro ⟨f, hf⟩
  have hγ : ∀ θ : ℝ, HasDerivAt (fun φ : ℝ => (Real.cos φ, Real.sin φ))
      (-Real.sin θ, Real.cos θ) θ := fun θ =>
    (Real.hasDerivAt_cos θ).prodMk (Real.hasDerivAt_sin θ)
  have hne : ∀ θ : ℝ, ((Real.cos θ, Real.sin θ) : ℝ × ℝ) ≠ 0 := by
    intro θ h0
    have h1 : Real.cos θ = 0 := congrArg Prod.fst h0
    have h2 : Real.sin θ = 0 := congrArg Prod.snd h0
    have := Real.cos_sq_add_sin_sq θ
    rw [h1, h2] at this
    norm_num at this
  have hF : ∀ θ : ℝ, HasDerivAt (fun φ : ℝ => f (Real.cos φ, Real.sin φ)) 1 θ := by
    intro θ
    have h : HasDerivAt (fun φ : ℝ => f (Real.cos φ, Real.sin φ)) _ θ :=
      (hf _ (hne θ)).comp_hasDerivAt θ (hγ θ)
    convert h using 1
    simp [Real.cos_sq_add_sin_sq]
    linear_combination -Real.cos_sq_add_sin_sq θ
  have hint := integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun θ _ => hF θ) intervalIntegrable_const
  simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero, sub_self,
    integral_const, sub_zero, smul_eq_mul, mul_one] at hint
  linarith [Real.pi_pos]

/-! ## Green's formula on a rectangle -/

/-- Green's formula for `ω = -y dx + x dy` on `[0, a] × [0, b]`: the boundary, run anticlockwise
(bottom, right, top, left), gives twice the area, which is the integral of `dω = 2 dx ∧ dy`. -/
theorem green_rotation (a b : ℝ) :
    (∫ _x in (0 : ℝ)..a, -(0 : ℝ)) + (∫ _y in (0 : ℝ)..b, a) - (∫ _x in (0 : ℝ)..a, -b)
        - (∫ _y in (0 : ℝ)..b, (0 : ℝ))
      = ∫ _x in (0 : ℝ)..a, ∫ _y in (0 : ℝ)..b, (2 : ℝ) := by
  simp only [integral_const, smul_eq_mul, sub_zero]
  ring

/-- Green's formula for `ω = x y dy` on `[0, a] × [0, b]`: only the right side contributes, and
`dω = y dx ∧ dy`; both sides are `a b² / 2`. -/
theorem green_xy (a b : ℝ) :
    (∫ y in (0 : ℝ)..b, a * y) - (∫ y in (0 : ℝ)..b, 0 * y)
        = ∫ _x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, y ∧
      (∫ y in (0 : ℝ)..b, a * y) - (∫ y in (0 : ℝ)..b, 0 * y) = a * b ^ 2 / 2 := by
  have h1 : ∫ y in (0 : ℝ)..b, a * y = a * b ^ 2 / 2 := by
    rw [integral_const_mul, integral_id]; ring
  have h2 : ∫ _x in (0 : ℝ)..a, ∫ y in (0 : ℝ)..b, y = a * b ^ 2 / 2 := by
    simp only [integral_id, integral_const, smul_eq_mul]; ring
  simp [h1]

/-- Green's formula on a rectangle for `ω = P dx + Q dy` with differentiable coefficients, from
Mathlib's divergence theorem: the integral of `∂Q/∂x - ∂P/∂y` is the integral of `ω` along the
boundary (bottom, right, top, left). -/
theorem green (P Q : ℝ × ℝ → ℝ) (P' Q' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (a₁ a₂ b₁ b₂ : ℝ) (hP : ∀ p, HasFDerivAt P (P' p) p)
    (hQ : ∀ p, HasFDerivAt Q (Q' p) p)
    (hi : MeasureTheory.IntegrableOn (fun p => Q' p (1, 0) - P' p (0, 1))
      (Set.uIcc a₁ b₁ ×ˢ Set.uIcc a₂ b₂)) :
    ∫ x in a₁..b₁, ∫ y in a₂..b₂, Q' (x, y) (1, 0) - P' (x, y) (0, 1)
      = (∫ x in a₁..b₁, P (x, a₂)) + (∫ y in a₂..b₂, Q (b₁, y))
        - (∫ x in a₁..b₁, P (x, b₂)) - ∫ y in a₂..b₂, Q (a₁, y) := by
  have hcP : Continuous P := continuous_iff_continuousAt.mpr fun p => (hP p).continuousAt
  have hcQ : Continuous Q := continuous_iff_continuousAt.mpr fun p => (hQ p).continuousAt
  have h := MeasureTheory.integral2_divergence_prod_of_hasFDerivAt Q (fun p => -P p) Q'
    (fun p => -P' p) a₁ a₂ b₁ b₂ hcQ.continuousOn hcP.neg.continuousOn
    (fun p _ => hQ p) (fun p _ => (hP p).neg)
    (by simpa [sub_eq_add_neg] using hi)
  have h' : ∀ x y : ℝ, Q' (x, y) (1, 0) + (-P' (x, y)) (0, 1)
      = Q' (x, y) (1, 0) - P' (x, y) (0, 1) := fun x y => by simp [sub_eq_add_neg]
  simp only [h', integral_neg] at h
  rw [h]
  ring

/-! ## Counting forms -/

/-- The forms `dx_I` of degree `k` on `ℝⁿ` are as many as the subsets of `k` indices:
`n` choose `k`. -/
theorem forms_dimension (n k : ℕ) :
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card = n.choose k := by
  simp

/-- The same count as a dimension, from Mathlib: the exterior power of degree `k` of `ℝⁿ` has
dimension `n` choose `k`. -/
theorem exterior_power_dimension (n k : ℕ) :
    Module.finrank ℝ (⋀[ℝ]^k (Fin n → ℝ)) = n.choose k := by
  simp [exteriorPower.finrank_eq]

/-- In space-time there are six independent forms of degree two (the components of the field
`F`), and in space three. -/
theorem forms_examples : Nat.choose 4 2 = 6 ∧ Nat.choose 3 2 = 3 ∧ Nat.choose 3 3 = 1 := by
  decide

/-- All degrees together: `2ⁿ`. -/
theorem forms_total (n : ℕ) : ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n :=
  Nat.sum_range_choose n

/-- A form of degree `k` and its star of degree `n - k` have as many components. -/
theorem forms_duality {n k : ℕ} (h : k ≤ n) : n.choose (n - k) = n.choose k :=
  Nat.choose_symm h

/-- The Euler characteristic as the alternating sum of the Betti numbers: `1 - 0 + 1 = 2` for
the sphere, `1 - 2 + 1 = 0` for the torus, `1 - 2g + 1 = 2 - 2g` for the surface of genus `g`. -/
theorem euler_alternating (g : ℤ) :
    [(1 : ℤ), 0, 1].alternatingSum = 2 ∧ [(1 : ℤ), 2, 1].alternatingSum = 0 ∧
      [1, 2 * g, 1].alternatingSum = 2 - 2 * g := by
  refine ⟨by decide, by decide, ?_⟩
  simp [List.alternatingSum]
  ring

/-- The torus of dimension `n` has Betti numbers `n` choose `k`; their alternating sum is zero. -/
theorem euler_torus {n : ℕ} (h : n ≠ 0) :
    ∑ k ∈ Finset.range (n + 1), ((-1) ^ k * (n.choose k : ℤ)) = 0 :=
  Int.alternating_sum_range_choose_of_ne h

/-! ## Orientation -/

/-- The cylinder: the strip `[0, 1] × ℝ` glued by `(x, y) ↦ (x - 1, y)`; the Jacobian of the
gluing map has determinant `1`. -/
theorem cylinder_jacobian : Matrix.det !![(1 : ℝ), 0; 0, 1] = 1 := by
  simp [Matrix.det_fin_two_of]

/-- The Möbius band: the same strip glued by `(x, y) ↦ (x - 1, -y)`; the Jacobian has
determinant `-1`, so the two charts do not agree on an orientation. -/
theorem moebius_jacobian : Matrix.det !![(1 : ℝ), 0; 0, -1] = -1 := by
  simp [Matrix.det_fin_two_of]

/-- The entry `-1` is the derivative of the flip `y ↦ -y`. -/
theorem moebius_flip (y : ℝ) : HasDerivAt (fun s : ℝ => -s) (-1) y :=
  (hasDerivAt_id y).neg

/-- Going around the Möbius band twice restores the orientation: the square of its gluing
Jacobian is the identity, of determinant `1` (the cylinder covers the band twice). -/
theorem moebius_twice :
    !![(1 : ℝ), 0; 0, -1] * !![(1 : ℝ), 0; 0, -1] = 1 ∧
      Matrix.det (!![(1 : ℝ), 0; 0, -1] * !![(1 : ℝ), 0; 0, -1]) = 1 := by
  have h : !![(1 : ℝ), 0; 0, -1] * !![(1 : ℝ), 0; 0, -1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  exact ⟨h, by rw [h, Matrix.det_one]⟩

/-- The sign of the Jacobian is multiplicative, so orientations compose along charts. -/
theorem jacobian_sign_multiplicative (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.det (A * B) = Matrix.det A * Matrix.det B :=
  Matrix.det_mul A B

/-! ## The worked examples of lesson `manifolds_differential_forms` -/

/-- The point of the first figure: `(4/5, 3/5)` lies on the circle; from the north pole it has the
coordinate `2`, from the south pole `1/2`. -/
theorem circle_worked_point :
    ((4 / 5 : ℝ)) ^ 2 + (3 / 5) ^ 2 = 1 ∧ (4 / 5 : ℝ) / (1 - 3 / 5) = 2 ∧
      (4 / 5 : ℝ) / (1 + 3 / 5) = 1 / 2 := by
  norm_num

/-- The Jacobian of the inversion `(u, v) ↦ (u, v) / (u² + v²)` has a negative determinant: the
two stereographic charts of the sphere do not agree on an orientation. -/
theorem inversion_jacobian_det {u v : ℝ} (h : u ^ 2 + v ^ 2 ≠ 0) :
    Matrix.det !![(v ^ 2 - u ^ 2) / (u ^ 2 + v ^ 2) ^ 2, -2 * u * v / (u ^ 2 + v ^ 2) ^ 2;
      -2 * u * v / (u ^ 2 + v ^ 2) ^ 2, (u ^ 2 - v ^ 2) / (u ^ 2 + v ^ 2) ^ 2]
      = -1 / (u ^ 2 + v ^ 2) ^ 2 := by
  rw [Matrix.det_fin_two_of]
  field_simp
  ring

/-- The entries of that Jacobian are the partial derivatives of `u / (u² + v²)`. -/
theorem inversion_jacobian_entries {u v : ℝ} (h : u ^ 2 + v ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => s / (s ^ 2 + v ^ 2)) ((v ^ 2 - u ^ 2) / (u ^ 2 + v ^ 2) ^ 2) u ∧
      HasDerivAt (fun s : ℝ => u / (u ^ 2 + s ^ 2)) (-2 * u * v / (u ^ 2 + v ^ 2) ^ 2) v := by
  refine ⟨(angle_form_closed (x := u) (y := v) h).1, ?_⟩
  have hd : HasDerivAt (fun s : ℝ => u ^ 2 + s ^ 2) (2 * v) v := by
    simpa using (hasDerivAt_pow 2 v).const_add (u ^ 2)
  convert (hasDerivAt_const v u).div hd h using 1
  field_simp
  ring

/-- The wedge product of two forms of degree one in the plane is a determinant:
`(dx + 2 dy) ∧ (3 dx + 4 dy) = -2 dx ∧ dy`. -/
theorem wedge_example : Matrix.det !![(1 : ℝ), 2; 3, 4] = -2 := by
  rw [Matrix.det_fin_two_of]
  norm_num

/-- The pullback of the angle form by the polar chart is `dθ`: on a vector with the components
`a` along `r` and `b` along `θ` it gives `b`. -/
theorem angle_form_polar {r : ℝ} (hr : r ≠ 0) (θ a b : ℝ) :
    (-(r * Real.sin θ) * (Real.cos θ * a - r * Real.sin θ * b)
        + r * Real.cos θ * (Real.sin θ * a + r * Real.cos θ * b))
      / ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) = b := by
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [h, div_eq_iff (pow_ne_zero 2 hr)]
  linear_combination b * r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- The second figure: on `[0, 3] × [0, 2]` the form `-y dx + x dy` has the integral `12` along
the boundary (`0 + 6 + 6 + 0`), the integral of `dω = 2 dx ∧ dy`, and six unit cells give `2`
each. -/
theorem green_rotation_example :
    (∫ _x in (0 : ℝ)..3, -(0 : ℝ)) + (∫ _y in (0 : ℝ)..2, (3 : ℝ)) - (∫ _x in (0 : ℝ)..3, -(2 : ℝ))
        - (∫ _y in (0 : ℝ)..2, (0 : ℝ)) = 12 ∧
      ∫ _x in (0 : ℝ)..3, ∫ _y in (0 : ℝ)..2, (2 : ℝ) = 12 ∧
      (6 : ℝ) * ∫ _x in (0 : ℝ)..1, ∫ _y in (0 : ℝ)..1, (2 : ℝ) = 12 := by
  simp only [integral_const, smul_eq_mul, sub_zero]
  norm_num

/-- The commutator of the fields `X = x y ∂/∂x` and `Y = y ∂/∂y` (Blažić and Bokan, example
4.11): its component along `x` is `X(0) - Y(x y) = -x y`, that along `y` is `X(y) - Y(0) = 0`. -/
theorem bracket_example (x y : ℝ) :
    HasDerivAt (fun s : ℝ => x * s) x y ∧ x * y * 0 - y * x = -(x * y) ∧
      HasDerivAt (fun _ : ℝ => y) 0 x := by
  refine ⟨?_, by ring, hasDerivAt_const x y⟩
  simpa using (hasDerivAt_id y).const_mul x

end Manifolds
