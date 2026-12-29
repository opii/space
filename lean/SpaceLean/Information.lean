import Mathlib
import SpaceLean.ForceCurvature

/-!
# Information geometry (lessons `poincare_curves` and `information_geometry`)

The Fisher information of one coin flip, the curvature `-1/2` of the family of normal
distributions, and a distance in Poincaré's half-plane `ℍ`.
-/

/-- The Fisher information of one flip of a coin with probability `p` of heads: the average squared
score, `p · (1/p)² + (1 - p) · (-1/(1 - p))²`. -/
noncomputable def coinFisher (p : ℝ) : ℝ :=
  p * (1 / p) ^ 2 + (1 - p) * (-1 / (1 - p)) ^ 2

theorem coinFisher_eq (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    coinFisher p = 1 / (p * (1 - p)) := by
  have hp : p ≠ 0 := h0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  unfold coinFisher
  field_simp
  ring

/-- A fair coin carries Fisher information `4`. -/
example : coinFisher (1 / 2) = 4 := by
  rw [coinFisher_eq _ (by norm_num) (by norm_num)]
  norm_num

/-! ## The normal distributions form a hyperbolic plane of curvature `-1/2`

Lesson `information_geometry` computes the Fisher metric of the normal distributions `N(μ, σ²)`:
`ds² = (dμ² + 2 dσ²)/σ²`. With `μ = √2 u` it reads `F (du² + dσ²)` with `F = 2/σ²`, a conformal
metric of the half-plane `σ > 0`, and Liouville's formula `K = -(1/(2F)) Δ ln F`
(`ForceCurvature.gaussCurvConformal`) gives its curvature. Mathlib has no Fisher metric and no
curvature of a metric yet, so the metric is taken from the page and Liouville's formula is the
definition of the curvature. -/

/-- The conformal factor `F = 2/σ²` of the Fisher metric of the normal distributions, in the
coordinates `(u, σ)` with `μ = √2 u`. -/
noncomputable def gaussFisherFactor (σ : ℝ) : ℝ := 2 / σ ^ 2

/-- The first derivative of `F = 2/σ²` is `-4/σ³`. -/
theorem gaussFisherFactor_deriv {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt gaussFisherFactor (-4 / σ ^ 3) σ := by
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * σ) σ := by
    simpa using hasDerivAt_pow 2 σ
  have h := (hasDerivAt_const σ (2 : ℝ)).div h2 (pow_ne_zero 2 hσ)
  have e : ((0 : ℝ) * σ ^ 2 - 2 * (2 * σ)) / (σ ^ 2) ^ 2 = -4 / σ ^ 3 := by
    field_simp
    ring
  rw [e] at h
  exact h

/-- The second derivative of `F = 2/σ²` is `12/σ⁴`. -/
theorem gaussFisherFactor_deriv2 {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun s : ℝ => -4 / s ^ 3) (12 / σ ^ 4) σ := by
  have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * σ ^ 2) σ := by
    simpa using hasDerivAt_pow 3 σ
  have h := (hasDerivAt_const σ (-4 : ℝ)).div h3 (pow_ne_zero 3 hσ)
  have e : ((0 : ℝ) * σ ^ 3 - -4 * (3 * σ ^ 2)) / (σ ^ 3) ^ 2 = 12 / σ ^ 4 := by
    field_simp
    ring
  rw [e] at h
  exact h

/-- **The bell curves form a hyperbolic plane of curvature `-1/2`** (lesson `information_geometry`, §2): Liouville's
formula for `F = 2/σ²`, which does not depend on `u`. -/
theorem gaussFisher_curvature {σ : ℝ} (hσ : σ ≠ 0) :
    ForceCurvature.gaussCurvConformal (gaussFisherFactor σ) 0 (-4 / σ ^ 3) 0 (12 / σ ^ 4)
      = -1 / 2 := by
  unfold ForceCurvature.gaussCurvConformal gaussFisherFactor
  field_simp
  ring

/-- Poincaré's half-plane, `F = 1/y²`, has curvature `-1` by the same formula. -/
theorem halfPlane_curvature {y : ℝ} (hy : y ≠ 0) :
    ForceCurvature.gaussCurvConformal (1 / y ^ 2) 0 (-2 / y ^ 3) 0 (6 / y ^ 4) = -1 := by
  unfold ForceCurvature.gaussCurvConformal
  field_simp
  ring

/-- Multiplying a metric by a constant `c` divides its curvature by `c`: this is why twice the
metric of Poincaré's half-plane has curvature `-1/2`. -/
theorem gaussCurvConformal_smul (c F Fx Fy Fxx Fyy : ℝ) (hc : c ≠ 0) (hF : F ≠ 0) :
    ForceCurvature.gaussCurvConformal (c * F) (c * Fx) (c * Fy) (c * Fxx) (c * Fyy)
      = ForceCurvature.gaussCurvConformal F Fx Fy Fxx Fyy / c := by
  unfold ForceCurvature.gaussCurvConformal
  field_simp

/-- Mathlib's distance in the upper half-plane `ℍ` (curvature `-1`). -/
example (z w : UpperHalfPlane) :
    dist z w = 2 * Real.arsinh (dist (z : ℂ) w / (2 * Real.sqrt (z.im * w.im))) :=
  UpperHalfPlane.dist_eq z w
