import Mathlib

/-!
# Force fields as curvature (lesson `force_fields_curvature_relativity`)

At a fixed energy `E` the paths of a particle in a potential `V` are the geodesics of Jacobi's
metric `2m (E - V) |dx|²` (Maupertuis, Jacobi), the same kind of metric as Fermat's `n² |dx|²` for
light.
So a force field has a curvature, and its sign says whether neighbouring paths of the same energy
approach or separate. This file checks the formulas of lesson `force_fields_curvature_relativity`.

* **Jacobi–Maupertuis.** In the plane `K = ((E - V) ΔV + |∇V|²) / (2 (E - V)³)` for `2m = 1`. For
  Hooke's `V = k r²/2` it is `E k / (E - k r²/2)³`, for Kepler's `V = -α/r` it is
  `-E α / (2 (E r + α)³)`: positive for bound orbits, zero at the escape energy, negative for the
  fast fly-bys of one and the same attracting centre. A repelling centre and every turning curve are
  positively curved, so the sign of the curvature is not the sign of the force.
* **Squaring.** `z = w²` (Levi-Civita, Bohlin) pulls Kepler's metric back to Hooke's, and at `E = 0`
  to the flat metric `4 |dw|²`: lines become parabolas, Hooke's ellipses become Kepler's.
* **A fly-by turns by its curvature.** The fast Kepler plane has total curvature `-π`, and an orbit
  turns towards the centre by minus the total curvature of its far side, `2 arcsin (1/e)`: the same
  Gauss–Bonnet argument that Gibbons and Werner (2008) applied to light.
* **Gravity.** In a static, spherically symmetric slice of space the scalar curvature is
  `16π G ρ/c²`: a star of uniform density is a cap of a three-sphere, the vacuum outside has the
  curvatures `-κ, -κ, +2κ`, and on the equatorial slice the saddle outside carries minus the total
  curvature of the cap. The optical metric of Schwarzschild has
  `K = -(2m/r³)(1 - 3m/(2r)) < 0`, twice Newton's value far away, and its waist is the photon
  sphere.
* **Raychaudhuri.** `θ' ≤ -θ²/3` and `θ(0) < 0` force a caustic before `3/|θ(0)|`; with a Ricci term
  `q > 0`, matter that starts at rest focuses before `2√(3/q)`.
* **One minus sign.** On the sphere `⟨x, x⟩ = R²` geodesics from a point separate as `R sin (s/R)`,
  on the shell `⟨x, x⟩ = -R²` as `R sinh (s/R)`: the curvature is `ε/R²`, and `-1/c²` for the shell
  of velocities. A rotating disk has `K = -3a/(1 - a r²)²`, `a = Ω²/c²`.
* **Kaluza–Klein.** For `L = ½ Σ ηᵢ vᵢ² + ½ R² (θ' + A(x) · v)²` the momentum `p` of the circle is
  conserved and the equations of Euler and Lagrange are `ηᵢ aᵢ = p Σⱼ (∂ᵢAⱼ - ∂ⱼAᵢ) vⱼ`, the Lorentz
  force with the charge `p`. On the circle `p` is quantized, its radius is `2 ℓ_P/√α`, and time-like
  geodesics have `q/m < 4√(π G ε₀)`.

Mathlib has no geodesics and no curvature of a metric yet, so Jacobi's theorem itself and the
splitting of the five-dimensional scalar curvature into `R - ¼ k² F²` are not stated here.
-/

open Real

namespace ForceCurvature

/-! ## The curvature of a force field: Jacobi's metric -/

/-- Liouville's formula for the Gaussian curvature of a plane metric `F(x, y) (dx² + dy²)`:
`K = -(1/(2F)) (∂ₓ² + ∂ᵧ²) ln F`, written with the partial derivatives of `F`
(`(ln F)ₓₓ = (Fₓₓ F - Fₓ²)/F²`). Mathlib has no curvature of a metric yet, so this file takes the
formula as the definition; `SurfaceMetric.K_conformal` proves it from the Christoffel symbols. -/
noncomputable def gaussCurvConformal (F Fx Fy Fxx Fyy : ℝ) : ℝ :=
  -(1 / (2 * F)) * ((Fxx * F - Fx ^ 2) / F ^ 2 + (Fyy * F - Fy ^ 2) / F ^ 2)

/-- **Jacobi–Maupertuis.** For Jacobi's metric `(E - V) (dx² + dy²)` (units with `2m = 1`) the
curvature is `K = ((E - V) ΔV + |∇V|²) / (2 (E - V)³)`. -/
theorem jacobi_curvature (E V Vx Vy Vxx Vyy : ℝ) (h : E - V ≠ 0) :
    gaussCurvConformal (E - V) (-Vx) (-Vy) (-Vxx) (-Vyy)
      = ((E - V) * (Vxx + Vyy) + (Vx ^ 2 + Vy ^ 2)) / (2 * (E - V) ^ 3) := by
  unfold gaussCurvConformal
  field_simp
  ring

/-- With the mass: for `2m (E - V) (dx² + dy²)` the curvature is divided by `2m`. -/
theorem jacobi_curvature_mass (m E V Vx Vy Vxx Vyy : ℝ) (hm : m ≠ 0) (h : E - V ≠ 0) :
    gaussCurvConformal (2 * m * (E - V)) (2 * m * -Vx) (2 * m * -Vy) (2 * m * -Vxx) (2 * m * -Vyy)
      = ((E - V) * (Vxx + Vyy) + (Vx ^ 2 + Vy ^ 2)) / (4 * m * (E - V) ^ 3) := by
  unfold gaussCurvConformal
  field_simp
  ring

/-- **Every turning curve is positively curved.** Near a curve `E = V` with slope `g ≠ 0` of the
potential, `F = g s` at the distance `s`, and `K = 1/(2 g s³) = 2/(9ρ²) > 0`, where
`ρ² = (4/9) g s³` is the square of Jacobi's distance to the curve. The sign of the force does not
enter. -/
theorem turning_curve_curvature {g s : ℝ} (hg : 0 < g) (hs : 0 < s) :
    gaussCurvConformal (g * s) g 0 0 0 = 2 / (9 * (4 / 9 * g * s ^ 3)) ∧
      0 < gaussCurvConformal (g * s) g 0 0 0 := by
  have h : gaussCurvConformal (g * s) g 0 0 0 = 2 / (9 * (4 / 9 * g * s ^ 3)) := by
    unfold gaussCurvConformal
    field_simp
    ring
  exact ⟨h, by rw [h]; positivity⟩

/-! ### Central forces: the radial form -/

/-- The Gaussian curvature of the plane metric `F(r) (dx² + dy²)`, `r = √(x² + y²)`, written with
`F`, `F'` and `F''`: Liouville's formula `K = -(1/(2F)) Δ ln F` with the radial Laplacian
`Δ u = u'' + u'/r`. -/
noncomputable def gaussCurvRadial (F Fr Frr r : ℝ) : ℝ :=
  -((Frr * F - Fr ^ 2) + F * Fr / r) / (2 * F ^ 3)

/-- The first derivative of `ln F`. -/
theorem hasDerivAt_log_radial {F : ℝ → ℝ} {Fr r : ℝ} (hF : HasDerivAt F Fr r) (h0 : F r ≠ 0) :
    HasDerivAt (fun s => Real.log (F s)) (Fr / F r) r :=
  hF.log h0

/-- The second derivative of `ln F`. -/
theorem hasDerivAt_logDeriv_radial {F F' : ℝ → ℝ} {Frr r : ℝ} (hF : HasDerivAt F (F' r) r)
    (hF' : HasDerivAt F' Frr r) (h0 : F r ≠ 0) :
    HasDerivAt (fun s => F' s / F s) ((Frr * F r - F' r ^ 2) / F r ^ 2) r := by
  have h := hF'.div hF h0
  convert h using 1
  ring

/-- `gaussCurvRadial` is `-(1/(2F)) ((ln F)'' + (ln F)'/r)`. -/
theorem gaussCurvRadial_eq (F Fr Frr r : ℝ) (h0 : F ≠ 0) :
    gaussCurvRadial F Fr Frr r = -(1 / (2 * F)) * ((Frr * F - Fr ^ 2) / F ^ 2 + Fr / F / r) := by
  unfold gaussCurvRadial
  by_cases hr : r = 0
  · subst hr; field_simp
  · field_simp

/-- The radial Laplacian is the Laplacian of the plane, first partial derivative: for
`u(x, y) = g(√(x² + y²))`, `∂u/∂x = g'(r) x/r`. -/
theorem radial_partial {g : ℝ → ℝ} {g' x y : ℝ} (h0 : x ^ 2 + y ^ 2 ≠ 0)
    (hg : HasDerivAt g g' (√(x ^ 2 + y ^ 2))) :
    HasDerivAt (fun t => g (√(t ^ 2 + y ^ 2))) (g' * (x / √(x ^ 2 + y ^ 2))) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (y ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => √(t ^ 2 + y ^ 2)) (x / √(x ^ 2 + y ^ 2)) x := by
    have h := h1.sqrt h0
    convert h using 1
    ring
  exact hg.comp x h2

/-- Second partial derivative: `∂²u/∂x² = g''(r) x²/r² + g'(r) y²/r³`. -/
theorem radial_partial₂ {g' : ℝ → ℝ} {g'' x y : ℝ} (h0 : x ^ 2 + y ^ 2 ≠ 0)
    (hg' : HasDerivAt g' g'' (√(x ^ 2 + y ^ 2))) :
    HasDerivAt (fun t => g' (√(t ^ 2 + y ^ 2)) * (t / √(t ^ 2 + y ^ 2)))
      (g'' * (x / √(x ^ 2 + y ^ 2)) ^ 2 + g' (√(x ^ 2 + y ^ 2)) * (y ^ 2 / √(x ^ 2 + y ^ 2) ^ 3))
      x := by
  have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  have hs : √(x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_id x).pow 2).add_const (y ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => √(t ^ 2 + y ^ 2)) (x / √(x ^ 2 + y ^ 2)) x := by
    have h := h1.sqrt h0
    convert h using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ => t / √(t ^ 2 + y ^ 2)) (y ^ 2 / √(x ^ 2 + y ^ 2) ^ 3) x := by
    have h := (hasDerivAt_id' x).div h2 hs
    convert h using 1
    have hsq : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
    field_simp
    rw [hsq]; ring
  have h4 : HasDerivAt (fun t => g' (√(t ^ 2 + y ^ 2)) * (t / √(t ^ 2 + y ^ 2)))
      (g'' * (x / √(x ^ 2 + y ^ 2)) * (x / √(x ^ 2 + y ^ 2))
        + g' (√(x ^ 2 + y ^ 2)) * (y ^ 2 / √(x ^ 2 + y ^ 2) ^ 3)) x :=
    (hg'.comp x h2).mul h3
  convert h4 using 1
  ring

/-- The two second partial derivatives add up to the radial Laplacian `g'' + g'/r`. -/
theorem radial_laplacian (g' g'' x y : ℝ) (h0 : x ^ 2 + y ^ 2 ≠ 0) :
    (g'' * (x / √(x ^ 2 + y ^ 2)) ^ 2 + g' * (y ^ 2 / √(x ^ 2 + y ^ 2) ^ 3))
      + (g'' * (y / √(y ^ 2 + x ^ 2)) ^ 2 + g' * (x ^ 2 / √(y ^ 2 + x ^ 2) ^ 3))
      = g'' + g' / √(x ^ 2 + y ^ 2) := by
  have hpos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
  have hs : √(x ^ 2 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  rw [add_comm (y ^ 2) (x ^ 2)]
  have h3 : √(x ^ 2 + y ^ 2) ^ 3 = (x ^ 2 + y ^ 2) * √(x ^ 2 + y ^ 2) := by
    rw [pow_succ, hsq]
  rw [div_pow, div_pow, hsq, h3]
  field_simp
  ring

/-! ### Hooke: the oscillator and the hill -/

/-- Hooke's potential `V = k r²/2` at the energy `E` (units with `2m = 1`): `F = E - V`. -/
noncomputable def hookeF (E k r : ℝ) : ℝ := E - k * r ^ 2 / 2

theorem hookeF_hasDerivAt (E k r : ℝ) : HasDerivAt (hookeF E k) (-(k * r)) r := by
  unfold hookeF
  have h := ((hasDerivAt_id r).pow 2).const_mul (k / 2)
  have h2 := h.const_sub E
  convert h2 using 1
  · funext s; simp; ring
  · simp; ring

theorem hookeF'_hasDerivAt (k r : ℝ) : HasDerivAt (fun s : ℝ => -(k * s)) (-k) r := by
  have h := (hasDerivAt_id' r).const_mul (-k)
  simpa using h

/-- The curvature of Jacobi's metric of the oscillator. -/
noncomputable def oscK (E k r : ℝ) : ℝ := E * k / (E - k * r ^ 2 / 2) ^ 3

/-- **Hooke.** For `F = E - k r²/2` the curvature is `K = E k / (E - k r²/2)³`. -/
theorem gaussCurv_hooke (E k r : ℝ) (hr : r ≠ 0) :
    gaussCurvRadial (hookeF E k r) (-(k * r)) (-k) r = oscK E k r := by
  unfold gaussCurvRadial oscK hookeF
  field_simp
  ring

/-- The sign of the curvature is the sign of `E k`. -/
theorem oscK_pos_iff {E k r : ℝ} (hF : 0 < hookeF E k r) : 0 < oscK E k r ↔ 0 < E * k := by
  unfold hookeF at hF; unfold oscK
  exact div_pos_iff_of_pos_right (by positivity)

theorem oscK_neg_iff {E k r : ℝ} (hF : 0 < hookeF E k r) : oscK E k r < 0 ↔ E * k < 0 := by
  unfold hookeF at hF; unfold oscK
  have hd : 0 < (E - k * r ^ 2 / 2) ^ 3 := by positivity
  rw [div_neg_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd hd (not_lt.mpr h.le)
    · exact h
  · exact fun h => Or.inr ⟨h, hd⟩

/-- A trap (`k > 0`) curves Jacobi's metric positively ... -/
theorem oscK_pos {E k r : ℝ} (hE : 0 < E) (hk : 0 < k) (hF : 0 < hookeF E k r) :
    0 < oscK E k r := (oscK_pos_iff hF).mpr (mul_pos hE hk)

/-- ... no force, no curvature ... -/
theorem oscK_zero (E r : ℝ) : oscK E 0 r = 0 := by simp [oscK]

/-- ... and a hill that the particle crosses (`k < 0 < E`) curves it negatively. -/
theorem oscK_neg {E k r : ℝ} (hE : 0 < E) (hk : k < 0) (hF : 0 < hookeF E k r) :
    oscK E k r < 0 := (oscK_neg_iff hF).mpr (mul_neg_of_pos_of_neg hE hk)

/-- A hill that the particle does not cross (`k < 0`, `E < 0`) curves it positively: the sign of
the curvature is not the sign of the force. -/
theorem oscK_pos_of_hill_not_crossed {E k r : ℝ} (hE : E < 0) (hk : k < 0)
    (hF : 0 < hookeF E k r) : 0 < oscK E k r :=
  (oscK_pos_iff hF).mpr (mul_pos_of_neg_of_neg hE hk)

/-! ### Kepler: three signs in one field -/

/-- Kepler's potential `V = -α/r` at the energy `E`: `F = E + α/r`. -/
noncomputable def keplerF (E α r : ℝ) : ℝ := E + α / r

theorem keplerF_hasDerivAt (E α : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (keplerF E α) (-α / r ^ 2) r := by
  unfold keplerF
  have h := ((hasDerivAt_id r).inv hr).const_mul α
  have h2 := h.const_add E
  convert h2 using 1
  · funext s; simp [div_eq_mul_inv]
  · simp; ring

theorem keplerF'_hasDerivAt (α : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => -α / s ^ 2) (2 * α / r ^ 3) r := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have h := (h1.inv (pow_ne_zero 2 hr)).const_mul (-α)
  convert h using 1
  · funext s; simp [div_eq_mul_inv]
  · field_simp

/-- The curvature of Jacobi's metric of the Kepler problem. -/
noncomputable def keplerK (E α r : ℝ) : ℝ := -(E * α) / (2 * (E * r + α) ^ 3)

/-- **Kepler.** For `F = E + α/r` the curvature is `-E α / (2 r³ F³)` ... -/
theorem gaussCurv_kepler (E α r : ℝ) (hr : r ≠ 0) (hF : keplerF E α r ≠ 0) :
    gaussCurvRadial (keplerF E α r) (-α / r ^ 2) (2 * α / r ^ 3) r
      = -(E * α) / (2 * r ^ 3 * keplerF E α r ^ 3) := by
  unfold gaussCurvRadial
  unfold keplerF at hF ⊢
  have h : E * r + α ≠ 0 := by
    intro h; apply hF
    rw [show E + α / r = (E * r + α) / r by field_simp, h, zero_div]
  field_simp
  ring

/-- ... which is `-E α / (2 (E r + α)³)`. -/
theorem gaussCurv_kepler' (E α r : ℝ) (hr : r ≠ 0) (hF : keplerF E α r ≠ 0) :
    gaussCurvRadial (keplerF E α r) (-α / r ^ 2) (2 * α / r ^ 3) r = keplerK E α r := by
  rw [gaussCurv_kepler E α r hr hF]
  unfold keplerK
  unfold keplerF at hF ⊢
  have h : E * r + α ≠ 0 := by
    intro h; apply hF
    rw [show E + α / r = (E * r + α) / r by field_simp, h, zero_div]
  field_simp

theorem keplerF_pos_iff {E α r : ℝ} (hr : 0 < r) : 0 < keplerF E α r ↔ 0 < E * r + α := by
  unfold keplerF
  rw [show E + α / r = (E * r + α) / r by field_simp]
  exact div_pos_iff_of_pos_right hr

/-- **One field, three geometries.** For an attracting centre (`α > 0`) the sign of the curvature
is the opposite of the sign of the energy: bound orbits live on a positively curved surface, the
orbits of escape speed on a flat one, the fast fly-bys on a negatively curved one. -/
theorem kepler_trichotomy {E α r : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hF : 0 < keplerF E α r) :
    (E < 0 → 0 < keplerK E α r) ∧ (E = 0 → keplerK E α r = 0) ∧
    (0 < E → keplerK E α r < 0) := by
  have h : 0 < E * r + α := (keplerF_pos_iff hr).mp hF
  have hd : 0 < 2 * (E * r + α) ^ 3 := by positivity
  unfold keplerK
  refine ⟨fun hE => div_pos ?_ hd, fun hE => by simp [hE],
    fun hE => div_neg_of_neg_of_pos ?_ hd⟩
  · nlinarith
  · nlinarith

/-- A repelling centre (`α < 0`, Rutherford's scattering) curves Jacobi's metric positively. -/
theorem keplerK_pos_of_repulsive {E α r : ℝ} (hα : α < 0) (hr : 0 < r)
    (hF : 0 < keplerF E α r) : 0 < keplerK E α r := by
  have h : 0 < E * r + α := (keplerF_pos_iff hr).mp hF
  have hE : 0 < E := by
    by_contra hE
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hE) hr.le]
  unfold keplerK
  exact div_pos (by nlinarith) (by positivity)

/-- In space the planes through the centre are the orbital planes, with the curvature above. The
planes tangent to the spheres `r = const` have another sectional curvature,
`-(4 F F'/r + F'²)/(4F³)` for a metric `F(r) |dx|²` ... -/
noncomputable def tangentCurvRadial (F Fr r : ℝ) : ℝ := -(4 * F * Fr / r + Fr ^ 2) / (4 * F ^ 3)

/-- ... which for Kepler is `α (4 E r + 3 α) / (4 r (E r + α)³)`: positive for `E ≥ 0`. At the
escape energy the orbital planes are flat, the space is not. -/
theorem tangentCurv_kepler (E α r : ℝ) (hr : r ≠ 0) (hF : keplerF E α r ≠ 0) :
    tangentCurvRadial (keplerF E α r) (-α / r ^ 2) r
      = α * (4 * E * r + 3 * α) / (4 * r * (E * r + α) ^ 3) := by
  unfold tangentCurvRadial
  unfold keplerF at hF ⊢
  have h : E * r + α ≠ 0 := by
    intro h; apply hF
    rw [show E + α / r = (E * r + α) / r by field_simp, h, zero_div]
  field_simp
  ring

/-- Bohr: at the energy `E = -m α²/(2 ħ² n²)` of the `n`-th orbit the curvature of Jacobi's metric
`2m (E + α/r) |dx|²` at the centre, `-E α/(4 m α³)`, is `1/(8 n² ħ²)`. -/
theorem bohr_curvature {m α ħ n E : ℝ} (hm : m ≠ 0) (hα : α ≠ 0) (hħ : ħ ≠ 0) (hn : n ≠ 0)
    (hE : E = -(m * α ^ 2) / (2 * ħ ^ 2 * n ^ 2)) :
    -(E * α) / (4 * m * (E * 0 + α) ^ 3) = 1 / (8 * n ^ 2 * ħ ^ 2) := by
  rw [hE]
  field_simp
  ring

/-! ## Squaring: Kepler is Hooke on a double cover -/

/-- The squaring map `w ↦ w²` of Levi-Civita and Bohlin is conformal away from `0`. -/
theorem hasDerivAt_sq (w : ℂ) : HasDerivAt (fun w : ℂ => w ^ 2) (2 * w) w := by
  simpa using hasDerivAt_pow 2 w

/-- At the escape energy `E = 0` Jacobi's metric of Kepler, `|dz|²/|z|`, pulls back under `z = w²`
to the flat metric `4 |dw|²`: a tangent vector `v` at `w` goes to `2 w v` at `w²`. -/
theorem squaring_flat {w : ℂ} (hw : w ≠ 0) (v : ℂ) : ‖2 * w * v‖ ^ 2 / ‖w ^ 2‖ = 4 * ‖v‖ ^ 2 := by
  have h : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  simp only [norm_mul, norm_pow, Complex.norm_two]
  field_simp
  ring

/-- At any energy: the metric `(E + α/|z|) |dz|²` of Kepler pulls back to `4 (α + E |w|²) |dw|²`,
Jacobi's metric of Hooke's problem with the "energy" `α` and the spring constant `-2E`. -/
theorem squaring_pullback (E α : ℝ) {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    (E + α / ‖w ^ 2‖) * ‖2 * w * v‖ ^ 2
      = 4 * (α + E * ‖w‖ ^ 2) * ‖v‖ ^ 2 := by
  have h : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  simp only [norm_mul, norm_pow, Complex.norm_two]
  field_simp
  ring

/-- Hence Kepler's curvature is Hooke's: at `r = ρ²`, `K_Kepler(E, α) = ¼ K_Hooke(α, -2E)`. -/
theorem keplerK_eq_oscK (E α ρ : ℝ) : keplerK E α (ρ ^ 2) = oscK α (-2 * E) ρ / 4 := by
  unfold keplerK oscK
  have h : α - -2 * E * ρ ^ 2 / 2 = E * ρ ^ 2 + α := by ring
  rw [h]
  by_cases h0 : E * ρ ^ 2 + α = 0
  · simp [h0]
  · field_simp; ring

theorem sq_add_mul_I_re (x y : ℝ) : (((x : ℂ) + y * Complex.I) ^ 2).re = x ^ 2 - y ^ 2 := by
  simp [pow_two]

theorem sq_add_mul_I_im (x y : ℝ) : (((x : ℂ) + y * Complex.I) ^ 2).im = 2 * x * y := by
  simp [pow_two]; ring

/-- A straight line `Re w = a` goes to a parabola with its focus at the centre: the distance to the
focus equals the distance to the directrix `Re z = 2a²`. -/
theorem line_to_parabola (a t : ℝ) :
    ‖((a : ℂ) + t * Complex.I) ^ 2‖ = 2 * a ^ 2 - (((a : ℂ) + t * Complex.I) ^ 2).re := by
  have h1 : ‖(a : ℂ) + t * Complex.I‖ ^ 2 = a ^ 2 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  rw [norm_pow, h1, sq_add_mul_I_re]; ring

/-- Hooke's ellipse `w = a cos t + i b sin t`, centred at the origin, goes to Kepler's ellipse with
a focus at the origin, run through twice as fast: `|z| = A + c cos 2t`, `Re z = c + A cos 2t`,
`Im z = a b sin 2t`, with the semi-axes `A = (a² + b²)/2` and `ab` and the focal distance
`c = (a² - b²)/2`. -/
theorem hooke_to_kepler (a b t : ℝ) :
    ‖((a * cos t : ℝ) + (b * sin t : ℝ) * Complex.I : ℂ) ^ 2‖
        = (a ^ 2 + b ^ 2) / 2 + (a ^ 2 - b ^ 2) / 2 * cos (2 * t) ∧
      (((a * cos t : ℝ) + (b * sin t : ℝ) * Complex.I : ℂ) ^ 2).re
        = (a ^ 2 - b ^ 2) / 2 + (a ^ 2 + b ^ 2) / 2 * cos (2 * t) ∧
      (((a * cos t : ℝ) + (b * sin t : ℝ) * Complex.I : ℂ) ^ 2).im = a * b * sin (2 * t) := by
  have hcs := Real.sin_sq_add_cos_sq t
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I, Real.cos_two_mul]
    linear_combination (b ^ 2) * hcs
  · rw [sq_add_mul_I_re, Real.cos_two_mul]
    linear_combination (-(b ^ 2)) * hcs
  · rw [sq_add_mul_I_im, Real.sin_two_mul]
    ring

/-! ## The total curvature of a fly-by -/

/-- An improper integral: `∫_{r₀}^∞ A E/(E r + c)² dr = A/(E r₀ + c)`. -/
theorem integral_inv_sq_affine (A : ℝ) {E c r₀ : ℝ} (hE : 0 < E) (h0 : 0 < E * r₀ + c) :
    ∫ r in Set.Ioi r₀, A * (E / (E * r + c) ^ 2) = A / (E * r₀ + c) := by
  have hpos : ∀ r ∈ Set.Ici r₀, 0 < E * r + c := fun r hr => by
    have : E * r₀ ≤ E * r := mul_le_mul_of_nonneg_left hr hE.le
    linarith
  have hderiv : ∀ r ∈ Set.Ici r₀, HasDerivAt (fun s : ℝ => -(1 / (E * s + c)))
      (E / (E * r + c) ^ 2) r := by
    intro r hr
    have h1 : HasDerivAt (fun s : ℝ => E * s + c) E r := by
      simpa using ((hasDerivAt_id' r).const_mul E).add_const c
    have h2 := (h1.inv (hpos r hr).ne').neg
    convert h2 using 1
    · funext s; simp
    · field_simp
  have hnonneg : ∀ r ∈ Set.Ioi r₀, 0 ≤ E / (E * r + c) ^ 2 := fun r hr =>
    div_nonneg hE.le (sq_nonneg _)
  have hlim : Filter.Tendsto (fun s : ℝ => -(1 / (E * s + c))) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℝ => E * s + c) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ c (Filter.tendsto_id.const_mul_atTop hE)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
    simpa using h2.neg
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  rw [MeasureTheory.integral_const_mul, h, zero_sub, neg_neg, mul_one_div]

/-- Curvature times the element of area, per radian: `K · F r = -½ E α/(E r + α)²`. -/
theorem keplerK_density (E α r : ℝ) (hr : r ≠ 0) (h : E * r + α ≠ 0) :
    keplerK E α r * (keplerF E α r * r) = -(α / 2) * (E / (E * r + α) ^ 2) := by
  unfold keplerK keplerF
  field_simp

/-- **The fast Kepler plane has total curvature `-π`**, whatever `E > 0` and `α > 0` are. With the
cone point of angle `π` at the centre (curvature `+π`) the total is zero, as Gauss–Bonnet demands of
a plane that is flat at infinity. -/
theorem kepler_total_curvature {E α : ℝ} (hE : 0 < E) (hα : 0 < α) :
    ∫ r in Set.Ioi (0 : ℝ), 2 * π * (keplerK E α r * (keplerF E α r * r)) = -π := by
  have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ), 2 * π * (keplerK E α r * (keplerF E α r * r))
      = (-(π * α)) * (E / (E * r + α) ^ 2) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := hr
    rw [keplerK_density E α r hr0.ne' (by positivity)]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_inv_sq_affine _ hE (by simpa using hα), mul_zero, zero_add]
  field_simp

/-- The curvature beyond the radius `r₀`, per radian: `-(α/2)/(E r₀ + α)`. -/
theorem far_side_curvature {E α r₀ : ℝ} (hE : 0 < E) (hα : 0 < α) (hr₀ : 0 < r₀) :
    ∫ r in Set.Ioi r₀, keplerK E α r * (keplerF E α r * r) = -(α / 2) / (E * r₀ + α) := by
  have hcongr : ∀ r ∈ Set.Ioi r₀, keplerK E α r * (keplerF E α r * r)
      = (-(α / 2)) * (E / (E * r + α) ^ 2) := by
    intro r hr
    have hr0 : (0 : ℝ) < r := lt_trans hr₀ hr
    exact keplerK_density E α r hr0.ne' (by positivity)
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_inv_sq_affine _ hE (by positivity)]

/-- On the orbit `r₀ = p/(1 + e cos φ)`, with `E p = α (e² - 1)/2`, that density is
`(1 + e cos φ)/(1 + e² + 2 e cos φ)`. -/
theorem far_side_density {E α p e c : ℝ} (hα : α ≠ 0) (hp : E * p = α * (e ^ 2 - 1) / 2)
    (hc : 1 + e * c ≠ 0) (hD : 1 + e ^ 2 + 2 * e * c ≠ 0) :
    (α / 2) / (E * (p / (1 + e * c)) + α) = (1 + e * c) / (1 + e ^ 2 + 2 * e * c) := by
  have h : E * (p / (1 + e * c)) + α = α * (1 + e ^ 2 + 2 * e * c) / (2 * (1 + e * c)) := by
    field_simp
    linear_combination 2 * hp
  rw [h]
  field_simp

/-- The antiderivative of the density: for `1 < e` and `cos (x/2) ≠ 0`,
`d/dx [x/2 - arctan (c tan (x/2))] = (1 + e cos x)/(1 + e² + 2 e cos x)`, `c = (e - 1)/(e + 1)`. -/
theorem flyby_antiderivative {e x : ℝ} (he : 1 < e) (hx : cos (x / 2) ≠ 0) :
    HasDerivAt (fun y => y / 2 - arctan ((e - 1) / (e + 1) * tan (y / 2)))
      ((1 + e * cos x) / (1 + e ^ 2 + 2 * e * cos x)) x := by
  have hhalf : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
  have htan : HasDerivAt (fun y : ℝ => tan (y / 2)) (1 / cos (x / 2) ^ 2 * (1 / 2)) x :=
    HasDerivAt.comp (h₂ := tan) (h := fun y : ℝ => y / 2) x (Real.hasDerivAt_tan hx) hhalf
  have h := hhalf.sub ((htan.const_mul ((e - 1) / (e + 1))).arctan)
  convert h using 1
  set k := cos (x / 2) with hk
  set s := sin (x / 2) with hs
  have hsk : s ^ 2 = 1 - k ^ 2 := by
    have := Real.sin_sq_add_cos_sq (x / 2)
    rw [← hk, ← hs] at this
    linarith
  have hcosx : cos x = 2 * k ^ 2 - 1 := by
    have := Real.cos_two_mul (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    rw [this]
  have he1 : e + 1 ≠ 0 := by linarith
  have hT : ((e - 1) / (e + 1) * tan (x / 2)) ^ 2
      = (e - 1) ^ 2 * (1 - k ^ 2) / ((e + 1) ^ 2 * k ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, ← hs, ← hk, mul_pow, div_pow, div_pow, hsk]
    field_simp
  have hden : (0 : ℝ) < (e - 1) ^ 2 + 4 * e * k ^ 2 := by
    have h1 : 0 < (e - 1) ^ 2 := pow_pos (sub_pos.mpr he) 2
    have h2 : 0 ≤ 4 * e * k ^ 2 := by positivity
    linarith
  have hden' : (e + 1) ^ 2 * k ^ 2 + (e - 1) ^ 2 * (1 - k ^ 2) = (e - 1) ^ 2 + 4 * e * k ^ 2 := by
    ring
  rw [hT, hcosx]
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have h1 : 1 + (e - 1) ^ 2 * (1 - k ^ 2) / ((e + 1) ^ 2 * k ^ 2)
      = ((e - 1) ^ 2 + 4 * e * k ^ 2) / ((e + 1) ^ 2 * k ^ 2) := by
    field_simp
    ring
  have h2 : 1 + e ^ 2 + 2 * e * (2 * k ^ 2 - 1) = (e - 1) ^ 2 + 4 * e * k ^ 2 := by ring
  rw [h1, h2]
  field_simp
  ring

/-- **The fly-by theorem, angular part.** Over the angles of the orbit, `-φ∞ < x < φ∞` with
`cos φ∞ = -1/e`, the density integrates to `2 φ∞ - π`, which is the angle of deflection. -/
theorem flyby_angular {e φ : ℝ} (he : 1 < e) (h0 : 0 < φ) (hπ : φ < π) (hcos : cos φ = -1 / e) :
    ∫ x in (-φ)..φ, (1 + e * cos x) / (1 + e ^ 2 + 2 * e * cos x) = 2 * φ - π := by
  have hcpos : ∀ x ∈ Set.uIcc (-φ) φ, cos (x / 2) ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩).ne'
  have hcont : Continuous fun x : ℝ => (1 + e * cos x) / (1 + e ^ 2 + 2 * e * cos x) := by
    have hnum : Continuous fun x : ℝ => 1 + e * cos x := by fun_prop
    have hden : Continuous fun x : ℝ => 1 + e ^ 2 + 2 * e * cos x := by fun_prop
    refine hnum.div hden fun x => ?_
    have h1 : 0 < (e - 1) ^ 2 := pow_pos (sub_pos.mpr he) 2
    nlinarith [Real.neg_one_le_cos x]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => flyby_antiderivative he (hcpos x hx)) (hcont.intervalIntegrable _ _)]
  -- the value at the upper end: `c tan (φ/2) = cot (φ/2)`
  have hk : cos (φ / 2) ^ 2 = (e - 1) / (2 * e) := by
    rw [Real.cos_sq, show 2 * (φ / 2) = φ by ring, hcos]; field_simp; ring
  have hs : sin (φ / 2) ^ 2 = (e + 1) / (2 * e) := by
    have := Real.sin_sq_add_cos_sq (φ / 2)
    rw [hk] at this
    have he0 : e ≠ 0 := by linarith
    field_simp at this ⊢
    linarith
  have hcp : 0 < cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsp : 0 < sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hval : (e - 1) / (e + 1) * tan (φ / 2) = tan (π / 2 - φ / 2) := by
    rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    have he1 : e + 1 ≠ 0 := by linarith
    have he0 : e ≠ 0 := by linarith
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero he1 hcp.ne') hsp.ne']
    have h1 : sin (φ / 2) * sin (φ / 2) = (e + 1) / (2 * e) := by rw [← hs]; ring
    have h2 : cos (φ / 2) * cos (φ / 2) = (e - 1) / (2 * e) := by rw [← hk]; ring
    calc (e - 1) * sin (φ / 2) * sin (φ / 2) = (e - 1) * (sin (φ / 2) * sin (φ / 2)) := by ring
      _ = (e - 1) * ((e + 1) / (2 * e)) := by rw [h1]
      _ = (e + 1) * ((e - 1) / (2 * e)) := by ring
      _ = cos (φ / 2) * ((e + 1) * cos (φ / 2)) := by rw [← h2]; ring
  have hup : arctan ((e - 1) / (e + 1) * tan (φ / 2)) = π / 2 - φ / 2 := by
    rw [hval, Real.arctan_tan (by linarith) (by linarith)]
  have hlow : arctan ((e - 1) / (e + 1) * tan (-φ / 2)) = -(π / 2 - φ / 2) := by
    rw [show -φ / 2 = -(φ / 2) by ring, Real.tan_neg, mul_neg, Real.arctan_neg, hup]
  rw [hup, hlow]
  ring

/-- **The fly-by theorem.** With `φ∞ = arccos (-1/e)` the angle is `2 arcsin (1/e)`: the deflection
`Θ` of Kepler's (and Rutherford's) hyperbola, `sin (Θ/2) = 1/e`. So the orbit turns towards the
centre by minus the total curvature of its far side. -/
theorem flyby_deflection {e : ℝ} (he : 1 < e) :
    ∫ x in (-arccos (-1 / e))..(arccos (-1 / e)),
        (1 + e * cos x) / (1 + e ^ 2 + 2 * e * cos x)
      = 2 * arcsin (1 / e) := by
  have he0 : 0 < e := by linarith
  have h1 : 1 / e < 1 := by rw [div_lt_one he0]; exact he
  have h2 : (0 : ℝ) < 1 / e := by positivity
  have hneg : -1 / e = -(1 / e) := by ring
  rw [flyby_angular he (Real.arccos_pos.mpr (by rw [hneg]; linarith))
    (Real.arccos_lt_pi.mpr (by rw [hneg]; linarith))
    (Real.cos_arccos (by rw [hneg]; linarith) (by rw [hneg]; linarith))]
  rw [hneg, Real.arccos_neg, Real.arcsin_eq_pi_div_two_sub_arccos]
  ring

/-- The eccentricity and the impact parameter: with `e² = 1 + (2 E b/α)²` the angle of deflection
`2 arcsin (1/e)` is `2 arctan (α/(2 E b))`. -/
theorem deflection_impact {E α b : ℝ} (hE : 0 < E) (hα : 0 < α) (hb : 0 < b) :
    2 * arcsin (1 / √(1 + (2 * E * b / α) ^ 2)) = 2 * arctan (α / (2 * E * b)) := by
  rw [Real.arctan_eq_arcsin]
  congr 2
  have hy : 0 < α / (2 * E * b) := by positivity
  have h1 : 1 + (2 * E * b / α) ^ 2 = (1 + (α / (2 * E * b)) ^ 2) / (α / (2 * E * b)) ^ 2 := by
    field_simp
    ring
  rw [h1, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hy.le]
  have h2 : √(1 + (α / (2 * E * b)) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-! ## Gravity: where the curvature is positive, and where it is not -/

/-- A static, spherically symmetric slice of space, `dr²/h(r) + r² (dϑ² + sin²ϑ dφ²)`, with
`h = 1 - 2 G m(r)/(c² r)` and `m(r)` the mass inside the radius `r`. -/
noncomputable def sliceH (G c : ℝ) (m : ℝ → ℝ) (r : ℝ) : ℝ := 1 - 2 * G * m r / (c ^ 2 * r)

theorem sliceH_hasDerivAt (G : ℝ) {c : ℝ} {m : ℝ → ℝ} {m' r : ℝ} (hm : HasDerivAt m m' r)
    (hr : r ≠ 0) (hc : c ≠ 0) :
    HasDerivAt (sliceH G c m) (-(2 * G / c ^ 2) * (m' / r - m r / r ^ 2)) r := by
  unfold sliceH
  have h1 : HasDerivAt (fun s : ℝ => c ^ 2 * s) (c ^ 2) r := by
    simpa using (hasDerivAt_id' r).const_mul (c ^ 2)
  have h2 := ((hm.const_mul (2 * G)).div h1 (mul_ne_zero (pow_ne_zero 2 hc) hr)).const_sub 1
  convert h2 using 1
  field_simp

/-- The curvature of a plane through the radius. In the slice the circle `r` has the length
`2π r` and lies at the distance `∫ dr/√h` from the centre, so `K = -(√h (√h)')/r = -h'/(2r)`. -/
noncomputable def radialCurv (h' r : ℝ) : ℝ := -h' / (2 * r)

theorem radialCurv_spec {h : ℝ → ℝ} {h' r : ℝ} (hh : HasDerivAt h h' r) (hpos : 0 < h r) :
    HasDerivAt (fun s => √(h s)) (h' / (2 * √(h r))) r ∧
      -(√(h r) * (h' / (2 * √(h r)))) / r = radialCurv h' r := by
  refine ⟨hh.sqrt hpos.ne', ?_⟩
  have hs : √(h r) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  unfold radialCurv
  by_cases hr : r = 0
  · simp [hr]
  · field_simp

/-- The curvature of the plane tangent to the sphere `r`: by Gauss's equation `1/r² - h/r²`. -/
noncomputable def transverseCurv (h r : ℝ) : ℝ := (1 - h) / r ^ 2

/-- **The constraint.** If the mass grows as `m' = 4π r² ρ`, the scalar curvature of the slice,
`2 (2 K_rad + K_tan)`, is `16π G ρ/c²`: positive exactly where there is matter. -/
theorem slice_scalar_curvature (G : ℝ) {c ρ : ℝ} {m : ℝ → ℝ} {m' r : ℝ}
    (hr : r ≠ 0) (hc : c ≠ 0) (hm' : m' = 4 * π * r ^ 2 * ρ) :
    2 * (2 * radialCurv (-(2 * G / c ^ 2) * (m' / r - m r / r ^ 2)) r
        + transverseCurv (sliceH G c m r) r) = 16 * π * G * ρ / c ^ 2 := by
  unfold radialCurv transverseCurv sliceH
  rw [hm']
  field_simp
  ring

/-- Outside the star (`m = M`): the two radial planes have `-κ`, the transverse plane `+2κ`, with
`κ = G M/(c² r³)`. The scalar curvature vanishes; the sectional curvatures do not. -/
theorem slice_vacuum (G M : ℝ) {c r : ℝ} (hr : r ≠ 0) (hc : c ≠ 0) :
    radialCurv (-(2 * G / c ^ 2) * (0 / r - M / r ^ 2)) r = -(G * M / (c ^ 2 * r ^ 3)) ∧
      transverseCurv (sliceH G c (fun _ => M) r) r = 2 * (G * M / (c ^ 2 * r ^ 3)) := by
  unfold radialCurv transverseCurv sliceH
  constructor <;> field_simp <;> ring

/-- Inside a star of uniform density (`m = M r³/R³`): all three planes have the same curvature
`2 G M/(c² R³)`. The slice is a cap of a three-sphere of radius `R̂ = √(R³ c²/(2 G M))`. -/
theorem slice_uniform (G M R : ℝ) {c r : ℝ} (hr : r ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) :
    radialCurv (-(2 * G / c ^ 2) * (3 * M * r ^ 2 / R ^ 3 / r - M * r ^ 3 / R ^ 3 / r ^ 2)) r
        = 2 * G * M / (c ^ 2 * R ^ 3) ∧
      transverseCurv (sliceH G c (fun s => M * s ^ 3 / R ^ 3) r) r
        = 2 * G * M / (c ^ 2 * R ^ 3) := by
  unfold radialCurv transverseCurv sliceH
  constructor <;> field_simp <;> ring

theorem uniform_mass_hasDerivAt (M R r : ℝ) :
    HasDerivAt (fun s : ℝ => M * s ^ 3 / R ^ 3) (3 * M * r ^ 2 / R ^ 3) r := by
  have h := ((hasDerivAt_pow 3 r).const_mul M).div_const (R ^ 3)
  convert h using 1
  simp; ring

/-- The funnel and the cap fit: Flamm's paraboloid `z = 2√(r_s (r - r_s))` and the sphere of
radius `R̂ = √(R³/r_s)` have the same slope at the surface `r = R` of the star. -/
theorem flamm_slope_matches {rs R : ℝ} (hrs : 0 < rs) (hR : rs < R) :
    R / √(R ^ 3 / rs - R ^ 2) = √(rs / (R - rs)) := by
  have hR0 : 0 < R := lt_trans hrs hR
  have hd : 0 < R - rs := sub_pos.mpr hR
  have h1 : R ^ 3 / rs - R ^ 2 = R ^ 2 * ((R - rs) / rs) := by field_simp
  rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hR0.le, Real.sqrt_div' _ hrs.le,
    Real.sqrt_div' _ hd.le]
  have h2 : √(R - rs) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have h3 : √rs ≠ 0 := (Real.sqrt_pos.mpr hrs).ne'
  field_simp

theorem flamm_hasDerivAt {rs r : ℝ} (hrs : 0 < rs) (hr : rs < r) :
    HasDerivAt (fun s : ℝ => 2 * √(rs * (s - rs))) (√(rs / (r - rs))) r := by
  have hd : 0 < r - rs := sub_pos.mpr hr
  have h1 : HasDerivAt (fun s : ℝ => rs * (s - rs)) rs r := by
    simpa using ((hasDerivAt_id' r).sub_const rs).const_mul rs
  have h2 := (h1.sqrt (mul_pos hrs hd).ne').const_mul 2
  convert h2 using 1
  rw [Real.sqrt_div' _ hd.le, Real.sqrt_mul hrs.le]
  have h3 : √(r - rs) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have h4 : √rs ≠ 0 := (Real.sqrt_pos.mpr hrs).ne'
  field_simp
  rw [Real.sq_sqrt hrs.le]

/-! ### The optical metric of Gibbons and Werner -/

/-- Schwarzschild's `h = 1 - 2m/r` (here `m = G M/c²` is a length). -/
noncomputable def schwH (m r : ℝ) : ℝ := 1 - 2 * m / r

/-- The optical metric of the equatorial plane is `dρ² + f² dφ²` with `dρ = dr/h` and
`f = r/√h`: light rays are its geodesics (Fermat). -/
noncomputable def optF (m r : ℝ) : ℝ := r / √(schwH m r)

theorem schwH_hasDerivAt (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (schwH m) (2 * m / r ^ 2) r := by
  unfold schwH
  have h := (((hasDerivAt_id' r).inv hr).const_mul (2 * m)).const_sub 1
  convert h using 1
  · funext s; simp [div_eq_mul_inv]
  · field_simp

/-- **The saddle repays the cap.** On the equatorial slice the circle `r` has the geodesic curvature
`√h / r`, so by Gauss–Bonnet the disc inside it has the total curvature `2π (1 - √h)`. Outside the
star `d(√h)/dr = -K · (r/√h)` with `K = -m/r³`: beyond the radius `R` Flamm's paraboloid carries the
total curvature `-2π (1 - √(1 - 2m/R))`. -/
theorem slice_turning (m : ℝ) {r : ℝ} (hr : r ≠ 0) (hh : 0 < schwH m r) :
    HasDerivAt (fun s => √(schwH m s)) (-(-(m / r ^ 3)) * (r / √(schwH m r))) r := by
  have hq : √(schwH m r) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have h := (schwH_hasDerivAt m hr).sqrt hh.ne'
  convert h using 1
  field_simp

/-- ... and that is minus the total curvature `2π (1 - √(1 - R²/R̂²))` of the cap of the sphere of
radius `R̂ = √(R³/r_s)` inside the star: the two values of `√h` agree at `r = R`. -/
theorem cap_turning {rs R : ℝ} (hrs : rs ≠ 0) (hR : R ≠ 0) :
    √(1 - R ^ 2 / (R ^ 3 / rs)) = √(1 - rs / R) := by
  congr 2
  field_simp

theorem optF_hasDerivAt (m : ℝ) {r : ℝ} (hr : r ≠ 0) (hh : 0 < schwH m r) :
    HasDerivAt (optF m) ((1 - 3 * m / r) / (schwH m r * √(schwH m r))) r := by
  have hq : √(schwH m r) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have h2 := (schwH_hasDerivAt m hr).sqrt hh.ne'
  have h3 : HasDerivAt (optF m)
      ((1 * √(schwH m r) - r * (2 * m / r ^ 2 / (2 * √(schwH m r)))) / √(schwH m r) ^ 2) r :=
    (hasDerivAt_id' r).div h2 hq
  convert h3 using 1
  have hsq : √(schwH m r) ^ 2 = schwH m r := Real.sq_sqrt hh.le
  have hval : schwH m r = 1 - 2 * m / r := rfl
  rw [hsq]
  field_simp
  rw [hsq, hval]
  field_simp
  ring

/-- `df/dρ = h f'`. It vanishes at `r = 3m`: the photon sphere is the waist of the optical
geometry, a closed geodesic of length `2π · 3√3 m`. -/
noncomputable def optFρ (m r : ℝ) : ℝ := (1 - 3 * m / r) / √(schwH m r)

theorem optFρ_eq (m r : ℝ) (hh : 0 < schwH m r) :
    optFρ m r = schwH m r * ((1 - 3 * m / r) / (schwH m r * √(schwH m r))) := by
  unfold optFρ
  have hq : √(schwH m r) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  field_simp

theorem optFρ_hasDerivAt (m : ℝ) {r : ℝ} (hr : r ≠ 0) (hh : 0 < schwH m r) :
    HasDerivAt (optFρ m) (m / r ^ 2 * (2 - 3 * m / r) / (schwH m r * √(schwH m r))) r := by
  have hq : √(schwH m r) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have h1 : HasDerivAt (fun s : ℝ => 1 - 3 * m / s) (3 * m / r ^ 2) r := by
    have h := (((hasDerivAt_id' r).inv hr).const_mul (3 * m)).const_sub 1
    convert h using 1
    · funext s; simp [div_eq_mul_inv]
    · field_simp
  have h2 := (schwH_hasDerivAt m hr).sqrt hh.ne'
  have h3 : HasDerivAt (optFρ m)
      ((3 * m / r ^ 2 * √(schwH m r) - (1 - 3 * m / r) * (2 * m / r ^ 2 / (2 * √(schwH m r))))
        / √(schwH m r) ^ 2) r := h1.div h2 hq
  convert h3 using 1
  have hsq : √(schwH m r) ^ 2 = schwH m r := Real.sq_sqrt hh.le
  have hval : schwH m r = 1 - 2 * m / r := rfl
  rw [hsq]
  field_simp
  rw [hsq, hval]
  field_simp
  ring

/-- The Gaussian curvature of the optical plane. -/
noncomputable def optK (m r : ℝ) : ℝ :=
  -(2 * m / r ^ 3) * (1 - 3 * m / (2 * r))

/-- **Gibbons–Werner.** `K = -(d²f/dρ²)/f = -(2m/r³)(1 - 3m/(2r))`. -/
theorem optical_curvature (m : ℝ) {r : ℝ} (hr : r ≠ 0) (hh : 0 < schwH m r) :
    -(schwH m r * (m / r ^ 2 * (2 - 3 * m / r) / (schwH m r * √(schwH m r)))) / optF m r
      = optK m r := by
  have hq : √(schwH m r) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  unfold optF optK
  field_simp

/-- It is negative everywhere outside the horizon: an attracting mass, a saddle-like plane. -/
theorem optK_neg {m r : ℝ} (hm : 0 < m) (hr : 2 * m < r) : optK m r < 0 := by
  have hr0 : 0 < r := by linarith
  have h1 : 0 < 1 - 3 * m / (2 * r) := by
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  unfold optK
  have h2 : 0 < 2 * m / r ^ 3 := by positivity
  nlinarith

/-- The waist: `df/dρ = 0` at `r = 3m`, where `f = 3√3 m`, the critical impact parameter. -/
theorem photon_sphere {m : ℝ} (hm : 0 < m) : optFρ m (3 * m) = 0 ∧ optF m (3 * m) = 3 * √3 * m := by
  have h1 : schwH m (3 * m) = 1 / 3 := by unfold schwH; field_simp; norm_num
  constructor
  · unfold optFρ
    have : 1 - 3 * m / (3 * m) = 0 := by field_simp; ring
    rw [this, zero_div]
  · unfold optF
    rw [h1, one_div, Real.sqrt_inv, div_inv_eq_mul]
    ring

/-- Newton's corpuscles of light move in the Kepler metric with `E = 1`, `α = 2m`; Einstein's light
feels twice that curvature far away: `K_opt = 2 (1 - 3m/(2r)) (1 + 2m/r)³ K_Newton`. -/
theorem optical_eq_twice_newton (m : ℝ) {r : ℝ} (hr : r ≠ 0) (h : r + 2 * m ≠ 0) :
    optK m r = 2 * (1 - 3 * m / (2 * r)) * (1 + 2 * m / r) ^ 3 * keplerK 1 (2 * m) r := by
  unfold optK keplerK
  have h' : 1 * r + 2 * m ≠ 0 := by simpa using h
  field_simp

/-- The lens, to first order: beyond the straight ray `r = b/sin φ` the curvature `-2m/r³` gives,
per radian, `∫ (2m/r³) r dr = 2m sin φ/b` ... -/
theorem lens_radial (m : ℝ) {a : ℝ} (ha : 0 < a) : ∫ r in Set.Ioi a, 2 * m / r ^ 2 = 2 * m / a := by
  have h := integral_inv_sq_affine (2 * m) (E := 1) (c := 0) (r₀ := a) one_pos (by simpa using ha)
  simpa [div_eq_mul_inv] using h

/-- ... and over the angles `0 < φ < π` Einstein's deflection `4m/b = 4 G M/(c² b)`. -/
theorem lens_angular (m b : ℝ) : ∫ φ in (0 : ℝ)..π, 2 * m * sin φ / b = 4 * m / b := by
  have h : ∀ φ : ℝ, 2 * m * sin φ / b = 2 * m / b * sin φ := fun φ => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_sin]
  simp
  ring

/-! ### Raychaudhuri: focusing -/

/-- Einstein's equation for a perfect fluid, along its flow `u`:
`Ric(u, u) = (8π G/c⁴) (T(u, u) + T/2)` with `T(u, u) = ρ c²` and the trace `T = -ρ c² + 3p`
is `(4π G/c⁴) (ρ c² + 3p)`. -/
theorem ricci_timelike (G c ρ p : ℝ) :
    8 * π * G / c ^ 4 * (ρ * c ^ 2 + 1 / 2 * (-(ρ * c ^ 2) + 3 * p))
      = 4 * π * G / c ^ 4 * (ρ * c ^ 2 + 3 * p) := by
  ring

/-- Ordinary matter focuses (`ρ > 0`, `p ≥ 0`) ... -/
theorem strong_energy_matter {c ρ p : ℝ} (hc : c ≠ 0) (hρ : 0 < ρ) (hp : 0 ≤ p) :
    0 < ρ * c ^ 2 + 3 * p := by
  have : 0 < ρ * c ^ 2 := by positivity
  linarith

/-- ... and a cosmological constant (`p = -ρ c²`) defocuses. -/
theorem strong_energy_lambda {c ρ : ℝ} (hc : c ≠ 0) (hρ : 0 < ρ) :
    ρ * c ^ 2 + 3 * -(ρ * c ^ 2) < 0 := by
  have : 0 < ρ * c ^ 2 := by positivity
  linarith

/-- Raychaudhuri's equation for the Hubble flow is Friedmann's acceleration equation: the expansion
`θ = 3 a'/a` of a universe with the scale factor `a` satisfies `θ' + θ²/3 = 3 a''/a`. -/
theorem hubble_expansion {a a' : ℝ → ℝ} {a'' t : ℝ} (ha : HasDerivAt a (a' t) t)
    (ha' : HasDerivAt a' a'' t) (h0 : a t ≠ 0) :
    HasDerivAt (fun s => 3 * (a' s / a s)) (3 * (a'' / a t) - (3 * (a' t / a t)) ^ 2 / 3) t := by
  have h := (ha'.div ha h0).const_mul 3
  convert h using 1
  field_simp

/-- **The reciprocal bound.** If the expansion `θ` of a family of free-falling particles starts
negative and obeys `θ' ≤ -θ²/3` (Raychaudhuri's equation with a non-negative Ricci term), then
`θ` stays negative and `1/θ(t) - 1/θ(0) ≥ t/3`. -/
theorem raychaudhuri_reciprocal {θ θ' : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt θ (θ' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 T, θ' t ≤ -(θ t) ^ 2 / 3) (h0 : θ 0 < 0) :
    ∀ t ∈ Set.Icc 0 T, θ t < 0 ∧ t / 3 ≤ 1 / θ t - 1 / θ 0 := by
  intro t ht
  have hT : (0 : ℝ) ≤ T := le_trans ht.1 ht.2
  have h0mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hint : interior (Set.Icc (0 : ℝ) T) ⊆ Set.Icc 0 T := interior_subset
  -- θ is non-increasing, so it stays negative
  have hanti : AntitoneOn θ (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (hint hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hd s (hint hs)).deriv]
    have := hineq s (hint hs)
    nlinarith [sq_nonneg (θ s)]
  have hneg : ∀ s ∈ Set.Icc 0 T, θ s < 0 := fun s hs =>
    lt_of_le_of_lt (hanti h0mem hs hs.1) h0
  -- g = 1/θ - t/3 is non-decreasing
  have hg : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun u => 1 / θ u - u / 3)
      (-(θ' s) / θ s ^ 2 - 1 / 3) s := by
    intro s hs
    have h1 := ((hd s hs).inv (hneg s hs).ne).sub ((hasDerivAt_id' s).div_const 3)
    convert h1 using 1
    funext u; simp
  have hmono : MonotoneOn (fun u => 1 / θ u - u / 3) (Set.Icc 0 T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (hint hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hg s (hint hs)).deriv]
    have h1 := hineq s (hint hs)
    have hne : θ s ≠ 0 := (hneg s (hint hs)).ne
    have h2 : 0 < θ s ^ 2 := by positivity
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) h2]
    linarith
  refine ⟨hneg t ht, ?_⟩
  have := hmono h0mem ht ht.1
  simp only [zero_div, sub_zero] at this
  linarith

/-- **Focusing in finite time.** Such a `θ` cannot exist on `[0, T]` unless `T < 3/|θ(0)|`: the
particles meet (a caustic) before the proper time `-3/θ(0)`. -/
theorem raychaudhuri_focusing {θ θ' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt θ (θ' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 T, θ' t ≤ -(θ t) ^ 2 / 3) (h0 : θ 0 < 0) :
    T < -3 / θ 0 := by
  obtain ⟨hneg, hT'⟩ := raychaudhuri_reciprocal hd hineq h0 T ⟨hT, le_rfl⟩
  have h1 : 1 / θ T < 0 := one_div_neg.mpr hneg
  have h2 : -3 / θ 0 = 3 * (-(1 / θ 0)) := by ring
  rw [h2]
  linarith

/-- The bound is sharp: `θ = 3/(t - t₀)` solves `θ' = -θ²/3` and blows up exactly at
`t₀ = -3/θ(0)`. -/
theorem raychaudhuri_sharp (t₀ : ℝ) {t : ℝ} (ht : t ≠ t₀) :
    HasDerivAt (fun s : ℝ => 3 / (s - t₀)) (-(3 / (t - t₀)) ^ 2 / 3) t := by
  have h1 : HasDerivAt (fun s : ℝ => s - t₀) 1 t := (hasDerivAt_id' t).sub_const t₀
  have h2 := (h1.inv (sub_ne_zero.mpr ht)).const_mul 3
  convert h2 using 1
  · funext s; simp [div_eq_mul_inv]
  · have : t - t₀ ≠ 0 := sub_ne_zero.mpr ht
    field_simp

/-- **Matter at rest focuses.** If moreover `θ' ≤ -θ²/3 - q` with `q > 0`, the Ricci term of
attracting matter, then even particles that start at rest (`θ(0) ≤ 0`) meet before `2√(3/q)`. -/
theorem raychaudhuri_from_rest {θ θ' : ℝ → ℝ} {T q : ℝ} (hq : 0 < q) (hT : 0 ≤ T)
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt θ (θ' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 T, θ' t ≤ -(θ t) ^ 2 / 3 - q) (h0 : θ 0 ≤ 0) :
    T < 2 * √(3 / q) := by
  by_contra hcon
  have hcon : 2 * √(3 / q) ≤ T := not_lt.mp hcon
  set τ := √(3 / q) with hτ
  have hτpos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
  have hτsq : q * τ ^ 2 = 3 := by
    rw [hτ, Real.sq_sqrt (by positivity)]; field_simp
  have hτmem : τ ∈ Set.Icc 0 T := ⟨hτpos.le, by linarith⟩
  have hint : interior (Set.Icc (0 : ℝ) T) ⊆ Set.Icc 0 T := interior_subset
  -- θ + q t is non-increasing, so θ(τ) ≤ -q τ
  have hg : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun u => θ u + q * u) (θ' s + q) s := by
    intro s hs
    have h1 : HasDerivAt (fun u => θ u + q * u) (θ' s + q * 1) s :=
      (hd s hs).add ((hasDerivAt_id' s).const_mul q)
    simpa using h1
  have hanti : AntitoneOn (fun u => θ u + q * u) (Set.Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs => (hg s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg s (hint hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [(hg s (hint hs)).deriv]
    have := hineq s (hint hs)
    nlinarith [sq_nonneg (θ s)]
  have hθτ : θ τ ≤ -(q * τ) := by
    have := hanti ⟨le_rfl, hT⟩ hτmem hτpos.le
    simp only [mul_zero, add_zero] at this
    linarith
  have hθneg : θ τ < 0 := by nlinarith
  -- restart the clock at τ
  have hd' : ∀ t ∈ Set.Icc 0 (T - τ), HasDerivAt (fun u => θ (u + τ)) (θ' (t + τ)) t := by
    intro t ht
    have hmem : t + τ ∈ Set.Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hd (t + τ) hmem).comp_add_const t τ
  have hineq' : ∀ t ∈ Set.Icc 0 (T - τ), θ' (t + τ) ≤ -(θ (t + τ)) ^ 2 / 3 := by
    intro t ht
    have hmem : t + τ ∈ Set.Icc 0 T := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hineq (t + τ) hmem
    linarith
  have hfoc := raychaudhuri_focusing (θ := fun u => θ (u + τ)) (θ' := fun t => θ' (t + τ))
    (by linarith) hd' hineq' (by simpa using hθneg)
  simp only [zero_add] at hfoc
  have h3 : -3 / θ τ ≤ τ := by
    rw [div_le_iff_of_neg hθneg]
    nlinarith [mul_le_mul_of_nonneg_left hθτ hτpos.le]
  linarith

/-! ## One minus sign: the sphere and the shell of velocities -/

section Quadric

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V)

/-- On the sphere `B(x, x) = R²` the great circle from `p` in the unit direction `v ⊥ p` is
`cos u · p + R sin u · v`. -/
theorem sphere_geodesic {p v : V} {R : ℝ} (hp : B p p = R ^ 2) (hpv : B p v = 0) (hvp : B v p = 0)
    (hv : B v v = 1) (u : ℝ) :
    B (cos u • p + (R * sin u) • v) (cos u • p + (R * sin u) • v) = R ^ 2 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hp, hpv,
    hvp, hv]
  linear_combination (R ^ 2) * Real.sin_sq_add_cos_sq u

/-- On the shell `B(x, x) = -R²` (time has the other sign) the same curve is
`cosh u · p + R sinh u · v`. -/
theorem shell_geodesic {p v : V} {R : ℝ} (hp : B p p = -R ^ 2) (hpv : B p v = 0) (hvp : B v p = 0)
    (hv : B v v = 1) (u : ℝ) :
    B (cosh u • p + (R * sinh u) • v) (cosh u • p + (R * sinh u) • v) = -R ^ 2 := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hp, hpv,
    hvp, hv]
  linear_combination (-(R ^ 2)) * Real.cosh_sq u

/-- Two great circles from the same point separate as `R sin u`: they meet again. -/
theorem sphere_spread (p v v' : V) (R u : ℝ) :
    B ((cos u • p + (R * sin u) • v) - (cos u • p + (R * sin u) • v'))
        ((cos u • p + (R * sin u) • v) - (cos u • p + (R * sin u) • v'))
      = (R * sin u) ^ 2 * B (v - v') (v - v') := by
  have h : (cos u • p + (R * sin u) • v) - (cos u • p + (R * sin u) • v')
      = (R * sin u) • (v - v') := by
    module
  rw [h]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Two lines of boosts from the same velocity separate as `R sinh u`: they never meet again. -/
theorem shell_spread (p v v' : V) (R u : ℝ) :
    B ((cosh u • p + (R * sinh u) • v) - (cosh u • p + (R * sinh u) • v'))
        ((cosh u • p + (R * sinh u) • v) - (cosh u • p + (R * sinh u) • v'))
      = (R * sinh u) ^ 2 * B (v - v') (v - v') := by
  have h : (cosh u • p + (R * sinh u) • v) - (cosh u • p + (R * sinh u) • v')
      = (R * sinh u) • (v - v') := by
    module
  rw [h]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

end Quadric

/-- The spread `J = R sin (s/R)` of the sphere solves Jacobi's equation `J'' + J/R² = 0` ... -/
theorem spread_sphere_jacobi {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    HasDerivAt (fun t => R * sin (t / R)) (cos (s / R)) s ∧
      HasDerivAt (fun t => cos (t / R)) (-(1 / R ^ 2) * (R * sin (s / R))) s := by
  have h : HasDerivAt (fun t : ℝ => t / R) (1 / R) s := (hasDerivAt_id' s).div_const R
  constructor
  · have h1 : HasDerivAt (fun t : ℝ => R * sin (t / R)) (R * (cos (s / R) * (1 / R))) s :=
      (HasDerivAt.comp (h₂ := sin) (h := fun t : ℝ => t / R) s
        (Real.hasDerivAt_sin (s / R)) h).const_mul R
    convert h1 using 1
    field_simp
  · have h1 : HasDerivAt (fun t : ℝ => cos (t / R)) (-sin (s / R) * (1 / R)) s :=
      HasDerivAt.comp (h₂ := cos) (h := fun t : ℝ => t / R) s (Real.hasDerivAt_cos (s / R)) h
    convert h1 using 1
    field_simp

/-- ... and the spread `J = R sinh (s/R)` of the shell solves `J'' - J/R² = 0`: the curvature is
`ε/R²` with `ε = ±1` the sign of the square of the normal. For velocities `R = c`: `K = -1/c²`. -/
theorem spread_shell_jacobi {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    HasDerivAt (fun t => R * sinh (t / R)) (cosh (s / R)) s ∧
      HasDerivAt (fun t => cosh (t / R)) (1 / R ^ 2 * (R * sinh (s / R))) s := by
  have h : HasDerivAt (fun t : ℝ => t / R) (1 / R) s := (hasDerivAt_id' s).div_const R
  constructor
  · have h1 : HasDerivAt (fun t : ℝ => R * sinh (t / R)) (R * (cosh (s / R) * (1 / R))) s :=
      (HasDerivAt.comp (h₂ := sinh) (h := fun t : ℝ => t / R) s
        (Real.hasDerivAt_sinh (s / R)) h).const_mul R
    convert h1 using 1
    field_simp
  · have h1 : HasDerivAt (fun t : ℝ => cosh (t / R)) (sinh (s / R) * (1 / R)) s :=
      HasDerivAt.comp (h₂ := cosh) (h := fun t : ℝ => t / R) s (Real.hasDerivAt_cosh (s / R)) h
    convert h1 using 1
    field_simp

/-! ### The rotating disk (lesson `rotating_frames_torsion_crystals`) -/

/-- On a disk that rotates with `a = Ω²/c²` the circle of radius `r` has the length `2π f(r)`,
`f = r/√(1 - a r²)`: the rulers along the rim are contracted. -/
noncomputable def diskF (a r : ℝ) : ℝ := r / √(1 - a * r ^ 2)

theorem diskF_hasDerivAt (a : ℝ) {r : ℝ} (h : 0 < 1 - a * r ^ 2) :
    HasDerivAt (diskF a) (1 / ((1 - a * r ^ 2) * √(1 - a * r ^ 2))) r := by
  have hq : √(1 - a * r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h1 : HasDerivAt (fun s : ℝ => 1 - a * s ^ 2) (-(2 * a * r)) r := by
    have := ((hasDerivAt_pow 2 r).const_mul a).const_sub 1
    convert this using 1
    simp; ring
  have h2 := h1.sqrt h.ne'
  have h3 : HasDerivAt (diskF a)
      ((1 * √(1 - a * r ^ 2) - r * (-(2 * a * r) / (2 * √(1 - a * r ^ 2))))
        / √(1 - a * r ^ 2) ^ 2) r := (hasDerivAt_id' r).div h2 hq
  convert h3 using 1
  have hsq : √(1 - a * r ^ 2) ^ 2 = 1 - a * r ^ 2 := Real.sq_sqrt h.le
  rw [hsq]
  field_simp
  rw [hsq]
  ring

theorem diskF'_hasDerivAt (a : ℝ) {r : ℝ} (h : 0 < 1 - a * r ^ 2) :
    HasDerivAt (fun s : ℝ => 1 / ((1 - a * s ^ 2) * √(1 - a * s ^ 2)))
      (3 * a * r / ((1 - a * r ^ 2) ^ 2 * √(1 - a * r ^ 2))) r := by
  have hq : √(1 - a * r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have h1 : HasDerivAt (fun s : ℝ => 1 - a * s ^ 2) (-(2 * a * r)) r := by
    have := ((hasDerivAt_pow 2 r).const_mul a).const_sub 1
    convert this using 1
    simp; ring
  have h2 := h1.sqrt h.ne'
  have h3 : HasDerivAt (fun s : ℝ => (1 - a * s ^ 2) * √(1 - a * s ^ 2))
      (-(2 * a * r) * √(1 - a * r ^ 2) + (1 - a * r ^ 2) * (-(2 * a * r) / (2 * √(1 - a * r ^ 2))))
      r := h1.mul h2
  have h4 := h3.inv (mul_ne_zero h.ne' hq)
  convert h4 using 1
  · funext s; simp
  · have hsq : √(1 - a * r ^ 2) ^ 2 = 1 - a * r ^ 2 := Real.sq_sqrt h.le
    field_simp
    rw [hsq]
    ring

/-- **Ehrenfest's disk.** `K = -f''/f = -3a/(1 - a r²)²`, negative in a flat spacetime. -/
theorem disk_curvature (a : ℝ) {r : ℝ} (hr : r ≠ 0) (h : 0 < 1 - a * r ^ 2) :
    -(3 * a * r / ((1 - a * r ^ 2) ^ 2 * √(1 - a * r ^ 2))) / diskF a r
      = -(3 * a) / (1 - a * r ^ 2) ^ 2 := by
  have hq : √(1 - a * r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  unfold diskF
  field_simp

/-! ## Kaluza–Klein: charge is momentum around a hidden circle -/

section KaluzaKlein

variable {ι : Type*} [Fintype ι]

/-- The momentum along the fifth direction, `p = R² (θ' + A(x) · x')`. -/
noncomputable def kkP (R : ℝ) (A : (ι → ℝ) → ι → ℝ) (x v : ι → ℝ) (ω : ℝ) : ℝ :=
  R ^ 2 * (ω + ∑ i, A x i * v i)

/-- The Lagrangian of a free particle in the metric `Σ ηᵢ dxᵢ² + R² (dθ + A · dx)²` over a flat
base: `L = ½ Σ ηᵢ vᵢ² + ½ R² (ω + A(x) · v)²`, with `v = x'` and `ω = θ'`. For `η = 1` the base is
Euclidean, for `η = (-1, 1, 1, 1)` it is Minkowski's spacetime. -/
noncomputable def kkL (R : ℝ) (η : ι → ℝ) (A : (ι → ℝ) → ι → ℝ) (x v : ι → ℝ) (ω : ℝ) : ℝ :=
  1 / 2 * ∑ i, η i * v i ^ 2 + 1 / 2 * R ^ 2 * (ω + ∑ i, A x i * v i) ^ 2

/-- `∂L/∂θ' = p`. As `L` does not contain `θ`, the equation of Euler and Lagrange for `θ` is
`dp/dt = 0`. -/
theorem kkL_hasDerivAt_ω (R : ℝ) (η : ι → ℝ) (A : (ι → ℝ) → ι → ℝ) (x v : ι → ℝ) (ω : ℝ) :
    HasDerivAt (fun w => kkL R η A x v w) (kkP R A x v ω) ω := by
  unfold kkL kkP
  have h1 : HasDerivAt (fun w : ℝ => w + ∑ i, A x i * v i) 1 ω := (hasDerivAt_id' ω).add_const _
  have h2 := ((h1.fun_pow 2).const_mul (1 / 2 * R ^ 2)).const_add (1 / 2 * ∑ i, η i * v i ^ 2)
  convert h2 using 1
  simp; ring

/-- `∂L/∂vᵢ = ηᵢ vᵢ + p Aᵢ(x)`. -/
theorem kkL_hasDerivAt_v [DecidableEq ι] (R : ℝ) (η : ι → ℝ) (A : (ι → ℝ) → ι → ℝ)
    (x v : ι → ℝ) (ω : ℝ) (i : ι) :
    HasDerivAt (fun s => kkL R η A x (Function.update v i s) ω)
      (η i * v i + kkP R A x v ω * A x i) (v i) := by
  have hsplit : ∀ (g : ι → ℝ → ℝ) (s : ℝ),
      ∑ j, g j (Function.update v i s j) = g i s + ∑ j ∈ Finset.univ.erase i, g j (v j) := by
    intro g s
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hfun : (fun s => kkL R η A x (Function.update v i s) ω)
      = fun s => 1 / 2 * (η i * s ^ 2 + ∑ j ∈ Finset.univ.erase i, η j * v j ^ 2)
        + 1 / 2 * R ^ 2 * (ω + (A x i * s + ∑ j ∈ Finset.univ.erase i, A x j * v j)) ^ 2 := by
    funext s
    unfold kkL
    rw [hsplit (fun j t => η j * t ^ 2) s, hsplit (fun j t => A x j * t) s]
  have hsum : ∑ j, A x j * v j = A x i * v i + ∑ j ∈ Finset.univ.erase i, A x j * v j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  rw [hfun]
  unfold kkP
  rw [hsum]
  have h1 : HasDerivAt (fun s : ℝ => η i * s ^ 2 + ∑ j ∈ Finset.univ.erase i, η j * v j ^ 2)
      (η i * (2 * v i)) (v i) := by
    have := ((hasDerivAt_pow 2 (v i)).const_mul (η i)).add_const
      (∑ j ∈ Finset.univ.erase i, η j * v j ^ 2)
    convert this using 1
    simp
  have h2 : HasDerivAt (fun s : ℝ => ω + (A x i * s + ∑ j ∈ Finset.univ.erase i, A x j * v j))
      (A x i) (v i) := by
    have := (((hasDerivAt_id' (v i)).const_mul (A x i)).add_const
      (∑ j ∈ Finset.univ.erase i, A x j * v j)).const_add ω
    convert this using 1
    simp
  have h3 := (h1.const_mul (1 / 2)).add ((h2.fun_pow 2).const_mul (1 / 2 * R ^ 2))
  convert h3 using 1
  simp; ring

/-- `∂L/∂xᵢ = p Σⱼ ∂ᵢAⱼ(x) vⱼ`, where `∂ᵢAⱼ = DA (eᵢ) j`. -/
theorem kkL_hasDerivAt_x [DecidableEq ι] (R : ℝ) (η : ι → ℝ) {A : (ι → ℝ) → ι → ℝ} {x : ι → ℝ}
    {DA : (ι → ℝ) →L[ℝ] (ι → ℝ)} (hA : HasFDerivAt A DA x) (v : ι → ℝ) (ω : ℝ) (i : ι) :
    HasDerivAt (fun s => kkL R η A (Function.update x i s) v ω)
      (kkP R A x v ω * ∑ j, DA (Pi.single i 1) j * v j) (x i) := by
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hcomp : HasDerivAt (fun s => A (Function.update x i s)) (DA (Pi.single i 1)) (x i) :=
    HasFDerivAt.comp_hasDerivAt (x i) (by rw [hx]; exact hA) (hasDerivAt_update x i (x i))
  have hj : ∀ j ∈ Finset.univ, HasDerivAt (fun s => A (Function.update x i s) j * v j)
      (DA (Pi.single i 1) j * v j) (x i) := fun j _ =>
    (hasDerivAt_pi.mp hcomp j).mul_const (v j)
  have h1 := (HasDerivAt.fun_sum hj).const_add ω
  have h2 := ((h1.fun_pow 2).const_mul (1 / 2 * R ^ 2)).const_add (1 / 2 * ∑ j, η j * v j ^ 2)
  unfold kkL kkP
  convert h2 using 1
  rw [hx]
  simp; ring

/-- **The charge is conserved.** The fifth momentum does not change along the motion. -/
theorem kk_momentum_conserved {p : ℝ → ℝ} (h : ∀ t, HasDerivAt p 0 t)
    (t : ℝ) : p t = p 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0

/-- A derivative of the potential along a vector is the sum of the partial derivatives. -/
theorem fderiv_apply_eq_sum [DecidableEq ι] (DA : (ι → ℝ) →L[ℝ] (ι → ℝ)) (u : ι → ℝ) (i : ι) :
    DA u i = ∑ j, u j * DA (Pi.single j 1) i := by
  have hu : u = ∑ j, u j • (Pi.single j (1 : ℝ) : ι → ℝ) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hu]
  simp [map_sum, Finset.sum_apply]

/-- **A geodesic in five dimensions is the Lorentz force in four.** Along a solution of the
equations of Euler and Lagrange of `kkL`,
`ηᵢ aᵢ = p Σⱼ (∂ᵢAⱼ - ∂ⱼAᵢ) vⱼ`: the acceleration is the charge `p` times the field strength
`Fᵢⱼ = ∂ᵢAⱼ - ∂ⱼAᵢ` times the velocity. Nothing pushes the particle; it moves freely in five
dimensions. -/
theorem kk_lorentz_force [DecidableEq ι] {R : ℝ} {η : ι → ℝ}
    {A : (ι → ℝ) → ι → ℝ} {DA : (ι → ℝ) → (ι → ℝ) →L[ℝ] (ι → ℝ)}
    (hA : ∀ y, HasFDerivAt A (DA y) y) {x v a : ℝ → ι → ℝ} {ω : ℝ → ℝ}
    (hx : ∀ t, HasDerivAt x (v t) t) (hv : ∀ t, HasDerivAt v (a t) t)
    (hELθ : ∀ t, HasDerivAt (fun s => kkP R A (x s) (v s) (ω s)) 0 t)
    (hELx : ∀ t i, HasDerivAt
      (fun s => η i * v s i + kkP R A (x s) (v s) (ω s) * A (x s) i)
      (kkP R A (x t) (v t) (ω t) * ∑ j, DA (x t) (Pi.single i 1) j * v t j) t)
    (t : ℝ) (i : ι) :
    η i * a t i = kkP R A (x t) (v t) (ω t)
      * ∑ j, (DA (x t) (Pi.single i 1) j - DA (x t) (Pi.single j 1) i) * v t j := by
  have hvi : HasDerivAt (fun s => v s i) (a t i) t := hasDerivAt_pi.mp (hv t) i
  have hAx : HasDerivAt (fun s => A (x s)) (DA (x t) (v t)) t :=
    HasFDerivAt.comp_hasDerivAt t (hA (x t)) (hx t)
  have hAi : HasDerivAt (fun s => A (x s) i) (DA (x t) (v t) i) t := hasDerivAt_pi.mp hAx i
  have h1 : HasDerivAt (fun s => η i * v s i + kkP R A (x s) (v s) (ω s) * A (x s) i)
      (η i * a t i + (0 * A (x t) i + kkP R A (x t) (v t) (ω t) * DA (x t) (v t) i)) t :=
    (hvi.const_mul (η i)).add ((hELθ t).mul hAi)
  have h2 := h1.unique (hELx t i)
  rw [fderiv_apply_eq_sum] at h2
  have h3 : ∑ j, (DA (x t) (Pi.single i 1) j - DA (x t) (Pi.single j 1) i) * v t j
      = ∑ j, DA (x t) (Pi.single i 1) j * v t j - ∑ j, v t j * DA (x t) (Pi.single j 1) i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h3]
  linear_combination h2

/-- **The force does no work.** The field strength is antisymmetric, so `Σᵢ vᵢ (ηᵢ aᵢ) = 0`: the
square of the velocity in the base, `Σ ηᵢ vᵢ²`, is conserved. -/
theorem kk_force_perp_velocity (p : ℝ) (F : ι → ι → ℝ) (hF : ∀ i j, F i j = -F j i)
    (η v a : ι → ℝ) (h : ∀ i, η i * a i = p * ∑ j, F i j * v j) :
    ∑ i, v i * (η i * a i) = 0 := by
  have h1 : ∑ i, v i * (η i * a i) = p * ∑ i, ∑ j, F i j * v i * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h i, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, F i j * v i * v j = -∑ i, ∑ j, F i j * v i * v j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hF j i]; ring
  have h3 : ∑ i, ∑ j, F i j * v i * v j = 0 := by linarith
  rw [h1, h3, mul_zero]

end KaluzaKlein

/-- A uniform magnetic field over the plane: the projection of the helix is the circle of the
cyclotron. With `x = ρ cos Ωt`, `y = ρ sin Ωt` and `Ω = -pB` the acceleration is
`(pB y', -pB x')`. -/
theorem kk_cyclotron (p B ρ t : ℝ) :
    HasDerivAt (fun s => -(ρ * (-(p * B)) * sin (-(p * B) * s)))
        (p * B * (ρ * (-(p * B)) * cos (-(p * B) * t))) t ∧
      HasDerivAt (fun s => ρ * (-(p * B)) * cos (-(p * B) * s))
        (-(p * B) * -(ρ * (-(p * B)) * sin (-(p * B) * t))) t := by
  have h : HasDerivAt (fun s : ℝ => -(p * B) * s) (-(p * B)) t := by
    simpa using (hasDerivAt_id' t).const_mul (-(p * B))
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => -(ρ * (-(p * B)) * sin (-(p * B) * s)))
        (-(ρ * (-(p * B)) * (cos (-(p * B) * t) * -(p * B)))) t :=
      ((HasDerivAt.comp (h₂ := sin) (h := fun s : ℝ => -(p * B) * s) t
        (Real.hasDerivAt_sin _) h).const_mul (ρ * (-(p * B)))).neg
    convert h1 using 1
    ring
  · have h1 : HasDerivAt (fun s : ℝ => ρ * (-(p * B)) * cos (-(p * B) * s))
        (ρ * (-(p * B)) * (-sin (-(p * B) * t) * -(p * B))) t :=
      (HasDerivAt.comp (h₂ := cos) (h := fun s : ℝ => -(p * B) * s) t
        (Real.hasDerivAt_cos _) h).const_mul (ρ * (-(p * B)))
    convert h1 using 1
    ring

/-- **Charge is quantized.** A wave `e^{ikθ}` on the circle is single-valued exactly when `k` is an
integer: the momentum around the circle comes in whole multiples of `ħ/R₅`. -/
theorem charge_quantized (k : ℝ) :
    Complex.exp (k * (2 * π) * Complex.I) = 1 ↔ ∃ n : ℤ, k = n := by
  rw [Complex.exp_eq_one_iff]
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : (k : ℂ) * (2 * π * Complex.I) = n * (2 * π * Complex.I) := by rw [← hn]; ring
    exact_mod_cast mul_right_cancel₀ h2 h
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

/-- **The size of the circle.** With `k² = 16π G ε₀/c²` (the constant that makes the
five-dimensional curvature give Maxwell's action) and the elementary charge `e = k ħ/R₅`, the radius
is `R₅ = 2 ℓ_P/√α`: `R₅² = 4 (ħ G/c³) / (e²/(4π ε₀ ħ c))`. -/
theorem kk_radius_sq {k G ε₀ c ħ e R₅ : ℝ} (hk : k ^ 2 = 16 * π * G * ε₀ / c ^ 2)
    (he : e = k * ħ / R₅) (he0 : e ≠ 0) (hR : R₅ ≠ 0) (hc : c ≠ 0) (hε : ε₀ ≠ 0) (hħ : ħ ≠ 0) :
    R₅ ^ 2 = 4 * (ħ * G / c ^ 3) / (e ^ 2 / (4 * π * ε₀ * ħ * c)) := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply he0
    rw [he]; simp
  have h1 : R₅ = k * ħ / e := by
    rw [he]; field_simp
  have h2 : R₅ ^ 2 = k ^ 2 * ħ ^ 2 / e ^ 2 := by rw [h1]; ring
  rw [h2, hk]
  field_simp
  ring

/-- **Too heavy.** A time-like geodesic in five dimensions has `q/m = k w` with
`w = p/√(1 + p²/c²)`, and `|w| < c`: the charge-to-mass ratio is below `k c = 4√(π G ε₀)`. The
electron exceeds it by 21 orders of magnitude. -/
theorem kk_charge_mass_bound (p : ℝ) {c : ℝ} (hc : 0 < c) : |p| / √(1 + p ^ 2 / c ^ 2) < c := by
  have h1 : 0 < √(1 + p ^ 2 / c ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_iff₀ h1]
  have h2 : |p| = c * √(p ^ 2 / c ^ 2) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq_eq_abs, Real.sqrt_sq hc.le]
    field_simp
  rw [h2]
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) (by linarith)) hc

end ForceCurvature
