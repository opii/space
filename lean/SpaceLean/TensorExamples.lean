import Mathlib
import SpaceLean.Schwarzschild
import SpaceLean.Lorentz

/-!
# Tensor calculus by examples (lesson `tensor_calculus_examples`)

One recipe, metric → Christoffel symbols → geodesics → Riemann → Ricci → scalar, on five metrics.
The time coordinate is `t` in seconds, the signature is `(-, +, +, +)`, and the Riemann tensor is
`R^l_{kij} = ∂_i Γ^l_{jk} - ∂_j Γ^l_{ik} + Γ^l_{im} Γ^m_{jk} - Γ^l_{jm} Γ^m_{ik}`.

* **The rotating frame.** The metric of rotating cylindrical coordinates (`rotating_metric`,
  `rotating_det`, `rotating_inverse`), its five Christoffel symbols from the derivatives of the
  metric (`rotating_christoffel_r`, `rotating_christoffel_phi`, `rotating_christoffel_t`), the
  geodesic equation as Newton's law with the centrifugal and the Coriolis term
  (`rotating_geodesic_polar`), the proof that a straight line of the inertial frame solves it
  (`rotating_geodesic_x`, `rotating_geodesic_y`, `polar_cartesian_x`, `polar_cartesian_y`), two
  conserved quantities (`jacobi_integral`, `angular_momentum`), the vanishing of the curvature
  (`rotating_riemann_zero`) and the light cylinder (`light_cylinder`, `static_timelike`).
* **Rindler's frame.** The metric as Minkowski's in other coordinates (`rindler_embedding`), its two
  Christoffel symbols (`rindler_christoffel`), zero curvature (`rindler_riemann_zero`), the horizon
  (`rindler_horizon`), free fall (`rindler_freefall`) and the rate of clocks (`rindler_redshift`).
* **Schwarzschild.** The symbol `Γ^r_tt` and Newton's law (`schw_newton`,
  `schw_static_acceleration`), the tidal components of the Riemann tensor (`schw_riemann_rtrt`,
  `schw_riemann_ptpt`, `schw_tidal_frame`), the Ricci tensor for any `A` and its vanishing for
  `A = 1 - rs / r` (`schw_ricci_theta`, `schw_ricci_flat`), Kretschmann's scalar
  (`schw_kretschmann`).
* **The flat expanding universe.** The curvature components (`flrw_riemann_txtx`,
  `flrw_riemann_xtxt`), Ricci, the scalar and Einstein's tensor (`flrw_ricci_tt`, `flrw_ricci_xx`,
  `flrw_scalar`, `flrw_einstein_tt`, `flrw_einstein_xx`), Friedmann's equation (`friedmann`) and
  the matter era `a = t^(2/3)` (`matter_hubble`, `matter_acceleration`, `matter_pressure_zero`,
  `matter_density`, `matter_scalar`).
* **A gravitational wave.** The exact component `R_txtx` of the metric
  `-c² dt² + P dx² + Q dy² + dz²` (`wave_riemann_txtx`), its linear part `-ḧ/2` with a bound on
  the rest (`wave_riemann_linear`), the Ricci component of the second order (`wave_ricci_tt`), the
  profile as a solution of the wave equation (`wave_equation`) and the motion of two free
  particles (`wave_deviation`, `wave_length`).

Mathlib has no Christoffel symbols and no curvature tensor of a metric yet: the symbols are written
here as explicit real functions, and Lean checks the derivatives and the algebra.
-/

open Real

namespace TensorExamples

/-- A derivative computed by the rules, moved to the function and the value one wants. -/
private theorem hd {f g : ℝ → ℝ} {d e t : ℝ} (h : HasDerivAt g e t) (hf : ∀ x, f x = g x)
    (hde : d = e) : HasDerivAt f d t := by
  have hfg : f = g := funext hf
  rw [hfg, hde]
  exact h

/-- Pointwise equality of two ways to write a function. -/
local macro "pt" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| first
    | rfl
    | ((try simp only [Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.div_apply,
        Pi.inv_apply, Pi.pow_apply, Function.comp_apply, id_eq]); (try simp only [$ds,*]);
        (try ring)))

/-! ## 1. Rotating cylindrical coordinates -/

/-- The coefficient of `dt²` in rotating cylindrical coordinates. -/
def gtt (c ω r : ℝ) : ℝ := -(c ^ 2 - ω ^ 2 * r ^ 2)

/-- The mixed coefficient: the metric has the term `2 g_tφ dt dφ`. -/
def gtp (ω r : ℝ) : ℝ := ω * r ^ 2

/-- The coefficient of `dφ²`. -/
def gpp (r : ℝ) : ℝ := r ^ 2

/-- `Γ^r_tt = -ω² r`: the centrifugal term. -/
def G_r_tt (ω r : ℝ) : ℝ := -(ω ^ 2 * r)

/-- `Γ^r_tφ = -ω r`: the radial Coriolis term. -/
def G_r_tp (ω r : ℝ) : ℝ := -(ω * r)

/-- `Γ^r_φφ = -r`: the symbol of polar coordinates. -/
def G_r_pp (r : ℝ) : ℝ := -r

/-- `Γ^φ_tr = ω / r`: the azimuthal Coriolis term. -/
noncomputable def G_p_tr (ω r : ℝ) : ℝ := ω / r

/-- `Γ^φ_rφ = 1 / r`: the symbol of polar coordinates. -/
noncomputable def G_p_rp (r : ℝ) : ℝ := 1 / r

/-- **The metric.** With `dΦ = dφ + ω dt` the flat form `-c² dt² + dr² + r² dΦ² + dz²` becomes
`g_tt dt² + 2 g_tφ dt dφ + dr² + g_φφ dφ² + dz²`. Here `T`, `R`, `F`, `Z` stand for the
differentials `dt`, `dr`, `dφ`, `dz`. -/
theorem rotating_metric (c ω r T R F Z : ℝ) :
    -c ^ 2 * T ^ 2 + R ^ 2 + r ^ 2 * (F + ω * T) ^ 2 + Z ^ 2
      = gtt c ω r * T ^ 2 + 2 * gtp ω r * T * F + R ^ 2 + gpp r * F ^ 2 + Z ^ 2 := by
  simp only [gtt, gtp, gpp]
  ring

/-- The determinant of the block `(t, φ)` is `-c² r²`: the mixed term does not show in it. -/
theorem rotating_det (c ω r : ℝ) : gtt c ω r * gpp r - gtp ω r ^ 2 = -(c ^ 2 * r ^ 2) := by
  simp only [gtt, gtp, gpp]
  ring

/-- **The inverse metric** of the block `(t, φ)`: `g^tt = -1/c²`, `g^tφ = ω/c²`,
`g^φφ = 1/r² - ω²/c²`. -/
theorem rotating_inverse {c r : ℝ} (ω : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    gtt c ω r * (-1 / c ^ 2) + gtp ω r * (ω / c ^ 2) = 1
      ∧ gtt c ω r * (ω / c ^ 2) + gtp ω r * (1 / r ^ 2 - ω ^ 2 / c ^ 2) = 0
      ∧ gtp ω r * (-1 / c ^ 2) + gpp r * (ω / c ^ 2) = 0
      ∧ gtp ω r * (ω / c ^ 2) + gpp r * (1 / r ^ 2 - ω ^ 2 / c ^ 2) = 1 := by
  simp only [gtt, gtp, gpp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- `∂_r g_tt = 2 ω² r`. -/
theorem gtt_deriv (c ω r : ℝ) : HasDerivAt (gtt c ω) (2 * ω ^ 2 * r) r := by
  have h := ((((hasDerivAt_id' r).mul (hasDerivAt_id' r)).const_mul (ω ^ 2)).const_sub (c ^ 2)).neg
  refine hd h (fun x => by pt [gtt]) ?_
  ring

/-- `∂_r g_tφ = 2 ω r`. -/
theorem gtp_deriv (ω r : ℝ) : HasDerivAt (gtp ω) (2 * ω * r) r := by
  have h := ((hasDerivAt_id' r).mul (hasDerivAt_id' r)).const_mul ω
  refine hd h (fun x => by pt [gtp]) ?_
  ring

/-- `∂_r g_φφ = 2 r`. -/
theorem gpp_deriv (r : ℝ) : HasDerivAt gpp (2 * r) r := by
  have h := (hasDerivAt_id' r).mul (hasDerivAt_id' r)
  refine hd h (fun x => by pt [gpp]) ?_
  ring

/-- **The symbols with the upper index `r`.** Since `g^rr = 1` and only `∂_r` of the metric is
not zero, `Γ^r_ab = -½ ∂_r g_ab` for `a`, `b` among `t`, `φ`. -/
theorem rotating_christoffel_r (c ω r : ℝ) :
    -(1 / 2) * deriv (gtt c ω) r = G_r_tt ω r
      ∧ -(1 / 2) * deriv (gtp ω) r = G_r_tp ω r
      ∧ -(1 / 2) * deriv gpp r = G_r_pp r := by
  rw [(gtt_deriv c ω r).deriv, (gtp_deriv ω r).deriv, (gpp_deriv r).deriv]
  simp only [G_r_tt, G_r_tp, G_r_pp]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **The symbols with the upper index `φ`.** `Γ^φ_tr = g^φt ½ ∂_r g_tt + g^φφ ½ ∂_r g_tφ = ω/r`
and `Γ^φ_rφ = g^φt ½ ∂_r g_tφ + g^φφ ½ ∂_r g_φφ = 1/r`. The speed of light drops out. -/
theorem rotating_christoffel_phi {c r : ℝ} (ω : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    ω / c ^ 2 * (1 / 2 * deriv (gtt c ω) r) + (1 / r ^ 2 - ω ^ 2 / c ^ 2) * (1 / 2 * deriv (gtp ω) r)
        = G_p_tr ω r
      ∧ ω / c ^ 2 * (1 / 2 * deriv (gtp ω) r) + (1 / r ^ 2 - ω ^ 2 / c ^ 2) * (1 / 2 * deriv gpp r)
        = G_p_rp r := by
  rw [(gtt_deriv c ω r).deriv, (gtp_deriv ω r).deriv, (gpp_deriv r).deriv]
  simp only [G_p_tr, G_p_rp]
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- **No symbol has the upper index `t`.** `Γ^t_tr = g^tt ½ ∂_r g_tt + g^tφ ½ ∂_r g_tφ = 0` and
`Γ^t_rφ = g^tt ½ ∂_r g_tφ + g^tφ ½ ∂_r g_φφ = 0`: the coordinate time is an affine parameter of
every geodesic that is not a line `t = const`. -/
theorem rotating_christoffel_t {c : ℝ} (ω r : ℝ) (hc : c ≠ 0) :
    -1 / c ^ 2 * (1 / 2 * deriv (gtt c ω) r) + ω / c ^ 2 * (1 / 2 * deriv (gtp ω) r) = 0
      ∧ -1 / c ^ 2 * (1 / 2 * deriv (gtp ω) r) + ω / c ^ 2 * (1 / 2 * deriv gpp r) = 0 := by
  rw [(gtt_deriv c ω r).deriv, (gtp_deriv ω r).deriv, (gpp_deriv r).deriv]
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- **The geodesic equation is Newton's law in the rotating frame.** With `t` as the parameter,
`r'' = -Γ^r_tt - 2 Γ^r_tφ φ' - Γ^r_φφ φ'² = ω² r + 2 ω r φ' + r φ'²` and
`φ'' = -2 Γ^φ_tr r' - 2 Γ^φ_rφ r' φ' = -(2/r) r' (φ' + ω)`. -/
theorem rotating_geodesic_polar {r : ℝ} (ω r' p' : ℝ) (hr : r ≠ 0) :
    -G_r_tt ω r - 2 * G_r_tp ω r * p' - G_r_pp r * p' ^ 2 = r * (p' + ω) ^ 2
      ∧ -2 * G_p_tr ω r * r' - 2 * G_p_rp r * r' * p' = -(2 / r) * r' * (p' + ω) := by
  simp only [G_r_tt, G_r_tp, G_r_pp, G_p_tr, G_p_rp]
  refine ⟨by ring, ?_⟩
  field_simp
  ring

/-- A body at rest in the inertial frame is seen on a circle, `φ' = -ω`: the centrifugal term
`ω² r`, the Coriolis term `-2 ω² r` and the term `r φ'²` add up to zero radial acceleration. -/
theorem rest_is_circle (ω r : ℝ) :
    -G_r_tt ω r - 2 * G_r_tp ω r * (-ω) - G_r_pp r * (-ω) ^ 2 = 0 := by
  simp only [G_r_tt, G_r_tp, G_r_pp]
  ring

/-- The first coordinate, in the rotating frame, of the straight motion
`(X₀ + U t, Y₀ + V t)` of the inertial frame. -/
noncomputable def rotX (ω X₀ Y₀ U V t : ℝ) : ℝ :=
  cos (ω * t) * (X₀ + U * t) + sin (ω * t) * (Y₀ + V * t)

/-- The second coordinate of the same motion in the rotating frame. -/
noncomputable def rotY (ω X₀ Y₀ U V t : ℝ) : ℝ :=
  -(sin (ω * t) * (X₀ + U * t)) + cos (ω * t) * (Y₀ + V * t)

/-- The velocity `x'` in the rotating frame. -/
noncomputable def rotXdot (ω X₀ Y₀ U V t : ℝ) : ℝ :=
  ω * rotY ω X₀ Y₀ U V t + cos (ω * t) * U + sin (ω * t) * V

/-- The velocity `y'` in the rotating frame. -/
noncomputable def rotYdot (ω X₀ Y₀ U V t : ℝ) : ℝ :=
  -(ω * rotX ω X₀ Y₀ U V t) - sin (ω * t) * U + cos (ω * t) * V

private theorem lin_deriv (a b t : ℝ) : HasDerivAt (fun s : ℝ => a + b * s) b t := by
  simpa using ((hasDerivAt_id' t).const_mul b).const_add a

private theorem cos_deriv (ω t : ℝ) : HasDerivAt (fun s : ℝ => cos (ω * s)) (-(ω * sin (ω * t))) t := by
  have hl : HasDerivAt (fun s : ℝ => ω * s) ω t := by simpa using (hasDerivAt_id' t).const_mul ω
  have h := (Real.hasDerivAt_cos (ω * t)).comp t hl
  refine hd h (fun x => by pt []) ?_
  ring

private theorem sin_deriv (ω t : ℝ) : HasDerivAt (fun s : ℝ => sin (ω * s)) (ω * cos (ω * t)) t := by
  have hl : HasDerivAt (fun s : ℝ => ω * s) ω t := by simpa using (hasDerivAt_id' t).const_mul ω
  have h := (Real.hasDerivAt_sin (ω * t)).comp t hl
  refine hd h (fun x => by pt []) ?_
  ring

/-- `rotXdot` is the derivative of `rotX`. -/
theorem rotX_deriv (ω X₀ Y₀ U V t : ℝ) :
    HasDerivAt (rotX ω X₀ Y₀ U V) (rotXdot ω X₀ Y₀ U V t) t := by
  have h := ((cos_deriv ω t).mul (lin_deriv X₀ U t)).add ((sin_deriv ω t).mul (lin_deriv Y₀ V t))
  refine hd h (fun x => by pt [rotX, rotXdot]) ?_
  simp only [rotXdot, rotY]
  ring

/-- `rotYdot` is the derivative of `rotY`. -/
theorem rotY_deriv (ω X₀ Y₀ U V t : ℝ) :
    HasDerivAt (rotY ω X₀ Y₀ U V) (rotYdot ω X₀ Y₀ U V t) t := by
  have h := ((sin_deriv ω t).mul (lin_deriv X₀ U t)).neg.add
    ((cos_deriv ω t).mul (lin_deriv Y₀ V t))
  refine hd h (fun x => by pt [rotY, rotYdot]) ?_
  simp only [rotYdot, rotX]
  ring

/-- **A straight line solves the geodesic equation, first component.** In the rotating frame the
free motion has `x'' = ω² x + 2 ω y'`: the centrifugal and the Coriolis acceleration. -/
theorem rotating_geodesic_x (ω X₀ Y₀ U V t : ℝ) :
    HasDerivAt (rotXdot ω X₀ Y₀ U V)
      (ω ^ 2 * rotX ω X₀ Y₀ U V t + 2 * ω * rotYdot ω X₀ Y₀ U V t) t := by
  have h := (((rotY_deriv ω X₀ Y₀ U V t).const_mul ω).add ((cos_deriv ω t).mul_const U)).add
    ((sin_deriv ω t).mul_const V)
  refine hd h (fun x => by pt [rotX, rotXdot, rotYdot]) ?_
  simp only [rotYdot]
  ring

/-- **Second component:** `y'' = ω² y - 2 ω x'`. -/
theorem rotating_geodesic_y (ω X₀ Y₀ U V t : ℝ) :
    HasDerivAt (rotYdot ω X₀ Y₀ U V)
      (ω ^ 2 * rotY ω X₀ Y₀ U V t - 2 * ω * rotXdot ω X₀ Y₀ U V t) t := by
  have h := ((((rotX_deriv ω X₀ Y₀ U V t).const_mul ω).neg).sub
    ((sin_deriv ω t).mul_const U)).add ((cos_deriv ω t).mul_const V)
  refine hd h (fun x => by pt [rotY, rotXdot, rotYdot]) ?_
  simp only [rotXdot]
  ring

/-- **From Cartesian to polar, first component.** With `x = r cos φ`, `y = r sin φ` the residual
`x'' - ω² x - 2 ω y'` is the combination below of the two polar residuals; `C`, `S` stand for
`cos φ`, `sin φ` and the primes for the derivatives by `t`. -/
theorem polar_cartesian_x (ω r r' r'' p' p'' C S : ℝ) :
    (r'' * C - 2 * r' * p' * S - r * p'' * S - r * p' ^ 2 * C) - ω ^ 2 * (r * C)
        - 2 * ω * (r' * S + r * p' * C)
      = (r'' - r * (p' + ω) ^ 2) * C - (r * p'' + 2 * r' * (p' + ω)) * S := by
  ring

/-- **Second component:** the residual `y'' - ω² y + 2 ω x'` in the polar residuals. -/
theorem polar_cartesian_y (ω r r' r'' p' p'' C S : ℝ) :
    (r'' * S + 2 * r' * p' * C + r * p'' * C - r * p' ^ 2 * S) - ω ^ 2 * (r * S)
        + 2 * ω * (r' * C - r * p' * S)
      = (r'' - r * (p' + ω) ^ 2) * S + (r * p'' + 2 * r' * (p' + ω)) * C := by
  ring

/-- **Jacobi's integral.** Along a geodesic of the rotating frame the quantity
`½ (r'² + r² φ'²) - ½ ω² r²` has the derivative zero: the centrifugal force has the potential
`-½ ω² r²` and the Coriolis force does no work. -/
theorem jacobi_integral {ω r r' r'' p' p'' : ℝ} (h1 : r'' = r * (p' + ω) ^ 2)
    (h2 : r * p'' = -(2 * r' * (p' + ω))) :
    r' * r'' + r * r' * p' ^ 2 + r * p' * (r * p'') - ω ^ 2 * r * r' = 0 := by
  rw [h1, h2]
  ring

/-- **Angular momentum.** Along a geodesic of the rotating frame `r² (φ' + ω)` has the
derivative zero: it is the angular momentum in the inertial frame. -/
theorem angular_momentum {ω r r' p' p'' : ℝ} (h2 : r * p'' = -(2 * r' * (p' + ω))) :
    2 * r * r' * (p' + ω) + r * (r * p'') = 0 := by
  rw [h2]
  ring

/-- `∂_r Γ^r_tt = -ω²`. -/
theorem G_r_tt_deriv (ω r : ℝ) : HasDerivAt (G_r_tt ω) (-ω ^ 2) r := by
  have h := ((hasDerivAt_id' r).const_mul (ω ^ 2)).neg
  refine hd h (fun x => by pt [G_r_tt]) ?_
  ring

/-- `∂_r Γ^r_tφ = -ω`. -/
theorem G_r_tp_deriv (ω r : ℝ) : HasDerivAt (G_r_tp ω) (-ω) r := by
  have h := ((hasDerivAt_id' r).const_mul ω).neg
  refine hd h (fun x => by pt [G_r_tp]) ?_
  ring

/-- `∂_r Γ^r_φφ = -1`. -/
theorem G_r_pp_deriv (r : ℝ) : HasDerivAt G_r_pp (-1) r := (hasDerivAt_id' r).neg

/-- `∂_r Γ^φ_tr = -ω / r²`. -/
theorem G_p_tr_deriv (ω : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (G_p_tr ω) (-ω / r ^ 2) r := by
  have h := (hasDerivAt_inv hr).const_mul ω
  refine hd h (fun x => by pt [G_p_tr]) ?_
  ring

/-- `∂_r Γ^φ_rφ = -1 / r²`. -/
theorem G_p_rp_deriv {r : ℝ} (hr : r ≠ 0) : HasDerivAt G_p_rp (-1 / r ^ 2) r := by
  have h := hasDerivAt_inv hr
  refine hd h (fun x => by pt [G_p_rp]) ?_
  ring

/-- **The curvature of the rotating frame is zero.** The components
`R^r_trt = ∂_r Γ^r_tt - Γ^r_tφ Γ^φ_rt`, `R^r_trφ = ∂_r Γ^r_φt - Γ^r_φφ Γ^φ_rt`,
`R^r_φrφ = ∂_r Γ^r_φφ - Γ^r_φφ Γ^φ_rφ`, `R^φ_rrt = ∂_r Γ^φ_tr + Γ^φ_rφ Γ^φ_tr` and
`R^φ_rrφ = ∂_r Γ^φ_φr + (Γ^φ_rφ)²` all vanish: the centrifugal and the Coriolis force are symbols
without curvature. -/
theorem rotating_riemann_zero (ω : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (G_r_tt ω) r - G_r_tp ω r * G_p_tr ω r = 0
      ∧ deriv (G_r_tp ω) r - G_r_pp r * G_p_tr ω r = 0
      ∧ deriv G_r_pp r - G_r_pp r * G_p_rp r = 0
      ∧ deriv (G_p_tr ω) r + G_p_rp r * G_p_tr ω r = 0
      ∧ deriv G_p_rp r + G_p_rp r ^ 2 = 0 := by
  rw [(G_r_tt_deriv ω r).deriv, (G_r_tp_deriv ω r).deriv, (G_r_pp_deriv r).deriv,
    (G_p_tr_deriv ω hr).deriv, (G_p_rp_deriv hr).deriv]
  simp only [G_r_tp, G_r_pp, G_p_tr, G_p_rp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The light cylinder.** `g_tt = 0` exactly at `r = c / ω`. -/
theorem light_cylinder {c ω r : ℝ} (hc : 0 < c) (hω : 0 < ω) (hr : 0 < r) :
    gtt c ω r = 0 ↔ r = c / ω := by
  simp only [gtt]
  constructor
  · intro h
    have h2 : (ω * r - c) * (ω * r + c) = 0 := by linarith
    have h3 : ω * r + c ≠ 0 := by positivity
    have h4 : ω * r - c = 0 := (mul_eq_zero.mp h2).resolve_right h3
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- A point at rest in the rotating frame has a timelike world line, `g_tt < 0`, exactly inside
the light cylinder. -/
theorem static_timelike {c ω r : ℝ} (hc : 0 < c) (hω : 0 < ω) (hr : 0 < r) :
    gtt c ω r < 0 ↔ r < c / ω := by
  simp only [gtt]
  rw [lt_div_iff₀ hω]
  constructor
  · intro h
    by_contra hcon
    have hcon' := not_lt.mp hcon
    nlinarith [mul_pos hω hr]
  · intro h
    nlinarith [mul_pos hω hr]

/-! ## 2. Rindler's frame: uniform acceleration -/

/-- The lapse `N(x) = 1 + g x / c²` of the metric `-N² c² dt² + dx² + dy² + dz²`. -/
noncomputable def lapse (g c x : ℝ) : ℝ := 1 + g * x / c ^ 2

/-- `Γ^x_tt = g N`: the "gravity" of the accelerated frame. -/
noncomputable def K_x_tt (g c x : ℝ) : ℝ := g * lapse g c x

/-- `Γ^t_tx = (g / c²) / N`. -/
noncomputable def K_t_tx (g c x : ℝ) : ℝ := g / c ^ 2 / lapse g c x

/-- `N' = g / c²`. -/
theorem lapse_deriv (g c x : ℝ) : HasDerivAt (lapse g c) (g / c ^ 2) x := by
  have h := (((hasDerivAt_id' x).const_mul g).div_const (c ^ 2)).const_add 1
  refine hd h (fun x => by pt [lapse]) ?_
  ring

/-- **Rindler's metric is Minkowski's.** With `c T = ρ sinh s`, `X = ρ cosh s`, `ρ = x + c²/g`,
`s = g t / c`, the differentials are `c dT = sinh s dx + c N cosh s dt` and
`dX = cosh s dx + c N sinh s dt`, and `-c² dT² + dX² = -N² c² dt² + dx²`. -/
theorem rindler_embedding (c N s dt dx : ℝ) :
    -(sinh s * dx + c * N * cosh s * dt) ^ 2 + (cosh s * dx + c * N * sinh s * dt) ^ 2
      = -(N ^ 2 * c ^ 2 * dt ^ 2) + dx ^ 2 := by
  linear_combination (dx ^ 2 - (c * N * dt) ^ 2) * cosh_sq s

/-- The factor of the embedding: `(x + c²/g) (g/c) = c N`. -/
theorem rindler_radius {g c : ℝ} (x : ℝ) (hg : g ≠ 0) (hc : c ≠ 0) :
    (x + c ^ 2 / g) * (g / c) = c * lapse g c x := by
  simp only [lapse]
  field_simp
  ring

/-- `∂_x g_tt = -2 g N` for `g_tt = -c² N²`. -/
theorem rindler_gtt_deriv {c : ℝ} (g x : ℝ) (hc : c ≠ 0) :
    HasDerivAt (fun y : ℝ => -(c ^ 2 * lapse g c y ^ 2)) (-(2 * g * lapse g c x)) x := by
  have h := (((lapse_deriv g c x).pow 2).const_mul (c ^ 2)).neg
  refine hd h (fun x => by pt [lapse]) ?_
  norm_num
  field_simp

/-- **The two symbols.** `Γ^x_tt = -½ ∂_x g_tt = g N` and
`Γ^t_tx = ½ g^tt ∂_x g_tt = (g/c²)/N`. -/
theorem rindler_christoffel {c : ℝ} (g x : ℝ) (hc : c ≠ 0) (hN : lapse g c x ≠ 0) :
    -(1 / 2) * deriv (fun y : ℝ => -(c ^ 2 * lapse g c y ^ 2)) x = K_x_tt g c x
      ∧ 1 / 2 * (1 / -(c ^ 2 * lapse g c x ^ 2)) * deriv (fun y : ℝ => -(c ^ 2 * lapse g c y ^ 2)) x
        = K_t_tx g c x := by
  rw [(rindler_gtt_deriv g x hc).deriv]
  simp only [K_x_tt, K_t_tx]
  refine ⟨by ring, ?_⟩
  field_simp

/-- `∂_x Γ^x_tt = g² / c²`. -/
theorem K_x_tt_deriv (g c x : ℝ) : HasDerivAt (K_x_tt g c) (g ^ 2 / c ^ 2) x := by
  have h := (lapse_deriv g c x).const_mul g
  refine hd h (fun x => by pt [K_x_tt]) ?_
  ring

/-- `∂_x Γ^t_tx = -(g/c²)² / N²`. -/
theorem K_t_tx_deriv {g c x : ℝ} (hN : lapse g c x ≠ 0) :
    HasDerivAt (K_t_tx g c) (-(g / c ^ 2) ^ 2 / lapse g c x ^ 2) x := by
  have h := ((lapse_deriv g c x).inv hN).const_mul (g / c ^ 2)
  refine hd h (fun x => by pt [lapse, K_t_tx]) ?_
  field_simp

/-- **The curvature of Rindler's frame is zero.** `R^x_txt = ∂_x Γ^x_tt - Γ^x_tt Γ^t_xt = 0` and
`R^t_xtx = -∂_x Γ^t_tx - (Γ^t_tx)² = 0`: uniform "gravity" is a symbol without curvature. -/
theorem rindler_riemann_zero {g c x : ℝ} (hc : c ≠ 0) (hN : lapse g c x ≠ 0) :
    deriv (K_x_tt g c) x - K_x_tt g c x * K_t_tx g c x = 0
      ∧ -deriv (K_t_tx g c) x - K_t_tx g c x ^ 2 = 0 := by
  rw [(K_x_tt_deriv g c x).deriv, (K_t_tx_deriv hN).deriv]
  simp only [K_x_tt, K_t_tx]
  refine ⟨?_, ?_⟩ <;> field_simp <;> ring

/-- At the observer, `x = 0`, the symbol `Γ^x_tt` is the acceleration `g` itself. -/
theorem rindler_newton (g c : ℝ) : K_x_tt g c 0 = g := by
  simp [K_x_tt, lapse]

/-- **The horizon.** The lapse vanishes exactly at `x = -c² / g`. -/
theorem rindler_horizon {g c : ℝ} (x : ℝ) (hg : g ≠ 0) (hc : c ≠ 0) :
    lapse g c x = 0 ↔ x = -(c ^ 2 / g) := by
  simp only [lapse]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- **Clocks.** A clock at the height `h` runs faster than the clock at `x = 0` by the factor
`N(h) = 1 + g h / c²`. -/
theorem rindler_redshift (g c h : ℝ) : lapse g c h - lapse g c 0 = g * h / c ^ 2 := by
  simp [lapse]

/-- The first derivative of the free fall `N = N₀ / cosh s`, `s = g t / c`. -/
theorem freefall_deriv (N₀ s : ℝ) :
    HasDerivAt (fun u : ℝ => N₀ / cosh u) (-(N₀ * sinh s) / cosh s ^ 2) s := by
  have hc : cosh s ≠ 0 := (cosh_pos s).ne'
  have h := (hasDerivAt_const s N₀).div (Real.hasDerivAt_cosh s) hc
  refine hd h (fun x => by pt []) ?_
  ring

/-- The second derivative of the free fall. -/
theorem freefall_deriv2 (N₀ s : ℝ) :
    HasDerivAt (fun u : ℝ => -(N₀ * sinh u) / cosh u ^ 2)
      (N₀ * (2 * sinh s ^ 2 - cosh s ^ 2) / cosh s ^ 3) s := by
  have hc : cosh s ≠ 0 := (cosh_pos s).ne'
  have h := (((Real.hasDerivAt_sinh s).const_mul N₀).neg).div
    ((Real.hasDerivAt_cosh s).mul (Real.hasDerivAt_cosh s)) (mul_ne_zero hc hc)
  refine hd h (fun x => by pt []) ?_
  simp only [Pi.mul_apply, Pi.neg_apply]
  field_simp
  ring

/-- **Free fall in Rindler's frame.** A particle at rest in the inertial frame has
`N = N₀ / cosh s`, and this solves the geodesic equation with the coordinate time as the
parameter, `N'' = -N + 2 N'² / N` (the last term is there because `t` is not affine). -/
theorem rindler_freefall {N₀ : ℝ} (s : ℝ) (h0 : N₀ ≠ 0) :
    N₀ * (2 * sinh s ^ 2 - cosh s ^ 2) / cosh s ^ 3
      = -(N₀ / cosh s) + 2 * (-(N₀ * sinh s) / cosh s ^ 2) ^ 2 / (N₀ / cosh s) := by
  have hc : cosh s ≠ 0 := (cosh_pos s).ne'
  field_simp
  ring

/-- The observer `x = 0` of Rindler's frame moves on the hyperbola of `Lorentz.accel`. -/
theorem rindler_observer {a : ℝ} (ha : a ≠ 0) (τ : ℝ) :
    Lorentz.form (Lorentz.accel a τ) (Lorentz.accel a τ) = -(1 / a ^ 2) :=
  (Lorentz.accel_worldline ha τ).1

/-! ## 3. Schwarzschild -/

/-- `A(r) = 1 - rs / r`, so that the metric is `-A c² dt² + dr²/A + r² dΩ²`. -/
noncomputable def A (rs r : ℝ) : ℝ := 1 - rs / r

/-- `Γ^r_tt = ½ c² A A'` with `A' = rs / r²`. -/
noncomputable def S_r_tt (c rs r : ℝ) : ℝ := c ^ 2 * A rs r * (rs / (2 * r ^ 2))

/-- `A' = rs / r²`. -/
theorem A_deriv (rs : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (A rs) (rs / r ^ 2) r := by
  have h := ((hasDerivAt_inv hr).const_mul rs).const_sub 1
  refine hd h (fun x => by pt [A]) ?_
  field_simp

/-- `A'' = -2 rs / r³`. -/
theorem A_deriv2 (rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => rs / x ^ 2) (-(2 * rs) / r ^ 3) r := by
  have h := (hasDerivAt_const r rs).div ((hasDerivAt_id' r).mul (hasDerivAt_id' r)) (mul_ne_zero hr hr)
  refine hd h (fun x => by pt []) ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- **Newton's law in `Γ^r_tt`.** With `rs = 2 G M / c²` the symbol is
`(G M / r²)(1 - rs / r)`. -/
theorem schw_newton {c r : ℝ} (GM : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    S_r_tt c (2 * GM / c ^ 2) r = GM / r ^ 2 * A (2 * GM / c ^ 2) r := by
  simp only [S_r_tt]
  field_simp

/-- **A body at rest.** For it `(dt/dτ)² = 1/A`, and `d²r/dτ² = -Γ^r_tt (dt/dτ)² = -G M / r²`,
exactly Newton's value. -/
theorem schw_static_acceleration {c r : ℝ} (GM : ℝ) (hc : c ≠ 0) (hr : r ≠ 0)
    (hA : A (2 * GM / c ^ 2) r ≠ 0) :
    -(S_r_tt c (2 * GM / c ^ 2) r * (1 / A (2 * GM / c ^ 2) r)) = -(GM / r ^ 2) := by
  rw [schw_newton GM hc hr]
  generalize A (2 * GM / c ^ 2) r = a at hA ⊢
  field_simp

/-- `∂_r Γ^r_tt = c² (A'² / 2 + A A'' / 2)`. -/
theorem S_r_tt_deriv (c rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (S_r_tt c rs)
      (c ^ 2 * ((rs / r ^ 2) ^ 2 / 2 + A rs r * (-(2 * rs) / r ^ 3) / 2)) r := by
  have h := (((A_deriv rs hr).mul ((A_deriv2 rs hr).div_const 2)).const_mul (c ^ 2))
  refine hd h (fun x => by pt [A, S_r_tt]) ?_
  ring

/-- **The radial tidal component.**
`R^r_trt = ∂_r Γ^r_tt + Γ^r_tt (Γ^r_rr - Γ^t_tr) = -c² rs A / r³`, with
`Γ^t_tr = -Γ^r_rr = A' / (2A)`. -/
theorem schw_riemann_rtrt (c rs : ℝ) {r : ℝ} (hr : r ≠ 0) (hA : A rs r ≠ 0) :
    deriv (S_r_tt c rs) r
        + S_r_tt c rs r
          * (-(rs / r ^ 2 / (2 * A rs r)) - rs / r ^ 2 / (2 * A rs r))
      = -(c ^ 2 * rs * A rs r / r ^ 3) := by
  rw [(S_r_tt_deriv c rs hr).deriv]
  simp only [S_r_tt]
  field_simp
  ring

/-- **The transverse tidal component.** `R^θ_tθt = Γ^θ_θr Γ^r_tt = c² rs A / (2 r³)`. -/
theorem schw_riemann_ptpt (c rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    1 / r * S_r_tt c rs r = c ^ 2 * rs * A rs r / (2 * r ^ 3) := by
  simp only [S_r_tt]
  field_simp

/-- **In the frame of a static observer.** Dividing by `g_tt = -c² A` (and `g^rr g_rr = 1`) the
two components become `-2κ` and `+κ` with `κ = rs / (2 r³)`, as in `Schwarzschild.kretschmann`. -/
theorem schw_tidal_frame (c rs : ℝ) {r : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) (hA : A rs r ≠ 0) :
    -(c ^ 2 * rs * A rs r / r ^ 3) / (c ^ 2 * A rs r) = -(2 * (rs / (2 * r ^ 3)))
      ∧ c ^ 2 * rs * A rs r / (2 * r ^ 3) / (c ^ 2 * A rs r) = rs / (2 * r ^ 3) := by
  refine ⟨?_, ?_⟩ <;> field_simp

/-- `∂_θ cot θ = -1 / sin² θ`. -/
theorem cot_deriv {θ : ℝ} (h : sin θ ≠ 0) :
    HasDerivAt (fun x : ℝ => cos x / sin x) (-1 / sin θ ^ 2) θ := by
  have h1 := (Real.hasDerivAt_cos θ).div (Real.hasDerivAt_sin θ) h
  refine hd h1 (fun x => by pt []) ?_
  field_simp
  linear_combination sin_sq_add_cos_sq θ

/-- **The component `R_θθ` from the symbols, for any `A`.** With `Γ^r_θθ = -r A`,
`Γ^r_rr = -A'/(2A)`, `Γ^t_tr = A'/(2A)`, `Γ^θ_rθ = Γ^φ_rφ = 1/r`, `Γ^φ_θφ = cot θ`:
`R^r_θrθ = ∂_r Γ^r_θθ + Γ^r_rr Γ^r_θθ - Γ^r_θθ Γ^θ_rθ`, `R^t_θtθ = Γ^t_tr Γ^r_θθ`,
`R^φ_θφθ = -∂_θ cot θ - cot² θ + Γ^φ_φr Γ^r_θθ`, and their sum is `1 - A - r A'`. Here `a`, `a'`
are the values of `A`, `A'` at `r`, and `-(a + r a')` is the derivative of `-r A`. -/
theorem schw_ricci_theta {r a θ : ℝ} (a' : ℝ) (hr : r ≠ 0) (ha : a ≠ 0) (hθ : sin θ ≠ 0) :
    (-(a + r * a') + -(a' / (2 * a)) * -(r * a) - -(r * a) * (1 / r))
        + a' / (2 * a) * -(r * a)
        + (-deriv (fun x : ℝ => cos x / sin x) θ - (cos θ / sin θ) ^ 2 + 1 / r * -(r * a))
      = 1 - a - r * a' := by
  rw [(cot_deriv hθ).deriv]
  field_simp
  linear_combination (-2 : ℝ) * sin_sq_add_cos_sq θ

/-- The derivative of `-r A(r)` is `-(A + r A')`. -/
theorem rA_deriv (rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => -(x * A rs x)) (-(A rs r + r * (rs / r ^ 2))) r := by
  have h := ((hasDerivAt_id' r).mul (A_deriv rs hr)).neg
  refine hd h (fun x => by pt [A]) ?_
  simp

/-- **Schwarzschild's metric is Ricci-flat.** For `A = 1 - rs / r`, `A' = rs / r²`,
`A'' = -2 rs / r³` the three independent components
`R_tt = c² A (A''/2 + A'/r)`, `R_rr = -(A''/2 + A'/r)/A` and `R_θθ = 1 - A - r A'` vanish. -/
theorem schw_ricci_flat (c rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    c ^ 2 * A rs r * (-(2 * rs) / r ^ 3 / 2 + rs / r ^ 2 / r) = 0
      ∧ -(-(2 * rs) / r ^ 3 / 2 + rs / r ^ 2 / r) / A rs r = 0
      ∧ 1 - A rs r - r * (rs / r ^ 2) = 0 := by
  have h : -(2 * rs) / r ^ 3 / 2 + rs / r ^ 2 / r = 0 := by
    field_simp
    ring
  refine ⟨by rw [h]; ring, by rw [h]; simp, ?_⟩
  simp only [A]
  field_simp
  ring

/-- **The time component as a sum of tides.** `R_tt = R^r_trt + R^θ_tθt + R^φ_tφt`: the radial
stretch `-c² rs A / r³` is cancelled by the two squeezes `c² rs A / (2 r³)`. -/
theorem schw_ricci_tt (c rs r a : ℝ) :
    -(c ^ 2 * rs * a / r ^ 3) + 2 * (c ^ 2 * rs * a / (2 * r ^ 3)) = 0 := by
  ring

/-- **Kretschmann's scalar.** The six sectional curvatures `2κ, 2κ, -κ, -κ, -κ, -κ` with
`κ = G M / (c² r³)` give `48 G² M² / (c⁴ r⁶)`; this is `Schwarzschild.kretschmann` with
`rs = 2 G M / c²`. -/
theorem schw_kretschmann {c r : ℝ} (GM : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    4 * (2 * (2 * (2 * GM / c ^ 2 / (2 * r ^ 3))) ^ 2 + 4 * (2 * GM / c ^ 2 / (2 * r ^ 3)) ^ 2)
      = 48 * GM ^ 2 / (c ^ 4 * r ^ 6) := by
  rw [Schwarzschild.kretschmann hr]
  field_simp
  ring

/-- Kretschmann's scalar through the mean density `ρ` of a ball of the radius `r`,
`M = (4π/3) ρ r³`: at the surface `κ = (4π/3) G ρ / c²` does not depend on the size. -/
theorem schw_density {c r : ℝ} (G ρ : ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    G * (4 * π / 3 * ρ * r ^ 3) / (c ^ 2 * r ^ 3) = 4 * π / 3 * G * ρ / c ^ 2 := by
  field_simp

/-! ## 4. The flat expanding universe -/

/-- `∂_t Γ^t_xx` for `Γ^t_xx = a a' / c²`. -/
theorem flrw_Gtxx_deriv {a a' : ℝ → ℝ} {a1 a2 t : ℝ} (c : ℝ) (h1 : HasDerivAt a a1 t)
    (h2 : HasDerivAt a' a2 t) (h : a' t = a1) :
    HasDerivAt (fun s : ℝ => a s * a' s / c ^ 2) ((a1 ^ 2 + a t * a2) / c ^ 2) t := by
  have h3 := (h1.mul h2).div_const (c ^ 2)
  refine hd h3 (fun x => by pt []) ?_
  rw [h]
  ring

/-- `∂_t Γ^x_tx` for `Γ^x_tx = a' / a`. -/
theorem flrw_Gxtx_deriv {a a' : ℝ → ℝ} {a1 a2 t : ℝ} (h1 : HasDerivAt a a1 t)
    (h2 : HasDerivAt a' a2 t) (h : a' t = a1) (ha : a t ≠ 0) :
    HasDerivAt (fun s : ℝ => a' s / a s) (a2 / a t - (a1 / a t) ^ 2) t := by
  have h3 := h2.div h1 ha
  refine hd h3 (fun x => by pt []) ?_
  rw [h]
  field_simp

/-- **`R^t_xtx = ∂_t Γ^t_xx - Γ^t_xx Γ^x_tx = a a'' / c²`.** -/
theorem flrw_riemann_txtx {a a' : ℝ → ℝ} {a1 a2 t : ℝ} (c : ℝ) (h1 : HasDerivAt a a1 t)
    (h2 : HasDerivAt a' a2 t) (h : a' t = a1) (ha : a t ≠ 0) :
    deriv (fun s : ℝ => a s * a' s / c ^ 2) t - a t * a1 / c ^ 2 * (a1 / a t)
      = a t * a2 / c ^ 2 := by
  rw [(flrw_Gtxx_deriv c h1 h2 h).deriv]
  field_simp
  ring

/-- **`R^x_txt = -∂_t Γ^x_tx - (Γ^x_tx)² = -a'' / a`.** -/
theorem flrw_riemann_xtxt {a a' : ℝ → ℝ} {a1 a2 t : ℝ} (h1 : HasDerivAt a a1 t)
    (h2 : HasDerivAt a' a2 t) (h : a' t = a1) (ha : a t ≠ 0) :
    -deriv (fun s : ℝ => a' s / a s) t - (a1 / a t) ^ 2 = -(a2 / a t) := by
  rw [(flrw_Gxtx_deriv h1 h2 h ha).deriv]
  ring

/-- **`R_tt = -3 a'' / a`:** three equal components `R^x_txt`. -/
theorem flrw_ricci_tt (a a2 : ℝ) : 3 * -(a2 / a) = -(3 * a2 / a) := by
  ring

/-- **`R_xx = (a a'' + 2 a'²) / c²`:** `R^t_xtx` and twice `R^y_xyx = Γ^y_yt Γ^t_xx = a'²/c²`. -/
theorem flrw_ricci_xx {a c : ℝ} (a1 a2 : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    a * a2 / c ^ 2 + 2 * (a1 / a * (a * a1 / c ^ 2)) = (a * a2 + 2 * a1 ^ 2) / c ^ 2 := by
  field_simp

/-- **The scalar curvature** `g^tt R_tt + 3 g^xx R_xx = 6 (a''/a + a'²/a²) / c²`. -/
theorem flrw_scalar {a c : ℝ} (a1 a2 : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    -1 / c ^ 2 * -(3 * a2 / a) + 3 * (1 / a ^ 2 * ((a * a2 + 2 * a1 ^ 2) / c ^ 2))
      = 6 * (a2 / a + a1 ^ 2 / a ^ 2) / c ^ 2 := by
  field_simp
  ring

/-- **Einstein's tensor, time component:** `R_tt - ½ R g_tt = 3 a'² / a²`, with `g_tt = -c²`. -/
theorem flrw_einstein_tt {a c : ℝ} (a1 a2 : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    -(3 * a2 / a) - 1 / 2 * (6 * (a2 / a + a1 ^ 2 / a ^ 2) / c ^ 2) * -c ^ 2
      = 3 * a1 ^ 2 / a ^ 2 := by
  field_simp
  ring

/-- **Einstein's tensor, space component:** `R_xx - ½ R g_xx = -(2 a a'' + a'²) / c²`, with
`g_xx = a²`. -/
theorem flrw_einstein_xx {a c : ℝ} (a1 a2 : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (a * a2 + 2 * a1 ^ 2) / c ^ 2 - 1 / 2 * (6 * (a2 / a + a1 ^ 2 / a ^ 2) / c ^ 2) * a ^ 2
      = -(2 * a * a2 + a1 ^ 2) / c ^ 2 := by
  field_simp
  ring

/-- **Friedmann's equation.** Einstein's equation `G_tt = (8πG/c⁴) T_tt` with `G_tt = 3 H²` and
`T_tt = ρ c⁴` (dust of the mass density `ρ`, `u_t = -c²`) is `H² = 8πGρ/3`. -/
theorem friedmann {c : ℝ} (G ρ H : ℝ) (hc : c ≠ 0) :
    3 * H ^ 2 = 8 * π * G / c ^ 4 * (ρ * c ^ 4) ↔ H ^ 2 = 8 * π * G * ρ / 3 := by
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    field_simp
    linarith

/-- The matter era: `a = t^(2/3)` has `a' = (2/3) t^(2/3 - 1)`. -/
theorem matter_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => s ^ (2 / 3 : ℝ)) (2 / 3 * t ^ (2 / 3 - 1 : ℝ)) t :=
  Real.hasDerivAt_rpow_const (Or.inl ht.ne')

/-- The matter era: `a'' = (2/3)(2/3 - 1) t^(2/3 - 2)`. -/
theorem matter_deriv2 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => 2 / 3 * s ^ (2 / 3 - 1 : ℝ))
      (2 / 3 * ((2 / 3 - 1) * t ^ (2 / 3 - 1 - 1 : ℝ))) t :=
  (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (2 / 3)

/-- **Hubble's rate in the matter era:** `a'/a = 2 / (3t)`. -/
theorem matter_hubble {t : ℝ} (ht : 0 < t) :
    2 / 3 * t ^ (2 / 3 - 1 : ℝ) / t ^ (2 / 3 : ℝ) = 2 / (3 * t) := by
  have hp : (0 : ℝ) < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [Real.rpow_sub_one ht.ne']
  field_simp

/-- **The deceleration in the matter era:** `a''/a = -2 / (9 t²)`. -/
theorem matter_acceleration {t : ℝ} (ht : 0 < t) :
    2 / 3 * ((2 / 3 - 1) * t ^ (2 / 3 - 1 - 1 : ℝ)) / t ^ (2 / 3 : ℝ) = -2 / (9 * t ^ 2) := by
  have hp : (0 : ℝ) < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [Real.rpow_sub_one ht.ne', Real.rpow_sub_one ht.ne']
  field_simp
  ring

/-- **Dust has no pressure.** With `H = 2/(3t)` and `a''/a = -2/(9t²)` the space component of
Einstein's tensor vanishes: `2 a''/a + H² = 0`. -/
theorem matter_pressure_zero {t : ℝ} (ht : t ≠ 0) :
    2 * (-2 / (9 * t ^ 2)) + (2 / (3 * t)) ^ 2 = 0 := by
  field_simp
  ring

/-- **The density of the matter era:** `ρ = 3 H² / (8πG) = 1 / (6πG t²)`. -/
theorem matter_density {G t : ℝ} (hG : G ≠ 0) (ht : t ≠ 0) :
    3 * (2 / (3 * t)) ^ 2 / (8 * π * G) = 1 / (6 * π * G * t ^ 2) := by
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **The scalar curvature of the matter era:** `6 (a''/a + H²) / c² = 4 / (3 c² t²)`. -/
theorem matter_scalar {c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) :
    6 * (-2 / (9 * t ^ 2) + (2 / (3 * t)) ^ 2) / c ^ 2 = 4 / (3 * c ^ 2 * t ^ 2) := by
  field_simp
  ring

/-! ## 5. A gravitational wave -/

/-- `∂_t Γ^x_tx` for `Γ^x_tx = P' / (2P)`, the metric being `-c² dt² + P dx² + Q dy² + dz²`. -/
theorem wave_G_deriv {P P' : ℝ → ℝ} {p1 p2 t : ℝ} (h1 : HasDerivAt P p1 t)
    (h2 : HasDerivAt P' p2 t) (h : P' t = p1) (hP : P t ≠ 0) :
    HasDerivAt (fun s : ℝ => P' s / (2 * P s)) (p2 / (2 * P t) - p1 ^ 2 / (2 * P t ^ 2)) t := by
  have h3 := h2.div (h1.const_mul 2) (mul_ne_zero two_ne_zero hP)
  refine hd h3 (fun x => by pt []) ?_
  rw [h]
  field_simp

/-- **The exact component.** `R_xtxt = g_xx R^x_txt = P (-∂_t Γ^x_tx - (Γ^x_tx)²)
= -P''/2 + P'²/(4P)`. -/
theorem wave_riemann_txtx {P P' : ℝ → ℝ} {p1 p2 t : ℝ} (h1 : HasDerivAt P p1 t)
    (h2 : HasDerivAt P' p2 t) (h : P' t = p1) (hP : P t ≠ 0) :
    P t * (-deriv (fun s : ℝ => P' s / (2 * P s)) t - (p1 / (2 * P t)) ^ 2)
      = -p2 / 2 + p1 ^ 2 / (4 * P t) := by
  rw [(wave_G_deriv h1 h2 h hP).deriv]
  field_simp
  ring

/-- **The linear part is `-ḧ/2`.** For `P = 1 + h` with `|h| ≤ 1/2` the exact component differs
from `-ḧ/2` by at most `ḣ²/2`, a term of the second order in the wave. -/
theorem wave_riemann_linear {h h1 h2 : ℝ} (hh : |h| ≤ 1 / 2) :
    |(-h2 / 2 + h1 ^ 2 / (4 * (1 + h))) - -h2 / 2| ≤ h1 ^ 2 / 2 := by
  have hpos : 0 < 1 + h := by linarith [(abs_le.mp hh).1]
  have e : (-h2 / 2 + h1 ^ 2 / (4 * (1 + h))) - -h2 / 2 = h1 ^ 2 / (4 * (1 + h)) := by ring
  rw [e, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg h1, (abs_le.mp hh).1]

/-- **The vacuum equation to the first order.** With `P = 1 + h` and `Q = 1 - h` the component
`R_tt = R^x_txt + R^y_tyt` has no term of the first order: it equals
`h ḧ/(1 - h²) + ḣ² (1 + h²) / (2 (1 - h²)²)`. -/
theorem wave_ricci_tt {h : ℝ} (h1 h2 : ℝ) (hp : 1 + h ≠ 0) (hm : 1 - h ≠ 0) :
    (-h2 / 2 + h1 ^ 2 / (4 * (1 + h))) / (1 + h) + (h2 / 2 + h1 ^ 2 / (4 * (1 - h))) / (1 - h)
      = h * h2 / (1 - h ^ 2) + h1 ^ 2 * (1 + h ^ 2) / (2 * (1 - h ^ 2) ^ 2) := by
  have e : (1 : ℝ) - h ^ 2 = (1 + h) * (1 - h) := by ring
  rw [e]
  field_simp
  ring

/-- The profile of a plane wave, `h = ε sin (Ω (t - z/c))`. -/
noncomputable def hw (ε Ω c t z : ℝ) : ℝ := ε * sin (Ω * (t - z / c))

/-- `∂_t h = ε Ω cos (Ω (t - z/c))`. -/
theorem hw_dt (ε Ω c t z : ℝ) :
    HasDerivAt (fun s : ℝ => hw ε Ω c s z) (ε * Ω * cos (Ω * (t - z / c))) t := by
  have hl : HasDerivAt (fun s : ℝ => Ω * (s - z / c)) Ω t := by
    simpa using ((hasDerivAt_id' t).sub_const (z / c)).const_mul Ω
  have h := ((Real.hasDerivAt_sin (Ω * (t - z / c))).comp t hl).const_mul ε
  refine hd h (fun x => by pt [hw]) ?_
  ring

/-- `∂_t² h = -Ω² h`. -/
theorem hw_dt2 (ε Ω c t z : ℝ) :
    HasDerivAt (fun s : ℝ => ε * Ω * cos (Ω * (s - z / c))) (-(Ω ^ 2 * hw ε Ω c t z)) t := by
  have hl : HasDerivAt (fun s : ℝ => Ω * (s - z / c)) Ω t := by
    simpa using ((hasDerivAt_id' t).sub_const (z / c)).const_mul Ω
  have h := ((Real.hasDerivAt_cos (Ω * (t - z / c))).comp t hl).const_mul (ε * Ω)
  refine hd h (fun x => by pt [hw]) ?_
  simp only [hw]
  ring

/-- `∂_z h = -(ε Ω / c) cos (Ω (t - z/c))`. -/
theorem hw_dz (ε Ω c t z : ℝ) :
    HasDerivAt (fun y : ℝ => hw ε Ω c t y) (-(ε * Ω / c * cos (Ω * (t - z / c)))) z := by
  have hl : HasDerivAt (fun y : ℝ => Ω * (t - y / c)) (-(Ω / c)) z := by
    have h0 := (((hasDerivAt_id' z).div_const c).const_sub t).const_mul Ω
    refine hd h0 (fun x => by pt [hw]) ?_
    ring
  have h := ((Real.hasDerivAt_sin (Ω * (t - z / c))).comp z hl).const_mul ε
  refine hd h (fun x => by pt [hw]) ?_
  ring

/-- `∂_z² h = -(Ω/c)² h`. -/
theorem hw_dz2 (ε Ω c t z : ℝ) :
    HasDerivAt (fun y : ℝ => -(ε * Ω / c * cos (Ω * (t - y / c))))
      (-((Ω / c) ^ 2 * hw ε Ω c t z)) z := by
  have hl : HasDerivAt (fun y : ℝ => Ω * (t - y / c)) (-(Ω / c)) z := by
    have h0 := (((hasDerivAt_id' z).div_const c).const_sub t).const_mul Ω
    refine hd h0 (fun x => by pt [hw]) ?_
    ring
  have h := (((Real.hasDerivAt_cos (Ω * (t - z / c))).comp z hl).const_mul (ε * Ω / c)).neg
  refine hd h (fun x => by pt [hw]) ?_
  simp only [hw]
  ring

/-- **The wave equation.** The profile satisfies `∂_t² h = c² ∂_z² h`: it moves with the speed of
light. -/
theorem wave_equation {c : ℝ} (ε Ω t z : ℝ) (hc : c ≠ 0) :
    -(Ω ^ 2 * hw ε Ω c t z) = c ^ 2 * -((Ω / c) ^ 2 * hw ε Ω c t z) := by
  field_simp

/-- **Two free particles.** If their distance is `ξ = L (1 + h/2)`, then `ξ'' = ½ ḧ L`: this is
the equation of geodesic deviation `ξ'' = -R^x_txt ξ` with `R^x_txt = -ḧ/2`, to the first order. -/
theorem wave_deviation {h h' : ℝ → ℝ} {h1 h2 t : ℝ} (L : ℝ) (d1 : HasDerivAt h h1 t)
    (d2 : HasDerivAt h' h2 t) :
    HasDerivAt (fun s : ℝ => L * (1 + h s / 2)) (L * h1 / 2) t
      ∧ HasDerivAt (fun s : ℝ => L * h' s / 2) (-(-h2 / 2) * L) t := by
  constructor
  · have e := ((d1.div_const 2).const_add 1).const_mul L
    refine hd e (fun x => by pt []) ?_
    ring
  · have e := (d2.const_mul L).div_const 2
    refine hd e (fun x => by pt []) ?_
    ring

/-- **The proper length of an arm.** The length `√(1 + h) L` of an arm along `x` lies between
`(1 + h/2 - h²/2) L` and `(1 + h/2) L` for `|h| ≤ 1/2`. -/
theorem wave_length {h : ℝ} (hh : |h| ≤ 1 / 2) :
    1 + h / 2 - h ^ 2 / 2 ≤ √(1 + h) ∧ √(1 + h) ≤ 1 + h / 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  constructor
  · have h0 : 0 ≤ 1 + h / 2 - h ^ 2 / 2 := by nlinarith
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg h, sq_nonneg (h - 1), mul_nonneg (sq_nonneg h) (sq_nonneg h)]
  · have h0 : 0 ≤ 1 + h / 2 := by linarith
    rw [← Real.sqrt_sq h0]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg h]

end TensorExamples
