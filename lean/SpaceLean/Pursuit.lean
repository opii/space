import Mathlib
import SpaceLean.ForceCurvature
import SpaceLean.HyperbolicQuantum
import SpaceLean.Epicycles

/-!
# The tractrix, the pseudosphere and pursuit (lesson `pursuit_geometry`)

* **The tractrix.** A watch dragged on a leash of the length `a` by a hand that moves along the
  `x`-axis runs along `(a (t - tanh t), a / cosh t)`, with the hand at `(a t, 0)`. The file checks
  the leash (`tractrix_leash`), the arc length `s = a log (cosh t)` with the distance to the axis
  `a e^{-s/a}` (`tractrix_arclength`), the lag of the watch behind the hand (`tractrix_lag`), the
  frame (`tractrix_frame`) and the centres of curvature, which lie on the catenary
  `y = a cosh (x / a)` (`tractrix_evolute`).
* **The pseudosphere.** With the profile `r(s) = a e^{-s/a}` the number `-r''/r` is `-1/a²`
  (`profile_curvature`), the parallels have the geodesic curvature `1/a`
  (`parallel_geodesic_curvature`), the coordinate `v = e^{s/a}` turns the metric into
  `a² (du² + dv²) / v²` (`halfplane_coordinates`), whose curvature is again `-1/a²` by the formula
  of a conformal metric (`halfplane_curvature`), and one horn has the area `2π a²` (`horn_area`).
* **The first variation of the distance** in a Euclidean space: a wolf that runs straight at the
  rabbit closes the gap at the rate `w - ⟨r', e⟩ ≥ w - ‖r'‖` (`gap_rate`, `gap_rate_le`).
* **The curve of pursuit** of Bouguer: the slope `slope k ξ` in the variable `ξ = 1 - x/d`, its
  equation (`slope_ode`), the height (`height_deriv`) and the capture after the run
  `d k / (k² - 1)` (`height_capture`).
* **The chase in the hyperbolic plane.** The hypotenuse of a right triangle exceeds a leg by at
  least `log (cosh d)` (`detour_ge`), while in the Euclidean plane the excess tends to zero
  (`euclid_detour`); so no strategy catches the rabbit before it has run `log (cosh d) / (k - 1)`
  (`chase_lower`); running abreast at the distance `d` costs the factor `cosh d` (`abreast`), and
  the cone of the directions that meet a line closes like `cos Π(d) = tanh d` (`aim_cone`).

That the Gaussian curvature of a surface of revolution is `-r''/r`, that the geodesics of the
half-plane are the vertical lines and the half-circles centred on its edge, and the first variation
of the distance on a curved surface are cited on the page; Mathlib has no curvature of a surface
and no geodesics yet.
-/

open Real MeasureTheory Set

namespace Pursuit

/-! ## The tractrix -/

/-- The tractrix of the leash `a` along the `x`-axis: the abscissa, with the hand at `a t`. -/
noncomputable def tracX (a t : ℝ) : ℝ := a * (t - tanh t)

/-- The tractrix: the distance to the axis. -/
noncomputable def tracY (a t : ℝ) : ℝ := a / cosh t

/-- The derivative of `tanh` is `1 / cosh²`. -/
theorem hasDerivAt_tanh (t : ℝ) : HasDerivAt tanh (1 / cosh t * (1 / cosh t)) t := by
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  have h := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) hc
  have e : tanh = fun x => sinh x / cosh x := funext tanh_eq_sinh_div_cosh
  rw [e]
  convert h using 1
  have := cosh_sq t
  field_simp
  linarith

/-- The derivative of `1 / cosh` is `-tanh / cosh`. -/
theorem hasDerivAt_sech (t : ℝ) : HasDerivAt (fun x => 1 / cosh x) (-(1 / cosh t) * tanh t) t := by
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  have h := (hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_cosh t) hc
  convert h using 1
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- **The velocity** of the tractrix is `a tanh t` times the unit vector `(tanh t, -1 / cosh t)`. -/
theorem tractrix_velocity (a t : ℝ) :
    HasDerivAt (tracX a) (a * tanh t * tanh t) t ∧
      HasDerivAt (tracY a) (a * tanh t * (-(1 / cosh t))) t := by
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  constructor
  · have h := ((hasDerivAt_id t).sub (hasDerivAt_tanh t)).const_mul a
    have e : tracX a = fun x => a * (id x - tanh x) := rfl
    rw [e]
    convert h using 1
    have h1 : tanh t ^ 2 + (1 / cosh t) ^ 2 = 1 := by
      rw [tanh_eq_sinh_div_cosh]
      have := cosh_sq t
      field_simp
      linarith
    linear_combination a * h1
  · have h := (hasDerivAt_sech t).const_mul a
    have e : tracY a = fun x => a * (1 / cosh x) := by
      funext x
      simp [tracY, div_eq_mul_inv]
    rw [e]
    convert h using 1
    ring

/-- **The leash.** The vector `(tanh t, -1 / cosh t)` has the length one, and the point at the
distance `a` along it from the watch is the hand, `(a t, 0)`. -/
theorem tractrix_leash (a t : ℝ) :
    tanh t ^ 2 + (1 / cosh t) ^ 2 = 1 ∧ tracX a t + a * tanh t = a * t
      ∧ tracY a t + a * (-(1 / cosh t)) = 0 := by
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [tanh_eq_sinh_div_cosh]
    have := cosh_sq t
    field_simp
    linarith
  · simp only [tracX]
    ring
  · simp only [tracY]
    ring

/-- **The arc length** `s = a log (cosh t)` has the derivative `a tanh t`, the speed, and the
distance to the axis is `a e^{-s/a}`. -/
theorem tractrix_arclength (a t : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => a * log (cosh x)) (a * tanh t) t
      ∧ tracY a t = a * exp (-(a * log (cosh t)) / a) := by
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  constructor
  · have h := ((hasDerivAt_cosh t).log hc).const_mul a
    convert h using 1
    rw [tanh_eq_sinh_div_cosh]
  · have e : -(a * log (cosh t)) / a = -log (cosh t) := by
      field_simp
    rw [e, exp_neg, exp_log (cosh_pos t), tracY]
    ring

/-- **The lag.** The hand has travelled `a t` and the watch `a log (cosh t)`; the difference stays
below `a log 2`. -/
theorem tractrix_lag (t : ℝ) : t - log (cosh t) < log 2 := by
  have h : exp t / 2 < cosh t := by
    rw [cosh_eq]
    have := exp_pos (-t)
    linarith
  have h2 : log (exp t / 2) < log (cosh t) := log_lt_log (by positivity) h
  rw [log_div (exp_pos t).ne' two_ne_zero, log_exp] at h2
  linarith

/-- **The frame.** The unit tangent `(tanh t, -1 / cosh t)` turns at the rate `1 / cosh t` towards
the normal `(1 / cosh t, tanh t)`; divided by the speed `a tanh t`, this is the curvature
`1 / (a sinh t)`. -/
theorem tractrix_frame (t : ℝ) :
    HasDerivAt tanh (1 / cosh t * (1 / cosh t)) t
      ∧ HasDerivAt (fun x => -(1 / cosh x)) (1 / cosh t * tanh t) t := by
  refine ⟨hasDerivAt_tanh t, ?_⟩
  have h := (hasDerivAt_sech t).neg
  convert h using 1
  ring

/-- **The evolute is the catenary.** The centre of curvature, at the distance `a sinh t` along the
normal `(1 / cosh t, tanh t)`, is the point `(a t, a cosh t)`. -/
theorem tractrix_evolute (a t : ℝ) :
    tracX a t + a * sinh t * (1 / cosh t) = a * t
      ∧ tracY a t + a * sinh t * tanh t = a * cosh t := by
  have hc : cosh t ≠ 0 := (cosh_pos t).ne'
  constructor
  · simp only [tracX]
    rw [tanh_eq_sinh_div_cosh]
    field_simp
    ring
  · simp only [tracY]
    rw [tanh_eq_sinh_div_cosh]
    have := cosh_sq t
    field_simp
    rw [this]
    ring

/-! ## The pseudosphere -/

/-- **The profile.** In the arc length the radius of the parallel is `r(s) = a e^{-s/a}`; its
derivatives are `r' = -e^{-s/a}` and `r'' = e^{-s/a} / a`, so `-r''/r = -1/a²`. -/
theorem profile_curvature (a s : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun x => a * exp (-x / a)) (-exp (-s / a)) s
      ∧ HasDerivAt (fun x => -exp (-x / a)) (exp (-s / a) / a) s
      ∧ -(exp (-s / a) / a) / (a * exp (-s / a)) = -1 / a ^ 2 := by
  have hin : HasDerivAt (fun x : ℝ => -x / a) (-1 / a) s :=
    ((hasDerivAt_id' s).neg).div_const a
  have hexp : HasDerivAt (fun x : ℝ => exp (-x / a)) (exp (-s / a) * (-1 / a)) s := hin.exp
  refine ⟨?_, ?_, ?_⟩
  · have h := hexp.const_mul a
    convert h using 1
    field_simp
  · have h := hexp.neg
    convert h using 1
    field_simp
  · have he : exp (-s / a) ≠ 0 := (exp_pos _).ne'
    field_simp

/-- The principal curvatures of the pseudosphere, `-1 / (a sinh t)` along the meridian and
`sinh t / a` along the parallel, have the product `-1/a²`. -/
theorem principal_product (a t : ℝ) (ha : a ≠ 0) (ht : sinh t ≠ 0) :
    -(1 / (a * sinh t)) * (sinh t / a) = -1 / a ^ 2 := by
  field_simp

/-- **Every parallel is a horocycle**: its geodesic curvature `|r'| / r` is `1/a`. -/
theorem parallel_geodesic_curvature (a s : ℝ) (ha : a ≠ 0) :
    exp (-s / a) / (a * exp (-s / a)) = 1 / a := by
  have he : exp (-s / a) ≠ 0 := (exp_pos _).ne'
  field_simp

/-- **The half-plane.** With `v = e^{s/a}` one has `dv = (v / a) ds` and `r = a / v`, so the metric
`ds² + r² dθ²` is `a² (dθ² + dv²) / v²`. -/
theorem halfplane_coordinates (a s : ℝ) :
    HasDerivAt (fun x => exp (x / a)) (exp (s / a) / a) s
      ∧ a * exp (-s / a) = a / exp (s / a) := by
  constructor
  · have hin : HasDerivAt (fun x : ℝ => x / a) (1 / a) s := (hasDerivAt_id' s).div_const a
    have h := hin.exp
    convert h using 1
    ring
  · rw [neg_div, exp_neg]
    ring

/-- The metric `a² (du² + dv²) / v²` has the curvature `-1/a²`, by the formula of a conformal
metric of RP `conformal-curvature`. -/
theorem halfplane_curvature (a v : ℝ) (ha : a ≠ 0) (hv : v ≠ 0) :
    ForceCurvature.gaussCurvConformal (a ^ 2 / v ^ 2)
        0 (-2 * a ^ 2 / v ^ 3) 0 (6 * a ^ 2 / v ^ 4)
      = -1 / a ^ 2 := by
  unfold ForceCurvature.gaussCurvConformal
  field_simp
  ring

/-- **The area of one horn** is `2π a²`: the integral of the lengths `2π a e^{-s/a}` of the
parallels. -/
theorem horn_area (a : ℝ) (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), 2 * π * (a * exp (-s / a)) = 2 * π * a ^ 2 := by
  have h := integral_exp_mul_Ioi (a := -1 / a) (by
    have : 0 < 1 / a := one_div_pos.mpr ha
    have e : -1 / a = -(1 / a) := by ring
    rw [e]
    linarith) 0
  have e : (fun s : ℝ => 2 * π * (a * exp (-s / a))) = fun s => 2 * π * a * exp (-1 / a * s) := by
    funext s
    have : -s / a = -1 / a * s := by ring
    rw [this]
    ring
  rw [e, integral_const_mul, h]
  simp only [mul_zero, exp_zero]
  field_simp

/-- A geodesic that leaves the rim `v = 1` under the angle `β` with it is the half-circle of the
radius `1 / cos β`; it climbs to `v = 1 / cos β` and returns to the rim after the turn
`2 tan β` about the axis. -/
theorem geodesic_turn (β : ℝ) (h0 : 0 ≤ β) (h1 : β < π / 2) :
    sqrt ((1 / cos β) ^ 2 - 1) = tan β := by
  have hc : 0 < cos β := cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [pi_pos])
  have ht : 0 ≤ tan β := by
    rw [tan_eq_sin_div_cos]
    exact div_nonneg hs hc.le
  have e : (1 / cos β) ^ 2 - 1 = tan β ^ 2 := by
    rw [tan_eq_sin_div_cos]
    have := sin_sq_add_cos_sq β
    field_simp
    linarith
  rw [e, sqrt_sq ht]

/-! ## The first variation of the distance -/

/-- **The rate of the gap.** Let `e` be the unit vector from the wolf to the rabbit. If the rabbit
moves with the velocity `r'` and the wolf with the velocity `w e`, straight at the rabbit, the gap
changes at the rate `⟨r' - w e, e⟩ = ⟨r', e⟩ - w`: only the component of the rabbit's velocity along
the line of sight opens it. -/
theorem gap_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e r' : E) (w : ℝ)
    (he : ‖e‖ = 1) : inner ℝ (r' - w • e) e = inner ℝ r' e - w := by
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
  ring

/-- The gap closes at least at the rate `w - ‖r'‖`: a faster wolf always arrives. -/
theorem gap_rate_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e r' : E) (w : ℝ) (he : ‖e‖ = 1) : inner ℝ (r' - w • e) e ≤ ‖r'‖ - w := by
  rw [gap_rate e r' w he]
  have h := real_inner_le_norm r' e
  rw [he, mul_one] at h
  linarith

/-! ## The curve of pursuit -/

/-- The slope of the wolf's path, in the variable `ξ = 1 - x/d`; `k` is the ratio of the speed of
the wolf to the speed of the rabbit. -/
noncomputable def slope (k ξ : ℝ) : ℝ := (ξ ^ (-1 / k) - ξ ^ (1 / k)) / 2

/-- `1 + slope² = ((ξ^{-1/k} + ξ^{1/k}) / 2)²`: the wolf's speed along its path. -/
theorem slope_speed (k ξ : ℝ) (hξ : 0 < ξ) :
    1 + slope k ξ ^ 2 = ((ξ ^ (-1 / k) + ξ ^ (1 / k)) / 2) ^ 2 := by
  have h : ξ ^ (-1 / k) * ξ ^ (1 / k) = 1 := by
    rw [← rpow_add hξ]
    have : -1 / k + 1 / k = 0 := by ring
    rw [this, rpow_zero]
  unfold slope
  linear_combination (-1 : ℝ) * h

/-- **The equation of pursuit** `(d - x) y'' = √(1 + y'²) / k`, written in `ξ`:
the derivative of the slope is `-(ξ^{-1/k} + ξ^{1/k}) / (2 k ξ)`. -/
theorem slope_ode (k ξ : ℝ) (hk : k ≠ 0) (hξ : 0 < ξ) :
    HasDerivAt (slope k) (-(ξ ^ (-1 / k) + ξ ^ (1 / k)) / (2 * k * ξ)) ξ := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ (-1 / k)) (-1 / k * ξ ^ (-1 / k - 1)) ξ :=
    hasDerivAt_rpow_const (Or.inl hξ.ne')
  have h2 : HasDerivAt (fun x : ℝ => x ^ (1 / k)) (1 / k * ξ ^ (1 / k - 1)) ξ :=
    hasDerivAt_rpow_const (Or.inl hξ.ne')
  have h := (h1.sub h2).div_const 2
  have e : slope k = fun x => (x ^ (-1 / k) - x ^ (1 / k)) / 2 := rfl
  rw [e]
  convert h using 1
  rw [rpow_sub_one hξ.ne', rpow_sub_one hξ.ne']
  field_simp
  ring

/-- The height of the wolf's path above its start, as a function of `ξ = 1 - x/d`. -/
noncomputable def height (d k ξ : ℝ) : ℝ :=
  d / 2 * ((1 - ξ ^ (1 - 1 / k)) / (1 - 1 / k) - (1 - ξ ^ (1 + 1 / k)) / (1 + 1 / k))

/-- The height has the slope `slope k ξ` with respect to `x = d (1 - ξ)`: its derivative in `ξ`
is `-d · slope`. -/
theorem height_deriv (d k ξ : ℝ) (hk : 1 < k) (hξ : 0 < ξ) :
    HasDerivAt (height d k) (-d * slope k ξ) ξ := by
  have hk0 : k ≠ 0 := by positivity
  have hm : (1 : ℝ) - 1 / k ≠ 0 := by
    have : 1 / k < 1 := by rw [div_lt_one (by positivity)]; exact hk
    linarith
  have hp : (1 : ℝ) + 1 / k ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x ^ (1 - 1 / k)) ((1 - 1 / k) * ξ ^ (1 - 1 / k - 1)) ξ :=
    hasDerivAt_rpow_const (Or.inl hξ.ne')
  have h2 : HasDerivAt (fun x : ℝ => x ^ (1 + 1 / k)) ((1 + 1 / k) * ξ ^ (1 + 1 / k - 1)) ξ :=
    hasDerivAt_rpow_const (Or.inl hξ.ne')
  have h := ((((hasDerivAt_const ξ (1 : ℝ)).sub h1).div_const (1 - 1 / k)).sub
    (((hasDerivAt_const ξ (1 : ℝ)).sub h2).div_const (1 + 1 / k))).const_mul (d / 2)
  have e : height d k = fun x =>
      d / 2 * ((1 - x ^ (1 - 1 / k)) / (1 - 1 / k) - (1 - x ^ (1 + 1 / k)) / (1 + 1 / k)) := rfl
  rw [e]
  convert h using 1
  have e1 : (1 : ℝ) - 1 / k - 1 = -1 / k := by ring
  have e2 : (1 : ℝ) + 1 / k - 1 = 1 / k := by ring
  rw [e1, e2]
  unfold slope
  field_simp
  ring

/-- **The capture.** The path starts at the height zero (`ξ = 1`) and reaches the rabbit's line
(`ξ = 0`) at the height `d k / (k² - 1)`: that is how far the rabbit runs. -/
theorem height_capture (d k : ℝ) (hk : 1 < k) :
    height d k 1 = 0 ∧ height d k 0 = d * k / (k ^ 2 - 1) := by
  have hk0 : k ≠ 0 := by positivity
  have hlt : 1 / k < 1 := by rw [div_lt_one (by positivity)]; exact hk
  have hm : (1 : ℝ) - 1 / k ≠ 0 := by linarith
  have hp : (1 : ℝ) + 1 / k ≠ 0 := by positivity
  have hk2 : k ^ 2 - 1 ≠ 0 := by nlinarith
  constructor
  · simp [height]
  · have z1 : (0 : ℝ) ^ (1 - 1 / k) = 0 := zero_rpow hm
    have z2 : (0 : ℝ) ^ (1 + 1 / k) = 0 := zero_rpow hp
    simp only [height, z1, z2, sub_zero]
    have hkm : k - 1 ≠ 0 := by linarith
    have hkp : k + 1 ≠ 0 := by linarith
    field_simp
    ring

/-- The distance between the wolf and the rabbit is `(d/2) (ξ^{1 - 1/k} + ξ^{1 + 1/k})`; for
equal speeds it is `(d/2) (1 + ξ²)`, which tends to `d/2` and not to zero. -/
theorem equal_speed_gap (d ξ : ℝ) (hξ : 0 < ξ) :
    d * ξ * ((ξ ^ (-1 / (1 : ℝ)) + ξ ^ (1 / (1 : ℝ))) / 2) = d / 2 * (1 + ξ ^ 2) := by
  have e1 : (-1 / (1 : ℝ)) = -1 := by norm_num
  have e2 : (1 / (1 : ℝ)) = 1 := by norm_num
  rw [e1, e2, rpow_neg_one, rpow_one]
  field_simp

/-! ## The chase in the hyperbolic plane -/

/-- **A side step is never forgiven.** In a right triangle of the hyperbolic plane with the legs
`d` and `h` and the hypotenuse `ρ`, `cosh ρ = cosh d · cosh h`, the hypotenuse exceeds the leg `h`
by at least `log (cosh d)`. -/
theorem detour_ge {d h ρ : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hp : cosh ρ = cosh d * cosh h) :
    h + log (cosh d) ≤ ρ := by
  have hC : 1 ≤ cosh d := one_le_cosh d
  have hCpos : 0 < cosh d := cosh_pos d
  have hc : 0 ≤ log (cosh d) := log_nonneg hC
  have key : cosh (h + log (cosh d)) ≤ cosh ρ := by
    rw [hp, cosh_eq (h + log (cosh d)), exp_add, neg_add, exp_add, exp_log hCpos, exp_neg (log _),
      exp_log hCpos, cosh_eq h]
    have hes : exp (-h) ≤ exp h := exp_le_exp.mpr (by linarith)
    have hinv : (cosh d)⁻¹ ≤ cosh d := by
      have h1 : (cosh d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
      linarith
    have hpos : 0 < exp (-h) := exp_pos _
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hinv)]
  have habs := cosh_le_cosh.mp key
  rw [abs_of_nonneg (by linarith), abs_of_nonneg hρ] at habs
  exact habs

/-- The hypotenuse is at most the sum of the legs. -/
theorem detour_le {d h ρ : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hp : cosh ρ = cosh d * cosh h) : ρ ≤ h + d := by
  have key : cosh ρ ≤ cosh (h + d) := by
    rw [hp, cosh_add]
    have h1 : 0 ≤ sinh h := sinh_nonneg_iff.mpr hh
    have h2 : 0 ≤ sinh d := sinh_nonneg_iff.mpr hd
    nlinarith [mul_nonneg h1 h2]
  have habs := cosh_le_cosh.mp key
  rw [abs_of_nonneg hρ, abs_of_nonneg (by linarith)] at habs
  exact habs

/-- In the Euclidean plane the same excess, `√(d² + h²) - h`, is at most `d² / (2h)` and tends to
zero. -/
theorem euclid_detour {d h : ℝ} (hh : 0 < h) : sqrt (d ^ 2 + h ^ 2) - h ≤ d ^ 2 / (2 * h) := by
  have key : sqrt (d ^ 2 + h ^ 2) ≤ h + d ^ 2 / (2 * h) := by
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e : (h + d ^ 2 / (2 * h)) ^ 2 = d ^ 2 + h ^ 2 + (d ^ 2 / (2 * h)) ^ 2 := by
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (d ^ 2 / (2 * h))]
  linarith

/-- **No strategy beats the side step.** If a path of the length `ρ ≤ k h` brings the wolf to the
point that the rabbit reaches after the run `h`, then `(k - 1) h ≥ log (cosh d)`: the rabbit has run
at least `log (cosh d) / (k - 1)`. -/
theorem chase_lower {d h ρ k : ℝ} (hh : 0 ≤ h) (hρ : 0 ≤ ρ)
    (hp : cosh ρ = cosh d * cosh h) (hk : ρ ≤ k * h) :
    log (cosh d) ≤ (k - 1) * h := by
  have := detour_ge hh hρ hp
  linarith

/-- The straight run of a wolf twice as fast: `cosh (2h) = cosh d · cosh h` reads
`2 x² - 1 = c x` for `x = cosh h`, `c = cosh d`, and `x = (c + √(c² + 8)) / 4` solves it. -/
theorem straight_run_two (c : ℝ) :
    2 * ((c + sqrt (c ^ 2 + 8)) / 4) ^ 2 - 1 = c * ((c + sqrt (c ^ 2 + 8)) / 4) := by
  have h : sqrt (c ^ 2 + 8) ^ 2 = c ^ 2 + 8 := sq_sqrt (by positivity)
  linear_combination (1 / 8 : ℝ) * h

/-- **Running abreast costs `cosh d`.** The curve at the distance `d` from a line, in the
hyperboloid model of `Epicycles.lean`, is run at the speed `cosh d` when its foot on the line
runs at the speed one. -/
theorem abreast (d a : ℝ) :
    HasDerivAt (fun t => Epicycles.equiPt d t) (cosh d • Epicycles.equiTan a) a :=
  (Epicycles.equi_frenet d a).1

/-- **The cone of interception.** A straight run from the distance `d` meets the line only inside
Lobachevsky's angle `Π(d)` on either side of the perpendicular, and `cos Π(d) = tanh d`. -/
theorem aim_cone (d : ℝ) : cos (HyperbolicQuantum.lobachevsky d) = tanh d :=
  HyperbolicQuantum.cos_lobachevsky d

end Pursuit
