import Mathlib

/-!
# Schwarzschild's solution: the vacuum equation, orbits, the perihelion and the bending of light (lesson `schwarzschild_kerr_relativity`)

* **The vacuum equation.** For the static metric `-A c² dt² + dr²/A + r² dΩ²` Einstein's vacuum
  equation reduces to `(r A)' = 1`. The function `A = 1 - rs / r` solves it (`vacuum_solves`), and
  every solution on `r > 0` has this form for one constant `rs` (`vacuum_unique`). In the
  coordinates of Eddington and Finkelstein the same form is regular at `A = 0`
  (`eddington_finkelstein`).
* **Orbits.** The radial energy equation of a geodesic is Newton's with one more term
  (`effective_potential`). In the units `r_s = c = 1` the potential is `V l x`; its derivative is
  `(x² - 2 l² x + 3 l²) / (2 x⁴)` (`V_deriv`). There is no circular orbit for `l² < 3`
  (`no_circular_orbit`), the two orbits merge at `x = 3` for `l² = 3` (`isco`), and a circular orbit
  of the radius `x` has `l² = x² / (2x - 3)` (`circular_momentum`), is the outer root exactly for
  `x > 3` (`circular_factor`, `circular_stable`), has the energy `E² = 2 (x - 1)² / (x (2x - 3))`
  (`circular_energy`, `isco_energy`) and obeys Kepler's third law in the coordinate time
  (`kepler_third`).
* **The perihelion.** The orbit `u = A (1 + e cos ω φ)` solves `u'' + u = α + 3 μ u²` up to a term
  of the frequency `2ω`, once `ω² = 1 - 6 μ A` (`perihelion_ansatz`, `perihelion_residual`); the
  advance `2π/ω - 2π` then lies between `6π μ A` and `6π μ A + 72π μ² A²` (`inv_sqrt_bounds`,
  `perihelion_advance`).
* **Light.** The potential of a light ray has its only maximum at `x = 3/2` (`photon_potential_deriv`,
  `photon_barrier`). Far from the mass the correction `(μ/b²)(1 + cos² φ)` to the straight ray
  `sin φ / b` solves the equation of the first order (`bending_ansatz`, `bending_first_order`).
* **Tides.** Six sectional curvatures `2κ, 2κ, -κ, -κ, -κ, -κ` with `κ = rs / (2 r³)` give the
  invariant `12 rs² / r⁶` (`kretschmann`).

The geometry behind these computations, a Lorentzian metric with its curvature, is not in Mathlib
yet; Lean checks the calculus and the algebra.
-/

open Real

namespace Schwarzschild

/-! ## The vacuum equation -/

/-- `A(r) = 1 - rs / r` solves the radial vacuum equation `(r A)' = 1`. -/
theorem vacuum_solves (rs : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun x : ℝ => x * (1 - rs / x)) 1 r := by
  have h : HasDerivAt (fun x : ℝ => x - rs) 1 r := (hasDerivAt_id r).sub_const rs
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hr] with x hx
  field_simp

/-- **One constant.** If `(r A(r))' = 1` for every `r > 0`, then `A(r) = 1 - rs / r` there, for one
constant `rs`: the function `r A(r) - r` has the derivative zero on a half-line. -/
theorem vacuum_unique {A : ℝ → ℝ}
    (h : ∀ r, 0 < r → HasDerivAt (fun x : ℝ => x * A x) 1 r) :
    ∃ rs : ℝ, ∀ r, 0 < r → A r = 1 - rs / r := by
  have hg : ∀ r, 0 < r → HasDerivAt (fun x : ℝ => x * A x - x) 0 r := by
    intro r hr
    have h2 := (h r hr).sub (hasDerivAt_id' r)
    rw [sub_self] at h2
    exact h2
  have hconst : ∀ r, 0 < r → r * A r - r = 1 * A 1 - 1 := by
    intro r hr
    exact (isOpen_Ioi (a := (0 : ℝ))).is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (hg x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hg x hx).deriv) hr (by norm_num : (0 : ℝ) < 1)
  refine ⟨1 - A 1, fun r hr => ?_⟩
  have h1 := hconst r hr
  have hr' : r ≠ 0 := hr.ne'
  field_simp
  linarith

/-- **The horizon is regular.** With `dv = c dt + dr / A` the form `-A c² dt² + dr² / A` becomes
`-A dv² + 2 dv dr`, which has no pole at `A = 0`. Here `T` and `R` stand for `c dt` and `dr`. -/
theorem eddington_finkelstein {A T R : ℝ} (hA : A ≠ 0) :
    -A * (T + R / A) ^ 2 + 2 * (T + R / A) * R = -A * T ^ 2 + R ^ 2 / A := by
  field_simp
  ring

/-! ## Orbits -/

/-- **The radial energy equation.** With `r_s = 2 G M / c²` the quantity
`(1 - r_s / r)(c² + L² / r²) / 2` is `c² / 2` plus Newton's effective potential plus one more
term, `-G M L² / (c² r³)`. -/
theorem effective_potential {GM c L r : ℝ} (hc : c ≠ 0) (hr : r ≠ 0) :
    (1 - 2 * GM / c ^ 2 / r) * (c ^ 2 + L ^ 2 / r ^ 2) / 2
      = c ^ 2 / 2
        + (-GM / r + L ^ 2 / (2 * r ^ 2) - GM * L ^ 2 / (c ^ 2 * r ^ 3)) := by
  field_simp
  ring

/-- The effective potential in the units `r_s = 1`, `c = 1`: `x = r / r_s` and `l = L / (r_s c)`. -/
noncomputable def V (l x : ℝ) : ℝ :=
  -1 / (2 * x) + l ^ 2 / (2 * x ^ 2) - l ^ 2 / (2 * x ^ 3)

/-- Its derivative: circular orbits are the roots of `x² - 2 l² x + 3 l²`. -/
theorem V_deriv (l : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (V l) ((x ^ 2 - 2 * l ^ 2 * x + 3 * l ^ 2) / (2 * x ^ 4)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have h2 : HasDerivAt (fun y : ℝ => (y⁻¹) ^ 2) (2 * x⁻¹ ^ 1 * -(x ^ 2)⁻¹) x := h1.pow 2
  have h3 : HasDerivAt (fun y : ℝ => (y⁻¹) ^ 3) (3 * x⁻¹ ^ 2 * -(x ^ 2)⁻¹) x := h1.pow 3
  have h := ((h1.const_mul (-1 / 2 : ℝ)).add (h2.const_mul (l ^ 2 / 2))).sub (h3.const_mul (l ^ 2 / 2))
  have e : V l = fun y : ℝ => -1 / 2 * y⁻¹ + l ^ 2 / 2 * (y⁻¹) ^ 2 - l ^ 2 / 2 * (y⁻¹) ^ 3 := by
    funext y
    unfold V
    by_cases hy : y = 0
    · simp [hy]
    · field_simp
  rw [e]
  convert h using 1
  field_simp
  ring

/-- **No circular orbit** for `l² < 3`: the quadratic has no positive root. -/
theorem no_circular_orbit {l x : ℝ} (hl : l ^ 2 < 3) (hx : 0 < x) :
    0 < x ^ 2 - 2 * l ^ 2 * x + 3 * l ^ 2 := by
  have e : x ^ 2 - 2 * l ^ 2 * x + 3 * l ^ 2 = (x - l ^ 2) ^ 2 + l ^ 2 * (3 - l ^ 2) := by ring
  rw [e]
  rcases (sq_nonneg l).eq_or_lt with h0 | h0
  · rw [← h0]
    simpa using pow_pos hx 2
  · have : 0 < l ^ 2 * (3 - l ^ 2) := mul_pos h0 (by linarith)
    positivity

/-- **The innermost stable circular orbit.** For `l² = 3` the two circular orbits merge at `x = 3`,
that is, at `r = 3 r_s = 6 G M / c²`. -/
theorem isco {l : ℝ} (hl : l ^ 2 = 3) (x : ℝ) :
    x ^ 2 - 2 * l ^ 2 * x + 3 * l ^ 2 = (x - 3) ^ 2 := by
  rw [hl]
  ring

/-- A circular orbit of the radius `x > 3/2` has the angular momentum `l² = x² / (2x - 3)`. -/
theorem circular_momentum {l x : ℝ} (hx : 3 / 2 < x) :
    x ^ 2 - 2 * l ^ 2 * x + 3 * l ^ 2 = 0 ↔ l ^ 2 = x ^ 2 / (2 * x - 3) := by
  have h : (2 * x - 3) ≠ 0 := by linarith
  rw [eq_div_iff h]
  constructor <;> intro e <;> linarith

/-- With that angular momentum the quadratic has the roots `x` and `3x / (2x - 3)`. -/
theorem circular_factor {l x : ℝ} (hx : 3 / 2 < x) (hl : l ^ 2 = x ^ 2 / (2 * x - 3)) (y : ℝ) :
    y ^ 2 - 2 * l ^ 2 * y + 3 * l ^ 2 = (y - x) * (y - 3 * x / (2 * x - 3)) := by
  have h : (2 * x - 3) ≠ 0 := by linarith
  rw [hl]
  field_simp
  ring

/-- **Stability.** The orbit of the radius `x` is the outer root, a minimum of `V`, exactly when
`x > 3`: circular orbits are stable outside `3 r_s` and unstable between `3 r_s / 2` and `3 r_s`. -/
theorem circular_stable {x : ℝ} (hx : 3 / 2 < x) :
    3 * x / (2 * x - 3) < x ↔ 3 < x := by
  have h : 0 < 2 * x - 3 := by linarith
  rw [div_lt_iff₀ h]
  constructor <;> intro e <;> nlinarith

/-- **The energy of a circular orbit**: `E² = 1 + 2 V = 2 (x - 1)² / (x (2x - 3))`. -/
theorem circular_energy {l x : ℝ} (hx : 3 / 2 < x)
    (hl : l ^ 2 = x ^ 2 / (2 * x - 3)) :
    1 + 2 * V l x = 2 * (x - 1) ^ 2 / (x * (2 * x - 3)) := by
  have h : (2 * x - 3) ≠ 0 := by linarith
  have hx0 : x ≠ 0 := by linarith
  unfold V
  rw [hl]
  field_simp
  ring

/-- At the innermost stable orbit `E² = 8/9`: a body that reaches it has given up
`1 - √(8/9)`, about `5.7 %`, of its rest energy. -/
theorem isco_energy {l : ℝ} (hl : l ^ 2 = 3) : 1 + 2 * V l 3 = 8 / 9 := by
  unfold V
  rw [hl]
  norm_num

/-- **Kepler's third law holds exactly** in the coordinate time: on a circular orbit
`(dφ/dt)² = (l² / x⁴)(1 - 1/x)² / E²` equals `1 / (2 x³)`, which is `G M / r³`. -/
theorem kepler_third {l x : ℝ} (hx : 3 / 2 < x)
    (hl : l ^ 2 = x ^ 2 / (2 * x - 3)) :
    l ^ 2 / x ^ 4 * (1 - 1 / x) ^ 2 / (1 + 2 * V l x) = 1 / (2 * x ^ 3) := by
  have h : (2 * x - 3) ≠ 0 := by linarith
  have hx0 : x ≠ 0 := by linarith
  have hx1 : x - 1 ≠ 0 := by linarith
  have h' : x * 2 - 3 ≠ 0 := by linarith
  rw [circular_energy hx hl, hl]
  field_simp

/-! ## The perihelion -/

/-- The first two derivatives of the orbit `u = A (1 + e cos ω φ)`. -/
theorem perihelion_ansatz (A e ω φ : ℝ) :
    HasDerivAt (fun t : ℝ => A * (1 + e * cos (ω * t))) (-(A * e * ω * sin (ω * φ))) φ
      ∧ HasDerivAt (fun t : ℝ => -(A * e * ω * sin (ω * t))) (-(A * e * ω ^ 2 * cos (ω * φ))) φ := by
  have hm : HasDerivAt (fun t : ℝ => ω * t) ω φ := by simpa using (hasDerivAt_id φ).const_mul ω
  constructor
  · have h := ((hm.cos.const_mul e).const_add 1).const_mul A
    convert h using 1
    ring
  · have h := (hm.sin.const_mul (A * e * ω)).neg
    convert h using 1
    ring

/-- **The resonant term.** Put `u = A (1 + e cos ω φ)` into `u'' + u = α + 3 μ u²`. What is left has
a constant part, a part of the frequency `ω` and a part of the frequency `2ω`. The first two
vanish for the right `A` and for `ω² = 1 - 6 μ A`. -/
theorem perihelion_residual (A e ω α μ φ : ℝ) :
    -(A * e * ω ^ 2 * cos (ω * φ)) + A * (1 + e * cos (ω * φ)) - α
        - 3 * μ * (A * (1 + e * cos (ω * φ))) ^ 2
      = (A - α - 3 * μ * A ^ 2 * (1 + e ^ 2 / 2))
        + A * e * (1 - ω ^ 2 - 6 * μ * A) * cos (ω * φ)
        - 3 / 2 * μ * A ^ 2 * e ^ 2 * cos (2 * (ω * φ)) := by
  rw [cos_two_mul]
  ring

/-- For `0 ≤ x ≤ 1/2`: `1 + x/2 ≤ 1/√(1 - x) ≤ 1 + x/2 + x²`. -/
theorem inv_sqrt_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    1 + x / 2 ≤ 1 / √(1 - x) ∧ 1 / √(1 - x) ≤ 1 + x / 2 + x ^ 2 := by
  have hpos : 0 < 1 - x := by linarith
  have hs : 0 < √(1 - x) := Real.sqrt_pos.mpr hpos
  have hs2 : √(1 - x) ^ 2 = 1 - x := Real.sq_sqrt hpos.le
  constructor
  · rw [le_div_iff₀ hs]
    have hn : 0 ≤ (1 + x / 2) * √(1 - x) := by positivity
    refine (sq_le_one_iff₀ hn).mp ?_
    rw [mul_pow, hs2]
    nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) h0]
  · rw [div_le_iff₀ hs]
    have hn : 0 ≤ (1 + x / 2 + x ^ 2) * √(1 - x) := by positivity
    refine (one_le_sq_iff₀ hn).mp ?_
    rw [mul_pow, hs2]
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have e : (1 + x / 2 + x ^ 2) ^ 2 * (1 - x) = 1 + x ^ 2 * (5 / 4 * (1 - x) - x ^ 3) := by ring
    rw [e]
    have hx3 : x ^ 3 ≤ 1 / 8 := by
      have := pow_le_pow_left₀ h0 h1 3
      norm_num at this
      exact this
    nlinarith [mul_nonneg hx2 (by linarith : (0 : ℝ) ≤ 5 / 4 * (1 - x) - x ^ 3)]

/-- **The advance of the perihelion.** The perihelion returns when `ω φ` grows by `2π`, with
`ω = √(1 - 6 μ A)`. The extra angle `2π/ω - 2π` lies between `6π μ A` and `6π μ A + 72π μ² A²`. -/
theorem perihelion_advance {μ A : ℝ} (h0 : 0 ≤ μ * A)
    (h1 : 6 * (μ * A) ≤ 1 / 2) :
    6 * π * (μ * A) ≤ 2 * π / √(1 - 6 * (μ * A)) - 2 * π
      ∧ 2 * π / √(1 - 6 * (μ * A)) - 2 * π
        ≤ 6 * π * (μ * A) + 72 * π * (μ * A) ^ 2 := by
  obtain ⟨hl, hu⟩ := inv_sqrt_bounds (x := 6 * (μ * A)) (by linarith) h1
  have hπ : 0 < π := Real.pi_pos
  have e : 2 * π / √(1 - 6 * (μ * A)) = 2 * π * (1 / √(1 - 6 * (μ * A))) := by ring
  rw [e]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * π)]
  · nlinarith [mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 * π)]

/-! ## Light -/

/-- The potential `(1 - 1/x) / x²` of a light ray, in the units `r_s = 1`, has the derivative
`(3 - 2x) / x⁴`: its only critical point is the photon sphere `x = 3/2`. -/
theorem photon_potential_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => (1 - 1 / y) / y ^ 2) ((3 - 2 * x) / x ^ 4) x := by
  have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx
  have h2 : HasDerivAt (fun y : ℝ => (y⁻¹) ^ 2) (2 * x⁻¹ ^ 1 * -(x ^ 2)⁻¹) x := h1.pow 2
  have h3 : HasDerivAt (fun y : ℝ => (y⁻¹) ^ 3) (3 * x⁻¹ ^ 2 * -(x ^ 2)⁻¹) x := h1.pow 3
  have h := h2.sub h3
  have e : (fun y : ℝ => (1 - 1 / y) / y ^ 2) = fun y : ℝ => (y⁻¹) ^ 2 - (y⁻¹) ^ 3 := by
    funext y
    by_cases hy : y = 0
    · simp [hy]
    · field_simp
  rw [e]
  convert h using 1
  field_simp
  ring

/-- **The barrier of light.** The potential never exceeds its value `4/27` at `x = 3/2`; a ray
with the impact parameter `b` below `√(27/4) = 3√3/2` (in units of `r_s`) meets no turning point. -/
theorem photon_barrier {x : ℝ} (hx : 0 < x) : (1 - 1 / x) / x ^ 2 ≤ 4 / 27 := by
  rw [div_le_iff₀ (by positivity)]
  have e : 4 / 27 * x ^ 2 - (1 - 1 / x) = (2 * x - 3) ^ 2 * (x + 3) / (27 * x) := by
    field_simp
    ring
  have : 0 ≤ (2 * x - 3) ^ 2 * (x + 3) / (27 * x) := by positivity
  linarith

/-- The first two derivatives of the correction `(μ / b²)(1 + cos² φ)` to a straight ray. -/
theorem bending_ansatz (μ b φ : ℝ) :
    HasDerivAt (fun t : ℝ => μ / b ^ 2 * (1 + cos t ^ 2)) (-(μ / b ^ 2 * (2 * cos φ * sin φ))) φ
      ∧ HasDerivAt (fun t : ℝ => -(μ / b ^ 2 * (2 * cos t * sin t)))
          (-(μ / b ^ 2 * (2 * (cos φ ^ 2 - sin φ ^ 2)))) φ := by
  constructor
  · have h := (((hasDerivAt_cos φ).pow 2).const_add 1).const_mul (μ / b ^ 2)
    convert h using 1
    ring
  · have h := ((((hasDerivAt_cos φ).mul (hasDerivAt_sin φ)).const_mul 2).const_mul (μ / b ^ 2)).neg
    convert h using 1
    · funext t
      simp only [Pi.neg_apply, Pi.mul_apply]
      ring
    · ring

/-- **The bending of light, first order.** With the straight ray `u₀ = sin φ / b` the correction
`u₁ = (μ / b²)(1 + cos² φ)` solves `u₁'' + u₁ = 3 μ u₀²`. -/
theorem bending_first_order (μ b φ : ℝ) :
    -(μ / b ^ 2 * (2 * (cos φ ^ 2 - sin φ ^ 2))) + μ / b ^ 2 * (1 + cos φ ^ 2)
      = 3 * μ * (sin φ / b) ^ 2 := by
  have h := sin_sq_add_cos_sq φ
  have hc : cos φ ^ 2 = 1 - sin φ ^ 2 := by linarith
  rw [hc]
  ring

/-! ## Tides -/

/-- **The Kretschmann invariant.** A curvature tensor that is diagonal on the six coordinate
planes, with the sectional curvatures `2κ, 2κ, -κ, -κ, -κ, -κ`, has the square
`4 (2 (2κ)² + 4 κ²) = 48 κ²`; with `κ = r_s / (2 r³)` this is `12 r_s² / r⁶`. -/
theorem kretschmann {rs r : ℝ} (hr : r ≠ 0) :
    4 * (2 * (2 * (rs / (2 * r ^ 3))) ^ 2 + 4 * (rs / (2 * r ^ 3)) ^ 2)
      = 12 * rs ^ 2 / r ^ 6 := by
  field_simp
  ring

end Schwarzschild
