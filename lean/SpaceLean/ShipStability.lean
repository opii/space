/-
Stability at large angles
(lesson `ship_stability_curves_large_angles`).

* The curve of centres of buoyancy as a curve with a turning normal: the
  height of the centre of gravity above the centre of buoyancy is a potential
  whose derivative is the righting arm (`energy_deriv`), the derivative of
  the arm is the radius of curvature minus that height, the true metacentric
  height (`arm_deriv`); an equilibrium below the centre of curvature is a
  minimum of the potential, one above it a maximum (`stable_below_metacentre`,
  `unstable_above_metacentre`).
* Wall-sided frames: the parabola of centres of buoyancy with its radius of
  curvature (`wall_sided_curve`, `wall_sided_radius`), the apparent
  metacentre (`apparent_metacentre`), the formula for the arm
  (`scribanti`), the potential in closed form (`wall_sided_energy`) and the
  true metacentric height (`scribanti_deriv`).
* Circular frames (`circular_arm`).
* A negative metacentric height: the angle at which the ship lies
  (`loll_angle`) and its stiffness there (`loll_stiffness`).
* Dynamic stability: the energy of rolling under a constant moment is
  conserved (`roll_energy`), a sudden moment heels twice as far as a slow
  one (`dynamic_twice_static`), and the tangent from the origin
  (`tangent_from_origin`).
* The square beam: the corner-down position (`corner_down_iff`), the tilted
  position (`beam_tilt`, `beam_tilt_range`), and the hyperbola touched by the
  lines that cut a constant area from a right angle (`chord_midpoint`,
  `chord_tangent`).
* The numbers of the lesson (`pontoon_arm_example`, `beam_example`).
-/
import Mathlib

namespace ShipStability

open Real Set Filter Topology

/-! ## The curve of centres of buoyancy -/

section curve

variable {y z r : ℝ → ℝ} {yG zG : ℝ}

/-- The righting arm at the heel `φ`: the distance, measured along the
water, from the centre of gravity `(y_G, z_G)` to the vertical through the
centre of buoyancy `(y φ, z φ)`. Coordinates are fixed in the ship; in them
the water lies along `(cos φ, sin φ)` and the vertical is `(-sin φ, cos φ)`. -/
noncomputable def arm (y z : ℝ → ℝ) (yG zG φ : ℝ) : ℝ :=
  (y φ - yG) * cos φ + (z φ - zG) * sin φ

/-- The height of the centre of gravity above the centre of buoyancy,
measured along the true vertical: the potential energy of the heeled ship
per unit of weight. -/
noncomputable def rise (y z : ℝ → ℝ) (yG zG φ : ℝ) : ℝ :=
  (y φ - yG) * sin φ - (z φ - zG) * cos φ

/-- **The arm is the derivative of the potential.** If the centre of
buoyancy moves along the water, `F' = r (cos φ, sin φ)`, then the height of
`G` above `F` changes at the rate of the righting arm. -/
theorem energy_deriv {φ : ℝ} (hy : HasDerivAt y (r φ * cos φ) φ)
    (hz : HasDerivAt z (r φ * sin φ) φ) :
    HasDerivAt (rise y z yG zG) (arm y z yG zG φ) φ := by
  have h1 := (hy.sub_const yG).mul (hasDerivAt_sin φ)
  have h2 := (hz.sub_const zG).mul (hasDerivAt_cos φ)
  have h := h1.sub h2
  refine h.congr_deriv ?_
  unfold arm
  ring

/-- **The derivative of the arm is the true metacentric height**: the radius
of curvature `r` of the curve of centres of buoyancy minus the height of `G`
above `F`; that is, the height of the centre of curvature above `G`. -/
theorem arm_deriv {φ : ℝ} (hy : HasDerivAt y (r φ * cos φ) φ)
    (hz : HasDerivAt z (r φ * sin φ) φ) :
    HasDerivAt (arm y z yG zG) (r φ - rise y z yG zG φ) φ := by
  have h1 := (hy.sub_const yG).mul (hasDerivAt_cos φ)
  have h2 := (hz.sub_const zG).mul (hasDerivAt_sin φ)
  have h := h1.add h2
  refine h.congr_deriv ?_
  unfold rise
  have := sin_sq_add_cos_sq φ
  linear_combination (r φ) * this

/-- **Stable below the centre of curvature.** An equilibrium (the arm is
zero: `G` lies on the normal of the curve at `F`) at which the centre of
curvature lies above `G` is a local minimum of the potential. -/
theorem stable_below_metacentre
    (hy : ∀ φ, HasDerivAt y (r φ * cos φ) φ)
    (hz : ∀ φ, HasDerivAt z (r φ * sin φ) φ) {φ₀ : ℝ}
    (h0 : arm y z yG zG φ₀ = 0) (hm : rise y z yG zG φ₀ < r φ₀) :
    IsLocalMin (rise y z yG zG) φ₀ := by
  have hd : deriv (rise y z yG zG) = arm y z yG zG :=
    funext fun φ => (energy_deriv (hy φ) (hz φ)).deriv
  apply isLocalMin_of_deriv_deriv_pos
  · rw [hd, (arm_deriv (hy φ₀) (hz φ₀)).deriv]
    linarith
  · rw [hd, h0]
  · exact (energy_deriv (hy φ₀) (hz φ₀)).continuousAt

/-- **Unstable above the centre of curvature**: an equilibrium at which `G`
lies above the centre of curvature is a local maximum of the potential. -/
theorem unstable_above_metacentre
    (hy : ∀ φ, HasDerivAt y (r φ * cos φ) φ)
    (hz : ∀ φ, HasDerivAt z (r φ * sin φ) φ) {φ₀ : ℝ}
    (h0 : arm y z yG zG φ₀ = 0) (hm : r φ₀ < rise y z yG zG φ₀) :
    IsLocalMax (rise y z yG zG) φ₀ := by
  have hd : deriv (rise y z yG zG) = arm y z yG zG :=
    funext fun φ => (energy_deriv (hy φ) (hz φ)).deriv
  apply isLocalMax_of_deriv_deriv_neg
  · rw [hd, (arm_deriv (hy φ₀) (hz φ₀)).deriv]
    linarith
  · rw [hd, h0]
  · exact (energy_deriv (hy φ₀) (hz φ₀)).continuousAt

end curve

/-! ## Wall-sided frames -/

/-- **The parabola of a wall-sided ship.** While the water meets vertical
sides, the centre of buoyancy is at `y = a tan φ`, `z = z₀ + (a / 2) tan² φ`
(`a` is the metacentric radius). It moves along the water with the speed
`a / cos³ φ`, the radius of curvature of the parabola. -/
theorem wall_sided_curve (a z₀ : ℝ) {φ : ℝ} (hc : cos φ ≠ 0) :
    HasDerivAt (fun φ => a * tan φ) (a / cos φ ^ 3 * cos φ) φ ∧
    HasDerivAt (fun φ => z₀ + a / 2 * tan φ ^ 2) (a / cos φ ^ 3 * sin φ) φ := by
  have ht := Real.hasDerivAt_tan hc
  constructor
  · refine (ht.const_mul a).congr_deriv ?_
    field_simp
  · have h := ((ht.pow 2).const_mul (a / 2)).const_add z₀
    refine h.congr_deriv ?_
    have e : (2 : ℕ) - 1 = 1 := rfl
    rw [e, pow_one, tan_eq_sin_div_cos]
    push_cast
    field_simp

/-- **The radius of curvature is the second moment over the volume**, at
every angle in the wall-sided range: the waterline of the heeled section of
breadth `B` has the length `B / cos φ`, and its second moment divided by the
area `B T` of the section is `a / cos³ φ` with `a = B² / (12 T)`. -/
theorem wall_sided_radius {B T φ : ℝ} (hB : 0 < B) (hT : 0 < T)
    (hc : cos φ ≠ 0) :
    (B / cos φ) ^ 3 / 12 / (B * T) = B ^ 2 / (12 * T) / cos φ ^ 3 := by
  field_simp

/-- **The apparent metacentre.** The vertical through the centre of buoyancy
of a wall-sided ship, `F + λ (-sin φ, cos φ)` with `λ = a / cos φ`, meets the
centre line at the height `a + (a / 2) tan² φ` above `F_o`: above the
metacentre by `(a / 2) tan² φ`. -/
theorem apparent_metacentre (a z₀ : ℝ) {φ : ℝ} (hc : cos φ ≠ 0) :
    a * tan φ + a / cos φ * (-sin φ) = 0 ∧
    z₀ + a / 2 * tan φ ^ 2 + a / cos φ * cos φ
      = z₀ + a + a / 2 * tan φ ^ 2 := by
  rw [tan_eq_sin_div_cos]
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **The formula for a wall-sided ship.** With the centre of gravity on the
centre line at the height `z_G`, the righting arm is

  `h = (a + z₀ - z_G + (a / 2) tan² φ) sin φ`,

the metacentric height `a + z₀ - z_G` corrected by the rise of the apparent
metacentre. -/
theorem scribanti (a z₀ zG : ℝ) {φ : ℝ} (hc : cos φ ≠ 0) :
    arm (fun φ => a * tan φ) (fun φ => z₀ + a / 2 * tan φ ^ 2) 0 zG φ
      = (a + z₀ - zG + a / 2 * tan φ ^ 2) * sin φ := by
  simp only [arm, sub_zero]
  rw [tan_eq_sin_div_cos]
  field_simp
  ring

/-- **The potential of a wall-sided ship.** The height of `G` above `F`
exceeds its upright value `z_G - z₀` by

  `(a + z₀ - z_G) (1 - cos φ) + (a / 2) (1 - cos φ)² / cos φ`. -/
theorem wall_sided_energy (a z₀ zG : ℝ) {φ : ℝ} (hc : cos φ ≠ 0) :
    rise (fun φ => a * tan φ) (fun φ => z₀ + a / 2 * tan φ ^ 2) 0 zG φ
        - (zG - z₀)
      = (a + z₀ - zG) * (1 - cos φ) + a / 2 * (1 - cos φ) ^ 2 / cos φ := by
  simp only [rise, sub_zero]
  rw [tan_eq_sin_div_cos]
  have h := sin_sq_add_cos_sq φ
  have hs : sin φ ^ 2 = 1 - cos φ ^ 2 := by linarith
  have e1 : a * (sin φ / cos φ) * sin φ = a * (1 - cos φ ^ 2) / cos φ := by
    rw [← hs]
    ring
  rw [e1, div_pow, hs]
  field_simp
  ring

/-- **The true metacentric height of a wall-sided ship**: the derivative of
the arm `(g + (a / 2) tan² φ) sin φ` is
`g cos φ + a tan² φ / cos φ + (a / 2) tan² φ cos φ`. -/
theorem scribanti_deriv (a g : ℝ) {φ : ℝ} (hc : cos φ ≠ 0) :
    HasDerivAt (fun φ => (g + a / 2 * tan φ ^ 2) * sin φ)
      (g * cos φ + a * tan φ ^ 2 / cos φ + a / 2 * tan φ ^ 2 * cos φ) φ := by
  have ht := Real.hasDerivAt_tan hc
  have h := (((ht.pow 2).const_mul (a / 2)).const_add g).mul (hasDerivAt_sin φ)
  refine h.congr_deriv ?_
  have e : (2 : ℕ) - 1 = 1 := rfl
  simp only [Pi.pow_apply]
  rw [e, pow_one, tan_eq_sin_div_cos]
  push_cast
  field_simp
  ring

/-! ## Circular frames -/

/-- **Circular frames.** If every frame is an arc of a circle about the
point `(0, c)`, the centre of buoyancy moves on a circle of radius `ρ` about
it, the metacentre stays at that point at every angle, and the arm is
`(c - z_G) sin φ` exactly. -/
theorem circular_arm (ρ c zG φ : ℝ) :
    arm (fun φ => ρ * sin φ) (fun φ => c - ρ * cos φ) 0 zG φ
      = (c - zG) * sin φ := by
  unfold arm
  ring

/-! ## A negative metacentric height -/

/-- **The angle at which the ship lies.** A wall-sided ship with the
negative metacentric height `-n` has no arm at the angle with
`tan φ = √(2 n / a)`, and only there between `0` and a right angle. -/
theorem loll_angle {a n φ : ℝ} (ha : 0 < a) (hn : 0 < n) (h0 : 0 < φ)
    (h1 : φ < π / 2) :
    (-n + a / 2 * tan φ ^ 2) * sin φ = 0 ↔ tan φ = √(2 * n / a) := by
  have hs : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 (by linarith [pi_pos])
  have ht : 0 < tan φ := tan_pos_of_pos_of_lt_pi_div_two h0 h1
  constructor
  · intro h
    have h2 : -n + a / 2 * tan φ ^ 2 = 0 := by
      rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hs.ne'
    have h3 : tan φ ^ 2 = 2 * n / a := by
      field_simp
      linarith
    rw [← h3, Real.sqrt_sq ht.le]
  · intro h
    have h3 : tan φ ^ 2 = 2 * n / a := by
      rw [h, Real.sq_sqrt (by positivity)]
    rw [h3]
    field_simp
    ring

/-- **The ship is stiff where it lies**: at that angle the true metacentric
height is `2 n / cos φ`, positive. -/
theorem loll_stiffness {a n φ : ℝ} (ha : 0 < a) (hc : 0 < cos φ)
    (h : tan φ ^ 2 = 2 * n / a) :
    -n * cos φ + a * tan φ ^ 2 / cos φ + a / 2 * tan φ ^ 2 * cos φ
      = 2 * n / cos φ := by
  rw [h]
  field_simp
  ring

/-! ## Dynamic stability -/

/-- **The energy of rolling.** Let the potential `e` have the derivative `h`
(the arm), and let the angle `φ (t)` move by `φ'' = k - h (φ)`: a constant
heeling arm `k` against the righting arm, in units where the moment of
inertia and the weight are `1`. Then `φ'² / 2 + e (φ) - k φ` does not
change. -/
theorem roll_energy {e h φ ω : ℝ → ℝ} {k : ℝ}
    (he : ∀ x, HasDerivAt e (h x) x) (hφ : ∀ t, HasDerivAt φ (ω t) t)
    (hω : ∀ t, HasDerivAt ω (k - h (φ t)) t) (t : ℝ) :
    HasDerivAt (fun t => ω t ^ 2 / 2 + e (φ t) - k * φ t) 0 t := by
  have h1 := ((hω t).pow 2).div_const 2
  have h2 := (he (φ t)).comp t (hφ t)
  have h3 := (hφ t).const_mul k
  have h := (h1.add h2).sub h3
  refine h.congr_deriv ?_
  ring

/-- **A sudden moment heels twice as far.** In the range where the arm is
`g φ`, the potential is `g φ² / 2`. A moment with the arm `k` applied slowly
heels to `k / g`; applied at once to a ship at rest it carries the ship to
the angle where the work `k φ` equals the potential, `2 k / g`. -/
theorem dynamic_twice_static {g k φ : ℝ} (hg : 0 < g) (hφ : φ ≠ 0) :
    k * φ = g * φ ^ 2 / 2 ↔ φ = 2 * (k / g) := by
  constructor
  · intro h
    have : k = g * φ / 2 := by
      have h' : φ * k = φ * (g * φ / 2) := by linarith
      exact mul_left_cancel₀ hφ h'
    rw [this]
    field_simp
  · intro h
    rw [h]
    field_simp

/-- **The tangent from the origin.** The greatest constant arm `k` that a
ship at rest survives when it is applied at once is the slope of the
tangent from the origin to the curve of the potential: where the ratio
`e (φ) / φ` is stationary, it equals the arm `h (φ)`. -/
theorem tangent_from_origin {e : ℝ → ℝ} {h φ : ℝ} (hφ : φ ≠ 0)
    (he : HasDerivAt e h φ) :
    HasDerivAt (fun x => e x / x) ((h * φ - e φ) / φ ^ 2) φ ∧
    ((h * φ - e φ) / φ ^ 2 = 0 ↔ e φ / φ = h) := by
  constructor
  · have := he.div (hasDerivAt_id φ) hφ
    refine this.congr_deriv ?_
    simp
  · rw [div_eq_zero_iff, div_eq_iff hφ]
    constructor
    · rintro (h' | h')
      · linarith
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h') hφ
    · intro h'
      left
      linarith

/-! ## The square beam -/

/-- **Corner down.** A beam of square section of side `1` and relative
density `s ≤ 1/2` floats with a diagonal vertical on a triangle of depth
`√s`. Its metacentre is `(4/3) √s` above the lowest corner and its centre of
gravity `√2 / 2`: the position is stable exactly when `s > 9/32`. -/
theorem corner_down_iff {s : ℝ} (hs : 0 < s) :
    √2 / 2 < 4 / 3 * √s ↔ 9 / 32 < s := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hss : √s ^ 2 = s := Real.sq_sqrt hs.le
  have p2 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have ps : 0 < √s := Real.sqrt_pos.2 hs
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hcon
    have hle : 4 / 3 * √s ≤ √2 / 2 := not_lt.1 hcon
    nlinarith

/-- The pieces of the corner-down position: the triangle of depth `d` has
the area `d²`, the waterline `2 d`, and the metacentric radius
`(2 d)³ / (12 d²) = (2/3) d`; with the centre of buoyancy `(2/3) d` above
the corner, the metacentre is `(4/3) d` above it. -/
theorem corner_down_metacentre {d : ℝ} (hd : 0 < d) :
    (2 * d) ^ 3 / (12 * d ^ 2) + 2 / 3 * d = 4 / 3 * d := by
  field_simp
  ring

/-- **The tilted beam.** For the square beam of relative density `s` the
metacentric radius is `a = 1 / (12 s)` and the metacentric height
`-n = s / 2 + 1 / (12 s) - 1 / 2`; the angle at which it lies has
`tan² φ = 2 n / a = 12 s (1 - s) - 2`. -/
theorem beam_tilt {s : ℝ} (hs : 0 < s) :
    2 * (1 / 2 - s / 2 - 1 / (12 * s)) / (1 / (12 * s))
      = 12 * s * (1 - s) - 2 := by
  field_simp

/-- The water still meets the two vertical sides, `tan φ ≤ 2 s`, as long as
`s ≤ 1/4` (for `s < 1/2`): beyond it a corner of the bottom comes out. -/
theorem beam_tilt_range {s : ℝ} (hs : s < 1 / 2) :
    12 * s * (1 - s) - 2 ≤ (2 * s) ^ 2 ↔ s ≤ 1 / 4 := by
  constructor
  · intro h
    by_contra hcon
    have h4 : 1 / 4 < s := not_le.1 hcon
    nlinarith [mul_pos (show 0 < 4 * s - 1 by linarith)
      (show 0 < 1 - 2 * s by linarith)]
  · intro h
    nlinarith [mul_nonneg (show 0 ≤ 1 - 4 * s by linarith)
      (show 0 ≤ 1 - 2 * s by linarith)]

/-- **Lines that cut a constant area from a right angle.** The line through
`(p, 0)` and `(0, q)` cuts the triangle of area `p q / 2`. The middle of its
chord, `(p / 2, q / 2)`, lies on the hyperbola `x y = p q / 4`. -/
theorem chord_midpoint (p q : ℝ) : p / 2 * (q / 2) = p * q / 4 := by
  ring

/-- **The waterline touches the curve of its middles.** The hyperbola
`y = c / x` with `c = p q / 4` has at `x = p / 2` the slope `-q / p`, the
slope of the chord: the waterlines of constant displaced area are the
tangents of the curve of the centroids of the waterlines. -/
theorem chord_tangent {p q : ℝ} (hp : p ≠ 0) :
    HasDerivAt (fun x : ℝ => p * q / 4 / x) (-(q / p)) (p / 2) := by
  have h2 : p / 2 ≠ 0 := by positivity
  have := (hasDerivAt_const (p / 2) (p * q / 4)).div (hasDerivAt_id (p / 2)) h2
  refine this.congr_deriv ?_
  simp
  field_simp
  ring

/-! ## The numbers of the lesson -/

/-- **The pontoon at `tan φ = 0.4`**, where the deck edge reaches the water:
with `a = 10/3` and the metacentric height `19/12` the arm is
`(19/12 + (5/3) · 0.16) sin φ = 1.85 sin φ`, against `1.583 sin φ` of the
first-order formula. -/
theorem pontoon_arm_example :
    (19 : ℝ) / 12 + 10 / 3 / 2 * 0.4 ^ 2 = 1.85 := by
  norm_num

/-- **The beam of density `0.23`**: `tan² φ = 0.1252`, and the thresholds
`9/32 = 0.28125`, `23/32 = 0.71875`. -/
theorem beam_example :
    12 * (0.23 : ℝ) * (1 - 0.23) - 2 = 0.1252 ∧ (9 : ℝ) / 32 = 0.28125 ∧
    (23 : ℝ) / 32 = 0.71875 := by
  norm_num

end ShipStability
