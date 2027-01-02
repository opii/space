/-
The form of a hull: fair lines, plates that unroll and the waves of a ship
(lesson `hull_form_fair_lines_waves`).

* The form coefficients of a parabolic hull: the integrals behind them
  (`integral_parabola`, `integral_parabola_half`, `integral_parabola_moment`,
  `integral_parabola_cube`), the coefficients (`parabolic_coefficients`), the
  depth of the centre of buoyancy (`parabolic_centre`) and the metacentric
  radius (`parabolic_metacentre`).
* Bézier curves: Bernstein's polynomials add up to one and are not negative
  (`bernstein_sum`, `bernstein_nonneg`), de Casteljau's algorithm
  (`de_casteljau`), the derivative and the tangents at the two ends
  (`bezier_deriv`, `bezier_end_tangents`), and the cubic that imitates a
  quarter of a circle (`bezier_circle_mid`, `bezier_circle_numbers`).
* The uniform cubic B-spline: a segment and its two derivatives (`seg_deriv`,
  `seg1_deriv`), the weights (`spline_weights`), and the joint, where the
  point, the first and the second derivative agree (`spline_joint`).
* A circle as a rational curve: the lifted curve lies on a cone
  (`cone_lift`), its projection on the circle (`rational_circle`,
  `rational_circle_mid`); no polynomial curve lies on a circle
  (`no_polynomial_circle`).
* Surfaces that unroll: the determinant that vanishes for a cylinder, a cone
  and a surface of tangents (`cylinder_developable`, `cone_developable`,
  `tangent_developable`) and does not for the hyperboloid
  (`hyperboloid_not_developable`); the strain of a spherical cap
  (`cap_strain`, `cap_example`); the sector of a cone (`cone_sector`).
* Pressure across a streamline: in a vortex without rotation Bernoulli's law
  along the streamlines gives the gradient `ρ v² / r` across them
  (`vortex_pressure`, `pressure_example`).
* Waves on deep water: the group velocity is half the phase velocity
  (`group_half_phase`), the wave that keeps up with a ship
  (`froude_wavelength`), the hull speed (`hull_speed_example`).
* Kelvin's angle: the circle of Thales (`phase_circle`), the circle of the
  energy (`energy_circle`), the inequality with its case of equality
  (`kelvin_inequality`, `kelvin_equality`, `kelvin_bound`), the tangent of
  the angle (`kelvin_angle`), the wave at the edge (`cusp_wavelength`) and
  the crests (`crest_phase`).
* Two systems of waves: the amplitude of a sum (`two_waves`), a source and a
  sink (`bow_stern`), the resistance from the energy left behind
  (`wave_resistance`, `resistance_example`).
-/
import Mathlib

open Real intervalIntegral

namespace HullForm

/-! ## 1. A parabolic hull and its coefficients -/

private theorem poly_integrable (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b := hf.intervalIntegrable a b

/-- The waterline `1 - ξ²` fills two thirds of its rectangle. -/
theorem integral_parabola : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) = 4 / 3 := by
  have h : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - x ^ 2) x := by
    intro x _
    exact ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
      (by norm_num)
  rw [integral_eq_sub_of_hasDerivAt h (poly_integrable _ (by fun_prop) _ _)]
  norm_num

/-- The section `1 - ζ²` fills two thirds of its rectangle. -/
theorem integral_parabola_half : ∫ z in (0 : ℝ)..1, (1 - z ^ 2) = 2 / 3 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x - x ^ 3 / 3) (1 - x ^ 2) x := by
    intro x _
    exact ((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
      (by norm_num)
  rw [integral_eq_sub_of_hasDerivAt h (poly_integrable _ (by fun_prop) _ _)]
  norm_num

/-- The first moment of the section about the waterline. -/
theorem integral_parabola_moment : ∫ z in (0 : ℝ)..1, z * (1 - z ^ 2) = 1 / 4 := by
  have h : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x ^ 2 / 2 - x ^ 4 / 4) (x * (1 - x ^ 2)) x := by
    intro x _
    exact (((hasDerivAt_pow 2 x).div_const 2).sub
      ((hasDerivAt_pow 4 x).div_const 4)).congr_deriv (by norm_num; ring)
  rw [integral_eq_sub_of_hasDerivAt h (poly_integrable _ (by fun_prop) _ _)]
  norm_num

/-- The integral behind the second moment of the waterplane. -/
theorem integral_parabola_cube : ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ 3 = 32 / 35 := by
  have h : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x - x ^ 3 + 3 * (x ^ 5 / 5) - x ^ 7 / 7)
        ((1 - x ^ 2) ^ 3) x := by
    intro x _
    exact ((((hasDerivAt_id' x).sub (hasDerivAt_pow 3 x)).add
      (((hasDerivAt_pow 5 x).div_const 5).const_mul 3)).sub
      ((hasDerivAt_pow 7 x).div_const 7)).congr_deriv (by norm_num; ring)
  rw [integral_eq_sub_of_hasDerivAt h (poly_integrable _ (by fun_prop) _ _)]
  norm_num

/-- **The coefficients of the parabolic hull** `y = (B/2)(1 - ξ²)(1 - ζ²)`:
waterplane `2/3`, midship section `2/3`, block `4/9`, prismatic `2/3`. -/
theorem parabolic_coefficients :
    (∫ x in (-1 : ℝ)..1, (1 - x ^ 2)) / 2 = 2 / 3 ∧
      (∫ z in (0 : ℝ)..1, (1 - z ^ 2)) = 2 / 3 ∧
      (∫ x in (-1 : ℝ)..1, (1 - x ^ 2)) / 2 * (∫ z in (0 : ℝ)..1, (1 - z ^ 2)) = 4 / 9 ∧
      (4 / 9 : ℝ) / (2 / 3) = 2 / 3 := by
  rw [integral_parabola, integral_parabola_half]
  norm_num

/-- The centre of buoyancy of the parabolic hull lies `3/8` of the draught
below the water. -/
theorem parabolic_centre :
    (∫ z in (0 : ℝ)..1, z * (1 - z ^ 2)) / (∫ z in (0 : ℝ)..1, (1 - z ^ 2)) = 3 / 8 := by
  rw [integral_parabola_moment, integral_parabola_half]
  norm_num

/-- **The metacentric radius of the parabolic hull**: the second moment of
the waterplane is `4 B³ L / 105`, and divided by the volume `4 L B T / 9` it
gives `3 B² / (35 T)`. -/
theorem parabolic_metacentre {B L T : ℝ} (hB : 0 < B) (hL : 0 < L) (hT : 0 < T) :
    2 / 3 * (B / 2) ^ 3 * (L / 2) * (∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ 3)
        = 4 / 105 * B ^ 3 * L ∧
      4 / 105 * B ^ 3 * L / (4 / 9 * L * B * T) = 3 * B ^ 2 / (35 * T) := by
  rw [integral_parabola_cube]
  refine ⟨by ring, ?_⟩
  field_simp
  ring

/-! ## 2. Bézier curves -/

/-- A cubic Bézier curve, one coordinate. -/
noncomputable def bez (p0 p1 p2 p3 t : ℝ) : ℝ :=
  (1 - t) ^ 3 * p0 + 3 * (1 - t) ^ 2 * t * p1 + 3 * (1 - t) * t ^ 2 * p2 + t ^ 3 * p3

/-- Bernstein's polynomials of degree three add up to one. -/
theorem bernstein_sum (t : ℝ) :
    (1 - t) ^ 3 + 3 * (1 - t) ^ 2 * t + 3 * (1 - t) * t ^ 2 + t ^ 3 = 1 := by ring

/-- On `[0, 1]` they are not negative: a point of the curve is a weighted
mean of the control points. -/
theorem bernstein_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ (1 - t) ^ 3 ∧ 0 ≤ 3 * (1 - t) ^ 2 * t ∧ 0 ≤ 3 * (1 - t) * t ^ 2 ∧ 0 ≤ t ^ 3 := by
  have h : 0 ≤ 1 - t := sub_nonneg.2 h1
  refine ⟨by positivity, by positivity, by positivity, by positivity⟩

/-- **De Casteljau's algorithm**: three rounds of division of segments in the
ratio `t : 1 - t` give the point of the curve. -/
theorem de_casteljau (p0 p1 p2 p3 t : ℝ) :
    (1 - t) * ((1 - t) * ((1 - t) * p0 + t * p1) + t * ((1 - t) * p1 + t * p2)) +
        t * ((1 - t) * ((1 - t) * p1 + t * p2) + t * ((1 - t) * p2 + t * p3))
      = bez p0 p1 p2 p3 t := by
  unfold bez
  ring

/-- The derivative of a cubic Bézier curve is a quadratic one on the
differences of the control points. -/
theorem bezier_deriv (p0 p1 p2 p3 t : ℝ) :
    HasDerivAt (bez p0 p1 p2 p3)
      (3 * ((1 - t) ^ 2 * (p1 - p0) + 2 * (1 - t) * t * (p2 - p1) + t ^ 2 * (p3 - p2))) t := by
  have e : bez p0 p1 p2 p3 = fun t : ℝ => p0 + (3 * (p1 - p0)) * t +
      (3 * (p2 - 2 * p1 + p0)) * t ^ 2 + (p3 - 3 * p2 + 3 * p1 - p0) * t ^ 3 := by
    funext t
    unfold bez
    ring
  rw [e]
  exact ((((hasDerivAt_const t p0).add ((hasDerivAt_id' t).const_mul (3 * (p1 - p0)))).add
    ((hasDerivAt_pow 2 t).const_mul (3 * (p2 - 2 * p1 + p0)))).add
    ((hasDerivAt_pow 3 t).const_mul (p3 - 3 * p2 + 3 * p1 - p0))).congr_deriv
    (by norm_num; ring)

/-- The curve starts along the first side of the control polygon and ends
along the last. -/
theorem bezier_end_tangents (p0 p1 p2 p3 : ℝ) :
    HasDerivAt (bez p0 p1 p2 p3) (3 * (p1 - p0)) 0 ∧
      HasDerivAt (bez p0 p1 p2 p3) (3 * (p3 - p2)) 1 :=
  ⟨(bezier_deriv p0 p1 p2 p3 0).congr_deriv (by ring),
    (bezier_deriv p0 p1 p2 p3 1).congr_deriv (by ring)⟩

/-- The cubic with `k = 4(√2 - 1)/3` passes through the middle of the
quarter circle. -/
theorem bezier_circle_mid :
    bez 1 1 (4 * (√2 - 1) / 3) 0 (1 / 2) ^ 2 + bez 0 (4 * (√2 - 1) / 3) 1 1 (1 / 2) ^ 2
      = 1 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold bez
  linear_combination (1 / 2 : ℝ) * hs

/-- The number `k`, and the curvature `2(1 - k)/(3k²)` of that cubic at its
end: two per cent below the curvature of the circle. -/
theorem bezier_circle_numbers :
    0.55228 < 4 * (√2 - 1) / 3 ∧ 4 * (√2 - 1) / 3 < 0.55229 ∧
      0.9785 < 2 / 3 * (1 - 4 * (√2 - 1) / 3) / (4 * (√2 - 1) / 3) ^ 2 ∧
      2 / 3 * (1 - 4 * (√2 - 1) / 3) / (4 * (√2 - 1) / 3) ^ 2 < 0.9786 := by
  have h1 : (1.41421 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √2 < (1.414214 : ℝ) := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hk1 : (0.55228 : ℝ) < 4 * (√2 - 1) / 3 := by linarith
  have hk2 : 4 * (√2 - 1) / 3 < (0.55229 : ℝ) := by linarith
  have hk : (0 : ℝ) < (4 * (√2 - 1) / 3) ^ 2 := by positivity
  refine ⟨hk1, hk2, ?_, ?_⟩
  · rw [lt_div_iff₀ hk]
    nlinarith
  · rw [div_lt_iff₀ hk]
    nlinarith

/-! ## 3. The uniform cubic B-spline -/

/-- One segment of a uniform cubic B-spline, one coordinate. -/
noncomputable def seg (p0 p1 p2 p3 t : ℝ) : ℝ :=
  (1 - t) ^ 3 / 6 * p0 + (3 * t ^ 3 - 6 * t ^ 2 + 4) / 6 * p1 +
    (-3 * t ^ 3 + 3 * t ^ 2 + 3 * t + 1) / 6 * p2 + t ^ 3 / 6 * p3

/-- Its first derivative. -/
noncomputable def seg1 (p0 p1 p2 p3 t : ℝ) : ℝ :=
  (p2 - p0) / 2 + (p0 - 2 * p1 + p2) * t + (-p0 + 3 * p1 - 3 * p2 + p3) / 2 * t ^ 2

/-- Its second derivative. -/
noncomputable def seg2 (p0 p1 p2 p3 t : ℝ) : ℝ :=
  (p0 - 2 * p1 + p2) + (-p0 + 3 * p1 - 3 * p2 + p3) * t

theorem seg_deriv (p0 p1 p2 p3 t : ℝ) :
    HasDerivAt (seg p0 p1 p2 p3) (seg1 p0 p1 p2 p3 t) t := by
  have e : seg p0 p1 p2 p3 = fun t : ℝ => (p0 + 4 * p1 + p2) / 6 + ((p2 - p0) / 2) * t +
      ((p0 - 2 * p1 + p2) / 2) * t ^ 2 + ((-p0 + 3 * p1 - 3 * p2 + p3) / 6) * t ^ 3 := by
    funext t
    unfold seg
    ring
  rw [e]
  exact ((((hasDerivAt_const t ((p0 + 4 * p1 + p2) / 6)).add
    ((hasDerivAt_id' t).const_mul ((p2 - p0) / 2))).add
    ((hasDerivAt_pow 2 t).const_mul ((p0 - 2 * p1 + p2) / 2))).add
    ((hasDerivAt_pow 3 t).const_mul ((-p0 + 3 * p1 - 3 * p2 + p3) / 6))).congr_deriv
    (by unfold seg1; norm_num; ring)

theorem seg1_deriv (p0 p1 p2 p3 t : ℝ) :
    HasDerivAt (seg1 p0 p1 p2 p3) (seg2 p0 p1 p2 p3 t) t := by
  have e : seg1 p0 p1 p2 p3 = fun t : ℝ => (p2 - p0) / 2 + (p0 - 2 * p1 + p2) * t +
      ((-p0 + 3 * p1 - 3 * p2 + p3) / 2) * t ^ 2 := by
    funext t
    unfold seg1
    ring
  rw [e]
  exact (((hasDerivAt_const t ((p2 - p0) / 2)).add
    ((hasDerivAt_id' t).const_mul (p0 - 2 * p1 + p2))).add
    ((hasDerivAt_pow 2 t).const_mul ((-p0 + 3 * p1 - 3 * p2 + p3) / 2))).congr_deriv
    (by unfold seg2; norm_num; ring)

/-- The four weights of a segment add up to one and are not negative on
`[0, 1]`: the segment stays inside the hull of its four control points. -/
theorem spline_weights {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 - t) ^ 3 / 6 + (3 * t ^ 3 - 6 * t ^ 2 + 4) / 6 +
        (-3 * t ^ 3 + 3 * t ^ 2 + 3 * t + 1) / 6 + t ^ 3 / 6 = 1 ∧
      0 ≤ (1 - t) ^ 3 / 6 ∧ 0 ≤ (3 * t ^ 3 - 6 * t ^ 2 + 4) / 6 ∧
      0 ≤ (-3 * t ^ 3 + 3 * t ^ 2 + 3 * t + 1) / 6 ∧ 0 ≤ t ^ 3 / 6 := by
  have h : 0 ≤ 1 - t := sub_nonneg.2 h1
  refine ⟨by ring, by positivity, ?_, ?_, by positivity⟩
  · have : 0 ≤ 3 * t ^ 3 + (4 - 6 * t ^ 2) := by nlinarith [mul_nonneg h0 h, pow_nonneg h0 3]
    apply div_nonneg _ (by norm_num)
    linarith
  · have : 0 ≤ 3 * t ^ 2 * (1 - t) + 3 * t + 1 := by positivity
    apply div_nonneg _ (by norm_num)
    linarith

/-- **The joint of a cubic B-spline**: two neighbouring segments have at
their common end the same point, the same first derivative and the same
second derivative, whatever the control points. -/
theorem spline_joint (p0 p1 p2 p3 p4 : ℝ) :
    (seg p0 p1 p2 p3 1 = seg p1 p2 p3 p4 0 ∧ seg p1 p2 p3 p4 0 = (p1 + 4 * p2 + p3) / 6) ∧
      (seg1 p0 p1 p2 p3 1 = seg1 p1 p2 p3 p4 0 ∧ seg1 p1 p2 p3 p4 0 = (p3 - p1) / 2) ∧
      (seg2 p0 p1 p2 p3 1 = seg2 p1 p2 p3 p4 0 ∧ seg2 p1 p2 p3 p4 0 = p1 - 2 * p2 + p3) := by
  unfold seg seg1 seg2
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-! ## 4. A circle as a rational curve -/

/-- The lifted curve: a parabola on the cone `X² + Y² = W²`. -/
theorem cone_lift (t : ℝ) :
    ((1 - t) ^ 2 + √2 * t * (1 - t)) ^ 2 + (√2 * t * (1 - t) + t ^ 2) ^ 2
      = ((1 - t) ^ 2 + √2 * t * (1 - t) + t ^ 2) ^ 2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (t ^ 2 * (1 - t) ^ 2) * hs

private theorem weight_pos (t : ℝ) : 0 < (1 - t) ^ 2 + √2 * t * (1 - t) + t ^ 2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  have h2 : 0 ≤ 2 - √2 := by nlinarith
  have h1 : t - t ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * t - 1)]
  have h3 : (2 - √2) * (t - t ^ 2) ≤ (2 - √2) * (1 / 4) := mul_le_mul_of_nonneg_left h1 h2
  nlinarith

/-- **A quarter of a circle as a rational quadratic curve**: the control
points `(1, 0)`, `(1, 1)`, `(0, 1)` with the weights `1`, `√2/2`, `1` give a
curve on the unit circle, for every value of the parameter. -/
theorem rational_circle (t : ℝ) :
    (((1 - t) ^ 2 + √2 * t * (1 - t)) / ((1 - t) ^ 2 + √2 * t * (1 - t) + t ^ 2)) ^ 2 +
        ((√2 * t * (1 - t) + t ^ 2) / ((1 - t) ^ 2 + √2 * t * (1 - t) + t ^ 2)) ^ 2 = 1 := by
  have hw := weight_pos t
  rw [div_pow, div_pow, ← add_div, cone_lift, div_self (pow_ne_zero 2 hw.ne')]

/-- At the middle of the parameter the curve is at the middle of the arc. -/
theorem rational_circle_mid :
    ((1 - 1 / 2 : ℝ) ^ 2 + √2 * (1 / 2) * (1 - 1 / 2)) /
        ((1 - 1 / 2 : ℝ) ^ 2 + √2 * (1 / 2) * (1 - 1 / 2) + (1 / 2) ^ 2) = √2 / 2 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √2 := Real.sqrt_nonneg 2
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  linear_combination (-1 / 4 : ℝ) * hs

/-- **No polynomial curve lies on a circle**, except a point: if
`p² + q² = 1` for two real polynomials, both are constants. -/
theorem no_polynomial_circle (p q : Polynomial ℝ) (h : p * p + q * q = 1) :
    p.natDegree = 0 ∧ q.natDegree = 0 := by
  by_contra hcon
  obtain ⟨n, hn⟩ : ∃ n, n = max p.natDegree q.natDegree := ⟨_, rfl⟩
  have hp : p.natDegree ≤ n := hn ▸ le_max_left _ _
  have hq : q.natDegree ≤ n := hn ▸ le_max_right _ _
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exact absurd ⟨by omega, by omega⟩ hcon
    · exact h0
  have hc : (p * p + q * q).coeff (n + n) = p.coeff n * p.coeff n + q.coeff n * q.coeff n := by
    rw [Polynomial.coeff_add, Polynomial.coeff_mul_add_eq_of_natDegree_le hp hp,
      Polynomial.coeff_mul_add_eq_of_natDegree_le hq hq]
  have h1 : (1 : Polynomial ℝ).coeff (n + n) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_one]; omega)
  rw [h, h1] at hc
  obtain ⟨ha, hb⟩ := mul_self_add_mul_self_eq_zero.1 hc.symm
  rcases max_cases p.natDegree q.natDegree with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm] at hn
    rw [hn, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at ha
    rw [ha, Polynomial.natDegree_zero] at hn
    omega
  · rw [hm] at hn
    rw [hn, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at hb
    rw [hb, Polynomial.natDegree_zero] at hn
    omega

/-! ## 5. Surfaces that unroll -/

/-- The determinant of three vectors of space. -/
def det3 (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

/-- A cylinder: the direction of the rulings does not change. -/
theorem cylinder_developable (a1 a2 a3 d1 d2 d3 : ℝ) :
    det3 a1 a2 a3 d1 d2 d3 0 0 0 = 0 := by
  unfold det3
  ring

/-- A cone: all rulings pass through one point. -/
theorem cone_developable (d1 d2 d3 e1 e2 e3 : ℝ) :
    det3 0 0 0 d1 d2 d3 e1 e2 e3 = 0 := by
  unfold det3
  ring

/-- The surface of the tangents of a curve: the ruling is the velocity. -/
theorem tangent_developable (v1 v2 v3 a1 a2 a3 : ℝ) :
    det3 v1 v2 v3 v1 v2 v3 a1 a2 a3 = 0 := by
  unfold det3
  ring

/-- The hyperboloid of one sheet is made of straight lines and still does
not unroll: along the rulings through its waist the determinant is `-1`. -/
theorem hyperboloid_not_developable (u : ℝ) :
    det3 (-sin u) (cos u) 0 (-sin u) (cos u) 1 (-cos u) (-sin u) 0 = -1 := by
  unfold det3
  linear_combination (-1 : ℝ) * sin_sq_add_cos_sq u

/-- **The strain of a spherical cap**: a circle of geodesic radius `a` on a
sphere of radius `R` is shorter than the flat circle of the same radius by
the fraction `1 - sin x / x`, `x = a / R`, which is `x²/6` up to `x⁴/100`. -/
theorem cap_strain {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    x ^ 2 / 6 - x ^ 4 / 100 ≤ 1 - sin x / x ∧ 1 - sin x / x ≤ x ^ 2 / 6 + x ^ 4 / 100 := by
  have hb := Real.sin_bound (x := x) (by rw [abs_of_pos h0]; exact h1)
  rw [abs_of_pos h0] at hb
  obtain ⟨hl, hu⟩ := abs_le.1 hb
  have e : 1 - sin x / x = (x - sin x) / x := by field_simp
  rw [e, le_div_iff₀ h0, div_le_iff₀ h0]
  constructor <;> nlinarith

/-- A cap of radius 1 m on a sphere of radius 10 m: the rim is too long by
one part in six hundred, more than the strain at which mild steel yields. -/
theorem cap_example :
    0.001665 < 1 - sin (1 / 10 : ℝ) / (1 / 10) ∧
      1 - sin (1 / 10 : ℝ) / (1 / 10) < 0.001668 ∧
      (235 / 210000 : ℝ) < 0.00112 ∧ (0.00112 : ℝ) < 0.001665 := by
  obtain ⟨h1, h2⟩ := cap_strain (x := 1 / 10) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · norm_num at h1 ⊢
    linarith
  · norm_num at h2 ⊢
    linarith

/-- A cone whose rulings make the angle `π/6` with the axis unrolls into a
half of a disc. -/
theorem cone_sector {s : ℝ} (hs : s ≠ 0) : 2 * π * (s * sin (π / 6)) / s = π := by
  rw [Real.sin_pi_div_six]
  field_simp

/-! ## 6. Pressure across a streamline -/

/-- **A vortex without rotation**: the speed is `c / r`, Bernoulli's law
gives the pressure `p₀ - ρ (c/r)² / 2`, and its derivative along the radius
is `ρ v² / r`, the gradient that bends the streamlines into circles. -/
theorem vortex_pressure (p0 ρ c : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => p0 - ρ * (c / r) ^ 2 / 2) (ρ * (c / r) ^ 2 / r) r := by
  have e : (fun r : ℝ => p0 - ρ * (c / r) ^ 2 / 2)
      = fun r : ℝ => p0 - (ρ * c ^ 2 / 2) * (r ^ 2)⁻¹ := by
    funext r
    rw [div_pow]
    ring
  rw [e]
  have h2 : HasDerivAt (fun r : ℝ => (r ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r := by
    have h := (hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)
    exact h.congr_deriv (by norm_num)
  exact ((h2.const_mul (ρ * c ^ 2 / 2)).const_sub p0).congr_deriv (by field_simp)

/-- Water at 8 m/s round a bilge of radius 2 m. -/
theorem pressure_example : (1025 : ℝ) * 8 ^ 2 / 2 = 32800 := by norm_num

/-! ## 7. Waves on deep water -/

/-- **The group velocity is half the phase velocity**: for `ω = √(g k)` the
derivative `dω/dk` is `ω / (2k)`. -/
theorem group_half_phase {g k : ℝ} (hg : 0 < g) (hk : 0 < k) :
    HasDerivAt (fun k : ℝ => √(g * k)) (√(g * k) / (2 * k)) k := by
  have hs : 0 < √(g * k) := Real.sqrt_pos.2 (mul_pos hg hk)
  have h2 : √(g * k) ^ 2 = g * k := Real.sq_sqrt (mul_pos hg hk).le
  have h := ((hasDerivAt_id' k).const_mul g).sqrt (by simpa using (mul_pos hg hk).ne')
  refine h.congr_deriv ?_
  rw [div_eq_div_iff (mul_pos two_pos hs).ne' (mul_pos two_pos hk).ne']
  linear_combination (-2 : ℝ) * h2

/-- **The wave that keeps up with a ship** of speed `V` has the length
`2π V²/g`, which is `2π Fr² L` with the Froude number `Fr = V/√(gL)`. -/
theorem froude_wavelength {g L : ℝ} (hg : 0 < g) (hL : 0 < L) (V : ℝ) :
    2 * π * V ^ 2 / g = 2 * π * (V / √(g * L)) ^ 2 * L := by
  rw [div_pow, Real.sq_sqrt (mul_pos hg hL).le]
  field_simp

/-- The hull speed in knots is `1.34` times the square root of the length
in feet. -/
theorem hull_speed_example :
    1.340 < √(9.80665 * 0.3048 / (2 * π)) / (1852 / 3600) ∧
      √(9.80665 * 0.3048 / (2 * π)) / (1852 / 3600) < 1.341 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < 2 * π := by positivity
  constructor
  · rw [lt_div_iff₀ (by norm_num), Real.lt_sqrt (by norm_num), lt_div_iff₀ hp]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num), div_lt_iff₀ hp]
    nlinarith

/-! ## 8. Kelvin's angle

Lengths are measured in units of `V t`, the way the ship has made since it
was at `P = (0, 0)`; the ship is now at `S = (1, 0)`. -/

/-- **The circle of Thales**: the phase of the wave that travels at the
angle `θ` with the speed `V cos θ` is at `Q = cos θ (cos θ, sin θ)`, and `Q`
sees the segment `PS` under a right angle. -/
theorem phase_circle (θ : ℝ) :
    cos θ * cos θ * (cos θ * cos θ - 1) + cos θ * sin θ * (cos θ * sin θ) = 0 := by
  linear_combination (cos θ ^ 2) * sin_sq_add_cos_sq θ

/-- **The circle of the energy**: the energy is half as far from `P`, so,
seen from the ship, at the distance `1 - cos²θ/2` behind and `sin θ cos θ/2`
to the side: on the circle of radius `1/4` about the point `3/4` behind. -/
theorem energy_circle (θ : ℝ) :
    (1 - cos θ ^ 2 / 2 - 3 / 4) ^ 2 + (sin θ * cos θ / 2) ^ 2 = (1 / 4) ^ 2 := by
  linear_combination (cos θ ^ 2 / 4) * sin_sq_add_cos_sq θ

private theorem kelvin_square (θ : ℝ) :
    (√2 * sin θ - cos θ) ^ 2 = 1 + sin θ ^ 2 - 2 * √2 * (sin θ * cos θ) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination (sin θ ^ 2) * hs + sin_sq_add_cos_sq θ

/-- **Kelvin's inequality**: no wave reaches outside the wedge. -/
theorem kelvin_inequality (θ : ℝ) : 2 * √2 * (sin θ * cos θ) ≤ 1 + sin θ ^ 2 := by
  have h := kelvin_square θ
  nlinarith [sq_nonneg (√2 * sin θ - cos θ)]

/-- Equality holds for the wave with `tan θ = 1/√2`. -/
theorem kelvin_equality {θ : ℝ} (h : cos θ = √2 * sin θ) :
    2 * √2 * (sin θ * cos θ) = 1 + sin θ ^ 2 := by
  have h1 := kelvin_square θ
  rw [h, sub_self] at h1
  have h0 : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [h0] at h1
  rw [h]
  linarith

/-- The same as a bound for the direction in which a wave is seen from the
ship. -/
theorem kelvin_bound (θ : ℝ) :
    sin θ * cos θ / 2 / (1 - cos θ ^ 2 / 2) ≤ 1 / (2 * √2) := by
  have h := kelvin_inequality θ
  have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have hd : 0 < 1 - cos θ ^ 2 / 2 := by nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (sin θ)]
  rw [div_le_div_iff₀ hd (by positivity)]
  nlinarith [sin_sq_add_cos_sq θ]

/-- **Kelvin's angle**: the angle whose sine is `1/3` has the tangent
`1/(2√2)`. -/
theorem kelvin_angle : tan (arcsin (1 / 3)) = 1 / (2 * √2) := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
  have e : √(1 - (1 / 3 : ℝ) ^ 2) = 2 * √2 / 3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    linear_combination (4 / 9 : ℝ) * hs
  rw [Real.tan_arcsin, e]
  field_simp

/-- The wave at the edge of the wedge is two thirds as long as the wave that
follows the ship straight behind. -/
theorem cusp_wavelength {θ : ℝ} (h : cos θ = √2 * sin θ) : cos θ ^ 2 = 2 / 3 := by
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : cos θ ^ 2 = 2 * sin θ ^ 2 := by rw [h, mul_pow, hs]
  linarith [sin_sq_add_cos_sq θ]

/-- **The crests**: on the curve `X = cos θ (1 - cos²θ/2)`,
`Y = cos²θ sin θ/2` the phase `(X cos θ - Y sin θ)/cos²θ` is constant. -/
theorem crest_phase (θ : ℝ) :
    cos θ * (1 - cos θ ^ 2 / 2) * cos θ - cos θ ^ 2 * sin θ / 2 * sin θ = cos θ ^ 2 / 2 := by
  linear_combination (-cos θ ^ 2 / 2) * sin_sq_add_cos_sq θ

/-! ## 9. Two systems of waves -/

/-- **Two waves of one length**: the square of their sum never exceeds
`a² + b² + 2ab cos δ`, the square of the amplitude. -/
theorem two_waves (a b δ x : ℝ) :
    (a * cos x + b * cos (x + δ)) ^ 2 ≤ a ^ 2 + b ^ 2 + 2 * a * b * cos δ := by
  rw [cos_add]
  have h1 : (a * cos x + b * (cos x * cos δ - sin x * sin δ)) ^ 2 +
      ((a + b * cos δ) * sin x + b * sin δ * cos x) ^ 2
        = a ^ 2 + b ^ 2 + 2 * a * b * cos δ := by
    linear_combination ((a + b * cos δ) ^ 2 + (b * sin δ) ^ 2) * sin_sq_add_cos_sq x +
      b ^ 2 * sin_sq_add_cos_sq δ
  nlinarith [sq_nonneg ((a + b * cos δ) * sin x + b * sin δ * cos x)]

/-- **A source at the bow and a sink at the stern**: the two waves leave
behind the ship one wave of amplitude `2a |sin(φ/2)|`, `φ = g L / V²`. -/
theorem bow_stern (a x φ : ℝ) :
    a * cos x - a * cos (x - φ) = -2 * a * sin (φ / 2) * sin (x - φ / 2) := by
  have e1 : (x + (x - φ)) / 2 = x - φ / 2 := by ring
  have e2 : (x - (x - φ)) / 2 = φ / 2 := by ring
  rw [← mul_sub, Real.cos_sub_cos, e1, e2]
  ring

/-- **Resistance from the waves left behind**: the energy `ρ g a²/2` per unit
of area travels at half the speed of the ship, so the train grows by `V/2`
per unit of time and the force is `ρ g a² b / 4`. -/
theorem wave_resistance (ρ g a b : ℝ) {V : ℝ} (hV : V ≠ 0) :
    ρ * g * a ^ 2 / 2 * b * (V - V / 2) / V = ρ * g * a ^ 2 * b / 4 := by
  field_simp
  ring

/-- Waves of amplitude 0.5 m across 20 m behind a ship: about 12.6 kN. -/
theorem resistance_example :
    (12564 : ℝ) < 1025 * 9.80665 * 0.5 ^ 2 * 20 / 4 ∧
      (1025 : ℝ) * 9.80665 * 0.5 ^ 2 * 20 / 4 < 12565 := by
  constructor <;> norm_num

end HullForm
