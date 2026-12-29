/-
The logarithm: undoing the exponential (lesson `logarithm_inverse_exponential`).

* The real logarithm as the area under `1/t`: `log_eq_integral`, `integral_scale`,
  `log_mul_by_area`; no power has `1/x` as its derivative (`power_primitive`); the harmonic sum.
* The complex logarithm: all its values (`all_logarithms`), the failure of `log (zw) = log z + log w`
  on one branch (`log_mul_fails`), the covering `exp : ℂ → ℂ \ {0}` (from Mathlib).
* Unwinding: `lift_log` (the integral of `γ'/γ` is a continuous logarithm along the curve) and
  `winding_integer` (around a closed curve it is an integer multiple of `2πi`); circles, powers
  and two poles.
* The logarithm of a matrix: `log_det_eq_trace`, `no_real_log`, `mirror_no_log`, the two
  logarithms of a rotation and `bch_nil` (bridges to `MatrixExp`).
-/
import Mathlib
import SpaceLean.MatrixExp

namespace Logarithm

open intervalIntegral

/-! ## The area under the hyperbola -/

/-- The logarithm is the area under `1/t` from `1` to `x`. -/
theorem log_eq_integral {x : ℝ} (hx : 0 < x) :
    ∫ t in (1:ℝ)..x, t⁻¹ = Real.log x := by
  rw [integral_inv_of_pos one_pos hx, div_one]

/-- Stretching the axis by `a` does not change the area under `1/t`. -/
theorem integral_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in a..a * b, t⁻¹ = ∫ t in (1:ℝ)..b, t⁻¹ := by
  rw [integral_inv_of_pos ha (mul_pos ha hb), integral_inv_of_pos one_pos hb]
  congr 1
  field_simp

/-- Hence the area turns products into sums. -/
theorem log_mul_by_area {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (1:ℝ)..a * b, t⁻¹ = (∫ t in (1:ℝ)..a, t⁻¹) + ∫ t in (1:ℝ)..b, t⁻¹ := by
  rw [log_eq_integral (mul_pos ha hb), log_eq_integral ha, log_eq_integral hb,
    Real.log_mul ha.ne' hb.ne']

/-- The logarithm undoes the exponential, and the exponential undoes the logarithm. -/
theorem log_exp_inverse (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Real.log (Real.exp x) = x ∧ Real.exp (Real.log y) = y :=
  ⟨Real.log_exp x, Real.exp_log hy⟩

/-- Every power except `x⁻¹` is the derivative of a power. -/
theorem power_primitive (n : ℤ) (hn : n ≠ -1) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := by
  have hn' : (n : ℝ) + 1 ≠ 0 := by
    have : n + 1 ≠ 0 := fun h => hn (by omega)
    exact_mod_cast this
  have h := (hasDerivAt_zpow (n + 1) x (Or.inl hx)).div_const ((n : ℝ) + 1)
  convert h using 1
  simp only [add_sub_cancel_right]
  push_cast
  field_simp

/-- The worked example: `ln 2 + ln 3 = ln 6`. -/
theorem log_two_add_log_three : Real.log 2 + Real.log 3 = Real.log 6 := by
  rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num

/-- `ln 2` to four decimals. -/
theorem log_two_bounds : (0.6931 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.6932 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- A power law is a straight line in logarithmic coordinates. -/
theorem power_law {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (a : ℝ) :
    Real.log (c * x ^ a) = Real.log c + a * Real.log x := by
  rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hx a).ne', Real.log_rpow hx]

/-- The harmonic sum lies between two logarithms. -/
theorem harmonic_between (n : ℕ) :
    Real.log (n + 1) ≤ harmonic n ∧ (harmonic n : ℝ) ≤ 1 + Real.log n :=
  ⟨by exact_mod_cast log_add_one_le_harmonic n, harmonic_le_one_add_log n⟩

/-- The worked example: `H₁₀ = 7381 / 2520`. -/
theorem harmonic_ten : harmonic 10 = 7381 / 2520 := by
  simp [harmonic, Finset.sum_range_succ]; norm_num

/-- The constant of Euler and Mascheroni lies between `1/2` and `2/3`. -/
theorem euler_mascheroni_bounds :
    1 / 2 < Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant < 2 / 3 :=
  ⟨Real.one_half_lt_eulerMascheroniConstant, Real.eulerMascheroniConstant_lt_two_thirds⟩

/-- The difference between the harmonic sum and the logarithm tends to that constant. -/
theorem harmonic_sub_log_tendsto :
    Filter.Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n) Filter.atTop
      (nhds Real.eulerMascheroniConstant) :=
  Real.tendsto_harmonic_sub_log

/-- The number `e` is where the area under `1/t` reaches one; `e` to three decimals. -/
theorem area_one : ∫ t in (1:ℝ)..Real.exp 1, t⁻¹ = 1 ∧ (2.718 : ℝ) < Real.exp 1 ∧
    Real.exp 1 < 2.719 :=
  ⟨by rw [log_eq_integral (Real.exp_pos 1), Real.log_exp],
    by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

/-- The series of the logarithm: `Σ xⁿ⁺¹/(n+1) = -ln(1 - x)` for `|x| < 1` (Mathlib). -/
theorem log_series {x : ℝ} (h : |x| < 1) :
    HasSum (fun n : ℕ => x ^ (n + 1) / (n + 1)) (-Real.log (1 - x)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one h

/-! ## The complex logarithm -/

open Complex in
/-- The exponential has the period `2πi`. -/
theorem exp_period (z : ℂ) : exp (z + 2 * Real.pi * I) = exp z := exp_periodic z

open Complex in
/-- All the logarithms of `z ≠ 0`: one of them, plus the multiples of `2πi`. -/
theorem all_logarithms {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    exp w = z ↔ ∃ n : ℤ, w = log z + n * (2 * Real.pi * I) := by
  rw [← exp_eq_exp_iff_exists_int, exp_log hz]

open Complex in
/-- The principal value: the real part is the logarithm of the modulus, the imaginary part is
the argument. -/
theorem log_parts (z : ℂ) : (log z).re = Real.log ‖z‖ ∧ (log z).im = arg z :=
  ⟨log_re z, log_im z⟩

open Complex in
/-- On one branch the logarithm of a product is not the sum of the logarithms. -/
theorem log_mul_fails : log ((-1) * (-1)) ≠ log (-1) + log (-1) := by
  rw [neg_one_mul, neg_neg, log_one, log_neg_one]
  intro h
  have h2 := congrArg Complex.im h
  simp at h2
  linarith [Real.pi_pos]

open Complex in
/-- On the negative real axis the principal logarithm has the imaginary part `π`: the cut. -/
theorem log_on_cut {x : ℝ} (hx : x < 0) : (log (x : ℂ)).im = Real.pi := by
  rw [log_im, arg_ofReal_of_neg hx]

open Complex in
/-- **Bridge to lesson `linear_systems_matrix_exponential`.** On the unit circle the principal logarithm undoes Euler's formula for
the angles between `-π` and `π`. -/
theorem log_unit_circle {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    log (Real.cos θ • (1:ℂ) + Real.sin θ • I) = θ * I := by
  have h := MatrixExp.euler θ
  rw [← h]
  have he : NormedSpace.exp (θ • I) = exp (θ * I) := by
    rw [Complex.exp_eq_exp_ℂ]; simp
  rw [he]
  exact log_exp (by simpa using h1) (by simpa using h2)

/-- The exponential is a covering map of the plane onto the plane without the origin (Mathlib). -/
theorem exp_covering :
    IsCoveringMap fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : {z : ℂ // z ≠ 0}) :=
  Complex.isCoveringMap_exp

/-! ## Unwinding -/

section Unwinding
open Complex

variable (γ γ' : ℝ → ℂ)

/-- Along a curve that avoids the origin, the integral of `γ'/γ` is a continuous logarithm:
`γ t = γ a · exp (∫ₐᵗ γ'/γ)`. -/
theorem lift_log (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hc : Continuous γ')
    (h0 : ∀ t, γ t ≠ 0) (a t : ℝ) : γ t = γ a * exp (∫ s in a..t, γ' s / γ s) := by
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hcont : Continuous fun s => γ' s / γ s := hc.div hγc h0
  have hg : ∀ u, HasDerivAt (fun u => ∫ s in a..u, γ' s / γ s) (γ' u / γ u) u := fun u =>
    (hcont.integral_hasStrictDerivAt a u).hasDerivAt
  have hh : ∀ u, HasDerivAt (fun u => γ u * exp (-∫ s in a..u, γ' s / γ s)) 0 u := by
    intro u
    have h := (hγ u).mul ((hg u).neg.cexp)
    convert h using 1
    field_simp [h0 u]
    ring
  have hconst := is_const_of_deriv_eq_zero (fun u => (hh u).differentiableAt)
    (fun u => (hh u).deriv) t a
  simp only [integral_same, neg_zero, exp_zero, mul_one] at hconst
  rw [← hconst, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-- **The integral of `dz/z` counts windings.** Around a closed curve that avoids the origin it
is an integer multiple of `2πi`. -/
theorem winding_integer (hγ : ∀ t, HasDerivAt γ (γ' t) t) (hc : Continuous γ')
    (h0 : ∀ t, γ t ≠ 0) (a b : ℝ) (hab : γ a = γ b) :
    ∃ n : ℤ, ∫ t in a..b, γ' t / γ t = n * (2 * Real.pi * I) := by
  have h := lift_log γ γ' hγ hc h0 a b
  rw [← hab] at h
  have h1 : exp (∫ s in a..b, γ' s / γ s) = 1 := by
    have := mul_left_cancel₀ (h0 a) (h.symm.trans (mul_one _).symm)
    exact this
  exact exp_eq_one_iff.1 h1

/-- The circle about `c` run `n` times: the integral of `dz/(z - c)` is `2πi·n`. -/
theorem winding_circle (c : ℂ) {R : ℝ} (hR : R ≠ 0) (n : ℤ) :
    ∫ θ in (0:ℝ)..2 * Real.pi * n,
        (R * exp (θ * I) * I) / (c + R * exp (θ * I) - c) = n * (2 * Real.pi * I) := by
  have h : ∀ θ : ℝ, (R * exp (θ * I) * I) / (c + R * exp (θ * I) - c) = I := by
    intro θ
    have : (R : ℂ) * exp (θ * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hR) (exp_ne_zero _)
    field_simp
    ring
  simp only [h, integral_const, sub_zero]
  simp
  ring

open Metric in
/-- Once around a circle with the pole inside: `2πi` (Mathlib). -/
theorem circle_inside {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    (∮ z in C(c, R), (z - w)⁻¹) = 2 * Real.pi * I :=
  circleIntegral.integral_sub_inv_of_mem_ball hw

open Metric in
/-- With the pole outside the circle the integral is zero. -/
theorem circle_outside {c w : ℂ} {R : ℝ} (hR : 0 ≤ R) (hw : w ∉ closedBall c R) :
    (∮ z in C(c, R), (z - w)⁻¹) = 0 := by
  have hne : ∀ z ∈ closedBall c R, z - w ≠ 0 := fun z hz h =>
    hw (by rwa [← sub_eq_zero.1 h])
  refine circleIntegral_eq_zero_of_differentiable_on_off_countable hR Set.countable_empty ?_ ?_
  · exact (continuousOn_id.sub continuousOn_const).inv₀ hne
  · intro z hz
    exact (differentiableAt_id.sub (differentiableAt_const w)).inv
      (hne z (ball_subset_closedBall hz.1))

/-- Every other power of `z - c` has a single-valued primitive, and its integral is zero. -/
theorem power_no_residue (c : ℂ) (R : ℝ) {n : ℤ} (hn : n ≠ -1) :
    (∮ z in C(c, R), (z - c) ^ n) = 0 :=
  circleIntegral.integral_sub_zpow_of_ne hn c c R

open Metric in
/-- The residue is the coefficient of `(z - c)⁻¹`: the other terms do not contribute. -/
theorem residue_laurent (c a b : ℂ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(c, R), (a * (z - c)⁻¹ + b * (z - c) ^ (-2 : ℤ))) = 2 * Real.pi * I * a := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have h1 : CircleIntegrable (fun z => a * (z - c)⁻¹) c R :=
    (circleIntegrable_sub_inv_iff.2 (Or.inr (by
      simp [abs_of_pos hR, hR.ne]))).const_mul a
  have h2 : CircleIntegrable (fun z => b * (z - c) ^ (-2 : ℤ)) c R :=
    (circleIntegrable_sub_zpow_iff.2 (Or.inr (Or.inr (by
      simp [abs_of_pos hR, hR.ne])))).const_mul b
  rw [circleIntegral.integral_add h1 h2, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul, circle_inside hc,
    power_no_residue c R (by norm_num), mul_zero, add_zero]
  ring

open Metric in
/-- The argument principle for a power: the logarithmic derivative of `(z - c)^m` is
`m/(z - c)`, and its integral counts the order `m`. -/
theorem argument_principle_power (c : ℂ) (m : ℤ) {R : ℝ} (hR : 0 < R) :
    (∮ z in C(c, R), (m : ℂ) * (z - c)⁻¹) = 2 * Real.pi * I * m := by
  rw [circleIntegral.integral_const_mul, circle_inside (mem_ball_self hR)]
  ring

open Metric in
/-- Two simple poles inside the circle: the windings add. -/
theorem two_poles {c a b : ℂ} {R : ℝ} (ha : a ∈ ball c R) (hb : b ∈ ball c R) :
    (∮ z in C(c, R), ((z - a)⁻¹ + (z - b)⁻¹)) = 2 * (2 * Real.pi * I) := by
  have hR : 0 < R := pos_of_mem_ball ha
  have hi : ∀ w ∈ ball c R, CircleIntegrable (fun z => (z - w)⁻¹) c R := fun w hw =>
    circleIntegrable_sub_inv_iff.2 (Or.inr (by
      rw [abs_of_pos hR, mem_sphere]; exact (mem_ball.1 hw).ne))
  rw [circleIntegral.integral_add (hi a ha) (hi b hb), circle_inside ha, circle_inside hb]
  ring

end Unwinding

/-! ## The logarithm of a matrix -/

section Matrices
open NormedSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Liouville's formula read backwards: the logarithm of the determinant is the trace of a
logarithm. -/
theorem log_det_eq_trace (A : Matrix n n ℝ) : Real.log (exp A).det = A.trace := by
  rw [MatrixExp.det_exp, Real.log_exp]

/-- A real matrix whose determinant is not positive has no real logarithm. -/
theorem no_real_log (B : Matrix n n ℝ) (hB : B.det ≤ 0) :
    ¬ ∃ A : Matrix n n ℝ, exp A = B := by
  rintro ⟨A, rfl⟩
  rw [MatrixExp.det_exp] at hB
  exact absurd (Real.exp_pos _) (not_lt.2 hB)

/-- A mirror of the plane is not the exponential of any real matrix. -/
theorem mirror_no_log : ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℝ, exp A = !![1, 0; 0, -1] :=
  no_real_log _ (by simp [Matrix.det_fin_two])

/-- **Bridge to lesson `linear_systems_matrix_exponential`.** A rotation has many logarithms: the angles `θ` and `θ + 2π` give the
same matrix. -/
theorem log_rotation_not_unique (θ : ℝ) :
    exp ((θ + 2 * Real.pi) • !![(0:ℝ), -1; 1, 0]) = exp (θ • !![(0:ℝ), -1; 1, 0]) := by
  rw [MatrixExp.exp_rotation, MatrixExp.exp_rotation]
  simp

/-- Reading the angle off a rotation: `(θ / 2 sin θ)(R - Rᵀ) = θ J` when `sin θ ≠ 0`; the
second matrix is the transpose of the first, written out. -/
theorem log_rotation_formula {θ : ℝ} (h : Real.sin θ ≠ 0) :
    (θ / (2 * Real.sin θ)) •
        (!![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] -
          !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]) =
      θ • !![(0:ℝ), -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- `-1` has a real logarithm in dimension two, the half-turn: the matrix twin of `log (-1) = πi`. -/
theorem neg_one_has_log :
    exp (Real.pi • !![(0:ℝ), -1; 1, 0]) = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [MatrixExp.exp_rotation]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **Bridge to lesson `linear_systems_matrix_exponential`.** In Nil the formula of Baker, Campbell and Hausdorff stops after the
first bracket: `e^X e^Y = e^{X + Y + [X, Y]/2}`. -/
theorem bch_nil (a b c a' b' c' : ℝ) :
    exp (!![(0:ℝ), a, c; 0, 0, b; 0, 0, 0]) *
        exp (!![(0:ℝ), a', c'; 0, 0, b'; 0, 0, 0]) =
      exp (!![(0:ℝ), a, c; 0, 0, b; 0, 0, 0] +
          !![(0:ℝ), a', c'; 0, 0, b'; 0, 0, 0] +
        (1 / 2 : ℝ) • (!![(0:ℝ), a, c; 0, 0, b; 0, 0, 0] *
            !![(0:ℝ), a', c'; 0, 0, b'; 0, 0, 0] -
          !![(0:ℝ), a', c'; 0, 0, b'; 0, 0, 0] *
            !![(0:ℝ), a, c; 0, 0, b; 0, 0, 0])) := by
  have h : !![(0:ℝ), a, c; 0, 0, b; 0, 0, 0] + !![(0:ℝ), a', c'; 0, 0, b'; 0, 0, 0] +
      (1 / 2 : ℝ) • (!![(0:ℝ), a, c; 0, 0, b; 0, 0, 0] * !![(0:ℝ), a', c'; 0, 0, b'; 0, 0, 0] -
        !![(0:ℝ), a', c'; 0, 0, b'; 0, 0, 0] * !![(0:ℝ), a, c; 0, 0, b; 0, 0, 0]) =
      !![(0:ℝ), a + a', c + c' + (a * b' - a' * b) / 2; 0, 0, b + b'; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring
  rw [h, MatrixExp.exp_heisenberg, MatrixExp.exp_heisenberg, MatrixExp.exp_heisenberg]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · ring
  · ring
  · ring

end Matrices

end Logarithm
