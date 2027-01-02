/-
Energy landscapes and Morse theory
(lesson `energy_landscapes_morse`).

* Flat points: when a point is not an extremum (`pass_of_curves`); the
  landscape `x³ - 3x + y²` with its valley, its pass and Morse's coordinates
  at the pass (`hill_critical`, `hill_valley`, `hill_pass`, `hill_morse`);
  the monkey saddle and how it splits into two passes (`monkey`,
  `monkey_split`).
* Topology from flat points: the upright torus with its four flat points
  (`torus_critical`, `torus_hessian`, `torus_table`); counting with signs
  (`morse_numbers`); the strong Morse inequalities give the weak ones and
  Morse's formula (`strong_to_weak`), so a surface of genus `g` needs
  `2g + 2` flat points and the torus four (`genus_points`,
  `torus_four_points`); three flat points on a torus when one is degenerate
  (`three_points`, `three_points_hessian`); the flow of `-∇f/‖∇f‖²` lowers
  the water at the speed one (`descent_unit_speed`, `sublevel_pressed_down`).
* Mountain passes: the double well, whose pass is the lowest highest point
  of the paths between the valleys (`well_critical`, `well_points`,
  `well_pass`); a pass that escapes to infinity (`trap_no_pass`); the
  prefactor of Eyring and Kramers (`kramers_prefactor`, `noise_halved`);
  Eyring's rate in numbers (`eyring_scales`, `eyring_example`,
  `eyring_ten_kelvin`, `eyring_tenfold`, `catalyst_hundredfold`); tunnelling
  under the pass (`tunnel_mass_scaling`, `isotope_effect`,
  `crossover_temperature`).
* The soap film between two rings: the derivative of the hyperbolic tangent
  (`hasDerivAt_tanh`); the fold `t* tanh t* = 1` (`fold_exists`,
  `tFold_bounds`, `tFold_unique`); two catenoids, one, or none
  (`boundary_condition`, `span_fold`, `catenoid_count`); the areas
  (`catenoid_area`, `area_slope`, `area_fold`), the distance of equal areas
  (`equal_exists`, `area_lt_one_iff`, `equal_span`), the thin catenoid has
  more area than the fat one and than the two discs (`thin_more_area`,
  `thin_more_than_discs`); the numbers of the text (`film_at_one`,
  `film_at_wide`, `film_barrier`); the fold of a landscape and the law of the
  power `3/2` (`unfolding_fold`, `fold_coefficient`).
* Stability of the film: the Jacobi field `1 - s tanh s` and the family of
  catenoids (`jacobi_hasDerivAt`, `jacobi_equation`, `family_derivative`);
  Jacobi's trick (`jacobi_trick`, `jacobi_trick_nonneg`, `jacobi_trick_pos`);
  the fat catenoid is stable, the fold has a zero mode, the thin catenoid is
  unstable (`fat_stable`, `fold_zero_mode`, `thin_unstable`); the well of
  Pöschl and Teller is the curvature of the catenoid, and the modes with
  `cos mθ` stay positive (`potential_is_curvature`, `sech_equation`,
  `poschl_teller_bound`, `angular_modes_stable`, `angular_second_variation`).
* Sheets of energy: the avoided crossing and its smallest gap
  (`avoided_levels`, `smallest_gap`); the salt molecule (`salt_crossing`,
  `coulomb_angstrom`); the probability of Landau and Zener, its scalings, its
  two limits and the numbers of the example (`landauZener_range`,
  `landauZener_only_ratio`, `landauZener_twice_fast`,
  `landauZener_half_coupling`, `landauZener_fast`, `landauZener_slow`,
  `landauZener_example`); the conical intersection (`cone_sheets`,
  `cone_tip`).
* Witten's deformation in one variable: the deformed derivative and its
  adjoint (`witten_conjugation`, `witten_adjoint`); the two exact zero modes
  on the circle (`witten_circle`, `witten_circle_peaks`); the harmonic well
  and the count of zero modes (`witten_well`, `witten_oscillator`,
  `witten_zero_mode`); the deformed Laplacian is the generator of the noisy
  gradient flow (`witten_is_kramers`).
* The first exercise: the flat points of `x³ + y³ - 3xy` (`folium_critical`,
  `folium_hessian`, `folium_points`).

Cited in the lesson and not proved here: the Morse lemma and Morse's formula
on a general manifold, Reeb's theorem, the mountain pass theorem in general,
the laws of Eyring and of Kramers, the semiclassical formula of tunnelling,
the formula of the second variation of area, the law of the power `3/2` as a
limit, the formula of Landau and Zener itself, and the theorems of Hodge and
of Witten on a manifold.
-/
import Mathlib
import SpaceLean.QMAdiabatic
import SpaceLean.SurfaceMetric

namespace Landscape

open Real Filter Topology Set
open scoped RealInnerProductSpace Gradient

/-! ### Numbers: the exponential between two decimals -/

/-- Eight terms of the exponential series. -/
private noncomputable def expSum (x : ℝ) : ℝ :=
  1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 + x ^ 7 / 5040

private theorem exp_taylor {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    expSum x ≤ exp x ∧ exp x ≤ expSum x + x ^ 8 / 35000 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg h0 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    unfold expSum
    linarith
  · have h := Real.exp_bound' h0 h1 (n := 8) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    unfold expSum
    linarith [pow_nonneg h0 8]

private theorem exp_nat (n : ℕ) : exp (n : ℝ) = exp 1 ^ n := by
  rw [← Real.exp_natCast_mul, mul_one]

/-- A lower bound of `exp y` for `y = n + x` with `0 ≤ x ≤ 1`. -/
private theorem exp_lower (n : ℕ) {x y c : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hy : y = n + x)
    (hc : c < 2.7182818283 ^ n * expSum x) : c < exp y := by
  have e : exp y = exp 1 ^ n * exp x := by rw [hy, exp_add, exp_nat]
  have h3 : (2.7182818283 : ℝ) ^ n ≤ exp 1 ^ n :=
    pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n
  have h4 : 0 ≤ expSum x := by unfold expSum; positivity
  calc c < 2.7182818283 ^ n * expSum x := hc
    _ ≤ exp 1 ^ n * exp x := mul_le_mul h3 (exp_taylor h0 h1).1 h4 (by positivity)
    _ = exp y := e.symm

/-- An upper bound of `exp y` for `y = n + x` with `0 ≤ x ≤ 1`. -/
private theorem exp_upper (n : ℕ) {x y c : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (hy : y = n + x)
    (hc : 2.7182818286 ^ n * (expSum x + x ^ 8 / 35000) < c) : exp y < c := by
  have e : exp y = exp 1 ^ n * exp x := by rw [hy, exp_add, exp_nat]
  have h3 : exp 1 ^ n ≤ (2.7182818286 : ℝ) ^ n :=
    pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le n
  calc exp y = exp 1 ^ n * exp x := e
    _ ≤ 2.7182818286 ^ n * (expSum x + x ^ 8 / 35000) :=
        mul_le_mul h3 (exp_taylor h0 h1).2 (exp_pos x).le (by positivity)
    _ < c := hc

/-- The hyperbolic cosine between two numbers, from two bounds of the exponential. -/
private theorem cosh_bounds {x lo hi : ℝ} (hlo : 0 < lo) (h1 : lo < exp x) (h2 : exp x < hi) :
    (lo + hi⁻¹) / 2 < cosh x ∧ cosh x < (hi + lo⁻¹) / 2 := by
  have hhi : 0 < hi := (exp_pos x).trans h2
  have e1 : hi⁻¹ < (exp x)⁻¹ := (inv_lt_inv₀ hhi (exp_pos x)).2 h2
  have e2 : (exp x)⁻¹ < lo⁻¹ := (inv_lt_inv₀ (exp_pos x) hlo).2 h1
  rw [cosh_eq, exp_neg]
  constructor <;> linarith

/-- The exponential between two numbers, when its argument is between two decimals. -/
private theorem exp_between {y lo hi L U : ℝ} (h1 : lo < y) (h2 : y < hi) (hL : L < exp lo)
    (hU : exp hi < U) : L < exp y ∧ exp y < U :=
  ⟨hL.trans (exp_lt_exp.2 h1), (exp_lt_exp.2 h2).trans hU⟩

/-- The same for `e^{-y}`: from `el < e^{lo}` and `e^{hi} < eh`. -/
private theorem exp_neg_between {y lo hi el eh L U : ℝ} (h1 : lo < y) (h2 : y < hi)
    (hel : el < exp lo) (heh : exp hi < eh) (hL0 : 0 < L) (hL : L * eh ≤ 1) (hU0 : 0 < U)
    (hU : 1 ≤ U * el) : L < exp (-y) ∧ exp (-y) < U := by
  have hy1 : el < exp y := hel.trans (exp_lt_exp.2 h1)
  have hy2 : exp y < eh := (exp_lt_exp.2 h2).trans heh
  have hp := exp_pos y
  rw [exp_neg, inv_eq_one_div]
  constructor
  · rw [lt_div_iff₀ hp]
    linarith [mul_lt_mul_of_pos_left hy2 hL0]
  · rw [div_lt_iff₀ hp]
    linarith [mul_lt_mul_of_pos_left hy1 hU0]

/-- A quotient by `π` between two numbers. -/
private theorem div_pi_between {K lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h1 : lo * 3.141593 < K) (h2 : K < hi * 3.141592) : lo < K / π ∧ K / π < hi := by
  constructor
  · rw [lt_div_iff₀ pi_pos]
    nlinarith [mul_nonneg hlo (sub_nonneg.2 pi_lt_d6.le)]
  · rw [div_lt_iff₀ pi_pos]
    nlinarith [mul_nonneg hhi (sub_nonneg.2 pi_gt_d6.le)]

/-! ## 1. Flat points: a valley, a pass, a monkey saddle -/

/-- **No extremum**: along one curve through `p` the function is smaller than at `p`, along another
one it is larger. -/
theorem pass_of_curves {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {γ δ : ℝ → ℝ × ℝ} (hγ : ContinuousAt γ 0)
    (hδ : ContinuousAt δ 0) (hγ0 : γ 0 = p) (hδ0 : δ 0 = p) {r : ℝ} (hr : 0 < r)
    (h1 : ∀ u, 0 < u → u < r → f (γ u) < f p) (h2 : ∀ u, 0 < u → u < r → f p < f (δ u)) :
    ¬IsLocalMin f p ∧ ¬IsLocalMax f p := by
  have key : ∀ {c : ℝ → ℝ × ℝ}, ContinuousAt c 0 → c 0 = p → ∀ {P : ℝ × ℝ → Prop},
      (∀ᶠ x in 𝓝 p, P x) → ∃ u, 0 < u ∧ u < r ∧ P (c u) := by
    intro c hc hc0 P hP
    have h3 : ∀ᶠ u in 𝓝 (0 : ℝ), P (c u) := by
      have : Tendsto c (𝓝 0) (𝓝 p) := by rw [← hc0]; exact hc
      exact this.eventually hP
    have h4 : ∀ᶠ u in 𝓝[>] (0 : ℝ), P (c u) ∧ u ∈ Ioo 0 r :=
      (h3.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hr)
    obtain ⟨u, hu, hu2⟩ := h4.exists
    exact ⟨u, hu2.1, hu2.2, hu⟩
  constructor
  · intro h
    obtain ⟨u, hu0, hur, hu⟩ := key hγ hγ0 h
    exact absurd (h1 u hu0 hur) (not_lt.mpr hu)
  · intro h
    obtain ⟨u, hu0, hur, hu⟩ := key hδ hδ0 h
    exact absurd (h2 u hu0 hur) (not_lt.mpr hu)

/-- The landscape `x³ - 3x + y²` of §1.C. -/
def hill (p : ℝ × ℝ) : ℝ := p.1 ^ 3 - 3 * p.1 + p.2 ^ 2

theorem hill_gradient (x y : ℝ) : HasDerivAt (fun x => hill (x, y)) (3 * x ^ 2 - 3) x ∧
    HasDerivAt (fun y => hill (x, y)) (2 * y) y := by
  constructor
  · have h := (((hasDerivAt_id x).pow 3).sub ((hasDerivAt_id x).const_mul 3)).add_const (y ^ 2)
    exact h.congr_deriv (by simp)
  · have h := ((hasDerivAt_id y).pow 2).const_add (x ^ 3 - 3 * x)
    exact h.congr_deriv (by simp)

/-- Its two flat points. -/
theorem hill_critical (x y : ℝ) :
    3 * x ^ 2 - 3 = 0 ∧ 2 * y = 0 ↔ (x = 1 ∨ x = -1) ∧ y = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h : (x - 1) * (x + 1) = 0 := by linear_combination h1 / 3
    refine ⟨?_, by linarith⟩
    rcases mul_eq_zero.mp h with h | h
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · rintro ⟨rfl | rfl, rfl⟩ <;> norm_num

/-- **The valley**: `(1, 0)` is a local minimum, at the height `-2`. -/
theorem hill_valley : IsLocalMin hill (1, 0) ∧ hill (1, 0) = -2 := by
  refine ⟨?_, by norm_num [hill]⟩
  have h : {p : ℝ × ℝ | -2 < p.1} ∈ 𝓝 ((1 : ℝ), (0 : ℝ)) :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num)
  filter_upwards [h] with p hp
  have hp' : (0 : ℝ) ≤ p.1 + 2 := by have : -2 < p.1 := hp; linarith
  simp only [hill]
  nlinarith [mul_nonneg (sq_nonneg (p.1 - 1)) hp', sq_nonneg p.2]

/-- **The pass**: `(-1, 0)` is not an extremum; its height is `2`, so the barrier is `4`. -/
theorem hill_pass : (¬IsLocalMin hill (-1, 0) ∧ ¬IsLocalMax hill (-1, 0)) ∧ hill (-1, 0) = 2 ∧
    hill (-1, 0) - hill (1, 0) = 4 := by
  refine ⟨?_, by norm_num [hill], by norm_num [hill]⟩
  refine pass_of_curves (γ := fun u => (-1 + u, 0)) (δ := fun u => (-1, u)) (by fun_prop)
    (by fun_prop) (by simp) (by simp) one_pos (fun u h0 h1 => ?_) fun u h0 h1 => ?_
  · simp only [hill]
    nlinarith [mul_pos (pow_pos h0 2) (by linarith : (0 : ℝ) < 3 - u)]
  · simp only [hill]
    nlinarith [pow_pos h0 2]

/-- **Morse's coordinates at the pass**, written down: with `X = u √(3 - u)` and `Y = y` the
function is exactly `2 - X² + Y²`. -/
theorem hill_morse {u : ℝ} (hu : u ≤ 3) (y : ℝ) :
    hill (-1 + u, y) = 2 - (u * √(3 - u)) ^ 2 + y ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  simp only [hill]
  ring

/-- **The monkey saddle** `x³ - 3xy²`: its first and second derivatives; all the second ones vanish
at the origin. -/
theorem monkey (x y : ℝ) :
    (HasDerivAt (fun x => x ^ 3 - 3 * x * y ^ 2) (3 * x ^ 2 - 3 * y ^ 2) x ∧
      HasDerivAt (fun y => x ^ 3 - 3 * x * y ^ 2) (-6 * x * y) y) ∧
    (HasDerivAt (fun x => 3 * x ^ 2 - 3 * y ^ 2) (6 * x) x ∧
      HasDerivAt (fun y => 3 * x ^ 2 - 3 * y ^ 2) (-6 * y) y ∧
      HasDerivAt (fun y => -6 * x * y) (-6 * x) y) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h := ((hasDerivAt_id x).pow 3).sub (((hasDerivAt_id x).const_mul 3).mul_const (y ^ 2))
    exact h.congr_deriv (by simp)
  · have h := (((hasDerivAt_id y).pow 2).const_mul (3 * x)).const_sub (x ^ 3)
    exact h.congr_deriv (by simp; ring)
  · have h := (((hasDerivAt_id x).pow 2).const_mul 3).sub_const (3 * y ^ 2)
    exact h.congr_deriv (by simp; ring)
  · have h := (((hasDerivAt_id y).pow 2).const_mul 3).const_sub (3 * x ^ 2)
    exact h.congr_deriv (by simp; ring)
  · have h := (hasDerivAt_id y).const_mul (-6 * x)
    exact h.congr_deriv (by simp)

/-- **The monkey saddle splits**: after adding `-ε x` there are two flat points, `(±√(ε/3), 0)`, and
at both the determinant of the Hessian matrix is `-12 ε < 0`: two ordinary passes. -/
theorem monkey_split {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    (3 * x ^ 2 - 3 * y ^ 2 - ε = 0 ∧ -6 * x * y = 0 ↔
      y = 0 ∧ (x = √(ε / 3) ∨ x = -√(ε / 3))) ∧
    (y = 0 → x ^ 2 = ε / 3 → 6 * x * (-6 * x) - (-6 * y) ^ 2 = -12 * ε) := by
  have hs : √(ε / 3) ^ 2 = ε / 3 := Real.sq_sqrt (by positivity)
  refine ⟨⟨?_, ?_⟩, fun hy hx => by rw [hy]; linear_combination -36 * hx⟩
  · rintro ⟨h1, h2⟩
    have h3 : x * y = 0 := by linarith
    rcases mul_eq_zero.mp h3 with rfl | rfl
    · nlinarith [sq_nonneg y]
    · refine ⟨rfl, eq_or_eq_neg_of_sq_eq_sq _ _ ?_⟩
      rw [hs]
      linarith
  · rintro ⟨rfl, h | h⟩ <;> rw [h] <;> refine ⟨?_, by ring⟩
    · linear_combination 3 * hs
    · linear_combination 3 * hs

/-! ## 2. Topology from flat points -/

/-- The height of a torus that stands on its edge: the tube has the radius `1`, its centre circle
the radius `2`. -/
noncomputable def torusHeight (θ φ : ℝ) : ℝ := (2 + cos φ) * cos θ

theorem torus_gradient (θ φ : ℝ) :
    HasDerivAt (fun θ => torusHeight θ φ) (-(2 + cos φ) * sin θ) θ ∧
      HasDerivAt (fun φ => torusHeight θ φ) (-sin φ * cos θ) φ := by
  constructor
  · exact ((hasDerivAt_cos θ).const_mul (2 + cos φ)).congr_deriv (by ring)
  · exact (((hasDerivAt_cos φ).const_add 2).mul_const (cos θ)).congr_deriv (by ring)

/-- The four flat points of the torus: `sin θ = sin φ = 0`. -/
theorem torus_critical (θ φ : ℝ) :
    -(2 + cos φ) * sin θ = 0 ∧ -sin φ * cos θ = 0 ↔ sin θ = 0 ∧ sin φ = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 0 < 2 + cos φ := by linarith [neg_one_le_cos φ]
    have h4 : sin θ = 0 := by
      rcases mul_eq_zero.mp h1 with h | h
      · linarith
      · exact h
    refine ⟨h4, ?_⟩
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · have := sin_sq_add_cos_sq θ
      rw [h4, h] at this
      norm_num at this
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    simp

/-- The second derivatives of the height. -/
theorem torus_hessian (θ φ : ℝ) :
    HasDerivAt (fun θ => -(2 + cos φ) * sin θ) (-(2 + cos φ) * cos θ) θ ∧
      HasDerivAt (fun φ => -sin φ * cos θ) (-cos φ * cos θ) φ ∧
      HasDerivAt (fun φ => -(2 + cos φ) * sin θ) (sin φ * sin θ) φ := by
  refine ⟨?_, ?_, ?_⟩
  · exact (hasDerivAt_sin θ).const_mul _
  · exact ((hasDerivAt_sin φ).neg.mul_const (cos θ)).congr_deriv (by ring)
  · exact ((((hasDerivAt_cos φ).const_add 2).neg).mul_const (sin θ)).congr_deriv (by ring)

/-- **The table of the torus**: the heights `-3, -1, 1, 3` and the two diagonal entries of the
Hessian matrix at the four flat points, whose indices are `0, 1, 1, 2`. -/
theorem torus_table :
    (torusHeight π 0 = -3 ∧ -(2 + cos 0) * cos π = 3 ∧ -cos 0 * cos π = 1) ∧
    (torusHeight π π = -1 ∧ -(2 + cos π) * cos π = 1 ∧ -cos π * cos π = -1) ∧
    (torusHeight 0 π = 1 ∧ -(2 + cos π) * cos 0 = -1 ∧ -cos π * cos 0 = 1) ∧
    (torusHeight 0 0 = 3 ∧ -(2 + cos 0) * cos 0 = -3 ∧ -cos 0 * cos 0 = -1) := by
  simp only [torusHeight, cos_pi, cos_zero]
  norm_num

/-- **Counting with signs**: the torus `1 - 2 + 1 = 0`, the steps of the rising water, and a surface
with one minimum, six saddles and one maximum, whose genus is three. -/
theorem morse_numbers : ((1 : ℤ) - 1 - 1 + 1 = 0 ∧ (1 : ℤ) - 2 + 1 = 0) ∧
    ((0 : ℤ) + 1 = 1 ∧ (1 : ℤ) - 1 = 0 ∧ (0 : ℤ) - 1 = -1 ∧ (-1 : ℤ) + 1 = 0) ∧
    ((1 : ℤ) - 6 + 1 = -4 ∧ ∀ g : ℤ, 2 - 2 * g = -4 ↔ g = 3) := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun g => ⟨fun h => by linarith, fun h => by
    rw [h]; norm_num⟩⟩

open Polynomial in
/-- **The strong Morse inequalities give the weak ones and Morse's formula.** Let `C` count the flat
points by their index and `B` the holes by their dimension. If `C - B = (1 + s) Q` with a polynomial
`Q` without negative coefficients, then `c_k ≥ b_k` for every `k`, and the two alternating sums are
equal. -/
theorem strong_to_weak {C B Q : ℤ[X]} (h : C - B = (1 + X) * Q) (hQ : ∀ k, 0 ≤ Q.coeff k) :
    (∀ k, B.coeff k ≤ C.coeff k) ∧ C.eval (-1) = B.eval (-1) := by
  constructor
  · intro k
    have e : C.coeff k - B.coeff k = ((1 + X) * Q).coeff k := by rw [← h, coeff_sub]
    rw [add_mul, one_mul, coeff_add] at e
    cases k with
    | zero =>
      rw [coeff_X_mul_zero, add_zero] at e
      linarith [hQ 0]
    | succ k =>
      rw [coeff_X_mul] at e
      linarith [hQ k, hQ (k + 1)]
  · have e := congrArg (eval (-1)) h
    simp only [eval_sub, eval_mul, eval_add, eval_one, eval_X] at e
    linarith

/-- **Three flat points on a torus.** The function `sin x + sin y + sin (x + y)` has exactly three
flat points on the torus: the two with `cos x = cos y = 1/2` and `sin x = sin y`, and the point
`(π, π)`. -/
theorem three_points (x y : ℝ) : cos x + cos (x + y) = 0 ∧ cos y + cos (x + y) = 0 ↔
    (cos x = 1 / 2 ∧ cos y = 1 / 2 ∧ sin y = sin x) ∨ (cos x = -1 ∧ cos y = -1) := by
  have hx := sin_sq_add_cos_sq x
  have hy := sin_sq_add_cos_sq y
  rw [cos_add]
  constructor
  · rintro ⟨h1, h2⟩
    have hc : cos y = cos x := by linarith
    rw [hc] at hy h1 h2
    have hs : (sin y - sin x) * (sin y + sin x) = 0 := by linear_combination hy - hx
    rcases mul_eq_zero.mp hs with h | h
    · have e : sin y = sin x := by linarith
      rw [e] at h2
      have h3 : (2 * cos x - 1) * (cos x + 1) = 0 := by linear_combination h2 + hx
      rcases mul_eq_zero.mp h3 with h' | h'
      · exact .inl ⟨by linarith, by rw [hc]; linarith, e⟩
      · exact .inr ⟨by linarith, by rw [hc]; linarith⟩
    · have e : sin y = -sin x := by linarith
      rw [e] at h1
      have h3 : cos x = -1 := by linear_combination h1 - hx
      exact .inr ⟨h3, by rw [hc]; exact h3⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · rw [h1] at hx
      rw [h1, h2, h3]
      constructor <;> linear_combination -hx
    · rw [h1] at hx
      rw [h2] at hy
      have sx : sin x = 0 := by nlinarith
      have sy : sin y = 0 := by nlinarith
      rw [h1, h2, sx, sy]
      norm_num

/-- At `(π, π)` the three second derivatives `-sin x - sin (x + y)`, `-sin y - sin (x + y)` and
`-sin (x + y)` vanish: a monkey saddle. At `(π/3, π/3)` the Hessian matrix has the diagonal `-√3`
and the determinant `9/4`: a maximum. -/
theorem three_points_hessian :
    (-sin π - sin (π + π) = 0 ∧ -sin (π + π) = 0) ∧
    (-sin (π / 3) - sin (π / 3 + π / 3) = -√3 ∧
      (-sin (π / 3) - sin (π / 3 + π / 3)) ^ 2 - (-sin (π / 3 + π / 3)) ^ 2 = 9 / 4) := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e : sin (π / 3 + π / 3) = √3 / 2 := by
    rw [sin_add, sin_pi_div_three, cos_pi_div_three]
    ring
  refine ⟨⟨by simp [sin_add], by simp [sin_add]⟩, ?_, ?_⟩
  · rw [e, sin_pi_div_three]
    ring
  · rw [e, sin_pi_div_three]
    linear_combination (3 / 4) * h3

/-! ### D. The rising water -/

/-- **The flow that lowers the water.** Let a path `γ` have the velocity `-∇f/‖∇f‖²` on `[0, T]`,
where the gradient is not zero. Then `f` falls along it at the speed one: at the time `t` the path
is at the height `f (γ 0) - t`. (`IntroImplicit.gradient_flow_moves_levels` is the same flow run
upwards.) -/
theorem descent_unit_speed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {γ : ℝ → H} {T : ℝ}
    (hf : ∀ t ∈ Icc 0 T, DifferentiableAt ℝ f (γ t)) (h0 : ∀ t ∈ Icc 0 T, ∇ f (γ t) ≠ 0)
    (hγ : ∀ t ∈ Icc 0 T, HasDerivAt γ (-((‖∇ f (γ t)‖ ^ 2)⁻¹ • ∇ f (γ t))) t) :
    ∀ t ∈ Icc 0 T, f (γ t) = f (γ 0) - t := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => f (γ s) + s) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun s => f (γ s))
        (fderiv ℝ f (γ t) (-((‖∇ f (γ t)‖ ^ 2)⁻¹ • ∇ f (γ t)))) t :=
      (hf t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have h2 : fderiv ℝ f (γ t) (-((‖∇ f (γ t)‖ ^ 2)⁻¹ • ∇ f (γ t))) = -1 := by
      have hn : ‖∇ f (γ t)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 t ht))
      have h : ∀ v, ⟪∇ f (γ t), v⟫ = fderiv ℝ f (γ t) v := fun v => by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [map_neg, map_smul, ← h, real_inner_self_eq_norm_sq, smul_eq_mul, inv_mul_cancel₀ hn]
    rw [h2] at h1
    have h3 := h1.fun_add (hasDerivAt_id' t)
    rwa [neg_add_cancel] at h3
  have hc : ∀ t ∈ Icc 0 T, f (γ t) + t = f (γ 0) + 0 :=
    constant_of_has_deriv_right_zero
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  linarith [hc t ht]

/-- **The water between two levels.** If nothing is flat between the heights `a` and `b`, the flow
of `descent_unit_speed` presses a point that lies at most at the height `b` down to the height `a`
in the time `b - a`. -/
theorem sublevel_pressed_down {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {γ : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t ∈ Icc 0 (b - a), DifferentiableAt ℝ f (γ t))
    (h0 : ∀ t ∈ Icc 0 (b - a), ∇ f (γ t) ≠ 0)
    (hγ : ∀ t ∈ Icc 0 (b - a), HasDerivAt γ (-((‖∇ f (γ t)‖ ^ 2)⁻¹ • ∇ f (γ t))) t)
    (hb : f (γ 0) ≤ b) : f (γ (b - a)) ≤ a := by
  have h := descent_unit_speed hf h0 hγ (b - a) ⟨sub_nonneg.2 hab, le_rfl⟩
  linarith

open Polynomial in
/-- **A surface of genus `g` needs `2g + 2` flat points.** Its holes are counted by the polynomial
`1 + 2g s + s²`. If the counts of the flat points of a Morse function obey the strong inequalities,
there are at least one valley, `2g` passes and one summit, and the alternating sum is `2 - 2g`. -/
theorem genus_points {P Q : ℤ[X]} (g : ℤ) (h : P - (1 + C (2 * g) * X + X ^ 2) = (1 + X) * Q)
    (hQ : ∀ k, 0 ≤ Q.coeff k) :
    1 ≤ P.coeff 0 ∧ 2 * g ≤ P.coeff 1 ∧ 1 ≤ P.coeff 2 ∧
      2 * g + 2 ≤ P.coeff 0 + P.coeff 1 + P.coeff 2 ∧ P.eval (-1) = 2 - 2 * g := by
  obtain ⟨h1, h2⟩ := strong_to_weak h hQ
  have c0 : (1 + C (2 * g) * X + X ^ 2 : ℤ[X]).coeff 0 = 1 := by
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_pow, coeff_one]
    norm_num
  have c1 : (1 + C (2 * g) * X + X ^ 2 : ℤ[X]).coeff 1 = 2 * g := by
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_X_one, coeff_X_pow, coeff_one]
    norm_num
  have c2 : (1 + C (2 * g) * X + X ^ 2 : ℤ[X]).coeff 2 = 1 := by
    rw [coeff_add, coeff_add, coeff_C_mul, coeff_X, coeff_X_pow, coeff_one]
    norm_num
  have e : (1 + C (2 * g) * X + X ^ 2 : ℤ[X]).eval (-1) = 2 - 2 * g := by
    simp
    ring
  have k0 := h1 0
  have k1 := h1 1
  have k2 := h1 2
  rw [c0] at k0
  rw [c1] at k1
  rw [c2] at k2
  exact ⟨k0, k1, k2, by linarith, by rw [h2, e]⟩

open Polynomial in
/-- **The torus needs four flat points**: one valley, two passes and one summit at least. -/
theorem torus_four_points {P Q : ℤ[X]} (h : P - (1 + C 2 * X + X ^ 2) = (1 + X) * Q)
    (hQ : ∀ k, 0 ≤ Q.coeff k) : 4 ≤ P.coeff 0 + P.coeff 1 + P.coeff 2 ∧ P.eval (-1) = 0 := by
  have h' : P - (1 + C (2 * 1) * X + X ^ 2) = (1 + X) * Q := by simpa using h
  obtain ⟨-, -, -, h4, h5⟩ := genus_points 1 h' hQ
  exact ⟨by linarith, by rw [h5]; norm_num⟩

/-! ## 3. Mountain passes -/

/-- The double well `(x² - 1)² + y²`. -/
def well (p : ℝ × ℝ) : ℝ := (p.1 ^ 2 - 1) ^ 2 + p.2 ^ 2

theorem well_gradient (x y : ℝ) : HasDerivAt (fun x => well (x, y)) (4 * x * (x ^ 2 - 1)) x ∧
    HasDerivAt (fun y => well (x, y)) (2 * y) y := by
  constructor
  · have h := ((((hasDerivAt_id x).pow 2).sub_const 1).pow 2).add_const (y ^ 2)
    exact h.congr_deriv (by simp; ring)
  · have h := ((hasDerivAt_id y).pow 2).const_add ((x ^ 2 - 1) ^ 2)
    exact h.congr_deriv (by simp)

theorem well_critical (x y : ℝ) :
    4 * x * (x ^ 2 - 1) = 0 ∧ 2 * y = 0 ↔ (x = 0 ∨ x = 1 ∨ x = -1) ∧ y = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have h : x * ((x - 1) * (x + 1)) = 0 := by linear_combination h1 / 4
    refine ⟨?_, by linarith⟩
    rcases mul_eq_zero.mp h with h | h
    · exact .inl h
    · rcases mul_eq_zero.mp h with h | h
      · exact .inr (.inl (by linarith))
      · exact .inr (.inr (by linarith))
  · rintro ⟨rfl | rfl | rfl, rfl⟩ <;> norm_num

/-- The two valleys are at the height `0`, the lowest of all; the origin is a pass at the height
`1`. -/
theorem well_points : (well (1, 0) = 0 ∧ well (-1, 0) = 0 ∧ ∀ p, 0 ≤ well p) ∧
    (¬IsLocalMin well (0, 0) ∧ ¬IsLocalMax well (0, 0)) ∧ well (0, 0) = 1 := by
  refine ⟨⟨by norm_num [well], by norm_num [well], fun p => by unfold well; positivity⟩, ?_,
    by norm_num [well]⟩
  refine pass_of_curves (γ := fun u => (u, 0)) (δ := fun u => (0, u)) (by fun_prop)
    (by fun_prop) rfl rfl one_pos (fun u h0 h1 => ?_) fun u h0 h1 => ?_
  · simp only [well]
    nlinarith [mul_pos (pow_pos h0 2) (by nlinarith : (0 : ℝ) < 2 - u ^ 2)]
  · simp only [well]
    nlinarith [pow_pos h0 2]

/-- **The mountain pass of the double well.** Every path from one valley to the other climbs at
least to the height `1` of the pass, and the straight path climbs no higher: the lowest highest
point is the flat point between the valleys. -/
theorem well_pass :
    (∀ γ : ℝ → ℝ × ℝ, Continuous γ → γ 0 = (-1, 0) → γ 1 = (1, 0) →
      ∃ s ∈ Icc (0 : ℝ) 1, 1 ≤ well (γ s)) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, well (2 * s - 1, 0) ≤ 1 := by
  constructor
  · intro γ hγ h0 h1
    have hc : ContinuousOn (fun s => (γ s).1) (Icc 0 1) := (continuous_fst.comp hγ).continuousOn
    have h := intermediate_value_Icc zero_le_one hc
    simp only [h0, h1] at h
    obtain ⟨s, hs, hs0⟩ := h (show (0 : ℝ) ∈ Icc (-1) 1 by constructor <;> norm_num)
    refine ⟨s, hs, ?_⟩
    have hs0' : (γ s).1 = 0 := hs0
    simp only [well, hs0']
    nlinarith [sq_nonneg (γ s).2]
  · rintro s ⟨h0, h1⟩
    simp only [well]
    have h2 : (2 * s - 1) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (2 * s - 1)]

/-- The landscape `x² + (1 - x)³ y²`, whose pass has run off to infinity. -/
def trap (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + (1 - p.1) ^ 3 * p.2 ^ 2

theorem trap_gradient (x y : ℝ) :
    HasDerivAt (fun x => trap (x, y)) (2 * x - 3 * (1 - x) ^ 2 * y ^ 2) x ∧
      HasDerivAt (fun y => trap (x, y)) (2 * (1 - x) ^ 3 * y) y := by
  constructor
  · have h := ((hasDerivAt_id x).pow 2).add
      ((((hasDerivAt_id x).const_sub 1).pow 3).mul_const (y ^ 2))
    exact h.congr_deriv (by simp; ring)
  · have h := (((hasDerivAt_id y).pow 2).const_mul ((1 - x) ^ 3)).const_add (x ^ 2)
    exact h.congr_deriv (by simp; ring)

/-- **Without compactness the pass can escape.** The only flat point is the origin, a minimum at the
height `0`; on the circle of the radius `1/2` around it the function is at least `1/32`; and still
its value at `(2, 3)` is `-5`. -/
theorem trap_no_pass :
    (∀ x y : ℝ, 2 * x - 3 * (1 - x) ^ 2 * y ^ 2 = 0 ∧ 2 * (1 - x) ^ 3 * y = 0 ↔ x = 0 ∧ y = 0) ∧
    IsLocalMin trap (0, 0) ∧ trap (0, 0) = 0 ∧
    (∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 / 4 → 1 / 32 ≤ trap (x, y)) ∧ trap (2, 3) = -5 := by
  refine ⟨fun x y => ⟨?_, ?_⟩, ?_, by norm_num [trap], fun x y h => ?_, by norm_num [trap]⟩
  · rintro ⟨h1, h2⟩
    have h3 : (1 - x) ^ 3 * y = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · have hx : x = 1 := by
        have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h
        linarith
      rw [hx] at h1
      norm_num at h1
    · rw [h] at h1
      exact ⟨by linarith, h⟩
  · rintro ⟨rfl, rfl⟩
    norm_num
  · have h : {p : ℝ × ℝ | p.1 < 1} ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds (by norm_num)
    filter_upwards [h] with p hp
    have hp' : (0 : ℝ) ≤ 1 - p.1 := by have : p.1 < 1 := hp; linarith
    simp only [trap]
    nlinarith [mul_nonneg (pow_nonneg hp' 3) (sq_nonneg p.2), sq_nonneg p.1]
  · have hx : x ≤ 1 / 2 := by nlinarith [sq_nonneg y, sq_nonneg (x - 1 / 2)]
    have h1 : (1 / 2 : ℝ) ^ 3 ≤ (1 - x) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    simp only [trap]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg y), sq_nonneg x]

/-- **The prefactor of Eyring and Kramers for the double well**: with the Hessian matrices
`diag (8, 2)` in a valley and `diag (-4, 2)` on the pass it is `π / (2√2)`, between `1.110` and
`1.111`. -/
theorem kramers_prefactor :
    2 * π / |(-4 : ℝ)| * √(|(-4 : ℝ) * 2| / (8 * 2)) = π / (2 * √2) ∧
      1.110 < π / (2 * √2) ∧ π / (2 * √2) < 1.111 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have lo : (1.41421 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hi : √2 < (1.41422 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have e : √(|(-4 : ℝ) * 2| / (8 * 2)) = 1 / √2 := by
    rw [show |(-4 : ℝ) * 2| / (8 * 2) = (1 / √2) ^ 2 by
      rw [div_pow, h2]; norm_num [abs_of_neg]]
    exact Real.sqrt_sq (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · rw [e, abs_of_neg (by norm_num)]
    field_simp
    ring
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d6]

/-- **Halving the noise** from `0.1` to `0.05` lengthens the wait `e^{1/ε}` by the factor `e¹⁰`,
between `22026` and `22027`. -/
theorem noise_halved : exp (1 / 0.05) / exp (1 / 0.1) = exp 10 ∧ 22026 < exp 10 ∧
    exp 10 < 22027 := by
  have e : exp 10 = exp 1 ^ 10 := by rw [← Real.exp_natCast_mul]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [← exp_sub]
    norm_num
  · rw [e]
    calc (22026 : ℝ) < 2.7182818283 ^ 10 := by norm_num
      _ < exp 1 ^ 10 := pow_lt_pow_left₀ exp_one_gt_d9 (by norm_num) (by norm_num)
  · rw [e]
    calc exp 1 ^ 10 < 2.7182818286 ^ 10 :=
          pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
      _ < 22027 := by norm_num

/-! ### C. How fast the pass is crossed -/

/-- **Eyring's rate** `k = (k_B T / h) e^{-ΔG‡/RT}` in SI units: the temperature `T` in kelvins, the
energy of activation `G` in joules per mole; `k_B = 1.380649 · 10⁻²³ J/K`,
`h = 6.62607015 · 10⁻³⁴ J s` and `R = N_A k_B = 8.31446261815324 J/(mol K)` are exact. -/
noncomputable def eyringRate (T G : ℝ) : ℝ :=
  1.380649e-23 * T / 6.62607015e-34 * exp (-(G / (8.31446261815324 * T)))

/-- **The scales of Eyring's formula at `298.15 K`**: the gas constant, the attempt frequency
`k_B T/h = 6.21 · 10¹² s⁻¹`, `RT = 2.479 kJ/mol`, and `ΔG‡/RT = 32.27` for `80 kJ/mol`. -/
theorem eyring_scales :
    (6.02214076e23 : ℝ) * 1.380649e-23 = 8.31446261815324 ∧
    ((6.2124e12 : ℝ) < 1.380649e-23 * 298.15 / 6.62607015e-34 ∧
      (1.380649e-23 : ℝ) * 298.15 / 6.62607015e-34 < 6.2125e12) ∧
    ((2478.95 : ℝ) < 8.31446261815324 * 298.15 ∧ (8.31446261815324 : ℝ) * 298.15 < 2478.96) ∧
    ((32.2716 : ℝ) < 80000 / (8.31446261815324 * 298.15) ∧
      (80000 : ℝ) / (8.31446261815324 * 298.15) < 32.2717) := by
  norm_num

private theorem exp_activation :
    (1.03604e14 : ℝ) < exp (80000 / (8.31446261815324 * 298.15)) ∧
      exp (80000 / (8.31446261815324 * 298.15)) < 1.03615e14 := by
  refine exp_between (lo := 32.2716) (hi := 32.2717) (by norm_num) (by norm_num) ?_ ?_
  · exact exp_lower 32 (x := 0.2716) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSum])
  · exact exp_upper 32 (x := 0.2717) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSum])

/-- **The worked example of §3.C**: for `ΔG‡ = 80 kJ/mol` at `298.15 K` the rate is between
`0.0599` and `0.0600` per second, and the half-life `ln 2 / k` between `11.5` and `11.6` seconds. -/
theorem eyring_example :
    (0.0599 < eyringRate 298.15 80000 ∧ eyringRate 298.15 80000 < 0.06) ∧
      11.5 < log 2 / eyringRate 298.15 80000 ∧ log 2 / eyringRate 298.15 80000 < 11.6 := by
  obtain ⟨h1, h2⟩ := exp_activation
  have hp := exp_pos (80000 / (8.31446261815324 * 298.15))
  have hk : eyringRate 298.15 80000 =
      1.380649e-23 * 298.15 / 6.62607015e-34 / exp (80000 / (8.31446261815324 * 298.15)) := by
    rw [eyringRate, exp_neg, ← div_eq_mul_inv]
  have k1 : 0.0599 < eyringRate 298.15 80000 := by
    rw [hk, lt_div_iff₀ hp]
    calc 0.0599 * exp (80000 / (8.31446261815324 * 298.15)) < 0.0599 * 1.03615e14 :=
          mul_lt_mul_of_pos_left h2 (by norm_num)
      _ < 1.380649e-23 * 298.15 / 6.62607015e-34 := by norm_num
  have k2 : eyringRate 298.15 80000 < 0.06 := by
    rw [hk, div_lt_iff₀ hp]
    calc (1.380649e-23 : ℝ) * 298.15 / 6.62607015e-34 < 0.06 * 1.03604e14 := by norm_num
      _ < 0.06 * exp (80000 / (8.31446261815324 * 298.15)) :=
          mul_lt_mul_of_pos_left h1 (by norm_num)
  have kpos : 0 < eyringRate 298.15 80000 := by linarith
  refine ⟨⟨k1, k2⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ kpos]
    linarith [Real.log_two_gt_d9]
  · rw [div_lt_iff₀ kpos]
    linarith [Real.log_two_lt_d9]

/-- **Lowering the pass** by `D` multiplies the rate by `e^{D/RT}`. -/
theorem eyring_lowered (T G D : ℝ) :
    eyringRate T (G - D) = exp (D / (8.31446261815324 * T)) * eyringRate T G := by
  have e : -((G - D) / (8.31446261815324 * T)) =
      D / (8.31446261815324 * T) + -(G / (8.31446261815324 * T)) := by ring
  rw [eyringRate, eyringRate, e, exp_add]
  ring

/-- The natural logarithm of ten, between `2.3025` and `2.3026`. -/
theorem log_ten_bounds : 2.3025 < log 10 ∧ log 10 < 2.3026 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact exp_upper 2 (x := 0.3025) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSum])
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact exp_lower 2 (x := 0.3026) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSum])

/-- **A catalyst that makes the reaction ten times faster** lowers the pass by `RT ln 10`, which at
`298.15 K` is between `5707` and `5709` joules per mole. -/
theorem eyring_tenfold {T : ℝ} (hT : T ≠ 0) (G : ℝ) :
    eyringRate T (G - 8.31446261815324 * T * log 10) = 10 * eyringRate T G ∧
      5707 < 8.31446261815324 * 298.15 * log 10 ∧ 8.31446261815324 * 298.15 * log 10 < 5709 := by
  obtain ⟨h1, h2⟩ := log_ten_bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [eyring_lowered, mul_div_cancel_left₀ _ (mul_ne_zero (by norm_num) hT),
      exp_log (by norm_num)]
  · calc (5707 : ℝ) < 8.31446261815324 * 298.15 * 2.3025 := by norm_num
      _ < 8.31446261815324 * 298.15 * log 10 := mul_lt_mul_of_pos_left h1 (by norm_num)
  · calc 8.31446261815324 * 298.15 * log 10 < 8.31446261815324 * 298.15 * 2.3026 :=
          mul_lt_mul_of_pos_left h2 (by norm_num)
      _ < 5709 := by norm_num

/-- **The rates at two temperatures.** -/
theorem eyring_ratio {T₁ : ℝ} (h1 : T₁ ≠ 0) (T₂ G : ℝ) :
    eyringRate T₂ G / eyringRate T₁ G =
      T₂ / T₁ * exp (G / (8.31446261815324 * T₁) - G / (8.31446261815324 * T₂)) := by
  rw [eyringRate, eyringRate, exp_sub, exp_neg, exp_neg]
  have ha := (exp_pos (G / (8.31446261815324 * T₁))).ne'
  have hb := (exp_pos (G / (8.31446261815324 * T₂))).ne'
  field_simp

/-- **Warming by ten kelvins**, from `298.15 K` to `308.15 K`, makes the reaction of the example
between `2.94` and `2.95` times faster. -/
theorem eyring_ten_kelvin :
    2.94 < eyringRate 308.15 80000 / eyringRate 298.15 80000 ∧
      eyringRate 308.15 80000 / eyringRate 298.15 80000 < 2.95 := by
  have hb : (2.8498 : ℝ) <
        exp (80000 / (8.31446261815324 * 298.15) - 80000 / (8.31446261815324 * 308.15)) ∧
      exp (80000 / (8.31446261815324 * 298.15) - 80000 / (8.31446261815324 * 308.15)) <
        2.8499 := by
    refine exp_between (lo := 1.04727) (hi := 1.04728) (by norm_num) (by norm_num) ?_ ?_
    · exact exp_lower 1 (x := 0.04727) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum])
    · exact exp_upper 1 (x := 0.04728) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum])
  rw [eyring_ratio (by norm_num)]
  constructor
  · calc (2.94 : ℝ) < 308.15 / 298.15 * 2.8498 := by norm_num
      _ < _ := mul_lt_mul_of_pos_left hb.1 (by norm_num)
  · calc _ < (308.15 : ℝ) / 298.15 * 2.8499 := mul_lt_mul_of_pos_left hb.2 (by norm_num)
      _ < 2.95 := by norm_num

/-- **The catalyst of the exercise**: lowering the pass by `11.4 kJ/mol` at `298.15 K` multiplies
the rate by `e^{4.5987…}`, between `99` and `100`. -/
theorem catalyst_hundredfold (G : ℝ) :
    eyringRate 298.15 (G - 11400) =
        exp (11400 / (8.31446261815324 * 298.15)) * eyringRate 298.15 G ∧
      99 < exp (11400 / (8.31446261815324 * 298.15)) ∧
      exp (11400 / (8.31446261815324 * 298.15)) < 100 := by
  refine ⟨eyring_lowered _ _ _, ?_⟩
  refine exp_between (lo := 4.5987) (hi := 4.5988) (by norm_num) (by norm_num) ?_ ?_
  · exact exp_lower 4 (x := 0.5987) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSum])
  · exact exp_upper 4 (x := 0.5988) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSum])

/-! ### D. Under the pass -/

/-- **The exponent of tunnelling** `S/ħ = 2d √(2m(V - E)) / ħ` through a rectangular barrier of the
width `d` that stands `W = V - E` above the energy, in SI units. -/
noncomputable def tunnelExponent (m d W : ℝ) : ℝ :=
  2 * d * √(2 * m * W) / (6.62607015e-34 / (2 * π))

/-- **The exponent grows as the square root of the mass.** -/
theorem tunnel_mass_scaling {k : ℝ} (hk : 0 ≤ k) (m d W : ℝ) :
    tunnelExponent (k * m) d W = √k * tunnelExponent m d W := by
  have e : 2 * (k * m) * W = k * (2 * m * W) := by ring
  rw [tunnelExponent, tunnelExponent, e, Real.sqrt_mul hk]
  ring

private theorem tunnel_between {m s₁ s₂ : ℝ} (h1 : 0 ≤ s₁)
    (h1' : s₁ ^ 2 < 2 * m * (0.5 * 1.602176634e-19)) (h2 : 0 < s₂)
    (h2' : 2 * m * (0.5 * 1.602176634e-19) < s₂ ^ 2) :
    2 * 0.5e-10 * s₁ * (2 * 3.141592) / 6.62607015e-34 <
        tunnelExponent m 0.5e-10 (0.5 * 1.602176634e-19) ∧
      tunnelExponent m 0.5e-10 (0.5 * 1.602176634e-19) <
        2 * 0.5e-10 * s₂ * (2 * 3.141593) / 6.62607015e-34 := by
  have hs1 : s₁ < √(2 * m * (0.5 * 1.602176634e-19)) := (Real.lt_sqrt h1).2 h1'
  have hs2 : √(2 * m * (0.5 * 1.602176634e-19)) < s₂ := (Real.sqrt_lt' h2).2 h2'
  have hs0 : 0 ≤ √(2 * m * (0.5 * 1.602176634e-19)) := Real.sqrt_nonneg _
  rw [tunnelExponent, div_div_eq_mul_div]
  constructor
  · apply div_lt_div_of_pos_right _ (by norm_num)
    exact mul_lt_mul (mul_lt_mul_of_pos_left hs1 (by norm_num)) (by linarith [pi_gt_d6])
      (by norm_num) (by positivity)
  · apply div_lt_div_of_pos_right _ (by norm_num)
    exact mul_lt_mul'' (mul_lt_mul_of_pos_left hs2 (by norm_num)) (by linarith [pi_lt_d6])
      (by positivity) (by positivity)

/-- **The isotope effect of §3.D**: for a barrier `0.5 eV` above the energy and `0.5 Å` wide the
exponent is `15.52` for a proton and `21.95` for a deuteron (masses of CODATA 2022), so the proton
tunnels `e^{6.424…}` times faster, between `616` and `617` times; `e^{6.4}` is between `601` and
`602`. -/
theorem isotope_effect :
    (15.5230 < tunnelExponent 1.67262192595e-27 0.5e-10 (0.5 * 1.602176634e-19) ∧
      tunnelExponent 1.67262192595e-27 0.5e-10 (0.5 * 1.602176634e-19) < 15.5231) ∧
    (21.9474 < tunnelExponent 3.3435837768e-27 0.5e-10 (0.5 * 1.602176634e-19) ∧
      tunnelExponent 3.3435837768e-27 0.5e-10 (0.5 * 1.602176634e-19) < 21.9476) ∧
    (616 < exp (tunnelExponent 3.3435837768e-27 0.5e-10 (0.5 * 1.602176634e-19) -
        tunnelExponent 1.67262192595e-27 0.5e-10 (0.5 * 1.602176634e-19)) ∧
      exp (tunnelExponent 3.3435837768e-27 0.5e-10 (0.5 * 1.602176634e-19) -
        tunnelExponent 1.67262192595e-27 0.5e-10 (0.5 * 1.602176634e-19)) < 617) ∧
    601 < exp 6.4 ∧ exp 6.4 < 602 := by
  obtain ⟨p1, p2⟩ := tunnel_between (m := 1.67262192595e-27) (s₁ := 1.637020e-23)
    (s₂ := 1.637021e-23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d1, d2⟩ := tunnel_between (m := 3.3435837768e-27) (s₁ := 2.314521e-23)
    (s₂ := 2.314522e-23) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have P1 : 15.5230 < tunnelExponent 1.67262192595e-27 0.5e-10 (0.5 * 1.602176634e-19) :=
    lt_trans (by norm_num) p1
  have P2 : tunnelExponent 1.67262192595e-27 0.5e-10 (0.5 * 1.602176634e-19) < 15.5231 :=
    lt_trans p2 (by norm_num)
  have D1 : 21.9474 < tunnelExponent 3.3435837768e-27 0.5e-10 (0.5 * 1.602176634e-19) :=
    lt_trans (by norm_num) d1
  have D2 : tunnelExponent 3.3435837768e-27 0.5e-10 (0.5 * 1.602176634e-19) < 21.9476 :=
    lt_trans d2 (by norm_num)
  refine ⟨⟨P1, P2⟩, ⟨D1, D2⟩, ?_, ?_, ?_⟩
  · refine exp_between (lo := 6.4242) (hi := 6.4246) (by linarith) (by linarith) ?_ ?_
    · exact exp_lower 6 (x := 0.4242) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum])
    · exact exp_upper 6 (x := 0.4246) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum])
  · exact exp_lower 6 (x := 0.4) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expSum])
  · exact exp_upper 6 (x := 0.4) (by norm_num) (by norm_num) (by norm_num) (by norm_num [expSum])

/-- **The crossover temperature** `T_c = ħΩ/(2π k_B)` for a barrier frequency of `1000 cm⁻¹`,
`Ω = 2πc · 10⁵ m⁻¹`: it is `hc · 10⁵/(2π k_B)`, between `228.98` and `228.99` kelvins. -/
theorem crossover_temperature :
    6.62607015e-34 / (2 * π) * (2 * π * 299792458 * 1e5) / (2 * π * 1.380649e-23) =
        6.62607015e-34 * 299792458 * 1e5 / (2 * 1.380649e-23) / π ∧
      228.98 < 6.62607015e-34 * 299792458 * 1e5 / (2 * 1.380649e-23) / π ∧
      6.62607015e-34 * 299792458 * 1e5 / (2 * 1.380649e-23) / π < 228.99 := by
  refine ⟨?_, div_pi_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have hπ := pi_ne_zero
  field_simp

/-! ## 4. The soap film between two rings -/

/-- The derivative of the hyperbolic tangent. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have e : tanh = fun y => sinh y / cosh y := funext tanh_eq_sinh_div_cosh
  rw [e]
  refine h.congr_deriv ?_
  congr 1
  linarith [cosh_sq x]

theorem tanh_lt_tanh {a b : ℝ} (h : a < b) : tanh a < tanh b := by
  rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, div_lt_div_iff₀ (cosh_pos a) (cosh_pos b)]
  have h1 := sinh_pos_iff.2 (sub_pos.2 h)
  rw [sinh_sub] at h1
  linarith

theorem tanh_pos {t : ℝ} (h : 0 < t) : 0 < tanh t := by
  have h1 := tanh_lt_tanh h
  rwa [tanh_zero] at h1

/-- `t tanh t` grows strictly on the half-line `t ≥ 0`. -/
theorem mul_tanh_lt {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : a * tanh a < b * tanh b := by
  have h1 := tanh_lt_tanh h
  have h2 : 0 < tanh b := tanh_pos (ha.trans_lt h)
  calc a * tanh a ≤ a * tanh b := mul_le_mul_of_nonneg_left h1.le ha
    _ < b * tanh b := mul_lt_mul_of_pos_right h h2

/-- The **Jacobi field** of the catenoid, `1 - s tanh s` (§4.D). -/
noncomputable def jacobi (s : ℝ) : ℝ := 1 - s * tanh s

theorem jacobi_even (s : ℝ) : jacobi (-s) = jacobi s := by
  simp [jacobi, tanh_neg]

theorem jacobi_abs (s : ℝ) : jacobi |s| = jacobi s := by
  rcases abs_choice s with h | h <;> rw [h]
  exact jacobi_even s

/-- The sign of the Jacobi field, read from the exponential. -/
theorem jacobi_eq (t : ℝ) :
    jacobi t = exp (-t) / (2 * cosh t) * ((1 + t) - (t - 1) * exp (2 * t)) := by
  have hc := cosh_pos t
  have e2 : exp (2 * t) = exp t * exp t := by rw [two_mul, exp_add]
  have e3 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have h1 : jacobi t = (2 * cosh t - 2 * t * sinh t) / (2 * cosh t) := by
    rw [jacobi, tanh_eq_sinh_div_cosh]
    field_simp
  rw [h1, div_mul_eq_mul_div, div_left_inj₀ (by positivity), cosh_eq, sinh_eq, e2]
  linear_combination (t - 1) * exp t * e3

theorem jacobi_pos_iff (t : ℝ) : 0 < jacobi t ↔ (t - 1) * exp (2 * t) < 1 + t := by
  have h : 0 < exp (-t) / (2 * cosh t) := div_pos (exp_pos _) (by linarith [cosh_pos t])
  rw [jacobi_eq, mul_pos_iff_of_pos_left h, sub_pos]

theorem jacobi_neg_iff (t : ℝ) : jacobi t < 0 ↔ 1 + t < (t - 1) * exp (2 * t) := by
  have h : 0 < exp (-t) / (2 * cosh t) := div_pos (exp_pos _) (by linarith [cosh_pos t])
  rw [jacobi_eq, ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left h, neg_pos, sub_neg]

theorem continuous_tanh : Continuous tanh :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_tanh x).continuousAt

theorem continuous_jacobi : Continuous jacobi := by
  unfold jacobi
  exact continuous_const.sub (continuous_id.mul continuous_tanh)

/-- **The fold exists**: between `1.19967` and `1.19969` there is a solution of `t tanh t = 1`. -/
theorem fold_exists : ∃ t : ℝ, 1.19967 < t ∧ t < 1.19969 ∧ t * tanh t = 1 := by
  have h1 : 0 < jacobi 1.19967 := by
    rw [jacobi_pos_iff]
    have h := exp_upper 2 (x := 0.39934) (y := 2 * 1.19967) (c := 11.0162) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [expSum])
    nlinarith
  have h2 : jacobi 1.19969 < 0 := by
    rw [jacobi_neg_iff]
    have h := exp_lower 2 (x := 0.39938) (y := 2 * 1.19969) (c := 11.0160) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [expSum])
    nlinarith
  obtain ⟨t, ⟨ht1, ht2⟩, ht⟩ :=
    intermediate_value_Ioo' (by norm_num) continuous_jacobi.continuousOn ⟨h2, h1⟩
  exact ⟨t, ht1, ht2, by unfold jacobi at ht; linarith⟩

/-- The **fold** `t*`: the positive solution of `t tanh t = 1`. -/
noncomputable def tFold : ℝ := Classical.choose fold_exists

theorem tFold_bounds : 1.19967 < tFold ∧ tFold < 1.19969 :=
  ⟨(Classical.choose_spec fold_exists).1, (Classical.choose_spec fold_exists).2.1⟩

theorem tFold_eq : tFold * tanh tFold = 1 := (Classical.choose_spec fold_exists).2.2

theorem tFold_pos : 0 < tFold := by linarith [tFold_bounds.1]

/-- The fold is the only positive solution. -/
theorem tFold_unique {t : ℝ} (h0 : 0 < t) (h : t * tanh t = 1) : t = tFold := by
  rcases lt_trichotomy t tFold with h1 | h1 | h1
  · linarith [mul_tanh_lt h0.le h1, tFold_eq]
  · exact h1
  · linarith [mul_tanh_lt tFold_pos.le h1, tFold_eq]

/-- Between the two zeros `±t*` the Jacobi field is positive. -/
theorem jacobi_pos {s : ℝ} (h : |s| < tFold) : 0 < jacobi s := by
  rw [← jacobi_abs]
  have := mul_tanh_lt (abs_nonneg s) h
  unfold jacobi
  linarith [tFold_eq]

/-- Outside them it is negative. -/
theorem jacobi_neg {s : ℝ} (h : tFold < |s|) : jacobi s < 0 := by
  rw [← jacobi_abs]
  have := mul_tanh_lt tFold_pos.le h
  unfold jacobi
  linarith [tFold_eq]

/-- **The Jacobi field vanishes exactly at `±t*`**, where `s tanh s = 1`. -/
theorem jacobi_zero_iff (s : ℝ) : jacobi s = 0 ↔ s = tFold ∨ s = -tFold := by
  constructor
  · intro h
    rcases lt_trichotomy |s| tFold with h1 | h1 | h1
    · linarith [jacobi_pos h1]
    · rcases abs_choice s with h2 | h2
      · exact .inl (by rw [← h1, h2])
      · exact .inr (by rw [← h1, h2, neg_neg])
    · linarith [jacobi_neg h1]
  · have h0 : jacobi tFold = 0 := by unfold jacobi; linarith [tFold_eq]
    rintro (rfl | rfl)
    · exact h0
    · rw [jacobi_even, h0]

/-- The distance of the rings over their radius, `h/R = 2t / cosh t`, where `t = h/(2a)` and `a` is
the radius of the neck. -/
noncomputable def span (t : ℝ) : ℝ := 2 * t / cosh t

/-- **The boundary condition**: the catenoid `r = a cosh (z/a)` passes through the two rings of the
radius `R` at the heights `±h/2` exactly when `h/R = 2t / cosh t` for `t = h/(2a)`; then the neck is
`a = R / cosh t`. -/
theorem boundary_condition {a R h : ℝ} (ha : 0 < a) (hh : 0 < h) :
    R = a * cosh (h / (2 * a)) ↔ h / R = span (h / (2 * a)) := by
  have hc := cosh_pos (h / (2 * a))
  have e : span (h / (2 * a)) = h / (a * cosh (h / (2 * a))) := by
    unfold span
    field_simp
  have hX : 0 < a * cosh (h / (2 * a)) := mul_pos ha hc
  rw [e]
  constructor
  · intro e1
    rw [e1]
  · intro e1
    have hR : R ≠ 0 := by
      rintro rfl
      rw [div_zero] at e1
      exact absurd e1 (div_pos hh hX).ne
    rw [div_eq_div_iff hR hX.ne'] at e1
    exact (mul_left_cancel₀ hh.ne' e1).symm

theorem span_hasDerivAt (t : ℝ) : HasDerivAt span (2 * jacobi t / cosh t) t := by
  have h := ((hasDerivAt_id' t).const_mul 2).div (hasDerivAt_cosh t) (cosh_pos t).ne'
  refine h.congr_deriv ?_
  rw [jacobi, tanh_eq_sinh_div_cosh]
  have hc := (cosh_pos t).ne'
  field_simp

theorem continuous_span : Continuous span := by
  unfold span
  exact (continuous_const.mul continuous_id).div continuous_cosh fun t => (cosh_pos t).ne'

/-- On the **fat** side, `0 ≤ t ≤ t*`, the distance of the rings grows with `t`. -/
theorem span_strictMonoOn : StrictMonoOn span (Icc 0 tFold) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_span.continuousOn fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(span_hasDerivAt t).deriv]
  have h := jacobi_pos (s := t) (by rw [abs_of_pos ht.1]; exact ht.2)
  exact div_pos (mul_pos two_pos h) (cosh_pos t)

/-- On the **thin** side, `t ≥ t*`, it falls. -/
theorem span_strictAntiOn : StrictAntiOn span (Ici tFold) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) continuous_span.continuousOn fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(span_hasDerivAt t).deriv]
  have h := jacobi_neg (s := t) (by rw [abs_of_pos (tFold_pos.trans ht)]; exact ht)
  exact div_neg_of_neg_of_pos (by linarith) (cosh_pos t)

/-- **The largest distance** is reached at the fold, and only there. -/
theorem span_lt_fold {t : ℝ} (ht : 0 ≤ t) (hne : t ≠ tFold) : span t < span tFold := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact span_strictMonoOn ⟨ht, h.le⟩ ⟨tFold_pos.le, le_rfl⟩ h
  · exact span_strictAntiOn (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h

/-- At the fold `cosh t* = t* / √(t*² - 1)`. -/
theorem cosh_fold : cosh tFold = tFold / √(tFold ^ 2 - 1) := by
  have h1 := tFold_eq
  have hc := cosh_pos tFold
  have hb := tFold_bounds.1
  rw [tanh_eq_sinh_div_cosh] at h1
  have h2 : tFold * sinh tFold = cosh tFold := by
    field_simp at h1
    linarith
  have h3 := cosh_sq tFold
  have h4 : (tFold / cosh tFold) ^ 2 = tFold ^ 2 - 1 := by
    rw [div_pow, div_eq_iff (by positivity)]
    have : sinh tFold = cosh tFold / tFold := by
      rw [eq_div_iff (by linarith)]
      linarith
    rw [this, div_pow] at h3
    field_simp at h3
    nlinarith
  have h5 : √(tFold ^ 2 - 1) = tFold / cosh tFold := by
    rw [← h4]
    exact Real.sqrt_sq (by positivity)
  rw [h5]
  field_simp

/-- **The largest distance in numbers**: `h/R = 2√(t*² - 1)`, between `1.32545` and `1.32555`; there
the radius of the neck is `R/cosh t*`, between `0.552 R` and `0.553 R`. -/
theorem span_fold : span tFold = 2 * √(tFold ^ 2 - 1) ∧
    (1.32545 < span tFold ∧ span tFold < 1.32555) ∧
    (0.552 < 1 / cosh tFold ∧ 1 / cosh tFold < 0.553) := by
  obtain ⟨hb1, hb2⟩ := tFold_bounds
  have hpos : (0 : ℝ) < tFold ^ 2 - 1 := by nlinarith
  have hs : 0 < √(tFold ^ 2 - 1) := Real.sqrt_pos.2 hpos
  have lo : (0.662725 : ℝ) < √(tFold ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hi : √(tFold ^ 2 - 1) < (0.662775 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have e : span tFold = 2 * √(tFold ^ 2 - 1) := by
    rw [span, cosh_fold]
    field_simp
  have e2 : 1 / cosh tFold = √(tFold ^ 2 - 1) / tFold := by
    rw [cosh_fold]
    field_simp
  refine ⟨e, ⟨by rw [e]; linarith, by rw [e]; linarith⟩, ?_, ?_⟩
  · rw [e2, lt_div_iff₀ tFold_pos]
    nlinarith
  · rw [e2, div_lt_iff₀ tFold_pos]
    nlinarith

/-- `cosh t > 1 + t²/4`, so `2t / cosh t < 8/t`: far out the rings would have to be close. -/
theorem span_lt_inv {t : ℝ} (ht : 0 < t) : span t < 8 / t := by
  have h1 := Real.quadratic_le_exp_of_nonneg ht.le
  have h2 := Real.add_one_le_exp (-t)
  have h3 : 1 + t ^ 2 / 4 ≤ cosh t := by
    rw [cosh_eq]
    linarith
  unfold span
  rw [div_lt_div_iff₀ (cosh_pos t) ht]
  nlinarith [cosh_pos t]

/-- **Two catenoids, one, or none** (§4.A). For a distance `0 < c = h/R` below the largest one there
are exactly two catenoids, a fat one with `t₁ < t*` and a thin one with `t₂ > t*`; at the largest
distance there is exactly one; beyond it there is none. -/
theorem catenoid_count {c : ℝ} (hc : 0 < c) :
    (c < span tFold → ∃ t₁ t₂, (0 < t₁ ∧ t₁ < tFold) ∧ tFold < t₂ ∧ span t₁ = c ∧ span t₂ = c ∧
      ∀ t, 0 < t → (span t = c ↔ t = t₁ ∨ t = t₂)) ∧
    (c = span tFold → ∀ t, 0 < t → (span t = c ↔ t = tFold)) ∧
    (span tFold < c → ∀ t, 0 < t → span t ≠ c) := by
  refine ⟨fun h => ?_, fun h t ht => ⟨fun e => ?_, fun e => by rw [e, h]⟩, fun h t ht e => ?_⟩
  · have h0 : span 0 = 0 := by simp [span]
    obtain ⟨t₁, ⟨a1, a2⟩, a3⟩ := intermediate_value_Ioo tFold_pos.le
      continuous_span.continuousOn
      (show c ∈ Ioo (span 0) (span tFold) from ⟨by rw [h0]; exact hc, h⟩)
    have hT : tFold < 8 / c + tFold := by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hc]
    have hT2 : span (8 / c + tFold) < c := by
      have h8 : 0 < 8 / c := div_pos (by norm_num) hc
      refine (span_lt_inv (by linarith)).trans ?_
      rw [div_lt_iff₀ (by linarith)]
      have : c * (8 / c) = 8 := by field_simp
      nlinarith [tFold_pos]
    obtain ⟨t₂, ⟨b1, b2⟩, b3⟩ := intermediate_value_Ioo' hT.le
      continuous_span.continuousOn (show c ∈ Ioo (span (8 / c + tFold)) (span tFold) from ⟨hT2, h⟩)
    refine ⟨t₁, t₂, ⟨a1, a2⟩, b1, a3, b3, fun t ht => ⟨fun e => ?_, ?_⟩⟩
    · rcases le_or_gt t tFold with h1 | h1
      · exact .inl (span_strictMonoOn.injOn ⟨ht.le, h1⟩ ⟨a1.le, a2.le⟩ (e.trans a3.symm))
      · exact .inr (span_strictAntiOn.injOn (mem_Ici.2 h1.le) (mem_Ici.2 b1.le) (e.trans b3.symm))
    · rintro (rfl | rfl)
      · exact a3
      · exact b3
  · by_contra hne
    exact absurd (span_lt_fold ht.le hne) (by rw [e, h]; exact lt_irrefl _)
  · rcases eq_or_ne t tFold with rfl | hne
    · exact absurd e h.ne
    · linarith [span_lt_fold ht.le hne]

/-! ### B. Catenoid or two discs -/

/-- The area of a catenoid over the area `2πR²` of the two discs: `tanh t + t / cosh² t`. -/
noncomputable def areaRatio (t : ℝ) : ℝ := tanh t + t / cosh t ^ 2

/-- **The profile of the catenoid** `r = a cosh (z/a)`: its slope is `sinh (z/a)`, and the element
of area `r √(1 + r'²)` is `a cosh² (z/a)`. -/
theorem catenoid_profile {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (fun z => a * cosh (z / a)) (sinh (z / a)) z ∧
    a * cosh (z / a) * √(1 + sinh (z / a) ^ 2) = a * cosh (z / a) ^ 2 := by
  constructor
  · have h := ((hasDerivAt_cosh (z / a)).comp z ((hasDerivAt_id' z).div_const a)).const_mul a
    refine h.congr_deriv ?_
    field_simp
  · have e : √(1 + sinh (z / a) ^ 2) = cosh (z / a) := by
      rw [← cosh_sq', Real.sqrt_sq (cosh_pos _).le]
    rw [e]
    ring

/-- **The area of the catenoid** between the two rings:
`2π ∫ r √(1 + r'²) dz = π a (h + a sinh (h/a))`. -/
theorem catenoid_area {a : ℝ} (ha : 0 < a) (h : ℝ) :
    2 * π * ∫ z in (-(h / 2))..(h / 2), a * cosh (z / a) * √(1 + sinh (z / a) ^ 2)
      = π * a * (h + a * sinh (h / a)) := by
  have e1 : ∀ z : ℝ, a * cosh (z / a) * √(1 + sinh (z / a) ^ 2) = a * cosh (z / a) ^ 2 :=
    fun z => (catenoid_profile ha z).2
  simp only [e1]
  have hd : ∀ z ∈ uIcc (-(h / 2)) (h / 2),
      HasDerivAt (fun z => a / 2 * (z + a / 2 * sinh (2 * z / a))) (a * cosh (z / a) ^ 2) z := by
    intro z _
    have h1 : HasDerivAt (fun z : ℝ => 2 * z / a) (2 / a) z := by
      have h0 := ((hasDerivAt_id' z).const_mul 2).div_const a
      exact h0.congr_deriv (by ring)
    have h2 := ((hasDerivAt_sinh (2 * z / a)).comp z h1).const_mul (a / 2)
    have h3 := ((hasDerivAt_id' z).add h2).const_mul (a / 2)
    refine h3.congr_deriv ?_
    have e : 2 * z / a = 2 * (z / a) := by ring
    rw [e, cosh_two_mul]
    have hs := cosh_sq (z / a)
    have e4 : a / 2 * (1 + a / 2 * ((cosh (z / a) ^ 2 + sinh (z / a) ^ 2) * (2 / a)))
        = a / 2 * (1 + (cosh (z / a) ^ 2 + sinh (z / a) ^ 2)) := by
      field_simp
    rw [e4]
    linear_combination (-a / 2) * hs
  have hc : Continuous fun z : ℝ => a * cosh (z / a) ^ 2 :=
    continuous_const.mul ((continuous_cosh.comp (continuous_id.div_const a)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have e2 : 2 * (h / 2) / a = h / a := by ring
  have e3 : 2 * (-(h / 2)) / a = -(h / a) := by ring
  simp only [e2, e3, sinh_neg]
  ring

/-- In the variable `t = h/(2a)`, with `R = a cosh t`: the area over the area of the two discs. -/
theorem area_over_discs {a : ℝ} (ha : 0 < a) (t : ℝ) :
    π * a * (2 * a * t + a * sinh (2 * a * t / a)) / (2 * π * (a * cosh t) ^ 2) = areaRatio t := by
  have hc := cosh_pos t
  have e : 2 * a * t / a = 2 * t := by field_simp
  rw [e, sinh_two_mul, areaRatio, tanh_eq_sinh_div_cosh]
  field_simp
  ring

theorem areaRatio_hasDerivAt (t : ℝ) : HasDerivAt areaRatio (2 * jacobi t / cosh t ^ 2) t := by
  have hc := (cosh_pos t).ne'
  have h2 : HasDerivAt (fun x => cosh x ^ 2) (2 * cosh t * sinh t) t :=
    ((hasDerivAt_cosh t).pow 2).congr_deriv (by simp)
  have h1 : HasDerivAt (fun x => x / cosh x ^ 2)
      ((1 * cosh t ^ 2 - t * (2 * cosh t * sinh t)) / (cosh t ^ 2) ^ 2) t :=
    (hasDerivAt_id' t).div h2 (pow_ne_zero 2 hc)
  have h := (hasDerivAt_tanh t).add h1
  refine h.congr_deriv ?_
  rw [jacobi, tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- **The slope of the curve of areas** (the figure of §4.B): in the variables of the figure,
`(A / 2πR²)' = (h/R)' / cosh t`. With `R = a cosh t` this reads `dA/dh = 2πa`: the film pulls the
rings with the circumference of its neck. -/
theorem area_slope (t : ℝ) : 2 * jacobi t / cosh t ^ 2 = 2 * jacobi t / cosh t / cosh t := by
  rw [div_div, sq]

theorem areaRatio_neg (s : ℝ) : areaRatio (-s) = -areaRatio s := by
  simp only [areaRatio, tanh_neg, cosh_neg]
  ring

/-- **At the fold** the catenoid has `t*` times the area of the two discs: about a fifth more. -/
theorem area_fold : areaRatio tFold = tFold := by
  have h1 := tFold_eq
  have hb := tFold_bounds.1
  have hc := cosh_pos tFold
  have h2 : tanh tFold = 1 / tFold := by
    rw [eq_div_iff (by linarith)]
    linarith
  have h3 : 1 / cosh tFold ^ 2 = 1 - tanh tFold ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    have hs := cosh_sq tFold
    field_simp
    linarith
  rw [areaRatio, div_eq_mul_one_div, h3, h2]
  field_simp
  ring

/-- **Catenoid against discs**: the difference of the two areas has the sign of
`2t - 1 - e^{-2t}`. -/
theorem area_sub_one (t : ℝ) :
    areaRatio t - 1 = (2 * t - 1 - exp (-(2 * t))) / (2 * cosh t ^ 2) := by
  have hc := cosh_pos t
  have e1 : exp (-(2 * t)) = cosh (2 * t) - sinh (2 * t) := (cosh_sub_sinh (2 * t)).symm
  have hs := cosh_sq t
  have e2 : (sinh t / cosh t + t / cosh t ^ 2 - 1) * (2 * cosh t ^ 2)
      = 2 * sinh t * cosh t + 2 * t - 2 * cosh t ^ 2 := by
    field_simp
  rw [e1, cosh_two_mul, sinh_two_mul, areaRatio, tanh_eq_sinh_div_cosh, eq_div_iff (by positivity),
    e2]
  linear_combination (-1) * hs

private theorem equal_mono {u v : ℝ} (h : u < v) : u - 1 - exp (-u) < v - 1 - exp (-v) := by
  have h1 := exp_lt_exp.2 (neg_lt_neg h)
  linarith

/-- **Equal areas** (§4.B): the equation `u = 1 + e^{-u}` has a solution between `1.2784` and
`1.2785`. -/
theorem equal_exists : ∃ u : ℝ, 1.2784 < u ∧ u < 1.2785 ∧ u = 1 + exp (-u) := by
  have hc : Continuous fun u : ℝ => u - 1 - exp (-u) :=
    (continuous_id.sub continuous_const).sub (continuous_exp.comp continuous_neg)
  have h1 : (1.2784 : ℝ) - 1 - exp (-1.2784) < 0 := by
    have h := exp_upper 1 (x := 0.2784) (y := 1.2784) (c := 3.5915) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [expSum])
    have h' : (3.5915 : ℝ)⁻¹ < exp (-1.2784) := by
      rw [exp_neg]
      exact (inv_lt_inv₀ (by norm_num) (exp_pos _)).2 h
    have h'' : (0.2784 : ℝ) < (3.5915 : ℝ)⁻¹ := by norm_num
    linarith
  have h2 : 0 < (1.2785 : ℝ) - 1 - exp (-1.2785) := by
    have h := exp_lower 1 (x := 0.2785) (y := 1.2785) (c := 3.5910) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [expSum])
    have h' : exp (-1.2785) < (3.5910 : ℝ)⁻¹ := by
      rw [exp_neg]
      exact (inv_lt_inv₀ (exp_pos _) (by norm_num)).2 h
    have h'' : (3.5910 : ℝ)⁻¹ < (0.2785 : ℝ) := by norm_num
    linarith
  obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := intermediate_value_Ioo (by norm_num) hc.continuousOn
    (show (0 : ℝ) ∈ Ioo ((1.2784 : ℝ) - 1 - exp (-1.2784)) ((1.2785 : ℝ) - 1 - exp (-1.2785))
      from ⟨h1, h2⟩)
  exact ⟨u, hu1, hu2, by linarith⟩

/-- The number `u₀` of equal areas: `u₀ = 1 + e^{-u₀}`. -/
noncomputable def uEqual : ℝ := Classical.choose equal_exists

theorem uEqual_bounds : 1.2784 < uEqual ∧ uEqual < 1.2785 :=
  ⟨(Classical.choose_spec equal_exists).1, (Classical.choose_spec equal_exists).2.1⟩

theorem uEqual_eq : uEqual = 1 + exp (-uEqual) := (Classical.choose_spec equal_exists).2.2

/-- **Which film has less area.** The catenoid with the parameter `t = h/(2a)` has less area than
the two discs exactly when `2t < u₀`, and the same area exactly when `2t = u₀`. -/
theorem area_lt_one_iff (t : ℝ) :
    (areaRatio t < 1 ↔ 2 * t < uEqual) ∧ (areaRatio t = 1 ↔ 2 * t = uEqual) := by
  have h0 : uEqual - 1 - exp (-uEqual) = 0 := by linarith [uEqual_eq]
  have hpos : 0 < 2 * cosh t ^ 2 := by positivity
  have e := area_sub_one t
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => ?_⟩
  · by_contra hn
    rw [not_lt] at hn
    have h2 : 0 ≤ 2 * t - 1 - exp (-(2 * t)) := by
      rcases hn.eq_or_lt with h3 | h3
      · rw [← h3, h0]
      · linarith [equal_mono h3]
    have h4 : 0 ≤ areaRatio t - 1 := by
      rw [e]
      exact div_nonneg h2 hpos.le
    linarith
  · have h2 := equal_mono h
    have h4 : areaRatio t - 1 < 0 := by
      rw [e]
      exact div_neg_of_neg_of_pos (by linarith) hpos
    linarith
  · have h3 : areaRatio t - 1 = 0 := by linarith
    rw [e, div_eq_zero_iff] at h3
    have h2 : 2 * t - 1 - exp (-(2 * t)) = 0 := by
      rcases h3 with h3 | h3
      · exact h3
      · linarith
    rcases lt_trichotomy (2 * t) uEqual with h5 | h5 | h5
    · linarith [equal_mono h5]
    · exact h5
    · linarith [equal_mono h5]
  · have h3 : areaRatio t - 1 = 0 := by
      rw [e, h, h0, zero_div]
    linarith

private theorem span_lt_iff (x c : ℝ) : span x < c ↔ 2 * x < c * cosh x := by
  unfold span
  rw [div_lt_iff₀ (cosh_pos x)]

private theorem lt_span_iff (x c : ℝ) : c < span x ↔ c * cosh x < 2 * x := by
  unfold span
  rw [lt_div_iff₀ (cosh_pos x)]

private theorem cosh_0_6392 : cosh 0.6392 < (1.21134 : ℝ) := by
  have a1 := exp_lower 0 (x := 0.6392) (y := 0.6392) (c := 1.8949635) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 0 (x := 0.6392) (y := 0.6392) (c := 1.8949644) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact (cosh_bounds (by norm_num) a1 a2).2.trans (by norm_num)

private theorem cosh_0_63925 : (1.21137 : ℝ) < cosh 0.63925 := by
  have a1 := exp_lower 0 (x := 0.63925) (y := 0.63925) (c := 1.8950583) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 0 (x := 0.63925) (y := 0.63925) (c := 1.8950592) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact lt_trans (by norm_num) (cosh_bounds (by norm_num) a1 a2).1

private theorem cosh_0_5890 : (1.1785 : ℝ) < cosh 0.5890 := by
  have a1 := exp_lower 0 (x := 0.5890) (y := 0.5890) (c := 1.8021849) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 0 (x := 0.5890) (y := 0.5890) (c := 1.8021854) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact lt_trans (by norm_num) (cosh_bounds (by norm_num) a1 a2).1

private theorem cosh_0_5896 : cosh 0.5896 < (1.1790 : ℝ) := by
  have a1 := exp_lower 0 (x := 0.5896) (y := 0.5896) (c := 1.8032665) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 0 (x := 0.5896) (y := 0.5896) (c := 1.8032670) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact (cosh_bounds (by norm_num) a1 a2).2.trans (by norm_num)

private theorem cosh_2_1265 : cosh 2.1265 < (4.2524 : ℝ) := by
  have a1 := exp_lower 2 (x := 0.1265) (y := 2.1265) (c := 8.3854662) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 2 (x := 0.1265) (y := 2.1265) (c := 8.3854663) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact (cosh_bounds (by norm_num) a1 a2).2.trans (by norm_num)

private theorem cosh_2_1270 : (4.2544 : ℝ) < cosh 2.1270 := by
  have a1 := exp_lower 2 (x := 0.1270) (y := 2.1270) (c := 8.3896600) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 2 (x := 0.1270) (y := 2.1270) (c := 8.3896601) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact lt_trans (by norm_num) (cosh_bounds (by norm_num) a1 a2).1

private theorem cosh_0_80525 : (1.34211 : ℝ) < cosh 0.80525 := by
  have a1 := exp_lower 0 (x := 0.80525) (y := 0.80525) (c := 2.2372509) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 0 (x := 0.80525) (y := 0.80525) (c := 2.2372560) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact lt_trans (by norm_num) (cosh_bounds (by norm_num) a1 a2).1

private theorem cosh_0_80533 : cosh 0.80533 < (1.34219 : ℝ) := by
  have a1 := exp_lower 0 (x := 0.80533) (y := 0.80533) (c := 2.2374299) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 0 (x := 0.80533) (y := 0.80533) (c := 2.2374350) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact (cosh_bounds (by norm_num) a1 a2).2.trans (by norm_num)

private theorem cosh_1_7050 : cosh 1.7050 < (2.84158 : ℝ) := by
  have a1 := exp_lower 1 (x := 0.7050) (y := 1.7050) (c := 5.5013812) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 1 (x := 0.7050) (y := 1.7050) (c := 5.5013860) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact (cosh_bounds (by norm_num) a1 a2).2.trans (by norm_num)

private theorem cosh_1_7052 : (2.84210 : ℝ) < cosh 1.7052 := by
  have a1 := exp_lower 1 (x := 0.7052) (y := 1.7052) (c := 5.5024815) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  have a2 := exp_upper 1 (x := 0.7052) (y := 1.7052) (c := 5.5024864) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [expSum])
  exact lt_trans (by norm_num) (cosh_bounds (by norm_num) a1 a2).1

/-- **The distance of equal areas**: `h/R = u₀ / cosh (u₀/2)`, between `1.0553` and `1.0555`; this
catenoid is on the fat side. -/
theorem equal_span :
    uEqual / 2 < tFold ∧ 1.0553 < span (uEqual / 2) ∧ span (uEqual / 2) < 1.0555 := by
  obtain ⟨u1, u2⟩ := uEqual_bounds
  obtain ⟨f1, f2⟩ := tFold_bounds
  have hlt : uEqual / 2 < tFold := by linarith
  have m1 : span 0.6392 < span (uEqual / 2) :=
    span_strictMonoOn ⟨by norm_num, by linarith⟩ ⟨by linarith, hlt.le⟩ (by linarith)
  have m2 : span (uEqual / 2) < span 0.63925 :=
    span_strictMonoOn ⟨by linarith, hlt.le⟩ ⟨by norm_num, by linarith⟩ (by linarith)
  have n1 : (1.0553 : ℝ) < span 0.6392 := by
    rw [lt_span_iff]
    linarith [cosh_0_6392]
  have n2 : span 0.63925 < (1.0555 : ℝ) := by
    rw [span_lt_iff]
    linarith [cosh_0_63925]
  exact ⟨hlt, n1.trans m1, m2.trans n2⟩

private noncomputable def areaGap (t : ℝ) : ℝ := areaRatio t - span t / cosh tFold

/-- **The thin catenoid has more area than the fat one** that spans the same two rings. -/
theorem thin_more_area {t₁ t₂ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ < t₂) (hs : span t₁ = span t₂) :
    areaRatio t₁ < areaRatio t₂ := by
  have hd : ∀ t, HasDerivAt areaGap
      (2 * jacobi t / cosh t * (1 / cosh t - 1 / cosh tFold)) t := by
    intro t
    have h := (areaRatio_hasDerivAt t).sub ((span_hasDerivAt t).div_const (cosh tFold))
    refine h.congr_deriv ?_
    have h1 := (cosh_pos t).ne'
    have h2 := (cosh_pos tFold).ne'
    field_simp
  have hcont : Continuous areaGap := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have m1 : StrictMonoOn areaGap (Icc 0 tFold) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    have j := jacobi_pos (s := t) (by rw [abs_of_pos ht.1]; exact ht.2)
    have c : cosh t < cosh tFold :=
      cosh_lt_cosh.2 (by rw [abs_of_pos ht.1, abs_of_pos tFold_pos]; exact ht.2)
    have d : 0 < 1 / cosh t - 1 / cosh tFold :=
      sub_pos.2 (one_div_lt_one_div_of_lt (cosh_pos t) c)
    exact mul_pos (div_pos (mul_pos two_pos j) (cosh_pos t)) d
  have m2 : StrictMonoOn areaGap (Ici tFold) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    have tpos := tFold_pos.trans ht
    have j := jacobi_neg (s := t) (by rw [abs_of_pos tpos]; exact ht)
    have c : cosh tFold < cosh t :=
      cosh_lt_cosh.2 (by rw [abs_of_pos tpos, abs_of_pos tFold_pos]; exact ht)
    have d : 1 / cosh t - 1 / cosh tFold < 0 :=
      sub_neg.2 (one_div_lt_one_div_of_lt (cosh_pos tFold) c)
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (cosh_pos t)) d
  have key : areaGap t₁ < areaGap t₂ := by
    rcases le_or_gt t₂ tFold with h | h
    · exact m1 ⟨h0, h12.le.trans h⟩ ⟨h0.trans h12.le, h⟩ h12
    · rcases le_or_gt tFold t₁ with h' | h'
      · exact m2 (mem_Ici.2 h') (mem_Ici.2 h.le) h12
      · exact (m1 ⟨h0, h'.le⟩ ⟨tFold_pos.le, le_rfl⟩ h').trans
          (m2 (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h)
  unfold areaGap at key
  rw [hs] at key
  linarith

/-- **The thin catenoid has more area than the two discs**, whatever the distance of the rings. -/
theorem thin_more_than_discs {t : ℝ} (h : tFold ≤ t) : 1 < areaRatio t := by
  have hb := tFold_bounds.1
  have e := area_sub_one t
  have h1 : exp (-(2 * t)) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have h2 : 0 < areaRatio t - 1 := by
    rw [e]
    exact div_pos (by linarith) (by positivity)
  linarith

/-- On a catenoid through rings at the distance `c = h/R`: the neck over `R` is `q = c/(2t)`, and
the area over the two discs is `√(1 - q²) + c q / 2`. -/
theorem area_of_span {t c : ℝ} (ht : 0 < t) (h : span t = c) :
    1 / cosh t = c / (2 * t) ∧
      areaRatio t = √(1 - (c / (2 * t)) ^ 2) + c * (c / (2 * t)) / 2 := by
  have hc := cosh_pos t
  have e1 : 1 / cosh t = c / (2 * t) := by
    rw [← h, span]
    field_simp
  have e2 : tanh t = √(1 - (c / (2 * t)) ^ 2) := by
    rw [← e1]
    have hs := cosh_sq t
    have e3 : 1 - (1 / cosh t) ^ 2 = tanh t ^ 2 := by
      rw [tanh_eq_sinh_div_cosh]
      field_simp
      linarith
    rw [e3, Real.sqrt_sq (tanh_pos ht).le]
  refine ⟨e1, ?_⟩
  rw [areaRatio, e2]
  congr 1
  rw [← h, span]
  field_simp

private theorem roots_one : ∃ t₁ t₂, (0.5890 < t₁ ∧ t₁ < 0.5896) ∧ (2.1265 < t₂ ∧ t₂ < 2.1270) ∧
    span t₁ = 1 ∧ span t₂ = 1 := by
  have s1 : span 0.5890 < 1 := by
    rw [span_lt_iff]
    linarith [cosh_0_5890]
  have s2 : 1 < span 0.5896 := by
    rw [lt_span_iff]
    linarith [cosh_0_5896]
  have s3 : 1 < span 2.1265 := by
    rw [lt_span_iff]
    linarith [cosh_2_1265]
  have s4 : span 2.1270 < 1 := by
    rw [span_lt_iff]
    linarith [cosh_2_1270]
  obtain ⟨t₁, p1, p3⟩ := intermediate_value_Ioo (by norm_num)
    continuous_span.continuousOn (show (1 : ℝ) ∈ Ioo (span 0.5890) (span 0.5896) from ⟨s1, s2⟩)
  obtain ⟨t₂, q1, q3⟩ := intermediate_value_Ioo' (by norm_num)
    continuous_span.continuousOn (show (1 : ℝ) ∈ Ioo (span 2.1270) (span 2.1265) from ⟨s4, s3⟩)
  exact ⟨t₁, t₂, p1, q1, p3, q3⟩

/-- **The two films for `h = R`** (§4.A): their necks are `0.848 R` and `0.235 R`. -/
theorem film_at_one : ∃ t₁ t₂, (0 < t₁ ∧ t₁ < tFold) ∧ tFold < t₂ ∧ span t₁ = 1 ∧ span t₂ = 1 ∧
    (0.848 < 1 / cosh t₁ ∧ 1 / cosh t₁ < 0.849) ∧
    (0.235 < 1 / cosh t₂ ∧ 1 / cosh t₂ < 0.2352) := by
  obtain ⟨f1, f2⟩ := tFold_bounds
  obtain ⟨t₁, t₂, ⟨p1, p2⟩, ⟨q1, q2⟩, p3, q3⟩ := roots_one
  have ht1 : 0 < t₁ := by linarith
  have ht2 : 0 < t₂ := by linarith
  obtain ⟨e1, -⟩ := area_of_span ht1 p3
  obtain ⟨e2, -⟩ := area_of_span ht2 q3
  refine ⟨t₁, t₂, ⟨ht1, by linarith⟩, by linarith, p3, q3, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [e1, lt_div_iff₀ (by linarith)]
    linarith
  · rw [e1, div_lt_iff₀ (by linarith)]
    linarith
  · rw [e2, lt_div_iff₀ (by linarith)]
    linarith
  · rw [e2, div_lt_iff₀ (by linarith)]
    linarith

private theorem roots_wide : ∃ t₁ t₂, (0.80525 < t₁ ∧ t₁ < 0.80533) ∧
    (1.7050 < t₂ ∧ t₂ < 1.7052) ∧ span t₁ = 1.2 ∧ span t₂ = 1.2 := by
  have s1 : span 0.80525 < 1.2 := by
    rw [span_lt_iff]
    linarith [cosh_0_80525]
  have s2 : 1.2 < span 0.80533 := by
    rw [lt_span_iff]
    linarith [cosh_0_80533]
  have s3 : 1.2 < span 1.7050 := by
    rw [lt_span_iff]
    linarith [cosh_1_7050]
  have s4 : span 1.7052 < 1.2 := by
    rw [span_lt_iff]
    linarith [cosh_1_7052]
  obtain ⟨t₁, p1, p3⟩ := intermediate_value_Ioo (by norm_num)
    continuous_span.continuousOn
    (show (1.2 : ℝ) ∈ Ioo (span 0.80525) (span 0.80533) from ⟨s1, s2⟩)
  obtain ⟨t₂, q1, q3⟩ := intermediate_value_Ioo' (by norm_num)
    continuous_span.continuousOn
    (show (1.2 : ℝ) ∈ Ioo (span 1.7052) (span 1.7050) from ⟨s4, s3⟩)
  exact ⟨t₁, t₂, p1, q1, p3, q3⟩

/-- The neck and the area of a film over rings at the distance `1.2 R`, from two bounds of `t`. -/
private theorem wide_numbers {t l u ql qu rl ru : ℝ} (hl : 0 < l) (h1 : l < t) (h2 : t < u)
    (hql : ql * u ≤ 0.6) (hqu : 0.6 ≤ qu * l) (hq0 : 0 ≤ ql) (hrl0 : 0 ≤ rl) (hru0 : 0 < ru)
    (hrl : rl ^ 2 + qu ^ 2 ≤ 1) (hru : 1 ≤ ru ^ 2 + ql ^ 2) (h : span t = 1.2) :
    (ql < 1 / cosh t ∧ 1 / cosh t < qu) ∧
      (rl + 0.6 * ql < areaRatio t ∧ areaRatio t < ru + 0.6 * qu) := by
  have ht : 0 < t := hl.trans h1
  obtain ⟨e, g⟩ := area_of_span ht h
  have n1 : ql < 1.2 / (2 * t) := by
    rw [lt_div_iff₀ (by linarith)]
    nlinarith
  have n2 : 1.2 / (2 * t) < qu := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have r1 : rl < √(1 - (1.2 / (2 * t)) ^ 2) := by
    rw [Real.lt_sqrt hrl0]
    nlinarith
  have r2 : √(1 - (1.2 / (2 * t)) ^ 2) < ru := by
    rw [Real.sqrt_lt' hru0]
    nlinarith
  refine ⟨⟨by rw [e]; exact n1, by rw [e]; exact n2⟩, ?_, ?_⟩
  · rw [g]
    linarith
  · rw [g]
    linarith

/-- **The two films for `h = 1.2 R`** (§4.C and the last exercise): the fat one has the neck
`0.745 R` and `1.114` times the area of the discs, the thin one the neck `0.352 R` and `1.147`
times that area; the pass between the film and the two discs is `0.033 · 2πR²` high. -/
theorem film_at_wide : ∃ t₁ t₂, (0 < t₁ ∧ t₁ < tFold) ∧ tFold < t₂ ∧
    span t₁ = 1.2 ∧ span t₂ = 1.2 ∧
    (0.745 < 1 / cosh t₁ ∧ 1 / cosh t₁ < 0.7452) ∧
    (0.3518 < 1 / cosh t₂ ∧ 1 / cosh t₂ < 0.352) ∧
    (1.1138 < areaRatio t₁ ∧ areaRatio t₁ < 1.1142) ∧
    (1.1471 < areaRatio t₂ ∧ areaRatio t₂ < 1.1473) ∧
    (0.0329 < areaRatio t₂ - areaRatio t₁ ∧ areaRatio t₂ - areaRatio t₁ < 0.0334) := by
  obtain ⟨f1, f2⟩ := tFold_bounds
  obtain ⟨t₁, t₂, ⟨p1, p2⟩, ⟨q1, q2⟩, p3, q3⟩ := roots_wide
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := wide_numbers (ql := 0.74503) (qu := 0.74512) (rl := 0.6669)
    (ru := 0.6671) (by norm_num) p1 p2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) p3
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := wide_numbers (ql := 0.35186) (qu := 0.35191) (rl := 0.9360)
    (ru := 0.9361) (by norm_num) q1 q2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) q3
  refine ⟨t₁, t₂, ⟨by linarith, by linarith⟩, by linarith, p3, q3, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    by linarith, by linarith⟩

/-! ### C. Metastability and the snap -/

/-- The landscape of §1.C with a parameter: `x³ - 3μx + y²`. -/
def unfolding (μ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ 3 - 3 * μ * p.1 + p.2 ^ 2

theorem unfolding_gradient (μ x y : ℝ) :
    HasDerivAt (fun x => unfolding μ (x, y)) (3 * x ^ 2 - 3 * μ) x ∧
      HasDerivAt (fun y => unfolding μ (x, y)) (2 * y) y := by
  constructor
  · have h := (((hasDerivAt_id x).pow 3).sub ((hasDerivAt_id x).const_mul (3 * μ))).add_const
      (y ^ 2)
    exact h.congr_deriv (by simp)
  · have h := ((hasDerivAt_id y).pow 2).const_add (x ^ 3 - 3 * μ * x)
    exact h.congr_deriv (by simp)

/-- **A fold of a landscape** (§4.C). For `μ > 0` the landscape `x³ - 3μx + y²` has two flat
points, a valley at `(√μ, 0)` and a pass at `(-√μ, 0)`, and the pass is `4μ√μ = 4μ^{3/2}` above the
valley. At `μ = 0` they have merged into one flat point, which is not an extremum, and the second
derivative along `x` vanishes there. For `μ < 0` there is no flat point at all. -/
theorem unfolding_fold (μ : ℝ) :
    (0 < μ → (∀ x y : ℝ, 3 * x ^ 2 - 3 * μ = 0 ∧ 2 * y = 0 ↔ (x = √μ ∨ x = -√μ) ∧ y = 0) ∧
      IsLocalMin (unfolding μ) (√μ, 0) ∧
      (¬IsLocalMin (unfolding μ) (-√μ, 0) ∧ ¬IsLocalMax (unfolding μ) (-√μ, 0)) ∧
      unfolding μ (-√μ, 0) - unfolding μ (√μ, 0) = 4 * μ * √μ ∧
      4 * μ * √μ = 4 * μ ^ (3 / 2 : ℝ)) ∧
    (μ = 0 → (∀ x y : ℝ, 3 * x ^ 2 - 3 * μ = 0 ∧ 2 * y = 0 ↔ x = 0 ∧ y = 0) ∧
      (¬IsLocalMin (unfolding μ) (0, 0) ∧ ¬IsLocalMax (unfolding μ) (0, 0)) ∧
      6 * (0 : ℝ) = 0) ∧
    (μ < 0 → ∀ x y : ℝ, ¬(3 * x ^ 2 - 3 * μ = 0 ∧ 2 * y = 0)) := by
  refine ⟨fun hμ => ?_, fun hμ => ?_, fun hμ x y h => ?_⟩
  · have hs : √μ ^ 2 = μ := Real.sq_sqrt hμ.le
    have hp : 0 < √μ := Real.sqrt_pos.2 hμ
    refine ⟨fun x y => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨h1, h2⟩
      have h : (x - √μ) * (x + √μ) = 0 := by linear_combination h1 / 3 - hs
      refine ⟨?_, by linarith⟩
      rcases mul_eq_zero.mp h with h | h
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    · rintro ⟨rfl | rfl, rfl⟩
      · exact ⟨by linear_combination 3 * hs, by ring⟩
      · exact ⟨by linear_combination 3 * hs, by ring⟩
    · have h : {p : ℝ × ℝ | -2 * √μ < p.1} ∈ 𝓝 (√μ, (0 : ℝ)) :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds (by simp only [mem_ofPred_eq]; linarith)
      filter_upwards [h] with p hp'
      have hp'' : 0 ≤ p.1 + 2 * √μ := by
        have : -2 * √μ < p.1 := hp'
        linarith
      simp only [unfolding]
      have e : p.1 ^ 3 - 3 * μ * p.1 + p.2 ^ 2 - (√μ ^ 3 - 3 * μ * √μ + 0 ^ 2)
          = (p.1 - √μ) ^ 2 * (p.1 + 2 * √μ) + p.2 ^ 2 := by
        linear_combination (3 * p.1 - 3 * √μ) * hs
      nlinarith [mul_nonneg (sq_nonneg (p.1 - √μ)) hp'', sq_nonneg p.2]
    · refine pass_of_curves (γ := fun u => (-√μ + u, 0)) (δ := fun u => (-√μ, u)) (by fun_prop)
        (by fun_prop) (by simp) (by simp) hp (fun u h0 h1 => ?_) fun u h0 h1 => ?_
      · simp only [unfolding]
        have e : (-√μ + u) ^ 3 - 3 * μ * (-√μ + u) + (0 : ℝ) ^ 2
            - ((-√μ) ^ 3 - 3 * μ * -√μ + (0 : ℝ) ^ 2) = -(u ^ 2 * (3 * √μ - u)) := by
          linear_combination (3 * u) * hs
        nlinarith [mul_pos (pow_pos h0 2) (by linarith : (0 : ℝ) < 3 * √μ - u)]
      · simp only [unfolding]
        nlinarith [pow_pos h0 2]
    · simp only [unfolding]
      linear_combination (-2 * √μ) * hs
    · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hμ, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      ring
  · subst hμ
    refine ⟨fun x y => ⟨?_, ?_⟩, ?_, by norm_num⟩
    · rintro ⟨h1, h2⟩
      have h : x ^ 2 = 0 := by linarith
      exact ⟨pow_eq_zero_iff (by norm_num) |>.mp h, by linarith⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
    · refine pass_of_curves (γ := fun u => (-u, 0)) (δ := fun u => (0, u)) (by fun_prop)
        (by fun_prop) (by simp) (by simp) one_pos (fun u h0 h1 => ?_) fun u h0 h1 => ?_
      · simp only [unfolding]
        nlinarith [pow_pos h0 3]
      · simp only [unfolding]
        nlinarith [pow_pos h0 2]
  · nlinarith [sq_nonneg x, h.1]

/-- **The coefficient of the law of the power `3/2` for the film** (§4.C): the expansion of the
two areas at the fold gives `ΔA / 2πR² ≈ K (h*/R - h/R)^{3/2}` with
`K = (4/3) (t*² - 1)^{1/4} / t*²`, and this number is between `0.754` and `0.755`. -/
theorem fold_coefficient : 0.754 < 4 / 3 * √(√(tFold ^ 2 - 1)) / tFold ^ 2 ∧
    4 / 3 * √(√(tFold ^ 2 - 1)) / tFold ^ 2 < 0.755 := by
  obtain ⟨hb1, hb2⟩ := tFold_bounds
  have lo : (0.662725 : ℝ) < √(tFold ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hi : √(tFold ^ 2 - 1) < (0.662775 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith
  have lo2 : (0.81407 : ℝ) < √(√(tFold ^ 2 - 1)) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hi2 : √(√(tFold ^ 2 - 1)) < (0.81412 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hp : (0 : ℝ) < tFold ^ 2 := by positivity
  constructor
  · rw [lt_div_iff₀ hp]
    nlinarith
  · rw [div_lt_iff₀ hp]
    nlinarith

/-- **Why the film does not hop** (§4.C): for rings of the radius `5 cm`, the tension `0.03 N/m`
on each of the two faces and the pass `0.033 · 2πR²`, the barrier is between `3.1 · 10⁻⁵` and
`3.2 · 10⁻⁵` joules, which at `298.15 K` is between `7 · 10¹⁵` and `8 · 10¹⁵` times `k_B T`. -/
theorem film_barrier :
    (3.1e-5 < 0.033 * (2 * π * 0.05 ^ 2) * (2 * 0.03) ∧
      0.033 * (2 * π * 0.05 ^ 2) * (2 * 0.03) < 3.2e-5) ∧
    (7e15 < 0.033 * (2 * π * 0.05 ^ 2) * (2 * 0.03) / (1.380649e-23 * 298.15) ∧
      0.033 * (2 * π * 0.05 ^ 2) * (2 * 0.03) / (1.380649e-23 * 298.15) < 8e15) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  refine ⟨⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

/-- **Two discs are a valley too**: a thin tube of the radius `ε` between them adds the area
`2πεh` and removes two small discs, `2πε(h - ε) > 0` in all. -/
theorem tube_area {ε h : ℝ} (hε : 0 < ε) (hh : ε < h) :
    2 * π * ε * h - 2 * (π * ε ^ 2) = 2 * π * ε * (h - ε) ∧ 0 < 2 * π * ε * (h - ε) :=
  ⟨by ring, mul_pos (mul_pos (mul_pos two_pos pi_pos) hε) (sub_pos.2 hh)⟩

/-! ### D. Stability: the second variation and a Jacobi field -/

/-- The Jacobi field `1 - s tanh s` has the derivative `-(tanh s + s / cosh² s)`. -/
theorem jacobi_hasDerivAt (s : ℝ) : HasDerivAt jacobi (-areaRatio s) s := by
  have h := ((hasDerivAt_id' s).mul (hasDerivAt_tanh s)).const_sub 1
  refine h.congr_deriv ?_
  rw [areaRatio]
  ring

/-- **The Jacobi equation on the catenoid**: `φ = 1 - s tanh s` solves `φ'' = -(2 / cosh² s) φ`, the
equation `L φ = 0` of §4.D for a rotationally symmetric `φ`. -/
theorem jacobi_equation (s : ℝ) :
    HasDerivAt (fun x => -areaRatio x) (-(2 / cosh s ^ 2) * jacobi s) s := by
  refine (areaRatio_hasDerivAt s).neg.congr_deriv ?_
  ring

theorem continuous_areaRatio : Continuous areaRatio :=
  continuous_iff_continuousAt.2 fun x => (areaRatio_hasDerivAt x).continuousAt

theorem areaRatio_pos {t : ℝ} (h : 0 < t) : 0 < areaRatio t := by
  have h1 := tanh_pos h
  have h2 : 0 < t / cosh t ^ 2 := div_pos h (pow_pos (cosh_pos t) 2)
  rw [areaRatio]
  linarith

/-- **The family of catenoids gives the Jacobi field.** The derivative of the profile
`a cosh (z/a)` in the parameter `a` is `cosh (z/a) - (z/a) sinh (z/a)`; its component along the
unit normal, which is this divided by `cosh (z/a)`, is `1 - s tanh s` at `s = z/a`. -/
theorem family_derivative {a : ℝ} (ha : 0 < a) (z : ℝ) :
    HasDerivAt (fun b => b * cosh (z / b)) (cosh (z / a) - z / a * sinh (z / a)) a ∧
      (cosh (z / a) - z / a * sinh (z / a)) / cosh (z / a) = jacobi (z / a) := by
  constructor
  · have h1 : HasDerivAt (fun b : ℝ => z / b) ((0 * a - z * 1) / a ^ 2) a :=
      (hasDerivAt_const a z).div (hasDerivAt_id' a) ha.ne'
    have h2 := (hasDerivAt_id' a).mul h1.cosh
    refine h2.congr_deriv ?_
    field_simp
    ring
  · have hc := (cosh_pos (z / a)).ne'
    rw [jacobi, tanh_eq_sinh_div_cosh]
    field_simp

/-- **Jacobi's trick.** Let `ψ` be a positive solution of `ψ'' = q ψ` on `[a, b]`. Then for every
`φ` of class `C¹` that vanishes at both ends,
`∫ (φ'² + q φ²) = ∫ (φ' - (ψ'/ψ) φ)²`:
a positive solution of Jacobi's equation makes the second variation a square. -/
theorem jacobi_trick {a b : ℝ} (hab : a ≤ b) {ψ ψ' q φ φ' : ℝ → ℝ}
    (hψ : ∀ s ∈ Icc a b, HasDerivAt ψ (ψ' s) s) (hψ' : ∀ s ∈ Icc a b, HasDerivAt ψ' (q s * ψ s) s)
    (hpos : ∀ s ∈ Icc a b, 0 < ψ s) (hq : ContinuousOn q (Icc a b))
    (hφ : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s) (hφ' : ContinuousOn φ' (Icc a b))
    (ha : φ a = 0) (hb : φ b = 0) :
    ∫ s in a..b, (φ' s ^ 2 + q s * φ s ^ 2) = ∫ s in a..b, (φ' s - ψ' s / ψ s * φ s) ^ 2 := by
  have hψc : ContinuousOn ψ (Icc a b) := fun s hs => (hψ s hs).continuousAt.continuousWithinAt
  have hψ'c : ContinuousOn ψ' (Icc a b) := fun s hs => (hψ' s hs).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc a b) := fun s hs => (hφ s hs).continuousAt.continuousWithinAt
  have hwc : ContinuousOn (fun s => ψ' s / ψ s) (Icc a b) :=
    hψ'c.div hψc fun s hs => (hpos s hs).ne'
  have hF : ∀ s ∈ uIcc a b, HasDerivAt (fun x => ψ' x / ψ x * φ x ^ 2)
      ((q s - (ψ' s / ψ s) ^ 2) * φ s ^ 2 + 2 * (ψ' s / ψ s) * φ s * φ' s) s := by
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hne := (hpos s hs).ne'
    have h1 : HasDerivAt (fun x => ψ' x / ψ x) ((q s * ψ s * ψ s - ψ' s * ψ' s) / ψ s ^ 2) s :=
      (hψ' s hs).div (hψ s hs) hne
    have h2 : HasDerivAt (fun x => φ x ^ 2) (2 * φ s * φ' s) s :=
      ((hφ s hs).pow 2).congr_deriv (by simp)
    refine (h1.mul h2).congr_deriv ?_
    field_simp
  have hint : IntervalIntegrable
      (fun s => (q s - (ψ' s / ψ s) ^ 2) * φ s ^ 2 + 2 * (ψ' s / ψ s) * φ s * φ' s)
      MeasureTheory.volume a b :=
    (((hq.sub (hwc.pow 2)).mul (hφc.pow 2)).add
      (((continuousOn_const.mul hwc).mul hφc).mul hφ')).intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint
  have hA : IntervalIntegrable (fun s => φ' s ^ 2 + q s * φ s ^ 2) MeasureTheory.volume a b :=
    ((hφ'.pow 2).add (hq.mul (hφc.pow 2))).intervalIntegrable_of_Icc hab
  have hB : IntervalIntegrable (fun s => (φ' s - ψ' s / ψ s * φ s) ^ 2) MeasureTheory.volume a b :=
    ((hφ'.sub (hwc.mul hφc)).pow 2).intervalIntegrable_of_Icc hab
  have hsub : (∫ s in a..b, (φ' s ^ 2 + q s * φ s ^ 2)) -
      ∫ s in a..b, (φ' s - ψ' s / ψ s * φ s) ^ 2 = 0 := by
    rw [← intervalIntegral.integral_sub hA hB]
    have e : (fun s => φ' s ^ 2 + q s * φ s ^ 2 - (φ' s - ψ' s / ψ s * φ s) ^ 2) =
        fun s => (q s - (ψ' s / ψ s) ^ 2) * φ s ^ 2 + 2 * (ψ' s / ψ s) * φ s * φ' s := by
      funext s
      ring
    rw [e, hFTC, ha, hb]
    ring
  linarith

/-- With a positive solution of Jacobi's equation the second variation is non-negative. -/
theorem jacobi_trick_nonneg {a b : ℝ} (hab : a ≤ b) {ψ ψ' q φ φ' : ℝ → ℝ}
    (hψ : ∀ s ∈ Icc a b, HasDerivAt ψ (ψ' s) s) (hψ' : ∀ s ∈ Icc a b, HasDerivAt ψ' (q s * ψ s) s)
    (hpos : ∀ s ∈ Icc a b, 0 < ψ s) (hq : ContinuousOn q (Icc a b))
    (hφ : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s) (hφ' : ContinuousOn φ' (Icc a b))
    (ha : φ a = 0) (hb : φ b = 0) :
    0 ≤ ∫ s in a..b, (φ' s ^ 2 + q s * φ s ^ 2) := by
  rw [jacobi_trick hab hψ hψ' hpos hq hφ hφ' ha hb]
  exact intervalIntegral.integral_nonneg hab fun s _ => sq_nonneg _

/-- … and it vanishes only for `φ = 0`: if the square integrates to zero, then `φ' = (ψ'/ψ) φ`, so
`φ/ψ` is constant, and it is zero at the left end. -/
theorem jacobi_trick_pos {a b : ℝ} (hab : a < b) {ψ ψ' q φ φ' : ℝ → ℝ}
    (hψ : ∀ s ∈ Icc a b, HasDerivAt ψ (ψ' s) s) (hψ' : ∀ s ∈ Icc a b, HasDerivAt ψ' (q s * ψ s) s)
    (hpos : ∀ s ∈ Icc a b, 0 < ψ s) (hq : ContinuousOn q (Icc a b))
    (hφ : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s) (hφ' : ContinuousOn φ' (Icc a b))
    (ha : φ a = 0) (hb : φ b = 0) (hne : ∃ s ∈ Icc a b, φ s ≠ 0) :
    0 < ∫ s in a..b, (φ' s ^ 2 + q s * φ s ^ 2) := by
  rw [jacobi_trick hab.le hψ hψ' hpos hq hφ hφ' ha hb]
  have hψc : ContinuousOn ψ (Icc a b) := fun s hs => (hψ s hs).continuousAt.continuousWithinAt
  have hψ'c : ContinuousOn ψ' (Icc a b) := fun s hs => (hψ' s hs).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc a b) := fun s hs => (hφ s hs).continuousAt.continuousWithinAt
  have hwc : ContinuousOn (fun s => ψ' s / ψ s) (Icc a b) :=
    hψ'c.div hψc fun s hs => (hpos s hs).ne'
  have hBc : ContinuousOn (fun s => (φ' s - ψ' s / ψ s * φ s) ^ 2) (Icc a b) :=
    (hφ'.sub (hwc.mul hφc)).pow 2
  by_contra hcon
  -- the integrand vanishes on the whole interval
  have hzero : ∀ s ∈ Icc a b, φ' s - ψ' s / ψ s * φ s = 0 := by
    intro c hc
    by_contra hc0
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hab
      (continuousOn_const (c := (0 : ℝ))) hBc (fun x _ => sq_nonneg _)
      ⟨c, hc, by positivity⟩
    rw [intervalIntegral.integral_zero] at hlt
    exact hcon hlt
  -- so φ/ψ has zero derivative
  have hconst := constant_of_has_deriv_right_zero (f := fun s => φ s / ψ s) (a := a) (b := b)
    (hφc.div hψc fun s hs => (hpos s hs).ne')
    (fun s hs => by
      have hs' : s ∈ Icc a b := ⟨hs.1, hs.2.le⟩
      have hne' := (hpos s hs').ne'
      have h := (hφ s hs').div (hψ s hs') hne'
      have h0 : (φ' s * ψ s - φ s * ψ' s) / ψ s ^ 2 = 0 := by
        have hz := hzero s hs'
        have : φ' s = ψ' s / ψ s * φ s := by linarith
        rw [this]
        field_simp
        ring
      rw [h0] at h
      exact h.hasDerivWithinAt)
  obtain ⟨s, hs, hsne⟩ := hne
  have h1 := hconst s hs
  simp only [ha, zero_div] at h1
  exact hsne ((div_eq_zero_iff.1 h1).resolve_right (hpos s hs).ne')

/-- The second variation of the area of the catenoid between the rings `s = ±t`, for a rotationally
symmetric normal variation `φ` with the derivative `φ'`, without the factor `2π` (§4.D):
`∫ (φ'² - 2 φ² / cosh² s) ds`. -/
noncomputable def secondVariation (t : ℝ) (φ φ' : ℝ → ℝ) : ℝ :=
  ∫ s in (-t)..t, (φ' s ^ 2 - 2 / cosh s ^ 2 * φ s ^ 2)

theorem continuousOn_potential (s : Set ℝ) : ContinuousOn (fun x : ℝ => -(2 / cosh x ^ 2)) s :=
  (continuous_const.div (continuous_cosh.pow 2)
    fun x => pow_ne_zero 2 (cosh_pos x).ne').neg.continuousOn

/-- **The fat catenoid is stable.** For `0 < t < t*` the Jacobi field `1 - s tanh s` is positive
between the rings, so the second variation is non-negative on every `φ` of class `C¹` that vanishes
on both rings, and it is zero only for `φ = 0`. -/
theorem fat_stable {t : ℝ} (h0 : 0 < t) (ht : t < tFold) {φ φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ Icc (-t) t, HasDerivAt φ (φ' s) s) (hφ' : ContinuousOn φ' (Icc (-t) t))
    (ha : φ (-t) = 0) (hb : φ t = 0) :
    0 ≤ secondVariation t φ φ' ∧ ((∃ s ∈ Icc (-t) t, φ s ≠ 0) → 0 < secondVariation t φ φ') := by
  have e : secondVariation t φ φ' = ∫ s in (-t)..t, (φ' s ^ 2 + -(2 / cosh s ^ 2) * φ s ^ 2) := by
    rw [secondVariation]
    refine intervalIntegral.integral_congr fun s _ => ?_
    ring
  have hψ : ∀ s ∈ Icc (-t) t, HasDerivAt jacobi ((fun x => -areaRatio x) s) s :=
    fun s _ => jacobi_hasDerivAt s
  have hψ' : ∀ s ∈ Icc (-t) t,
      HasDerivAt (fun x => -areaRatio x) ((fun x : ℝ => -(2 / cosh x ^ 2)) s * jacobi s) s :=
    fun s _ => jacobi_equation s
  have hpos : ∀ s ∈ Icc (-t) t, 0 < jacobi s :=
    fun s hs => jacobi_pos ((abs_le.2 ⟨hs.1, hs.2⟩).trans_lt ht)
  rw [e]
  exact ⟨jacobi_trick_nonneg (by linarith) hψ hψ' hpos (continuousOn_potential _) hφ hφ' ha hb,
    fun hne =>
      jacobi_trick_pos (by linarith) hψ hψ' hpos (continuousOn_potential _) hφ hφ' ha hb hne⟩

/-- The second variation in the direction of the Jacobi field itself, on any `[-t, t]`:
`-2 (1 - t tanh t) (tanh t + t / cosh² t)`, a boundary term. -/
theorem jacobi_second_variation (t : ℝ) :
    secondVariation t jacobi (fun s => -areaRatio s) = -2 * jacobi t * areaRatio t := by
  have hd : ∀ s ∈ uIcc (-t) t, HasDerivAt (fun x => jacobi x * -areaRatio x)
      ((-areaRatio s) ^ 2 - 2 / cosh s ^ 2 * jacobi s ^ 2) s := by
    intro s _
    refine ((jacobi_hasDerivAt s).mul (jacobi_equation s)).congr_deriv ?_
    ring
  have hc : Continuous fun s => (-areaRatio s) ^ 2 - 2 / cosh s ^ 2 * jacobi s ^ 2 :=
    (continuous_areaRatio.neg.pow 2).sub
      ((continuous_const.div (continuous_cosh.pow 2) fun x => pow_ne_zero 2 (cosh_pos x).ne').mul
        (continuous_jacobi.pow 2))
  rw [secondVariation,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    jacobi_even, areaRatio_neg]
  ring

/-- **At the fold** the Jacobi field vanishes on both rings and its second variation is zero: the
zero eigenvalue through which the two catenoids merge. -/
theorem fold_zero_mode : jacobi tFold = 0 ∧ jacobi (-tFold) = 0 ∧
    secondVariation tFold jacobi (fun s => -areaRatio s) = 0 := by
  have h : jacobi tFold = 0 := by
    rw [jacobi, tFold_eq]
    ring
  refine ⟨h, by rw [jacobi_even, h], ?_⟩
  rw [jacobi_second_variation, h]
  ring

/-- The second variation in the direction `φ(s) = (1 - s tanh s) - (1 - t tanh t)`, which vanishes
on both rings: `2 k (tanh t + t / cosh² t) - 4 k² tanh t` with `k = 1 - t tanh t`. -/
theorem squeeze_second_variation (t : ℝ) :
    secondVariation t (fun s => jacobi s - jacobi t) (fun s => -areaRatio s) =
      2 * jacobi t * areaRatio t - 4 * jacobi t ^ 2 * tanh t := by
  have hd : ∀ s ∈ uIcc (-t) t, HasDerivAt
      (fun x => jacobi x * -areaRatio x + 2 * jacobi t * areaRatio x - 2 * jacobi t ^ 2 * tanh x)
      ((-areaRatio s) ^ 2 - 2 / cosh s ^ 2 * (jacobi s - jacobi t) ^ 2) s := by
    intro s _
    have h1 := (jacobi_hasDerivAt s).mul (jacobi_equation s)
    have h2 := (areaRatio_hasDerivAt s).const_mul (2 * jacobi t)
    have h3 := (hasDerivAt_tanh s).const_mul (2 * jacobi t ^ 2)
    refine ((h1.add h2).sub h3).congr_deriv ?_
    ring
  have hc : Continuous fun s => (-areaRatio s) ^ 2 - 2 / cosh s ^ 2 * (jacobi s - jacobi t) ^ 2 :=
    (continuous_areaRatio.neg.pow 2).sub
      ((continuous_const.div (continuous_cosh.pow 2) fun x => pow_ne_zero 2 (cosh_pos x).ne').mul
        ((continuous_jacobi.sub continuous_const).pow 2))
  rw [secondVariation,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
    jacobi_even, areaRatio_neg, tanh_neg]
  ring

/-- **The thin catenoid is unstable.** For `t > t*` the squeeze
`φ(s) = (1 - s tanh s) - (1 - t tanh t)` vanishes on both rings and lowers the area to the second
order: the thin catenoid is a saddle. -/
theorem thin_unstable {t : ℝ} (ht : tFold < t) :
    (fun s => jacobi s - jacobi t) (-t) = 0 ∧ (fun s => jacobi s - jacobi t) t = 0 ∧
      secondVariation t (fun s => jacobi s - jacobi t) (fun s => -areaRatio s) < 0 := by
  have h0 : 0 < t := tFold_pos.trans ht
  have hk : jacobi t < 0 := jacobi_neg (by rwa [abs_of_pos h0])
  have hA := areaRatio_pos h0
  have hT := tanh_pos h0
  refine ⟨by simp [jacobi_even], by simp, ?_⟩
  rw [squeeze_second_variation]
  nlinarith [mul_pos (neg_pos.2 hk) hA, mul_nonneg (sq_nonneg (jacobi t)) hT.le]

/-- The bound state of the Pöschl–Teller well `-2 / cosh² s`: the function `1 / cosh s` … -/
theorem sech_hasDerivAt (s : ℝ) : HasDerivAt (fun x => 1 / cosh x) (-(tanh s / cosh s)) s := by
  have hc := (cosh_pos s).ne'
  have h := (hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_cosh s) hc
  refine h.congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  ring

/-- … solves `-ψ'' - (2 / cosh² s) ψ = -ψ`: its energy is `-1`. -/
theorem sech_equation (s : ℝ) :
    HasDerivAt (fun x => -(tanh x / cosh x)) ((1 - 2 / cosh s ^ 2) * (1 / cosh s)) s := by
  have hc := (cosh_pos s).ne'
  have h := ((hasDerivAt_tanh s).div (hasDerivAt_cosh s) hc).neg
  refine h.congr_deriv ?_
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  nlinarith [cosh_sq s]

/-- **The Pöschl–Teller operator lies above `-1`** on every interval: for `φ` vanishing at both
ends, `∫ (φ'² - 2 φ² / cosh² s) ≥ -∫ φ²`, by Jacobi's trick with the bound state `1 / cosh s`. -/
theorem poschl_teller_bound {a b : ℝ} (hab : a ≤ b) {φ φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s) (hφ' : ContinuousOn φ' (Icc a b))
    (ha : φ a = 0) (hb : φ b = 0) :
    0 ≤ ∫ s in a..b, (φ' s ^ 2 + (1 - 2 / cosh s ^ 2) * φ s ^ 2) :=
  jacobi_trick_nonneg hab (ψ := fun x => 1 / cosh x) (ψ' := fun x => -(tanh x / cosh x))
    (q := fun x => 1 - 2 / cosh x ^ 2)
    (fun s _ => sech_hasDerivAt s) (fun s _ => sech_equation s)
    (fun s _ => by positivity)
    (continuous_const.sub (continuous_const.div (continuous_cosh.pow 2)
      fun x => pow_ne_zero 2 (cosh_pos x).ne')).continuousOn
    hφ hφ' ha hb

/-- **The modes with `cos mθ`, `m ≥ 1`, stay positive** on every catenoid, fat or thin: for the
variation `φ(s) cos mθ` the second variation is `π ∫ (φ'² + m² φ² - 2 φ² / cosh² s) ds`, and
`m² ≥ 1` lifts the Pöschl–Teller operator above zero. The film can die only through its
rotationally symmetric mode. -/
theorem angular_modes_stable {t : ℝ} (h0 : 0 ≤ t) {m : ℝ} (hm : 1 ≤ m ^ 2) {φ φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ Icc (-t) t, HasDerivAt φ (φ' s) s) (hφ' : ContinuousOn φ' (Icc (-t) t))
    (ha : φ (-t) = 0) (hb : φ t = 0) :
    0 ≤ ∫ s in (-t)..t, (φ' s ^ 2 + m ^ 2 * φ s ^ 2 - 2 / cosh s ^ 2 * φ s ^ 2) := by
  have hab : -t ≤ t := by linarith
  have hφc : ContinuousOn φ (Icc (-t) t) := fun s hs => (hφ s hs).continuousAt.continuousWithinAt
  have hpot : ContinuousOn (fun x : ℝ => 2 / cosh x ^ 2) (Icc (-t) t) :=
    (continuous_const.div (continuous_cosh.pow 2)
      fun x => pow_ne_zero 2 (cosh_pos x).ne').continuousOn
  have h1 := poschl_teller_bound hab hφ hφ' ha hb
  refine h1.trans (intervalIntegral.integral_mono_on hab ?_ ?_ fun s _ => ?_)
  · exact ((hφ'.pow 2).add
      ((continuousOn_const.sub hpot).mul (hφc.pow 2))).intervalIntegrable_of_Icc hab
  · exact (((hφ'.pow 2).add (continuousOn_const.mul (hφc.pow 2))).sub
      (hpot.mul (hφc.pow 2))).intervalIntegrable_of_Icc hab
  · nlinarith [sq_nonneg (φ s)]

/-- **The well is the curvature.** On the catenoid with the metric `cosh² s (dθ² + ds²)` the
Gaussian curvature is `-1/cosh⁴ s` (`SurfaceMetric.K_catenoid`), and `2K` times the element of area
`cosh² s` is the potential `-2/cosh² s` of the second variation. -/
theorem potential_is_curvature (p : ℝ × ℝ) :
    2 * (SurfaceMetric.conformal fun q => cosh q.2 ^ 2).K p * cosh p.2 ^ 2 =
      -(2 / cosh p.2 ^ 2) := by
  rw [SurfaceMetric.K_catenoid]
  have h := (cosh_pos p.2).ne'
  field_simp

/-- Over a full turn the squares of `cos mθ` and of `sin mθ` integrate to `π`, for `m ≥ 1`. -/
theorem angular_integrals {m : ℕ} (hm : 1 ≤ m) :
    ∫ θ in (0 : ℝ)..(2 * π), cos (m * θ) ^ 2 = π ∧
      ∫ θ in (0 : ℝ)..(2 * π), sin (m * θ) ^ 2 = π := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hs : sin (m * (2 * π)) = 0 := by rw [sin_periodic.nat_mul_eq m, sin_zero]
  have hc : cos (m * (2 * π)) = 1 := cos_nat_mul_two_pi m
  have h1 : ∫ θ in (0 : ℝ)..(2 * π), cos (m * θ) ^ 2 =
      (m : ℝ)⁻¹ • ∫ x in (m * 0 : ℝ)..(m * (2 * π)), cos x ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hm0
  have h2 : ∫ θ in (0 : ℝ)..(2 * π), sin (m * θ) ^ 2 =
      (m : ℝ)⁻¹ • ∫ x in (m * 0 : ℝ)..(m * (2 * π)), sin x ^ 2 :=
    intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hm0
  constructor
  · rw [h1, integral_cos_sq, hs, hc]
    simp only [mul_zero, sin_zero, sub_zero, zero_add, smul_eq_mul]
    field_simp
  · rw [h2, integral_sin_sq, hs, hc]
    simp only [mul_zero, sin_zero, sub_zero, zero_add, zero_mul, smul_eq_mul]
    field_simp

/-- **A mode with `m` waves around the neck.** For `u = φ(s) cos mθ` the derivatives are
`u_s = φ'(s) cos mθ` and `u_θ = -m φ(s) sin mθ`; with `a = φ'(s)`, `b = φ(s)` and `c = 2/cosh² s`
the integral over the angle of `u_s² + u_θ² - c u²` is `π (a² + m² b² - c b²)`. -/
theorem angular_reduction {m : ℕ} (hm : 1 ≤ m) (a b c : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * π), ((a * cos (m * θ)) ^ 2 + (-(m * b * sin (m * θ))) ^ 2 -
        c * (b * cos (m * θ)) ^ 2) = π * (a ^ 2 + m ^ 2 * b ^ 2 - c * b ^ 2) := by
  obtain ⟨h1, h2⟩ := angular_integrals hm
  have e : ∀ θ : ℝ, (a * cos (m * θ)) ^ 2 + (-(m * b * sin (m * θ))) ^ 2 -
      c * (b * cos (m * θ)) ^ 2 =
      (a ^ 2 - c * b ^ 2) * cos (m * θ) ^ 2 + m ^ 2 * b ^ 2 * sin (m * θ) ^ 2 := fun θ => by ring
  simp_rw [e]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1, h2]
  · ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- **The modes with `cos mθ`, `m ≥ 1`, never destabilize the film**: the second variation of the
area in the direction `φ(s) cos mθ`, the integral over the strip, is not negative, whatever the
distance of the rings. The film can die only through its rotationally symmetric mode. -/
theorem angular_second_variation {t : ℝ} (h0 : 0 ≤ t) {m : ℕ} (hm : 1 ≤ m) {φ φ' : ℝ → ℝ}
    (hφ : ∀ s ∈ Icc (-t) t, HasDerivAt φ (φ' s) s) (hφ' : ContinuousOn φ' (Icc (-t) t))
    (ha : φ (-t) = 0) (hb : φ t = 0) :
    0 ≤ ∫ s in (-t)..t, ∫ θ in (0 : ℝ)..(2 * π), ((φ' s * cos (m * θ)) ^ 2 +
      (-(m * φ s * sin (m * θ))) ^ 2 - 2 / cosh s ^ 2 * (φ s * cos (m * θ)) ^ 2) := by
  simp_rw [angular_reduction hm]
  rw [intervalIntegral.integral_const_mul]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  exact mul_nonneg pi_pos.le (angular_modes_stable h0 hm2 hφ hφ' ha hb)

/-! ## 5. Sheets of energy that almost intersect -/

/-- **The two adiabatic sheets** of the crossing `!![αt/2, H₁₂; H₁₂, -αt/2]` are
`±√((αt/2)² + H₁₂²)`. -/
theorem avoided_levels (α t H₁₂ lam : ℝ) :
    (!![α * t / 2, H₁₂; H₁₂, -(α * t / 2)] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      lam = √((α * t / 2) ^ 2 + H₁₂ ^ 2) ∨ lam = -√((α * t / 2) ^ 2 + H₁₂ ^ 2) := by
  rw [add_comm ((α * t / 2) ^ 2) (H₁₂ ^ 2)]
  exact QMAdiabatic.cone_eigenvalues H₁₂ (α * t / 2) lam

/-- **The smallest gap** between the sheets is `2|H₁₂|`, and it is reached only at `t = 0`. -/
theorem smallest_gap {α : ℝ} (hα : α ≠ 0) (t H₁₂ : ℝ) :
    2 * |H₁₂| ≤ √((α * t / 2) ^ 2 + H₁₂ ^ 2) - -√((α * t / 2) ^ 2 + H₁₂ ^ 2) ∧
      (√((α * t / 2) ^ 2 + H₁₂ ^ 2) - -√((α * t / 2) ^ 2 + H₁₂ ^ 2) = 2 * |H₁₂| ↔ t = 0) := by
  obtain ⟨-, h1, h2⟩ := QMAdiabatic.avoided_crossing (α * t / 2) H₁₂
  refine ⟨by linarith, ?_⟩
  constructor
  · intro h
    have h3 : α * t / 2 = 0 := h2.1 (by linarith)
    rcases mul_eq_zero.mp (by linarith : α * t = 0) with h4 | h4
    · exact absurd h4 hα
    · exact h4
  · intro h
    have h3 := h2.2 (by rw [h]; ring)
    linarith

/-- **The salt molecule**: the ionic curve starts `5.14 - 3.61 = 1.53 eV` above the covalent one and
falls as `14.40 eV Å / r`, so the two cross at `r = 14.40/1.53`, between `9.41` and `9.42`
ångströms. -/
theorem salt_crossing :
    (5.14 : ℝ) - 3.61 = 1.53 ∧ (∀ r : ℝ, 0 < r → (1.53 - 14.40 / r = 0 ↔ r = 14.40 / 1.53)) ∧
      (9.41 : ℝ) < 14.40 / 1.53 ∧ (14.40 : ℝ) / 1.53 < 9.42 := by
  refine ⟨by norm_num, fun r hr => ?_, by norm_num, by norm_num⟩
  constructor
  · intro h
    have h2 : (1.53 : ℝ) = 14.40 / r := by linarith
    rw [eq_div_iff hr.ne'] at h2
    rw [eq_div_iff (by norm_num)]
    linarith
  · intro h
    rw [h]
    norm_num

/-- **The Coulomb energy of two unit charges one ångström apart**, `αħc/e · 10¹⁰`, is between
`14.3996` and `14.3997` electronvolts (with the fine-structure constant of CODATA 2022). -/
theorem coulomb_angstrom :
    7.2973525643e-3 * (6.62607015e-34 / (2 * π) * 299792458) / 1.602176634e-19 * 1e10 =
        7.2973525643e-3 * 6.62607015e-34 * 299792458 * 1e10 / (2 * 1.602176634e-19) / π ∧
      14.3996 <
        7.2973525643e-3 * 6.62607015e-34 * 299792458 * 1e10 / (2 * 1.602176634e-19) / π ∧
      7.2973525643e-3 * 6.62607015e-34 * 299792458 * 1e10 / (2 * 1.602176634e-19) / π <
        14.3997 := by
  refine ⟨?_, div_pi_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have hπ := pi_ne_zero
  field_simp

/-- **The probability of Landau and Zener** of ending on the other adiabatic sheet, when a crossing
with the coupling `H₁₂` is passed at the rate `α`. -/
noncomputable def landauZener (H₁₂ α ħ : ℝ) : ℝ := exp (-(2 * π * H₁₂ ^ 2 / (ħ * |α|)))

/-- It is a probability, and it is one only without a coupling. -/
theorem landauZener_range {ħ α : ℝ} (hħ : 0 < ħ) (hα : α ≠ 0) (H₁₂ : ℝ) :
    0 < landauZener H₁₂ α ħ ∧ landauZener H₁₂ α ħ ≤ 1 ∧ (landauZener H₁₂ α ħ = 1 ↔ H₁₂ = 0) := by
  have hden : 0 < ħ * |α| := mul_pos hħ (abs_pos.2 hα)
  have h : 0 ≤ 2 * π * H₁₂ ^ 2 / (ħ * |α|) := by positivity
  refine ⟨exp_pos _, exp_le_one_iff.2 (by linarith), ?_⟩
  rw [landauZener, exp_eq_one_iff, neg_eq_zero, div_eq_zero_iff]
  constructor
  · rintro (h1 | h1)
    · have h2 : H₁₂ ^ 2 = 0 := by
        rcases mul_eq_zero.mp h1 with h3 | h3
        · exact absurd h3 (by positivity)
        · exact h3
      exact pow_eq_zero_iff (by norm_num) |>.mp h2
    · exact absurd h1 hden.ne'
  · intro h1
    left
    rw [h1]
    ring

/-- **Only the ratio `H₁₂²/|α|` matters.** -/
theorem landauZener_only_ratio {H H' α α' : ℝ} (ħ : ℝ) (h : H ^ 2 / |α| = H' ^ 2 / |α'|) :
    landauZener H α ħ = landauZener H' α' ħ := by
  have e : ∀ K a : ℝ, 2 * π * K ^ 2 / (ħ * |a|) = 2 * π / ħ * (K ^ 2 / |a|) := fun K a => by ring
  rw [landauZener, landauZener, e, e, h]

/-- **Twice as fast**: the probability `P` becomes `√P`. -/
theorem landauZener_twice_fast (H₁₂ α ħ : ℝ) :
    landauZener H₁₂ (2 * α) ħ = √(landauZener H₁₂ α ħ) := by
  rw [landauZener, landauZener, ← Real.exp_half, abs_mul, abs_two]
  congr 1
  ring

/-- **Twice as slow**: the probability `P` becomes `P²`. -/
theorem landauZener_twice_slow (H₁₂ α ħ : ℝ) :
    landauZener H₁₂ (α / 2) ħ = landauZener H₁₂ α ħ ^ 2 := by
  rw [landauZener, landauZener, sq (exp _), ← exp_add, abs_div, abs_two]
  congr 1
  ring

/-- **Half the coupling**: the probability `P` becomes `P^{1/4}`. -/
theorem landauZener_half_coupling (H₁₂ α ħ : ℝ) :
    landauZener (H₁₂ / 2) α ħ = landauZener H₁₂ α ħ ^ (1 / 4 : ℝ) := by
  rw [landauZener, landauZener, ← Real.exp_mul]
  congr 1
  ring

/-- **The exponent as a ratio of two times**: `2π` times the time `|H₁₂|/|α|` spent in the window of
the crossing, divided by the time `ħ/|H₁₂|` needed to resolve the gap. -/
theorem landauZener_two_times (H₁₂ α ħ : ℝ) :
    2 * π * H₁₂ ^ 2 / (ħ * |α|) = 2 * π * ((|H₁₂| / |α|) / (ħ / |H₁₂|)) := by
  rw [← sq_abs H₁₂, div_div_eq_mul_div]
  ring

/-- **A fast passage jumps**: the probability tends to one as the rate grows. -/
theorem landauZener_fast (H₁₂ : ℝ) {ħ : ℝ} (hħ : 0 < ħ) :
    Tendsto (fun α => landauZener H₁₂ α ħ) atTop (𝓝 1) := by
  have h1 : Tendsto (fun α : ℝ => ħ * |α|) atTop atTop :=
    tendsto_abs_atTop_atTop.const_mul_atTop hħ
  have h2 : Tendsto (fun α : ℝ => 2 * π * H₁₂ ^ 2 / (ħ * |α|)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h1
  have h3 : Tendsto (fun α : ℝ => exp (-(2 * π * H₁₂ ^ 2 / (ħ * |α|)))) atTop (𝓝 (exp (-0))) :=
    (continuous_exp.tendsto _).comp h2.neg
  simpa [landauZener] using h3

/-- **A slow passage follows its sheet**: with a coupling, the probability tends to zero as the
rate tends to zero. -/
theorem landauZener_slow {H₁₂ ħ : ℝ} (hH : H₁₂ ≠ 0) (hħ : 0 < ħ) :
    Tendsto (fun α => landauZener H₁₂ α ħ) (𝓝[>] 0) (𝓝 0) := by
  have hc : 0 < 2 * π * H₁₂ ^ 2 / ħ := by positivity
  have h1 : Tendsto (fun α : ℝ => 2 * π * H₁₂ ^ 2 / ħ * α⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have h2 : Tendsto (fun α : ℝ => 2 * π * H₁₂ ^ 2 / (ħ * |α|)) (𝓝[>] 0) atTop := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α hα
    rw [abs_of_pos hα]
    ring
  exact Real.tendsto_exp_neg_atTop_nhds_zero.comp h2

private theorem lz_between {H a q lo hi el eh L U : ℝ} (ha : 0 < a)
    (hq : 2 * H ^ 2 / (0.658 * a) = q) (hq0 : 0 < q) (h1 : lo < 3.141592 * q)
    (h2 : 3.141593 * q < hi) (hel : el < exp lo) (heh : exp hi < eh) (hL0 : 0 < L)
    (hL : L * eh ≤ 1) (hU0 : 0 < U) (hU : 1 ≤ U * el) :
    L < landauZener H a 0.658 ∧ landauZener H a 0.658 < U := by
  have e : 2 * π * H ^ 2 / (0.658 * |a|) = π * q := by
    rw [abs_of_pos ha, ← hq]
    ring
  rw [landauZener, e]
  exact exp_neg_between (by nlinarith [mul_pos (sub_pos.2 pi_gt_d6) hq0])
    (by nlinarith [mul_pos (sub_pos.2 pi_lt_d6) hq0]) hel heh hL0 hL hU0 hU

/-- **The worked example of §5.C**: `H₁₂ = 0.1 eV`, `α = 0.1 eV/fs`, `ħ = 0.658 eV fs`. The exponent
is between `0.9548` and `0.9549` and the probability between `0.384` and `0.385`; twice as fast it
is between `0.620` and `0.621`, twice as slow between `0.148` and `0.149`; with half the coupling
it is between `0.78` and `0.79`. -/
theorem landauZener_example :
    (0.9548 < 2 * π * (0.1 : ℝ) ^ 2 / (0.658 * |(0.1 : ℝ)|) ∧
      2 * π * (0.1 : ℝ) ^ 2 / (0.658 * |(0.1 : ℝ)|) < 0.9549) ∧
    (0.384 < landauZener 0.1 0.1 0.658 ∧ landauZener 0.1 0.1 0.658 < 0.385) ∧
    (0.620 < landauZener 0.1 0.2 0.658 ∧ landauZener 0.1 0.2 0.658 < 0.621) ∧
    (0.148 < landauZener 0.1 0.05 0.658 ∧ landauZener 0.1 0.05 0.658 < 0.149) ∧
    (0.78 < landauZener 0.05 0.1 0.658 ∧ landauZener 0.05 0.1 0.658 < 0.79) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : 2 * π * (0.1 : ℝ) ^ 2 / (0.658 * |(0.1 : ℝ)|) = π / 3.29 := by
      rw [abs_of_pos (by norm_num)]
      ring
    rw [e]
    constructor
    · rw [lt_div_iff₀ (by norm_num)]
      linarith [pi_gt_d6]
    · rw [div_lt_iff₀ (by norm_num)]
      linarith [pi_lt_d6]
  · exact lz_between (q := 1 / 3.29) (lo := 0.9548) (hi := 0.9549) (el := 2.598) (eh := 2.5985)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (exp_lower 0 (x := 0.9548) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum]))
      (exp_upper 0 (x := 0.9549) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum]))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lz_between (q := 1 / 6.58) (lo := 0.4774) (hi := 0.4775) (el := 1.6118) (eh := 1.6121)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (exp_lower 0 (x := 0.4774) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum]))
      (exp_upper 0 (x := 0.4775) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum]))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lz_between (q := 1 / 1.645) (lo := 1.9097) (hi := 1.9098) (el := 6.751) (eh := 6.7518)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (exp_lower 1 (x := 0.9097) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum]))
      (exp_upper 1 (x := 0.9098) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum]))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact lz_between (q := 1 / 13.16) (lo := 0.2387) (hi := 0.2388) (el := 1.2695) (eh := 1.2698)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (exp_lower 0 (x := 0.2387) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum]))
      (exp_upper 0 (x := 0.2388) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [expSum]))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **The fourth root of the exercise**: `0.38^{1/4}` is between `0.78` and `0.79`. -/
theorem fourth_root_example :
    (0.78 : ℝ) < 0.38 ^ (1 / 4 : ℝ) ∧ (0.38 : ℝ) ^ (1 / 4 : ℝ) < 0.79 := by
  have h0 : (0 : ℝ) ≤ 0.38 ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by norm_num) _
  have h4 : ((0.38 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 0.38 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · apply lt_of_pow_lt_pow_left₀ 4 h0
    rw [h4]
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [h4]
    norm_num

/-- **Planck's constant in the units of the example**: `ħ` is between `0.6582` and `0.6583`
electronvolt femtoseconds. -/
theorem hbar_eV_fs :
    6.62607015e-34 / (2 * π) / 1.602176634e-19 * 1e15 =
        6.62607015e-34 * 1e15 / (2 * 1.602176634e-19) / π ∧
      0.6582 < 6.62607015e-34 * 1e15 / (2 * 1.602176634e-19) / π ∧
      6.62607015e-34 * 1e15 / (2 * 1.602176634e-19) / π < 0.6583 := by
  refine ⟨?_, div_pi_between (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  have hπ := pi_ne_zero
  field_simp

/-- **A conical intersection**: the two sheets over the plane of `q₁`, `q₂` are
`Ē ± √(q₁² + q₂²)`. -/
theorem cone_sheets (E q₁ q₂ lam : ℝ) :
    (!![E + q₁, q₂; q₂, E - q₁] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      lam = E + √(q₁ ^ 2 + q₂ ^ 2) ∨ lam = E - √(q₁ ^ 2 + q₂ ^ 2) := by
  have e : !![E + q₁, q₂; q₂, E - q₁] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      !![q₁, q₂; q₂, -q₁] - (lam - E) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [e, QMAdiabatic.cone_eigenvalues q₂ q₁ (lam - E), add_comm (q₂ ^ 2) (q₁ ^ 2)]
  constructor
  · rintro (h | h)
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  · rintro (h | h)
    · exact .inl (by linarith)
    · exact .inr (by linarith)

/-- **The sheets touch only at the tip**: the gap `2√(q₁² + q₂²)` vanishes exactly where both
coordinates do, two conditions; in a molecule of three atoms, with `3 · 3 - 6 = 3` coordinates, they
leave a seam of dimension one. -/
theorem cone_tip (E q₁ q₂ : ℝ) :
    (E + √(q₁ ^ 2 + q₂ ^ 2) - (E - √(q₁ ^ 2 + q₂ ^ 2)) = 0 ↔ q₁ = 0 ∧ q₂ = 0) ∧
      (∀ N : ℤ, 3 * N - 6 - 2 = 3 * N - 8) ∧ (3 * 3 - 6 - 2 : ℤ) = 1 := by
  refine ⟨?_, fun N => by ring, by norm_num⟩
  have h : E + √(q₁ ^ 2 + q₂ ^ 2) - (E - √(q₁ ^ 2 + q₂ ^ 2)) = 2 * √(q₁ ^ 2 + q₂ ^ 2) := by ring
  rw [h, mul_eq_zero, Real.sqrt_eq_zero (by positivity)]
  constructor
  · rintro (h1 | h1)
    · norm_num at h1
    · have hq1 : q₁ ^ 2 = 0 := by nlinarith [sq_nonneg q₁, sq_nonneg q₂]
      have hq2 : q₂ ^ 2 = 0 := by nlinarith [sq_nonneg q₁, sq_nonneg q₂]
      exact ⟨by simpa using hq1, by simpa using hq2⟩
  · rintro ⟨rfl, rfl⟩
    right
    ring

/-! ## 6. Witten's deformation -/

/-- **Witten's deformed derivative** on functions of one variable:
`d(e^{tf} u) = e^{tf}(u' + t f' u)`, so `e^{-tf} d e^{tf}` sends `u` to `u' + t f' u`. -/
theorem witten_conjugation {f f' u u' : ℝ → ℝ} (t x : ℝ) (hf : HasDerivAt f (f' x) x)
    (hu : HasDerivAt u (u' x) x) :
    HasDerivAt (fun y => exp (t * f y) * u y) (exp (t * f x) * (u' x + t * f' x * u x)) x := by
  have h1 : HasDerivAt (fun y => exp (t * f y)) (exp (t * f x) * (t * f' x)) x :=
    (hf.const_mul t).exp
  exact (h1.mul hu).congr_deriv (by ring)

/-- **Its adjoint** over a period: for functions `u`, `g` whose product returns to its value after
`2π`, the operator `g ↦ -g' + t f' g` is the adjoint of `u ↦ u' + t f' u`. -/
theorem witten_adjoint {u u' g g' f' : ℝ → ℝ} (t : ℝ) (hu : ∀ x, HasDerivAt u (u' x) x)
    (hg : ∀ x, HasDerivAt g (g' x) x) (hu' : Continuous u') (hg' : Continuous g')
    (hf' : Continuous f') (hper : u (2 * π) * g (2 * π) = u 0 * g 0) :
    ∫ x in (0 : ℝ)..(2 * π), (u' x + t * f' x * u x) * g x =
      ∫ x in (0 : ℝ)..(2 * π), u x * (-g' x + t * f' x * g x) := by
  have hcu : Continuous u := continuous_iff_continuousAt.2 fun x => (hu x).continuousAt
  have hcg : Continuous g := continuous_iff_continuousAt.2 fun x => (hg x).continuousAt
  have h0 : ∫ x in (0 : ℝ)..(2 * π), (u' x * g x + u x * g' x) = 0 := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) (2 * π),
        HasDerivAt (fun y => u y * g y) (u' x * g x + u x * g' x) x :=
      fun x _ => (hu x).mul (hg x)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((hu'.mul hcg).add (hcu.mul hg')).intervalIntegrable _ _)]
    linarith
  have hsub : (∫ x in (0 : ℝ)..(2 * π), (u' x + t * f' x * u x) * g x) -
      ∫ x in (0 : ℝ)..(2 * π), u x * (-g' x + t * f' x * g x) =
      ∫ x in (0 : ℝ)..(2 * π), (u' x * g x + u x * g' x) := by
    rw [← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun x _ => ?_
      ring
    · exact ((hu'.add ((continuous_const.mul hf').mul hcu)).mul hcg).intervalIntegrable _ _
    · exact (hcu.mul (hg'.neg.add ((continuous_const.mul hf').mul hcg))).intervalIntegrable _ _
  linarith

/-- **The circle with the height `cos θ`**: the function `e^{-t cos θ}` is killed by the deformed
derivative, and the form `e^{t cos θ} dθ` by its adjoint. The two zero modes are exact. -/
theorem witten_circle (t θ : ℝ) :
    (HasDerivAt (fun x => exp (-t * cos x)) (t * sin θ * exp (-t * cos θ)) θ ∧
      t * sin θ * exp (-t * cos θ) + t * (-sin θ) * exp (-t * cos θ) = 0) ∧
    (HasDerivAt (fun x => exp (t * cos x)) (-(t * sin θ) * exp (t * cos θ)) θ ∧
      -(-(t * sin θ) * exp (t * cos θ)) + t * (-sin θ) * exp (t * cos θ) = 0) := by
  refine ⟨⟨?_, by ring⟩, ?_, by ring⟩
  · exact (((hasDerivAt_cos θ).const_mul (-t)).exp).congr_deriv (by ring)
  · exact (((hasDerivAt_cos θ).const_mul t).exp).congr_deriv (by ring)

/-- The function peaks at the minimum `θ = π` of the height and the form at its maximum `θ = 0`. -/
theorem witten_circle_peaks {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    exp (-t * cos θ) ≤ exp (-t * cos π) ∧ exp (t * cos θ) ≤ exp (t * cos 0) := by
  rw [cos_pi, cos_zero]
  constructor
  · apply exp_le_exp.2
    nlinarith [neg_one_le_cos θ]
  · apply exp_le_exp.2
    nlinarith [cos_le_one θ]

/-- **The well `f = λx²/2` on functions**: for `u = e^{-t|λ|x²/2}` the deformed Laplacian
`-u'' + t²f'²u - t f''u` is `(t|λ| - tλ) u`: the lowest level `t|λ|` of the oscillator, shifted
by `-tλ`. It is zero exactly at a minimum, `λ > 0`. -/
theorem witten_well (t lam x : ℝ) :
    HasDerivAt (fun y => exp (-(t * |lam| * y ^ 2 / 2)))
        (-(t * |lam| * x) * exp (-(t * |lam| * x ^ 2 / 2))) x ∧
    HasDerivAt (fun y => -(t * |lam| * y) * exp (-(t * |lam| * y ^ 2 / 2)))
        ((t ^ 2 * lam ^ 2 * x ^ 2 - t * |lam|) * exp (-(t * |lam| * x ^ 2 / 2))) x ∧
    -((t ^ 2 * lam ^ 2 * x ^ 2 - t * |lam|) * exp (-(t * |lam| * x ^ 2 / 2))) +
        t ^ 2 * (lam * x) ^ 2 * exp (-(t * |lam| * x ^ 2 / 2)) -
        t * lam * exp (-(t * |lam| * x ^ 2 / 2)) =
      (t * |lam| - t * lam) * exp (-(t * |lam| * x ^ 2 / 2)) := by
  have hin : HasDerivAt (fun y : ℝ => -(t * |lam| * y ^ 2 / 2)) (-(t * |lam| * x)) x := by
    have h := (((hasDerivAt_pow 2 x).const_mul (t * |lam|)).div_const 2).neg
    exact h.congr_deriv (by norm_num; ring)
  have h1 : HasDerivAt (fun y => exp (-(t * |lam| * y ^ 2 / 2)))
      (-(t * |lam| * x) * exp (-(t * |lam| * x ^ 2 / 2))) x :=
    hin.exp.congr_deriv (by ring)
  have hlin : HasDerivAt (fun y : ℝ => -(t * |lam| * y)) (-(t * |lam|)) x := by
    have h := ((hasDerivAt_id x).const_mul (t * |lam|)).neg
    exact h.congr_deriv (by ring)
  refine ⟨h1, ?_, by ring⟩
  exact (hlin.mul h1).congr_deriv
    (by linear_combination (t ^ 2 * x ^ 2 * exp (-(t * |lam| * x ^ 2 / 2))) * sq_abs lam)

private theorem level_zero {c : ℝ} (hc : 0 < c) (N : ℕ) :
    0 ≤ c * N ∧ (c * N = 0 ↔ N = 0) := by
  refine ⟨mul_nonneg hc.le (Nat.cast_nonneg N), ?_⟩
  rw [mul_eq_zero, Nat.cast_eq_zero]
  exact ⟨fun h => h.resolve_left hc.ne', fun h => Or.inr h⟩

private theorem level_pos {c : ℝ} (hc : 0 < c) (N : ℕ) : 0 < c * (2 * N + 2) := by positivity

/-- **One coordinate of Witten's oscillator.** With `N` quanta and the sign `s = 1` on forms that
contain `dxⁱ`, `s = -1` on the others, the level is `t|λ|(2N + 1) + tλs`. It is never negative, and
it is zero exactly when `N = 0` and `dxⁱ` is present precisely for `λ < 0`. -/
theorem witten_oscillator {t lam : ℝ} (ht : 0 < t) (hl : lam ≠ 0) (N : ℕ) {s : ℝ}
    (hs : s = 1 ∨ s = -1) :
    0 ≤ t * |lam| * (2 * N + 1) + t * lam * s ∧
      (t * |lam| * (2 * N + 1) + t * lam * s = 0 ↔ N = 0 ∧ (s = 1 ↔ lam < 0)) := by
  rcases hs with rfl | rfl <;> rcases lt_or_gt_of_ne hl with h | h
  · have e : t * |lam| * (2 * N + 1) + t * lam * 1 = 2 * t * -lam * N := by
      rw [abs_of_neg h]
      ring
    obtain ⟨a, b⟩ := level_zero (c := 2 * t * -lam) (by nlinarith) N
    rw [e]
    exact ⟨a, b.trans ⟨fun hN => ⟨hN, fun _ => h, fun _ => rfl⟩, fun hh => hh.1⟩⟩
  · have e : t * |lam| * (2 * N + 1) + t * lam * 1 = t * lam * (2 * N + 2) := by
      rw [abs_of_pos h]
      ring
    have hpos := level_pos (mul_pos ht h) N
    rw [e]
    exact ⟨hpos.le, fun h0 => absurd h0 hpos.ne', fun hh => absurd (hh.2.1 rfl) (not_lt.2 h.le)⟩
  · have e : t * |lam| * (2 * N + 1) + t * lam * -1 = t * -lam * (2 * N + 2) := by
      rw [abs_of_neg h]
      ring
    have hpos := level_pos (mul_pos ht (neg_pos.2 h)) N
    rw [e]
    exact ⟨hpos.le, fun h0 => absurd h0 hpos.ne', fun hh => absurd (hh.2.2 h) (by norm_num)⟩
  · have e : t * |lam| * (2 * N + 1) + t * lam * -1 = 2 * t * lam * N := by
      rw [abs_of_pos h]
      ring
    obtain ⟨a, b⟩ := level_zero (c := 2 * t * lam) (by nlinarith) N
    rw [e]
    exact ⟨a, b.trans ⟨fun hN => ⟨hN, fun h1 => absurd h1 (by norm_num),
      fun h1 => absurd h1 (not_lt.2 h.le)⟩, fun hh => hh.1⟩⟩

/-- **One zero mode at each flat point.** The sum of the levels over all the coordinates vanishes
exactly when no oscillator is excited and the form contains `dxⁱ` precisely for the negative `λᵢ`:
one state, whose degree is the index of the point. -/
theorem witten_zero_mode {n : ℕ} {t : ℝ} (ht : 0 < t) (lam : Fin n → ℝ) (hl : ∀ i, lam i ≠ 0)
    (N : Fin n → ℕ) (s : Fin n → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    (∑ i, (t * |lam i| * (2 * N i + 1) + t * lam i * s i) = 0 ↔
        ∀ i, N i = 0 ∧ (s i = 1 ↔ lam i < 0)) ∧
      ((∀ i, N i = 0 ∧ (s i = 1 ↔ lam i < 0)) →
        (Finset.univ.filter fun i => s i = 1).card =
          (Finset.univ.filter fun i => lam i < 0).card) := by
  constructor
  · rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => (witten_oscillator ht (hl i) (N i) (hs i)).1]
    constructor
    · intro h i
      exact (witten_oscillator ht (hl i) (N i) (hs i)).2.1 (h i (Finset.mem_univ i))
    · intro h i _
      exact (witten_oscillator ht (hl i) (N i) (hs i)).2.2 (h i)
  · intro h
    congr 1
    ext i
    simp [(h i).2]

/-- **Chemistry inside the proof.** Conjugated by `e^{-tf}`, Witten's Laplacian on functions is
`-2t` times the generator `ε v'' - f' v'` of the noisy gradient flow with `ε = 1/(2t)`: first
`d_t (e^{-tf} v) = e^{-tf} v'`, then the adjoint `-g' + t f' g` of `g = e^{-tf} v'`. -/
theorem witten_is_kramers {f f' v v' v'' : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0) (x : ℝ)
    (hf : HasDerivAt f (f' x) x) (hv : HasDerivAt v (v' x) x) (hv' : HasDerivAt v' (v'' x) x) :
    (HasDerivAt (fun y => exp (-(t * f y)) * v y)
        (exp (-(t * f x)) * (v' x - t * f' x * v x)) x ∧
      exp (-(t * f x)) * (v' x - t * f' x * v x) + t * f' x * (exp (-(t * f x)) * v x) =
        exp (-(t * f x)) * v' x) ∧
    (HasDerivAt (fun y => exp (-(t * f y)) * v' y)
        (exp (-(t * f x)) * (v'' x - t * f' x * v' x)) x ∧
      -(exp (-(t * f x)) * (v'' x - t * f' x * v' x)) + t * f' x * (exp (-(t * f x)) * v' x) =
        -(2 * t) * (exp (-(t * f x)) * (1 / (2 * t) * v'' x - f' x * v' x))) := by
  have he : HasDerivAt (fun y => exp (-(t * f y))) (exp (-(t * f x)) * (-(t * f' x))) x :=
    (hf.const_mul t).neg.exp
  refine ⟨⟨(he.mul hv).congr_deriv (by ring), by ring⟩, (he.mul hv').congr_deriv (by ring), ?_⟩
  field_simp
  ring

/-! ## Exercises -/

/-- The function `x³ + y³ - 3xy` of the first exercise. -/
def folium (p : ℝ × ℝ) : ℝ := p.1 ^ 3 + p.2 ^ 3 - 3 * p.1 * p.2

theorem folium_gradient (x y : ℝ) :
    HasDerivAt (fun x => folium (x, y)) (3 * x ^ 2 - 3 * y) x ∧
      HasDerivAt (fun y => folium (x, y)) (3 * y ^ 2 - 3 * x) y := by
  constructor
  · have h := (((hasDerivAt_pow 3 x).add_const (y ^ 3)).sub
      (((hasDerivAt_id x).const_mul 3).mul_const y))
    exact h.congr_deriv (by norm_num)
  · have h := (((hasDerivAt_pow 3 y).const_add (x ^ 3)).sub
      ((hasDerivAt_id y).const_mul (3 * x)))
    exact h.congr_deriv (by norm_num)

/-- **Its flat points** are the origin and `(1, 1)`. -/
theorem folium_critical (x y : ℝ) :
    3 * x ^ 2 - 3 * y = 0 ∧ 3 * y ^ 2 - 3 * x = 0 ↔ (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y = x ^ 2 := by linarith
    subst hy
    have h : x * ((x - 1) * (x ^ 2 + x + 1)) = 0 := by linear_combination h2 / 3
    rcases mul_eq_zero.mp h with h | h
    · left
      rw [h]
      norm_num
    · rcases mul_eq_zero.mp h with h | h
      · right
        have hx : x = 1 := by linarith
        rw [hx]
        norm_num
      · nlinarith [sq_nonneg (x + 1 / 2)]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- **The Hessian** `!![6x, -3; -3, 6y]` has the determinant `-9` at the origin and `27` at
`(1, 1)`, where its trace is positive and the function has the value `-1`. -/
theorem folium_hessian :
    (6 * 0 : ℝ) * (6 * 0) - (-3) * (-3) = -9 ∧ (6 * 1 : ℝ) * (6 * 1) - (-3) * (-3) = 27 ∧
      (0 : ℝ) < 6 * 1 + 6 * 1 ∧ folium (1, 1) = -1 := by
  norm_num [folium]

/-- **The origin is a pass** and **`(1, 1)` a valley**. -/
theorem folium_points :
    (¬IsLocalMin folium (0, 0) ∧ ¬IsLocalMax folium (0, 0)) ∧ IsLocalMin folium (1, 1) := by
  constructor
  · refine pass_of_curves (γ := fun u => (u, u)) (δ := fun u => (u, -u)) (by fun_prop)
      (by fun_prop) (by simp) (by simp) one_pos (fun u h0 h1 => ?_) fun u h0 h1 => ?_
    · simp only [folium]
      nlinarith [mul_pos (pow_pos h0 2) (by linarith : (0 : ℝ) < 3 - 2 * u)]
    · simp only [folium]
      nlinarith [pow_pos h0 2]
  · have h1 : {p : ℝ × ℝ | -(1 / 2) < p.1} ∈ 𝓝 ((1 : ℝ), (1 : ℝ)) :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds (by norm_num)
    have h2 : {p : ℝ × ℝ | -(1 / 2) < p.2} ∈ 𝓝 ((1 : ℝ), (1 : ℝ)) :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds (by norm_num)
    filter_upwards [h1, h2] with p hp1 hp2
    have hp1' : (0 : ℝ) ≤ p.1 + 1 / 2 := by have : -(1 / 2) < p.1 := hp1; linarith
    have hp2' : (0 : ℝ) ≤ p.2 + 1 / 2 := by have : -(1 / 2) < p.2 := hp2; linarith
    simp only [folium]
    nlinarith [mul_nonneg (sq_nonneg (p.1 - 1)) hp1', mul_nonneg (sq_nonneg (p.2 - 1)) hp2',
      sq_nonneg (p.1 - p.2)]

end Landscape
