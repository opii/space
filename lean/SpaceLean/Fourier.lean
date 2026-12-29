/-
Fourier series and the Fourier transform (lesson `fourier_series_transform`).

* The waves `e^{inx}` are eigenfunctions of the derivative and of the shift (`hasDerivAt_wave`,
  `wave_shift`).
* The coefficients of the square wave and of the sawtooth wave (`square_coeff`, `square_coeff_odd`,
  `square_coeff_even`, `sawtooth_coeff`), their energies, and Parseval's equality for both
  (`parseval_sawtooth`, `parseval_square`); Parseval for the sawtooth is Euler's `ζ(2) = π²/6`
  (`basel_of_parseval`). `zeta_two_from_parseval` proves it from Mathlib's Parseval for the
  complex coefficients (`sawtooth_complex_coeff_norm`), without Mathlib's value of `ζ(2)`;
  `parseval_sawtooth`, `hasSum_odd_sq` and `parseval_square` use `hasSum_zeta_two`.
* Partial sums of the square wave overshoot (`gibbs_one_term`, `gibbs_two_terms`,
  `gibbs_three_terms`); the limit of the overshoot is not computed here.
* Mathlib's theorems under the names of the lesson: Parseval on an interval (`parseval_interval`),
  Plancherel on `L²` (`plancherel_norm`, `plancherel_inner`, `fourier_L2_left_inv`,
  `fourier_L2_right_inv`, `fourier_L2_surjective`, `fourier_L2_schwartz`, `plancherel_euclidean`),
  inversion (`inversion`), the rules (`derivative_rule`, `multiplication_rule`,
  `convolution_rule`), the statement of the Reference Point (`plancherel_reference`), the change between
  the conventions (`fourier_angular`), the Gaussian (`gaussian_fixed`, `gaussian_fixed_angular`),
  Poisson's summation formula (`poisson_summation`) and the theta identity
  (`theta_functional_equation`, `theta_at_one`).
* The equations of physics on single waves: the heat equation (`heat_mode`), the heat kernel
  (`heatKernel_dt`, `heatKernel_dx`, `heatKernel_dxx`, `heatKernel_solves`, `heatKernel_integral`),
  the wave equation (`wave_mode`), Schrödinger's equation (`schrodinger_plane_wave`) and the
  numbers of the spreading packet.
* Uncertainty: the step from a quadratic polynomial (`uncertainty_from_quadratic`), the equation
  of the minimizer (`gaussian_minimizer`), and equality for the Gaussian by the variances of
  Mathlib's normal distribution (`gaussian_uncertainty_equality`).
* Lattices: `lattice_phase`, `bragg_sum`.
* Hurwitz's proof of the isoperimetric inequality, the step in coefficients:
  `hurwitz_mode_identity`, `hurwitz_mode_nonneg`, `hurwitz_isoperimetric`, `hurwitz_circle`.

Not proved here: the convergence of a Fourier series at a point (Dirichlet), the limit of the
Gibbs overshoot, the uncertainty inequality for a general function, the theorem of Hurwitz for a
curve (only its algebra).
-/
import Mathlib

open MeasureTheory Set Filter Topology
open scoped Real FourierTransform

namespace FourierAnalysis

/-! ## Waves are eigenfunctions -/

/-- The wave `e^{inx}` is an eigenfunction of the derivative, with the eigenvalue `in`. -/
theorem hasDerivAt_wave (n : ℤ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * n * x))
      (Complex.I * n * Complex.exp (Complex.I * n * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => Complex.I * n * (x : ℂ)) (Complex.I * n) x := by
    have := ((hasDerivAt_id' x).ofReal_comp).const_mul (Complex.I * (n : ℂ))
    simpa using this
  convert h1.cexp using 1
  ring

/-- The wave `e^{inx}` is an eigenfunction of the shift by `a`, with the eigenvalue `e^{ina}`. -/
theorem wave_shift (n : ℤ) (a x : ℝ) :
    Complex.exp (Complex.I * n * ((x + a : ℝ) : ℂ)) =
      Complex.exp (Complex.I * n * a) * Complex.exp (Complex.I * n * x) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-! ## The square wave and the sawtooth wave -/

/-- `∫₀^π sin(nx) dx = (1 - (-1)ⁿ)/n`. -/
theorem integral_sin_nat (n : ℕ) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..π, Real.sin (n * x) = (1 - (-1 : ℝ) ^ n) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h : ∀ x ∈ uIcc (0 : ℝ) π,
      HasDerivAt (fun x : ℝ => -Real.cos (n * x) / n) (Real.sin (n * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by
      simpa using (hasDerivAt_id' x).const_mul (n : ℝ)
    convert (h1.cos.neg).div_const (n : ℝ) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_zero, Real.cos_zero, Real.cos_nat_mul_pi]
  field_simp
  ring

/-- The sine coefficients of the square wave (`+1` on `(0, π)`, `-1` on `(-π, 0)`):
`bₙ = (2/π) ∫₀^π sin(nx) dx = 2 (1 - (-1)ⁿ)/(nπ)`. -/
theorem square_coeff (n : ℕ) (hn : n ≠ 0) :
    2 / π * ∫ x in (0 : ℝ)..π, Real.sin (n * x) = 2 * (1 - (-1 : ℝ) ^ n) / (n * π) := by
  rw [integral_sin_nat n hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- For an odd `n = 2k + 1` the coefficient of the square wave is `4/(nπ)`. -/
theorem square_coeff_odd (k : ℕ) :
    2 / π * ∫ x in (0 : ℝ)..π, Real.sin ((2 * k + 1 : ℕ) * x) = 4 / ((2 * k + 1 : ℕ) * π) := by
  rw [square_coeff _ (by omega)]
  have : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [this]
  norm_num

/-- For an even `n = 2k > 0` the coefficient of the square wave is zero. -/
theorem square_coeff_even (k : ℕ) (hk : k ≠ 0) :
    2 / π * ∫ x in (0 : ℝ)..π, Real.sin ((2 * k : ℕ) * x) = 0 := by
  rw [square_coeff _ (by omega)]
  have : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [this]
  norm_num

/-- `∫_{-π}^{π} x sin(nx) dx = 2π (-1)ⁿ⁺¹/n`. -/
theorem integral_mul_sin_nat (n : ℕ) (hn : n ≠ 0) :
    ∫ x in (-π)..π, x * Real.sin (n * x) = 2 * π * (-1 : ℝ) ^ (n + 1) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h : ∀ x ∈ uIcc (-π) π,
      HasDerivAt (fun x : ℝ => Real.sin (n * x) / (n : ℝ) ^ 2 - x * Real.cos (n * x) / n)
        (x * Real.sin (n * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by
      simpa using (hasDerivAt_id' x).const_mul (n : ℝ)
    convert (h1.sin.div_const ((n : ℝ) ^ 2)).sub
      (((hasDerivAt_id' x).mul h1.cos).div_const (n : ℝ)) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_neg, Real.sin_neg, Real.cos_neg, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  field_simp
  ring

/-- The sine coefficients of the sawtooth wave `f(x) = x` on `(-π, π)`:
`bₙ = (1/π) ∫ x sin(nx) dx = 2 (-1)ⁿ⁺¹/n`. -/
theorem sawtooth_coeff (n : ℕ) (hn : n ≠ 0) :
    1 / π * ∫ x in (-π)..π, x * Real.sin (n * x) = 2 * (-1 : ℝ) ^ (n + 1) / n := by
  rw [integral_mul_sin_nat n hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- The energy of the sawtooth wave: `(1/π) ∫_{-π}^{π} x² dx = 2π²/3`. -/
theorem sawtooth_energy : 1 / π * ∫ x in (-π)..π, x ^ 2 = 2 * π ^ 2 / 3 := by
  rw [integral_pow]
  have : (-π) ^ (2 + 1) = -π ^ 3 := by ring
  norm_num [this]
  field_simp
  ring

/-- The energy of the square wave: `(1/π) ∫_{-π}^{π} 1 dx = 2`. -/
theorem square_energy : 1 / π * ∫ _ in (-π)..π, (1 : ℝ) = 2 := by
  rw [intervalIntegral.integral_const]
  simp
  field_simp
  ring

/-- Parseval's equality for the sawtooth wave: `Σ bₙ² = 2π²/3`. Here the sum is taken from
Mathlib's `hasSum_zeta_two`. -/
theorem parseval_sawtooth :
    HasSum (fun n : ℕ => (2 * (-1 : ℝ) ^ (n + 1) / n) ^ 2) (2 * π ^ 2 / 3) := by
  have h := hasSum_zeta_two.mul_left 4
  convert h using 1
  · funext n
    have : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, mul_pow, this]
    ring
  · ring

/-- Parseval's equality for the sawtooth wave is Euler's sum: if the squares of the coefficients
add up to the energy, then `Σ 1/n² = π²/6`. No value of the zeta function is used. -/
theorem basel_of_parseval
    (h : HasSum (fun n : ℕ => (1 / π * ∫ x in (-π)..π, x * Real.sin (n * x)) ^ 2)
      (1 / π * ∫ x in (-π)..π, x ^ 2)) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := by
  rw [sawtooth_energy] at h
  have h4 := h.mul_left (1 / 4)
  convert h4 using 1
  · funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [sawtooth_coeff n hn.ne']
      have : ((-1 : ℝ) ^ (n + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [div_pow, mul_pow, this]
      ring
  · ring

/-- The sum over the odd numbers: `Σ 1/(2k+1)² = π²/8`. -/
theorem hasSum_odd_sq : HasSum (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℝ) ^ 2) (π ^ 2 / 8) := by
  let f : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ 2
  have hf : HasSum f (π ^ 2 / 6) := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => f (2 * k)) (π ^ 2 / 24) := by
    have h := hf.mul_left (1 / 4)
    convert h using 1
    · funext k
      simp only [f]
      push_cast
      ring
    · ring
  have hs : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf.summable.comp_injective (i := fun k : ℕ => 2 * k + 1) (fun a b hab => by simpa using hab)
  have ht := (he.even_add_odd hs.hasSum).unique hf
  have hval : ∑' k : ℕ, f (2 * k + 1) = π ^ 2 / 8 := by linarith
  have := hs.hasSum
  rw [hval] at this
  exact this

/-- Parseval's equality for the square wave: `Σ (4/((2k+1)π))² = 2`. -/
theorem parseval_square :
    HasSum (fun k : ℕ => (4 / (((2 * k + 1 : ℕ) : ℝ) * π)) ^ 2) 2 := by
  have h := hasSum_odd_sq.mul_left (16 / π ^ 2)
  convert h using 1
  · funext k
    rw [div_pow, mul_pow]
    ring
  · field_simp
    ring

/-! ## Euler's sum from Parseval's equality, with Mathlib's Parseval -/

/-- The interval `(-π, π)` is not empty. -/
theorem neg_pi_lt_pi : -π < π := by linarith [Real.pi_pos]

/-- The mean of the sawtooth wave is zero. -/
theorem sawtooth_complex_coeff_zero :
    AddCircle.fourierCoeffOn neg_pi_lt_pi (fun x : ℝ => (x : ℂ)) 0 = 0 := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  have : ∫ x in (-π)..π, ((x : ℝ) : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal]
    simp
  simp [this]

/-- A constant has no coefficient at `n ≠ 0`. -/
theorem const_complex_coeff (n : ℤ) (hn : n ≠ 0) :
    AddCircle.fourierCoeffOn neg_pi_lt_pi (fun _ : ℝ => (1 : ℂ)) n = 0 := by
  have h0 : AddCircle.fourierCoeffOn neg_pi_lt_pi (fun _ : ℝ => (0 : ℂ)) n = 0 := by
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp
  rw [AddCircle.fourierCoeffOn_of_hasDerivAt neg_pi_lt_pi (f' := fun _ => 0) hn
    (fun x _ => hasDerivAt_const x 1) intervalIntegrable_const, h0]
  simp

/-- The complex coefficients of the sawtooth wave have the norm `1/|n|`. -/
theorem sawtooth_complex_coeff_norm (n : ℤ) (hn : n ≠ 0) :
    ‖AddCircle.fourierCoeffOn neg_pi_lt_pi (fun x : ℝ => (x : ℂ)) n‖ = 1 / |(n : ℝ)| := by
  have hd : ∀ x ∈ uIcc (-π) π, HasDerivAt (fun x : ℝ => (x : ℂ)) ((fun _ : ℝ => (1 : ℂ)) x) x := by
    intro x _
    simpa using (hasDerivAt_id' x).ofReal_comp
  rw [AddCircle.fourierCoeffOn_of_hasDerivAt neg_pi_lt_pi hn hd intervalIntegrable_const,
    const_complex_coeff n hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [one_div, mul_zero, sub_zero, norm_mul, norm_inv, AddCircle.fourier_coe_apply,
    sub_neg_eq_add]
  have e1 : (2 * (π : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * ((-π : ℝ) : ℂ) / ((π + π : ℝ) : ℂ)) =
      ((π * n : ℝ) : ℂ) * Complex.I := by
    have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    ring
  have e3 : ‖(π : ℂ) - ((-π : ℝ) : ℂ)‖ = 2 * π := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [Real.pi_pos])]
    ring
  rw [e1, Complex.norm_exp_ofReal_mul_I, e3]
  simp [abs_of_pos Real.pi_pos]
  field_simp

/-- **Euler's sum from Parseval's equality.** Mathlib's Parseval (`AddCircle.hasSum_sq_fourierCoeffOn`)
for `f(x) = x` on `(-π, π)`: the coefficients have the norms `1/|n|`, the mean of `x²` is `π²/3`,
and the two halves of the sum over the integers give `Σ 1/n² = π²/6`. Mathlib's own value of
`ζ(2)` is not used. -/
theorem zeta_two_from_parseval :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := by
  have hc : Continuous (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal
  have hP := (AddCircle.hasSum_sq_fourierCoeffOn neg_pi_lt_pi <|
    (MeasureTheory.memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
      (hc.norm.pow 2).integrableOn_Ioc).nat_add_neg
  have hE : ∫ x in (-π)..π, ‖((x : ℝ) : ℂ)‖ ^ 2 = 2 * π ^ 3 / 3 := by
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [integral_pow]
    ring
  rw [hE, sawtooth_complex_coeff_zero] at hP
  have h2 := hP.mul_left (1 / 2)
  convert h2 using 1
  · funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sawtooth_complex_coeff_zero]
    · have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [sawtooth_complex_coeff_norm _ hn', sawtooth_complex_coeff_norm _ (neg_ne_zero.mpr hn')]
      push_cast
      rw [abs_neg, div_pow, sq_abs]
      ring
  · simp
    field_simp
    ring
/-! ## Gibbs: the partial sums overshoot -/

/-- One term of the square wave, `(4/π) sin x`, reaches `4/π > 1.27` at `x = π/2`. -/
theorem gibbs_one_term : 4 / π * Real.sin (π / 2) = 4 / π ∧ (1.27 : ℝ) < 4 / π := by
  refine ⟨by simp, ?_⟩
  rw [lt_div_iff₀ Real.pi_pos]
  have := Real.pi_lt_d6
  linarith

/-- Two terms at `x = π/4`: the value is `8√2/(3π) > 1.2`. -/
theorem gibbs_two_terms :
    4 / π * (Real.sin (π / 4) + Real.sin (3 * (π / 4)) / 3) = 8 * √2 / (3 * π) ∧
      (1.2 : ℝ) < 8 * √2 / (3 * π) := by
  have h3 : Real.sin (3 * (π / 4)) = √2 / 2 := by
    have : 3 * (π / 4) = π - π / 4 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
  refine ⟨?_, ?_⟩
  · rw [h3, Real.sin_pi_div_four]
    field_simp
    ring
  · rw [lt_div_iff₀ (by positivity)]
    have h2 : (1.41421 : ℝ) < √2 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have := Real.pi_lt_d6
    linarith

/-- Three terms at `x = π/6`: the value is `56/(15π) > 1.18`. -/
theorem gibbs_three_terms :
    4 / π * (Real.sin (π / 6) + Real.sin (3 * (π / 6)) / 3 + Real.sin (5 * (π / 6)) / 5) =
        56 / (15 * π) ∧ (1.18 : ℝ) < 56 / (15 * π) := by
  have h3 : Real.sin (3 * (π / 6)) = 1 := by
    have : 3 * (π / 6) = π / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  have h5 : Real.sin (5 * (π / 6)) = 1 / 2 := by
    have : 5 * (π / 6) = π - π / 6 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_six]
  refine ⟨?_, ?_⟩
  · rw [h3, h5, Real.sin_pi_div_six]
    field_simp
    ring
  · rw [lt_div_iff₀ (by positivity)]
    have := Real.pi_lt_d2
    linarith

/-! ## Mathlib's theorems under the names of the lesson -/

/-- **Parseval's equality** on an interval (Mathlib's `hasSum_sq_fourierCoeffOn`): the squares of
the Fourier coefficients of a square-integrable function add up to the mean of `|f|²`. -/
theorem parseval_interval {a b : ℝ} {f : ℝ → ℂ} (hab : a < b)
    (hL2 : MemLp f 2 (volume.restrict (Ioc a b))) :
    HasSum (fun n : ℤ => ‖AddCircle.fourierCoeffOn hab f n‖ ^ 2) ((b - a)⁻¹ • ∫ x in a..b, ‖f x‖ ^ 2) :=
  AddCircle.hasSum_sq_fourierCoeffOn hab hL2

/-- **Plancherel's theorem** (Mathlib's `MeasureTheory.Lp.norm_fourier_eq`): the Fourier transform
keeps the norm of `L²(ℝ)`. -/
theorem plancherel_norm (f : Lp ℂ 2 (volume : Measure ℝ)) : ‖𝓕 f‖ = ‖f‖ :=
  Lp.norm_fourier_eq f

/-- The Fourier transform keeps the inner product of `L²(ℝ)`. -/
theorem plancherel_inner (f g : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (𝓕 f) (𝓕 g) = inner ℂ f g :=
  Lp.inner_fourier_eq f g

/-- On `L²(ℝ)` the inverse transform undoes the transform. -/
theorem fourier_L2_left_inv (f : Lp ℂ 2 (volume : Measure ℝ)) : 𝓕⁻ (𝓕 f) = f :=
  FourierTransform.fourierInv_fourier_eq f

/-- On `L²(ℝ)` the transform undoes the inverse transform. -/
theorem fourier_L2_right_inv (f : Lp ℂ 2 (volume : Measure ℝ)) : 𝓕 (𝓕⁻ f) = f :=
  FourierTransform.fourier_fourierInv_eq f

/-- The Fourier transform of `L²(ℝ)` is onto: together with `plancherel_norm` it is unitary. -/
theorem fourier_L2_surjective (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), 𝓕 f = g :=
  ⟨𝓕⁻ g, fourier_L2_right_inv g⟩

/-- On a Schwartz function the transform of `L²` is the integral. -/
theorem fourier_L2_schwartz (f : SchwartzMap ℝ ℂ) : 𝓕 (f.toLp 2) = (𝓕 f).toLp 2 :=
  SchwartzMap.toLp_fourier_eq f

/-- Plancherel's theorem in every dimension: on `L²(ℝᵈ)` the transform keeps the inner product
and is onto. -/
theorem plancherel_euclidean (d : ℕ) :
    (∀ f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        inner ℂ (𝓕 f) (𝓕 g) = inner ℂ f g) ∧
      ∀ g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))), 𝓕 f = g :=
  ⟨fun f g => Lp.inner_fourier_eq f g, fun g => ⟨𝓕⁻ g, FourierTransform.fourier_fourierInv_eq g⟩⟩

/-- **Fourier inversion** (Mathlib's `Continuous.fourierInv_fourier_eq`). -/
theorem inversion {f : ℝ → ℂ} (h : Continuous f) (hf : Integrable f) (h'f : Integrable (𝓕 f)) :
    𝓕⁻ (𝓕 f) = f :=
  h.fourierInv_fourier_eq hf h'f

/-- **The derivative becomes a multiplication** (Mathlib's `Real.fourier_deriv`):
`𝓕[f'](ξ) = 2πiξ · 𝓕[f](ξ)`. -/
theorem derivative_rule {f : ℝ → ℂ} (hf : Integrable f) (h'f : Differentiable ℝ f)
    (hf' : Integrable (deriv f)) :
    𝓕 (deriv f) = fun ξ : ℝ => (2 * π * Complex.I * ξ) • 𝓕 f ξ :=
  Real.fourier_deriv hf h'f hf'

/-- The statement of the Reference Point of the lesson, on the line: the Fourier transform of
`L²(ℝ)` keeps the inner product and is onto, and on an integrable differentiable function with
an integrable derivative it turns the derivative into the multiplication by `2πiξ`. -/
theorem plancherel_reference :
    (∀ f g : Lp ℂ 2 (volume : Measure ℝ), inner ℂ (𝓕 f) (𝓕 g) = inner ℂ f g) ∧
      (∀ g : Lp ℂ 2 (volume : Measure ℝ), ∃ f : Lp ℂ 2 (volume : Measure ℝ), 𝓕 f = g) ∧
      ∀ f : ℝ → ℂ, Integrable f → Differentiable ℝ f → Integrable (deriv f) →
        𝓕 (deriv f) = fun ξ : ℝ => (2 * π * Complex.I * ξ) • 𝓕 f ξ :=
  ⟨plancherel_inner, fourier_L2_surjective, fun _ hf h'f hf' => derivative_rule hf h'f hf'⟩

/-- **A multiplication becomes a derivative** (Mathlib's `Real.deriv_fourier`):
`(𝓕 f)' = 𝓕[-2πix f]`. -/
theorem multiplication_rule {f : ℝ → ℂ} (hf : Integrable f)
    (hf' : Integrable (fun x : ℝ => x • f x)) :
    deriv (𝓕 f) = 𝓕 (fun x : ℝ => (-2 * π * Complex.I * x) • f x) :=
  Real.deriv_fourier hf hf'

open scoped Convolution in
/-- **A convolution becomes a product** (Mathlib's `Real.fourier_mul_convolution_eq`). -/
theorem convolution_rule {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) ξ = 𝓕 f ξ * 𝓕 g ξ :=
  Real.fourier_mul_convolution_eq hf hg ξ

/-- The change between two conventions: Mathlib's transform at the frequency `k/(2π)` is the
integral against `e^{-ikx}`. -/
theorem fourier_angular (f : ℝ → ℂ) (k : ℝ) :
    𝓕 f (k / (2 * π)) = ∫ x : ℝ, Complex.exp (-(Complex.I * k * x)) * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  rw [smul_eq_mul]
  congr 2
  push_cast
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

/-- The Gaussian `e^{-πx²}` is its own Fourier transform (Mathlib's `fourier_gaussian_pi`). -/
theorem gaussian_fixed :
    (𝓕 fun x : ℝ => Complex.exp (-π * (x : ℂ) ^ 2)) =
      fun t : ℝ => Complex.exp (-π * (t : ℂ) ^ 2) := by
  have h := fourier_gaussian_pi (b := 1) (by simp)
  simpa using h

/-- In the convention of the angular frequency the fixed Gaussian is `e^{-x²/2}`:
`∫ e^{ikx} e^{-x²/2} dx = √(2π) e^{-k²/2}` (Mathlib's `fourierIntegral_gaussian`). -/
theorem gaussian_fixed_angular (k : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * k * x) * Complex.exp (-(1 / 2 : ℂ) * (x : ℂ) ^ 2) =
      (2 * π : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-(k : ℂ) ^ 2 / 2) := by
  have h := fourierIntegral_gaussian (b := 1 / 2) (by norm_num) (k : ℂ)
  convert h using 2
  · congr 1
    ring
  · congr 1
    ring

/-- **Poisson's summation formula** for a Schwartz function (Mathlib's
`SchwartzMap.tsum_eq_tsum_fourier` at `x = 0`): `Σ f(n) = Σ 𝓕f(n)`. -/
theorem poisson_summation (f : SchwartzMap ℝ ℂ) :
    ∑' n : ℤ, f n = ∑' n : ℤ, 𝓕 f n := by
  have h := SchwartzMap.tsum_eq_tsum_fourier f 0
  simpa using h

/-- The theta identity (Mathlib's `Real.tsum_exp_neg_mul_int_sq`): Poisson's formula for the
Gaussian, `Σ e^{-πan²} = a^{-1/2} Σ e^{-πn²/a}`. -/
theorem theta_functional_equation {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, Real.exp (-π * a * (n : ℝ) ^ 2)) =
      1 / a ^ (1 / 2 : ℝ) * ∑' n : ℤ, Real.exp (-π / a * (n : ℝ) ^ 2) :=
  Real.tsum_exp_neg_mul_int_sq ha

/-- For `a = 2` and `a = 1/2` the identity reads `θ(2) = θ(1/2)/√2`. -/
theorem theta_at_two :
    (∑' n : ℤ, Real.exp (-π * 2 * (n : ℝ) ^ 2)) =
      1 / √2 * ∑' n : ℤ, Real.exp (-π / 2 * (n : ℝ) ^ 2) := by
  rw [theta_functional_equation (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]

/-! ## The equations of physics on single waves -/

/-- A mode of the heat equation: `u = e^{-k²t} cos(kx)` has `∂u/∂t = ∂²u/∂x²`. The three
derivatives are stated one by one. -/
theorem heat_mode (k x t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-k ^ 2 * t) * Real.cos (k * x))
        (-k ^ 2 * (Real.exp (-k ^ 2 * t) * Real.cos (k * x))) t ∧
      HasDerivAt (fun x : ℝ => Real.exp (-k ^ 2 * t) * Real.cos (k * x))
        (-k * (Real.exp (-k ^ 2 * t) * Real.sin (k * x))) x ∧
      HasDerivAt (fun x : ℝ => -k * (Real.exp (-k ^ 2 * t) * Real.sin (k * x)))
        (-k ^ 2 * (Real.exp (-k ^ 2 * t) * Real.cos (k * x))) x := by
  have hx : HasDerivAt (fun x : ℝ => k * x) k x := by
    simpa using (hasDerivAt_id' x).const_mul k
  have ht : HasDerivAt (fun t : ℝ => -k ^ 2 * t) (-k ^ 2) t := by
    simpa using (hasDerivAt_id' t).const_mul (-k ^ 2)
  refine ⟨?_, ?_, ?_⟩
  · convert ht.exp.mul_const (Real.cos (k * x)) using 1
    ring
  · convert hx.cos.const_mul (Real.exp (-k ^ 2 * t)) using 1
    ring
  · convert (hx.sin.const_mul (Real.exp (-k ^ 2 * t))).const_mul (-k) using 1
    ring

/-- The heat kernel `K(x, t) = e^{-x²/(4t)}/√(4πt)`. -/
noncomputable def heatKernel (x t : ℝ) : ℝ := Real.exp (-x ^ 2 / (4 * t)) / √(4 * π * t)

/-- The derivative of the heat kernel in time. -/
theorem heatKernel_dt (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => heatKernel x t)
      (heatKernel x t * (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) t := by
  have hpos : 0 < 4 * π * t := by positivity
  have hs0 : √(4 * π * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hs : √(4 * π * t) ^ 2 = 4 * π * t := Real.sq_sqrt hpos.le
  have h1 : HasDerivAt (fun t : ℝ => -x ^ 2 / (4 * t)) (x ^ 2 / (4 * t ^ 2)) t := by
    convert (hasDerivAt_inv ht.ne').const_mul (-x ^ 2 / 4) using 1
    · funext s
      ring
    · field_simp
  have h2 : HasDerivAt (fun t : ℝ => √(4 * π * t)) (4 * π / (2 * √(4 * π * t))) t := by
    have h := ((hasDerivAt_id' t).const_mul (4 * π)).sqrt hpos.ne'
    simpa using h
  have h := h1.exp.div h2 hs0
  unfold heatKernel
  convert h using 1
  have e : 1 / (2 * t) = 2 * π / √(4 * π * t) ^ 2 := by
    rw [hs]
    field_simp
    norm_num
  rw [e]
  field_simp
  ring

/-- The first derivative of the heat kernel in space. -/
theorem heatKernel_dx (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => heatKernel x t) (-x / (2 * t) * heatKernel x t) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (4 * t)) (-x / (2 * t)) x := by
    convert ((hasDerivAt_pow 2 x).neg).div_const (4 * t) using 1
    field_simp
    ring
  unfold heatKernel
  convert h1.exp.div_const (√(4 * π * t)) using 1
  ring

/-- The second derivative of the heat kernel in space. -/
theorem heatKernel_dxx (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => -x / (2 * t) * heatKernel x t)
      (heatKernel x t * (x ^ 2 / (4 * t ^ 2) - 1 / (2 * t))) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x / (2 * t)) (-1 / (2 * t)) x := by
    simpa using ((hasDerivAt_id' x).neg).div_const (2 * t)
  convert h1.mul (heatKernel_dx x ht) using 1
  field_simp
  ring

/-- **The heat kernel solves the heat equation**: `∂K/∂t = ∂²K/∂x²` for `t > 0`. -/
theorem heatKernel_solves (x : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (fun t : ℝ => heatKernel x t) t =
      deriv (fun x : ℝ => deriv (fun x : ℝ => heatKernel x t) x) x := by
  have h1 : deriv (fun x : ℝ => heatKernel x t) = fun x : ℝ => -x / (2 * t) * heatKernel x t :=
    funext fun x => (heatKernel_dx x ht).deriv
  rw [h1, (heatKernel_dt x ht).deriv, (heatKernel_dxx x ht).deriv]

/-- The heat kernel keeps the total amount of heat: `∫ K(x, t) dx = 1`. -/
theorem heatKernel_integral {t : ℝ} (ht : 0 < t) : ∫ x : ℝ, heatKernel x t = 1 := by
  have hpos : 0 < 4 * π * t := by positivity
  have h := integral_gaussian (1 / (4 * t))
  have e : (fun x : ℝ => heatKernel x t) =
      fun x : ℝ => Real.exp (-(1 / (4 * t)) * x ^ 2) / √(4 * π * t) := by
    funext x
    unfold heatKernel
    congr 2
    field_simp
  rw [e, integral_div, h]
  have : π / (1 / (4 * t)) = 4 * π * t := by field_simp
  rw [this, div_self (Real.sqrt_pos.mpr hpos).ne']

/-- A mode of the wave equation: `u = cos(kx - ωt)` with `ω = ck` has `∂²u/∂t² = c² ∂²u/∂x²`.
The second derivatives are `-ω²u` and `-k²u`. -/
theorem wave_mode (k ω x t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (k * x - ω * t)) (ω * Real.sin (k * x - ω * t)) t ∧
      HasDerivAt (fun t : ℝ => ω * Real.sin (k * x - ω * t))
        (-ω ^ 2 * Real.cos (k * x - ω * t)) t ∧
      HasDerivAt (fun x : ℝ => Real.cos (k * x - ω * t)) (-k * Real.sin (k * x - ω * t)) x ∧
      HasDerivAt (fun x : ℝ => -k * Real.sin (k * x - ω * t))
        (-k ^ 2 * Real.cos (k * x - ω * t)) x := by
  have hx : HasDerivAt (fun x : ℝ => k * x - ω * t) k x := by
    simpa using ((hasDerivAt_id' x).const_mul k).sub_const (ω * t)
  have ht : HasDerivAt (fun t : ℝ => k * x - ω * t) (-ω) t := by
    simpa using ((hasDerivAt_id' t).const_mul ω).const_sub (k * x)
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert ht.cos using 1
    ring
  · convert ht.sin.const_mul ω using 1
    ring
  · convert hx.cos using 1
    ring
  · convert hx.sin.const_mul (-k) using 1
    ring

/-- With `ω = ck` the two second derivatives of `wave_mode` satisfy the wave equation. -/
theorem wave_dispersion (c k u : ℝ) : -(c * k) ^ 2 * u = c ^ 2 * (-k ^ 2 * u) := by ring

/-- A plane wave `u = e^{i(kx - ωt)}`: `∂u/∂t = -iω u` and `∂²u/∂x² = -k² u`. -/
theorem plane_wave_derivs (k ω x t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k * x - ω * t)))
        (-Complex.I * ω * Complex.exp (Complex.I * (k * x - ω * t))) t ∧
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (k * x - ω * t)))
        (Complex.I * k * Complex.exp (Complex.I * (k * x - ω * t))) x ∧
      HasDerivAt (fun x : ℝ => Complex.I * k * Complex.exp (Complex.I * (k * x - ω * t)))
        (-(k : ℂ) ^ 2 * Complex.exp (Complex.I * (k * x - ω * t))) x := by
  have hx : HasDerivAt (fun x : ℝ => Complex.I * ((k : ℂ) * x - ω * t)) (Complex.I * k) x := by
    have := ((((hasDerivAt_id' x).ofReal_comp).const_mul (k : ℂ)).sub_const
      ((ω : ℂ) * t)).const_mul Complex.I
    simpa using this
  have ht : HasDerivAt (fun t : ℝ => Complex.I * ((k : ℂ) * x - ω * t)) (-Complex.I * ω) t := by
    have := ((((hasDerivAt_id' t).ofReal_comp).const_mul (ω : ℂ)).const_sub
      ((k : ℂ) * x)).const_mul Complex.I
    simpa using this
  refine ⟨?_, ?_, ?_⟩
  · convert ht.cexp using 1
    ring
  · convert hx.cexp using 1
    ring
  · convert hx.cexp.const_mul (Complex.I * (k : ℂ)) using 1
    have := Complex.I_sq
    linear_combination (-(k : ℂ) ^ 2 * Complex.exp (Complex.I * (k * x - ω * t))) * this

/-- The free Schrödinger equation `i ∂u/∂t = -½ ∂²u/∂x²` holds for the plane wave of
`plane_wave_derivs` exactly when the two sides below agree; with `ω = k²/2` they do. -/
theorem schrodinger_plane_wave (k : ℝ) (u : ℂ) :
    Complex.I * (-Complex.I * ((k ^ 2 / 2 : ℝ) : ℂ) * u) = -(1 / 2 : ℂ) * (-(k : ℂ) ^ 2 * u) := by
  have := Complex.I_sq
  push_cast
  linear_combination (-(k : ℂ) ^ 2 / 2 * u) * this

/-- The width of a free Gaussian packet, `σ(t)² = σ₀² (1 + (t/τ)²)` with `τ = 2mσ₀²/ħ`: at
`t = τ` the width has grown by the factor `√2`. -/
theorem packet_width_at_tau (σ₀ τ : ℝ) (hτ : τ ≠ 0) :
    σ₀ ^ 2 * (1 + (τ / τ) ^ 2) = 2 * σ₀ ^ 2 := by
  rw [div_self hτ]
  ring

/-- The numbers of the worked example: an electron (`m = 9.109·10⁻³¹`) in a packet of the width
`σ₀ = 10⁻¹⁰` (all in SI units, `ħ = 1.0546·10⁻³⁴`) has `τ = 2mσ₀²/ħ` between `1.727·10⁻¹⁶` and
`1.728·10⁻¹⁶`; here the three numbers are scaled by powers of ten. -/
theorem electron_spreading_time :
    (1.727 : ℝ) < 2 * 9.109 * 1 / 1.0546 / 10 ∧ (2 * 9.109 * 1 / 1.0546 / 10 : ℝ) < 1.728 := by
  constructor <;> norm_num

/-! ## Uncertainty -/

/-- The step of the uncertainty relation: with `A = ∫ x² f²`, `C = ∫ f'²` and `∫ f² = 1`, the
integral of `(s x f + f')²` is `A s² - s + C`; if it is never negative, then `A C ≥ 1/4`. -/
theorem uncertainty_from_quadratic (A C : ℝ) (h : ∀ s : ℝ, 0 ≤ A * s ^ 2 - s + C) :
    1 / 4 ≤ A * C := by
  have hd : discrim A (-1) C ≤ 0 := by
    apply discrim_le_zero
    intro s
    have := h s
    nlinarith
  unfold discrim at hd
  nlinarith

/-- The minimizer: `f = e^{-ax²/2}` satisfies `f' = -a x f`, so `a x f + f'` vanishes and the
quadratic polynomial of `uncertainty_from_quadratic` has a double root. -/
theorem gaussian_minimizer (a x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-a * x ^ 2 / 2))
      (-a * x * Real.exp (-a * x ^ 2 / 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ => -a * x ^ 2 / 2) (-a * x) x := by
    convert (((hasDerivAt_pow 2 x).const_mul (-a)).div_const 2) using 1
    ring
  convert h1.exp using 1
  ring

/-- The density `|f|²` of the packet `f = e^{-ax²/2}`, normalized, is the normal density of the
variance `1/(2a)`. -/
theorem packet_density {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ProbabilityTheory.gaussianPDFReal 0 (Real.toNNReal (1 / (2 * a))) x =
      √(a / π) * Real.exp (-a * x ^ 2) := by
  have hv : (0 : ℝ) ≤ 1 / (2 * a) := by positivity
  simp only [ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal _ hv, sub_zero]
  congr 1
  · rw [← Real.sqrt_inv]
    congr 1
    field_simp
  · congr 1
    field_simp

/-- **Equality in the uncertainty relation for the Gaussian**: the density of the position has
the variance `1/(2a)`, the density of the wave number has the variance `a/2` (the transform of
`e^{-ax²/2}` is a multiple of `e^{-k²/(2a)}`), and the product is `1/4`. The variances are those of
Mathlib's normal distribution. -/
theorem gaussian_uncertainty_equality {a : ℝ} (ha : 0 < a) :
    ProbabilityTheory.variance id
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (1 / (2 * a)))) *
      ProbabilityTheory.variance id
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (a / 2))) = 1 / 4 := by
  have h1 : (0 : ℝ) ≤ 1 / (2 * a) := by positivity
  have h2 : (0 : ℝ) ≤ a / 2 := by positivity
  rw [ProbabilityTheory.variance_id_gaussianReal, ProbabilityTheory.variance_id_gaussianReal,
    Real.coe_toNNReal _ h1, Real.coe_toNNReal _ h2]
  field_simp
  norm_num

/-! ## Lattices -/

/-- A wave whose wave number lies in the reciprocal lattice `(2π/a) ℤ` has the value `1` at
every point of the lattice `a ℤ`. -/
theorem lattice_phase (a : ℝ) (ha : a ≠ 0) (m n : ℤ) :
    Complex.exp (Complex.I * (2 * π * m / a) * (n * a)) = 1 := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have : Complex.I * (2 * π * m / a) * (n * a) = ((m * n : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast
    field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

/-- Bragg's condition: at a wave number of the reciprocal lattice the waves scattered by `N`
atoms add up to `N`. -/
theorem bragg_sum (a : ℝ) (ha : a ≠ 0) (m : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.range N, Complex.exp (Complex.I * (2 * π * m / a) * ((n : ℤ) * a)) = N := by
  have h : ∀ n ∈ Finset.range N,
      Complex.exp (Complex.I * (2 * π * m / a) * ((n : ℤ) * a)) = 1 :=
    fun n _ => lattice_phase a ha m n
  rw [Finset.sum_congr rfl h]
  simp

/-! ## Hurwitz's proof of the isoperimetric inequality, in coefficients -/

/-- One mode. With `x = Σ (aₙ cos ns + bₙ sin ns)` and `y = Σ (cₙ cos ns + dₙ sin ns)`, the mode
`n` gives `n²(a² + b² + c² + d²)` to the length and `2n(ad - bc)` to twice the area; their
difference is a sum of squares. -/
theorem hurwitz_mode_identity (n a b c d : ℝ) :
    n ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) - 2 * n * (a * d - b * c) =
      (n * a - d) ^ 2 + (n * b + c) ^ 2 + (n ^ 2 - 1) * (c ^ 2 + d ^ 2) := by
  ring

/-- For `n ≥ 1` the difference of one mode is not negative. -/
theorem hurwitz_mode_nonneg (n a b c d : ℝ) (hn : 1 ≤ n) :
    2 * n * (a * d - b * c) ≤ n ^ 2 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
  have h := hurwitz_mode_identity n a b c d
  have h1 : 0 ≤ (n ^ 2 - 1) * (c ^ 2 + d ^ 2) := by
    apply mul_nonneg
    · nlinarith
    · positivity
  nlinarith [sq_nonneg (n * a - d), sq_nonneg (n * b + c)]

/-- **The isoperimetric inequality for a trigonometric curve.** For a closed curve with finitely
many modes, parametrized so that `∫₀^{2π} (x'² + y'²) ds = π Σ n²(aₙ² + bₙ² + cₙ² + dₙ²)`, the
area `π Σ n(aₙdₙ - bₙcₙ)` is at most half of that integral. -/
theorem hurwitz_isoperimetric (N : ℕ) (a b c d : ℕ → ℝ) :
    π * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * (a n * d n - b n * c n) ≤
      π * (∑ n ∈ Finset.range N,
        ((n : ℝ) + 1) ^ 2 * (a n ^ 2 + b n ^ 2 + c n ^ 2 + d n ^ 2)) / 2 := by
  have h : ∑ n ∈ Finset.range N, 2 * (((n : ℝ) + 1) * (a n * d n - b n * c n)) ≤
      ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * (a n ^ 2 + b n ^ 2 + c n ^ 2 + d n ^ 2) := by
    apply Finset.sum_le_sum
    intro n _
    have := hurwitz_mode_nonneg ((n : ℝ) + 1) (a n) (b n) (c n) (d n)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  rw [← Finset.mul_sum] at h
  nlinarith [Real.pi_pos]

/-- Equality: the circle `x = r cos s`, `y = r sin s` has only the mode `n = 1`, with `a = d = r`
and `b = c = 0`, and its difference vanishes. -/
theorem hurwitz_circle (r : ℝ) :
    (1 : ℝ) ^ 2 * (r ^ 2 + 0 ^ 2 + 0 ^ 2 + r ^ 2) - 2 * 1 * (r * r - 0 * 0) = 0 := by
  ring

/-- With the length `L = 2π` (speed one, so the integral of `x'² + y'²` is `2π`) the inequality of
`hurwitz_isoperimetric` reads `A ≤ π`, that is `4πA ≤ L²`. -/
theorem isoperimetric_normalized (A : ℝ) (h : A ≤ 2 * π / 2) : 4 * π * A ≤ (2 * π) ^ 2 := by
  nlinarith [Real.pi_pos]

end FourierAnalysis
