/-
Spectrum, bound states and scattering (lesson `qm_spectrum_scattering`; Gustafson & Sigal, book
chapters 6–9). Every statement names the section of the lesson it checks.

* **§1 Spectrum and dynamics.** The resolvent of `diag(1, 3)` (`resolvent_diag`,
  `resolvent_diag_singular`) and of an eigenvector (`resolvent_eigen`); the scalar Riesz projection
  (`riesz_inside`, `riesz_outside`); time averages (`time_average`, `time_average_tendsto`) and the
  doubling trick (`tensor_doubling`); envelopes and cutoffs (`envelope_plane_wave`, `weyl_scale`,
  `cutoff_commutator`); Bloch waves (`empty_lattice`, `bloch_twisted`, `bloch_band`,
  `bloch_translation`); angular momentum from commutators (`angular_ladder`, `lsq_comm`,
  `casimir_ladder`, `shift_eigen`, `lsq_ge_l3sq`, `bottom_rung`, `spin_one_comm`,
  `azimuthal_periodic`).
* **§2 Special cases.** The well (`well_even_matching`, `well_always_binds`), the box and the torus
  (`box_mode`, `torus_mode`), hydrogen (`hydrogen_ground`, `hydrogen_2s`, `hydrogen_2p`,
  `hydrogen_degeneracy`), the oscillator (`number_raise`, `number_lower`, `number_spectrum_nat`,
  `gaussian_ground`, `hermite_one`, `hermite_two`), Landau levels (`landau_shift`, `lll_gaussian`),
  fluxes (`torus_flux_level`, `gauge_periodic_iff`, `ab_curl_zero`, `ab_flux`), theta functions
  (`theta_term`, `abrikosov_theta`), shells (`shell_bracket`, `thomas_fermi_power`).
* **§3 Variational principle.** `ritz_spectral`, `ritz_eigen_lower`, `ritz_finite`,
  `coercive_lower_bound`, `courant_fischer_diag`; the trial function (`trial_expectation`,
  `trial_energy_min`); decay (`agmon_conjugation`, `free_decay`); counting (`virial_coulomb`,
  `hardy_extremal`, `birman_schwinger_matrix`, `birman_schwinger_count`).
* **§4 Scattering.** `cook_derivative`, `cook_integral`, `cook_integrable`, `short_range_iff`,
  `bootstrap`; the step and the well (`step_matching`, `step_flux`, `well_amplitude`,
  `well_transmission`, `well_resonance`).

What Lean does not follow here: Mathlib has no unbounded self-adjoint operators with their spectral
theorem, no essential spectrum, no Weyl sequences, no Bloch–Floquet direct integrals, no wave
operators. The statements on operators are therefore checked for matrices, for linear maps on an
inner product space (with a formal adjoint), in a Banach algebra, or as identities of explicit
functions.
-/
import Mathlib
import SpaceLean.DiscreteFourier

namespace QMSpectrum

section Spectrum
open Complex Matrix

/-! ## The resolvent -/

/-- §1.B, sanity check. For `A = diag(1, 3)` and `z ≠ 1, 3` the matrix
`diag(1/(1-z), 1/(3-z))` is the inverse of `A - z`. -/
theorem resolvent_diag (z : ℂ) (h1 : z ≠ 1) (h3 : z ≠ 3) :
    (!![1, 0; 0, 3] - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * !![(1 - z)⁻¹, 0; 0, (3 - z)⁻¹] = 1 := by
  have e1 : (1 - z) ≠ 0 := sub_ne_zero.mpr h1.symm
  have e3 : (3 - z) ≠ 0 := sub_ne_zero.mpr h3.symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, e1, e3]

/-- §1.B, sanity check. `A - z` is singular exactly at `z = 1` and `z = 3`: the spectrum of
`diag(1, 3)` is the set of singularities of the resolvent. -/
theorem resolvent_diag_singular (z : ℂ) :
    (!![1, 0; 0, 3] - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ↔ z = 1 ∨ z = 3 := by
  have h : (!![1, 0; 0, 3] - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = (1 - z) * (3 - z) := by
    rw [Matrix.det_fin_two]; simp
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm, @eq_comm _ 3]

/-- §1.C, proof idea. On an eigenvector, `A v = λ v`, the resolvent acts as the number
`(z - λ)⁻¹` (for every complex matrix). -/
theorem resolvent_eigen {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (v : n → ℂ)
    (lam z : ℂ) (hv : A *ᵥ v = lam • v) (hz : z ≠ lam) :
    (z • (1 : Matrix n n ℂ) - A) *ᵥ ((z - lam)⁻¹ • v) = v := by
  rw [Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv, ← sub_smul,
    smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hz), one_smul]

/-- §1.C. The scalar Riesz projection: `(1/2πi) ∮ dz/(z - λ) = 1` when `λ` lies inside the
circle. Mathlib's `circleIntegral.integral_sub_inv_of_mem_ball`. -/
theorem riesz_inside (c lam : ℂ) (R : ℝ) (h : lam ∈ Metric.ball c R) :
    (2 * Real.pi * I)⁻¹ * (∮ z in C(c, R), (z - lam)⁻¹) = 1 := by
  rw [circleIntegral.integral_sub_inv_of_mem_ball h]
  have : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  exact inv_mul_cancel₀ this

/-- §1.C. `(1/2πi) ∮ dz/(z - λ) = 0` when `λ` lies outside the closed disc (Cauchy's theorem,
Mathlib's `Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable`). Together with
`riesz_inside`: on an eigenvector the Riesz projection is the indicator `χ_Ω(λ)`. -/
theorem riesz_outside (c lam : ℂ) (R : ℝ) (hR : 0 ≤ R) (h : lam ∉ Metric.closedBall c R) :
    (2 * Real.pi * I)⁻¹ * (∮ z in C(c, R), (z - lam)⁻¹) = 0 := by
  have hne : ∀ z ∈ Metric.closedBall c R, z - lam ≠ 0 := fun z hz h0 =>
    h (by rw [← sub_eq_zero.mp h0]; exact hz)
  have hd : ∀ z ∈ Metric.closedBall c R, DifferentiableAt ℂ (fun z => (z - lam)⁻¹) z := fun z hz =>
    ((differentiableAt_id.sub_const lam).inv (hne z hz))
  rw [Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR Set.countable_empty
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Metric.ball_subset_closedBall hz.1)), mul_zero]

/-! ## Time averages -/

/-- §1.E, tool 3. The time average of an oscillation:
`(1/T) ∫₀ᵀ e^{-itμ} dt = (e^{-iTμ} - 1)/(-iTμ)` for `μ ≠ 0`. -/
theorem time_average (μ T : ℝ) (hμ : μ ≠ 0) (hT : T ≠ 0) :
    (1 / T : ℂ) * ∫ t in (0 : ℝ)..T, cexp (-(I * μ) * t)
      = (cexp (-(I * μ) * T) - 1) / (-(I * μ * T)) := by
  have hc : -(I * (μ : ℂ)) ≠ 0 := by simp [hμ]
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT
  rw [integral_exp_mul_complex hc]
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp

/-- §1.E, tool 3. The average is at most `2/(|μ| |T|)` in modulus. -/
theorem time_average_bound (μ T : ℝ) :
    ‖(cexp (-(I * μ) * T) - 1) / (-(I * μ * T))‖ ≤ 2 / (|μ| * |T|) := by
  have h1 : ‖cexp (-(I * μ) * T)‖ = 1 := by
    have : -(I * (μ : ℂ)) * T = ((-(μ * T) : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, norm_exp_ofReal_mul_I]
  have h2 : ‖-(I * (μ : ℂ) * T)‖ = |μ| * |T| := by
    simp
  rw [norm_div, h2]
  gcongr
  calc ‖cexp (-(I * μ) * T) - 1‖ ≤ ‖cexp (-(I * μ) * T)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [h1]; norm_num

/-- §1.E, tool 3. Time averaging kills oscillations: the average tends to `0` as `T → ∞`,
for every frequency `μ ≠ 0`. -/
theorem time_average_tendsto (μ : ℝ) (hμ : μ ≠ 0) :
    Filter.Tendsto (fun T : ℝ => (cexp (-(I * μ) * T) - 1) / (-(I * μ * T))) Filter.atTop
      (nhds 0) := by
  apply squeeze_zero_norm (time_average_bound μ)
  apply Filter.Tendsto.div_atTop tendsto_const_nhds
  exact Filter.Tendsto.const_mul_atTop (abs_pos.mpr hμ) Filter.tendsto_abs_atTop_atTop

/-- §1.E, tool 2, in finite dimension. `|⟨f, φ⟩|² = ⟨f ⊗ f̄, φ ⊗ φ̄⟩`: a quadratic quantity is
linear in the doubled vector `φ_i φ̄_j`. -/
theorem tensor_doubling {n : Type*} [Fintype n] (f φ : n → ℂ) :
    ((normSq (star f ⬝ᵥ φ) : ℝ) : ℂ)
      = ∑ i, ∑ j, star (f i * star (f j)) * (φ i * star (φ j)) := by
  rw [← Complex.mul_conj, dotProduct, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.star_apply, RCLike.star_def, map_mul, Complex.conj_conj]
  ring

/-- §1.E, proof idea for bound states. The phase `e^{-iλt}` of an eigenfunction does not change
the modulus. -/
theorem phase_modulus (lam t : ℝ) (c : ℂ) : ‖cexp (-(I * lam * t)) * c‖ = ‖c‖ := by
  have : -(I * (lam : ℂ) * t) = ((-(lam * t) : ℝ) : ℂ) * I := by push_cast; ring
  rw [norm_mul, this, norm_exp_ofReal_mul_I, one_mul]

/-! ## Plane waves -/

/-- The derivative of `e^{cy}` for a complex `c` and a real `y`. -/
theorem hasDerivAt_cexp_lin (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (c * y)) (c * cexp (c * x)) x :=
  ((((hasDerivAt_id' (x : ℂ)).const_mul c).cexp).comp_ofReal).congr_deriv (by ring)

/-- §1.F, example. For `ψ = g e^{ikx}`: `-ψ'' - k² ψ = -(g'' + 2ik g') e^{ikx}`; only
derivatives of the envelope `g` survive. -/
theorem envelope_plane_wave (g g' g'' : ℝ → ℂ) (hg : ∀ y, HasDerivAt g (g' y) y)
    (hg' : ∀ y, HasDerivAt g' (g'' y) y) (k x : ℝ) :
    HasDerivAt (fun y : ℝ => g y * cexp (I * k * y)) ((g' x + I * k * g x) * cexp (I * k * x)) x ∧
    HasDerivAt (fun y : ℝ => (g' y + I * k * g y) * cexp (I * k * y))
      ((g'' x + 2 * I * k * g' x - k ^ 2 * g x) * cexp (I * k * x)) x ∧
    -((g'' x + 2 * I * k * g' x - k ^ 2 * g x) * cexp (I * k * x))
      - k ^ 2 * (g x * cexp (I * k * x))
      = -((g'' x + 2 * I * k * g' x) * cexp (I * k * x)) := by
  refine ⟨?_, ?_, by ring⟩
  · exact ((hg x).mul (hasDerivAt_cexp_lin (I * k) x)).congr_deriv (by ring)
  · exact (((hg' x).add ((hg x).const_mul (I * k))).mul
      (hasDerivAt_cexp_lin (I * k) x)).congr_deriv
      (by simp only [Pi.add_apply]
          linear_combination ((k : ℂ) ^ 2 * g x * cexp (I * k * x)) * I_sq)

/-- §1.G, tiny example. `e^{i(k+2πn)x}` solves `-ψ'' = (k+2πn)² ψ` and satisfies the twisted
boundary condition `ψ(x+1) = e^{ik} ψ(x)`. -/
theorem empty_lattice (k : ℝ) (n : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (I * (k + 2 * Real.pi * n) * y))
      (I * (k + 2 * Real.pi * n) * cexp (I * (k + 2 * Real.pi * n) * x)) x ∧
    HasDerivAt (fun y : ℝ => I * (k + 2 * Real.pi * n) * cexp (I * (k + 2 * Real.pi * n) * y))
      (-((k + 2 * Real.pi * n) ^ 2 * cexp (I * (k + 2 * Real.pi * n) * x))) x ∧
    cexp (I * (k + 2 * Real.pi * n) * (x + 1 : ℝ))
      = cexp (I * k) * cexp (I * (k + 2 * Real.pi * n) * x) := by
  have hI : I * ((k : ℂ) + 2 * Real.pi * n) * (I * (k + 2 * Real.pi * n)
        * cexp (I * (k + 2 * Real.pi * n) * x))
      = -((k + 2 * Real.pi * n) ^ 2 * cexp (I * (k + 2 * Real.pi * n) * x)) := by
    linear_combination
      (((k : ℂ) + 2 * Real.pi * n) ^ 2 * cexp (I * (k + 2 * Real.pi * n) * x)) * I_sq
  refine ⟨hasDerivAt_cexp_lin _ x, ?_, ?_⟩
  · exact ((hasDerivAt_cexp_lin (I * (k + 2 * Real.pi * n)) x).const_mul _).congr_deriv hI
  · have : I * ((k : ℂ) + 2 * Real.pi * n) * (x + 1 : ℝ)
        = I * k + I * (k + 2 * Real.pi * n) * x + n * (2 * Real.pi * I) := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- §2.F. On the plane wave `e^{2πinx/L}`: `(-iħ d/dx - eA)ψ = (2πħn/L - eA)ψ`. -/
theorem plane_wave_momentum (n : ℤ) (L ħ e A x : ℝ) :
    HasDerivAt (fun y : ℝ => cexp (2 * Real.pi * I * n / L * y))
      (2 * Real.pi * I * n / L * cexp (2 * Real.pi * I * n / L * x)) x ∧
    -(I * ħ) * (2 * Real.pi * I * n / L * cexp (2 * Real.pi * I * n / L * x))
        - e * A * cexp (2 * Real.pi * I * n / L * x)
      = (2 * Real.pi * ħ * n / L - e * A) * cexp (2 * Real.pi * I * n / L * x) := by
  refine ⟨hasDerivAt_cexp_lin _ x, ?_⟩
  linear_combination
    (-(ħ * (2 * Real.pi * n / L) * cexp (2 * Real.pi * I * n / L * x)) : ℂ) * I_sq

/-- §2.F. `(2πħn/L - eA)²/2m = (2πħ/L)²(n - Φ/Φ₀)²/2m` with `Φ = AL`, `Φ₀ = 2πħ/e`. -/
theorem torus_flux_level (n L ħ e A m : ℝ) (hL : L ≠ 0) (hħ : ħ ≠ 0) :
    1 / (2 * m) * (2 * Real.pi * ħ * n / L - e * A) ^ 2
      = 1 / (2 * m) * (2 * Real.pi * ħ / L) ^ 2 * (n - A * L / (2 * Real.pi * ħ / e)) ^ 2 := by
  have := Real.pi_ne_zero
  field_simp

/-- §2.F. Adding one flux quantum relabels the levels: `n + 1 - (Φ + Φ₀)/Φ₀ = n - Φ/Φ₀`. -/
theorem torus_flux_periodic (n L ħ e A : ℝ) (hL : L ≠ 0) (hħ : ħ ≠ 0) (he : e ≠ 0) :
    (n + 1 - (A + 2 * Real.pi * ħ / e / L) * L / (2 * Real.pi * ħ / e)) ^ 2
      = (n - A * L / (2 * Real.pi * ħ / e)) ^ 2 := by
  have := Real.pi_ne_zero
  congr 1
  field_simp [he]
  ring

/-- §2.F. The gauge factor `e^{ieAx/ħ}` is `L`-periodic exactly when the flux `AL` is an integer
multiple of `Φ₀ = 2πħ/e`. -/
theorem gauge_periodic_iff (e A L ħ : ℝ) (hħ : ħ ≠ 0) (he : e ≠ 0) :
    (∀ x : ℝ, cexp (I * e * A * (x + L : ℝ) / ħ) = cexp (I * e * A * x / ħ)) ↔
      ∃ n : ℤ, A * L = n * (2 * Real.pi * ħ / e) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he
  constructor
  · intro h
    have h0 := h 0
    rw [exp_eq_exp_iff_exists_int] at h0
    obtain ⟨n, hn⟩ := h0
    refine ⟨n, ?_⟩
    have t1 : I * e * A * L / ħ = n * (2 * Real.pi * I) := by simpa using hn
    have t2 : I * e * A * L = n * (2 * Real.pi * I) * ħ := by rw [← t1]; field_simp
    have h1 : ((A * L : ℝ) : ℂ) * I = ((n * (2 * Real.pi * ħ / e) : ℝ) : ℂ) * I := by
      have t3 : (e : ℂ) * A * L = n * (2 * Real.pi) * ħ :=
        mul_left_cancel₀ I_ne_zero (by linear_combination t2)
      push_cast
      field_simp
      linear_combination t3
    exact_mod_cast mul_right_cancel₀ I_ne_zero h1
  · rintro ⟨n, hn⟩ x
    rw [exp_eq_exp_iff_exists_int]
    refine ⟨n, ?_⟩
    have hn' : (A : ℂ) * L = n * (2 * Real.pi * ħ / e) := by exact_mod_cast hn
    have hn'' : (A : ℂ) * L * e = n * (2 * Real.pi * ħ) := by rw [hn']; field_simp
    push_cast
    rw [div_add' _ _ _ hħ', div_left_inj₀ hħ']
    linear_combination I * hn''

/-! ## Theta functions -/

/-- §2.G. Term by term, the second condition on `Θ = ∑ c_k e^{2πikz}` is the recursion
`c_{k+n} = e^{iπnτ} e^{2πikτ} c_k`. -/
theorem theta_term (n k : ℤ) (z τ c c' : ℂ)
    (h : c' = cexp (I * Real.pi * n * τ) * cexp (2 * Real.pi * I * k * τ) * c) :
    c * cexp (2 * Real.pi * I * k * (z + τ))
      = cexp (-(2 * Real.pi * I * n * z)) * cexp (-(I * Real.pi * n * τ))
        * (c' * cexp (2 * Real.pi * I * (k + n) * z)) := by
  rw [h]
  have : cexp (-(2 * Real.pi * I * n * z)) * cexp (-(I * Real.pi * n * τ))
        * (cexp (I * Real.pi * n * τ) * cexp (2 * Real.pi * I * k * τ) * c
          * cexp (2 * Real.pi * I * (k + n) * z))
      = c * cexp (-(2 * Real.pi * I * n * z) + -(I * Real.pi * n * τ) + I * Real.pi * n * τ
          + 2 * Real.pi * I * k * τ + 2 * Real.pi * I * (k + n) * z) := by
    simp only [Complex.exp_add]; ring
  rw [this]
  congr 2
  ring

/-- §2.G, the case `n = 1`. Mathlib's `jacobiTheta₂` satisfies both conditions
(`jacobiTheta₂_add_left`, `jacobiTheta₂_add_left'`). -/
theorem abrikosov_theta (z τ : ℂ) :
    jacobiTheta₂ (z + 1) τ = jacobiTheta₂ z τ ∧
    jacobiTheta₂ (z + τ) τ
      = cexp (-(2 * Real.pi * I * (1 : ℤ) * z)) * cexp (-(I * Real.pi * (1 : ℤ) * τ))
        * jacobiTheta₂ z τ := by
  refine ⟨jacobiTheta₂_add_left z τ, ?_⟩
  rw [jacobiTheta₂_add_left', ← Complex.exp_add]
  congr 2
  push_cast; ring

/-! ## Landau levels in functions -/

/-- §2.E, method 2. `ψ₀ = e^{-be|z|²/4ħ}` satisfies `αψ₀ = 0` for `α = ħ(∂₁ + i∂₂) + (be/2)z`. -/
theorem lll_gaussian (b e ħ x y : ℝ) (hħ : ħ ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.exp (-(b * e / (4 * ħ) * (s ^ 2 + y ^ 2))))
      (-(b * e / (2 * ħ) * x) * Real.exp (-(b * e / (4 * ħ) * (x ^ 2 + y ^ 2)))) x ∧
    HasDerivAt (fun t : ℝ => Real.exp (-(b * e / (4 * ħ) * (x ^ 2 + t ^ 2))))
      (-(b * e / (2 * ħ) * y) * Real.exp (-(b * e / (4 * ħ) * (x ^ 2 + y ^ 2)))) y ∧
    (ħ : ℂ) * ((-(b * e / (2 * ħ) * x) * Real.exp (-(b * e / (4 * ħ) * (x ^ 2 + y ^ 2))) : ℝ)
        + I * (-(b * e / (2 * ħ) * y) * Real.exp (-(b * e / (4 * ħ) * (x ^ 2 + y ^ 2))) : ℝ))
      + b * e / 2 * (x + I * y) * (Real.exp (-(b * e / (4 * ħ) * (x ^ 2 + y ^ 2))) : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have hd := ((((((hasDerivAt_pow 2 x).add_const (y ^ 2)).const_mul (b * e / (4 * ħ))).neg).exp))
    exact hd.congr_deriv (by simp; ring)
  · have hd := ((((((hasDerivAt_pow 2 y).const_add (x ^ 2)).const_mul (b * e / (4 * ħ))).neg).exp))
    exact hd.congr_deriv (by simp; ring)
  · have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
    push_cast
    field_simp
    ring

/-- §2.E, method 2. `z^{k+1}` is holomorphic: `(∂₁ + i∂₂) z^{k+1} = 0`. -/
theorem lll_monomial (k : ℕ) (x y : ℝ) :
    HasDerivAt (fun s : ℝ => ((s : ℂ) + I * y) ^ (k + 1)) ((k + 1) * ((x : ℂ) + I * y) ^ k) x ∧
    HasDerivAt (fun t : ℝ => ((x : ℂ) + I * t) ^ (k + 1)) ((k + 1) * ((x : ℂ) + I * y) ^ k * I) y ∧
    ((k + 1) * ((x : ℂ) + I * y) ^ k) + I * ((k + 1) * ((x : ℂ) + I * y) ^ k * I) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (((((hasDerivAt_id' (x : ℂ)).add_const (I * y)).pow (k + 1))).comp_ofReal).congr_deriv
      (by simp)
  · have hd :=
      (((((hasDerivAt_id' (y : ℂ)).const_mul I).const_add (x : ℂ)).pow (k + 1))).comp_ofReal
    exact hd.congr_deriv (by simp)
  · linear_combination ((k + 1) * ((x : ℂ) + I * y) ^ k) * I_sq

/-- §2.E, method 3. `(k₁ + ebx₂)²/2m = (mω_b²/2)(x₂ + k₁/eb)²`. -/
theorem landau_gauge_square (m e b k₁ x₂ : ℝ) (hm : m ≠ 0) (he : e ≠ 0) (hb : b ≠ 0) :
    1 / (2 * m) * (k₁ + e * b * x₂) ^ 2 = m * (e * b / m) ^ 2 / 2 * (x₂ + k₁ / (e * b)) ^ 2 := by
  field_simp [hb]
  ring

/-- §2.E. `eb/(2πħ) = 1/(2πℓ²) = b/Φ₀`: one state per flux quantum. -/
theorem landau_density (e b ħ : ℝ) (he : 0 < e) (hb : 0 < b) (hħ : 0 < ħ) :
    e * b / (2 * Real.pi * ħ) = 1 / (2 * Real.pi * √(ħ / (e * b)) ^ 2) ∧
    e * b / (2 * Real.pi * ħ) = b / (2 * Real.pi * ħ / e) := by
  have := Real.pi_pos
  rw [Real.sq_sqrt (div_pos hħ (mul_pos he hb)).le]
  constructor <;> field_simp

/-- §2.G. In the units `ħ = e = 1`, `m = 1/2` the Landau levels are `(2k+1)b`, and
`(2k+1)b = κ²` iff `b = κ²/(2k+1)`. -/
theorem gl_levels (b κ : ℝ) (k : ℕ) :
    (1 : ℝ) * (1 * b / (1 / 2)) * (k + 1 / 2) = (2 * k + 1) * b ∧
    ((2 * k + 1) * b = κ ^ 2 ↔ b = κ ^ 2 / (2 * k + 1)) := by
  have hk : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  refine ⟨by ring, ?_⟩
  rw [eq_div_iff hk, mul_comm]

/-! ## One-dimensional scattering -/

/-- §4.F. Continuity of `ψ` and `ψ'` at the step gives `B/A = (k₀-k₁)/(k₀+k₁)` and
`C/A = 2k₀/(k₀+k₁)`. -/
theorem step_matching (A B C k₀ k₁ : ℂ) (hA : A ≠ 0) (hk : k₀ + k₁ ≠ 0) (h1 : A + B = C)
    (h2 : I * k₀ * (A - B) = I * k₁ * C) :
    B / A = (k₀ - k₁) / (k₀ + k₁) ∧ C / A = 2 * k₀ / (k₀ + k₁) := by
  have h2' : k₀ * (A - B) = k₁ * C := mul_left_cancel₀ I_ne_zero (by linear_combination h2)
  constructor
  · rw [div_eq_div_iff hA hk]; linear_combination -h2' + k₁ * h1
  · rw [div_eq_div_iff hA hk]; linear_combination -h2' - k₀ * h1

/-- §4.F. `R + T = 1` for the step, with `T = (k₁/k₀)|C/A|²`. -/
theorem step_flux (k₀ k₁ : ℝ) (h0 : 0 < k₀) (h1 : 0 < k₁) :
    ((k₀ - k₁) / (k₀ + k₁)) ^ 2 + k₁ / k₀ * (2 * k₀ / (k₀ + k₁)) ^ 2 = 1 := by
  field_simp
  ring

/-- §4.F. `((√E - √(E-V₀))/(√E + √(E-V₀)))² = (2E - V₀ - 2√(E(E-V₀)))²/V₀²` for `E ≥ V₀ > 0`. -/
theorem step_reflection (E V₀ : ℝ) (hV : 0 < V₀) (hE : V₀ ≤ E) :
    ((√E - √(E - V₀)) / (√E + √(E - V₀))) ^ 2
      = 1 / V₀ ^ 2 * (2 * E - V₀ - 2 * √(E * (E - V₀))) ^ 2 := by
  have hE0 : 0 < E := lt_of_lt_of_le hV hE
  have ha : √E ^ 2 = E := Real.sq_sqrt hE0.le
  have hb : √(E - V₀) ^ 2 = E - V₀ := Real.sq_sqrt (by linarith)
  have hab : √(E * (E - V₀)) = √E * √(E - V₀) := Real.sqrt_mul hE0.le _
  have hpos : 0 < √E + √(E - V₀) := by
    have := Real.sqrt_pos.mpr hE0
    have := Real.sqrt_nonneg (E - V₀)
    linarith
  have key : (√E - √(E - V₀)) / (√E + √(E - V₀)) = (√E - √(E - V₀)) ^ 2 / V₀ := by
    rw [div_eq_div_iff hpos.ne' hV.ne']
    linear_combination (√E - √(E - V₀)) * (hb - ha)
  have h2 : 2 * E - V₀ - 2 * √(E * (E - V₀)) = (√E - √(E - V₀)) ^ 2 := by
    rw [hab]; linear_combination -ha - hb
  rw [key, h2]
  field_simp

/-- §4.F. At `E = V₀` the reflection coefficient is `1`. -/
theorem step_threshold (V₀ : ℝ) (hV : 0 < V₀) :
    1 / V₀ ^ 2 * (2 * V₀ - V₀ - 2 * √(V₀ * (V₀ - V₀))) ^ 2 = 1 := by
  simp
  field_simp
  ring

/-- §4.F, `0 < E < V₀`. Matching to `Ce^{-Kx}` gives `B(k₀ + iK) = A(k₀ - iK)`. -/
theorem step_evanescent (A B C : ℂ) (k₀ K : ℝ) (h1 : A + B = C)
    (h2 : I * k₀ * (A - B) = -(K * C)) : B * (k₀ + I * K) = A * (k₀ - I * K) := by
  linear_combination I * h2 + I * K * h1 - k₀ * (A - B) * I_sq

/-- §4.F. `|(k₀ - iK)/(k₀ + iK)| = 1`: total reflection. -/
theorem step_total_reflection (k₀ K : ℝ) (h : k₀ ≠ 0 ∨ K ≠ 0) :
    ‖((k₀ : ℂ) - I * K) / (k₀ + I * K)‖ = 1 := by
  have hc : (k₀ : ℂ) - I * K = (starRingEnd ℂ) (k₀ + I * K) := by simp; ring
  have hne : (k₀ : ℂ) + I * K ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp at hre him
    rcases h with h | h
    · exact h hre
    · exact h him
  rw [hc, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hne)]

/-- §4.F. The four matching conditions of the square well (with `u = e^{ik̄a}`, `u' = 1/u`)
give `t[(u+u')/2 - ((k̄²+k²)/(2k̄k))(u-u')/2] = 1`. -/
theorem well_amplitude (k kb r P Q t u u' : ℂ) (hk : k ≠ 0) (hkb : kb ≠ 0)
    (e1 : 1 + r = P + Q) (e2 : k * (1 - r) = kb * (P - Q))
    (e3 : P * u + Q * u' = t) (e4 : kb * (P * u - Q * u') = k * t) (e5 : u * u' = 1) :
    t * ((u + u') / 2 - (kb ^ 2 + k ^ 2) / (2 * kb * k) * ((u - u') / 2)) = 1 := by
  have hP : 2 * kb * P = (kb + k) * t * u' := by
    linear_combination u' * (kb * e3 + e4) - 2 * kb * P * e5
  have hQ : 2 * kb * Q = (kb - k) * t * u := by
    linear_combination u * (kb * e3 - e4) - 2 * kb * Q * e5
  have hmain : t * (u' * (k + kb) ^ 2 - u * (kb - k) ^ 2) = 4 * k * kb := by
    linear_combination -(k + kb) * hP - (k - kb) * hQ - 2 * kb * (k * e1 + e2)
  have : t * ((u + u') / 2 - (kb ^ 2 + k ^ 2) / (2 * kb * k) * ((u - u') / 2))
      = t * (u' * (k + kb) ^ 2 - u * (kb - k) ^ 2) / (4 * k * kb) := by
    field_simp; ring
  rw [this, hmain, div_self (by simp [hk, hkb])]

/-- §4.F. The same with `cos` and `sin`: `t = [cos(k̄a) - i((k̄²+k²)/(2k̄k)) sin(k̄a)]⁻¹`. -/
theorem well_amplitude_trig (k kb a : ℝ) (r P Q t : ℂ) (hk : k ≠ 0) (hkb : kb ≠ 0)
    (e1 : 1 + r = P + Q) (e2 : k * (1 - r) = kb * (P - Q))
    (e3 : P * cexp (kb * a * I) + Q * cexp (-(kb * a) * I) = t)
    (e4 : kb * (P * cexp (kb * a * I) - Q * cexp (-(kb * a) * I)) = k * t) :
    t * (Real.cos (kb * a) - I * ((kb ^ 2 + k ^ 2) / (2 * kb * k)) * Real.sin (kb * a)) = 1 := by
  have e5 : cexp (kb * a * I) * cexp (-(kb * a) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  have h := well_amplitude k kb r P Q t _ _ (by exact_mod_cast hk) (by exact_mod_cast hkb)
    e1 e2 e3 e4 e5
  rw [← h]
  push_cast
  rw [Complex.cos, Complex.sin]
  linear_combination -(t * ((kb ^ 2 + k ^ 2) / (2 * kb * k))
    * ((cexp (-(kb * a) * I) - cexp (kb * a * I)) / 2) : ℂ) * I_sq

/-- §4.F. `|C(E)|² = [1 + V₀² sin²θ/(4E(E+V₀))]⁻¹` when `k² = κE`, `k̄² = κ(E+V₀)`. -/
theorem well_transmission (E V₀ κ k kb θ : ℝ) (hE : 0 < E) (hV : 0 < V₀) (hκ : 0 < κ)
    (hk2 : k ^ 2 = κ * E) (hkb2 : kb ^ 2 = κ * (E + V₀)) :
    normSq ((Real.cos θ - I * ((kb ^ 2 + k ^ 2) / (2 * kb * k)) * Real.sin θ : ℂ)⁻¹)
      = (1 + V₀ ^ 2 * Real.sin θ ^ 2 / (4 * E * (E + V₀)))⁻¹ := by
  have h1 : (Real.cos θ - I * ((kb ^ 2 + k ^ 2) / (2 * kb * k)) * Real.sin θ : ℂ)
      = ((Real.cos θ : ℝ) : ℂ)
        + ((-((kb ^ 2 + k ^ 2) / (2 * kb * k) * Real.sin θ) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [map_inv₀, h1, Complex.normSq_add_mul_I]
  congr 1
  have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hkk : (kb ^ 2 + k ^ 2) ^ 2 - (2 * kb * k) ^ 2 = (κ * V₀) ^ 2 := by
    have : (kb ^ 2 + k ^ 2) ^ 2 - (2 * kb * k) ^ 2 = (kb ^ 2 - k ^ 2) ^ 2 := by ring
    rw [this, hk2, hkb2]; ring
  have hden : (2 * kb * k) ^ 2 = 4 * κ ^ 2 * (E * (E + V₀)) := by
    have : (2 * kb * k) ^ 2 = 4 * kb ^ 2 * k ^ 2 := by ring
    rw [this, hk2, hkb2]; ring
  have hg : ((kb ^ 2 + k ^ 2) / (2 * kb * k)) ^ 2 = 1 + V₀ ^ 2 / (4 * E * (E + V₀)) := by
    rw [div_pow, eq_add_of_sub_eq hkk, hden]
    field_simp
    ring
  rw [hc, neg_sq, mul_pow, hg]
  ring

/-- §4.F. `T = 1` exactly when `sin(k̄a) = 0`. -/
theorem well_resonance (E V₀ θ : ℝ) (hE : 0 < E) (hV : 0 < V₀) :
    (1 + V₀ ^ 2 * Real.sin θ ^ 2 / (4 * E * (E + V₀)))⁻¹ = 1 ↔ Real.sin θ = 0 := by
  have hp : 0 < 4 * E * (E + V₀) := by positivity
  rw [inv_eq_one]
  constructor
  · intro h
    have h' : V₀ ^ 2 * Real.sin θ ^ 2 / (4 * E * (E + V₀)) = 0 := by linarith
    rcases div_eq_zero_iff.mp h' with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 (by positivity)
      · exact pow_eq_zero_iff (two_ne_zero) |>.mp h1
    · exact absurd h0 hp.ne'
  · intro h; rw [h]; simp

/-- §4.F. `k̄a = nπ` gives `E = -V₀ + n²π²ħ²/(2ma²)`. -/
theorem resonance_energy (m ħ a E V₀ : ℝ) (n : ℕ) (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a)
    (hEV : 0 ≤ E + V₀) (h : √(2 * m * (E + V₀)) / ħ * a = n * Real.pi) :
    E = -V₀ + n ^ 2 * Real.pi ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) := by
  have h1 : √(2 * m * (E + V₀)) = n * Real.pi * ħ / a := by
    field_simp at h ⊢; linarith
  have h2 : 2 * m * (E + V₀) = (n * Real.pi * ħ / a) ^ 2 := by
    rw [← h1, Real.sq_sqrt (by positivity)]
  field_simp at h2 ⊢
  linarith

end Spectrum

section Bloch
open Complex Matrix

/-- §1.G, Bloch's theorem (the easy direction). A plane wave times a `t`-periodic function
satisfies `ψ(x+t) = e^{ikt} ψ(x)`. -/
theorem bloch_twisted (φ : ℝ → ℂ) (k t : ℝ) (hφ : ∀ x, φ (x + t) = φ x) (x : ℝ) :
    cexp (I * k * (x + t : ℝ)) * φ (x + t) = cexp (I * k * t) * (cexp (I * k * x) * φ x) := by
  rw [hφ, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- §1.G on the lattice `ℤ`. The Bloch wave `e^{ikn}` is an eigenvector of the second
difference `2u_n - u_{n+1} - u_{n-1}` with the eigenvalue `2 - 2cos k = 4 sin²(k/2)`, and these
values lie in the band `[0, 4]`. Uses `DiscreteFourier.ring_eigenvalue`. -/
theorem bloch_band (k : ℝ) (n : ℤ) :
    2 * cexp (I * k * n) - cexp (I * k * (n + 1 : ℤ)) - cexp (I * k * (n - 1 : ℤ))
      = ((2 - 2 * Real.cos k : ℝ) : ℂ) * cexp (I * k * n) ∧
    2 - 2 * Real.cos k = 4 * Real.sin (k / 2) ^ 2 ∧
    0 ≤ 2 - 2 * Real.cos k ∧ 2 - 2 * Real.cos k ≤ 4 := by
  refine ⟨?_, DiscreteFourier.ring_eigenvalue k, by linarith [Real.cos_le_one k],
    by linarith [Real.neg_one_le_cos k]⟩
  have h := DiscreteFourier.ring_eigenvalue_exp (k : ℂ)
  have e1 : cexp (I * k * (n + 1 : ℤ)) = cexp (I * k * n) * cexp (k * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : cexp (I * k * (n - 1 : ℤ)) = cexp (I * k * n) * cexp (-k * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e1, e2]
  push_cast
  linear_combination cexp (I * k * n) * h

/-- §1.G. A matrix `H` that commutes with a translation `T` maps each eigenspace of `T` to
itself: `H` and `T` are diagonalized together. -/
theorem bloch_translation {n : Type*} [Fintype n] (H T : Matrix n n ℂ) (hc : H * T = T * H)
    (v : n → ℂ) (c : ℂ) (hv : T *ᵥ v = c • v) : T *ᵥ (H *ᵥ v) = c • (H *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

end Bloch

section Algebra
open Complex Matrix

/-! ## Ladder operators -/

section Ladder
variable {A : Type*} [Ring A]

/-- §2.D, step 3. In any ring, `[a, a*] = 1` gives `N a* = a*(N + 1)` for `N = a* a`. -/
theorem number_raise (a ad : A) (h : a * ad - ad * a = 1) :
    (ad * a) * ad = ad * (ad * a + 1) := by
  have h' : a * ad = ad * a + 1 := by rw [← h]; abel
  rw [mul_assoc, h']

/-- §2.D, step 4. In any ring, `[a, a*] = 1` gives `N a = a(N - 1)`. -/
theorem number_lower (a ad : A) (h : a * ad - ad * a = 1) :
    (ad * a) * a = a * (ad * a - 1) := by
  have h' : a * ad = ad * a + 1 := by rw [← h]; abel
  rw [mul_sub, mul_one, ← mul_assoc a, h']; noncomm_ring

end Ladder

section Shift
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- §1.H, step 2, and §2.D. If `[N, X] = cX` and `Nψ = νψ`, then `N(Xψ) = (ν + c) Xψ`:
`X` shifts the eigenvalue by `c`. -/
theorem shift_eigen (N X : V →ₗ[K] V) (c ν : K) (ψ : V)
    (h : ∀ φ, N (X φ) - X (N φ) = c • X φ) (hψ : N ψ = ν • ψ) :
    N (X ψ) = (ν + c) • X ψ := by
  have := h ψ
  rw [hψ, map_smul] at this
  rw [add_smul, ← this]; abel

/-- §2.D, step 3. `a*` climbs one rung: `Nψ = νψ` gives `N a*ψ = (ν + 1) a*ψ`. -/
theorem raise_eigen (a ad : V →ₗ[K] V) (ν : K) (ψ : V)
    (h : ∀ φ, a (ad φ) - ad (a φ) = φ) (hψ : ad (a ψ) = ν • ψ) :
    ad (a (ad ψ)) = (ν + 1) • ad ψ := by
  have e : a (ad ψ) = ψ + ad (a ψ) := eq_add_of_sub_eq (h ψ)
  rw [e, map_add, hψ, map_smul, add_smul, one_smul, add_comm]

/-- §2.D, step 4. `a` descends one rung: `Nψ = νψ` gives `N aψ = (ν - 1) aψ`. -/
theorem lower_eigen (a ad : V →ₗ[K] V) (ν : K) (ψ : V)
    (h : ∀ φ, a (ad φ) - ad (a φ) = φ) (hψ : ad (a ψ) = ν • ψ) :
    ad (a (a ψ)) = (ν - 1) • a ψ := by
  have := eq_add_of_sub_eq (h (a ψ))
  have e : ad (a (a ψ)) = a (ad (a ψ)) - a ψ := by rw [this]; abel
  rw [e, hψ, map_smul, sub_smul, one_smul]

/-- §2.D. If `H = w(N + 1/2)` and `Nψ = νψ`, then `Hψ = w(ν + 1/2)ψ`. -/
theorem oscillator_level (a ad H : V →ₗ[K] V) (w ν : K) (ψ : V)
    (hH : ∀ φ, H φ = w • (ad (a φ) + (2⁻¹ : K) • φ)) (hψ : ad (a ψ) = ν • ψ) :
    H ψ = (w * (ν + 2⁻¹)) • ψ := by
  rw [hH, hψ, ← add_smul, smul_smul]

/-- §2.E, method 1. With `H_A = (α*α + eħb)/2m`, a vector with `αψ = 0` has the energy
`ħω_b/2`, `ω_b = eb/m`. -/
theorem landau_ground (α αs H : V →ₗ[K] V) (m e ħ b : K) (ψ : V) (hm : m ≠ 0)
    [NeZero (2 : K)]
    (hH : ∀ φ, H φ = (2 * m)⁻¹ • (αs (α φ) + (e * ħ * b) • φ)) (hψ : α ψ = 0) :
    H ψ = (ħ * (e * b / m) * 2⁻¹) • ψ := by
  rw [hH, hψ, map_zero, zero_add, smul_smul]
  congr 1
  have : (2 : K) ≠ 0 := NeZero.ne 2
  field_simp

/-- §2.E, method 1. With `[α, α*] = 2eħb` and `H_A = (α*α + eħb)/2m`, the operator `α*`
raises the energy by `ħω_b`, `ω_b = eb/m`. -/
theorem landau_shift (α αs H : V →ₗ[K] V) (m e ħ b E : K) (ψ : V) (hm : m ≠ 0)
    [NeZero (2 : K)]
    (hc : ∀ φ, α (αs φ) - αs (α φ) = (2 * e * ħ * b) • φ)
    (hH : ∀ φ, H φ = (2 * m)⁻¹ • (αs (α φ) + (e * ħ * b) • φ)) (hψ : H ψ = E • ψ) :
    H (αs ψ) = (E + ħ * (e * b / m)) • αs ψ := by
  have e1 : α (αs ψ) = (2 * e * ħ * b) • ψ + αs (α ψ) := eq_add_of_sub_eq (hc ψ)
  have h2 := hH ψ
  rw [hψ] at h2
  have h2' : αs (E • ψ) = αs ((2 * m)⁻¹ • (αs (α ψ) + (e * ħ * b) • ψ)) := by rw [h2]
  rw [hH, e1, map_add, map_smul, add_smul, ← map_smul αs E, h2']
  simp only [map_smul, map_add, smul_add, smul_smul]
  have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
  match_scalars <;> field_simp
  ring

end Shift

section Inner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- §2.D, step 1. If `a*` is the formal adjoint of `a`, then `⟨ψ, a*aψ⟩ = ‖aψ‖²`. -/
theorem number_expect (a ad : E →ₗ[ℂ] E) (hadj : ∀ x y, ⟪ad x, y⟫ = ⟪x, a y⟫) (ψ : E) :
    ⟪ψ, ad (a ψ)⟫ = (‖a ψ‖ ^ 2 : ℝ) := by
  rw [← inner_conj_symm, hadj, inner_conj_symm, inner_self_eq_norm_sq_to_K]; simp

/-- §2.D, step 1. Every eigenvalue of `N = a*a` is non-negative. -/
theorem number_nonneg (a ad : E →ₗ[ℂ] E) (hadj : ∀ x y, ⟪ad x, y⟫ = ⟪x, a y⟫) (ψ : E) (ν : ℝ)
    (hψ : ψ ≠ 0) (hν : ad (a ψ) = (ν : ℂ) • ψ) : 0 ≤ ν := by
  have h := number_expect a ad hadj ψ
  rw [hν, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  have h' : ν * ‖ψ‖ ^ 2 = ‖a ψ‖ ^ 2 := by
    have := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using this
  have hp : 0 < ‖ψ‖ ^ 2 := by positivity
  by_contra hneg
  push Not at hneg
  nlinarith [sq_nonneg ‖a ψ‖]

/-- §2.D, step 3. `‖a*ψ‖² = ‖aψ‖² + ‖ψ‖²`; on an eigenvector `Nψ = nψ` this is `(n+1)‖ψ‖²`,
the source of the factor `1/√n!`. -/
theorem raise_norm (a ad : E →ₗ[ℂ] E) (hadj : ∀ x y, ⟪ad x, y⟫ = ⟪x, a y⟫)
    (h : ∀ φ, a (ad φ) - ad (a φ) = φ) (ψ : E) :
    ‖ad ψ‖ ^ 2 = ‖a ψ‖ ^ 2 + ‖ψ‖ ^ 2 := by
  have e : a (ad ψ) = ψ + ad (a ψ) := eq_add_of_sub_eq (h ψ)
  have h1 : ⟪ad ψ, ad ψ⟫ = ⟪ψ, ad (a ψ)⟫ + ⟪ψ, ψ⟫ := by rw [hadj, e, inner_add_right, add_comm]
  rw [number_expect a ad hadj, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have := congrArg Complex.re h1
  simpa [← Complex.ofReal_pow] using this

/-- §2.D, step 4 ("nothing else"). On any complex inner product space, if `a*` is the formal
adjoint of `a` and `[a, a*] = 1`, every eigenvalue of `N = a*a` is a natural number. -/
theorem number_spectrum_nat (a ad : E →ₗ[ℂ] E) (hadj : ∀ x y, ⟪ad x, y⟫ = ⟪x, a y⟫)
    (h : ∀ φ, a (ad φ) - ad (a φ) = φ) (ψ : E) (ν : ℝ)
    (hψ : ψ ≠ 0) (hν : ad (a ψ) = (ν : ℂ) • ψ) : ∃ n : ℕ, ν = n := by
  -- the vectors `a^k ψ` are eigenvectors with eigenvalue `ν - k`
  have key : ∀ k : ℕ, ad (a (a^[k] ψ)) = ((ν - k : ℝ) : ℂ) • a^[k] ψ := by
    intro k
    induction k with
    | zero => simpa using hν
    | succ k ih =>
      have := lower_eigen a ad _ _ h ih
      rw [Function.iterate_succ_apply', this]
      push_cast; ring_nf
  -- some power of `a` kills `ψ`
  have hex : ∃ k : ℕ, a^[k] ψ = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨k, hk⟩ := exists_nat_gt ν
    have := number_nonneg a ad hadj _ _ (hne k) (key k)
    linarith
  classical
  let k := Nat.find hex
  have hk : a^[k] ψ = 0 := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hk
    exact hψ (by simpa using hk)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hjne : a^[j] ψ ≠ 0 := Nat.find_min hex (by omega)
  have hz : a (a^[j] ψ) = 0 := by
    have hk' : a^[j + 1] ψ = 0 := by rw [← Nat.succ_eq_add_one, ← hj]; exact hk
    rwa [Function.iterate_succ_apply'] at hk'
  have hkey := key j
  rw [hz, map_zero] at hkey
  have : ((ν - j : ℝ) : ℂ) = 0 := by
    rcases smul_eq_zero.mp hkey.symm with h0 | h0
    · exact h0
    · exact absurd h0 hjne
  refine ⟨j, ?_⟩
  have : ν - j = 0 := by exact_mod_cast this
  linarith

/-- §1.H, step 3. For symmetric `L₁`, `L₂` on an inner product space, a joint eigenvector of
`L²` (value `λ`) and `L₃` (value `μ`) has `μ² ≤ λ`. -/
theorem lsq_ge_l3sq (L1 L2 L3 : E →ₗ[ℂ] E) (h1 : L1.IsSymmetric) (h2 : L2.IsSymmetric)
    (φ : E) (lam μ : ℝ) (hφ : φ ≠ 0)
    (hlam : L1 (L1 φ) + L2 (L2 φ) + L3 (L3 φ) = (lam : ℂ) • φ) (hμ : L3 φ = (μ : ℂ) • φ) :
    μ ^ 2 ≤ lam := by
  have e : ⟪φ, L1 (L1 φ) + L2 (L2 φ) + L3 (L3 φ)⟫ = ⟪φ, (lam : ℂ) • φ⟫ := by rw [hlam]
  rw [inner_add_right, inner_add_right, ← h1, ← h2, hμ, map_smul, hμ, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at e
  have e' : ‖L1 φ‖ ^ 2 + ‖L2 φ‖ ^ 2 + μ * (μ * ‖φ‖ ^ 2) = lam * ‖φ‖ ^ 2 := by
    have := congrArg Complex.re e
    simpa [← Complex.ofReal_pow] using this
  have hp : 0 < ‖φ‖ ^ 2 := by positivity
  by_contra hneg
  push Not at hneg
  nlinarith [sq_nonneg ‖L1 φ‖, sq_nonneg ‖L2 φ‖]

end Inner

/-! ## Angular momentum -/

section Alg
variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- §2.D. In any complex algebra with `[x, p] = iħ`:
`(mωx - ip)(mωx + ip) = m²ω²x² + p² - mωħ`; divided by `2m` this is
`ħω a* a = H_ho - ħω/2`. -/
theorem oscillator_factorization (x p : A) (m ω ħ : ℂ) (h : x * p - p * x = (I * ħ) • (1 : A)) :
    ((m * ω) • x - I • p) * ((m * ω) • x + I • p)
      = ((m * ω) ^ 2) • (x * x) + p * p - (m * ω * ħ) • (1 : A) := by
  have h' : x * p = p * x + (I * ħ) • (1 : A) := by rw [← h]; abel
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul, h']
  have e1 : I * (m * ω * (I * ħ)) = -(m * ω * ħ) := by linear_combination (m * ω * ħ) * I_mul_I
  rw [e1, I_mul_I]; module

/-- §1.H, step 2. In any complex algebra, the relations `[L₂, L₃] = iħL₁`, `[L₃, L₁] = iħL₂`
give `[L₃, L±] = ±ħ L±` for `L± = L₁ ± iL₂`. -/
theorem angular_ladder (L1 L2 L3 : A) (ħ : ℂ)
    (h23 : L2 * L3 - L3 * L2 = (I * ħ) • L1) (h31 : L3 * L1 - L1 * L3 = (I * ħ) • L2) :
    L3 * (L1 + I • L2) - (L1 + I • L2) * L3 = ħ • (L1 + I • L2) ∧
    L3 * (L1 - I • L2) - (L1 - I • L2) * L3 = (-ħ) • (L1 - I • L2) := by
  have e1 : L3 * L1 = L1 * L3 + (I * ħ) • L2 := by rw [← h31]; abel
  have e2 : L2 * L3 = L3 * L2 + (I * ħ) • L1 := by rw [← h23]; abel
  have : I * (I * ħ) = -ħ := by rw [← mul_assoc, I_mul_I]; ring
  constructor
  · simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, e1, e2, smul_add, smul_smul]
    rw [this]; module
  · simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, e1, e2, smul_add, smul_smul]
    rw [this]; module

/-- §1.H. `L² = L₁² + L₂² + L₃²` commutes with `L₃` (from two of the three relations). -/
theorem lsq_comm (L1 L2 L3 : A) (c : ℂ)
    (h23 : L2 * L3 - L3 * L2 = c • L1) (h31 : L3 * L1 - L1 * L3 = c • L2) :
    (L1 * L1 + L2 * L2 + L3 * L3) * L3 = L3 * (L1 * L1 + L2 * L2 + L3 * L3) := by
  have e1 : L3 * L1 = L1 * L3 + c • L2 := by rw [← h31]; abel
  have e2 : L2 * L3 = L3 * L2 + c • L1 := by rw [← h23]; abel
  have hA : L3 * L1 * L1 = L1 * L1 * L3 + c • (L1 * L2) + c • (L2 * L1) := by
    calc L3 * L1 * L1 = L1 * (L3 * L1) + c • (L2 * L1) := by
          rw [e1, add_mul, mul_assoc, smul_mul_assoc, e1]
      _ = L1 * L1 * L3 + c • (L1 * L2) + c • (L2 * L1) := by
          rw [e1, mul_add, mul_smul_comm, mul_assoc]
  have hB : L2 * L2 * L3 = L3 * L2 * L2 + c • (L1 * L2) + c • (L2 * L1) := by
    calc L2 * L2 * L3 = (L2 * L3) * L2 + c • (L2 * L1) := by
          rw [mul_assoc, e2, mul_add, mul_smul_comm, ← mul_assoc, e2]
      _ = L3 * L2 * L2 + c • (L1 * L2) + c • (L2 * L1) := by
          rw [e2, add_mul, smul_mul_assoc]
  have hs : (L1 * L1 + L2 * L2 + L3 * L3) * L3 - L3 * (L1 * L1 + L2 * L2 + L3 * L3)
      = L1 * L1 * L3 + L2 * L2 * L3 - L3 * L1 * L1 - L3 * L2 * L2 := by noncomm_ring
  rw [← sub_eq_zero, hs, hA, hB]; abel

/-- §1.H, step 4. `L² = L₊L₋ - ħL₃ + L₃² = L₋L₊ + ħL₃ + L₃²`, from `[L₁, L₂] = iħL₃`. -/
theorem casimir_ladder (L1 L2 L3 : A) (ħ : ℂ) (h12 : L1 * L2 - L2 * L1 = (I * ħ) • L3) :
    L1 * L1 + L2 * L2 + L3 * L3 = (L1 + I • L2) * (L1 - I • L2) - ħ • L3 + L3 * L3 ∧
    L1 * L1 + L2 * L2 + L3 * L3 = (L1 - I • L2) * (L1 + I • L2) + ħ • L3 + L3 * L3 := by
  have e : L1 * L2 = L2 * L1 + (I * ħ) • L3 := by rw [← h12]; abel
  have : I * (I * ħ) = -ħ := by rw [← mul_assoc, I_mul_I]; ring
  constructor
  · simp only [mul_sub, add_mul, mul_smul_comm, smul_mul_assoc, e, smul_add, smul_smul]
    rw [this, I_mul_I]; module
  · simp only [mul_add, sub_mul, mul_smul_comm, smul_mul_assoc, e, smul_add, smul_sub, smul_smul]
    rw [this, I_mul_I]; module

end Alg

section Rung
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- §1.H, step 4. On the bottom rung, `L₋φ = 0` and `L₃φ = -ħl φ`, the identity of
`casimir_ladder` gives `L²φ = ħ² l(l+1) φ`. -/
theorem bottom_rung (Lsq Lp Lm L3 : V →ₗ[ℂ] V) (ħ l : ℂ) (φ : V)
    (hC : ∀ ψ, Lsq ψ = Lp (Lm ψ) - ħ • L3 ψ + L3 (L3 ψ))
    (hbot : Lm φ = 0) (h3 : L3 φ = (-(ħ * l)) • φ) :
    Lsq φ = (ħ ^ 2 * (l * (l + 1))) • φ := by
  rw [hC, hbot, map_zero, h3, map_smul, h3, smul_smul, smul_smul]
  module

end Rung

/-- §1.H, Theorem 6.27. `e^{imφ}` is `2π`-periodic exactly when `m` is an integer. -/
theorem azimuthal_periodic (m : ℝ) :
    (∀ φ : ℝ, exp (I * m * (φ + 2 * Real.pi)) = exp (I * m * φ)) ↔ ∃ n : ℤ, m = n := by
  constructor
  · intro h
    have h0 := h 0
    rw [exp_eq_exp_iff_exists_int] at h0
    obtain ⟨n, hn⟩ := h0
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have : ((m : ℂ) - n) * (2 * Real.pi * I) = 0 := by
      push_cast at hn ⊢
      linear_combination hn
    have := (mul_eq_zero.mp this).resolve_right hpi
    exact_mod_cast sub_eq_zero.mp this
  · rintro ⟨n, rfl⟩ φ
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨n, by push_cast; ring⟩

/-- §1.H, step 5. There are `2l + 1` rungs `m = -l, …, l`. -/
theorem rungs_count (l : ℕ) : (Finset.Icc (-(l : ℤ)) l).card = 2 * l + 1 := by
  rw [Int.card_Icc]; omega

/-- §1.H. The generators of rotations of `ℂ³`, `(J_k)_{ij} = -i ε_{kij}`: angular momentum `l = 1`
with `ħ = 1`. -/
def J1 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, -I; 0, I, 0]
/-- See `J1`. -/
def J2 : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, I; 0, 0, 0; -I, 0, 0]
/-- See `J1`. -/
def J3 : Matrix (Fin 3) (Fin 3) ℂ := !![0, -I, 0; I, 0, 0; 0, 0, 0]

/-- §1.H. The three matrices satisfy `[J₁, J₂] = iJ₃` and its cyclic permutations. -/
theorem spin_one_comm :
    J1 * J2 - J2 * J1 = I • J3 ∧ J2 * J3 - J3 * J2 = I • J1 ∧ J3 * J1 - J1 * J3 = I • J2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [J1, J2, J3]

/-- §1.H, tiny example. `J² = l(l+1) = 2` for `l = 1`. -/
theorem spin_one_casimir :
    J1 * J1 + J2 * J2 + J3 * J3 = (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J1, J2, J3] <;> norm_num

/-- §1.H, tiny example. The three rungs `m = 1, 0, -1` of `l = 1`, and `J₊` kills the top one. -/
theorem spin_one_rungs :
    J3 *ᵥ ![1, I, 0] = (1 : ℂ) • ![1, I, 0] ∧ J3 *ᵥ ![0, 0, 1] = (0 : ℂ) • ![0, 0, 1] ∧
    J3 *ᵥ ![1, -I, 0] = (-1 : ℂ) • ![1, -I, 0] ∧
    (J1 + I • J2) *ᵥ ![1, I, 0] = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;> simp [J1, J2, J3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end Algebra

section Functions
open Real

/-- The derivative of `e^{cy}`. -/
theorem hasDerivAt_exp_lin (c x : ℝ) : HasDerivAt (fun y : ℝ => exp (c * y)) (c * exp (c * x)) x :=
  (((hasDerivAt_id' x).const_mul c).exp).congr_deriv (by ring)

/-- The derivative of `sin(cy)`. -/
theorem hasDerivAt_sin_lin (c x : ℝ) : HasDerivAt (fun y : ℝ => sin (c * y)) (c * cos (c * x)) x :=
  (((hasDerivAt_id' x).const_mul c).sin).congr_deriv (by ring)

/-- The derivative of `cos(cy)`. -/
theorem hasDerivAt_cos_lin (c x : ℝ) :
    HasDerivAt (fun y : ℝ => cos (c * y)) (-(c * sin (c * x))) x :=
  (((hasDerivAt_id' x).const_mul c).cos).congr_deriv (by ring)

/-- The derivative of the Gaussian `e^{-cy²}`. -/
theorem hasDerivAt_gauss (c x : ℝ) :
    HasDerivAt (fun y : ℝ => exp (-(c * y ^ 2))) (-(2 * c * x) * exp (-(c * x ^ 2))) x :=
  ((((hasDerivAt_pow 2 x).const_mul c).neg).exp).congr_deriv (by simp; ring)

/-! ## Box and torus -/

/-- §2.B. `sin(nπx/L)` solves `-(ħ²/2m)ψ'' = Eψ` with `E = ħ²π²n²/(2mL²)` and vanishes at
`0` and `L`. -/
theorem box_mode (n : ℕ) (L ħ m : ℝ) (hL : L ≠ 0) (hm : m ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => sin (n * π / L * y)) (n * π / L * cos (n * π / L * x)) x ∧
    HasDerivAt (fun y : ℝ => n * π / L * cos (n * π / L * y))
      (-((n * π / L) ^ 2 * sin (n * π / L * x))) x ∧
    -(ħ ^ 2 / (2 * m)) * (-((n * π / L) ^ 2 * sin (n * π / L * x)))
      = ħ ^ 2 * π ^ 2 * n ^ 2 / (2 * m * L ^ 2) * sin (n * π / L * x) ∧
    sin (n * π / L * 0) = 0 ∧ sin (n * π / L * L) = 0 := by
  refine ⟨hasDerivAt_sin_lin _ x, ?_, ?_, by simp, ?_⟩
  · exact ((hasDerivAt_cos_lin (n * π / L) x).const_mul (n * π / L)).congr_deriv (by ring)
  · field_simp
  · rw [div_mul_cancel₀ _ hL]; exact sin_nat_mul_pi n

/-- §2.B. `n₁² + n₂² + n₃² = 3` only for `(1, 1, 1)`: the ground state of the box is
non-degenerate. -/
theorem box_ground_unique (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ^ 2 + b ^ 2 + c ^ 2 = 3 ↔ a = 1 ∧ b = 1 ∧ c = 1 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

/-- §2.B. `n₁² + n₂² + n₃² = 6` has three solutions in positive integers: the first excited
level of the box is threefold. -/
theorem box_first_excited :
    ((Finset.Icc 1 2 ×ˢ Finset.Icc 1 2 ×ˢ Finset.Icc 1 2).filter
      (fun t : ℕ × ℕ × ℕ => t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 6)).card = 3 := by
  decide

/-- §2.B. `cos(2πnx/L)` is `L`-periodic and solves `-(ħ²/2m)ψ'' = Eψ` with
`E = 2π²ħ²n²/(mL²)`. -/
theorem torus_mode (n : ℕ) (L ħ m : ℝ) (hL : L ≠ 0) (hm : m ≠ 0) (x : ℝ) :
    HasDerivAt (fun y : ℝ => cos (2 * π * n / L * y))
      (-(2 * π * n / L * sin (2 * π * n / L * x))) x ∧
    HasDerivAt (fun y : ℝ => -(2 * π * n / L * sin (2 * π * n / L * y)))
      (-((2 * π * n / L) ^ 2 * cos (2 * π * n / L * x))) x ∧
    -(ħ ^ 2 / (2 * m)) * (-((2 * π * n / L) ^ 2 * cos (2 * π * n / L * x)))
      = 2 * π ^ 2 * ħ ^ 2 / (m * L ^ 2) * n ^ 2 * cos (2 * π * n / L * x) ∧
    cos (2 * π * n / L * (x + L)) = cos (2 * π * n / L * x) := by
  refine ⟨hasDerivAt_cos_lin _ x, ?_, ?_, ?_⟩
  · exact (((hasDerivAt_sin_lin (2 * π * n / L) x).const_mul (2 * π * n / L)).neg).congr_deriv
      (by ring)
  · field_simp
  · have : 2 * π * n / L * (x + L) = 2 * π * n / L * x + n * (2 * π) := by field_simp
    rw [this, cos_add_nat_mul_two_pi]

/-- §2.B. The level `n` of the torus is four times the level `n` of the box. -/
theorem torus_four_box (n L ħ m : ℝ) :
    2 * π ^ 2 * ħ ^ 2 / (m * L ^ 2) * n ^ 2 = 4 * (ħ ^ 2 * π ^ 2 * n ^ 2 / (2 * m * L ^ 2)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  field_simp; ring

/-! ## Hydrogen -/

/-- §2.C and §3.C. `R = e^{-μr}`, `μ = me²Z/ħ²`, solves the radial equation with `l = 0` and
`E = -me⁴Z²/(2ħ²)`: the trial function of §3.C is the exact ground state. -/
theorem hydrogen_ground (m e Z ħ r : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => exp (-(m * e ^ 2 * Z / ħ ^ 2) * y))
      (-(m * e ^ 2 * Z / ħ ^ 2) * exp (-(m * e ^ 2 * Z / ħ ^ 2) * r)) r ∧
    HasDerivAt (fun y : ℝ => -(m * e ^ 2 * Z / ħ ^ 2) * exp (-(m * e ^ 2 * Z / ħ ^ 2) * y))
      ((m * e ^ 2 * Z / ħ ^ 2) ^ 2 * exp (-(m * e ^ 2 * Z / ħ ^ 2) * r)) r ∧
    -(ħ ^ 2 / (2 * m)) * ((m * e ^ 2 * Z / ħ ^ 2) ^ 2 * exp (-(m * e ^ 2 * Z / ħ ^ 2) * r)
        + 2 / r * (-(m * e ^ 2 * Z / ħ ^ 2) * exp (-(m * e ^ 2 * Z / ħ ^ 2) * r)))
      - e ^ 2 * Z / r * exp (-(m * e ^ 2 * Z / ħ ^ 2) * r)
      = -(m * e ^ 4 * Z ^ 2 / (2 * ħ ^ 2)) * exp (-(m * e ^ 2 * Z / ħ ^ 2) * r) := by
  refine ⟨hasDerivAt_exp_lin _ r, ?_, ?_⟩
  · exact ((hasDerivAt_exp_lin (-(m * e ^ 2 * Z / ħ ^ 2)) r).const_mul _).congr_deriv (by ring)
  · field_simp; ring

/-- §2.C, in units `ħ = m = e = Z = 1`. `R = (2 - r)e^{-r/2}` solves the radial equation with
`l = 0` and `E = -1/8`. -/
theorem hydrogen_2s (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => (2 - y) * exp (-(1 / 2) * y)) ((r / 2 - 2) * exp (-(1 / 2) * r)) r ∧
    HasDerivAt (fun y : ℝ => (y / 2 - 2) * exp (-(1 / 2) * y))
      ((3 / 2 - r / 4) * exp (-(1 / 2) * r)) r ∧
    -(1 / 2) * ((3 / 2 - r / 4) * exp (-(1 / 2) * r) + 2 / r * ((r / 2 - 2) * exp (-(1 / 2) * r)))
      - 1 / r * ((2 - r) * exp (-(1 / 2) * r)) = -(1 / 8) * ((2 - r) * exp (-(1 / 2) * r)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (((hasDerivAt_id' r).const_sub 2).mul (hasDerivAt_exp_lin _ r)).congr_deriv (by ring)
  · exact ((((hasDerivAt_id' r).div_const 2).sub_const 2).mul
      (hasDerivAt_exp_lin _ r)).congr_deriv (by ring)
  · field_simp; ring

/-- §2.C, in units `ħ = m = e = Z = 1`. `R = r e^{-r/2}` solves the radial equation with
`l = 1` and `E = -1/8`. -/
theorem hydrogen_2p (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => y * exp (-(1 / 2) * y)) ((1 - r / 2) * exp (-(1 / 2) * r)) r ∧
    HasDerivAt (fun y : ℝ => (1 - y / 2) * exp (-(1 / 2) * y))
      ((r / 4 - 1) * exp (-(1 / 2) * r)) r ∧
    -(1 / 2) * ((r / 4 - 1) * exp (-(1 / 2) * r) + 2 / r * ((1 - r / 2) * exp (-(1 / 2) * r))
        - 1 * (1 + 1) / r ^ 2 * (r * exp (-(1 / 2) * r)))
      - 1 / r * (r * exp (-(1 / 2) * r)) = -(1 / 8) * (r * exp (-(1 / 2) * r)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((hasDerivAt_id' r).mul (hasDerivAt_exp_lin _ r)).congr_deriv (by ring)
  · exact ((((hasDerivAt_id' r).div_const 2).const_sub 1).mul
      (hasDerivAt_exp_lin _ r)).congr_deriv (by ring)
  · field_simp; ring

/-- §2.C. `∑_{l<n} (2l + 1) = n²`. -/
theorem hydrogen_degeneracy (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- §2.C. If `n = (e²Z/ħ)√(m/(-2E))`, then `E = -me⁴Z²/(2ħ²n²)`. -/
theorem hydrogen_level (m e Z ħ E : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hE : E < 0)
    (heZ : 0 < e ^ 2 * Z) :
    E = -(m * e ^ 4 * Z ^ 2 / (2 * ħ ^ 2)) / (e ^ 2 * Z / ħ * √(m / (-2 * E))) ^ 2 := by
  have h1 : 0 < m / (-2 * E) := div_pos hm (by linarith)
  rw [mul_pow, Real.sq_sqrt h1.le]
  have hE' : E ≠ 0 := hE.ne
  have : e ≠ 0 := by rintro rfl; simp at heZ
  have : Z ≠ 0 := by rintro rfl; simp at heZ
  field_simp

/-- §2.C. The Balmer–Rydberg formula: `E_{n_i} - E_{n_f} = R(1/n_f² - 1/n_i²)` for `E_n = -R/n²`. -/
theorem balmer (R : ℝ) (ni nf : ℝ) : -R / ni ^ 2 - -R / nf ^ 2 = R * (1 / nf ^ 2 - 1 / ni ^ 2) := by
  ring

/-- §2.C. The first Balmer line: `1/2² - 1/3² = 5/36`. -/
theorem balmer_alpha : (1 : ℝ) / 2 ^ 2 - 1 / 3 ^ 2 = 5 / 36 := by norm_num

/-- §2.C. `R = r^l` solves `r²R'' + 2rR' = l(l+1)R`: the behaviour `ρ^l` at the origin that
balances the centrifugal barrier. -/
theorem centrifugal_power (l : ℕ) (r : ℝ) :
    HasDerivAt (fun y : ℝ => y ^ l) (l * r ^ (l - 1)) r ∧
    HasDerivAt (fun y : ℝ => l * y ^ (l - 1)) (l * ((l - 1 : ℕ) * r ^ (l - 1 - 1))) r ∧
    r ^ 2 * (l * ((l - 1 : ℕ) * r ^ (l - 1 - 1))) + 2 * r * (l * r ^ (l - 1))
      = l * (l + 1) * r ^ l := by
  refine ⟨hasDerivAt_pow l r, (hasDerivAt_pow (l - 1) r).const_mul _, ?_⟩
  rcases l with _ | _ | k
  · norm_num
  · norm_num
  · simp only [Nat.add_sub_cancel]
    push_cast; ring

/-! ## The oscillator -/

/-- §2.D, step 2. The Gaussian solves `(mωx + ħ d/dx)ψ = 0`. -/
theorem gaussian_annihilated (m ω ħ x : ℝ) (hħ : ħ ≠ 0) :
    HasDerivAt (fun y : ℝ => exp (-(m * ω / (2 * ħ) * y ^ 2)))
      (-(m * ω / ħ * x) * exp (-(m * ω / (2 * ħ) * x ^ 2))) x ∧
    m * ω * x * exp (-(m * ω / (2 * ħ) * x ^ 2))
      + ħ * (-(m * ω / ħ * x) * exp (-(m * ω / (2 * ħ) * x ^ 2))) = 0 := by
  refine ⟨(hasDerivAt_gauss _ x).congr_deriv (by ring), ?_⟩
  field_simp; ring

/-- §2.D. The Gaussian solves `-(ħ²/2m)ψ'' + (mω²/2)x²ψ = (ħω/2)ψ`. -/
theorem gaussian_ground (m ω ħ x : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    HasDerivAt (fun y : ℝ => -(m * ω / ħ * y) * exp (-(m * ω / (2 * ħ) * y ^ 2)))
      (((m * ω / ħ) ^ 2 * x ^ 2 - m * ω / ħ) * exp (-(m * ω / (2 * ħ) * x ^ 2))) x ∧
    -(ħ ^ 2 / (2 * m)) * (((m * ω / ħ) ^ 2 * x ^ 2 - m * ω / ħ) * exp (-(m * ω / (2 * ħ) * x ^ 2)))
      + m * ω ^ 2 / 2 * x ^ 2 * exp (-(m * ω / (2 * ħ) * x ^ 2))
      = ħ * ω / 2 * exp (-(m * ω / (2 * ħ) * x ^ 2)) := by
  refine ⟨?_, ?_⟩
  · exact ((((hasDerivAt_id' x).const_mul (m * ω / ħ)).neg).mul
      ((hasDerivAt_gauss (m * ω / (2 * ħ)) x).congr_deriv
        (show _ = -(m * ω / ħ * x) * exp (-(m * ω / (2 * ħ) * x ^ 2)) by ring))).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  · field_simp; ring

/-- §2.D. `x e^{-mωx²/2ħ}` solves the oscillator equation with `E = 3ħω/2`. -/
theorem hermite_one (m ω ħ x : ℝ) (hm : m ≠ 0) (hħ : ħ ≠ 0) :
    HasDerivAt (fun y : ℝ => y * exp (-(m * ω / (2 * ħ) * y ^ 2)))
      ((1 - m * ω / ħ * x ^ 2) * exp (-(m * ω / (2 * ħ) * x ^ 2))) x ∧
    HasDerivAt (fun y : ℝ => (1 - m * ω / ħ * y ^ 2) * exp (-(m * ω / (2 * ħ) * y ^ 2)))
      (((m * ω / ħ) ^ 2 * x ^ 3 - 3 * (m * ω / ħ) * x) * exp (-(m * ω / (2 * ħ) * x ^ 2))) x ∧
    -(ħ ^ 2 / (2 * m)) *
        (((m * ω / ħ) ^ 2 * x ^ 3 - 3 * (m * ω / ħ) * x) * exp (-(m * ω / (2 * ħ) * x ^ 2)))
      + m * ω ^ 2 / 2 * x ^ 2 * (x * exp (-(m * ω / (2 * ħ) * x ^ 2)))
      = 3 * ħ * ω / 2 * (x * exp (-(m * ω / (2 * ħ) * x ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((hasDerivAt_id' x).mul (hasDerivAt_gauss (m * ω / (2 * ħ)) x)).congr_deriv (by ring)
  · exact (((((hasDerivAt_pow 2 x).const_mul (m * ω / ħ)).const_sub 1).mul
      (hasDerivAt_gauss (m * ω / (2 * ħ)) x))).congr_deriv (by simp; ring)
  · field_simp; ring

/-- §2.D, in units `ħ = m = ω = 1`. `(2x² - 1)e^{-x²/2}` solves it with `E = 5/2`. -/
theorem hermite_two (x : ℝ) :
    HasDerivAt (fun y : ℝ => (2 * y ^ 2 - 1) * exp (-(1 / 2 * y ^ 2)))
      ((5 * x - 2 * x ^ 3) * exp (-(1 / 2 * x ^ 2))) x ∧
    HasDerivAt (fun y : ℝ => (5 * y - 2 * y ^ 3) * exp (-(1 / 2 * y ^ 2)))
      ((2 * x ^ 4 - 11 * x ^ 2 + 5) * exp (-(1 / 2 * x ^ 2))) x ∧
    -(1 / 2) * ((2 * x ^ 4 - 11 * x ^ 2 + 5) * exp (-(1 / 2 * x ^ 2)))
      + 1 / 2 * x ^ 2 * ((2 * x ^ 2 - 1) * exp (-(1 / 2 * x ^ 2)))
      = 5 / 2 * ((2 * x ^ 2 - 1) * exp (-(1 / 2 * x ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (((((hasDerivAt_pow 2 x).const_mul 2).sub_const 1).mul
      (hasDerivAt_gauss (1 / 2) x))).congr_deriv (by simp; ring)
  · exact (((((hasDerivAt_id' x).const_mul 5).sub ((hasDerivAt_pow 3 x).const_mul 2)).mul
      (hasDerivAt_gauss (1 / 2) x))).congr_deriv (by simp; ring)
  · ring

/-- §2.D, step 2. `ψ₀² = √(mω/πħ) e^{-mωx²/ħ}` has integral `1` (Mathlib's `integral_gaussian`). -/
theorem gaussian_normalized (m ω ħ : ℝ) (hm : 0 < m) (hω : 0 < ω) (hħ : 0 < ħ) :
    ∫ x : ℝ, √(m * ω / (π * ħ)) * exp (-(m * ω / ħ) * x ^ 2) = 1 := by
  rw [MeasureTheory.integral_const_mul, integral_gaussian, ← Real.sqrt_mul (by positivity)]
  have : m * ω / (π * ħ) * (π / (m * ω / ħ)) = 1 := by
    have := Real.pi_pos
    field_simp
  rw [this, Real.sqrt_one]

/-! ## The sphere -/

/-- §1.H. `Y = cos θ` is an eigenfunction of the Laplace–Beltrami operator of the sphere:
`(sin θ · Y')' = -l(l+1) sin θ · Y` with `l = 1`. -/
theorem sphere_harmonic_one (θ : ℝ) :
    HasDerivAt (fun t : ℝ => cos t) (-sin θ) θ ∧
    HasDerivAt (fun t : ℝ => sin t * (-sin t)) (-(1 * (1 + 1)) * (sin θ * cos θ)) θ := by
  refine ⟨hasDerivAt_cos θ, ?_⟩
  exact ((hasDerivAt_sin θ).mul ((hasDerivAt_sin θ).neg)).congr_deriv
    (by simp only [Pi.neg_apply]; ring)

/-- §1.H. `P₂(u) = (3u² - 1)/2` solves Legendre's equation `((1-u²)P')' = -l(l+1)P` with `l = 2`. -/
theorem legendre_two (u : ℝ) :
    HasDerivAt (fun v : ℝ => (3 * v ^ 2 - 1) / 2) (3 * u) u ∧
    HasDerivAt (fun v : ℝ => (1 - v ^ 2) * (3 * v)) (-(2 * (2 + 1)) * ((3 * u ^ 2 - 1) / 2)) u := by
  refine ⟨?_, ?_⟩
  · exact (((((hasDerivAt_pow 2 u).const_mul 3).sub_const 1).div_const 2)).congr_deriv
      (by simp; ring)
  · exact ((((hasDerivAt_pow 2 u).const_sub 1).mul ((hasDerivAt_id' u).const_mul 3))).congr_deriv
      (by simp; ring)

/-! ## Decay -/

/-- §3.E, the heuristic. `e^{-κr}` with `κ = √(2m|E|)/ħ` solves `-(ħ²/2m)ψ'' = Eψ` for `E < 0`. -/
theorem free_decay (m ħ E r : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hE : E < 0) :
    HasDerivAt (fun y : ℝ => exp (-(√(2 * m * |E|) / ħ) * y))
      (-(√(2 * m * |E|) / ħ) * exp (-(√(2 * m * |E|) / ħ) * r)) r ∧
    HasDerivAt (fun y : ℝ => -(√(2 * m * |E|) / ħ) * exp (-(√(2 * m * |E|) / ħ) * y))
      ((√(2 * m * |E|) / ħ) ^ 2 * exp (-(√(2 * m * |E|) / ħ) * r)) r ∧
    -(ħ ^ 2 / (2 * m)) * ((√(2 * m * |E|) / ħ) ^ 2 * exp (-(√(2 * m * |E|) / ħ) * r))
      = E * exp (-(√(2 * m * |E|) / ħ) * r) := by
  refine ⟨hasDerivAt_exp_lin _ r, ?_, ?_⟩
  · exact ((hasDerivAt_exp_lin (-(√(2 * m * |E|) / ħ)) r).const_mul _).congr_deriv (by ring)
  · rw [div_pow, Real.sq_sqrt (by positivity), abs_of_neg hE]
    field_simp

/-- §3.E, sanity check. For `E = -me⁴/(2ħ²)`: `√(2m|E|)/ħ = 1/a₀` with `a₀ = ħ²/(me²)`. -/
theorem decay_rate_sharp (m e ħ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) :
    √(2 * m * |-(m * e ^ 4 / (2 * ħ ^ 2))|) / ħ = 1 / (ħ ^ 2 / (m * e ^ 2)) := by
  have h : 2 * m * |-(m * e ^ 4 / (2 * ħ ^ 2))| = (m * e ^ 2 / ħ) ^ 2 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    field_simp
  rw [h, Real.sqrt_sq (by positivity)]
  rcases eq_or_ne e 0 with rfl | he
  · simp
  field_simp

/-- §3.F. `u = e^{-κr}/r` solves `u'' + (2/r)u' = κ²u` for `r ≠ 0`: the kernel of the resolvent
of the Laplacian away from the diagonal. -/
theorem yukawa_kernel (κ r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun y : ℝ => exp (-κ * y) * y⁻¹)
      (-(κ * exp (-κ * r) * r⁻¹) - exp (-κ * r) * (r ^ 2)⁻¹) r ∧
    HasDerivAt (fun y : ℝ => -(κ * exp (-κ * y) * y⁻¹) - exp (-κ * y) * (y ^ 2)⁻¹)
      (κ ^ 2 * exp (-κ * r) * r⁻¹ + 2 * κ * exp (-κ * r) * (r ^ 2)⁻¹
        + 2 * exp (-κ * r) * (r ^ 3)⁻¹) r ∧
    (κ ^ 2 * exp (-κ * r) * r⁻¹ + 2 * κ * exp (-κ * r) * (r ^ 2)⁻¹ + 2 * exp (-κ * r) * (r ^ 3)⁻¹)
      + 2 / r * (-(κ * exp (-κ * r) * r⁻¹) - exp (-κ * r) * (r ^ 2)⁻¹)
      = κ ^ 2 * (exp (-κ * r) * r⁻¹) := by
  have he := hasDerivAt_exp_lin (-κ) r
  have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(r ^ 2)⁻¹) r := hasDerivAt_inv hr
  have hi2 : HasDerivAt (fun y : ℝ => (y ^ 2)⁻¹) (-(2 * (r ^ 3)⁻¹)) r :=
    ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).congr_deriv (by simp; field_simp)
  refine ⟨?_, ?_, ?_⟩
  · exact (he.mul hi).congr_deriv (by ring)
  · exact ((((he.const_mul κ).mul hi).neg).sub (he.mul hi2)).congr_deriv (by field_simp; ring)
  · field_simp; ring

/-! ## Commutators with cutoffs, weights and dilations -/

/-- §3.E, step 1, in one variable. `e^f (e^{-f}φ)'' = φ'' - (f''φ + 2f'φ') + f'²φ`. -/
theorem agmon_conjugation (f f' f'' φ φ' φ'' : ℝ → ℝ) (hf : ∀ y, HasDerivAt f (f' y) y)
    (hf' : ∀ y, HasDerivAt f' (f'' y) y) (hφ : ∀ y, HasDerivAt φ (φ' y) y)
    (hφ' : ∀ y, HasDerivAt φ' (φ'' y) y) (x : ℝ) :
    HasDerivAt (fun y => exp (-f y) * φ y) (exp (-f x) * (φ' x - f' x * φ x)) x ∧
    HasDerivAt (fun y => exp (-f y) * (φ' y - f' y * φ y))
      (exp (-f x) * (φ'' x - 2 * f' x * φ' x + (f' x ^ 2 - f'' x) * φ x)) x ∧
    exp (f x) * (exp (-f x) * (φ'' x - 2 * f' x * φ' x + (f' x ^ 2 - f'' x) * φ x))
      = φ'' x - (f'' x * φ x + 2 * f' x * φ' x) + f' x ^ 2 * φ x := by
  have he : ∀ y, HasDerivAt (fun y => exp (-f y)) (-(f' y) * exp (-f y)) y := fun y =>
    ((hf y).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
  refine ⟨?_, ?_, ?_⟩
  · exact ((he x).mul (hφ x)).congr_deriv (by ring)
  · exact ((he x).mul ((hφ' x).sub ((hf' x).mul (hφ x)))).congr_deriv
      (by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
  · rw [← mul_assoc, ← exp_add]; simp; ring

/-- §1.F, proof idea of Weyl–Zhislin, in one variable. `(χψ)'' = χψ'' + 2χ'ψ' + χ''ψ`,
that is `[d²/dx², χ] = 2χ' d/dx + χ''`. -/
theorem cutoff_commutator (χ χ' χ'' ψ ψ' ψ'' : ℝ → ℝ) (hχ : ∀ y, HasDerivAt χ (χ' y) y)
    (hχ' : ∀ y, HasDerivAt χ' (χ'' y) y) (hψ : ∀ y, HasDerivAt ψ (ψ' y) y)
    (hψ' : ∀ y, HasDerivAt ψ' (ψ'' y) y) (x : ℝ) :
    HasDerivAt (fun y => χ y * ψ y) (χ' x * ψ x + χ x * ψ' x) x ∧
    HasDerivAt (fun y => χ' y * ψ y + χ y * ψ' y)
      (χ x * ψ'' x + (2 * χ' x * ψ' x + χ'' x * ψ x)) x := by
  refine ⟨(hχ x).mul (hψ x), ?_⟩
  exact (((hχ' x).mul (hψ x)).add ((hχ x).mul (hψ' x))).congr_deriv (by ring)

/-- §3.F, the virial argument in one variable. `(xψ')'' = xψ''' + 2ψ''`, so
`[d²/dx², x d/dx] = 2 d²/dx²`; and `x(Vψ)' - V·xψ' = xV'ψ`. -/
theorem dilation_commutator (V V' ψ ψ' ψ'' ψ''' : ℝ → ℝ) (hV : ∀ y, HasDerivAt V (V' y) y)
    (hψ : ∀ y, HasDerivAt ψ (ψ' y) y) (hψ' : ∀ y, HasDerivAt ψ' (ψ'' y) y)
    (hψ'' : ∀ y, HasDerivAt ψ'' (ψ''' y) y) (x : ℝ) :
    HasDerivAt (fun y => y * ψ' y) (ψ' x + x * ψ'' x) x ∧
    HasDerivAt (fun y => ψ' y + y * ψ'' y) (x * ψ''' x + 2 * ψ'' x) x ∧
    HasDerivAt (fun y => V y * ψ y) (V' x * ψ x + V x * ψ' x) x ∧
    x * (V' x * ψ x + V x * ψ' x) - V x * (x * ψ' x) = x * V' x * ψ x := by
  refine ⟨?_, ?_, (hV x).mul (hψ x), by ring⟩
  · exact ((hasDerivAt_id' x).mul (hψ' x)).congr_deriv (by ring)
  · exact ((hψ' x).add ((hasDerivAt_id' x).mul (hψ'' x))).congr_deriv (by ring)

/-- §1.F, example. Each derivative of a widened envelope costs a factor `1/n`:
`(f(y/n))' = f'(x/n)/n`. -/
theorem weyl_scale (f : ℝ → ℝ) (f' n x : ℝ) (hf : HasDerivAt f f' (x / n)) :
    HasDerivAt (fun y => f (y / n)) (f' / n) x := by
  have h := HasDerivAt.comp x hf ((hasDerivAt_id' x).div_const n)
  exact h.congr_deriv (by ring)

/-! ## Aharonov–Bohm -/

/-- §2.F. For `A = x^⊥/|x|²`: `∂₁A₂ = ∂₂A₁` away from the origin, so `curl A = 0`. -/
theorem ab_curl_zero (x y : ℝ) (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => s / (s ^ 2 + y ^ 2)) ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) x ∧
    HasDerivAt (fun t : ℝ => -t / (x ^ 2 + t ^ 2)) ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y := by
  refine ⟨?_, ?_⟩
  · exact ((hasDerivAt_id' x).div ((hasDerivAt_pow 2 x).add_const (y ^ 2)) h).congr_deriv
      (by simp; ring)
  · exact (((hasDerivAt_id' y).neg).div ((hasDerivAt_pow 2 y).const_add (x ^ 2)) h).congr_deriv
      (by simp; ring)

/-- §2.F. The circulation of `A = (ħα/e) x^⊥/|x|²` around the circle of radius `r` is `αΦ₀`,
`Φ₀ = 2πħ/e`. -/
theorem ab_flux (ħ α e r : ℝ) (hr : r ≠ 0) :
    ∫ t in (0 : ℝ)..2 * π,
      ħ * α / e * (-(r * sin t) / ((r * cos t) ^ 2 + (r * sin t) ^ 2) * (-(r * sin t))
        + r * cos t / ((r * cos t) ^ 2 + (r * sin t) ^ 2) * (r * cos t))
      = α * (2 * π * ħ / e) := by
  have : ∀ t : ℝ, ħ * α / e * (-(r * sin t) / ((r * cos t) ^ 2 + (r * sin t) ^ 2) * (-(r * sin t))
        + r * cos t / ((r * cos t) ^ 2 + (r * sin t) ^ 2) * (r * cos t)) = ħ * α / e := by
    intro t
    have h1 : (r * cos t) ^ 2 + (r * sin t) ^ 2 = r ^ 2 := by
      nlinarith [sin_sq_add_cos_sq t]
    have hb : -(r * sin t) / r ^ 2 * (-(r * sin t)) + r * cos t / r ^ 2 * (r * cos t) = 1 := by
      field_simp
      linear_combination sin_sq_add_cos_sq t
    rw [h1, hb, mul_one]
  simp only [this, intervalIntegral.integral_const, smul_eq_mul]
  ring

end Functions

section Estimates
open Real

/-! ## The finite well -/

/-- §2.B. Matching `cos(kx)` to `A e^{-Kx}` at `x = a/2` (values and derivatives) gives
`k tan(ak/2) = K`. -/
theorem well_even_matching (k K a A : ℝ) (hc : cos (k * a / 2) ≠ 0)
    (h1 : cos (k * a / 2) = A * exp (-(K * a / 2)))
    (h2 : -(k * sin (k * a / 2)) = -(K * (A * exp (-(K * a / 2))))) :
    k * tan (k * a / 2) = K := by
  rw [tan_eq_sin_div_cos, mul_div_assoc', div_eq_iff hc, h1]
  linarith

/-- §2.B. Matching `sin(kx)` to `A e^{-Kx}` at `x = a/2` gives `k cot(ak/2) = -K`. -/
theorem well_odd_matching (k K a A : ℝ) (hs : sin (k * a / 2) ≠ 0)
    (h1 : sin (k * a / 2) = A * exp (-(K * a / 2)))
    (h2 : k * cos (k * a / 2) = -(K * (A * exp (-(K * a / 2))))) :
    k * cot (k * a / 2) = -K := by
  rw [cot_eq_cos_div_sin, mul_div_assoc', div_eq_iff hs, h1]
  linarith

/-- §2.B. `k² + K² = 2mV₀/ħ²`: with `z = ak/2` this is `(aK/2)² = z₀² - z²`. -/
theorem well_circle (m ħ E V₀ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) (hE : -V₀ < E) (hE0 : E < 0) :
    (√(2 * m * (E + V₀)) / ħ) ^ 2 + (√(-(2 * m * E)) / ħ) ^ 2 = 2 * m * V₀ / ħ ^ 2 := by
  have h1 : 0 ≤ 2 * m * (E + V₀) := by have : 0 < E + V₀ := by linarith
                                       positivity
  have h2 : 0 ≤ -(2 * m * E) := by nlinarith
  rw [div_pow, div_pow, sq_sqrt h1, sq_sqrt h2]
  field_simp
  ring

/-- §2.B, worked check. For every `z₀ > 0` the equation `z tan z = √(z₀² - z²)` has a
solution `0 < z < min(z₀, π/2)`: every one-dimensional square well has a bound state
(intermediate value theorem). -/
theorem well_always_binds (z₀ : ℝ) (h : 0 < z₀) :
    ∃ z, 0 < z ∧ z < π / 2 ∧ z < z₀ ∧ z * tan z = √(z₀ ^ 2 - z ^ 2) := by
  set c := min z₀ (π / 2) with hc
  have hc0 : 0 < c := lt_min h (by positivity)
  have hcpi : c ≤ π / 2 := min_le_right _ _
  have hcz : c ≤ z₀ := min_le_left _ _
  let g : ℝ → ℝ := fun z => z * sin z - cos z * √(z₀ ^ 2 - z ^ 2)
  have hg : ContinuousOn g (Set.Icc 0 c) := by
    apply Continuous.continuousOn
    fun_prop
  have hg0 : g 0 = -z₀ := by simp [g, sqrt_sq h.le]
  have hgc : g c = c * sin c := by
    have : cos c * √(z₀ ^ 2 - c ^ 2) = 0 := by
      rcases min_choice z₀ (π / 2) with h' | h'
      · rw [← hc] at h'; rw [h']; simp
      · rw [← hc] at h'; rw [h']; simp
    simp [g, this]
  have hsin : 0 < sin c := sin_pos_of_pos_of_lt_pi hc0 (by linarith [pi_pos])
  have hmem : (0 : ℝ) ∈ Set.Ioo (g 0) (g c) := by
    rw [hg0, hgc]; exact ⟨by linarith, by positivity⟩
  obtain ⟨z, ⟨hz0, hzc⟩, hz⟩ := intermediate_value_Ioo hc0.le hg hmem
  have hzpi : z < π / 2 := lt_of_lt_of_le hzc hcpi
  have hcos : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith, hzpi⟩
  refine ⟨z, hz0, hzpi, lt_of_lt_of_le hzc hcz, ?_⟩
  rw [tan_eq_sin_div_cos, mul_div_assoc', div_eq_iff hcos.ne']
  have : z * sin z - cos z * √(z₀ ^ 2 - z ^ 2) = 0 := hz
  linarith

/-! ## The variational principle -/

section Ritz
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- §3.B. The Rayleigh quotient of an eigenvector is its eigenvalue. -/
theorem rayleigh_eigen (T : E →ₗ[ℂ] E) (lam : ℝ) (v : E) (hT : T v = (lam : ℂ) • v) :
    (⟪v, T v⟫).re = lam * ‖v‖ ^ 2 := by
  rw [hT, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow]

/-- §3.B, Theorem 8.3 (the easy half). If `⟨x, Tx⟩ ≥ μ‖x‖²` for all `x`, every eigenvalue is
`≥ μ`. -/
theorem ritz_eigen_lower (T : E →ₗ[ℂ] E) (μ lam : ℝ) (v : E) (hv : v ≠ 0)
    (hT : T v = (lam : ℂ) • v) (hμ : ∀ x, μ * ‖x‖ ^ 2 ≤ (⟪x, T x⟫).re) : μ ≤ lam := by
  have h := hμ v
  rw [rayleigh_eigen T lam v hT] at h
  have hp : 0 < ‖v‖ ^ 2 := by positivity
  exact le_of_mul_le_mul_right h hp

/-- §3.B, proof of Theorem 8.3. If `⟨x, Tx⟩ ≥ μ‖x‖²`, then `‖(T - z)ψ‖ ≥ (μ - z)‖ψ‖`. -/
theorem coercive_lower_bound (T : E →ₗ[ℂ] E) (μ z : ℝ)
    (hμ : ∀ x, μ * ‖x‖ ^ 2 ≤ (⟪x, T x⟫).re) (ψ : E) :
    (μ - z) * ‖ψ‖ ≤ ‖T ψ - (z : ℂ) • ψ‖ := by
  rcases eq_or_ne ψ 0 with rfl | hψ
  · simp
  have hp : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
  have h1 : (⟪ψ, T ψ - (z : ℂ) • ψ⟫).re = (⟪ψ, T ψ⟫).re - z * ‖ψ‖ ^ 2 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  have h2 : (⟪ψ, T ψ - (z : ℂ) • ψ⟫).re ≤ ‖ψ‖ * ‖T ψ - (z : ℂ) • ψ‖ :=
    re_inner_le_norm (𝕜 := ℂ) ψ (T ψ - (z : ℂ) • ψ)
  have h3 := hμ ψ
  have h4 : (μ - z) * ‖ψ‖ * ‖ψ‖ ≤ ‖T ψ - (z : ℂ) • ψ‖ * ‖ψ‖ := by nlinarith
  exact le_of_mul_le_mul_right h4 hp

/-- §3.B. Consequently `T - z` is injective for `z < μ`. -/
theorem no_eigenvalue_below (T : E →ₗ[ℂ] E) (μ z : ℝ)
    (hμ : ∀ x, μ * ‖x‖ ^ 2 ≤ (⟪x, T x⟫).re) (hz : z < μ) (ψ : E) (hψ : T ψ = (z : ℂ) • ψ) :
    ψ = 0 := by
  have h := coercive_lower_bound T μ z hμ ψ
  rw [hψ, sub_self, norm_zero] at h
  have : ‖ψ‖ ≤ 0 := by nlinarith [norm_nonneg ψ]
  exact norm_le_zero_iff.mp this

/-- §3.D, monotonicity for the lowest eigenvalue. `A ≤ B` and `A ≥ α` give: every eigenvalue
of `B` is `≥ α`. -/
theorem ground_monotone (A B : E →ₗ[ℂ] E) (α β : ℝ) (v : E) (hv : v ≠ 0)
    (hAB : ∀ x, (⟪x, A x⟫).re ≤ (⟪x, B x⟫).re) (hA : ∀ x, α * ‖x‖ ^ 2 ≤ (⟪x, A x⟫).re)
    (hB : B v = (β : ℂ) • v) : α ≤ β :=
  ritz_eigen_lower B α β v hv hB fun x => (hA x).trans (hAB x)

/-- §3.B, Theorem 8.1 in finite dimension. The infimum of the Rayleigh quotient of a symmetric
operator is an eigenvalue. Mathlib's
`LinearMap.IsSymmetric.hasEigenvalue_iInf_of_finiteDimensional`. -/
theorem ritz_finite [FiniteDimensional ℂ E] [Nontrivial E] (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric) :
    Module.End.HasEigenvalue T
      ((⨅ x : { x : E // x ≠ 0 }, (⟪T x, x⟫).re / ‖(x : E)‖ ^ 2 : ℝ) : ℂ) :=
  hT.hasEigenvalue_iInf_of_finiteDimensional

/-- §3.B, Theorem 8.2 in finite dimension. If all eigenvalues of a symmetric operator are `≥ μ`,
then `⟨x, Tx⟩ ≥ μ‖x‖²` (from Mathlib's basis of eigenvectors). -/
theorem ritz_spectral [FiniteDimensional ℂ E] {n : ℕ} (T : E →ₗ[ℂ] E) (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (μ : ℝ) (hμ : ∀ i, μ ≤ hT.eigenvalues hn i) (x : E) :
    μ * ‖x‖ ^ 2 ≤ (⟪x, T x⟫).re := by
  set b := hT.eigenvectorBasis hn with hb
  have h1 : ⟪x, T x⟫ = ∑ i, (hT.eigenvalues hn i : ℂ) * (‖⟪b i, x⟫‖ ^ 2 : ℝ) := by
    rw [← b.sum_inner_mul_inner x (T x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ⟪b i, T x⟫ = (hT.eigenvalues hn i : ℂ) * ⟪b i, x⟫ := by
      have := hT.eigenvectorBasis_apply_self_apply hn x i
      simpa [OrthonormalBasis.repr_apply_apply] using this
    rw [this, ← inner_conj_symm x (b i)]
    rw [show (starRingEnd ℂ) ⟪b i, x⟫ * ((hT.eigenvalues hn i : ℂ) * ⟪b i, x⟫)
        = (hT.eigenvalues hn i : ℂ) * (⟪b i, x⟫ * (starRingEnd ℂ) ⟪b i, x⟫) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ‖x‖ ^ 2 = ∑ i, ‖⟪b i, x⟫‖ ^ 2 := (b.sum_sq_norm_inner_right x).symm
  rw [h1, h2, Finset.mul_sum]
  have : (∑ i, (hT.eigenvalues hn i : ℂ) * (‖⟪b i, x⟫‖ ^ 2 : ℝ)).re
      = ∑ i, hT.eigenvalues hn i * ‖⟪b i, x⟫‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  rw [this]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hμ i) (by positivity)

end Ritz

/-- §3.D, matrix sanity check. For `diag(λ₁, λ₂, λ₃)` with `λ₁ ≤ λ₂ ≤ λ₃`: every plane (spanned
by independent `u`, `v`) contains a non-zero vector whose quotient is `≥ λ₂`, and on the plane of
the first two eigenvectors the quotient is `≤ λ₂`. -/
theorem courant_fischer_diag (l₁ l₂ l₃ : ℝ) (h12 : l₁ ≤ l₂) (h23 : l₂ ≤ l₃) (u v : Fin 3 → ℝ)
    (hind : ∀ s t : ℝ, s • u + t • v = 0 → s = 0 ∧ t = 0) :
    (∃ a b : ℝ, a • u + b • v ≠ 0 ∧
      l₂ * ((a • u + b • v) 0 ^ 2 + (a • u + b • v) 1 ^ 2 + (a • u + b • v) 2 ^ 2)
        ≤ l₁ * (a • u + b • v) 0 ^ 2 + l₂ * (a • u + b • v) 1 ^ 2 + l₃ * (a • u + b • v) 2 ^ 2) ∧
    ∀ x y : ℝ, l₁ * x ^ 2 + l₂ * y ^ 2 ≤ l₂ * (x ^ 2 + y ^ 2) := by
  refine ⟨?_, fun x y => by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  have key : ∀ w : Fin 3 → ℝ, w 0 = 0 →
      l₂ * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) ≤ l₁ * w 0 ^ 2 + l₂ * w 1 ^ 2 + l₃ * w 2 ^ 2 := by
    intro w hw
    rw [hw]
    nlinarith [sq_nonneg (w 2)]
  by_cases h0 : u 0 = 0 ∧ v 0 = 0
  · refine ⟨1, 0, ?_, key _ (by simp [h0.1])⟩
    intro hz
    exact one_ne_zero (hind 1 0 hz).1
  · refine ⟨v 0, -u 0, ?_, key _ (by simp; ring)⟩
    intro hz
    have := hind _ _ hz
    exact h0 ⟨by linarith [this.2], this.1⟩

/-! ## The trial function for hydrogen -/

/-- §3.C. `∫₀^∞ e^{-αr} r² dr = 2/α³`. -/
theorem trial_integral_two (α : ℝ) (hα : 0 < α) :
    ∫ r in Set.Ioi (0 : ℝ), exp (-(α * r)) * r ^ 2 = 2 / α ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) hα
  have hG : Real.Gamma 3 = 2 := by simp [Nat.factorial]
  rw [hG] at h
  have e : ∀ r ∈ Set.Ioi (0 : ℝ), exp (-(α * r)) * r ^ 2 = r ^ ((3 : ℝ) - 1) * exp (-(α * r)) := by
    intro r _
    rw [show ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e, h,
    show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- §3.C. `∫₀^∞ e^{-αr} r dr = 1/α²`. -/
theorem trial_integral_one (α : ℝ) (hα : 0 < α) :
    ∫ r in Set.Ioi (0 : ℝ), exp (-(α * r)) * r = 1 / α ^ 2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hα
  have hG : Real.Gamma 2 = 1 := by simp
  rw [hG] at h
  have e : ∀ r ∈ Set.Ioi (0 : ℝ), exp (-(α * r)) * r = r ^ ((2 : ℝ) - 1) * exp (-(α * r)) := by
    intro r _
    rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]; ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi e, h,
    show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp

/-- §3.C, as radial integrals. The trial function `√(μ³/π) e^{-μr}` is normalized, its kinetic
energy is `ħ²μ²/2m` (using `|∇ψ|² = μ²ψ²`) and its Coulomb energy is `-e²μ`. -/
theorem trial_expectation (m e ħ μ : ℝ) (hμ : 0 < μ) :
    4 * π * (μ ^ 3 / π) * ∫ r in Set.Ioi (0 : ℝ), exp (-(2 * μ * r)) * r ^ 2 = 1 ∧
    ħ ^ 2 / (2 * m) * (4 * π * (μ ^ 3 / π) * μ ^ 2
        * ∫ r in Set.Ioi (0 : ℝ), exp (-(2 * μ * r)) * r ^ 2)
      = ħ ^ 2 / (2 * m) * μ ^ 2 ∧
    -(e ^ 2) * (4 * π * (μ ^ 3 / π) * ∫ r in Set.Ioi (0 : ℝ), exp (-(2 * μ * r)) * r)
      = -(e ^ 2) * μ := by
  have h2 := trial_integral_two (2 * μ) (by positivity)
  have h1 := trial_integral_one (2 * μ) (by positivity)
  have := pi_pos
  rw [h2, h1]
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · congr 1; field_simp; ring
  · congr 1; field_simp; ring

/-- §3.C. `ħ²μ²/2m - e²μ ≥ -me⁴/(2ħ²)`, with equality at `μ = me²/ħ²`. -/
theorem trial_energy_min (m e ħ μ : ℝ) (hm : 0 < m) (hħ : 0 < ħ) :
    -(m * e ^ 4 / (2 * ħ ^ 2)) ≤ ħ ^ 2 / (2 * m) * μ ^ 2 - e ^ 2 * μ ∧
    ħ ^ 2 / (2 * m) * (m * e ^ 2 / ħ ^ 2) ^ 2 - e ^ 2 * (m * e ^ 2 / ħ ^ 2)
      = -(m * e ^ 4 / (2 * ħ ^ 2)) := by
  constructor
  · have h : ħ ^ 2 / (2 * m) * μ ^ 2 - e ^ 2 * μ + m * e ^ 4 / (2 * ħ ^ 2)
        = ħ ^ 2 / (2 * m) * (μ - m * e ^ 2 / ħ ^ 2) ^ 2 := by field_simp; ring
    have : 0 ≤ ħ ^ 2 / (2 * m) * (μ - m * e ^ 2 / ħ ^ 2) ^ 2 := by positivity
    linarith
  · field_simp; ring

/-- §3.C. The lower bound `-2me⁴/ħ²` is four times the upper bound `-me⁴/(2ħ²)`. -/
theorem ground_bracket (m e ħ : ℝ) :
    -(2 * m * e ^ 4 / ħ ^ 2) = 4 * -(m * e ^ 4 / (2 * ħ ^ 2)) := by
  ring

/-! ## Scaling, virial, Hardy -/

/-- §3.F. `T/n² - qW/n < 0` exactly when `n > T/(qW)`: far out the Coulomb term wins. -/
theorem dilation_negative (T W q n : ℝ) (hW : 0 < W) (hq : 0 < q) (hn : 0 < n) :
    T / n ^ 2 - q * W / n < 0 ↔ T / (q * W) < n := by
  have h : T / n ^ 2 - q * W / n = (T - q * W * n) / n ^ 2 := by field_simp
  rw [h, div_lt_iff₀ (by positivity : 0 < n ^ 2), zero_mul, div_lt_iff₀ (by positivity)]
  constructor <;> intro h' <;> linarith

/-- §3.F and §6. For a potential `∼ |x|⁻³`: `T/n² - W/n³ > 0` once `n > W/T`. -/
theorem dilation_cube_positive (T W n : ℝ) (hT : 0 < T) (hn : 0 < n) (h : W / T < n) :
    0 < T / n ^ 2 - W / n ^ 3 := by
  have h' : W < n * T := (div_lt_iff₀ hT).mp h
  have e : T / n ^ 2 - W / n ^ 3 = (n * T - W) / n ^ 3 := by field_simp
  rw [e]
  exact div_pos (by linarith) (by positivity)

/-- §3.F. If the energy `s²T + sW` of the dilated state is minimal at `s = 1`, then `2T + W = 0`
and the energy is `-T`. -/
theorem virial_coulomb (T W : ℝ) (hmin : IsLocalMin (fun s : ℝ => s ^ 2 * T + s * W) 1) :
    2 * T + W = 0 ∧ (1 : ℝ) ^ 2 * T + 1 * W = -T := by
  have h0 := ((hasDerivAt_pow 2 (1 : ℝ)).mul_const T).add ((hasDerivAt_id' (1 : ℝ)).mul_const W)
  have hd : HasDerivAt (fun s : ℝ => s ^ 2 * T + s * W) (2 * T + W) 1 :=
    h0.congr_deriv (by simp)
  have h := hmin.hasDerivAt_eq_zero hd
  exact ⟨h, by linarith⟩

/-- §3.F. The trial function at `μ = me²/ħ²` satisfies `2T + W = 0`. -/
theorem virial_hydrogen (m e ħ : ℝ) (hħ : 0 < ħ) :
    2 * (ħ ^ 2 / (2 * m) * (m * e ^ 2 / ħ ^ 2) ^ 2) + -(e ^ 2 * (m * e ^ 2 / ħ ^ 2)) = 0 := by
  field_simp; ring

/-- §3.F. `-s(s+1) ≤ 1/4`, with equality only at `s = -1/2`: the constant of Hardy's inequality. -/
theorem hardy_extremal (s : ℝ) :
    -(s * (s + 1)) ≤ 1 / 4 ∧ (-(s * (s + 1)) = 1 / 4 ↔ s = -(1 / 2)) := by
  refine ⟨by nlinarith [sq_nonneg (s + 1 / 2)], ?_⟩
  constructor
  · intro h
    have : (s + 1 / 2) ^ 2 = 0 := by linarith
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    linarith
  · rintro rfl; norm_num

/-- §3.F. For `ψ = r^s`: `-(ψ'' + (2/r)ψ') = -s(s+1) r⁻² ψ`. -/
theorem hardy_power (s r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun y : ℝ => y ^ s) (s * r ^ (s - 1)) r ∧
    HasDerivAt (fun y : ℝ => s * y ^ (s - 1)) (s * ((s - 1) * r ^ (s - 1 - 1))) r ∧
    -(s * ((s - 1) * r ^ (s - 1 - 1)) + 2 / r * (s * r ^ (s - 1)))
      = -(s * (s + 1)) / r ^ 2 * r ^ s := by
  refine ⟨Real.hasDerivAt_rpow_const (Or.inl hr.ne'),
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul s, ?_⟩
  have e1 : r ^ (s - 1) = r ^ s / r := by rw [Real.rpow_sub_one hr.ne']
  have e2 : r ^ (s - 1 - 1) = r ^ s / r / r := by rw [Real.rpow_sub_one hr.ne', e1]
  rw [e2, e1]
  field_simp
  ring

/-! ## Counting bound states -/

/-- §3.F. `#{m : ν_m > 1} ≤ ∑ ν_m²`. -/
theorem birman_schwinger_count {ι : Type*} (s : Finset ι) (ν : ι → ℝ) :
    ((s.filter fun i => 1 < ν i).card : ℝ) ≤ ∑ i ∈ s, ν i ^ 2 := by
  calc ((s.filter fun i => 1 < ν i).card : ℝ) = ∑ i ∈ s.filter (fun i => 1 < ν i), (1 : ℝ) := by
        simp
    _ ≤ ∑ i ∈ s.filter (fun i => 1 < ν i), ν i ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have := (Finset.mem_filter.mp hi).2
        nlinarith
    _ ≤ ∑ i ∈ s, ν i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => sq_nonneg _

/-- §3.F. If `∑ ν_m² < 1`, no `ν_m` exceeds `1`: no bound state. -/
theorem no_bound_state_weak {ι : Type*} (s : Finset ι) (ν : ι → ℝ) (h : ∑ i ∈ s, ν i ^ 2 < 1) :
    (s.filter fun i => 1 < ν i).card = 0 := by
  have h1 := birman_schwinger_count s ν
  have : ((s.filter fun i => 1 < ν i).card : ℝ) < 1 := lt_of_le_of_lt h1 h
  exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)

/-- §3.F, the erratum. Four values `ν = 1.1` have `√(∑ν²) < 4`: the bound with a square root
fails. -/
theorem birman_schwinger_no_sqrt :
    ∃ ν : Fin 4 → ℝ, (∀ i, 1 < ν i) ∧ √(∑ i, ν i ^ 2) < 4 := by
  refine ⟨fun _ => 11 / 10, fun _ => by norm_num, ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]
  simp
  norm_num

open Matrix in
/-- §3.F, for matrices. If `(H₀ - W²)φ = λφ` and `R = (H₀ - λ)⁻¹`, then `v = Wφ` is fixed by
`K = W R W`. -/
theorem birman_schwinger_matrix {n : Type*} [Fintype n] [DecidableEq n] (H₀ W R : Matrix n n ℂ)
    (lam : ℂ) (φ : n → ℂ) (hR : R * (H₀ - lam • 1) = 1) (hφ : (H₀ - W * W) *ᵥ φ = lam • φ) :
    (W * R * W) *ᵥ (W *ᵥ φ) = W *ᵥ φ := by
  have h1 : (H₀ - lam • 1) *ᵥ φ = W *ᵥ (W *ᵥ φ) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    rw [Matrix.sub_mulVec] at hφ
    rw [← hφ]; abel
  have h3 : R *ᵥ ((H₀ - lam • 1) *ᵥ φ) = φ := by
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← h1, h3]

open Matrix in
/-- §3.F, for matrices. If `K v = v`, then `φ = R W v` satisfies `(H₀ - W²)φ = λφ`. -/
theorem birman_schwinger_converse {n : Type*} [Fintype n] [DecidableEq n]
    (H₀ W R : Matrix n n ℂ) (lam : ℂ) (v : n → ℂ) (hR : (H₀ - lam • 1) * R = 1)
    (hv : (W * R * W) *ᵥ v = v) :
    (H₀ - W * W) *ᵥ (R *ᵥ (W *ᵥ v)) = lam • (R *ᵥ (W *ᵥ v)) := by
  have h1 : (H₀ - lam • 1) *ᵥ (R *ᵥ (W *ᵥ v)) = W *ᵥ v := by
    rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
  have h2 : W *ᵥ (R *ᵥ (W *ᵥ v)) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact hv
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  have h4 : (W * W) *ᵥ (R *ᵥ (W *ᵥ v)) = W *ᵥ v := by rw [← Matrix.mulVec_mulVec, h2]
  rw [sub_eq_iff_eq_add] at h1
  rw [Matrix.sub_mulVec, h4, h1]; abel

/-! ## Scattering -/

/-- §4.D. `s^{-3/2}` is integrable on `(1, ∞)`, with integral `2`. -/
theorem cook_integrable :
    MeasureTheory.IntegrableOn (fun s : ℝ => s ^ (-(3 / 2) : ℝ)) (Set.Ioi 1) ∧
    ∫ s in Set.Ioi (1 : ℝ), s ^ (-(3 / 2) : ℝ) = 2 := by
  refine ⟨(integrableOn_Ioi_rpow_iff one_pos).mpr (by norm_num), ?_⟩
  rw [integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

/-- §4.C. `t^{-μ}` is integrable on `(1, ∞)` iff `μ > 1`. Mathlib's `integrableOn_Ioi_rpow_iff`. -/
theorem short_range_iff (μ : ℝ) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-μ)) (Set.Ioi 1) ↔ 1 < μ := by
  rw [integrableOn_Ioi_rpow_iff one_pos]
  constructor <;> intro h <;> linarith

/-- §4.C. `1/t` is not integrable on `(1, ∞)`. Mathlib's `not_integrableOn_Ioi_inv`. -/
theorem coulomb_not_integrable :
    ¬ MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioi 1) :=
  not_integrableOn_Ioi_inv

/-- §4.C. `∫₁ᵀ dt/t = log T`, which tends to infinity. -/
theorem coulomb_phase_log (T : ℝ) (hT : 1 ≤ T) :
    ∫ t in (1 : ℝ)..T, t⁻¹ = log T ∧ Filter.Tendsto log Filter.atTop Filter.atTop := by
  refine ⟨?_, Real.tendsto_log_atTop⟩
  rw [integral_inv (by
    rw [Set.uIcc_of_le hT]
    intro h0
    linarith [h0.1]), div_one]

/-- §4.E, step 1. `M ≤ C(a + vM)` and `Cv ≤ 1/2` give `M ≤ 2Ca`. -/
theorem bootstrap (M C a v : ℝ) (hM : 0 ≤ M) (h : M ≤ C * (a + v * M)) (hv : C * v ≤ 1 / 2) :
    M ≤ 2 * C * a := by
  nlinarith [mul_le_mul_of_nonneg_right hv hM]

section Cook
open NormedSpace
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- §4.D, in a Banach algebra. `d/dt (e^{tA} e^{tB}) = e^{tA}(A + B)e^{tB}`; with `A = iH`,
`B = -iH₀` this is `d/dt Ω_t = i e^{iHt} V e^{-iH₀t}`. -/
theorem cook_derivative (A B : 𝔸) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • A) * exp (s • B))
      (exp (t • A) * (A + B) * exp (t • B)) t := by
  have h := (hasDerivAt_exp_smul_const A t).mul (hasDerivAt_exp_smul_const' B t)
  exact h.congr_deriv (by noncomm_ring)

/-- §4.D, in a Banach algebra. `Ω_t - Ω_{t'} = ∫_{t'}^t e^{sA}(A + B)e^{sB} ds`. -/
theorem cook_integral (A B : 𝔸) (t t' : ℝ) :
    exp (t • A) * exp (t • B) - exp (t' • A) * exp (t' • B)
      = ∫ s in t'..t, exp (s • A) * (A + B) * exp (s • B) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hc : ∀ X : 𝔸, Continuous fun s : ℝ => exp (s • X) := fun X =>
    exp_continuous.comp (continuous_id.smul continuous_const)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => cook_derivative A B s)]
  exact (((hc A).mul continuous_const).mul (hc B)).intervalIntegrable _ _

end Cook

/-! ## Shells -/

/-- §2.H. `6 ∑_{k ≤ K} k² = K(K+1)(2K+1)`. -/
theorem shell_count (K : ℕ) :
    6 * ∑ k ∈ Finset.range (K + 1), k ^ 2 = K * (K + 1) * (2 * K + 1) := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- §2.H. `K³ ≤ 3 ∑_{k ≤ K} k² ≤ (K+1)³`: the shells `k ≤ K` hold about `K³/3` orbitals. -/
theorem shell_bracket (K : ℕ) :
    K ^ 3 ≤ 3 * ∑ k ∈ Finset.range (K + 1), k ^ 2 ∧
    3 * ∑ k ∈ Finset.range (K + 1), k ^ 2 ≤ (K + 1) ^ 3 := by
  have h := shell_count K
  constructor <;> nlinarith [Nat.zero_le (K ^ 2), Nat.zero_le K]

/-- §2.H. `∑_{k ≤ K} k² · (1/k²) = K`. -/
theorem shell_energy (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) : ℝ) = (K : ℝ) := by
  have : ∀ k ∈ Finset.Icc 1 K, (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) = 1 := by
    intro k hk
    have : (k : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hk).1
      positivity
    field_simp
  rw [Finset.sum_eq_card_nsmul this]
  simp

/-- §2.H. `Z² · Z^{1/3} = Z^{7/3} ≤ Z³` for `Z ≥ 1`. -/
theorem thomas_fermi_power (Z : ℝ) (hZ : 1 ≤ Z) :
    Z ^ 2 * Z ^ (1 / 3 : ℝ) = Z ^ (7 / 3 : ℝ) ∧ Z ^ (7 / 3 : ℝ) ≤ Z ^ 3 := by
  have hZ0 : 0 < Z := by linarith
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_add hZ0]; norm_num
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hZ (by norm_num)

/-- §2.H. For increasing levels `e_j`, the fermionic energy `∑_{j<N} e_j` is at least the
bosonic `N e₀`. -/
theorem fermi_above_bose (e : ℕ → ℝ) (he : Monotone e) (N : ℕ) :
    N * e 0 ≤ ∑ j ∈ Finset.range N, e j := by
  have : ∑ _j ∈ Finset.range N, e 0 ≤ ∑ j ∈ Finset.range N, e j :=
    Finset.sum_le_sum fun j _ => he (Nat.zero_le j)
  simpa using this

end Estimates

end QMSpectrum
