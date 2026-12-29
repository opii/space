/-
Quantum mechanics by examples, one particle (lesson `qm_examples_one_particle`; Gustafson & Sigal,
book chapters 2 and 6–9). Every statement names the section of the lesson it checks.

* **§1 Units.** `hbar_eV`, `kinetic_constant`, `hc_value`.
* **§2 Free motion and the box.** The spreading packet (`packet_modulus`, `packetWidth_doubles`,
  `packetWidth_ballistic`, `packet_below_dispersive`, `packet_times`, `packet_velocity`); the box
  (`box_constant`, `box_numbers`, `box_uncertainty`).
* **§3 The oscillator and hydrogen.** The molecule CO (`co_numbers`, `oscillator_turning_point`,
  `co_amplitude`, `co_boltzmann`); hydrogen and deuterium (`rydberg_wavelength`, `hydrogen_lines`,
  `isotope_shift`).
* **§4 Trial states and a nucleus.** A Gaussian for hydrogen (`gaussian_trial_min`,
  `gaussian_trial_numbers`); the spherical well and the deuteron (`well3d_binds_iff`,
  `well3d_critical_depth`, `deuteron_numbers`, `deuteron_depth`).
* **§5 Steps and barriers.** The step (`step_double`); tunnelling (`barrier_amplitude`,
  `barrier_transmission`, `barrier_factor_ge_one`, `barrier_thick`, `barrier_numbers`, `stm_decay`);
  resonances above the barrier (`barrier_above_transmission`, `barrier_resonance`,
  `barrier_resonance_energy`, `resonance_numbers`, `barrier_between`).
* **§6 A magnetic field.** Landau levels (`cyclotron_numbers`, `landau_numbers`,
  `hall_resistance`); the flux through a ring (`flux_numbers`, `ring_ground`, `ring_period`).
* **§7 The comb of Kronig and Penney.** `comb_determinant`, `comb_edges`, `comb_band_tops`,
  `comb_second_band_bottom`, `comb_band_narrow`, `comb_numbers`, `comb_first_edge`.
-/
import Mathlib
import SpaceLean.QMSpectrum
import SpaceLean.QMFoundations

namespace QMExamplesOne

open Real

/-! ## Helpers: bounds for `π²`, for square roots and for the exponential -/

/-- `π²` from six decimals of `π`. -/
private lemma pi_sq_bounds : (9.8696 : ℝ) < π ^ 2 ∧ π ^ 2 < (9.869607 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor <;> nlinarith

private lemma sqrt_three_bounds : (1.73205 : ℝ) < √3 ∧ √3 < (1.73206 : ℝ) := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Taylor bounds of the exponential on `[0, 1]`: four terms from below, a fifth with the
constant `1/100` from above. -/
private lemma exp_bounds {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x ∧
      Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  constructor
  · have h := Real.sum_le_exp_of_nonneg h0 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  · have h := Real.exp_bound' h0 h1 (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith

/-! ## §1.B: the box of units -/

/-- **§1.B, the box of units.** `ħ = h/(2π)` in electronvolt seconds is `h/(2πe)`: between
`6.58211·10⁻¹⁶` and `6.58213·10⁻¹⁶` (the powers of ten are left out). -/
theorem hbar_eV :
    (6.58211 : ℝ) < 6.62607015 / (2 * π * 1.602176634) * 10 ∧
      6.62607015 / (2 * π * 1.602176634) * 10 < (6.58213 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 2 * π * 1.602176634 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
    nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith

/-- **§1.B.** The constant of every kinetic energy of an electron, `ħ²/(2mₑ) = h²/(8π²mₑ)`, in
electronvolts times square nanometres: between `0.0380998` and `0.0380999`. -/
theorem kinetic_constant :
    (0.0380998 : ℝ) < 6.62607015 ^ 2 / (8 * π ^ 2 * 9.10938 * 1.602176634) ∧
      6.62607015 ^ 2 / (8 * π ^ 2 * 9.10938 * 1.602176634) < (0.0380999 : ℝ) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have hpos : (0 : ℝ) < 8 * π ^ 2 * 9.10938 * 1.602176634 := by positivity
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_iff₀ hpos]
    nlinarith

/-- **§1.B.** `hc` in electronvolts times nanometres: between `1239.841` and `1239.843`. -/
theorem hc_value :
    (1239.841 : ℝ) < 6.62607015 * 2.99792458 / 1.602176634 * 100 ∧
      6.62607015 * 2.99792458 / 1.602176634 * 100 < (1239.843 : ℝ) := by
  constructor <;> norm_num

/-! ## §2.A, Example 1: the spreading packet -/

/-- **§2.A, Example 1: the density of the packet.** With the complex width `σ₀²(1 + is)`,
`s = t/τ`, the square of the modulus of `e^{-x²/(4σ₀²(1+is))}` is the Gaussian
`e^{-x²/(2σ₀²(1+s²))}` of variance `σ₀²(1 + s²)`, and `|1 + is| = √(1 + s²)`. -/
theorem packet_modulus (σ₀ s x : ℝ) (hσ : σ₀ ≠ 0) :
    ‖Complex.exp (-(x : ℂ) ^ 2 / (4 * σ₀ ^ 2 * (1 + s * Complex.I)))‖ ^ 2
        = Real.exp (-(x ^ 2 / (2 * (σ₀ ^ 2 * (1 + s ^ 2))))) ∧
      ‖(1 + s * Complex.I : ℂ)‖ = √(1 + s ^ 2) := by
  have hs : (0 : ℝ) < 1 + s ^ 2 := by positivity
  constructor
  · have key : -(x : ℂ) ^ 2 / (4 * σ₀ ^ 2 * (1 + s * Complex.I))
        = ((-(x ^ 2 / (4 * σ₀ ^ 2 * (1 + s ^ 2))) : ℝ) : ℂ) * (1 - s * Complex.I) := by
      have hσ' : (σ₀ : ℂ) ≠ 0 := by exact_mod_cast hσ
      have hs' : (1 + (s : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hs.ne'
      have hne : (1 + s * Complex.I : ℂ) ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
      push_cast
      field_simp
      linear_combination (-(x : ℂ) ^ 2 * (s : ℂ) ^ 2) * Complex.I_sq
    rw [Complex.norm_exp, key, ← Real.exp_natCast_mul]
    congr 1
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
    push_cast
    field_simp
    ring
  · have h : (1 + s * Complex.I : ℂ) = ((1 : ℝ) : ℂ) + ((s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.norm_add_mul_I]
    norm_num

/-- The width of the packet at the time `t`: `σ(t) = σ₀ √(1 + (t/τ)²)`, with `τ = 2mσ₀²/ħ`. -/
noncomputable def packetWidth (σ₀ τ t : ℝ) : ℝ := σ₀ * √(1 + (t / τ) ^ 2)

/-- **§2.A, Example 1.** The width starts at `σ₀` and is exactly `2σ₀` at the time `√3 τ`. -/
theorem packetWidth_doubles {σ₀ τ : ℝ} (hτ : τ ≠ 0) :
    packetWidth σ₀ τ 0 = σ₀ ∧ packetWidth σ₀ τ (√3 * τ) = 2 * σ₀ := by
  unfold packetWidth
  constructor
  · simp
  · rw [mul_div_assoc, div_self hτ, mul_one, Real.sq_sqrt (by norm_num),
      show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring

/-- **§2.A, Example 1: late times are ballistic.** For `t ≥ 0` the width lies between
`Δv·t` and `σ₀ + Δv·t`, where `Δv = σ₀/τ = ħ/(2mσ₀)` is the spread of the velocities. -/
theorem packetWidth_ballistic {σ₀ τ t : ℝ} (hσ : 0 < σ₀) (hτ : 0 < τ) (ht : 0 ≤ t) :
    σ₀ / τ * t ≤ packetWidth σ₀ τ t ∧ packetWidth σ₀ τ t ≤ σ₀ + σ₀ / τ * t := by
  unfold packetWidth
  have hs : 0 ≤ t / τ := div_nonneg ht hτ.le
  have e : σ₀ / τ * t = σ₀ * (t / τ) := by ring
  rw [e]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hσ.le
    apply Real.le_sqrt_of_sq_le
    linarith
  · have h : √(1 + (t / τ) ^ 2) ≤ 1 + t / τ := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    nlinarith

/-- **§2.A, Example 1, sanity check.** The height of the peak, `1/(√(2π)σ₀√(1+s²))`, stays below
the dispersive bound `1/(√(2π)σ₀ s)` and comes back to it: the difference of `1/s` and
`1/√(1+s²)` is at most `1/(2s³)`. -/
theorem packet_below_dispersive {s : ℝ} (hs : 0 < s) :
    1 / √(1 + s ^ 2) < 1 / s ∧ 1 / s - 1 / √(1 + s ^ 2) ≤ 1 / (2 * s ^ 3) := by
  have hr2 : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
  have hsr : s < √(1 + s ^ 2) := by
    rw [Real.lt_sqrt hs.le]
    linarith
  set r := √(1 + s ^ 2) with hr
  have hr0 : 0 < r := hs.trans hsr
  constructor
  · exact one_div_lt_one_div_of_lt hs hsr
  · have h1 : (r - 2 * s ^ 2 * (r - s)) * (r + s) = 1 - s ^ 2 + r * s := by
      have : (r - 2 * s ^ 2 * (r - s)) * (r + s) = r ^ 2 + r * s - 2 * s ^ 2 * (r ^ 2 - s ^ 2) := by
        ring
      rw [this, hr2]
      ring
    have h2 : 0 < (r - 2 * s ^ 2 * (r - s)) * (r + s) := by
      rw [h1]
      nlinarith [mul_pos hs (sub_pos.2 hsr)]
    have h3 : 0 < r - 2 * s ^ 2 * (r - s) := by
      by_contra hneg
      nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hneg)) (add_pos hr0 hs).le]
    rw [div_sub_div _ _ hs.ne' hr0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hs h3]

/-- **§2.A, Example 1, the numbers.** With `τ = 2mσ₀²/ħ = 4πmσ₀²/h`: an electron in `0.1 nm` has
`τ` between `1.7275` and `1.7277` (times `10⁻¹⁶ s`) and doubles its width after `√3 τ`, between
`2.9922` and `2.9924`; a grain of one microgram in one micrometre has `τ` between `1.8965` and
`1.8966` (times `10¹³ s`), and `√3 τ` is between `1.0408` and `1.0410` million Julian years. -/
theorem packet_times :
    ((1.7275 : ℝ) < 4 * π * 9.10938 / 6.62607015 / 10 ∧
      4 * π * 9.10938 / 6.62607015 / 10 < (1.7277 : ℝ)) ∧
    ((2.9922 : ℝ) < √3 * (4 * π * 9.10938 / 6.62607015 / 10) ∧
      √3 * (4 * π * 9.10938 / 6.62607015 / 10) < (2.9924 : ℝ)) ∧
    ((1.8965 : ℝ) < 4 * π / 6.62607015 ∧ 4 * π / 6.62607015 < (1.8966 : ℝ)) ∧
    ((1.0408 : ℝ) < √3 * (4 * π / 6.62607015) / 3.15576 ∧
      √3 * (4 * π / 6.62607015) / 3.15576 < (1.0410 : ℝ)) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  obtain ⟨s1, s2⟩ := sqrt_three_bounds
  have a1 : (1.72759 : ℝ) < 4 * π * 9.10938 / 6.62607015 / 10 := by
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by norm_num)]
    nlinarith
  have a2 : 4 * π * 9.10938 / 6.62607015 / 10 < (1.72760 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    nlinarith
  have b1 : (1.8965 : ℝ) < 4 * π / 6.62607015 := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  have b2 : 4 * π / 6.62607015 < (1.8966 : ℝ) := by
    rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨b1, b2⟩, ⟨?_, ?_⟩⟩
  · exact lt_trans (by norm_num) (mul_lt_mul'' s1 a1 (by norm_num) (by norm_num))
  · exact lt_trans (mul_lt_mul'' s2 a2 (by positivity) (by positivity)) (by norm_num)
  · rw [lt_div_iff₀ (by norm_num)]
    exact lt_trans (by norm_num) (mul_lt_mul'' s1 b1 (by norm_num) (by norm_num))
  · rw [div_lt_iff₀ (by norm_num)]
    exact lt_trans (mul_lt_mul'' s2 b2 (by positivity) (by positivity)) (by norm_num)

/-- **§2.A, Example 1.** The spread of the velocities of the electron, `ħ/(2mσ₀) = h/(4πmσ₀)`:
between `5.7883` and `5.7885` (times `10⁵ m/s`). -/
theorem packet_velocity :
    (5.7883 : ℝ) < 6.62607015 / (4 * π * 9.10938) * 100 ∧
      6.62607015 / (4 * π * 9.10938) * 100 < (5.7885 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 4 * π * 9.10938 := by positivity
  constructor
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
    nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith

/-! ## §2.B, Example 2: the box and the quantum well -/

/-- **§2.B, Example 2.** With `ħ = h/(2π)` the constant of the box is free of `π`:
`π²ħ²/(2m) = h²/(8m)`. -/
theorem box_constant (h m : ℝ) (hm : m ≠ 0) :
    π ^ 2 * (h / (2 * π)) ^ 2 / (2 * m) = h ^ 2 / (8 * m) := by
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **§2.B, Example 2, the numbers.** `h²/(8mₑ)` is between `0.376030` and `0.376031 eV nm²`;
in a box of `1 nm` the gap `E₂ - E₁ = 3E₁` is between `1.12809` and `1.12810 eV` and its
wavelength `8mₑcL²/(3h)` between `1099.06` and `1099.07 nm`; with the mass `0.067 mₑ` and
`L = 10 nm`: `E₁` between `56.12` and `56.13 meV`, the gap between `168.37` and `168.38 meV`, the
wavelength between `7.363` and `7.364 μm`. -/
theorem box_numbers :
    ((0.376030 : ℝ) < 6.62607015 ^ 2 / (8 * 9.10938 * 1.602176634) ∧
      6.62607015 ^ 2 / (8 * 9.10938 * 1.602176634) < (0.376031 : ℝ)) ∧
    ((1.12809 : ℝ) < (2 ^ 2 - 1 ^ 2) * (6.62607015 ^ 2 / (8 * 9.10938 * 1.602176634)) ∧
      (2 ^ 2 - 1 ^ 2) * (6.62607015 ^ 2 / (8 * 9.10938 * 1.602176634)) < (1.12810 : ℝ)) ∧
    ((1099.06 : ℝ) < 8 * 9.10938 * 2.99792458 / (3 * 6.62607015) * 100 ∧
      8 * 9.10938 * 2.99792458 / (3 * 6.62607015) * 100 < (1099.07 : ℝ)) ∧
    ((56.12 : ℝ) < 6.62607015 ^ 2 / (8 * (0.067 * 9.10938) * 1.602176634) * 10 ∧
      6.62607015 ^ 2 / (8 * (0.067 * 9.10938) * 1.602176634) * 10 < (56.13 : ℝ)) ∧
    ((168.37 : ℝ) < 3 * (6.62607015 ^ 2 / (8 * (0.067 * 9.10938) * 1.602176634) * 10) ∧
      3 * (6.62607015 ^ 2 / (8 * (0.067 * 9.10938) * 1.602176634) * 10) < (168.38 : ℝ)) ∧
    ((7.363 : ℝ) < 8 * (0.067 * 9.10938) * 2.99792458 / (3 * 6.62607015) * 10 ∧
      8 * (0.067 * 9.10938) * 2.99792458 / (3 * 6.62607015) * 10 < (7.364 : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

/-- **§2.B, Example 2, sanity check.** In the ground state of the box
`(Δx)² = L²(1/12 - 1/(2π²))` and `Δp = πħ/L`, so `(Δx Δp)² = ħ²(π²/12 - 1/2)`; the number
`π²/12 - 1/2` is above `1/4`, and its root is between `0.567` and `0.568`: above Heisenberg's
`1/2`. -/
theorem box_uncertainty (L ħ : ℝ) (hL : L ≠ 0) :
    L ^ 2 * (1 / 12 - 1 / (2 * π ^ 2)) * (π * ħ / L) ^ 2 = ħ ^ 2 * (π ^ 2 / 12 - 1 / 2) ∧
      (1 : ℝ) / 4 < π ^ 2 / 12 - 1 / 2 ∧
      (0.567 : ℝ) < √(π ^ 2 / 12 - 1 / 2) ∧ √(π ^ 2 / 12 - 1 / 2) < (0.568 : ℝ) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  refine ⟨?_, by linarith, ?_, ?_⟩
  · have := Real.pi_ne_zero
    field_simp
  · rw [Real.lt_sqrt (by norm_num)]
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    linarith

/-! ## §3.A, Example 3: the oscillator and the molecule CO -/

/-- **§3.A, Example 3, the numbers.** The quantum `ħω = hcν̃` of the band `2143.27 cm⁻¹` is
between `0.26573` and `0.26574 eV`; the reduced mass of carbon 12 and oxygen 16 is between
`6.8562` and `6.8563 u`; the force constant `μ(2πcν̃)²` is between `1855` and `1856 N/m`. -/
theorem co_numbers :
    ((0.26573 : ℝ) < 6.62607015 * 2.99792458 / 1.602176634 * 2143.27 / 100000 ∧
      6.62607015 * 2.99792458 / 1.602176634 * 2143.27 / 100000 < (0.26574 : ℝ)) ∧
    ((6.8562 : ℝ) < 12 * 15.99491462 / (12 + 15.99491462) ∧
      12 * 15.99491462 / (12 + 15.99491462) < (6.8563 : ℝ)) ∧
    ((1855 : ℝ) < 4 * π ^ 2 * (2.99792458 * 2143.27) ^ 2 * (6.856209 * 1.66053907) / 10 ^ 7 ∧
      4 * π ^ 2 * (2.99792458 * 2143.27) ^ 2 * (6.856209 * 1.66053907) / 10 ^ 7 < (1856 : ℝ)) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

/-- **§3.A, Example 3.** The length `x₀ = √(ħ/(μω))` is the classical turning point of the
ground state: there the potential energy `μω²x₀²/2` equals the whole energy `ħω/2`. -/
theorem oscillator_turning_point {ħ μ ω : ℝ} (hħ : 0 < ħ) (hμ : 0 < μ) (hω : 0 < ω) :
    1 / 2 * μ * ω ^ 2 * √(ħ / (μ * ω)) ^ 2 = ħ * ω / 2 := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- **§3.A, Example 3, the amplitude.** `x₀² = ħ/(μω) = h/(4π²cν̃μ)` in square ångströms; its
root is between `0.04789` and `0.04791 Å`, between `4.24 %` and `4.25 %` of the bond
`1.128323 Å`. -/
theorem co_amplitude :
    (0.04789 : ℝ)
        < √(6.62607015 / (4 * π ^ 2 * 2.99792458 * 2143.27 * 6.856209 * 1.66053907) * 1000) ∧
      √(6.62607015 / (4 * π ^ 2 * 2.99792458 * 2143.27 * 6.856209 * 1.66053907) * 1000)
        < (0.04791 : ℝ) ∧
      (0.0424 : ℝ)
        < √(6.62607015 / (4 * π ^ 2 * 2.99792458 * 2143.27 * 6.856209 * 1.66053907) * 1000)
            / 1.128323 ∧
      √(6.62607015 / (4 * π ^ 2 * 2.99792458 * 2143.27 * 6.856209 * 1.66053907) * 1000)
            / 1.128323 < (0.0425 : ℝ) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have hpos : (0 : ℝ) < 4 * π ^ 2 * 2.99792458 * 2143.27 * 6.856209 * 1.66053907 := by positivity
  have lo : (0.04789 : ℝ) ^ 2
      < 6.62607015 / (4 * π ^ 2 * 2.99792458 * 2143.27 * 6.856209 * 1.66053907) * 1000 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
    nlinarith
  have hi : 6.62607015 / (4 * π ^ 2 * 2.99792458 * 2143.27 * 6.856209 * 1.66053907) * 1000
      < (0.04791 : ℝ) ^ 2 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith
  have l1 := (Real.lt_sqrt (by norm_num)).2 lo
  have l2 := (Real.sqrt_lt' (by norm_num)).2 hi
  refine ⟨l1, l2, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    exact lt_trans (by norm_num) l1
  · rw [div_lt_iff₀ (by norm_num)]
    exact lt_trans l2 (by norm_num)

/-- **§3.A, Example 3, the Boltzmann factor.** At `300 K` the ratio `x = hcν̃/(k_B T)` is between
`10.2789` and `10.2790`, and `e^{-x}` between `3.43·10⁻⁵` and `3.44·10⁻⁵`. -/
theorem co_boltzmann :
    ((10.2789 : ℝ) < 6.62607015 * 2.99792458 * 2143.27 / (1.380649 * 300) / 10 ∧
      6.62607015 * 2.99792458 * 2143.27 / (1.380649 * 300) / 10 < (10.2790 : ℝ)) ∧
    (3.43e-5 : ℝ) < Real.exp (-(6.62607015 * 2.99792458 * 2143.27 / (1.380649 * 300) / 10)) ∧
      Real.exp (-(6.62607015 * 2.99792458 * 2143.27 / (1.380649 * 300) / 10)) < (3.44e-5 : ℝ) := by
  have hx1 : (10.2789 : ℝ) < 6.62607015 * 2.99792458 * 2143.27 / (1.380649 * 300) / 10 := by
    norm_num
  have hx2 : 6.62607015 * 2.99792458 * 2143.27 / (1.380649 * 300) / 10 < (10.2790 : ℝ) := by
    norm_num
  set x : ℝ := 6.62607015 * 2.99792458 * 2143.27 / (1.380649 * 300) / 10 with hx
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have e10 : Real.exp 10 = Real.exp 1 ^ 10 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have p1 : (2.7182818283 : ℝ) ^ 10 < Real.exp 1 ^ 10 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have p2 : Real.exp 1 ^ 10 < (2.7182818286 : ℝ) ^ 10 :=
    pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num)
  obtain ⟨t1, -⟩ := exp_bounds (x := 0.2789) (by norm_num) (by norm_num)
  obtain ⟨-, t2⟩ := exp_bounds (x := 0.2790) (by norm_num) (by norm_num)
  -- the exponential of `x` between `29069.8` and `29154.5`
  have lower : (29100 : ℝ) < Real.exp x := by
    have : Real.exp (10 + 0.2789) < Real.exp x := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_add, e10] at this
    have h3 : (2.7182818283 : ℝ) ^ 10 * (1 + 0.2789 + 0.2789 ^ 2 / 2 + 0.2789 ^ 3 / 6
        + 0.2789 ^ 4 / 24) ≤ Real.exp 1 ^ 10 * Real.exp 0.2789 :=
      mul_le_mul p1.le t1 (by norm_num) (by positivity)
    have h4 : (29100 : ℝ) < (2.7182818283 : ℝ) ^ 10 * (1 + 0.2789 + 0.2789 ^ 2 / 2
        + 0.2789 ^ 3 / 6 + 0.2789 ^ 4 / 24) := by norm_num
    exact (h4.trans_le h3).trans this
  have upper : Real.exp x < (29120 : ℝ) := by
    have : Real.exp x < Real.exp (10 + 0.2790) := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_add, e10] at this
    have h3 : Real.exp 1 ^ 10 * Real.exp 0.2790 ≤ (2.7182818286 : ℝ) ^ 10 * (1 + 0.2790
        + 0.2790 ^ 2 / 2 + 0.2790 ^ 3 / 6 + 0.2790 ^ 4 / 24 + 0.2790 ^ 5 / 100) :=
      mul_le_mul p2.le t2 (Real.exp_pos _).le (by norm_num)
    have h4 : (2.7182818286 : ℝ) ^ 10 * (1 + 0.2790 + 0.2790 ^ 2 / 2 + 0.2790 ^ 3 / 6
        + 0.2790 ^ 4 / 24 + 0.2790 ^ 5 / 100) < (29120 : ℝ) := by norm_num
    exact (this.trans_le h3).trans h4
  have hpos : 0 < Real.exp x := Real.exp_pos x
  refine ⟨⟨hx1, hx2⟩, ?_, ?_⟩
  · rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) hpos]
    exact upper.trans (by norm_num)
  · rw [Real.exp_neg, inv_lt_comm₀ hpos (by norm_num)]
    exact lt_trans (by norm_num) lower

/-! ## §3.B, Example 4: hydrogen and deuterium -/

/-- **§3.B, Example 4.** With the Rydberg constant `R∞/(1 + r)` of a nucleus of mass ratio
`r = mₑ/M`, the wavelength of a line is the one of an infinitely heavy nucleus times `1 + r`. -/
theorem rydberg_wavelength (R r q : ℝ) (hR : R ≠ 0) (hq : q ≠ 0) (hr : 1 + r ≠ 0) :
    1 / (R / (1 + r) * q) = (1 + r) * (1 / (R * q)) := by
  field_simp

/-- **§3.B, Example 4, the lines.** With `R∞ = 10973731.57 m⁻¹`, `mₑ/m_p = 9.10938/16726.2` and
`mₑ/m_d = 9.10938/33435.8`: Lyman α between `121.568` and `121.569 nm`, Balmer α of hydrogen
between `656.469` and `656.470 nm`, of deuterium between `656.290` and `656.292 nm` (vacuum). -/
theorem hydrogen_lines :
    ((121.568 : ℝ) < (1 + 9.10938 / 16726.2) * (1 / (10973731.57 * (3 / 4))) * 10 ^ 9 ∧
      (1 + 9.10938 / 16726.2) * (1 / (10973731.57 * (3 / 4))) * 10 ^ 9 < (121.569 : ℝ)) ∧
    ((656.469 : ℝ) < (1 + 9.10938 / 16726.2) * (1 / (10973731.57 * (5 / 36))) * 10 ^ 9 ∧
      (1 + 9.10938 / 16726.2) * (1 / (10973731.57 * (5 / 36))) * 10 ^ 9 < (656.470 : ℝ)) ∧
    ((656.290 : ℝ) < (1 + 9.10938 / 33435.8) * (1 / (10973731.57 * (5 / 36))) * 10 ^ 9 ∧
      (1 + 9.10938 / 33435.8) * (1 / (10973731.57 * (5 / 36))) * 10 ^ 9 < (656.292 : ℝ)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

/-- **§3.B, Example 4, the isotope shift.** The lines of two isotopes differ by the wavelength
of the infinitely heavy nucleus times the difference of the two mass ratios; for Balmer α of
hydrogen and deuterium that is between `0.1785` and `0.1787 nm`. -/
theorem isotope_shift (lam rH rD : ℝ) :
    (1 + rH) * lam - (1 + rD) * lam = lam * (rH - rD) ∧
      (0.1785 : ℝ) < 1 / (10973731.57 * (5 / 36)) * 10 ^ 9 * (9.10938 / 16726.2 - 9.10938 / 33435.8) ∧
      1 / (10973731.57 * (5 / 36)) * 10 ^ 9 * (9.10938 / 16726.2 - 9.10938 / 33435.8)
        < (0.1787 : ℝ) := by
  refine ⟨by ring, by norm_num, by norm_num⟩

/-! ## §4.A, Example 5: a Gaussian trial function for hydrogen -/

/-- **§4.A, Example 5.** In atomic units the Gaussian `e^{-βr²}` has the energy
`E(β) = 3β/2 - 2√(2β/π)` in the field of a proton. Its least value is `-4/(3π)`, taken at
`β = 8/(9π)`, where the kinetic energy `3β/2` equals `4/(3π)`, minus the energy (the virial
relation). -/
theorem gaussian_trial_min {β : ℝ} (hβ : 0 ≤ β) :
    -(4 / (3 * π)) ≤ 3 / 2 * β - 2 * √(2 * β / π) ∧
      3 / 2 * (8 / (9 * π)) - 2 * √(2 * (8 / (9 * π)) / π) = -(4 / (3 * π)) ∧
      3 / 2 * (8 / (9 * π)) = 4 / (3 * π) := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · have hu : √(2 * β / π) ^ 2 = 2 * β / π := Real.sq_sqrt (by positivity)
    generalize √(2 * β / π) = u at hu
    have hβu : β = π * u ^ 2 / 2 := by
      rw [hu]
      field_simp
    have key : 3 / 2 * β - 2 * u + 4 / (3 * π) = 3 * π / 4 * (u - 4 / (3 * π)) ^ 2 := by
      rw [hβu]
      field_simp
      ring
    have : 0 ≤ 3 * π / 4 * (u - 4 / (3 * π)) ^ 2 := by positivity
    linarith
  · have h : 2 * (8 / (9 * π)) / π = (4 / (3 * π)) ^ 2 := by
      field_simp
      ring
    rw [h, Real.sqrt_sq (by positivity)]
    field_simp
    ring
  · field_simp
    ring

/-- **§4.A, Example 5, the numbers.** `-4/(3π)` is between `-0.42442` and `-0.42441` hartree,
that is between `-11.549` and `-11.548 eV`; it is between `84.88 %` and `84.89 %` of the true
`-1/2`, and above it, as Ritz's bound demands. -/
theorem gaussian_trial_numbers :
    ((-0.42442 : ℝ) < -(4 / (3 * π)) ∧ -(4 / (3 * π)) < (-0.42441 : ℝ)) ∧
    ((-11.549 : ℝ) < -(4 / (3 * π)) * 27.2114 ∧ -(4 / (3 * π)) * 27.2114 < (-11.548 : ℝ)) ∧
    ((0.8488 : ℝ) < 4 / (3 * π) / (1 / 2) ∧ 4 / (3 * π) / (1 / 2) < (0.8489 : ℝ)) ∧
    (-(1 / 2) : ℝ) < -(4 / (3 * π)) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hpos : (0 : ℝ) < 3 * π := by positivity
  have a1 : (0.424413 : ℝ) < 4 / (3 * π) := by
    rw [lt_div_iff₀ hpos]
    nlinarith
  have a2 : 4 / (3 * π) < (0.424414 : ℝ) := by
    rw [div_lt_iff₀ hpos]
    nlinarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨?_, ?_⟩, by linarith⟩
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

/-! ## §4.B, Example 6: a square well in space and the deuteron -/

/-- **§4.B, Example 6: a well in space binds only above a threshold.** With `z = ka`,
`z₀ = a√(2μV₀)/ħ` and `κa = √(z₀² - z²)`, an s-state is a solution `0 < z < z₀` of
`z cos z + κa sin z = 0` (that is `k cot ka = -κ`). There is one exactly when `z₀ > π/2`
(for the existence: the intermediate value theorem on `[π/2, min(z₀, π)]`). -/
theorem well3d_binds_iff {z₀ : ℝ} (h : 0 < z₀) :
    (∃ z, 0 < z ∧ z < z₀ ∧
      z * cos z + sin z * √(z₀ ^ 2 - z ^ 2) = 0) ↔ π / 2 < z₀ := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨z, hz0, hzz, hz⟩
    by_contra hle
    have hzpi : z < π / 2 := lt_of_lt_of_le hzz (not_lt.1 hle)
    have hcos : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith, hzpi⟩
    have hsin : 0 < sin z := sin_pos_of_pos_of_lt_pi hz0 (by linarith)
    have hsq : 0 ≤ √(z₀ ^ 2 - z ^ 2) := Real.sqrt_nonneg _
    nlinarith [mul_pos hz0 hcos, mul_nonneg hsin.le hsq]
  · intro hz₀
    set c := min z₀ π with hc
    have hc1 : π / 2 < c := lt_min hz₀ (by linarith)
    have hcpi : c ≤ π := min_le_right _ _
    have hcz : c ≤ z₀ := min_le_left _ _
    let g : ℝ → ℝ := fun z => z * cos z + sin z * √(z₀ ^ 2 - z ^ 2)
    have hg : ContinuousOn g (Set.Icc (π / 2) c) := by
      apply Continuous.continuousOn
      fun_prop
    have hg0 : g (π / 2) = √(z₀ ^ 2 - (π / 2) ^ 2) := by simp [g]
    have hg0pos : 0 < g (π / 2) := by
      rw [hg0]
      apply Real.sqrt_pos.2
      nlinarith
    have hgc : g c = c * cos c := by
      have : sin c * √(z₀ ^ 2 - c ^ 2) = 0 := by
        rcases min_choice z₀ π with h' | h'
        · rw [← hc] at h'; rw [h']; simp
        · rw [← hc] at h'; rw [h']; simp
      simp [g, this]
    have hcos : cos c < 0 := cos_neg_of_pi_div_two_lt_of_lt hc1 (by linarith)
    have hgcneg : g c < 0 := by
      rw [hgc]
      exact mul_neg_of_pos_of_neg (by linarith) hcos
    have hmem : (0 : ℝ) ∈ Set.Ioo (g c) (g (π / 2)) := ⟨hgcneg, hg0pos⟩
    obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := intermediate_value_Ioo' hc1.le hg hmem
    exact ⟨z, by linarith, lt_of_lt_of_le hz2 hcz, hz⟩

/-- **§4.B, Example 6.** In terms of the depth: `z₀² = 2μV₀a²/ħ²` exceeds `(π/2)²` exactly when
`V₀a² > π²ħ²/(8μ)`. -/
theorem well3d_critical_depth {μ ħ V a : ℝ} (hμ : 0 < μ) (hħ : 0 < ħ) :
    (π / 2) ^ 2 < 2 * μ * V * a ^ 2 / ħ ^ 2 ↔ π ^ 2 * ħ ^ 2 / (8 * μ) < V * a ^ 2 := by
  rw [lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- **§4.B, Example 6, the deuteron.** `ħ²/(2μ)` of a proton and a neutron is between `41.47` and
`41.48 MeV fm²`; for the radius `2 fm` the critical depth `π²ħ²/(8μa²)` is between `25.58` and
`25.59 MeV`; and for the depth `36.57 MeV` the number `z₀² = V₀a²/(ħ²/2μ)` lies between `(π/2)²`
and `π²`: one s-state, and no state with a node. -/
theorem deuteron_numbers :
    ((41.47 : ℝ) < 6.62607015 ^ 2 * (1.67262 + 1.67493)
          / (8 * π ^ 2 * 1.67262 * 1.67493 * 1.602176634) * 100 ∧
      6.62607015 ^ 2 * (1.67262 + 1.67493)
          / (8 * π ^ 2 * 1.67262 * 1.67493 * 1.602176634) * 100 < (41.48 : ℝ)) ∧
    ((25.58 : ℝ) < π ^ 2 * 41.471 / (4 * 2 ^ 2) ∧ π ^ 2 * 41.471 / (4 * 2 ^ 2) < (25.59 : ℝ)) ∧
    ((π / 2) ^ 2 < 36.57 * 2 ^ 2 / 41.471 ∧ 36.57 * 2 ^ 2 / 41.471 < π ^ 2) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have hpos : (0 : ℝ) < 8 * π ^ 2 * 1.67262 * 1.67493 * 1.602176634 := by positivity
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [div_mul_eq_mul_div, lt_div_iff₀ hpos]
    nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

/-- **§4.B, Example 6: the depth that binds the deuteron.** With `κa = 2√(2.2246/41.471)` (the
measured binding energy, the radius `2 fm`) the matching condition `z cos z + κa sin z = 0` has a
solution `z = ka` between `1.8199` and `1.8202`, and the depth `V₀ = E_b + (ħ²/2μ)z²/a²` that
belongs to it lies between `36.56` and `36.58 MeV` (Taylor bounds for the sine and the cosine,
then the intermediate value theorem). -/
theorem deuteron_depth :
    ∃ z : ℝ, 1.8199 < z ∧ z < 1.8202 ∧ z * cos z + 2 * √(2.2246 / 41.471) * sin z = 0 ∧
      (36.56 : ℝ) < 2.2246 + 41.471 * z ^ 2 / 2 ^ 2 ∧
      2.2246 + 41.471 * z ^ 2 / 2 ^ 2 < (36.58 : ℝ) := by
  have hπ1 := Real.pi_gt_d6
  have η1 : (0.463215 : ℝ) < 2 * √(2.2246 / 41.471) := by
    have : (0.2316075 : ℝ) < √(2.2246 / 41.471) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have η2 : 2 * √(2.2246 / 41.471) < (0.463217 : ℝ) := by
    have : √(2.2246 / 41.471) < (0.2316085 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  set η := 2 * √(2.2246 / 41.471) with hη
  have cA : (-0.246536 : ℝ) < cos 1.8199 := by
    have h := Real.sum_lt_cos (x := (1.8199 : ℝ)) (by norm_num) (n := 8) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have sA : (0.969133 : ℝ) < sin 1.8199 := by
    have h := Real.sum_lt_sin_of_pos (x := (1.8199 : ℝ)) (by norm_num) (n := 8) (by decide)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have cB : cos 1.8202 < (-0.246825 : ℝ) := by
    have h := Real.cos_lt_sum (x := (1.8202 : ℝ)) (by norm_num) (n := 7) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have sB : sin 1.8202 < (0.969061 : ℝ) := by
    have h := Real.sin_lt_sum_of_pos (x := (1.8202 : ℝ)) (by norm_num) (n := 7) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  let G : ℝ → ℝ := fun z => z * cos z + η * sin z
  have hG : ContinuousOn G (Set.Icc 1.8199 1.8202) := by
    apply Continuous.continuousOn
    fun_prop
  have hGa : 0 < G 1.8199 := by
    show 0 < 1.8199 * cos 1.8199 + η * sin 1.8199
    nlinarith [mul_pos (sub_pos.2 η1) (sub_pos.2 sA)]
  have hGb : G 1.8202 < 0 := by
    show 1.8202 * cos 1.8202 + η * sin 1.8202 < 0
    have hs0 : 0 < sin 1.8202 := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
    nlinarith [mul_pos (sub_pos.2 η2) hs0]
  obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := intermediate_value_Ioo' (by norm_num) hG ⟨hGb, hGa⟩
  refine ⟨z, hz1, hz2, hz, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-! ## §5.A, Example 7: the step and the barrier -/

/-- **§5.A, Example 7: a step met with twice its height.** With `k₀ : k₁ = √2 : 1` the fluxes
add up to one (`QMSpectrum.step_flux`), and the reflected part is `17 - 12√2`, between `2.94 %`
and `2.95 %`. -/
theorem step_double :
    ((√2 - 1) / (√2 + 1)) ^ 2 + 1 / √2 * (2 * √2 / (√2 + 1)) ^ 2 = 1 ∧
      ((√2 - 1) / (√2 + 1)) ^ 2 = 17 - 12 * √2 ∧
      (0.0294 : ℝ) < 17 - 12 * √2 ∧ 17 - 12 * √2 < (0.0295 : ℝ) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have s1 : (1.41421 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have s2 : √2 < (1.414215 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨QMSpectrum.step_flux (√2) 1 hpos one_pos, ?_, by linarith, by linarith⟩
  rw [div_pow, div_eq_iff (by positivity)]
  linear_combination (12 * √2 + 8) * h2

/-- **§5.A, Example 7: the amplitude under the barrier.** The matching conditions of the square
well (`QMSpectrum.well_amplitude`) with the imaginary wave number `iκ` inside: the transmitted
amplitude obeys `t[cosh κa - i((k² - κ²)/(2κk)) sinh κa] = 1`. -/
theorem barrier_amplitude (k κ a : ℝ) (r P Q t : ℂ) (hk : k ≠ 0) (hκ : κ ≠ 0)
    (e1 : 1 + r = P + Q) (e2 : (k : ℂ) * (1 - r) = Complex.I * κ * (P - Q))
    (e3 : P * Complex.exp (-(κ * a)) + Q * Complex.exp (κ * a) = t)
    (e4 : Complex.I * κ * (P * Complex.exp (-(κ * a)) - Q * Complex.exp (κ * a)) = k * t) :
    t * (Real.cosh (κ * a) - Complex.I * ((k ^ 2 - κ ^ 2) / (2 * κ * k)) * Real.sinh (κ * a))
      = 1 := by
  have e5 : Complex.exp (-((κ : ℂ) * a)) * Complex.exp ((κ : ℂ) * a) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  have hkb : (Complex.I * κ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hκ'
  have h := QMSpectrum.well_amplitude (k : ℂ) (Complex.I * κ) r P Q t
    (Complex.exp (-((κ : ℂ) * a))) (Complex.exp ((κ : ℂ) * a)) hk' hkb e1 e2 e3 e4 e5
  have key : ((Real.cosh (κ * a) : ℝ) : ℂ)
        - Complex.I * (((k : ℂ) ^ 2 - (κ : ℂ) ^ 2) / (2 * κ * k)) * ((Real.sinh (κ * a) : ℝ) : ℂ)
      = (Complex.exp (-((κ : ℂ) * a)) + Complex.exp ((κ : ℂ) * a)) / 2
        - ((Complex.I * κ) ^ 2 + (k : ℂ) ^ 2) / (2 * (Complex.I * κ) * k)
          * ((Complex.exp (-((κ : ℂ) * a)) - Complex.exp ((κ : ℂ) * a)) / 2) := by
    rw [Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.cosh, Complex.sinh]
    push_cast
    generalize Complex.exp (-((κ : ℂ) * a)) = U'
    generalize Complex.exp ((κ : ℂ) * a) = U
    have hI := Complex.I_ne_zero
    field_simp
    linear_combination (-(U - U') * (k : ℂ) ^ 2) * Complex.I_sq
  rw [key]
  exact h

/-- **§5.A, Example 7: the transmission under the barrier.** With `k² = cE` outside and
`κ² = c(V₀ - E)` inside, `|t|² = [1 + V₀² sinh²θ/(4E(V₀ - E))]⁻¹`, `θ = κa`. -/
theorem barrier_transmission (E V₀ c k κ θ : ℝ) (hE : 0 < E) (hV : E < V₀) (hc : 0 < c)
    (hk2 : k ^ 2 = c * E) (hκ2 : κ ^ 2 = c * (V₀ - E)) :
    Complex.normSq
        ((Real.cosh θ - Complex.I * ((k ^ 2 - κ ^ 2) / (2 * κ * k)) * Real.sinh θ : ℂ)⁻¹)
      = (1 + V₀ ^ 2 * Real.sinh θ ^ 2 / (4 * E * (V₀ - E)))⁻¹ := by
  have h1 : (Real.cosh θ - Complex.I * ((k ^ 2 - κ ^ 2) / (2 * κ * k)) * Real.sinh θ : ℂ)
      = ((Real.cosh θ : ℝ) : ℂ)
        + ((-((k ^ 2 - κ ^ 2) / (2 * κ * k) * Real.sinh θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [map_inv₀, h1, Complex.normSq_add_mul_I]
  congr 1
  have hVE : 0 < V₀ - E := by linarith
  have hch : Real.cosh θ ^ 2 = 1 + Real.sinh θ ^ 2 := Real.cosh_sq' θ
  have hkk : (k ^ 2 - κ ^ 2) ^ 2 + (2 * κ * k) ^ 2 = (c * V₀) ^ 2 := by
    have : (k ^ 2 - κ ^ 2) ^ 2 + (2 * κ * k) ^ 2 = (k ^ 2 + κ ^ 2) ^ 2 := by ring
    rw [this, hk2, hκ2]
    ring
  have hden : (2 * κ * k) ^ 2 = 4 * c ^ 2 * (E * (V₀ - E)) := by
    have : (2 * κ * k) ^ 2 = 4 * κ ^ 2 * k ^ 2 := by ring
    rw [this, hk2, hκ2]
    ring
  have hg : ((k ^ 2 - κ ^ 2) / (2 * κ * k)) ^ 2 = V₀ ^ 2 / (4 * E * (V₀ - E)) - 1 := by
    rw [div_pow, eq_sub_of_add_eq hkk, hden]
    field_simp
  rw [hch, neg_sq, mul_pow, hg]
  ring

/-- **§5.A, Example 7.** The factor `V₀²/(4E(V₀ - E))` is at least one; it equals one in the
middle, `E = V₀/2`. -/
theorem barrier_factor_ge_one {E V₀ : ℝ} (hE : 0 < E) (hV : E < V₀) :
    1 ≤ V₀ ^ 2 / (4 * E * (V₀ - E)) ∧ (2 * E) ^ 2 / (4 * E * (2 * E - E)) = 1 := by
  have hVE : 0 < V₀ - E := by linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (V₀ - 2 * E)]
  · field_simp
    ring

/-- **§5.A, Example 7: the thick-barrier formula with its error.** For `A ≥ 1` and `θ > 0`, with
`x = e^{-2θ}`, the transmission `T = (1 + A sinh²θ)⁻¹` lies between `T₀/(1 + x)²` and
`T₀/(1 - x)²`, where `T₀ = 4x/A` is the thick-barrier formula `16E(V₀ - E)/V₀² · e^{-2κa}`. -/
theorem barrier_thick {A θ : ℝ} (hA : 1 ≤ A) (hθ : 0 < θ) :
    4 * Real.exp (-(2 * θ)) / A / (1 + Real.exp (-(2 * θ))) ^ 2 ≤ (1 + A * Real.sinh θ ^ 2)⁻¹ ∧
      (1 + A * Real.sinh θ ^ 2)⁻¹
        < 4 * Real.exp (-(2 * θ)) / A / (1 - Real.exp (-(2 * θ))) ^ 2 := by
  have hA0 : 0 < A := by linarith
  set w := Real.exp (-θ) with hw
  have hw0 : 0 < w := Real.exp_pos _
  have hw1 : w < 1 := by
    rw [hw, Real.exp_lt_one_iff]
    linarith
  have hx : Real.exp (-(2 * θ)) = w ^ 2 := by
    rw [hw, sq, ← Real.exp_add]
    congr 1
    ring
  have hsinh : Real.sinh θ = (w⁻¹ - w) / 2 := by
    rw [Real.sinh_eq, hw, Real.exp_neg, inv_inv]
  have h1w : 0 < 1 - w ^ 2 := by nlinarith
  have hD : 0 < 4 * w ^ 2 + A * (1 - w ^ 2) ^ 2 := by positivity
  have hT : (1 + A * Real.sinh θ ^ 2)⁻¹ = 4 * w ^ 2 / (4 * w ^ 2 + A * (1 - w ^ 2) ^ 2) := by
    rw [hsinh, inv_eq_one_div, div_eq_div_iff (by positivity) hD.ne']
    field_simp
    ring
  rw [hx, hT]
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) hD]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ w ^ 4) (sub_nonneg.2 hA)]
  · rw [div_div, div_lt_div_iff₀ hD (mul_pos hA0 (pow_pos h1w 2))]
    nlinarith [pow_pos hw0 4]

/-- **§5.A, Example 7, the numbers** (barrier `5 eV`, `0.5 nm`, electron at `2.5 eV`,
`ħ²/2mₑ = 0.0380998 eV nm²`). The exponent `θ = κa = √((V₀ - E)a²/(ħ²/2mₑ))` is between `4.05021`
and `4.05023`; the transmission `[1 + V₀² sinh²θ/(4E(V₀ - E))]⁻¹` is between `1.2128·10⁻³` and
`1.2130·10⁻³`; the thick-barrier value `16E(V₀ - E)/V₀² · e^{-2θ}` is between `1.2135·10⁻³` and
`1.2137·10⁻³`. -/
theorem barrier_numbers :
    ((4.05021 : ℝ) < √(2.5 * 0.5 ^ 2 / 0.0380998) ∧ √(2.5 * 0.5 ^ 2 / 0.0380998) < (4.05023 : ℝ)) ∧
    ((1.2128e-3 : ℝ)
        < (1 + 5 ^ 2 * Real.sinh (√(2.5 * 0.5 ^ 2 / 0.0380998)) ^ 2 / (4 * 2.5 * (5 - 2.5)))⁻¹ ∧
      (1 + 5 ^ 2 * Real.sinh (√(2.5 * 0.5 ^ 2 / 0.0380998)) ^ 2 / (4 * 2.5 * (5 - 2.5)))⁻¹
        < (1.2130e-3 : ℝ)) ∧
    ((1.2135e-3 : ℝ)
        < 16 * 2.5 * (5 - 2.5) / 5 ^ 2 * Real.exp (-(2 * √(2.5 * 0.5 ^ 2 / 0.0380998))) ∧
      16 * 2.5 * (5 - 2.5) / 5 ^ 2 * Real.exp (-(2 * √(2.5 * 0.5 ^ 2 / 0.0380998)))
        < (1.2137e-3 : ℝ)) := by
  have hθ1 : (4.05021 : ℝ) < √(2.5 * 0.5 ^ 2 / 0.0380998) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hθ2 : √(2.5 * 0.5 ^ 2 / 0.0380998) < (4.05023 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  set θ : ℝ := √(2.5 * 0.5 ^ 2 / 0.0380998) with hθ
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have e8 : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have p1 : (2.7182818283 : ℝ) ^ 8 < Real.exp 1 ^ 8 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have p2 : Real.exp 1 ^ 8 < (2.7182818286 : ℝ) ^ 8 :=
    pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num)
  obtain ⟨t1, -⟩ := exp_bounds (x := 0.10042) (by norm_num) (by norm_num)
  obtain ⟨-, t2⟩ := exp_bounds (x := 0.10046) (by norm_num) (by norm_num)
  -- `Y = e^{2θ}` between `3295.8` and `3296`
  have lower : (3295.8 : ℝ) < Real.exp (2 * θ) := by
    have : Real.exp (8 + 0.10042) < Real.exp (2 * θ) := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_add, e8] at this
    have h3 : (2.7182818283 : ℝ) ^ 8 * (1 + 0.10042 + 0.10042 ^ 2 / 2 + 0.10042 ^ 3 / 6
        + 0.10042 ^ 4 / 24) ≤ Real.exp 1 ^ 8 * Real.exp 0.10042 :=
      mul_le_mul p1.le t1 (by norm_num) (by positivity)
    have h4 : (3295.8 : ℝ) < (2.7182818283 : ℝ) ^ 8 * (1 + 0.10042 + 0.10042 ^ 2 / 2
        + 0.10042 ^ 3 / 6 + 0.10042 ^ 4 / 24) := by norm_num
    exact (h4.trans_le h3).trans this
  have upper : Real.exp (2 * θ) < (3296 : ℝ) := by
    have : Real.exp (2 * θ) < Real.exp (8 + 0.10046) := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_add, e8] at this
    have h3 : Real.exp 1 ^ 8 * Real.exp 0.10046 ≤ (2.7182818286 : ℝ) ^ 8 * (1 + 0.10046
        + 0.10046 ^ 2 / 2 + 0.10046 ^ 3 / 6 + 0.10046 ^ 4 / 24 + 0.10046 ^ 5 / 100) :=
      mul_le_mul p2.le t2 (Real.exp_pos _).le (by norm_num)
    have h4 : (2.7182818286 : ℝ) ^ 8 * (1 + 0.10046 + 0.10046 ^ 2 / 2 + 0.10046 ^ 3 / 6
        + 0.10046 ^ 4 / 24 + 0.10046 ^ 5 / 100) < (3296 : ℝ) := by norm_num
    exact (this.trans_le h3).trans h4
  set Y := Real.exp (2 * θ) with hY
  have hYpos : 0 < Y := Real.exp_pos _
  have hYinv : Y⁻¹ < 0.001 := by
    rw [inv_lt_comm₀ hYpos (by norm_num)]
    exact lt_trans (by norm_num) lower
  have hYinv0 : 0 < Y⁻¹ := inv_pos.2 hYpos
  have hneg : Real.exp (-(2 * θ)) = Y⁻¹ := by rw [Real.exp_neg]
  -- `1 + V₀² sinh²θ/(4E(V₀ - E)) = cosh²θ = (Y + 2 + 1/Y)/4`
  have hcosh : 1 + 5 ^ 2 * Real.sinh θ ^ 2 / (4 * 2.5 * (5 - 2.5)) = (Y + 2 + Y⁻¹) / 4 := by
    have h1 : Real.exp θ * Real.exp (-θ) = 1 := by
      rw [← Real.exp_add]
      simp
    have h2 : Real.exp θ ^ 2 = Y := by
      rw [hY, sq, ← Real.exp_add]
      congr 1
      ring
    have h3 : Real.exp (-θ) ^ 2 = Y⁻¹ := by
      rw [← hneg, sq, ← Real.exp_add]
      congr 1
      ring
    rw [Real.sinh_eq]
    linear_combination (1 / 4 : ℝ) * h2 + (1 / 4 : ℝ) * h3 - (1 / 2 : ℝ) * h1
  rw [hcosh, hneg]
  have hC : (0 : ℝ) < (Y + 2 + Y⁻¹) / 4 := by positivity
  refine ⟨⟨hθ1, hθ2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_inv_comm₀ (by norm_num) hC]
    have : ((1.2128e-3 : ℝ))⁻¹ = 10000000 / 12128 := by norm_num
    rw [this]
    linarith
  · rw [inv_lt_comm₀ hC (by norm_num)]
    have : ((1.2130e-3 : ℝ))⁻¹ = 10000000 / 12130 := by norm_num
    rw [this]
    linarith
  · have : (1.2135e-3 : ℝ) < 4 * (3296 : ℝ)⁻¹ := by norm_num
    have h5 : (3296 : ℝ)⁻¹ < Y⁻¹ := (inv_lt_inv₀ (by norm_num) hYpos).2 upper
    linarith
  · have : 4 * (3295.8 : ℝ)⁻¹ < (1.2137e-3 : ℝ) := by norm_num
    have h5 : Y⁻¹ < (3295.8 : ℝ)⁻¹ := (inv_lt_inv₀ hYpos (by norm_num)).2 lower
    linarith

/-- **§5.A, Example 7: the tunnelling microscope.** The decay constant of the vacuum gap is
`κ = √(φ/(ħ²/2mₑ))`; per square root of an electronvolt it is between `0.51231` and
`0.51232 Å⁻¹`, and for the work function `4.5 eV` the current `∝ e^{-2κd}` changes between
`8.78` and `8.80` times per ångström. -/
theorem stm_decay :
    ((0.51231 : ℝ) < √(1 / (0.0380998 * 100)) ∧ √(1 / (0.0380998 * 100)) < (0.51232 : ℝ)) ∧
    ((8.78 : ℝ) < Real.exp (2 * √(4.5 / (0.0380998 * 100))) ∧
      Real.exp (2 * √(4.5 / (0.0380998 * 100))) < (8.80 : ℝ)) := by
  have hκ1 : (1.08675 : ℝ) < √(4.5 / (0.0380998 * 100)) := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hκ2 : √(4.5 / (0.0380998 * 100)) < (1.08680 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  set κ : ℝ := √(4.5 / (0.0380998 * 100)) with hκ
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have p1 : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have p2 : Real.exp 1 ^ 2 < (2.7182818286 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num)
  obtain ⟨t1, -⟩ := exp_bounds (x := 0.1735) (by norm_num) (by norm_num)
  obtain ⟨-, t2⟩ := exp_bounds (x := 0.1736) (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · have : Real.exp (2 + 0.1735) < Real.exp (2 * κ) := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_add, e2] at this
    have h3 : (2.7182818283 : ℝ) ^ 2 * (1 + 0.1735 + 0.1735 ^ 2 / 2 + 0.1735 ^ 3 / 6
        + 0.1735 ^ 4 / 24) ≤ Real.exp 1 ^ 2 * Real.exp 0.1735 :=
      mul_le_mul p1.le t1 (by norm_num) (by positivity)
    have h4 : (8.78 : ℝ) < (2.7182818283 : ℝ) ^ 2 * (1 + 0.1735 + 0.1735 ^ 2 / 2
        + 0.1735 ^ 3 / 6 + 0.1735 ^ 4 / 24) := by norm_num
    exact (h4.trans_le h3).trans this
  · have : Real.exp (2 * κ) < Real.exp (2 + 0.1736) := Real.exp_lt_exp.2 (by linarith)
    rw [Real.exp_add, e2] at this
    have h3 : Real.exp 1 ^ 2 * Real.exp 0.1736 ≤ (2.7182818286 : ℝ) ^ 2 * (1 + 0.1736
        + 0.1736 ^ 2 / 2 + 0.1736 ^ 3 / 6 + 0.1736 ^ 4 / 24 + 0.1736 ^ 5 / 100) :=
      mul_le_mul p2.le t2 (Real.exp_pos _).le (by norm_num)
    have h4 : (2.7182818286 : ℝ) ^ 2 * (1 + 0.1736 + 0.1736 ^ 2 / 2 + 0.1736 ^ 3 / 6
        + 0.1736 ^ 4 / 24 + 0.1736 ^ 5 / 100) < (8.80 : ℝ) := by norm_num
    exact (this.trans_le h3).trans h4

/-! ## §5.B, Example 8: resonances above the barrier -/

/-- **§5.B, Example 8: the transmission above the barrier.** With `k² = cE` outside and
`k̄² = c(E - V₀)` inside, `|t|² = [1 + V₀² sin²θ/(4E(E - V₀))]⁻¹`: the formula of the well
(`QMSpectrum.well_transmission`) read with the energy counted from the top of the barrier. -/
theorem barrier_above_transmission (E V₀ c k kb θ : ℝ) (hV : 0 < V₀) (hE : V₀ < E) (hc : 0 < c)
    (hk2 : k ^ 2 = c * E) (hkb2 : kb ^ 2 = c * (E - V₀)) :
    Complex.normSq
        ((Real.cos θ - Complex.I * ((kb ^ 2 + k ^ 2) / (2 * kb * k)) * Real.sin θ : ℂ)⁻¹)
      = (1 + V₀ ^ 2 * Real.sin θ ^ 2 / (4 * E * (E - V₀)))⁻¹ := by
  have h := QMSpectrum.well_transmission (E - V₀) V₀ c kb k θ (by linarith) hV hc hkb2
    (by rw [hk2]; ring)
  have e1 : (((kb : ℂ) ^ 2 + (k : ℂ) ^ 2) / (2 * kb * k)) = ((k : ℂ) ^ 2 + (kb : ℂ) ^ 2) / (2 * k * kb) := by
    ring
  have e2 : 4 * E * (E - V₀) = 4 * (E - V₀) * (E - V₀ + V₀) := by ring
  rw [e1, e2]
  exact h

/-- **§5.B, Example 8.** Above the barrier the transmission is one exactly when `sin k̄a = 0`
(`QMSpectrum.well_resonance`). -/
theorem barrier_resonance (E V₀ θ : ℝ) (hV : 0 < V₀) (hE : V₀ < E) :
    (1 + V₀ ^ 2 * Real.sin θ ^ 2 / (4 * E * (E - V₀)))⁻¹ = 1 ↔ Real.sin θ = 0 := by
  have h := QMSpectrum.well_resonance (E - V₀) V₀ θ (by linarith) hV
  have e2 : 4 * E * (E - V₀) = 4 * (E - V₀) * (E - V₀ + V₀) := by ring
  rw [e2]
  exact h

/-- **§5.B, Example 8.** `k̄a = nπ` gives `E = V₀ + n²π²ħ²/(2ma²)`: the levels of a box of the
width of the barrier, counted from its top (`QMSpectrum.resonance_energy` with `-V₀`). -/
theorem barrier_resonance_energy (m ħ a E V₀ : ℝ) (n : ℕ) (hm : 0 < m) (hħ : 0 < ħ) (ha : 0 < a)
    (hEV : V₀ ≤ E) (h : √(2 * m * (E - V₀)) / ħ * a = n * π) :
    E = V₀ + n ^ 2 * π ^ 2 * ħ ^ 2 / (2 * m * a ^ 2) := by
  have h' := QMSpectrum.resonance_energy m ħ a E (-V₀) n hm hħ ha (by linarith)
    (by rw [← sub_eq_add_neg]; exact h)
  rw [neg_neg] at h'
  exact h'

/-- **§5.B, Example 8, the numbers.** `π²ħ²/(2mₑa²)` for `a = 0.5 nm` is between `1.5041` and
`1.5042 eV`; the first three resonances of the barrier of `5 eV` are between `6.504` and `6.505`,
`11.016` and `11.017`, `18.537` and `18.538 eV`; at the top itself the transmission
`[1 + V₀a²/(4ħ²/2mₑ)]⁻¹` is between `0.1086` and `0.1087`. -/
theorem resonance_numbers :
    ((1.5041 : ℝ) < π ^ 2 * 0.0380998 / 0.5 ^ 2 ∧ π ^ 2 * 0.0380998 / 0.5 ^ 2 < (1.5042 : ℝ)) ∧
    ((6.504 : ℝ) < 5 + 1 ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2) ∧
      5 + 1 ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2) < (6.505 : ℝ)) ∧
    ((11.016 : ℝ) < 5 + 2 ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2) ∧
      5 + 2 ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2) < (11.017 : ℝ)) ∧
    ((18.537 : ℝ) < 5 + 3 ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2) ∧
      5 + 3 ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2) < (18.538 : ℝ)) ∧
    ((0.1086 : ℝ) < (1 + 5 * 0.5 ^ 2 / (4 * 0.0380998))⁻¹ ∧
      (1 + 5 * 0.5 ^ 2 / (4 * 0.0380998))⁻¹ < (0.1087 : ℝ)) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have e : π ^ 2 * 0.0380998 / 0.5 ^ 2 = π ^ 2 * 0.1523992 := by ring
  rw [e]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- **§5.B, Example 8: half-way between two resonances**, where `sin² k̄a = 1`, the transmission
is `1 - V₀²/(2E - V₀)²`; for the barrier of `5 eV` at `E = 5 + (3/2)²·E₁` and `5 + (5/2)²·E₁`
(`E₁ = π²ħ²/(2mₑa²)`) it is between `0.8194` and `0.8196`, and between `0.9558` and `0.9560`. -/
theorem barrier_between {E V₀ : ℝ} (hV : 0 < V₀) (hE : V₀ < E) :
    (1 + V₀ ^ 2 * 1 / (4 * E * (E - V₀)))⁻¹ = 1 - V₀ ^ 2 / (2 * E - V₀) ^ 2 ∧
    ((0.8194 : ℝ) < 1 - 5 ^ 2 / (2 * (5 + (3 / 2) ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2)) - 5) ^ 2 ∧
      1 - 5 ^ 2 / (2 * (5 + (3 / 2) ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2)) - 5) ^ 2 < (0.8196 : ℝ)) ∧
    ((0.9558 : ℝ) < 1 - 5 ^ 2 / (2 * (5 + (5 / 2) ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2)) - 5) ^ 2 ∧
      1 - 5 ^ 2 / (2 * (5 + (5 / 2) ^ 2 * (π ^ 2 * 0.0380998 / 0.5 ^ 2)) - 5) ^ 2 < (0.9560 : ℝ)) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have n1 : E - V₀ ≠ 0 := by linarith
  have n2 : E ≠ 0 := by linarith
  have n3 : 2 * E - V₀ ≠ 0 := by linarith
  have e : π ^ 2 * 0.0380998 / 0.5 ^ 2 = π ^ 2 * 0.1523992 := by ring
  rw [e]
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · apply inv_eq_of_mul_eq_one_right
    have hrel : (2 * E - V₀) ^ 2 = 4 * E * (E - V₀) + V₀ ^ 2 := by ring
    have hA : 4 * E * (E - V₀) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) n2) n1
    have hB : 4 * E * (E - V₀) + V₀ ^ 2 ≠ 0 := by
      rw [← hrel]
      exact pow_ne_zero 2 n3
    rw [hrel]
    generalize 4 * E * (E - V₀) = A at hA hB ⊢
    field_simp
    ring
  · have d1 : (11.768 : ℝ) < 2 * (5 + (3 / 2) ^ 2 * (π ^ 2 * 0.1523992)) - 5 := by nlinarith
    rw [lt_sub_comm, div_lt_iff₀ (pow_pos (by linarith) 2)]
    nlinarith
  · have d2 : 2 * (5 + (3 / 2) ^ 2 * (π ^ 2 * 0.1523992)) - 5 < (11.769 : ℝ) := by nlinarith
    have d0 : (0 : ℝ) < 2 * (5 + (3 / 2) ^ 2 * (π ^ 2 * 0.1523992)) - 5 := by nlinarith
    rw [sub_lt_comm, lt_div_iff₀ (pow_pos d0 2)]
    nlinarith [mul_pos (sub_pos.2 d2) (add_pos (by norm_num : (0 : ℝ) < 11.769) d0)]
  · have d1 : (23.801 : ℝ) < 2 * (5 + (5 / 2) ^ 2 * (π ^ 2 * 0.1523992)) - 5 := by nlinarith
    rw [lt_sub_comm, div_lt_iff₀ (pow_pos (by linarith) 2)]
    nlinarith
  · have d2 : 2 * (5 + (5 / 2) ^ 2 * (π ^ 2 * 0.1523992)) - 5 < (23.802 : ℝ) := by nlinarith
    have d0 : (0 : ℝ) < 2 * (5 + (5 / 2) ^ 2 * (π ^ 2 * 0.1523992)) - 5 := by nlinarith
    rw [sub_lt_comm, lt_div_iff₀ (pow_pos d0 2)]
    nlinarith [mul_pos (sub_pos.2 d2) (add_pos (by norm_num : (0 : ℝ) < 23.802) d0)]

/-! ## §6.A, Example 9: Landau levels -/

/-- **§6.A, Example 9, the spacing.** `ħω_c = ħeB/m`: for a free electron `ħ/mₑ = h/(2πmₑ)` is
between `0.11576` and `0.11577 meV` per tesla; with the mass `0.067 mₑ` between `1.7278` and
`1.7279 meV` per tesla, and at `10 T` that is between `200.5` and `200.6 K`. -/
theorem cyclotron_numbers :
    ((0.11576 : ℝ) < 6.62607015 / (2 * π * 9.10938) ∧
      6.62607015 / (2 * π * 9.10938) < (0.11577 : ℝ)) ∧
    ((1.7278 : ℝ) < 6.62607015 / (2 * π * (0.067 * 9.10938)) ∧
      6.62607015 / (2 * π * (0.067 * 9.10938)) < (1.7279 : ℝ)) ∧
    ((200.5 : ℝ) < 6.62607015 / (2 * π * (0.067 * 9.10938)) * 10 * (1.602176634 / 1.380649) * 10 ∧
      6.62607015 / (2 * π * (0.067 * 9.10938)) * 10 * (1.602176634 / 1.380649) * 10
        < (200.6 : ℝ)) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp1 : (0 : ℝ) < 2 * π * 9.10938 := by positivity
  have hp2 : (0 : ℝ) < 2 * π * (0.067 * 9.10938) := by positivity
  have a1 : (1.72787 : ℝ) < 6.62607015 / (2 * π * (0.067 * 9.10938)) := by
    rw [lt_div_iff₀ hp2]
    nlinarith
  have a2 : 6.62607015 / (2 * π * (0.067 * 9.10938)) < (1.72788 : ℝ) := by
    rw [div_lt_iff₀ hp2]
    nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ hp1]
    nlinarith
  · rw [div_lt_iff₀ hp1]
    nlinarith
  · have e : (1.602176634 : ℝ) / 1.380649 = 1602176634 / 1380649000 := by norm_num
    rw [e]
    nlinarith
  · have e : (1.602176634 : ℝ) / 1.380649 = 1602176634 / 1380649000 := by norm_num
    rw [e]
    nlinarith

/-- **§6.A, Example 9, the size of a level.** The number of states of one Landau level per area,
`eB/h`, at `10 T` is between `2.4179` and `2.4180` (times `10¹⁵ m⁻²`); the magnetic length
`√(ħ/(eB))` is between `25.655` and `25.656 nm` at `1 T` and between `8.113` and `8.114 nm` at
`10 T`. -/
theorem landau_numbers :
    ((2.4179 : ℝ) < 1.602176634 / 6.62607015 * 10 ∧ 1.602176634 / 6.62607015 * 10 < (2.4180 : ℝ)) ∧
    ((25.655 : ℝ) < √(6.62607015 / (2 * π * 1.602176634) * 1000) ∧
      √(6.62607015 / (2 * π * 1.602176634) * 1000) < (25.656 : ℝ)) ∧
    ((8.113 : ℝ) < √(6.62607015 / (2 * π * 1.602176634 * 10) * 1000) ∧
      √(6.62607015 / (2 * π * 1.602176634 * 10) * 1000) < (8.114 : ℝ)) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp1 : (0 : ℝ) < 2 * π * 1.602176634 := by positivity
  have hp2 : (0 : ℝ) < 2 * π * 1.602176634 * 10 := by positivity
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Real.lt_sqrt (by norm_num), div_mul_eq_mul_div, lt_div_iff₀ hp1]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_mul_eq_mul_div, div_lt_iff₀ hp1]
    nlinarith
  · rw [Real.lt_sqrt (by norm_num), div_mul_eq_mul_div, lt_div_iff₀ hp2]
    nlinarith
  · rw [Real.sqrt_lt' (by norm_num), div_mul_eq_mul_div, div_lt_iff₀ hp2]
    nlinarith

/-- **§6.A, Example 9: the Hall resistance of full levels.** With `ν` full Landau levels the
density is `νeB/h`, and the classical Hall resistance `B/(ne)` becomes `h/(νe²)`, free of the
field and of the sample; `h/e²` is between `25812.807` and `25812.808 Ω`. -/
theorem hall_resistance {e h B ν : ℝ} (he : 0 < e) (hh : 0 < h) (hB : 0 < B) (hν : 0 < ν) :
    B / (ν * (e * B / h) * e) = h / (ν * e ^ 2) ∧
      (25812.807 : ℝ) < 6.62607015 / 1.602176634 ^ 2 * 10000 ∧
      6.62607015 / 1.602176634 ^ 2 * 10000 < (25812.808 : ℝ) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  field_simp

/-! ## §6.B, Example 10: the flux quantum and a ring -/

/-- **§6.B, Example 10, the numbers.** The flux quantum `h/e` is between `4.13566` and `4.13568`
(times `10⁻¹⁵ Wb`); through a circle of radius `0.5 μm` it needs a field between `5.265` and
`5.266 mT`; the energy scale `ħ²/(2mₑR²)` of a ring of that radius is between `1.5239·10⁻⁷` and
`1.5240·10⁻⁷ eV`, between `1.768` and `1.769 mK`. -/
theorem flux_numbers :
    ((4.13566 : ℝ) < 6.62607015 / 1.602176634 ∧ 6.62607015 / 1.602176634 < (4.13568 : ℝ)) ∧
    ((5.265 : ℝ) < 6.62607015 / 1.602176634 / (π * 0.5 ^ 2) ∧
      6.62607015 / 1.602176634 / (π * 0.5 ^ 2) < (5.266 : ℝ)) ∧
    ((1.5239e-7 : ℝ) < 0.0380998 / 500 ^ 2 ∧ 0.0380998 / 500 ^ 2 < (1.5240e-7 : ℝ)) ∧
    ((1.768 : ℝ) < 0.0380998 / 500 ^ 2 / 8.617333e-5 * 1000 ∧
      0.0380998 / 500 ^ 2 / 8.617333e-5 * 1000 < (1.769 : ℝ)) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hp : (0 : ℝ) < π * 0.5 ^ 2 := by positivity
  have a1 : (4.13566 : ℝ) < 6.62607015 / 1.602176634 := by norm_num
  have a2 : 6.62607015 / 1.602176634 < (4.13568 : ℝ) := by norm_num
  refine ⟨⟨a1, a2⟩, ⟨?_, ?_⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  · rw [lt_div_iff₀ hp]
    nlinarith
  · rw [div_lt_iff₀ hp]
    nlinarith

/-- **§6.B, Example 10: the lowest level of the ring.** The levels are `E₀(n - φ)²` with an integer
`n` and `φ = Φ/Φ₀`. For `|φ| ≤ 1/2` the lowest one is `n = 0`, with the energy `E₀φ²`. -/
theorem ring_ground {φ : ℝ} (hφ : |φ| ≤ 1 / 2) (n : ℤ) : φ ^ 2 ≤ ((n : ℝ) - φ) ^ 2 := by
  obtain ⟨h2, h3⟩ := abs_le.1 hφ
  rcases lt_trichotomy n 0 with hn | hn | hn
  · have h1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : (n : ℝ) ≤ 0)
      (by linarith : (n : ℝ) - 2 * φ ≤ 0)]
  · subst hn
    simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Int.add_one_le_of_lt hn
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ)) (by linarith : (0 : ℝ) ≤ (n : ℝ) - 2 * φ)]

/-- **§6.B, Example 10: one flux quantum is invisible.** Raising `φ` by one relabels the levels,
`(n + 1) - (φ + 1) = n - φ`, and at half a quantum the levels `n = 0` and `n = 1` cross. -/
theorem ring_period (n : ℤ) (φ : ℝ) :
    (((n + 1 : ℤ) : ℝ) - (φ + 1)) ^ 2 = ((n : ℝ) - φ) ^ 2 ∧
      (((0 : ℤ) : ℝ) - 1 / 2) ^ 2 = (((1 : ℤ) : ℝ) - 1 / 2) ^ 2 := by
  constructor
  · push_cast
    ring
  · norm_num

/-! ## §7, Example 11: the comb of Kronig and Penney -/

/-- **§7.A, Example 11: the band condition.** In a cell the wave is `Ae^{iqx} + Be^{-iqx}`; Bloch's
condition with the phase `λ = e^{ika}` and the jump `ψ'(a+) - ψ'(a-) = (2P/a)ψ(a)` at the tooth
give two linear equations for `A` and `B`. Their determinant, written with `u = e^{iqa}`, is
`4iqλ[cos ka - cos qa - P sin(qa)/(qa)]`: a wave exists exactly when
`cos ka = cos qa + P sin(qa)/(qa)`. -/
theorem comb_determinant (q a P k : ℝ) (hq : q ≠ 0) (ha : a ≠ 0) :
    (Complex.exp (q * a * Complex.I) - Complex.exp (k * a * Complex.I))
        * (Complex.I * q * ((Complex.exp (q * a * Complex.I))⁻¹ - Complex.exp (k * a * Complex.I))
            - 2 * P / a * Complex.exp (k * a * Complex.I))
      - ((Complex.exp (q * a * Complex.I))⁻¹ - Complex.exp (k * a * Complex.I))
        * (Complex.I * q * (Complex.exp (k * a * Complex.I) - Complex.exp (q * a * Complex.I))
            - 2 * P / a * Complex.exp (k * a * Complex.I))
      = 4 * Complex.I * q * Complex.exp (k * a * Complex.I)
          * (Real.cos (k * a) - Real.cos (q * a) - P * Real.sin (q * a) / (q * a)) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hu : Complex.exp (-((q : ℂ) * a) * Complex.I) = (Complex.exp (q * a * Complex.I))⁻¹ := by
    rw [neg_mul, Complex.exp_neg]
  have hl : Complex.exp (-((k : ℂ) * a) * Complex.I) = (Complex.exp (k * a * Complex.I))⁻¹ := by
    rw [neg_mul, Complex.exp_neg]
  rw [Complex.ofReal_cos, Complex.ofReal_cos, Complex.ofReal_sin, Complex.cos, Complex.cos,
    Complex.sin]
  push_cast
  rw [hu, hl]
  have hU : Complex.exp (q * a * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hL : Complex.exp (k * a * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  generalize Complex.exp (q * a * Complex.I) = U at hU
  generalize Complex.exp (k * a * Complex.I) = L at hL
  field_simp
  linear_combination (4 * L * (P : ℂ) * (1 - U ^ 2)) * Complex.I_sq

/-- **§7.A, Example 11: where the bands end.** For `f(x) = cos x + P sin(x)/x`:
`f - 1 = (2 sin(x/2)/x)(P cos(x/2) - x sin(x/2))` and
`f + 1 = (2 cos(x/2)/x)(x cos(x/2) + P sin(x/2))`. So `f = ±1` either where `sin(x/2)` or
`cos(x/2)` vanishes (`x = nπ`: the tops) or where `x tan(x/2) = P`, `x cot(x/2) = -P` (the
bottoms). -/
theorem comb_edges (P : ℝ) {x : ℝ} (hx : x ≠ 0) :
    cos x + P * sin x / x - 1 = 2 * sin (x / 2) / x * (P * cos (x / 2) - x * sin (x / 2)) ∧
      cos x + P * sin x / x + 1 = 2 * cos (x / 2) / x * (x * cos (x / 2) + P * sin (x / 2)) := by
  have hc := Real.cos_two_mul (x / 2)
  have hs := Real.sin_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc hs
  have hp := Real.sin_sq_add_cos_sq (x / 2)
  rw [hc, hs]
  constructor
  · field_simp
    linear_combination (2 * x) * hp
  · field_simp
    ring

/-- **§7.A, Example 11: the tops are the levels of the box.** Whatever the strength `P`, at
`qa = nπ` the function `cos x + P sin(x)/x` equals `(-1)ⁿ`: a band edge at the energy
`n²π²ħ²/(2ma²)`. -/
theorem comb_band_tops (P : ℝ) (n : ℕ) :
    cos (n * π) + P * sin (n * π) / (n * π) = (-1) ^ n := by
  rw [Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
  simp

/-- **§7.B, Example 11.** For `P = 3π/2` the second band starts exactly at `qa = 3π/2`, where
`cos x + P sin(x)/x = -1`. -/
theorem comb_second_band_bottom :
    cos (3 * π / 2) + 3 * π / 2 * sin (3 * π / 2) / (3 * π / 2) = -1 := by
  have h : 3 * π / 2 = π / 2 + π := by ring
  have hc : cos (3 * π / 2) = 0 := by
    rw [h, Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hs : sin (3 * π / 2) = -1 := by
    rw [h, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hc, hs]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- **§7.B, Example 11: a strong comb has narrow bands.** Inside a band, where
`|cos x + P sin(x)/x| ≤ 1`, one has `|sin x| ≤ 2x/P`: as `P` grows the bands shrink to the points
`x = nπ`, the levels of the box. -/
theorem comb_band_narrow {P x : ℝ} (hP : 0 < P) (hx : 0 < x)
    (h : |cos x + P * sin x / x| ≤ 1) :
    |sin x| ≤ 2 * x / P := by
  have h1 : |P * sin x / x| ≤ 2 := by
    have e : P * sin x / x = (cos x + P * sin x / x) - cos x := by ring
    rw [e]
    calc |cos x + P * sin x / x - cos x| ≤ |cos x + P * sin x / x| + |cos x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add h (Real.abs_cos_le_one x)
      _ = 2 := by norm_num
  rw [abs_div, abs_mul, abs_of_pos hP, abs_of_pos hx, div_le_iff₀ hx] at h1
  rw [le_div_iff₀ hP]
  linarith

/-- **§7.B, Example 11, the numbers** (`P = 3π/2`, `a = 0.5 nm`, `ħ²/(2mₑa²) = 0.0380998/0.5²` in
electronvolts). The first band starts at `qa = 2.2505`, between `0.7718` and `0.7719 eV`; the
second runs from `(3π/2)²` (between `3.384` and `3.385 eV`) to `(2π)²` (between `6.016` and
`6.017 eV`); the gap between the two bands is between `1.880` and `1.881 eV`. -/
theorem comb_numbers :
    ((0.7718 : ℝ) < 2.2505 ^ 2 * (0.0380998 / 0.5 ^ 2) ∧
      2.2505 ^ 2 * (0.0380998 / 0.5 ^ 2) < (0.7719 : ℝ)) ∧
    ((3.384 : ℝ) < (3 * π / 2) ^ 2 * (0.0380998 / 0.5 ^ 2) ∧
      (3 * π / 2) ^ 2 * (0.0380998 / 0.5 ^ 2) < (3.385 : ℝ)) ∧
    ((6.016 : ℝ) < (2 * π) ^ 2 * (0.0380998 / 0.5 ^ 2) ∧
      (2 * π) ^ 2 * (0.0380998 / 0.5 ^ 2) < (6.017 : ℝ)) ∧
    ((1.880 : ℝ) < ((3 * π / 2) ^ 2 - π ^ 2) * (0.0380998 / 0.5 ^ 2) ∧
      ((3 * π / 2) ^ 2 - π ^ 2) * (0.0380998 / 0.5 ^ 2) < (1.881 : ℝ)) := by
  obtain ⟨h1, h2⟩ := pi_sq_bounds
  have e : (0.0380998 : ℝ) / 0.5 ^ 2 = 0.1523992 := by norm_num
  rw [e]
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Half-angle form of `x(cos x - 1) + P sin x`, the function of the comb times `x`. -/
private lemma comb_half (P x : ℝ) :
    x * cos x + P * sin x - x = 2 * sin (x / 2) * (P * cos (x / 2) - x * sin (x / 2)) := by
  have hc := Real.cos_two_mul (x / 2)
  have hs := Real.sin_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hc hs
  have hp := Real.sin_sq_add_cos_sq (x / 2)
  rw [hc, hs]
  linear_combination (2 * x) * hp

/-- **§7.B, Example 11: the bottom of the first band.** For `P = 3π/2` the equation
`cos x + P sin(x)/x = 1` has a solution between `2.2504` and `2.2506` (Taylor bounds for the sine
and the cosine at `1.1252` and `1.1253`, then the intermediate value theorem). -/
theorem comb_first_edge :
    ∃ x : ℝ, 2.2504 < x ∧ x < 2.2506 ∧ cos x + 3 * π / 2 * sin x / x = 1 := by
  have hπ1 := Real.pi_gt_d6
  have hπ2 := Real.pi_lt_d6
  have c1 : (0.430995 : ℝ) < cos 1.1252 := by
    have h := Real.sum_lt_cos (x := (1.1252 : ℝ)) (by norm_num) (n := 6) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have s1 : sin 1.1252 < (0.902355 : ℝ) := by
    have h := Real.sin_lt_sum_of_pos (x := (1.1252 : ℝ)) (by norm_num) (n := 5) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have c2 : cos 1.1253 < (0.430908 : ℝ) := by
    have h := Real.cos_lt_sum (x := (1.1253 : ℝ)) (by norm_num) (n := 5) (by decide) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have s2 : (0.902390 : ℝ) < sin 1.1253 := by
    have h := Real.sum_lt_sin_of_pos (x := (1.1253 : ℝ)) (by norm_num) (n := 6) (by decide)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  let F : ℝ → ℝ := fun x => x * cos x + 3 * π / 2 * sin x - x
  have hF : ContinuousOn F (Set.Icc 2.2504 2.2506) := by
    apply Continuous.continuousOn
    fun_prop
  have hFa : 0 < F 2.2504 := by
    have e := comb_half (3 * π / 2) 2.2504
    rw [show (2.2504 : ℝ) / 2 = 1.1252 by norm_num] at e
    show 0 < 2.2504 * cos 2.2504 + 3 * π / 2 * sin 2.2504 - 2.2504
    rw [e]
    have hs0 : 0 < sin 1.1252 := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
    have hc0 : (0 : ℝ) < cos 1.1252 := lt_trans (by norm_num) c1
    have : 0 < 3 * π / 2 * cos 1.1252 - 2.2504 * sin 1.1252 := by
      nlinarith [mul_pos (sub_pos.2 hπ1) hc0]
    exact mul_pos (mul_pos two_pos hs0) this
  have hFb : F 2.2506 < 0 := by
    have e := comb_half (3 * π / 2) 2.2506
    rw [show (2.2506 : ℝ) / 2 = 1.1253 by norm_num] at e
    show 2.2506 * cos 2.2506 + 3 * π / 2 * sin 2.2506 - 2.2506 < 0
    rw [e]
    have hs0 : 0 < sin 1.1253 := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith)
    have hc0 : 0 < cos 1.1253 := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have : 3 * π / 2 * cos 1.1253 - 2.2506 * sin 1.1253 < 0 := by
      nlinarith [mul_pos (sub_pos.2 hπ2) hc0]
    exact mul_neg_of_pos_of_neg (mul_pos two_pos hs0) this
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Ioo' (by norm_num) hF ⟨hFb, hFa⟩
  refine ⟨x, hx1, hx2, ?_⟩
  have hx0 : x ≠ 0 := by linarith
  have hx' : x * cos x + 3 * π / 2 * sin x - x = 0 := hx
  field_simp
  linarith

end QMExamplesOne
