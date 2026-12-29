import Mathlib
import SpaceLean.QMPerturbation
import SpaceLean.QMSemiclassics
import SpaceLean.QMStatistics
import SpaceLean.QMFock

/-!
# Quantum mechanics by examples: tunnelling, heat, qubits and light
(lesson `qm_examples_tunnelling_heat_light`)

Eleven worked examples with numbers, each standing on a statement of Gustafson & Sigal,
*Mathematical Concepts of Quantum Mechanics* (book chapters 16–23) that the guides
`qm_paths_semiclassics`, `qm_statistics_open_systems` and `qm_photons_qed_rg` already state. This
file checks the algebra and the arithmetic of the examples: exact identities, integrals with an
elementary antiderivative, and two-sided bounds for the numbers the lesson prints. Constants are
typed as decimals: `h`, `c`, `e`, `k_B` exact (SI 2019), `α`, the masses and `mc²` rounded from
CODATA 2022.

* §1: the box of units.
* §2: the Bohr–Sommerfeld rule on a box and on a particle above a mirror (the area of a parabolic
  segment, the cubic equation of the levels, the numbers of the neutron).
* §3: Gamow's exponent of alpha decay (the angle integral, the substitution, the barrier factor,
  the prefactor, twenty-four orders of magnitude); a resonance as a pole (the transform of the
  decaying amplitude, the half-width, the lifetime from the line, three widths in numbers).
* §4: a thermal qubit and a thermal spin; black-body radiation (Planck's occupation, the classical
  limit, Wien's equation with its one root, the peaks of the Sun and of the cosmic background, the
  Stefan–Boltzmann constant, the temperature of the Sun, the density of photons).
* §5: a partial trace with its purity and entropy, a thousand records; the Lindblad generator
  with emission and dephasing, `1/T₂ = 1/(2T₁) + 1/T_φ`, the loss in one operation.
* §6: a red laser and shot noise (the Poisson variance); the rate of spontaneous emission of the
  `2p` state of hydrogen in closed form and in numbers; Bethe's estimate of the Lamb shift.

Not formalized (absent from Mathlib): the Airy function and its zeros, the Coulomb barrier
integral as a function of the nuclear radius with its numerical value, Planck's law as a theorem
about the Gibbs state of the photon field, Fermi's golden rule for the quantized field, Bethe's
average excitation energy. The measured values (half-lives, the width of the Z boson, the solar
constant, the Lamb shift) are quoted in the lesson and are not part of this file.
-/

open Filter Topology
open scoped Real
open Complex (I)

namespace QMExamplesLight

/-! ### Helpers: elementary bounds of the exponential -/

/-- `e^{n - δ} ≥ e^n (1 - δ)`. -/
private lemma exp_sub_lower (n δ : ℝ) : Real.exp n * (1 - δ) ≤ Real.exp (n - δ) := by
  have e : Real.exp (n - δ) = Real.exp n * Real.exp (-δ) := by rw [← Real.exp_add]; ring_nf
  have h := Real.add_one_le_exp (-δ)
  have hn := Real.exp_pos n
  rw [e]
  nlinarith

/-- `e^{n - δ} ≤ e^n/(1 + δ)` for `δ > -1`. -/
private lemma exp_sub_upper (n δ : ℝ) (hδ : -1 < δ) : Real.exp (n - δ) ≤ Real.exp n / (1 + δ) := by
  rw [le_div_iff₀ (by linarith)]
  have h := Real.add_one_le_exp δ
  have e : Real.exp n = Real.exp (n - δ) * Real.exp δ := by rw [← Real.exp_add]; ring_nf
  have hp := Real.exp_pos (n - δ)
  rw [e]
  nlinarith

/-- For `y > 0`: `y/(1 + y) ≤ 1 - e^{-y} < y`. -/
private lemma one_sub_exp_neg_bounds {y : ℝ} (hy : 0 < y) :
    y / (1 + y) ≤ 1 - Real.exp (-y) ∧ 1 - Real.exp (-y) < y := by
  constructor
  · have h := exp_sub_upper 0 y (by linarith)
    rw [Real.exp_zero, zero_sub] at h
    have e : y / (1 + y) = 1 - 1 / (1 + y) := by field_simp; ring
    rw [e]
    linarith
  · have h := Real.add_one_lt_exp (x := -y) (by linarith)
    linarith

/-- For `0 < u < 1`: `u/(1 + u) < tanh u < u/(1 - u)`. -/
private lemma tanh_small {u : ℝ} (h0 : 0 < u) (h1 : u < 1) :
    u / (1 + u) < Real.tanh u ∧ Real.tanh u < u / (1 - u) := by
  have ha := Real.exp_pos u
  have hb := Real.exp_pos (-u)
  have hab : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h2 : 2 * u + 1 < Real.exp u * Real.exp u := by
    rw [← Real.exp_add]
    have := Real.add_one_lt_exp (x := u + u) (by linarith)
    linarith
  have h3 : -(2 * u) + 1 < Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    have := Real.add_one_lt_exp (x := -u + -u) (by linarith)
    linarith
  rw [Real.tanh_eq]
  constructor
  · rw [div_lt_div_iff₀ (by linarith) (by positivity)]
    nlinarith [mul_pos hb (sub_pos.2 h2), mul_pos ha hb]
  · rw [div_lt_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_pos ha (sub_pos.2 h3), mul_pos ha hb]

/-- `ħ = h/2π` in joule seconds, from the six-digit bounds of `π`. -/
private lemma hbar_d6 :
    (1.0545717e-34 : ℝ) < 6.62607015e-34 / (2 * π) ∧ 6.62607015e-34 / (2 * π) < (1.0545721e-34 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-! ### §1: the box of units -/

/-- **§1.B, the box of units.** From the exact values of `h`, `c`, `e` and `k_B`:
`hc = 1239.84 eV nm`, `k_B = 8.61733 · 10⁻⁵ eV/K`, `h/k_B = 47.9924 mK/GHz`; with `π` to twenty
digits, `ħ = 6.58212 · 10⁻¹⁶ eV s` and `ħc = 197.327 eV nm`; with `α = 7.2973525643 · 10⁻³`,
`e²/4πε₀ = αħc = 1.43996 eV nm`. Every value is caught between two decimals that round to it. -/
theorem units_box :
    ((1239.84 : ℝ) < 6.62607015e-34 * 299792458 / 1.602176634e-19 * 1e9
        ∧ (6.62607015e-34 : ℝ) * 299792458 / 1.602176634e-19 * 1e9 < 1239.845)
      ∧ ((8.617325e-5 : ℝ) < 1.380649e-23 / 1.602176634e-19
        ∧ (1.380649e-23 : ℝ) / 1.602176634e-19 < 8.617335e-5)
      ∧ ((47.99235 : ℝ) < 6.62607015e-34 / 1.380649e-23 * 1e12
        ∧ (6.62607015e-34 : ℝ) / 1.380649e-23 * 1e12 < 47.99245)
      ∧ ((6.582115e-16 : ℝ) < 6.62607015e-34 / (2 * π) / 1.602176634e-19
        ∧ 6.62607015e-34 / (2 * π) / 1.602176634e-19 < (6.582125e-16 : ℝ))
      ∧ ((197.3265 : ℝ) < 6.62607015e-34 / (2 * π) * 299792458 / 1.602176634e-19 * 1e9
        ∧ 6.62607015e-34 / (2 * π) * 299792458 / 1.602176634e-19 * 1e9 < (197.3275 : ℝ))
      ∧ ((1.439955 : ℝ) < 7.2973525643e-3 * (6.62607015e-34 / (2 * π) * 299792458 / 1.602176634e-19 * 1e9)
        ∧ 7.2973525643e-3 * (6.62607015e-34 / (2 * π) * 299792458 / 1.602176634e-19 * 1e9)
          < (1.439965 : ℝ)) := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hπ := Real.pi_pos
  have a1 : (1.0545718e-34 : ℝ) < 6.62607015e-34 / (2 * π) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have a2 : 6.62607015e-34 / (2 * π) < (1.0545719e-34 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨by norm_num, by norm_num, by norm_num, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc (6.582115e-16 : ℝ) < 1.0545718e-34 / 1.602176634e-19 := by norm_num
      _ < _ := by gcongr
  · calc 6.62607015e-34 / (2 * π) / 1.602176634e-19 < (1.0545719e-34 : ℝ) / 1.602176634e-19 := by
          gcongr
      _ < _ := by norm_num
  · calc (197.3265 : ℝ) < 1.0545718e-34 * 299792458 / 1.602176634e-19 * 1e9 := by norm_num
      _ < _ := by gcongr
  · calc 6.62607015e-34 / (2 * π) * 299792458 / 1.602176634e-19 * 1e9
          < (1.0545719e-34 : ℝ) * 299792458 / 1.602176634e-19 * 1e9 := by gcongr
      _ < _ := by norm_num
  · calc (1.439955 : ℝ)
          < 7.2973525643e-3 * (1.0545718e-34 * 299792458 / 1.602176634e-19 * 1e9) := by norm_num
      _ < _ := by gcongr
  · calc 7.2973525643e-3 * (6.62607015e-34 / (2 * π) * 299792458 / 1.602176634e-19 * 1e9)
          < 7.2973525643e-3 * ((1.0545719e-34 : ℝ) * 299792458 / 1.602176634e-19 * 1e9) := by
          gcongr
      _ < _ := by norm_num

/-! ### §2: counting states by area -/

/-- **§2.A, the box.** Between two hard walls at the distance `L` the orbit of energy `E` is a
rectangle of area `2L√(2mE)` in the phase plane; this equals `2πħn` exactly when
`E = π²ħ²n²/(2mL²)`, the exact levels of the box. -/
theorem box_quantization {m L E ħ : ℝ} (hm : 0 < m) (hL : 0 < L) (hE : 0 ≤ E) (hħ : 0 < ħ)
    (n : ℕ) :
    2 * L * √(2 * m * E) = 2 * π * ħ * n ↔ E = π ^ 2 * ħ ^ 2 * n ^ 2 / (2 * m * L ^ 2) := by
  have hπ := Real.pi_pos
  have h0 : 0 ≤ π * ħ * n / L := by positivity
  constructor
  · intro h
    have h1 : √(2 * m * E) = π * ħ * n / L := by
      rw [eq_div_iff hL.ne']
      linarith
    have h2 : 2 * m * E = (π * ħ * n / L) ^ 2 := by
      rw [← h1, Real.sq_sqrt (by positivity)]
    rw [eq_div_iff (by positivity)]
    rw [div_pow] at h2
    field_simp at h2
    linarith
  · intro h
    have h1 : 2 * m * E = (π * ħ * n / L) ^ 2 := by
      rw [h]
      field_simp
    rw [h1, Real.sqrt_sq h0]
    field_simp

/-- **§2.B, the area under the parabola.** For a mass `m` above a mirror in the field `g` the lap
integral is `2∫₀^h √(2m(E - mgz)) dz = (4/3) h √(2mE)` with the turning height `h = E/(mg)`: two
thirds of the rectangle around the parabolic segment (Archimedes). -/
theorem bouncer_lap_integral {m g E : ℝ} (hm : 0 < m) (hg : 0 < g) (hE : 0 < E) :
    2 * ∫ z in (0 : ℝ)..E / (m * g), √(2 * m * (E - m * g * z)) =
      4 / 3 * (E / (m * g)) * √(2 * m * E) := by
  have key : ∀ z : ℝ, HasDerivAt
      (fun z : ℝ => -1 / (3 * m ^ 2 * g) * (2 * m * (E - m * g * z)) ^ (3 / 2 : ℝ))
      (√(2 * m * (E - m * g * z))) z := by
    intro z
    have h1 : HasDerivAt (fun z : ℝ => 2 * m * (E - m * g * z)) (-(2 * m ^ 2 * g)) z := by
      have h := (((hasDerivAt_id' z).const_mul (m * g)).const_sub E).const_mul (2 * m)
      convert h using 1
      ring
    have h2 := (h1.rpow_const (p := 3 / 2) (Or.inr (by norm_num))).const_mul
      (-1 / (3 * m ^ 2 * g))
    convert h2 using 1
    rw [Real.sqrt_eq_rpow]
    have e : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [e]
    field_simp
  have hint : IntervalIntegrable (fun z : ℝ => √(2 * m * (E - m * g * z))) MeasureTheory.volume 0
      (E / (m * g)) := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => key z) hint]
  have e1 : 2 * m * (E - m * g * (E / (m * g))) = 0 := by
    field_simp
    ring
  have e2 : 2 * m * (E - m * g * 0) = 2 * m * E := by ring
  have e3 : (2 * m * E) ^ (3 / 2 : ℝ) = √(2 * m * E) * (2 * m * E) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add_one (by positivity)]
  rw [e1, e2, Real.zero_rpow (by norm_num), e3]
  field_simp
  ring

/-- **§2.B, the rule for a particle above a mirror.** One hard wall and one soft turning point:
the area `(4/3) h √(2mE)` equals `2πħ(n - 1/4)` exactly when
`E³ = (m g² ħ²/2) (3π(n - 1/4)/2)²`, that is `E = ε₀ (3π(n - 1/4)/2)^{2/3}` with
`ε₀³ = m g² ħ²/2`. -/
theorem bouncer_quantization {m g E ħ : ℝ} (hm : 0 < m) (hg : 0 < g) (hE : 0 < E) (hħ : 0 < ħ)
    (n : ℕ) (hn : 1 ≤ n) :
    4 / 3 * (E / (m * g)) * √(2 * m * E) = 2 * π * ħ * (n - 1 / 4) ↔
      E ^ 3 = m * g ^ 2 * ħ ^ 2 / 2 * (3 * π / 2 * (n - 1 / 4)) ^ 2 := by
  have hπ := Real.pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : √(2 * m * E) ^ 2 = 2 * m * E := Real.sq_sqrt (by positivity)
  have hl : 0 ≤ 4 / 3 * (E / (m * g)) * √(2 * m * E) := by positivity
  have hr : 0 ≤ 2 * π * ħ * ((n : ℝ) - 1 / 4) := by
    have : 0 ≤ (n : ℝ) - 1 / 4 := by linarith
    positivity
  have hsq : (4 / 3 * (E / (m * g)) * √(2 * m * E)) ^ 2 = 32 * E ^ 3 / (9 * m * g ^ 2) := by
    rw [mul_pow, hs]
    field_simp
    ring
  rw [← sq_eq_sq₀ hl hr, hsq, div_eq_iff (by positivity)]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **§2.B, the numbers of the neutron.** With `m = 1.67493 · 10⁻²⁷ kg`, `g = 9.80665 m/s²` and
`ħ = h/2π`, the cube of the energy scale, `ε₀³ = m g² ħ²/2`, lies between the cubes of `0.6016`
and `0.6017 peV` (in joules); and the square `(3π/2 · 3/4)²`, the cube of the number of the rule
for `n = 1`, lies between the cubes of `2.3202` and `2.3203`. -/
theorem bouncer_numbers :
    ((0.6016e-12 * 1.602176634e-19 : ℝ) ^ 3 <
          1.67493e-27 * 9.80665 ^ 2 * (6.62607015e-34 / (2 * π)) ^ 2 / 2
        ∧ 1.67493e-27 * 9.80665 ^ 2 * (6.62607015e-34 / (2 * π)) ^ 2 / 2 <
          (0.6017e-12 * 1.602176634e-19 : ℝ) ^ 3)
      ∧ ((2.3202 : ℝ) ^ 3 < (3 * π / 2 * (1 - 1 / 4)) ^ 2
        ∧ (3 * π / 2 * (1 - 1 / 4)) ^ 2 < (2.3203 : ℝ) ^ 3) := by
  obtain ⟨a1, a2⟩ := hbar_d6
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have b1 : (1.0545717e-34 : ℝ) ^ 2 < (6.62607015e-34 / (2 * π)) ^ 2 :=
    pow_lt_pow_left₀ a1 (by norm_num) (by norm_num)
  have b2 : (6.62607015e-34 / (2 * π)) ^ 2 < (1.0545721e-34 : ℝ) ^ 2 :=
    pow_lt_pow_left₀ a2 (by positivity) (by norm_num)
  have c1 : (3.141592 : ℝ) ^ 2 < π ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have c2 : π ^ 2 < (3.141593 : ℝ) ^ 2 := pow_lt_pow_left₀ h2 Real.pi_pos.le (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-! ### §3: tunnelling and resonances -/

/-- **§3.A, Gamow's integral in the angle.** After the substitution `r = b cos²θ` the integral of
the barrier becomes `∫₀^{θ₀} 2 sin²θ dθ = θ₀ - sin θ₀ cos θ₀`. -/
theorem gamow_angle_integral (θ₀ : ℝ) :
    ∫ θ in (0 : ℝ)..θ₀, 2 * Real.sin θ ^ 2 = θ₀ - Real.sin θ₀ * Real.cos θ₀ := by
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp
  ring

/-- **§3.A, the substitution.** For `0 < θ < π/2` and `r = b cos²θ` the integrand `√(b/r - 1)`
times `|dr/dθ| = 2b cos θ sin θ` is `2b sin²θ`. -/
theorem gamow_substitution {b θ : ℝ} (hb : 0 < b) (h0 : 0 < θ) (h1 : θ < π / 2) :
    √(b / (b * Real.cos θ ^ 2) - 1) * (2 * b * Real.cos θ * Real.sin θ) =
      2 * b * Real.sin θ ^ 2 := by
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have e : b / (b * Real.cos θ ^ 2) - 1 = (Real.sin θ / Real.cos θ) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    have e1 : b / (b * Real.cos θ ^ 2) = 1 / Real.cos θ ^ 2 := by field_simp
    rw [e1, div_pow, eq_div_iff (by positivity)]
    field_simp
    linarith
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp

/-- **§3.A, the barrier factor.** With `cos θ₀ = √x`, `x = R/b` in `[0, 1]`, the value of the angle
integral is `arccos √x - √(x(1 - x))`; it lies between `0` and `π/2`, and it is `π/2` at `x = 0`
(a thick barrier) and `0` at `x = 1` (no barrier). -/
theorem gamow_factor {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.arccos √x - Real.sin (Real.arccos √x) * Real.cos (Real.arccos √x) =
        Real.arccos √x - √(x * (1 - x))
      ∧ 0 ≤ Real.arccos √x - √(x * (1 - x))
      ∧ Real.arccos √x - √(x * (1 - x)) ≤ π / 2
      ∧ Real.arccos √0 - √(0 * (1 - 0)) = π / 2
      ∧ Real.arccos √1 - √(1 * (1 - 1)) = 0 := by
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hs1 : √x ≤ 1 := Real.sqrt_le_one.2 h1
  have hsin : Real.sin (Real.arccos √x) = √(1 - x) := by
    rw [Real.sin_arccos, Real.sq_sqrt h0]
  have hcos : Real.cos (Real.arccos √x) = √x := Real.cos_arccos (by linarith) hs1
  have hprod : √(1 - x) * √x = √(x * (1 - x)) := by
    rw [mul_comm, ← Real.sqrt_mul h0]
  have e : Real.arccos √x - Real.sin (Real.arccos √x) * Real.cos (Real.arccos √x) =
      Real.arccos √x - √(x * (1 - x)) := by
    rw [hsin, hcos, hprod]
  refine ⟨e, ?_, ?_, by simp, by simp⟩
  · rw [← e, hcos]
    have hθ : 0 ≤ Real.arccos √x := Real.arccos_nonneg _
    have h2 : Real.sin (Real.arccos √x) ≤ Real.arccos √x := Real.sin_le hθ
    have h3 : 0 ≤ Real.sin (Real.arccos √x) := by rw [hsin]; exact Real.sqrt_nonneg _
    nlinarith
  · have h2 : Real.arccos √x ≤ π / 2 := Real.arccos_le_pi_div_two.2 hs0
    have h3 : 0 ≤ √(x * (1 - x)) := Real.sqrt_nonneg _
    linarith

/-- **§3.A, the exponent in terms of the velocity.** With `Q = μv²/2` and `b = 2Zk/Q`
(`k = e²/4πε₀`), the prefactor `(2/ħ) √(2μQ) b` of the barrier factor is `8Zk/(ħv)`, that is
`8Zαc/v`. -/
theorem gamow_prefactor {μ v Z k ħ : ℝ}
    (hμ : 0 < μ) (hv : 0 < v) (hħ : 0 < ħ) :
    2 / ħ * √(2 * μ * (μ * v ^ 2 / 2)) * (2 * Z * k / (μ * v ^ 2 / 2))
      = 8 * Z * k / (ħ * v) := by
  have e : 2 * μ * (μ * v ^ 2 / 2) = (μ * v) ^ 2 := by ring
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp
  ring

/-- **§3.A, twenty-four orders of magnitude.** The exponents `2γ = 32.29` (polonium-212) and
`87.99` (uranium-238) differ by `55.70`, and `e^{55.70}` lies between `1.5 · 10²⁴` and
`1.6 · 10²⁴`: this factor separates the two tunnelling probabilities. -/
theorem gamow_orders :
    (1.5e24 : ℝ) < Real.exp (87.99 - 32.29) ∧
      Real.exp (87.99 - 32.29) < 1.6e24 := by
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have h55 : Real.exp 55 = Real.exp 1 ^ 55 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h7 : Real.exp 0.7 ^ 10 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    norm_num
  have hsplit : Real.exp (87.99 - 32.29) = Real.exp 55 * Real.exp 0.7 := by
    rw [← Real.exp_add]
    norm_num
  have b1 : (2.0137 : ℝ) < Real.exp 0.7 := by
    by_contra h
    have h' : Real.exp 0.7 ≤ 2.0137 := not_lt.1 h
    have := pow_le_pow_left₀ (Real.exp_pos _).le h' 10
    rw [h7] at this
    have : (2.7182818283 : ℝ) ^ 7 < 2.0137 ^ 10 :=
      (pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)).trans_le this
    norm_num at this
  have b2 : Real.exp 0.7 < 2.0138 := by
    by_contra h
    have h' : (2.0138 : ℝ) ≤ Real.exp 0.7 := not_lt.1 h
    have := pow_le_pow_left₀ (by norm_num) h' 10
    rw [h7] at this
    have : (2.0138 : ℝ) ^ 10 < 2.7182818286 ^ 7 :=
      this.trans_lt (pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num))
    norm_num at this
  have c1 : (2.7182818283 : ℝ) ^ 55 < Real.exp 55 := by
    rw [h55]
    exact pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have c2 : Real.exp 55 < (2.7182818286 : ℝ) ^ 55 := by
    rw [h55]
    exact pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num)
  rw [hsplit]
  constructor
  · calc (1.5e24 : ℝ) < 2.7182818283 ^ 55 * 2.0137 := by norm_num
      _ < Real.exp 55 * Real.exp 0.7 := mul_lt_mul'' c1 b1 (by positivity) (by norm_num)
  · calc Real.exp 55 * Real.exp 0.7 < 2.7182818286 ^ 55 * 2.0138 :=
          mul_lt_mul'' c2 b2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ < 1.6e24 := by norm_num

/-- **§3.B, the transform of a decaying amplitude.** For `Γ > 0` and `ħ > 0` the amplitude
`a(t) = e^{-izt/ħ}` with `z = E_r - iΓ/2` has the transform
`∫₀^∞ e^{iEt/ħ} a(t) dt = iħ/(E - z)`: a pole at the complex energy `z`. -/
theorem resonance_transform {Γ ħ : ℝ} (hΓ : 0 < Γ) (hħ : 0 < ħ) (E Er : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Complex.exp (I * ((E : ℂ) - ((Er : ℂ) - I * Γ / 2)) / ħ * t) =
      I * ħ / ((E : ℂ) - ((Er : ℂ) - I * Γ / 2)) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ.ne'
  have ha : I * ((E : ℂ) - ((Er : ℂ) - I * Γ / 2)) / ħ =
      ((-(Γ / (2 * ħ)) : ℝ) : ℂ) + (((E - Er) / ħ : ℝ) : ℂ) * I := by
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  have hre : (I * ((E : ℂ) - ((Er : ℂ) - I * Γ / 2)) / ħ).re < 0 := by
    rw [ha]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    exact neg_neg_of_pos (by positivity)
  have hz : (E : ℂ) - ((Er : ℂ) - I * Γ / 2) ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  rw [integral_exp_mul_complex_Ioi hre 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  rw [Complex.I_sq]
  ring

/-- **§3.B, the width is the full width at half maximum.** At `E = E_r ± Γ/2` the line shape
`1/((E - E_r)² + Γ²/4)` is half of its value at `E_r`. -/
theorem lorentzian_half_maximum {Γ : ℝ} (hΓ : Γ ≠ 0) (Er : ℝ) :
    1 / ((Er + Γ / 2 - Er) ^ 2 + Γ ^ 2 / 4) = 1 / 2 * (1 / ((Er - Er) ^ 2 + Γ ^ 2 / 4))
      ∧ 1 / ((Er - Γ / 2 - Er) ^ 2 + Γ ^ 2 / 4) = 1 / 2 * (1 / ((Er - Er) ^ 2 + Γ ^ 2 / 4)) := by
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **§3.B, the lifetime from the line.** The squared transform `ħ²/((E - E_r)² + Γ²/4)`,
integrated over all energies and divided by `2πħ`, is the mean life `ħ/Γ`: Plancherel's identity
for the amplitude `a(t)` (from `QMPerturbation.lorentzian_integral`). -/
theorem lifetime_from_line {Γ ħ : ℝ} (hΓ : 0 < Γ) (hħ : 0 < ħ) (Er : ℝ) :
    (∫ E : ℝ, ħ ^ 2 / ((E - Er) ^ 2 + Γ ^ 2 / 4)) / (2 * π * ħ) = ħ / Γ := by
  have h := QMPerturbation.lorentzian_integral (Γ / 2) (by positivity)
  have e : ∀ E : ℝ, ħ ^ 2 / ((E - Er) ^ 2 + Γ ^ 2 / 4) =
      (2 * ħ ^ 2 / Γ) * (fun x : ℝ => (Γ / 2) / (x ^ 2 + (Γ / 2) ^ 2)) (E - Er) := by
    intro E
    have : (E - Er) ^ 2 + Γ ^ 2 / 4 ≠ 0 := by positivity
    have : (E - Er) ^ 2 + (Γ / 2) ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self (fun x : ℝ => (Γ / 2) / (x ^ 2 + (Γ / 2) ^ 2)) Er, h]
  have hπ := Real.pi_pos
  field_simp

/-- **§3.B, half-life and width.** The survival probability `e^{-Γt/ħ}` falls to one half at
`t = ħ ln 2/Γ`: so `Γ = ħ ln 2/t_{1/2}`. -/
theorem half_life_width {Γ ħ : ℝ} (hΓ : 0 < Γ) (hħ : 0 < ħ) :
    Real.exp (-(Γ * (ħ * Real.log 2 / Γ) / ħ)) = 1 / 2 := by
  have e : -(Γ * (ħ * Real.log 2 / Γ) / ħ) = Real.log (1 / 2) := by
    rw [one_div, Real.log_inv]
    field_simp
  rw [e, Real.exp_log (by norm_num)]

/-- **§3.B, three widths.** The width `Γ = ħ ln 2/t_{1/2}` in electronvolts lies between
`3.23 · 10⁻³³` and `3.24 · 10⁻³³` for uranium-238 (`4.468 · 10⁹` years of `3.15576 · 10⁷ s`) and
between `1.5 · 10⁻⁹` and `1.6 · 10⁻⁹` for polonium-212 (`294.3 ns`); the mean life `ħ/Γ` of the
Z boson (`Γ = 2.4955 GeV`) lies between `2.63 · 10⁻²⁵` and `2.64 · 10⁻²⁵ s`. -/
theorem width_numbers :
    ((3.23e-33 : ℝ) <
          6.62607015e-34 / (2 * π) / 1.602176634e-19 * Real.log 2 / (4.468e9 * 3.15576e7)
        ∧ 6.62607015e-34 / (2 * π) / 1.602176634e-19 * Real.log 2 / (4.468e9 * 3.15576e7) <
          (3.24e-33 : ℝ))
      ∧ ((1.5e-9 : ℝ) < 6.62607015e-34 / (2 * π) / 1.602176634e-19 * Real.log 2 / 294.3e-9
        ∧ 6.62607015e-34 / (2 * π) / 1.602176634e-19 * Real.log 2 / 294.3e-9 < (1.6e-9 : ℝ))
      ∧ ((2.63e-25 : ℝ) < 6.62607015e-34 / (2 * π) / 1.602176634e-19 / 2.4955e9
        ∧ 6.62607015e-34 / (2 * π) / 1.602176634e-19 / 2.4955e9 < (2.64e-25 : ℝ)) := by
  obtain ⟨a1, a2⟩ := hbar_d6
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have hπ := Real.pi_pos
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · calc (3.23e-33 : ℝ)
          < 1.0545717e-34 / 1.602176634e-19 * 0.6931471803 / (4.468e9 * 3.15576e7) := by norm_num
      _ < _ := by gcongr
  · calc 6.62607015e-34 / (2 * π) / 1.602176634e-19 * Real.log 2 / (4.468e9 * 3.15576e7)
          < (1.0545721e-34 : ℝ) / 1.602176634e-19 * 0.6931471808 / (4.468e9 * 3.15576e7) := by
          gcongr
      _ < _ := by norm_num
  · calc (1.5e-9 : ℝ) < 1.0545717e-34 / 1.602176634e-19 * 0.6931471803 / 294.3e-9 := by norm_num
      _ < _ := by gcongr
  · calc 6.62607015e-34 / (2 * π) / 1.602176634e-19 * Real.log 2 / 294.3e-9
          < (1.0545721e-34 : ℝ) / 1.602176634e-19 * 0.6931471808 / 294.3e-9 := by gcongr
      _ < _ := by norm_num
  · calc (2.63e-25 : ℝ) < 1.0545717e-34 / 1.602176634e-19 / 2.4955e9 := by norm_num
      _ < _ := by gcongr
  · calc 6.62607015e-34 / (2 * π) / 1.602176634e-19 / 2.4955e9
          < (1.0545721e-34 : ℝ) / 1.602176634e-19 / 2.4955e9 := by gcongr
      _ < _ := by norm_num

/-! ### §4: heat -/

/-- **§4.A, the excited population.** `1 - 1/(1 + e^{-x}) = 1/(1 + e^{x})`: in the Gibbs state of
a two-level system the upper level has the weight `1/(1 + e^{x})`, `x = hf/k_BT`. -/
theorem excited_population (x : ℝ) : 1 - 1 / (1 + Real.exp (-x)) = 1 / (1 + Real.exp x) := by
  have h := Real.exp_pos x
  rw [Real.exp_neg]
  field_simp
  ring

/-- **§4.A, the polarization.** The difference of the two populations of the Gibbs state is
`tanh(ε/2T)` (from `QMStatistics.gibbs_population`). -/
theorem polarization (ε T : ℝ) (hT : T ≠ 0) :
    1 / (1 + Real.exp (-ε / T)) - 1 / (1 + Real.exp (ε / T)) = Real.tanh (ε / (2 * T)) := by
  have h := QMStatistics.gibbs_population ε T hT
  have e : -ε / T = -(ε / T) := by ring
  rw [← excited_population (ε / T), ← e, h]
  ring

/-- **§4.A, a qubit of `5 GHz`.** The temperature `hf/k_B` lies between `0.23996` and `0.23997 K`;
the excited population `1/(1 + e^{hf/k_BT})` lies between `6.15 · 10⁻⁶` and `6.16 · 10⁻⁶` at
`T = 20 mK` and between `0.0832` and `0.0833` at `T = 100 mK`. -/
theorem qubit_numbers :
    ((0.23996 : ℝ) < 6.62607015e-34 * 5e9 / 1.380649e-23
        ∧ (6.62607015e-34 : ℝ) * 5e9 / 1.380649e-23 < 0.23997)
      ∧ ((6.15e-6 : ℝ) < 1 / (1 + Real.exp (6.62607015e-34 * 5e9 / (1.380649e-23 * 0.02)))
        ∧ 1 / (1 + Real.exp (6.62607015e-34 * 5e9 / (1.380649e-23 * 0.02))) < (6.16e-6 : ℝ))
      ∧ ((0.0832 : ℝ) < 1 / (1 + Real.exp (6.62607015e-34 * 5e9 / (1.380649e-23 * 0.1)))
        ∧ 1 / (1 + Real.exp (6.62607015e-34 * 5e9 / (1.380649e-23 * 0.1))) < (0.0833 : ℝ)) := by
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have h12 : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have a1 : (2.7182818283 : ℝ) ^ 12 < Real.exp 12 := by
    rw [h12]
    exact pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have a2 : Real.exp 12 < (2.7182818286 : ℝ) ^ 12 := by
    rw [h12]
    exact pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num)
  have h5 : Real.exp 2.4 ^ 5 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    norm_num
  have b1 : (11.0231 : ℝ) < Real.exp 2.4 := by
    by_contra h
    have h' : Real.exp 2.4 ≤ 11.0231 := not_lt.1 h
    have := pow_le_pow_left₀ (Real.exp_pos _).le h' 5
    rw [h5, ← h12] at this
    have : (2.7182818283 : ℝ) ^ 12 < 11.0231 ^ 5 := a1.trans_le this
    norm_num at this
  have b2 : Real.exp 2.4 < 11.0232 := by
    by_contra h
    have h' : (11.0232 : ℝ) ≤ Real.exp 2.4 := not_lt.1 h
    have := pow_le_pow_left₀ (by norm_num) h' 5
    rw [h5, ← h12] at this
    have : (11.0232 : ℝ) ^ 5 < 2.7182818286 ^ 12 := this.trans_lt a2
    norm_num at this
  -- the cold qubit: x = 12 - δ with 0.0018 < δ < 0.002
  have hc : (6.62607015e-34 * 5e9 / (1.380649e-23 * 0.02) : ℝ) =
      12 - (12 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.02)) := by ring
  have c1 := exp_sub_lower 12 (12 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.02))
  have c2 := exp_sub_upper 12 (12 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.02)) (by norm_num)
  rw [← hc] at c1 c2
  -- the warm qubit: x = 2.4 - δ with 0.000378 < δ < 0.000379
  have hw : (6.62607015e-34 * 5e9 / (1.380649e-23 * 0.1) : ℝ) =
      2.4 - (2.4 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.1)) := by ring
  have w1 := exp_sub_lower 2.4 (2.4 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.1))
  have w2 := exp_sub_upper 2.4 (2.4 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.1)) (by norm_num)
  rw [← hw] at w1 w2
  have d1 : (0.998 : ℝ) < 1 - (12 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.02)) := by norm_num
  have d2 : (1.0018 : ℝ) < 1 + (12 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.02)) := by norm_num
  have d3 : (0.999621 : ℝ) < 1 - (2.4 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.1)) := by norm_num
  have d4 : (1.000378 : ℝ) < 1 + (2.4 - 6.62607015e-34 * 5e9 / (1.380649e-23 * 0.1)) := by norm_num
  generalize (6.62607015e-34 * 5e9 / (1.380649e-23 * 0.02) : ℝ) = xc at c1 c2 d1 d2 ⊢
  generalize (6.62607015e-34 * 5e9 / (1.380649e-23 * 0.1) : ℝ) = xw at w1 w2 d3 d4 ⊢
  have ec1 : (162400 : ℝ) < Real.exp xc :=
    calc (162400 : ℝ) < 2.7182818283 ^ 12 * 0.998 := by norm_num
      _ < Real.exp 12 * (1 - (12 - xc)) := mul_lt_mul'' a1 d1 (by norm_num) (by norm_num)
      _ ≤ Real.exp xc := c1
  have ec2 : Real.exp xc < 162470 :=
    calc Real.exp xc ≤ Real.exp 12 / (1 + (12 - xc)) := c2
      _ < 2.7182818286 ^ 12 / 1.0018 := div_lt_div₀ a2 d2.le (by positivity) (by norm_num)
      _ < 162470 := by norm_num
  have ew1 : (11.0189 : ℝ) < Real.exp xw :=
    calc (11.0189 : ℝ) < 11.0231 * 0.999621 := by norm_num
      _ < Real.exp 2.4 * (1 - (2.4 - xw)) := mul_lt_mul'' b1 d3 (by norm_num) (by norm_num)
      _ ≤ Real.exp xw := w1
  have ew2 : Real.exp xw < 11.0191 :=
    calc Real.exp xw ≤ Real.exp 2.4 / (1 + (2.4 - xw)) := w2
      _ < 11.0232 / 1.000378 := div_lt_div₀ b2 d4.le (by norm_num) (by norm_num)
      _ < 11.0191 := by norm_num
  have px := Real.exp_pos xc
  have pw := Real.exp_pos xw
  refine ⟨⟨by norm_num, by norm_num⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- **§4.A, the thermal polarization of protons.** In a field of `9.4 T`
(`f = 42.577478461 MHz/T · 9.4 T`) at `300 K` the polarization `tanh(hf/2k_BT)` lies between
`3.20 · 10⁻⁵` and `3.21 · 10⁻⁵`: thirty-two protons in a million. -/
theorem nmr_polarization :
    (3.20e-5 : ℝ) <
        Real.tanh (6.62607015e-34 * (42.577478461e6 * 9.4) / (2 * (1.380649e-23 * 300)))
      ∧ Real.tanh (6.62607015e-34 * (42.577478461e6 * 9.4) / (2 * (1.380649e-23 * 300))) <
        (3.21e-5 : ℝ) := by
  obtain ⟨h1, h2⟩ := tanh_small
    (u := 6.62607015e-34 * (42.577478461e6 * 9.4) / (2 * (1.380649e-23 * 300)))
    (by norm_num) (by norm_num)
  constructor
  · refine lt_trans ?_ h1
    norm_num
  · refine lt_trans h2 ?_
    norm_num

/-- **§4.B, Planck's occupation.** A mode of energy `ε = ħω` in the Gibbs state at `β = 1/k_BT`
holds on average `e^{-βε}/(1 - e^{-βε}) = 1/(e^{βε} - 1)` photons: the Bose–Einstein distribution
of `QMFock.bose_einstein` with the fugacity `z = 1` (the number of photons is not conserved). -/
theorem planck_occupation {β ε : ℝ} (h : 0 < β * ε) :
    Real.exp (-(β * ε)) / (1 - Real.exp (-(β * ε))) = 1 / (Real.exp (β * ε) - 1) := by
  have h1 : (1 : ℝ) * Real.exp (-(β * ε)) < 1 := by
    rw [one_mul, Real.exp_lt_one_iff]
    linarith
  have h2 := QMFock.bose_einstein 1 β ε one_pos h1
  simpa using h2

/-- **§4.B, the classical limit (Rayleigh and Jeans).** For `0 < x < 1` the mean energy of a mode
in units of `k_BT`, `x/(e^x - 1)` with `x = ħω/k_BT`, lies between `1 - x` and `1`: equipartition
up to the relative error `x`. -/
theorem rayleigh_jeans {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    1 - x < x / (Real.exp x - 1) ∧ x / (Real.exp x - 1) < 1 := by
  have hlow := Real.add_one_lt_exp h0.ne'
  have hpos : 0 < Real.exp x - 1 := by linarith
  have hup : Real.exp x * (1 - x) < 1 := by
    have h := Real.add_one_lt_exp (x := -x) (by linarith)
    have hx := Real.exp_pos x
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_one hpos]
    linarith

/-- **§4.B, Wien's equation.** The derivative of Planck's shape `x⁵/(e^x - 1)` at `x ≠ 0` is
`x⁴ (5(e^x - 1) - x e^x)/(e^x - 1)²`, and the bracket vanishes exactly when
`5(1 - e^{-x}) = x`. -/
theorem wien_derivative {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => y ^ 5 / (Real.exp y - 1))
        (x ^ 4 * (5 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x
      ∧ (5 * (Real.exp x - 1) - x * Real.exp x = 0 ↔ 5 * (1 - Real.exp (-x)) = x) := by
  have hne : Real.exp x - 1 ≠ 0 := by
    intro h
    exact hx ((Real.exp_eq_one_iff x).1 (by linarith))
  have hp := Real.exp_pos x
  constructor
  · have h1 := (hasDerivAt_pow 5 x).div ((Real.hasDerivAt_exp x).sub_const 1) hne
    convert h1 using 1
    field_simp
    ring
  · have e : Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
    rw [e]
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      field_simp at h
      linarith

/-- For `0 < y < 4`: `y < 5(1 - e^{-y})`, so Wien's equation has no root there. -/
private lemma wien_small {y : ℝ} (h0 : 0 < y) (h4 : y < 4) : y < 5 * (1 - Real.exp (-y)) := by
  have h := exp_sub_upper 0 y (by linarith)
  rw [Real.exp_zero, zero_sub] at h
  have e : (1 : ℝ) / (1 + y) = 1 - y / (1 + y) := by field_simp; ring
  have h2 : y < 5 * (y / (1 + y)) := by
    rw [← mul_div_assoc, lt_div_iff₀ (by linarith)]
    nlinarith
  rw [e] at h
  linarith

/-- On `[2, ∞)` the function `5(1 - e^{-x}) - x` decreases strictly. -/
private lemma wien_anti {a b : ℝ} (ha : 2 ≤ a) (hab : a < b) :
    5 * (1 - Real.exp (-b)) - b < 5 * (1 - Real.exp (-a)) - a := by
  have hd : 0 < b - a := by linarith
  have h1 : -(b - a) + 1 < Real.exp (-(b - a)) := Real.add_one_lt_exp (by linarith)
  have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]
    ring_nf
  have h3 : Real.exp (-a) ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
  have h4 : Real.exp (-2) < 1 / 5 := by
    have e2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_natCast_mul]
      norm_num
    have h5 : (5 : ℝ) < Real.exp 2 := by
      rw [e2]
      nlinarith [Real.exp_one_gt_d9]
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h5
  have hpos := Real.exp_pos (-a)
  rw [h2]
  nlinarith [mul_pos hpos (sub_pos.2 h1), mul_pos hd (sub_pos.2 (lt_of_le_of_lt h3 h4))]

/-- **§4.B, the root of Wien's equation.** `5(1 - e^{-x}) = x` has exactly one positive solution,
and it lies between `4.965` and `4.9652`. -/
theorem wien_root :
    ∃ x : ℝ, (4.965 < x ∧ x < 4.9652) ∧ 5 * (1 - Real.exp (-x)) = x ∧
      ∀ y : ℝ, 0 < y → 5 * (1 - Real.exp (-y)) = y → y = x := by
  have hlo := Real.exp_one_gt_d9
  have hhi := Real.exp_one_lt_d9
  have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have a1 : (2.7182818283 : ℝ) ^ 5 < Real.exp 5 := by
    rw [h5]
    exact pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have a2 : Real.exp 5 < (2.7182818286 : ℝ) ^ 5 := by
    rw [h5]
    exact pow_lt_pow_left₀ hhi (Real.exp_pos 1).le (by norm_num)
  -- the sign at the left end: e^{4.965} > 143, so e^{-4.965} < 1/143 < 0.007
  have e1 : (143 : ℝ) < Real.exp 4.965 := by
    have h := exp_sub_lower 5 0.035
    have e : (5 - 0.035 : ℝ) = 4.965 := by norm_num
    rw [e] at h
    have h0 : (143 : ℝ) < 2.7182818283 ^ 5 * (1 - 0.035) := by norm_num
    have h1 : (2.7182818283 : ℝ) ^ 5 * (1 - 0.035) < Real.exp 5 * (1 - 0.035) := by gcongr
    exact h0.trans (h1.trans_le h)
  have s1 : 0 < 5 * (1 - Real.exp (-4.965)) - 4.965 := by
    have h : Real.exp (-4.965) < 1 / 143 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) e1
    have h0 : (1 : ℝ) / 143 < 0.007 := by norm_num
    linarith
  -- the sign at the right end: e^{4.9652} < 143.5, so e^{-4.9652} > 1/143.5 > 0.00696
  have e2 : Real.exp 4.9652 < 143.5 := by
    have h := exp_sub_upper 5 0.0348 (by norm_num)
    have e : (5 - 0.0348 : ℝ) = 4.9652 := by norm_num
    rw [e] at h
    have h0 : Real.exp 5 / (1 + 0.0348) < 2.7182818286 ^ 5 / (1 + 0.0348) := by gcongr
    have h1 : (2.7182818286 : ℝ) ^ 5 / (1 + 0.0348) < 143.5 := by norm_num
    exact (h.trans_lt h0).trans h1
  have s2 : 5 * (1 - Real.exp (-4.9652)) - 4.9652 < 0 := by
    have h : 1 / 143.5 < Real.exp (-4.9652) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos _) e2
    have h0 : (0.00696 : ℝ) < 1 / 143.5 := by norm_num
    linarith
  have hcont : Continuous fun x : ℝ => 5 * (1 - Real.exp (-x)) - x := by fun_prop
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Ioo' (a := (4.965 : ℝ)) (b := 4.9652) (by norm_num)
    hcont.continuousOn ⟨s2, s1⟩
  have hroot : 5 * (1 - Real.exp (-x)) = x := by
    have : 5 * (1 - Real.exp (-x)) - x = 0 := hgx
    linarith
  refine ⟨x, hx, hroot, ?_⟩
  intro y hy0 hy
  have hy4 : 4 ≤ y := by
    by_contra h
    have := wien_small hy0 (not_le.1 h)
    linarith
  have hx1 := hx.1
  rcases lt_trichotomy y x with h | h | h
  · have := wien_anti (by linarith) h
    linarith
  · exact h
  · have := wien_anti (by linarith) h
    linarith

/-- **§4.B, Wien's law in numbers.** For every `x` between `4.965` and `4.9652` (the root of
Wien's equation is there, `wien_root`) the constant `b = hc/(x k_B)` lies between `2.8977` and
`2.8979 mm K`; the peak `b/T` of the Sun (`5772 K`) lies between `502.0` and `502.1 nm`, the peak
of the cosmic background (`2.7255 K`) between `1.0631` and `1.0633 mm`. -/
theorem wien_peaks {x : ℝ} (h1 : 4.965 < x) (h2 : x < 4.9652) :
    ((2.8977e-3 : ℝ) < 6.62607015e-34 * 299792458 / (x * 1.380649e-23)
        ∧ 6.62607015e-34 * 299792458 / (x * 1.380649e-23) < (2.8979e-3 : ℝ))
      ∧ ((502.0e-9 : ℝ) < 6.62607015e-34 * 299792458 / (x * 1.380649e-23) / 5772
        ∧ 6.62607015e-34 * 299792458 / (x * 1.380649e-23) / 5772 < (502.1e-9 : ℝ))
      ∧ ((1.0631e-3 : ℝ) < 6.62607015e-34 * 299792458 / (x * 1.380649e-23) / 2.7255
        ∧ 6.62607015e-34 * 299792458 / (x * 1.380649e-23) / 2.7255 < (1.0633e-3 : ℝ)) := by
  have hx : 0 < x := by linarith
  have b1 : (2.89772e-3 : ℝ) < 6.62607015e-34 * 299792458 / (x * 1.380649e-23) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have b2 : 6.62607015e-34 * 299792458 / (x * 1.380649e-23) < (2.89784e-3 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith
  · rw [lt_div_iff₀ (by norm_num)]
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    linarith

/-- **§4.B, the Stefan–Boltzmann constant.** `σ = 2π⁵k_B⁴/(15h³c²)` lies between
`5.6703 · 10⁻⁸` and `5.6704 · 10⁻⁸ W m⁻² K⁻⁴`. -/
theorem stefan_boltzmann_value :
    (5.6703e-8 : ℝ) < 2 * π ^ 5 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2)
      ∧ 2 * π ^ 5 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2) <
        (5.6704e-8 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have p1 : (3.141592 : ℝ) ^ 5 < π ^ 5 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have p2 : π ^ 5 < (3.141593 : ℝ) ^ 5 := pow_lt_pow_left₀ h2 Real.pi_pos.le (by norm_num)
  constructor
  · calc (5.6703e-8 : ℝ)
          < 2 * 3.141592 ^ 5 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2) := by
          norm_num
      _ < _ := by gcongr
  · calc 2 * π ^ 5 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2)
          < 2 * (3.141593 : ℝ) ^ 5 * 1.380649e-23 ^ 4 / (15 * 6.62607015e-34 ^ 3 * 299792458 ^ 2) := by
          gcongr
      _ < _ := by norm_num

/-- **§4.B, the temperature of the Sun from the solar constant.** For every `σ` between
`5.6703 · 10⁻⁸` and `5.6704 · 10⁻⁸` (`stefan_boltzmann_value`) the temperature `T` with
`σT⁴θ² = S`, `S = 1361 W/m²`, `θ = 6.957 · 10⁸ m / 1.495978707 · 10¹¹ m`, satisfies
`5771⁴ < T⁴ < 5773⁴`. -/
theorem solar_temperature {σ : ℝ} (h1 : 5.6703e-8 < σ) (h2 : σ < 5.6704e-8) :
    (5771 : ℝ) ^ 4 < 1361 / (σ * (6.957e8 / 1.495978707e11) ^ 2)
      ∧ 1361 / (σ * (6.957e8 / 1.495978707e11) ^ 2) < (5773 : ℝ) ^ 4 := by
  have hσ : 0 < σ := by linarith
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

/-- **§4.B, the photons of the cosmic background.** For every `ζ` between `1.2020` and `1.2021`
(Apéry's constant `ζ(3) = 1.2020569…` is taken from tables) the density `16πζ (k_BT/hc)³` at
`T = 2.7255 K` lies between `410.6` and `410.8` photons per cubic centimetre. -/
theorem photon_density {ζ : ℝ} (h1 : 1.2020 < ζ) (h2 : ζ < 1.2021) :
    (410.6e6 : ℝ) < 16 * π * ζ * (1.380649e-23 * 2.7255 / (6.62607015e-34 * 299792458)) ^ 3
      ∧ 16 * π * ζ * (1.380649e-23 * 2.7255 / (6.62607015e-34 * 299792458)) ^ 3 <
        (410.8e6 : ℝ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hζ : 0 < ζ := by linarith
  constructor
  · calc (410.6e6 : ℝ)
          < 16 * 3.141592 * 1.2020 * (1.380649e-23 * 2.7255 / (6.62607015e-34 * 299792458)) ^ 3 := by
          norm_num
      _ < _ := by gcongr
  · calc 16 * π * ζ * (1.380649e-23 * 2.7255 / (6.62607015e-34 * 299792458)) ^ 3
          < 16 * 3.141593 * 1.2021 * (1.380649e-23 * 2.7255 / (6.62607015e-34 * 299792458)) ^ 3 := by
          gcongr
      _ < _ := by norm_num

/-! ### §5: qubits in an environment -/

/-- The coefficient matrix of the state `cos θ |00⟩ + sin θ |11⟩` of two qubits. -/
noncomputable def schmidtC (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), 0; 0, (Real.sin θ : ℂ)]

/-- **§5.A, the reduced state.** Tracing the second qubit out of `cos θ |00⟩ + sin θ |11⟩` leaves
the diagonal matrix with the entries `cos²θ` and `sin²θ` (from `QMConcepts.ptrace_pure`). -/
theorem schmidt_reduced (θ : ℝ) :
    QMConcepts.ptrace (Matrix.vecMulVec (fun p : Fin 2 × Fin 2 => schmidtC θ p.1 p.2)
        (star fun p : Fin 2 × Fin 2 => schmidtC θ p.1 p.2)) =
      !![(Real.cos θ : ℂ) ^ 2, 0; 0, (Real.sin θ : ℂ) ^ 2] := by
  rw [QMConcepts.ptrace_pure]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schmidtC, Matrix.mul_apply, Fin.sum_univ_two, pow_two, -Complex.ofReal_cos,
      -Complex.ofReal_sin]

/-- **§5.A, the purity.** `cos⁴θ + sin⁴θ = 1 - sin²(2θ)/2`; at `θ = π/6` the two weights are `3/4`
and `1/4`, and the purity is `5/8`. -/
theorem schmidt_purity (θ : ℝ) :
    Real.cos θ ^ 4 + Real.sin θ ^ 4 = 1 - Real.sin (2 * θ) ^ 2 / 2
      ∧ Real.cos (π / 6) ^ 2 = 3 / 4 ∧ Real.sin (π / 6) ^ 2 = 1 / 4
      ∧ Real.cos (π / 6) ^ 4 + Real.sin (π / 6) ^ 4 = 5 / 8 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc : Real.cos (π / 6) ^ 2 = 3 / 4 := by
    rw [Real.cos_pi_div_six, div_pow, h3]
    norm_num
  have hs : Real.sin (π / 6) ^ 2 = 1 / 4 := by
    rw [Real.sin_pi_div_six]
    norm_num
  refine ⟨?_, hc, hs, ?_⟩
  · have h := Real.sin_sq_add_cos_sq θ
    rw [Real.sin_two_mul]
    nlinarith
  · have e1 : Real.cos (π / 6) ^ 4 = (Real.cos (π / 6) ^ 2) ^ 2 := by ring
    have e2 : Real.sin (π / 6) ^ 4 = (Real.sin (π / 6) ^ 2) ^ 2 := by ring
    rw [e1, e2, hc, hs]
    norm_num

/-- **§5.A, the entropy.** The von Neumann entropy of the weights `3/4` and `1/4` is the binary
entropy `H(1/4) = 2 ln 2 - (3/4) ln 3`; it lies between `0.5623` and `0.5624` nats, that is
between `0.8112` and `0.8113` bits. -/
theorem entropy_quarter :
    Real.binEntropy (1 / 4) = 2 * Real.log 2 - 3 / 4 * Real.log 3
      ∧ (0.5623 : ℝ) < Real.binEntropy (1 / 4) ∧ Real.binEntropy (1 / 4) < 0.5624
      ∧ (0.8112 : ℝ) < Real.binEntropy (1 / 4) / Real.log 2
      ∧ Real.binEntropy (1 / 4) / Real.log 2 < 0.8113 := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have t1 := Real.log_three_gt_d9
  have t2 := Real.log_three_lt_d9
  have e : Real.binEntropy (1 / 4) = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
    have e4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have e43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), e4]
    unfold Real.binEntropy
    rw [show ((1 : ℝ) / 4)⁻¹ = 4 by norm_num, show ((1 : ℝ) - 1 / 4)⁻¹ = 4 / 3 by norm_num, e4, e43]
    ring
  have hpos : 0 < Real.log 2 := by linarith
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [e]
    linarith
  · rw [e]
    linarith
  · rw [e, lt_div_iff₀ hpos]
    linarith
  · rw [e, div_lt_iff₀ hpos]
    linarith

/-- **§5.A, a thousand records.** With the overlap `cos(0.1)` of the two records that one
scattered particle can carry, a thousand particles multiply the coherence by `cos(0.1)^1000`,
which lies between `6.68 · 10⁻³` and `6.69 · 10⁻³`. -/
theorem records_number :
    (6.68e-3 : ℝ) < Real.cos 0.1 ^ 1000 ∧ Real.cos 0.1 ^ 1000 < 6.69e-3 := by
  have h1 := Real.sum_lt_cos (x := (0.1 : ℝ)) (by norm_num) (n := 4) (by decide) (by norm_num)
  have h2 := Real.cos_le_one_sub_sq_div_two_add_pow_four (0.1 : ℝ)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  have c1 : (0.9950041652 : ℝ) < Real.cos 0.1 := by linarith
  have c2 : Real.cos 0.1 ≤ (0.9950041667 : ℝ) := by linarith
  -- the thousandth power in three steps of ten, with twelve decimals kept at each step
  have e : Real.cos 0.1 ^ 1000 = ((Real.cos 0.1 ^ 10) ^ 10) ^ 10 := by
    rw [← pow_mul, ← pow_mul]
  have p1 : (0.951149945928 : ℝ) < Real.cos 0.1 ^ 10 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ c1 (by norm_num) (by norm_num))
  have q1 : Real.cos 0.1 ^ 10 < (0.951149960268 : ℝ) :=
    lt_of_le_of_lt (pow_le_pow_left₀ (by linarith) c2 10) (by norm_num)
  have p2 : (0.606024072459 : ℝ) < (Real.cos 0.1 ^ 10) ^ 10 :=
    lt_trans (by norm_num) (pow_lt_pow_left₀ p1 (by norm_num) (by norm_num))
  have q2 : (Real.cos 0.1 ^ 10) ^ 10 < (0.606024163828 : ℝ) :=
    lt_trans (pow_lt_pow_left₀ q1 (by positivity) (by norm_num)) (by norm_num)
  rw [e]
  constructor
  · exact lt_trans (by norm_num) (pow_lt_pow_left₀ p2 (by norm_num) (by norm_num))
  · exact lt_trans (pow_lt_pow_left₀ q2 (by positivity) (by norm_num)) (by norm_num)

/-- The Lindblad generator with the jump operators `d |0⟩⟨1|` and `s σ_z`. -/
private lemma t1_t2_generator_aux (ω d s : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    QMStatistics.lindblad (QMStatistics.qubitH ω)
        ![(d : ℂ) • QMStatistics.lower, (s : ℂ) • Reflections.σz] ρ =
      !![(d : ℂ) ^ 2 * ρ 1 1, (I * ω - (d : ℂ) ^ 2 / 2 - 2 * (s : ℂ) ^ 2) * ρ 0 1;
        (-(I * ω) - (d : ℂ) ^ 2 / 2 - 2 * (s : ℂ) ^ 2) * ρ 1 0, -(d : ℂ) ^ 2 * ρ 1 1] := by
  ext i j
  simp only [QMStatistics.lindblad, QMStatistics.dissipator, Fin.sum_univ_two, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  fin_cases i <;> fin_cases j <;>
    simp [QMStatistics.lower, Reflections.σz, QMStatistics.qubitH] <;> ring

/-- **§5.B, emission and dephasing in one generator.** With the jump operators `√Γ₁ |0⟩⟨1|`
(emission at the rate `Γ₁ = 1/T₁`) and `√(γ/2) σ_z` (pure dephasing at the rate `γ = 1/T_φ`) the
Lindblad equation of the qubit reads, entry by entry, `ρ̇₁₁ = -Γ₁ρ₁₁` and
`ρ̇₀₁ = (iω - Γ₁/2 - γ) ρ₀₁`. -/
theorem t1_t2_generator (ω Γ₁ γ : ℝ) (h1 : 0 ≤ Γ₁) (hγ : 0 ≤ γ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    QMStatistics.lindblad (QMStatistics.qubitH ω)
        ![(Real.sqrt Γ₁ : ℂ) • QMStatistics.lower, (Real.sqrt (γ / 2) : ℂ) • Reflections.σz] ρ =
      !![(Γ₁ : ℂ) * ρ 1 1, (I * ω - (Γ₁ : ℂ) / 2 - γ) * ρ 0 1;
        (-(I * ω) - (Γ₁ : ℂ) / 2 - γ) * ρ 1 0, -(Γ₁ : ℂ) * ρ 1 1] := by
  have e1 : ((Real.sqrt Γ₁ : ℝ) : ℂ) ^ 2 = (Γ₁ : ℂ) := by exact_mod_cast Real.sq_sqrt h1
  have e2 : ((Real.sqrt (γ / 2) : ℝ) : ℂ) ^ 2 = (γ : ℂ) / 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ γ / 2)
  have e3 : 2 * ((γ : ℂ) / 2) = γ := by ring
  rw [t1_t2_generator_aux, e1, e2, e3]

/-- **§5.B, the three times.** If `1/T₂ = 1/(2T₁) + 1/T_φ`, then `T₂ = 2T₁T_φ/(2T₁ + T_φ)`, which
is less than `2T₁` and less than `T_φ`; for `T₁ = T_φ = 100` the value is `200/3`. -/
theorem t2_formula {T₁ Tφ T₂ : ℝ} (h1 : 0 < T₁) (hφ : 0 < Tφ) (h2 : 0 < T₂)
    (h : 1 / T₂ = 1 / (2 * T₁) + 1 / Tφ) :
    T₂ = 2 * T₁ * Tφ / (2 * T₁ + Tφ) ∧ T₂ < 2 * T₁ ∧ T₂ < Tφ
      ∧ (2 * 100 * 100 / (2 * 100 + 100) : ℝ) = 200 / 3 := by
  have e : T₂ = 2 * T₁ * Tφ / (2 * T₁ + Tφ) := by
    field_simp at h
    rw [eq_div_iff (by positivity)]
    linarith
  refine ⟨e, ?_, ?_, by norm_num⟩
  · rw [e, div_lt_iff₀ (by positivity)]
    nlinarith
  · rw [e, div_lt_iff₀ (by positivity)]
    nlinarith

/-- **§5.B, the coherence decays at the rate `1/T₂`.** The solution
`e^{(iω - 1/(2T₁) - 1/T_φ)t} b` of the equation of `ρ₀₁` has the modulus
`e^{-(1/(2T₁) + 1/T_φ)t} |b|` (from `QMStatistics.coherence_decay`). -/
theorem coherence_t2 (ω T₁ Tφ : ℝ) (b : ℂ) (t : ℝ) :
    ‖Complex.exp ((I * ω - ((1 / (2 * T₁) + 1 / Tφ : ℝ) : ℂ)) * t) * b‖ =
      Real.exp (-(1 / (2 * T₁) + 1 / Tφ) * t) * ‖b‖ :=
  (QMStatistics.coherence_decay ω (1 / (2 * T₁) + 1 / Tφ) b t).2

/-- **§5.B, the loss in one operation.** For an operation of `50 ns`: `1 - e^{-t/T₁}` with
`T₁ = 100 μs` lies between `4.99 · 10⁻⁴` and `5.0 · 10⁻⁴`, and `1 - e^{-t/T₂}` with
`T₂ = 200/3 μs` between `7.49 · 10⁻⁴` and `7.5 · 10⁻⁴`. -/
theorem operation_losses :
    ((4.99e-4 : ℝ) < 1 - Real.exp (-(50e-9 / 100e-6))
        ∧ 1 - Real.exp (-(50e-9 / 100e-6)) < (5.0e-4 : ℝ))
      ∧ ((7.49e-4 : ℝ) < 1 - Real.exp (-(50e-9 / (200 / 3 * 1e-6)))
        ∧ 1 - Real.exp (-(50e-9 / (200 / 3 * 1e-6))) < (7.5e-4 : ℝ)) := by
  obtain ⟨a1, a2⟩ := one_sub_exp_neg_bounds (y := (50e-9 / 100e-6 : ℝ)) (by norm_num)
  obtain ⟨b1, b2⟩ := one_sub_exp_neg_bounds (y := (50e-9 / (200 / 3 * 1e-6) : ℝ)) (by norm_num)
  refine ⟨⟨lt_of_lt_of_le (by norm_num) a1, lt_of_lt_of_le a2 (by norm_num)⟩,
    ⟨lt_of_lt_of_le (by norm_num) b1, lt_of_lt_of_le b2 (by norm_num)⟩⟩

/-- **§5.B, the damping channel is the same decay.** With `γ = 1 - e^{-t/T₁}` the factor
`√(1 - γ)` that the amplitude-damping channel of `QMStatistics.damping_matrix` puts on the
coherence is `e^{-t/(2T₁)}`: without dephasing, `T₂ = 2T₁`. -/
theorem damping_coherence (t T₁ : ℝ) :
    √(1 - (1 - Real.exp (-(t / T₁)))) = Real.exp (-(t / (2 * T₁))) := by
  have e : 1 - (1 - Real.exp (-(t / T₁))) = Real.exp (-(t / (2 * T₁))) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    have : ((2 : ℕ) : ℝ) * -(t / (2 * T₁)) = -(t / T₁) := by
      push_cast
      ring
    rw [this]
    ring
  rw [e, Real.sqrt_sq (Real.exp_pos _).le]

/-! ### §6: light -/

/-- **§6.A, a red laser in numbers.** The photon energy `hc/λ` at the vacuum wavelength
`632.991 nm` lies between `1.9587` and `1.9588 eV`; a beam of one milliwatt carries between
`3.186 · 10¹⁵` and `3.187 · 10¹⁵` photons per second; a pulse of one nanosecond holds `N` photons
with `1785² < N < 1786²`. -/
theorem laser_numbers :
    ((1.9587 : ℝ) < 6.62607015e-34 * 299792458 / 632.991e-9 / 1.602176634e-19
        ∧ (6.62607015e-34 : ℝ) * 299792458 / 632.991e-9 / 1.602176634e-19 < 1.9588)
      ∧ ((3.186e15 : ℝ) < 1e-3 / (6.62607015e-34 * 299792458 / 632.991e-9)
        ∧ (1e-3 : ℝ) / (6.62607015e-34 * 299792458 / 632.991e-9) < 3.187e15)
      ∧ ((1785 : ℝ) ^ 2 < 1e-3 / (6.62607015e-34 * 299792458 / 632.991e-9) * 1e-9
        ∧ (1e-3 : ℝ) / (6.62607015e-34 * 299792458 / 632.991e-9) * 1e-9 < 1786 ^ 2) := by
  norm_num

/-- **§6.A, the second factorial moment of a Poisson distribution** is `s²`:
`∑ n(n - 1) e^{-s} sⁿ/n! = s²`. -/
theorem poisson_factorial_moment (s : ℝ) :
    HasSum (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * (Real.exp (-s) * (s ^ n / n.factorial)))
      (s ^ 2) := by
  have h := (QMFock.poisson_total s).mul_left (s ^ 2)
  rw [mul_one] at h
  rw [← hasSum_nat_add_iff' 2]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul,
    Nat.cast_one, sub_self, mul_zero, zero_add, sub_zero]
  convert h using 1
  funext n
  rw [Nat.factorial_succ, Nat.factorial_succ]
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **§6.A, shot noise.** The photon number of a coherent state is Poisson distributed with the
mean `s` (`QMFock.poisson_mean`), and its variance is `s` too: `∑ (n - s)² e^{-s} sⁿ/n! = s`. The
spread of the count is `√s`. -/
theorem poisson_variance (s : ℝ) :
    HasSum (fun n : ℕ =>
      ((n : ℝ) - s) ^ 2 * (Real.exp (-s) * (s ^ n / n.factorial))) s := by
  have h2 := poisson_factorial_moment s
  have h1 := (QMFock.poisson_mean s).mul_left (1 - 2 * s)
  have h0 := (QMFock.poisson_total s).mul_left (s ^ 2)
  have h := (h2.add h1).add h0
  convert h using 1
  · funext n
    ring
  · ring

/-- **§6.B, the dipole matrix element.** The radial integral is
`∫₀^∞ ρ⁴ e^{-3ρ/2} dρ = 4!/(3/2)⁵ = 256/81` (from `QMPerturbation.exp_moment`); with the
normalizations `2` and `1/(2√6)` of the two radial functions and the angular factor `1/3`, the
squared matrix element of `r` between `1s` and `2p` is `2¹⁵/3¹⁰` in units of `a₀²`. -/
theorem dipole_matrix_element :
    (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ 4 * Real.exp (-(3 / 2 * ρ)) = 256 / 81)
      ∧ (1 / 3 * (2 * (1 / (2 * √6)) * (256 / 81)) ^ 2 = (2 : ℝ) ^ 15 / 3 ^ 10) := by
  constructor
  · rw [QMPerturbation.exp_moment 4 (3 / 2) (by norm_num)]
    norm_num [Nat.factorial]
  · have h6 : (√6 : ℝ) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have e : (2 * (1 / (2 * √6)) * (256 / 81) : ℝ) ^ 2 = (256 / 81) ^ 2 / (√6) ^ 2 := by
      field_simp
    rw [e, h6]
    norm_num

/-- **§6.B, the rate in closed form.** With `ħω = (3/8) α² mc²` and `a₀ = ħ/(mcα)` the rate
`A = (4αω³/3c²) (2¹⁵/3¹⁰) a₀²` equals `(2/3)⁸ α⁵ mc²/ħ`, and `A/ω = (2¹¹/3⁹) α³`. -/
theorem einstein_closed_form {α m c ħ : ℝ} (hα : 0 < α) (hm : 0 < m) (hc : 0 < c) (hħ : 0 < ħ) :
    4 * α * (3 / 8 * α ^ 2 * m * c ^ 2 / ħ) ^ 3 / (3 * c ^ 2) * ((2 : ℝ) ^ 15 / 3 ^ 10)
          * (ħ / (m * c * α)) ^ 2 = (2 / 3) ^ 8 * α ^ 5 * m * c ^ 2 / ħ
      ∧ (2 / 3) ^ 8 * α ^ 5 * m * c ^ 2 / ħ / (3 / 8 * α ^ 2 * m * c ^ 2 / ħ) =
        (2 : ℝ) ^ 11 / 3 ^ 9 * α ^ 3 := by
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- **§6.B, the rate in numbers.** With `α = 7.2973525643 · 10⁻³` and `mc² = 510998.95 eV`, the
rate `(2/3)⁸ α⁵ mc²/ħ` lies between `6.268 · 10⁸` and `6.269 · 10⁸ s⁻¹`; divided by `1 + m_e/m_p`
it lies between `6.264 · 10⁸` and `6.266 · 10⁸ s⁻¹`, so the lifetime lies between `1.596` and
`1.597 ns`; and `A/ω = (2¹¹/3⁹) α³` lies between `4.04 · 10⁻⁸` and `4.05 · 10⁻⁸`. -/
theorem einstein_numbers :
    ((6.268e8 : ℝ) <
          (2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 / (6.62607015e-34 / (2 * π) / 1.602176634e-19)
        ∧ (2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 /
            (6.62607015e-34 / (2 * π) / 1.602176634e-19) < (6.269e8 : ℝ))
      ∧ ((6.264e8 : ℝ) <
          (2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 /
            (6.62607015e-34 / (2 * π) / 1.602176634e-19) / (1 + 9.1093837e-31 / 1.67262193e-27)
        ∧ (2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 /
            (6.62607015e-34 / (2 * π) / 1.602176634e-19) / (1 + 9.1093837e-31 / 1.67262193e-27) <
          (6.266e8 : ℝ))
      ∧ ((1.596e-9 : ℝ) <
          1 / ((2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 /
            (6.62607015e-34 / (2 * π) / 1.602176634e-19) / (1 + 9.1093837e-31 / 1.67262193e-27))
        ∧ 1 / ((2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 /
            (6.62607015e-34 / (2 * π) / 1.602176634e-19) / (1 + 9.1093837e-31 / 1.67262193e-27)) <
          (1.597e-9 : ℝ))
      ∧ ((4.04e-8 : ℝ) < (2 : ℝ) ^ 11 / 3 ^ 9 * 7.2973525643e-3 ^ 3
        ∧ (2 : ℝ) ^ 11 / 3 ^ 9 * 7.2973525643e-3 ^ 3 < 4.05e-8) := by
  obtain ⟨a1, a2⟩ := hbar_d6
  have hπ := Real.pi_pos
  -- the rate for an infinitely heavy nucleus, between two decimals
  have A1 : (6.2682e8 : ℝ) <
      (2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 / (6.62607015e-34 / (2 * π) / 1.602176634e-19) :=
    calc (6.2682e8 : ℝ)
        < (2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 / (1.0545721e-34 / 1.602176634e-19) := by
          norm_num
      _ < _ := by gcongr
  have A2 : (2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 /
      (6.62607015e-34 / (2 * π) / 1.602176634e-19) < (6.2684e8 : ℝ) :=
    calc (2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 / (6.62607015e-34 / (2 * π) / 1.602176634e-19)
        < (2 / 3) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 / ((1.0545717e-34 : ℝ) / 1.602176634e-19) := by
          gcongr
      _ < _ := by norm_num
  generalize (2 / 3 : ℝ) ^ 8 * 7.2973525643e-3 ^ 5 * 510998.95 /
      (6.62607015e-34 / (2 * π) / 1.602176634e-19) = A at A1 A2 ⊢
  have B1 : (6.2647e8 : ℝ) < A / (1 + 9.1093837e-31 / 1.67262193e-27) :=
    calc (6.2647e8 : ℝ) < 6.2682e8 / (1 + 9.1093837e-31 / 1.67262193e-27) := by norm_num
      _ < _ := by gcongr
  have B2 : A / (1 + 9.1093837e-31 / 1.67262193e-27) < (6.2651e8 : ℝ) :=
    calc A / (1 + 9.1093837e-31 / 1.67262193e-27)
        < 6.2684e8 / (1 + 9.1093837e-31 / 1.67262193e-27) := by gcongr
      _ < _ := by norm_num
  generalize A / (1 + 9.1093837e-31 / 1.67262193e-27) = B at B1 B2 ⊢
  have hB : 0 < B := by linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, ⟨by norm_num, by norm_num⟩⟩
  · rw [lt_div_iff₀ hB]
    nlinarith
  · rw [div_lt_iff₀ hB]
    nlinarith

/-- **§6.C, Bethe's formula in one constant.** With `Ry = α²mc²/2` the shift
`(8α³/3π) Ry ln(mc²/⟨E⟩)/n³` for `n = 2` and `⟨E⟩ = 17.8 Ry` is `(α⁵mc²/6π) ln(2/(17.8 α²))`:
the electron mass enters only through the overall scale. -/
theorem bethe_formula {α mc2 : ℝ} (hα : 0 < α) (hm : 0 < mc2) :
    8 * α ^ 3 / (3 * π) * (α ^ 2 * mc2 / 2) / 2 ^ 3 * Real.log (mc2 / (17.8 * (α ^ 2 * mc2 / 2))) =
      α ^ 5 * mc2 / (6 * π) * Real.log (2 / (17.8 * α ^ 2)) := by
  have hπ := Real.pi_pos
  have e : mc2 / (17.8 * (α ^ 2 * mc2 / 2)) = 2 / (17.8 * α ^ 2) := by
    field_simp
  rw [e]
  field_simp
  ring

/-- **§6.C, Bethe's number.** With `α = 7.2973525643 · 10⁻³`, Bethe's logarithm
`ln(2/(17.8 α²))` lies between `7.654` and `7.655`; the shift `(α⁵mc²/6π) ln(2/(17.8 α²))` with
`mc² = 510998.95 eV`, divided by `h`, lies between `1038` and `1039 MHz`. -/
theorem bethe_number :
    ((7.654 : ℝ) < Real.log (2 / (17.8 * 7.2973525643e-3 ^ 2))
        ∧ Real.log (2 / (17.8 * 7.2973525643e-3 ^ 2)) < 7.655)
      ∧ ((1038e6 : ℝ) < 7.2973525643e-3 ^ 5 * (510998.95 * 1.602176634e-19) / (6 * π)
            * Real.log (2 / (17.8 * 7.2973525643e-3 ^ 2)) / 6.62607015e-34
        ∧ 7.2973525643e-3 ^ 5 * (510998.95 * 1.602176634e-19) / (6 * π)
            * Real.log (2 / (17.8 * 7.2973525643e-3 ^ 2)) / 6.62607015e-34 < (1039e6 : ℝ)) := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_two_lt_d9
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  have hπ := Real.pi_pos
  -- the argument is 2¹¹ q with q = 1.03026…
  have hsplit : (2 / (17.8 * 7.2973525643e-3 ^ 2) : ℝ) =
      2 ^ 11 * (1 + (2 / (17.8 * 7.2973525643e-3 ^ 2) / 2 ^ 11 - 1)) := by ring
  have hx0 : (0 : ℝ) ≤ 2 / (17.8 * 7.2973525643e-3 ^ 2) / 2 ^ 11 - 1 := by norm_num
  have hlog : Real.log (2 / (17.8 * 7.2973525643e-3 ^ 2)) =
      11 * Real.log 2 + Real.log (1 + (2 / (17.8 * 7.2973525643e-3 ^ 2) / 2 ^ 11 - 1)) := by
    conv_lhs => rw [hsplit]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have u1 := Real.le_log_one_add_of_nonneg hx0
  have u2 := Real.log_le_sub_one_of_pos
    (x := 1 + (2 / (17.8 * 7.2973525643e-3 ^ 2) / 2 ^ 11 - 1)) (by norm_num)
  have v1 : (0.0297 : ℝ) < 2 * (2 / (17.8 * 7.2973525643e-3 ^ 2) / 2 ^ 11 - 1) /
      (2 / (17.8 * 7.2973525643e-3 ^ 2) / 2 ^ 11 - 1 + 2) := by norm_num
  have v2 : 1 + (2 / (17.8 * 7.2973525643e-3 ^ 2) / 2 ^ 11 - 1) - 1 < (0.0303 : ℝ) := by norm_num
  have L1 : (7.654 : ℝ) < Real.log (2 / (17.8 * 7.2973525643e-3 ^ 2)) := by
    rw [hlog]
    linarith
  have L2 : Real.log (2 / (17.8 * 7.2973525643e-3 ^ 2)) < 7.655 := by
    rw [hlog]
    linarith
  refine ⟨⟨L1, L2⟩, ?_, ?_⟩
  · calc (1038e6 : ℝ) < 7.2973525643e-3 ^ 5 * (510998.95 * 1.602176634e-19) / (6 * 3.141593)
            * 7.654 / 6.62607015e-34 := by norm_num
      _ < _ := by gcongr
  · calc 7.2973525643e-3 ^ 5 * (510998.95 * 1.602176634e-19) / (6 * π)
            * Real.log (2 / (17.8 * 7.2973525643e-3 ^ 2)) / 6.62607015e-34
          < 7.2973525643e-3 ^ 5 * (510998.95 * 1.602176634e-19) / (6 * 3.141592)
            * 7.655 / 6.62607015e-34 := by gcongr
      _ < _ := by norm_num

end QMExamplesLight
