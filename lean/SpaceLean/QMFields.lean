import Mathlib
import SpaceLean.QMPerturbation
import SpaceLean.QMSpectrum

/-!
Photons, non-relativistic QED and the renormalization group (lesson `qm_photons_qed_rg`;
Gustafson & Sigal, book chapters 21–24). Every statement names the section of the lesson it checks.

* **§1 The quantum field.** The Klein–Gordon dispersion on plane waves (`plane_wave_tt`,
  `plane_wave_xx`, `kg_dispersion`, `group_velocity`, `group_velocity_lt_one`); one mode as an
  oscillator (`amplitude_energy`, `amplitude_flow`, `amplitude_bracket`); the commutation relations
  in any algebra (`field_ccr`, `zero_point`, `modes_commute`); the ground-state representation on
  polynomials (`gaussian_density`, `gaussian_variance`, `conjugated_annihilation`,
  `conjugated_creation`, `gaussian_ccr`, `gaussian_number`, `hermite_number`,
  `hermite_ground_rep`); Wick ordering (`wick_two`, `wick_four`, `hermite_four`, `comm_aeval`,
  `wick_hermite_step`); Fock states (`annihilate_power`, `number_power`, `fock_norm`,
  `fock_orthogonal`, `sector_energies`, `mass_gap`); the transverse projection
  (`transverse_idem`, `transverse_kills`, `transverse_fixes`, `transverse_trace`,
  `two_polarizations`).
* **§2 Non-relativistic QED.** `minimal_coupling`, `interaction_split`, `uv_shell`,
  `hartree_ev`, `fiber_invariant`, `rescaling_charge`, `rescaling_coulomb`, `coupling_number`,
  `field_energy_bound`, `kato_rellich_scalar`, `resolvent_bounds`, the pull-through formula
  (`pull_through`, `pull_through_adjoint`, `pull_through_resolvent`, `pull_through_two_modes`,
  `n_photon_energy`), mass (`mass_free`, `effective_mass_newton`, `vacuum_is_ground`,
  `vacuum_not_ground`).
* **§3 Radiation.** `coulomb_dilation`, `rotated_ray`, `dilation_field_energy`, the commutator
  expansion (`exp_smul_neg_mul`, `hadamard_two`, `pauli_fierz_expansion`, `pauli_fierz_shift`), the smooth
  Feshbach–Schur map in any ring (`smooth_fs_intertwine`, `smooth_fs_kernel`,
  `smooth_fs_forward`), the resolvent sandwich (`sandwich_bound`, `sandwich_inverse`).
* **§4 Renormalization group.** `scaling_exponent`, `one_photon_scaling`, `raw_marginal`,
  `pauli_fierz_irrelevant`, `field_energy_scaling`, `gap_lemma`, `decimation_example`,
  `toy_renormalization`, `fixed_line`, `relevant_escapes`, `irrelevant_dies`, `gamma_sum`, `tuning_cauchy`, `prod_le_exp_sum`,
  `telescoping_bound`, `dressing_nonzero`, `below_e_positive`, `cone_tip`.

What Lean does not follow here: Mathlib has no Fock space, no second quantization, no Gaussian
measure on a space of distributions with its Wick ordering, no unbounded self-adjoint operators
(Kato–Rellich), no direct integrals, no complex deformation and no renormalization map. The
statements below are the algebra, the calculus and the numbers on which those constructions run.
-/

namespace QMFields

open Real Complex Polynomial

/-! ## §1.C, §1.F, §2.F: the algebra of one mode -/

section Algebra
variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- §1.C. With `[a, a*] = 1`, `φ = s (a + a*)` and `π = -i t (a - a*)`, where `2 s t = 1`
(the lesson has `s = (2ω)^{-1/2}`, `t = (ω/2)^{1/2}`): `[φ, π] = i`. -/
theorem field_ccr (a b : A) (h : a * b - b * a = 1) (s t : ℂ) (hst : 2 * s * t = 1) :
    (s • (a + b)) * ((-I * t) • (a - b)) - ((-I * t) • (a - b)) * (s • (a + b))
      = I • (1 : A) := by
  have e : (a + b) * (a - b) - (a - b) * (a + b) = -(a * b - b * a) - (a * b - b * a) := by
    noncomm_ring
  have e2 : (-(1 : A) - 1) = (-2 : ℂ) • (1 : A) := by rw [neg_smul, two_smul]; abel
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-I * t) s, ← smul_sub, e, h, e2, smul_smul]
  congr 1
  linear_combination (I) * hst

/-- §1.F. The zero-point energy of one mode: with `s² = 1/(2ω)`, `t² = ω/2`,
`½(π² + ω²φ²) = ω a*a + ω/2`. -/
theorem zero_point (a b : A) (h : a * b - b * a = 1) (s t ω : ℂ) (hs : 2 * ω * s ^ 2 = 1)
    (ht : 2 * t ^ 2 = ω) :
    (1 / 2 : ℂ) • (((-I * t) • (a - b)) ^ 2 + ω ^ 2 • (s • (a + b)) ^ 2)
      = ω • (b * a) + (ω / 2) • (1 : A) := by
  have h' : a * b = b * a + 1 := by rw [← h]; abel
  have e1 : (a - b) ^ 2 = a * a - 2 • (b * a) - 1 + b * b := by
    rw [pow_two, sub_mul, mul_sub, mul_sub, h']; abel
  have e2 : (a + b) ^ 2 = a * a + 2 • (b * a) + 1 + b * b := by
    rw [pow_two, add_mul, mul_add, mul_add, h']; abel
  have c1 : (-I * t) ^ 2 = -(ω / 2) := by
    rw [mul_pow, neg_sq, I_sq]; linear_combination (-1 / 2 : ℂ) * ht
  have c2 : ω ^ 2 * s ^ 2 = ω / 2 := by linear_combination (ω / 2) * hs
  rw [_root_.smul_pow, _root_.smul_pow, smul_smul, c1, c2, e1, e2]
  module

/-- §1.C (Problem 21.10). Two modes: if `a₁, b₁` commute with `a₂, b₂`, the number operator
`b₁a₁ + b₂a₂` commutes with the energy `ω₁ b₁a₁ + ω₂ b₂a₂`. -/
theorem modes_commute (a1 b1 a2 b2 : A) (haa : Commute a1 a2) (hab : Commute a1 b2)
    (hba : Commute b1 a2) (hbb : Commute b1 b2) (ω1 ω2 : ℂ) :
    Commute (b1 * a1 + b2 * a2) (ω1 • (b1 * a1) + ω2 • (b2 * a2)) := by
  have h12 : Commute (b1 * a1) (b2 * a2) :=
    (hbb.mul_right hba).mul_left (hab.mul_right haa)
  exact ((Commute.refl _).smul_right ω1 |>.add_right (h12.smul_right ω2)).add_left
    ((h12.symm.smul_right ω1).add_right ((Commute.refl _).smul_right ω2))

omit [Algebra ℂ A] in
/-- §1.F. Wick ordering of the square in one mode: `(a + a*)² = a*² + 2a*a + a² + 1`. -/
theorem wick_two (a b : A) (h : a * b - b * a = 1) :
    (a + b) ^ 2 = (b ^ 2 + 2 • (b * a) + a ^ 2) + 1 := by
  have h' : a * b = b * a + 1 := by rw [← h]; abel
  rw [pow_two, add_mul, mul_add, mul_add, h', pow_two, pow_two]; abel

omit [Algebra ℂ A] in
/-- §1.F. Wick ordering of the fourth power in one mode, with `φ = a + a*` and `⟨Ω, φ²Ω⟩ = 1`:
`:φ⁴: = φ⁴ - 6φ² + 3`, the Hermite polynomial `He₄`. -/
theorem wick_four (a b : A) (h : a * b - b * a = 1) :
    b ^ 4 + 4 • (b ^ 3 * a) + 6 • (b ^ 2 * a ^ 2) + 4 • (b * a ^ 3) + a ^ 4
      = (a + b) ^ 4 - 6 • (a + b) ^ 2 + 3 • (1 : A) := by
  have h' : a * b = b * a + 1 := by rw [← h]; abel
  have h'' : ∀ x : A, a * (b * x) = b * (a * x) + x := by
    intro x; rw [← mul_assoc, h', add_mul, one_mul, mul_assoc]
  simp only [pow_succ, pow_zero, one_mul, mul_add, add_mul, mul_assoc, h', h'', mul_one,
    smul_add]
  abel

omit [Algebra ℂ A] in
/-- §1.F. A derivation in disguise: if `[a, φ] = 1`, then `a p(φ) = p(φ) a + p'(φ)` for every
polynomial `p`. -/
theorem comm_aeval (a φ : A) (h : a * φ - φ * a = 1) (p : ℤ[X]) :
    a * aeval φ p = aeval φ p * a + aeval φ (derivative p) := by
  have h' : a * φ = φ * a + 1 := by rw [← h]; abel
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | monomial n c =>
    induction n with
    | zero =>
      simp only [monomial_zero_left, aeval_C, derivative_C, map_zero, add_zero]
      exact (Algebra.commutes _ _).symm
    | succ n ih =>
      have e : (monomial (n + 1) c : ℤ[X]) = monomial n c * X := by
        rw [monomial_mul_X]
      rw [e, derivative_mul, derivative_X, mul_one, map_add, map_mul, map_mul, aeval_X,
        ← mul_assoc, ih, add_mul, mul_assoc, h', mul_add, mul_one, mul_assoc]
      have hc : aeval φ (derivative (monomial n c : ℤ[X])) * φ
          = aeval φ (derivative (monomial n c : ℤ[X]) * X) := by
        rw [map_mul, aeval_X]
      rw [hc]; abel

omit [Algebra ℂ A] in
/-- §1.F, "Wick ordering is the Hermite expansion", one mode with `φ = a + a*`, `c = 1`: the
Hermite polynomials of `φ` obey the recursion of normal-ordered powers,
`He_{n+1}(φ) = a* He_n(φ) + He_n(φ) a`. -/
theorem wick_hermite_step (a b : A) (h : a * b - b * a = 1) (n : ℕ) :
    aeval (a + b) (hermite (n + 1)) = b * aeval (a + b) (hermite n) + aeval (a + b) (hermite n) * a := by
  have hφ : a * (a + b) - (a + b) * a = 1 := by rw [← h]; noncomm_ring
  have := comm_aeval a (a + b) hφ (hermite n)
  rw [hermite_succ, map_sub, map_mul, aeval_X, add_mul, this]
  abel

/-- §2.F. The pull-through formula for polynomials: if `a H = (H + ω) a`, then
`a p(H) = p(H + ω) a` for every polynomial `p`. -/
theorem pull_through (a H : A) (ω : ℂ) (h : a * H = (H + algebraMap ℂ A ω) * a) (p : ℂ[X]) :
    a * aeval H p = aeval (H + algebraMap ℂ A ω) p * a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial n c =>
    induction n with
    | zero =>
      simp only [monomial_zero_left, aeval_C]
      exact (Algebra.commutes _ _).symm
    | succ n ih =>
      have e : (monomial (n + 1) c : ℂ[X]) = monomial n c * X := by rw [monomial_mul_X]
      rw [e, map_mul, map_mul, aeval_X, aeval_X, ← mul_assoc, ih, mul_assoc, h, mul_assoc]

/-- §2.F. The second pull-through formula: if `H a* = a* (H + ω)`, then
`p(H) a* = a* p(H + ω)`. -/
theorem pull_through_adjoint (b H : A) (ω : ℂ) (h : H * b = b * (H + algebraMap ℂ A ω))
    (p : ℂ[X]) : aeval H p * b = b * aeval (H + algebraMap ℂ A ω) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial n c =>
    induction n with
    | zero =>
      simp only [monomial_zero_left, aeval_C]
      exact Algebra.commutes _ _
    | succ n ih =>
      have e : (monomial (n + 1) c : ℂ[X]) = X * monomial n c := by rw [X_mul_monomial]
      rw [e, map_mul, map_mul, aeval_X, aeval_X, mul_assoc, ih, ← mul_assoc, h, mul_assoc]

/-- §2.F. The pull-through formula for a resolvent: if `a H = (H + ω) a`, `R` inverts `H - z`
and `R'` inverts `H + ω - z` from the left, then `a R = R' a`. -/
theorem pull_through_resolvent (a H R R' : A) (ω z : ℂ)
    (h : a * H = (H + algebraMap ℂ A ω) * a)
    (hR : (H - algebraMap ℂ A z) * R = 1)
    (hR' : R' * (H + algebraMap ℂ A ω - algebraMap ℂ A z) = 1) : a * R = R' * a := by
  have e : a * (H - algebraMap ℂ A z) = (H + algebraMap ℂ A ω - algebraMap ℂ A z) * a := by
    rw [mul_sub, h, sub_mul, Algebra.commutes z a]
  calc a * R = R' * (H + algebraMap ℂ A ω - algebraMap ℂ A z) * (a * R) := by rw [hR', one_mul]
    _ = R' * (a * ((H - algebraMap ℂ A z) * R)) := by
      rw [mul_assoc, ← mul_assoc _ a R, ← e, mul_assoc]
    _ = R' * a := by rw [hR, mul_one]

/-- §2.F. The hypothesis of the pull-through formula holds for two modes: with
`[a₁, b₁] = 1` and `a₁` commuting with `a₂, b₂`, the energy `H = ω₁ b₁a₁ + ω₂ b₂a₂` satisfies
`a₁ H = (H + ω₁) a₁`: removing a quantum of mode 1 lowers the energy by `ω₁`. -/
theorem pull_through_two_modes (a1 b1 a2 b2 : A) (h : a1 * b1 - b1 * a1 = 1)
    (haa : Commute a1 a2) (hab : Commute a1 b2) (ω1 ω2 : ℂ) :
    a1 * (ω1 • (b1 * a1) + ω2 • (b2 * a2))
      = (ω1 • (b1 * a1) + ω2 • (b2 * a2) + algebraMap ℂ A ω1) * a1 := by
  have h' : a1 * b1 = b1 * a1 + 1 := by rw [← h]; abel
  have h2 : a1 * (b2 * a2) = b2 * a2 * a1 := (hab.mul_right haa).eq
  rw [mul_add, mul_smul_comm, mul_smul_comm, ← mul_assoc, h', h2, add_mul, add_mul, add_mul,
    one_mul, smul_add, smul_mul_assoc, smul_mul_assoc, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  abel

end Algebra

/-! ## §2.C, §3.G, §4.D: identities in a ring -/

section RingIdentities
variable {R : Type*} [Ring R]

/-- §2.C. Minimal coupling expanded: `(p - eA)² = p² - e(pA + Ap) + e²A²` when the number `e`
is central. -/
theorem minimal_coupling (p A e : R) (he : ∀ x : R, e * x = x * e) :
    (p - e * A) ^ 2 = p ^ 2 - e * (p * A + A * p) + e ^ 2 * A ^ 2 := by
  have h1 : p * (e * A) = e * (p * A) := by rw [← mul_assoc, ← he, mul_assoc]
  have h2 : e * A * (e * A) = e ^ 2 * A ^ 2 := by
    rw [mul_assoc, ← mul_assoc A, ← he, pow_two, pow_two]; simp only [mul_assoc]
  rw [pow_two, sub_mul, mul_sub, mul_sub, h1, h2, mul_add, pow_two p, mul_assoc]
  abel

/-- §3.G, §4.D. The engine of the smooth Feshbach–Schur map, `H Q = χ F(H)`, in any ring:
`χ² + χ̄² = 1`, `H₀` commutes with `χ` and `χ̄`, and `R` is a right inverse of `H₀ + χ̄ W χ̄`. -/
theorem smooth_fs_intertwine (H0 W χ χb Rb : R) (hpart : χ * χ + χb * χb = 1)
    (h0 : H0 * χ = χ * H0) (h0b : H0 * χb = χb * H0)
    (hR : (H0 + χb * W * χb) * Rb = 1) :
    (H0 + W) * (χ - χb * Rb * χb * W * χ)
      = χ * (H0 + χ * W * χ - χ * W * χb * Rb * χb * W * χ) := by
  have hχ : χ * χ = 1 - χb * χb := eq_sub_of_add_eq hpart
  have key : H0 * Rb = 1 - χb * W * χb * Rb := by
    rw [eq_sub_iff_add_eq, ← add_mul]; exact hR
  have e1 : (H0 + W) * (χ - χb * Rb * χb * W * χ)
      = H0 * χ + W * χ - χb * (H0 * Rb) * χb * W * χ - W * χb * Rb * χb * W * χ := by
    rw [add_mul, mul_sub, mul_sub]
    simp only [← mul_assoc, h0b]
    abel
  have e2 : χ * (H0 + χ * W * χ - χ * W * χb * Rb * χb * W * χ)
      = H0 * χ + (χ * χ) * W * χ - (χ * χ) * W * χb * Rb * χb * W * χ := by
    rw [mul_sub, mul_add, h0]
    simp only [← mul_assoc]
  rw [e1, e2, key, hχ]
  noncomm_ring

/-- §4.D, Thm 24.4 (ii): if `F(H) φ = 0`, then `H (Q φ) = 0`. -/
theorem smooth_fs_kernel (H0 W χ χb Rb φ : R) (hpart : χ * χ + χb * χb = 1)
    (h0 : H0 * χ = χ * H0) (h0b : H0 * χb = χb * H0)
    (hR : (H0 + χb * W * χb) * Rb = 1)
    (hF : (H0 + χ * W * χ - χ * W * χb * Rb * χb * W * χ) * φ = 0) :
    (H0 + W) * ((χ - χb * Rb * χb * W * χ) * φ) = 0 := by
  rw [← mul_assoc, smooth_fs_intertwine H0 W χ χb Rb hpart h0 h0b hR, mul_assoc, hF, mul_zero]

/-- §4.D, Thm 24.4 (i): if `H ψ = 0`, then `F(H) (χ ψ) = 0`; here `R` is a left inverse of
`H₀ + χ̄ W χ̄`. -/
theorem smooth_fs_forward (H0 W χ χb Rb ψ : R) (hpart : χ * χ + χb * χb = 1)
    (h0 : H0 * χ = χ * H0) (h0b : H0 * χb = χb * H0)
    (hR : Rb * (H0 + χb * W * χb) = 1) (hψ : (H0 + W) * ψ = 0) :
    (H0 + χ * W * χ - χ * W * χb * Rb * χb * W * χ) * (χ * ψ) = 0 := by
  have hW : W * ψ = W * (χ * (χ * ψ)) + W * (χb * (χb * ψ)) := by
    rw [← mul_add, ← mul_assoc, ← mul_assoc, ← add_mul, hpart, one_mul]
  -- the complement component is slaved: `χ̄ψ = -R χ̄ W χ (χψ)`
  have h1 : (H0 + χb * W * χb) * (χb * ψ) = -(χb * W * χ * (χ * ψ)) := by
    have : χb * ((H0 + W) * ψ) = 0 := by rw [hψ, mul_zero]
    rw [add_mul, mul_add, hW, ← mul_assoc χb H0, ← h0b] at this
    rw [eq_neg_iff_add_eq_zero, ← this]
    noncomm_ring
  have h2 : χb * ψ = -(Rb * (χb * W * χ * (χ * ψ))) := by
    have := congrArg (Rb * ·) h1
    simp only [← mul_assoc Rb (H0 + χb * W * χb), hR, one_mul, mul_neg] at this
    exact this
  have h3 : (H0 + χ * W * χ - χ * W * χb * Rb * χb * W * χ) * (χ * ψ)
      = H0 * χ * ψ + χ * W * (χ * (χ * ψ)) + χ * W * χb * (-(Rb * (χb * W * χ * (χ * ψ)))) := by
    noncomm_ring
  rw [h3, ← h2, h0]
  have : χ * ((H0 + W) * ψ) = 0 := by rw [hψ, mul_zero]
  rw [add_mul, mul_add, hW] at this
  rw [← this]
  noncomm_ring

end RingIdentities

/-! ## §1.B: the Klein–Gordon field and its modes -/

section KleinGordon

/-- The second derivative of `e^{cs + d}` in a real variable. -/
theorem wave_second (c d : ℂ) (t : ℝ) :
    deriv (deriv (fun s : ℝ => cexp (c * s + d))) t = c ^ 2 * cexp (c * t + d) := by
  have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ => cexp (c * s + d)) (c * cexp (c * s + d)) s := by
    intro s
    exact ((((hasDerivAt_id' (s : ℂ)).const_mul c).add_const d).cexp.comp_ofReal).congr_deriv
      (by ring)
  have h2 : deriv (fun s : ℝ => cexp (c * s + d)) = fun s : ℝ => c * cexp (c * s + d) :=
    funext fun s => (h1 s).deriv
  rw [h2, ((h1 t).const_mul c).deriv]
  ring

/-- §1.B. The plane wave `φ = e^{i(kx - ωt)}`: `∂_t² φ = -ω² φ`. -/
theorem plane_wave_tt (k ω x t : ℝ) :
    deriv (deriv (fun s : ℝ => cexp (I * (k * x - ω * s)))) t
      = -(ω : ℂ) ^ 2 * cexp (I * (k * x - ω * t)) := by
  have hf : (fun s : ℝ => cexp (I * (k * x - ω * s)))
      = fun s : ℝ => cexp (-(I * ω) * s + I * k * x) := by
    funext s; congr 1; ring
  have hc : (-(I * (ω : ℂ))) ^ 2 = -(ω : ℂ) ^ 2 := by rw [neg_sq, mul_pow, I_sq]; ring
  rw [hf, wave_second, hc, show -(I * (ω : ℂ)) * t + I * k * x = I * (k * x - ω * t) by ring]

/-- §1.B. The plane wave `φ = e^{i(kx - ωt)}`: `∂_x² φ = -k² φ`. -/
theorem plane_wave_xx (k ω x t : ℝ) :
    deriv (deriv (fun y : ℝ => cexp (I * (k * y - ω * t)))) x
      = -(k : ℂ) ^ 2 * cexp (I * (k * x - ω * t)) := by
  have hf : (fun y : ℝ => cexp (I * (k * y - ω * t)))
      = fun y : ℝ => cexp (I * k * y + -(I * ω * t)) := by
    funext y; congr 1; ring
  have hc : (I * (k : ℂ)) ^ 2 = -(k : ℂ) ^ 2 := by rw [mul_pow, I_sq]; ring
  rw [hf, wave_second, hc, show I * (k : ℂ) * x + -(I * ω * t) = I * (k * x - ω * t) by ring]

/-- §1.B. The dispersion law: the plane wave `e^{i(kx - ωt)}` solves the Klein–Gordon equation
`∂_t² φ - ∂_x² φ + m² φ = 0` (one space dimension) exactly when `ω² = k² + m²`. -/
theorem kg_dispersion (k ω m x t : ℝ) :
    deriv (deriv (fun s : ℝ => cexp (I * (k * x - ω * s)))) t
        - deriv (deriv (fun y : ℝ => cexp (I * (k * y - ω * t)))) x
        + (m : ℂ) ^ 2 * cexp (I * (k * x - ω * t)) = 0
      ↔ ω ^ 2 = k ^ 2 + m ^ 2 := by
  rw [plane_wave_tt, plane_wave_xx]
  have e : -(ω : ℂ) ^ 2 * cexp (I * (k * x - ω * t)) - -(k : ℂ) ^ 2 * cexp (I * (k * x - ω * t))
      + (m : ℂ) ^ 2 * cexp (I * (k * x - ω * t))
      = ((k : ℂ) ^ 2 + (m : ℂ) ^ 2 - (ω : ℂ) ^ 2) * cexp (I * (k * x - ω * t)) := by ring
  rw [e, mul_eq_zero, or_iff_left (Complex.exp_ne_zero _), sub_eq_zero]
  exact_mod_cast (eq_comm : k ^ 2 + m ^ 2 = ω ^ 2 ↔ ω ^ 2 = k ^ 2 + m ^ 2)

/-- §1.B. The group velocity of the dispersion law `ω(k) = √(k² + m²)` is `k/ω(k)`. -/
theorem group_velocity (k m : ℝ) (hm : m ≠ 0) :
    HasDerivAt (fun κ : ℝ => √(κ ^ 2 + m ^ 2)) (k / √(k ^ 2 + m ^ 2)) k := by
  have hpos : 0 < k ^ 2 + m ^ 2 := by positivity
  have := (((hasDerivAt_pow 2 k).add_const (m ^ 2)).sqrt hpos.ne')
  have e : ((2 : ℕ) : ℝ) * k ^ (2 - 1) = 2 * k := by norm_num
  rw [e] at this
  exact this.congr_deriv (by ring)

/-- §1.B. A massive mode travels slower than light: `|k/ω(k)| < 1` for `m ≠ 0`. -/
theorem group_velocity_lt_one (k m : ℝ) (hm : m ≠ 0) : |k / √(k ^ 2 + m ^ 2)| < 1 := by
  have hm2 : 0 < m ^ 2 := by positivity
  have hpos : 0 < √(k ^ 2 + m ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  apply Real.lt_sqrt_of_sq_lt
  rw [sq_abs]
  linarith

/-- §1.B. One mode in the complex coordinate `α = (ω^{1/2} q + i ω^{-1/2} p)/√2`:
`ω |α|² = ½(p² + ω² q²)`. -/
theorem amplitude_energy (ω q p : ℝ) (hω : 0 < ω) :
    ω * Complex.normSq ((((√ω * q : ℝ) : ℂ) + ((p / √ω : ℝ) : ℂ) * I) / ((√2 : ℝ) : ℂ))
      = (p ^ 2 + ω ^ 2 * q ^ 2) / 2 := by
  have hs : √ω ^ 2 = ω := Real.sq_sqrt hω.le
  rw [Complex.normSq_div, Complex.normSq_add_mul_I, Complex.normSq_ofReal,
    Real.mul_self_sqrt (by norm_num), mul_pow, div_pow, hs]
  field_simp
  ring

/-- §1.B. Hamilton's equations `q' = p`, `p' = -ω² q` of one mode become `α' = -iω α` for the
complex coordinate `α = c (ω^{1/2} q + i ω^{-1/2} p)`, with any constant `c` (the lesson has
`c = 1/√2`). -/
theorem amplitude_flow (ω : ℝ) (hω : 0 < ω) (c : ℂ) (q p : ℝ → ℝ) (t : ℝ)
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-(ω ^ 2 * q t)) t) :
    HasDerivAt (fun s => c * ((((√ω * q s : ℝ) : ℂ)) + ((p s / √ω : ℝ) : ℂ) * I))
      (-(I * ω) * (c * ((((√ω * q t : ℝ) : ℂ)) + ((p t / √ω : ℝ) : ℂ) * I))) t := by
  have hs : √ω ^ 2 = ω := Real.sq_sqrt hω.le
  have h0 : √ω ≠ 0 := (Real.sqrt_pos.mpr hω).ne'
  have h := (((hq.const_mul (√ω)).ofReal_comp.add
    ((hp.div_const (√ω)).ofReal_comp.mul_const I)).const_mul c)
  refine h.congr_deriv ?_
  have e1 : ((-(ω ^ 2 * q t) / √ω : ℝ) : ℂ) = -((ω : ℂ) * ((√ω * q t : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg]
    congr 1
    field_simp
    rw [hs]
    ring
  have e2 : ((√ω * p t : ℝ) : ℂ) = (ω : ℂ) * ((p t / √ω : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
    rw [hs]
    ring
  rw [e1, e2]
  linear_combination (c * (ω : ℂ) * ((p t / √ω : ℝ) : ℂ)) * I_sq

/-- §1.B. The bracket of the complex coordinate, `{α, ᾱ} = ∂_qα ∂_pᾱ - ∂_pα ∂_qᾱ = -i`, from the
coefficients of `α = (s q + i p/s)/r` and `ᾱ = (s q - i p/s)/r` with `r² = 2`. -/
theorem amplitude_bracket (s r : ℂ) (hs : s ≠ 0) (hr : r ^ 2 = 2) :
    (s / r) * (-I / (s * r)) - (I / (s * r)) * (s / r) = -I := by
  have hr0 : r ≠ 0 := by rintro rfl; norm_num at hr
  field_simp
  linear_combination hr

end KleinGordon

/-! ## §1.D: one oscillator in its ground-state representation -/

section GroundState

/-- §1.D. The measure `ψ₀² dx = √(ω/π) e^{-ωx²} dx` is Mathlib's real Gaussian of mean `0` and
variance `1/(2ω)`. -/
theorem gaussian_density (ω x : ℝ) (hω : 0 < ω) :
    ProbabilityTheory.gaussianPDFReal 0 (1 / (2 * ω)).toNNReal x
      = √(ω / π) * rexp (-(ω * x ^ 2)) := by
  have hπ := Real.pi_pos
  have hv : ((1 / (2 * ω)).toNNReal : ℝ) = 1 / (2 * ω) := Real.coe_toNNReal _ (by positivity)
  simp only [ProbabilityTheory.gaussianPDFReal, sub_zero, hv]
  rw [← Real.sqrt_inv]
  congr 2
  · field_simp
  · field_simp

/-- §1.D. Its variance is `1/(2ω)` (Mathlib's `variance_fun_id_gaussianReal`). -/
theorem gaussian_variance (ω : ℝ) (hω : 0 < ω) :
    ProbabilityTheory.variance (fun x : ℝ => x)
      (ProbabilityTheory.gaussianReal 0 (1 / (2 * ω)).toNNReal) = 1 / (2 * ω) := by
  rw [ProbabilityTheory.variance_fun_id_gaussianReal, Real.coe_toNNReal _ (by positivity)]

/-- §1.D. Conjugation with the ground state `ψ₀ = e^{-ωx²/2}` turns `ωx + d/dx` into a pure
derivative: `(ωx + d/dx)(f ψ₀) = ψ₀ f'`. -/
theorem conjugated_annihilation (ω x f' : ℝ) (f : ℝ → ℝ) (hf : HasDerivAt f f' x) :
    ω * x * (f x * rexp (-(ω / 2 * x ^ 2)))
        + deriv (fun y => f y * rexp (-(ω / 2 * y ^ 2))) x
      = rexp (-(ω / 2 * x ^ 2)) * f' := by
  have hd : HasDerivAt (fun y => f y * rexp (-(ω / 2 * y ^ 2)))
      (f' * rexp (-(ω / 2 * x ^ 2)) + f x * (-(2 * (ω / 2) * x) * rexp (-(ω / 2 * x ^ 2)))) x :=
    hf.mul (QMSpectrum.hasDerivAt_gauss (ω / 2) x)
  rw [hd.deriv]
  ring

/-- §1.D. The same conjugation of the creation operator: `(ωx - d/dx)(f ψ₀) = ψ₀ (2ωx f - f')`;
the extra term `2ωx` is the one that integration by parts against `e^{-ωx²}` produces. -/
theorem conjugated_creation (ω x f' : ℝ) (f : ℝ → ℝ) (hf : HasDerivAt f f' x) :
    ω * x * (f x * rexp (-(ω / 2 * x ^ 2)))
        - deriv (fun y => f y * rexp (-(ω / 2 * y ^ 2))) x
      = rexp (-(ω / 2 * x ^ 2)) * (2 * ω * x * f x - f') := by
  have hd : HasDerivAt (fun y => f y * rexp (-(ω / 2 * y ^ 2)))
      (f' * rexp (-(ω / 2 * x ^ 2)) + f x * (-(2 * (ω / 2) * x) * rexp (-(ω / 2 * x ^ 2)))) x :=
    hf.mul (QMSpectrum.hasDerivAt_gauss (ω / 2) x)
  rw [hd.deriv]
  ring

/-- §1.D. On polynomials, `a = c d/dx` and `a* = -c d/dx + s x` with `c s = 1` (the lesson has
`c = (2ω)^{-1/2}`, `s = (2ω)^{1/2}`) satisfy `[a, a*] = 1`. -/
theorem gaussian_ccr (c s : ℝ) (hcs : c * s = 1) (p : ℝ[X]) :
    C c * derivative (-(C c * derivative p) + C s * X * p)
        - (-(C c * derivative (C c * derivative p)) + C s * X * (C c * derivative p)) = p := by
  have h : (C c * C s : ℝ[X]) = 1 := by rw [← C_mul, hcs, C_1]
  simp only [derivative_neg, derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul,
    zero_add, mul_one]
  linear_combination p * h

/-- §1.D, formula (21.24) of the book. On polynomials, with `c s = 1` and `s² = 2ω`:
`ω a*a = -½ d²/dx² + ω x d/dx`. -/
theorem gaussian_number (c s ω : ℝ) (hcs : c * s = 1) (hs : s ^ 2 = 2 * ω) (p : ℝ[X]) :
    C ω * (-(C c * derivative (C c * derivative p)) + C s * X * (C c * derivative p))
      = -(C (1 / 2) * derivative (derivative p)) + C ω * X * derivative p := by
  have h : c ^ 2 * (2 * ω) = 1 := by rw [← hs, ← mul_pow, hcs, one_pow]
  have h1 : (C ω * C c * C c : ℝ[X]) = C (1 / 2) := by
    rw [← C_mul, ← C_mul]; congr 1; linear_combination h / 2
  have h2 : (C s * C c : ℝ[X]) = 1 := by rw [← C_mul, mul_comm, hcs, C_1]
  simp only [derivative_mul, derivative_C, zero_mul, zero_add]
  linear_combination (-derivative (derivative p)) * h1 + (C ω * X * derivative p) * h2

/-- §1.D with `C = 1` (the convention of the 🔷 box: `a = d/dx`, `a* = x - d/dx`). The number
operator `a*a = x d/dx - d²/dx²` has the probabilists' Hermite polynomial `He_n` as an
eigenfunction with the eigenvalue `n`, for every `n`. -/
theorem hermite_number (n : ℕ) :
    X * derivative (hermite n) - derivative (derivative (hermite n)) = (n : ℤ[X]) * hermite n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_hermite_add_one, hermite_succ]
    simp only [derivative_mul, Nat.cast_add, Nat.cast_one, derivative_add, derivative_natCast,
      derivative_one, zero_mul, zero_add, add_zero]
    ring

/-- §1.D. The eigenfunctions of `ω a*a = -½ d²/dx² + ωx d/dx` are `He_n(√(2ω) x)`, a multiple of
the lesson's `H_n(√ω x)`, with the eigenvalues `nω`, for every `n`; here `s² = 2ω`. -/
theorem hermite_ground_rep (n : ℕ) (s ω : ℝ) (hs : s ^ 2 = 2 * ω) :
    -(C (1 / 2) * derivative (derivative (((hermite n).map (Int.castRingHom ℝ)).comp (C s * X))))
        + C ω * X * derivative (((hermite n).map (Int.castRingHom ℝ)).comp (C s * X))
      = C (n * ω) * ((hermite n).map (Int.castRingHom ℝ)).comp (C s * X) := by
  set P : ℝ[X] := (hermite n).map (Int.castRingHom ℝ) with hPdef
  have hP : X * derivative P - derivative (derivative P) = (n : ℝ[X]) * P := by
    have := congrArg (Polynomial.map (Int.castRingHom ℝ)) (hermite_number n)
    simpa only [Polynomial.map_sub, Polynomial.map_mul, map_X, ← derivative_map,
      Polynomial.map_natCast] using this
  have hcomp := congrArg (fun r : ℝ[X] => r.comp (C s * X)) hP
  simp only [sub_comp, mul_comp, X_comp, natCast_comp] at hcomp
  have dq : derivative (C s * X : ℝ[X]) = C s := by simp
  have d1 : derivative (P.comp (C s * X)) = C s * (derivative P).comp (C s * X) := by
    rw [derivative_comp, dq]
  have d2 : derivative (C s * (derivative P).comp (C s * X))
      = C s * (C s * (derivative (derivative P)).comp (C s * X)) := by
    rw [derivative_C_mul, derivative_comp, dq]
  have h1 : (C (1 / 2) * (C s * C s) : ℝ[X]) = C ω := by
    rw [← C_mul, ← C_mul]; congr 1; linear_combination hs / 2
  have h2 : (C (n * ω) : ℝ[X]) = (n : ℝ[X]) * C ω := by rw [C_mul]; simp
  rw [d1, d2]
  linear_combination (C ω) * hcomp - (derivative (derivative P)).comp (C s * X) * h1
    - P.comp (C s * X) * h2

/-- §1.F. `He₄ = x⁴ - 6x² + 3`: the polynomial of `wick_four`. -/
theorem hermite_four : hermite 4 = X ^ 4 - 6 * X ^ 2 + 3 := by
  have h2 : hermite (1 + 1) = X ^ 2 - 1 := by
    rw [hermite_succ, hermite_one]; simp; ring
  have h3 : hermite (2 + 1) = X ^ 3 - 3 * X := by
    rw [hermite_succ, h2]; simp; ring
  have h4 : hermite (3 + 1) = X ^ 4 - 6 * X ^ 2 + 3 := by
    rw [hermite_succ, h3]; simp [derivative_mul]; ring
  exact h4

end GroundState

/-! ## §1.G: Fock states -/

section Fock
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open InnerProductSpace
local notation "⟪" x ", " y "⟫" => inner ℂ x y

omit [InnerProductSpace ℂ E] in
/-- §1.G. With `[a, a*] = 1` and `aΩ = 0`: `a (a*)^{n+1} Ω = (n+1) (a*)^n Ω`. -/
theorem annihilate_power [Module ℂ E] (a ad : E →ₗ[ℂ] E) (h : ∀ φ, a (ad φ) - ad (a φ) = φ)
    (Ω : E) (hΩ : a Ω = 0) (n : ℕ) : a (ad^[n + 1] Ω) = ((n + 1 : ℕ) : ℂ) • ad^[n] Ω := by
  have e : ∀ φ, a (ad φ) = φ + ad (a φ) := fun φ => eq_add_of_sub_eq (h φ)
  induction n with
  | zero => simp [e, hΩ]
  | succ n ih =>
    rw [Function.iterate_succ_apply', e, ih, map_smul, ← Function.iterate_succ_apply' ad]
    push_cast
    module

omit [InnerProductSpace ℂ E] in
/-- §1.G. The `n`-quantum state is an eigenvector of the number operator:
`a*a (a*)^n Ω = n (a*)^n Ω`. -/
theorem number_power [Module ℂ E] (a ad : E →ₗ[ℂ] E) (h : ∀ φ, a (ad φ) - ad (a φ) = φ)
    (Ω : E) (hΩ : a Ω = 0) (n : ℕ) : ad (a (ad^[n] Ω)) = (n : ℂ) • ad^[n] Ω := by
  cases n with
  | zero => simp [hΩ]
  | succ n =>
    rw [annihilate_power a ad h Ω hΩ n, map_smul, ← Function.iterate_succ_apply' ad]

/-- §1.G, step (2) of Thm 21.15 in one mode: `‖(a*)^n Ω‖² = n! ‖Ω‖²`, the source of the factor
`1/√n!`. -/
theorem fock_norm (a ad : E →ₗ[ℂ] E) (hadj : ∀ x y, ⟪ad x, y⟫ = ⟪x, a y⟫)
    (h : ∀ φ, a (ad φ) - ad (a φ) = φ) (Ω : E) (hΩ : a Ω = 0) (n : ℕ) :
    ‖ad^[n] Ω‖ ^ 2 = (n.factorial : ℝ) * ‖Ω‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hN := number_power a ad h Ω hΩ n
    have h1 := QMSpectrum.number_expect a ad hadj (ad^[n] Ω)
    rw [hN, inner_smul_right, inner_self_eq_norm_sq_to_K] at h1
    have h2 : (n : ℝ) * ‖ad^[n] Ω‖ ^ 2 = ‖a (ad^[n] Ω)‖ ^ 2 := by
      have := congrArg Complex.re h1
      simpa [← Complex.ofReal_pow] using this
    rw [Function.iterate_succ_apply', QMSpectrum.raise_norm a ad hadj h, ← h2, ih,
      Nat.factorial_succ]
    push_cast
    ring

/-- §1.G, step (2) of Thm 21.15 in one mode: states with different numbers of quanta are
orthogonal. -/
theorem fock_orthogonal (a ad : E →ₗ[ℂ] E) (hadj : ∀ x y, ⟪ad x, y⟫ = ⟪x, a y⟫)
    (h : ∀ φ, a (ad φ) - ad (a φ) = φ) (Ω : E) (hΩ : a Ω = 0) (n m : ℕ) (hnm : n ≠ m) :
    ⟪ad^[n] Ω, ad^[m] Ω⟫ = 0 := by
  have hu := number_power a ad h Ω hΩ n
  have hv := number_power a ad h Ω hΩ m
  have hsym : ⟪ad (a (ad^[n] Ω)), ad^[m] Ω⟫ = ⟪ad^[n] Ω, ad (a (ad^[m] Ω))⟫ := by
    rw [hadj, ← inner_conj_symm (ad^[n] Ω), hadj, inner_conj_symm]
  rw [hu, hv, inner_smul_left, inner_smul_right, Complex.conj_natCast] at hsym
  have h0 : ((n : ℂ) - m) * ⟪ad^[n] Ω, ad^[m] Ω⟫ = 0 := by linear_combination hsym
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd (Nat.cast_injective (sub_eq_zero.mp h1)) hnm
  · exact h1

/-- §1.G. On the `n`-particle sector the energy `∑ ω(k_j)` is at least `n m`: the mass gap. -/
theorem mass_gap (n : ℕ) (m : ℝ) (k : Fin n → ℝ) :
    n * m ≤ ∑ j, √(k j ^ 2 + m ^ 2) := by
  have : ∀ j ∈ (Finset.univ : Finset (Fin n)), m ≤ √(k j ^ 2 + m ^ 2) := fun j _ =>
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (k j)])
  calc (n : ℝ) * m = ∑ _j : Fin n, m := by simp
    _ ≤ _ := Finset.sum_le_sum this

/-- §1.G. And it takes every value in `[n m, ∞)` for `n ≥ 1` (all momenta equal, one dimension):
this is `σ(H_f) = {0} ∪ [m, ∞)`. -/
theorem sector_energies (n : ℕ) (hn : 1 ≤ n) (m E : ℝ) (hm : 0 ≤ m) (hE : n * m ≤ E) :
    ∃ k : ℝ, n * √(k ^ 2 + m ^ 2) = E := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : m ≤ E / n := by rw [le_div_iff₀ hn']; linarith
  have h2 : 0 ≤ (E / n) ^ 2 - m ^ 2 := by nlinarith
  refine ⟨√((E / n) ^ 2 - m ^ 2), ?_⟩
  rw [Real.sq_sqrt h2, sub_add_cancel, Real.sqrt_sq (hm.trans h1), mul_div_cancel₀ _ hn'.ne']

end Fock

/-! ## §1.H: the transverse projection -/

section Transverse
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open Matrix

/-- §1.H. The transverse projection in Fourier space, `T_ij = δ_ij - k_i k_j/|k|²`. -/
noncomputable def transverse (k : ι → ℝ) : Matrix ι ι ℝ := 1 - (k ⬝ᵥ k)⁻¹ • vecMulVec k k

omit [DecidableEq ι] in
/-- `(k kᵀ) v = (k · v) k`. -/
theorem vecMulVec_self_mulVec (k v : ι → ℝ) : vecMulVec k k *ᵥ v = (k ⬝ᵥ v) • k := by
  rw [vecMulVec_mulVec]; ext i; simp [mul_comm]

/-- §1.H. `T k = 0`: the projection removes the longitudinal direction. -/
theorem transverse_kills (k : ι → ℝ) (hk : k ⬝ᵥ k ≠ 0) : transverse k *ᵥ k = 0 := by
  rw [transverse, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_self_mulVec, smul_smul,
    inv_mul_cancel₀ hk, one_smul, sub_self]

/-- §1.H. `T e = e` for every `e ⟂ k`: polarization vectors are untouched. -/
theorem transverse_fixes (k e : ι → ℝ) (he : k ⬝ᵥ e = 0) : transverse k *ᵥ e = e := by
  rw [transverse, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_self_mulVec, he, zero_smul,
    smul_zero, sub_zero]

/-- §1.H. `T² = T`: it is a projection. -/
theorem transverse_idem (k : ι → ℝ) (hk : k ⬝ᵥ k ≠ 0) :
    transverse k * transverse k = transverse k := by
  have hM : vecMulVec k k * vecMulVec k k = (k ⬝ᵥ k) • vecMulVec k k := by
    rw [vecMulVec_mul_vecMulVec]
    ext i j
    simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e : ((k ⬝ᵥ k)⁻¹ • vecMulVec k k) * ((k ⬝ᵥ k)⁻¹ • vecMulVec k k)
      = (k ⬝ᵥ k)⁻¹ • vecMulVec k k := by
    rw [smul_mul_smul_comm, hM, smul_smul, mul_assoc, inv_mul_cancel₀ hk, mul_one]
  rw [transverse, sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, e]
  abel

/-- §1.H. The trace of `T` is the dimension minus one: the number of polarizations. -/
theorem transverse_trace (k : ι → ℝ) (hk : k ⬝ᵥ k ≠ 0) :
    (transverse k).trace = Fintype.card ι - 1 := by
  have hM : (vecMulVec k k).trace = k ⬝ᵥ k := by
    exact trace_vecMulVec k k
  rw [transverse, trace_sub, trace_smul, hM, trace_one, smul_eq_mul, inv_mul_cancel₀ hk]

/-- §1.H. In three dimensions the trace is `2`: two polarizations. -/
theorem two_polarizations (k : Fin 3 → ℝ) (hk : k ⬝ᵥ k ≠ 0) : (transverse k).trace = 2 := by
  rw [transverse_trace k hk]; norm_num

end Transverse

/-! ## §2: non-relativistic QED -/

section QED

/-- §2.F. The split `H(ε) = H(0) + I(ε)` for one particle of unit mass: if `p` and `A` commute
(Coulomb gauge), `½(p - εA)² = ½p² - ε pA + ½ε²A²`. -/
theorem interaction_split {A : Type*} [Ring A] [Algebra ℂ A] (p Av : A) (ε : ℂ)
    (hc : p * Av = Av * p) :
    (1 / 2 : ℂ) • (p - ε • Av) ^ 2
      = (1 / 2 : ℂ) • p ^ 2 + (-(ε • (p * Av)) + (1 / 2 * ε ^ 2) • Av ^ 2) := by
  have e : (p - ε • Av) ^ 2 = p * p - ε • (p * Av) - ε • (p * Av) + (ε * ε) • (Av * Av) := by
    rw [pow_two, sub_mul, mul_sub, mul_sub]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    rw [← hc]
    abel
  rw [e, pow_two p, pow_two Av]
  module

/-- §2.C. Why a cut-off is needed: in polar coordinates `∫_{|k| ≤ κ} d³k/|k| = ∫₀^κ 4πk dk = 2πκ²`,
which grows without bound with `κ`. -/
theorem uv_shell (κ : ℝ) :
    (∫ k in (0 : ℝ)..κ, 4 * π * k) = 2 * π * κ ^ 2
      ∧ Filter.Tendsto (fun κ : ℝ => 2 * π * κ ^ 2) Filter.atTop Filter.atTop := by
  constructor
  · rw [intervalIntegral.integral_const_mul, integral_id]; ring
  · exact Filter.Tendsto.const_mul_atTop (by positivity) (Filter.tendsto_pow_atTop two_ne_zero)

/-- §2.C. The atomic energy `α² m c²` with `m c² = 510998.95` eV and `α = 1/137.036` is
`27.2` eV to three digits. -/
theorem hartree_ev : (27.2 : ℝ) < 510998.95 / 137.036 ^ 2 ∧ (510998.95 : ℝ) / 137.036 ^ 2 < 27.22 := by
  constructor <;> norm_num

/-- §2.D. A conserved quantity block-diagonalizes: if `H` commutes with `P`, then `H` maps every
eigenspace (fiber) of `P` into itself. -/
theorem fiber_invariant {V : Type*} [AddCommGroup V] [Module ℂ V] (H P : V →ₗ[ℂ] V)
    (hcomm : ∀ v, H (P v) = P (H v)) (lam : ℂ) (v : V) (hv : P v = lam • v) :
    P (H v) = lam • H v := by
  rw [← hcomm, hv, map_smul]

/-- §2.E. Two roles of the charge: with `e = √(4πα)`, the coupling after rescaling is
`e · α = 2√π α^{3/2}`. -/
theorem rescaling_charge (α : ℝ) (hα : 0 < α) :
    √(4 * π * α) * α = 2 * √π * α ^ (3 / 2 : ℝ) := by
  have h1 : α ^ (3 / 2 : ℝ) = α * √α := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hα, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have h2 : √(4 * π * α) = 2 * √π * √α := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h1, h2]
  ring

/-- §2.E. The Coulomb energy at the rescaled distance `r/α` is `α²` times the one at `r`:
`e²/(4π (r/α)) = α²/r` for `e² = 4πα`. -/
theorem rescaling_coulomb (e α r : ℝ) (he : e ^ 2 = 4 * π * α) (hα : α ≠ 0) (hr : r ≠ 0) :
    e ^ 2 / (4 * π * (r / α)) = α ^ 2 / r := by
  have := Real.pi_pos
  rw [he]
  field_simp

/-- §2.E. The number: for `α = 1/137`, `ε = 2√π α^{3/2}` lies between `0.0022` and `0.00222`. -/
theorem coupling_number :
    (0.0022 : ℝ) < 2 * √π * (1 / 137 : ℝ) ^ (3 / 2 : ℝ)
      ∧ 2 * √π * (1 / 137 : ℝ) ^ (3 / 2 : ℝ) < 0.00222 := by
  rw [← rescaling_charge (1 / 137) (by norm_num)]
  have hπ1 := Real.pi_gt_d2
  have hπ2 := Real.pi_lt_d2
  have h1 : (0.3014 : ℝ) < √(4 * π * (1 / 137)) :=
    Real.lt_sqrt_of_sq_lt (by norm_num; linarith)
  have h2 : √(4 * π * (1 / 137)) < 0.30414 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num; linarith
  constructor <;> linarith

/-- §2.F. The field is controlled by the field energy, for finitely many modes:
`‖∑ f_k v_k‖ ≤ (∑ |f_k|²/ω_k)^{1/2} (∑ ω_k ‖v_k‖²)^{1/2}`; with `v_k = a(k)ψ` the second factor
is `‖H_f^{1/2} ψ‖`. -/
theorem field_energy_bound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ι → ℂ) (v : ι → E) (ω : ι → ℝ) (hω : ∀ k, 0 < ω k) :
    ‖∑ k, f k • v k‖ ≤ √(∑ k, ‖f k‖ ^ 2 / ω k) * √(∑ k, ω k * ‖v k‖ ^ 2) := by
  calc ‖∑ k, f k • v k‖ ≤ ∑ k, ‖f k • v k‖ := norm_sum_le _ _
    _ = ∑ k, (‖f k‖ / √(ω k)) * (√(ω k) * ‖v k‖) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have := (Real.sqrt_pos.mpr (hω k)).ne'
        rw [norm_smul]
        field_simp
    _ ≤ √(∑ k, (‖f k‖ / √(ω k)) ^ 2) * √(∑ k, (√(ω k) * ‖v k‖) ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
        have e1 : ∀ k, (‖f k‖ / √(ω k)) ^ 2 = ‖f k‖ ^ 2 / ω k := fun k => by
          rw [div_pow, Real.sq_sqrt (hω k).le]
        have e2 : ∀ k, (√(ω k) * ‖v k‖) ^ 2 = ω k * ‖v k‖ ^ 2 := fun k => by
          rw [mul_pow, Real.sq_sqrt (hω k).le]
        simp only [e1, e2]

/-- §2.F, the proof idea of Kato–Rellich in numbers: if `a < 1`, then `a + b/λ < 1` for all
large `λ`. -/
theorem kato_rellich_scalar (a b : ℝ) (ha : a < 1) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, Λ ≤ lam → a + b / lam < 1 := by
  have h1 : 0 < 1 - a := by linarith
  refine ⟨|b| / (1 - a) + 1, by positivity, fun lam hlam => ?_⟩
  have hpos : 0 < lam := lt_of_lt_of_le (by positivity) hlam
  have e : |b| / (1 - a) * (1 - a) = |b| := div_mul_cancel₀ _ h1.ne'
  have h2 : b < (1 - a) * lam := by
    nlinarith [mul_le_mul_of_nonneg_left hlam h1.le, le_abs_self b]
  have h3 : b / lam < 1 - a := by rw [div_lt_iff₀ hpos]; exact h2
  linarith

/-- §2.F, the same proof idea on one spectral value `h` of `H₀`: `|h/(h - iλ)| ≤ 1` and
`|1/(h - iλ)| ≤ 1/|λ|`, which is where `a + b/|λ|` comes from. -/
theorem resolvent_bounds (h lam : ℝ) (hlam : lam ≠ 0) :
    ‖(h : ℂ) / ((h : ℂ) - lam * I)‖ ≤ 1 ∧ ‖1 / ((h : ℂ) - lam * I)‖ ≤ 1 / |lam| := by
  have hre : |h| ≤ ‖(h : ℂ) - lam * I‖ := by
    simpa using Complex.abs_re_le_norm ((h : ℂ) - lam * I)
  have him : |lam| ≤ ‖(h : ℂ) - lam * I‖ := by
    simpa using Complex.abs_im_le_norm ((h : ℂ) - lam * I)
  have hz : 0 < ‖(h : ℂ) - lam * I‖ := lt_of_lt_of_le (abs_pos.mpr hlam) him
  constructor
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_one hz]; exact hre
  · rw [norm_div, norm_one]; exact one_div_le_one_div_of_le (abs_pos.mpr hlam) him

/-- §2.F, the sanity check of the pull-through formula and its proof idea: if
`H a* = a* H + ω a*` and `HΩ = 0`, then `H (a*)^n Ω = nω (a*)^n Ω`. -/
theorem n_photon_energy {V : Type*} [AddCommGroup V] [Module ℂ V] (H b : V →ₗ[ℂ] V) (ω : ℂ)
    (hH : ∀ x, H (b x) = b (H x) + ω • b x) (Ω : V) (hΩ : H Ω = 0) (n : ℕ) :
    H (b^[n] Ω) = ((n : ℂ) * ω) • b^[n] Ω := by
  induction n with
  | zero => simp [hΩ]
  | succ n ih =>
    rw [Function.iterate_succ_apply', hH, ih, map_smul]
    push_cast
    module

/-- §2.G. The sanity check: for `E(P) = P²/(2m)` the renormalized mass
`(∂²E(0))⁻¹` is the bare mass `m`. -/
theorem mass_free (m : ℝ) : (deriv (deriv (fun P : ℝ => P ^ 2 / (2 * m))) 0)⁻¹ = m := by
  have h1 : ∀ P : ℝ, HasDerivAt (fun P : ℝ => P ^ 2 / (2 * m)) (P / m) P := by
    intro P
    have := (hasDerivAt_pow 2 P).div_const (2 * m)
    have e : ((2 : ℕ) : ℝ) * P ^ (2 - 1) = 2 * P := by norm_num
    rw [e] at this
    exact this.congr_deriv (by ring)
  have h2 : deriv (fun P : ℝ => P ^ 2 / (2 * m)) = fun P => P / m := funext fun P => (h1 P).deriv
  rw [h2, ((hasDerivAt_id' (0 : ℝ)).div_const m).deriv, one_div, inv_inv]

/-- §2.G. Mass is the inverse Hessian of the dispersion relation: for `K(k) = k²/(2M)`,
Hamilton's equations `x' = K'(k) = k/M`, `k' = F` give `x'' = F/M`. -/
theorem effective_mass_newton (x k : ℝ → ℝ) (M F : ℝ) (hx : ∀ t, HasDerivAt x (k t / M) t)
    (hk : ∀ t, HasDerivAt k F t) (t : ℝ) : deriv (deriv x) t = F / M := by
  have h2 : deriv x = fun t => k t / M := funext fun t => (hx t).deriv
  rw [h2, ((hk t).div_const M).deriv]

/-- §2.G. The sanity check "`E(P) = |P|²/2m` for `|P| < m`" at `e = 0`, in one dimension: for
`|P| ≤ m` the vacuum energy `P²/2m` is not above the energy `(P - k)²/2m + |k|` of any state with
one photon of momentum `k`. -/
theorem vacuum_is_ground (P k m : ℝ) (hm : 0 < m) (hP : |P| ≤ m) :
    P ^ 2 / (2 * m) ≤ (P - k) ^ 2 / (2 * m) + |k| := by
  have h1 : P * k ≤ |P| * |k| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : P ^ 2 ≤ (P - k) ^ 2 + 2 * m * |k| := by
    nlinarith [sq_nonneg k, mul_nonneg (abs_nonneg k) (sub_nonneg.mpr hP), sq_abs k]
  have h3 : (P - k) ^ 2 / (2 * m) + |k| = ((P - k) ^ 2 + 2 * m * |k|) / (2 * m) := by
    field_simp
  rw [h3]
  exact div_le_div_of_nonneg_right h2 (by positivity)

/-- §2.G. And the bound `|P| ≤ m` is sharp: for `P > m` the state with one photon of momentum
`k = P - m` lies below the vacuum (the electron is faster than light and radiates). -/
theorem vacuum_not_ground (P m : ℝ) (hm : 0 < m) (hP : m < P) :
    (P - (P - m)) ^ 2 / (2 * m) + |P - m| < P ^ 2 / (2 * m) := by
  rw [abs_of_pos (by linarith), div_add' _ _ _ (by positivity),
    div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hP)]

end QED

/-! ## §3: the theory of radiation -/

section Radiation

/-- §3.C. The Coulomb potential is dilation analytic: `1/(e^θ r) = e^{-θ}/r` for complex `θ`. -/
theorem coulomb_dilation (θ r : ℂ) : 1 / (cexp θ * r) = cexp (-θ) * (1 / r) := by
  rw [Complex.exp_neg, one_div, mul_inv, one_div]

/-- §3.C. The rotated continuous spectrum: for `0 < φ < π` and `t > 0` the point `e^{-iφ} t`
lies in the open lower half-plane. -/
theorem rotated_ray (φ t : ℝ) (h0 : 0 < φ) (hπ : φ < π) (ht : 0 < t) :
    (cexp (((-φ : ℝ) : ℂ) * I) * (t : ℂ)).im < 0 := by
  rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  nlinarith [mul_pos (Real.sin_pos_of_pos_of_lt_pi h0 hπ) ht]

/-- §3.C. The count behind `U_θ H_f U_θ⁻¹ = e^{-θ} H_f` (real `θ`): each of the two operators
carries `e^{3θ/2}`, the measure `d³k` carries `e^{-3θ}` and `ω(k) = |k|` carries `e^{-θ}`. -/
theorem dilation_field_energy (θ : ℝ) :
    rexp (3 * θ / 2) * rexp (3 * θ / 2) * rexp (-(3 * θ)) * rexp (-θ) = rexp (-θ) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

open NormedSpace in
/-- `e^{-uF} e^{uF} = 1`, by differentiating in `u`. -/
theorem exp_smul_neg_mul (F : 𝔸) (u : ℂ) : exp (u • (-F)) * exp (u • F) = 1 := by
  have hd : ∀ u : ℂ, HasDerivAt (fun u : ℂ => exp (u • (-F)) * exp (u • F)) 0 u := by
    intro u
    have h := (hasDerivAt_exp_smul_const (-F) u).mul (hasDerivAt_exp_smul_const' F u)
    exact h.congr_deriv (by noncomm_ring)
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) u 0
  simpa using this

open NormedSpace in
/-- §3.F. The commutator expansion stops after two terms: if `D = [F, H]`, `D₂ = [F, D]` and
`[F, D₂] = 0`, then `e^{uF} H e^{-uF} = H + u D + (u²/2) D₂` for every complex `u`, in any
complex Banach algebra. -/
theorem hadamard_two (F H D D2 : 𝔸) (hD : F * H - H * F = D) (hD2 : F * D - D * F = D2)
    (hc : F * D2 = D2 * F) (u : ℂ) :
    exp (u • F) * H * exp (u • (-F)) = H + u • D + (u ^ 2 / 2) • D2 := by
  set G : ℂ → 𝔸 := fun u => H + u • D + (u ^ 2 / 2) • D2 with hG
  set Φ : ℂ → 𝔸 := fun u => exp (u • (-F)) * G u * exp (u • F) with hΦ
  have hFH : F * H = D + H * F := by rw [← hD]; abel
  have hFD : F * D = D2 + D * F := by rw [← hD2]; abel
  have hG' : ∀ u : ℂ, HasDerivAt G (D + u • D2) u := by
    intro u
    have h1 := (hasDerivAt_id' u).smul_const D
    have h2 := ((hasDerivAt_pow 2 u).div_const 2).smul_const D2
    have e : ((2 : ℕ) : ℂ) * u ^ (2 - 1) / 2 = u := by norm_num
    rw [e] at h2
    have := ((hasDerivAt_const u H).add h1).add h2
    exact this.congr_deriv (by simp)
  have hΦ' : ∀ u : ℂ, HasDerivAt Φ 0 u := by
    intro u
    have h := ((hasDerivAt_exp_smul_const (-F) u).mul (hG' u)).mul (hasDerivAt_exp_smul_const' F u)
    refine h.congr_deriv ?_
    have key : -F * G u + (D + u • D2) + G u * F = 0 := by
      simp only [hG, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, neg_mul, hFH, hFD, hc]
      module
    calc (exp (u • -F) * -F * G u + exp (u • -F) * (D + u • D2)) * exp (u • F)
          + exp (u • -F) * G u * (F * exp (u • F))
        = exp (u • -F) * (-F * G u + (D + u • D2) + G u * F) * exp (u • F) := by noncomm_ring
      _ = 0 := by rw [key, mul_zero, zero_mul]
  have hconst : ∀ u : ℂ, Φ u = Φ 0 :=
    fun u => is_const_of_deriv_eq_zero (fun x => (hΦ' x).differentiableAt)
      (fun x => (hΦ' x).deriv) u 0
  have h0 : Φ 0 = H := by simp [hΦ, hG]
  have hinv1 : exp (u • F) * exp (u • (-F)) = 1 := by
    have := exp_smul_neg_mul (-F) u
    rwa [neg_neg] at this
  have hu := (hconst u).trans h0
  calc exp (u • F) * H * exp (u • (-F))
      = exp (u • F) * (exp (u • (-F)) * G u * exp (u • F)) * exp (u • (-F)) := by rw [← hu]
    _ = (exp (u • F) * exp (u • (-F))) * G u * (exp (u • F) * exp (u • (-F))) := by
        noncomm_ring
    _ = G u := by rw [hinv1, one_mul, mul_one]

open NormedSpace in
/-- §3.F, the formula of the lesson: `e^{-iεF} H e^{iεF} = H - iε [F, H] - (ε²/2) [F, [F, H]]`
when `[F, [F, H]]` commutes with `F`. -/
theorem pauli_fierz_expansion (F H D D2 : 𝔸) (hD : F * H - H * F = D)
    (hD2 : F * D - D * F = D2) (hc : F * D2 = D2 * F) (ε : ℂ) :
    exp ((-(I * ε)) • F) * H * exp ((I * ε) • F)
      = H - (I * ε) • D - (ε ^ 2 / 2) • D2 := by
  have h := hadamard_two F H D D2 hD hD2 hc (-(I * ε))
  have e1 : (-(I * ε)) • (-F) = (I * ε) • F := by rw [neg_smul, smul_neg, neg_neg]
  have e2 : (-(I * ε)) ^ 2 / 2 = -(ε ^ 2 / 2) := by rw [neg_sq, mul_pow, I_sq]; ring
  rw [e1, e2] at h
  rw [h, neg_smul, neg_smul]
  abel

open NormedSpace in
/-- §3.F. Conjugating the momentum shifts it: if `[F, p]` commutes with `F`, then
`e^{-iεF} p e^{iεF} = p - iε [F, p]` (for `p = -i∇` and a multiplication operator `F` this is
`p + ε∇F`). -/
theorem pauli_fierz_shift (F p D : 𝔸) (hD : F * p - p * F = D) (hc : F * D = D * F) (ε : ℂ) :
    exp ((-(I * ε)) • F) * p * exp ((I * ε) • F) = p - (I * ε) • D := by
  have h := pauli_fierz_expansion F p D 0 hD (by rw [hc, sub_self]) (by simp) ε
  simpa using h

/-- §3.G. The resolvent sandwich, first half: in a complete normed ring with `‖1‖ = 1`, if
`‖K‖ ≤ ½` then `1 + K` has a two-sided inverse of norm at most `2` (the Neumann series). -/
theorem sandwich_bound {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R] (K : R)
    (hK : ‖K‖ ≤ 1 / 2) :
    ∃ M : R, M * (1 + K) = 1 ∧ (1 + K) * M = 1 ∧ ‖M‖ ≤ 2 := by
  have h1 : ‖-K‖ < 1 := by rw [norm_neg]; linarith
  obtain ⟨ha, hb⟩ := QMPerturbation.neumann_series (-K) h1
  refine ⟨∑' i : ℕ, (-K) ^ i, ?_, ?_, ?_⟩
  · simpa [sub_neg_eq_add] using ha
  · simpa [sub_neg_eq_add] using hb
  · have := QMPerturbation.neumann_bound (-K) h1
    rw [norm_one, norm_neg] at this
    have h2 : (1 - ‖K‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    linarith

/-- §3.G. The resolvent sandwich, second half: if `T` inverts `S` and `M` inverts `1 + K` with
`‖M‖ ≤ 2`, then `T M T` inverts `S (1 + K) S` and has norm at most `2‖T‖²` (in the lesson
`S = R^{-1/2}`, `T = R^{1/2}`, `‖T‖² = ‖R‖ ≤ 3/ρ`, hence `6/ρ`). -/
theorem sandwich_inverse {R : Type*} [NormedRing R] (S T K M : R) (hST : S * T = 1)
    (hTS : T * S = 1) (hM1 : M * (1 + K) = 1) (hM2 : (1 + K) * M = 1) (hM : ‖M‖ ≤ 2) :
    (S * (1 + K) * S) * (T * M * T) = 1 ∧ (T * M * T) * (S * (1 + K) * S) = 1
      ∧ ‖T * M * T‖ ≤ 2 * ‖T‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · calc S * (1 + K) * S * (T * M * T) = S * ((1 + K) * ((S * T) * M)) * T := by noncomm_ring
      _ = 1 := by rw [hST, one_mul, hM2, mul_one, hST]
  · calc T * M * T * (S * (1 + K) * S) = T * (M * ((T * S) * (1 + K))) * S := by noncomm_ring
      _ = 1 := by rw [hTS, one_mul, hM1, mul_one, hTS]
  · calc ‖T * M * T‖ ≤ ‖T‖ * ‖M‖ * ‖T‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖T‖ * 2 * ‖T‖ := by gcongr
      _ = 2 * ‖T‖ ^ 2 := by ring

end Radiation

/-! ## §4: the renormalization group -/

section RG

/-- §4.C. Power counting: `ρ⁻¹ (ρ^{-3/2})^n (ρ³)^n = ρ^{(3/2)n - 1}` for a term with `n = r + s`
operators. -/
theorem scaling_exponent (ρ : ℝ) (hρ : 0 < ρ) (n : ℕ) :
    ρ⁻¹ * (ρ ^ (-(3 / 2) : ℝ)) ^ n * (ρ ^ (3 : ℝ)) ^ n = ρ ^ ((3 / 2 : ℝ) * n - 1) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_natCast (ρ ^ (-(3 / 2) : ℝ)) n, ← Real.rpow_mul hρ.le,
    ← Real.rpow_natCast (ρ ^ (3 : ℝ)) n, ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ,
    ← Real.rpow_add hρ]
  congr 1
  ring

/-- §4.C, the worked example: a one-photon term with `h(ρq) = ρ^β h(q)` is multiplied by
`ρ⁻¹ ρ^{-3/2} ρ³ ρ^β = ρ^{1/2 + β}`. -/
theorem one_photon_scaling (ρ β : ℝ) (hρ : 0 < ρ) :
    ρ⁻¹ * ρ ^ (-(3 / 2) : ℝ) * ρ ^ (3 : ℝ) * ρ ^ β = ρ ^ (1 / 2 + β) := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hρ, ← Real.rpow_add hρ, ← Real.rpow_add hρ]
  congr 1
  ring

/-- §4.C. The raw coupling `β = -½` is marginal: the factor is `1`. -/
theorem raw_marginal (ρ : ℝ) (hρ : 0 < ρ) :
    ρ⁻¹ * ρ ^ (-(3 / 2) : ℝ) * ρ ^ (3 : ℝ) * ρ ^ (-(1 / 2) : ℝ) = 1 := by
  rw [one_photon_scaling ρ _ hρ]; norm_num

/-- §4.C. After the Pauli–Fierz transformation `β = 0`: the factor is `√ρ < 1`, irrelevant. -/
theorem pauli_fierz_irrelevant (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ρ⁻¹ * ρ ^ (-(3 / 2) : ℝ) * ρ ^ (3 : ℝ) * ρ ^ (0 : ℝ) = √ρ ∧ √ρ < 1 := by
  constructor
  · rw [one_photon_scaling ρ _ hρ, add_zero, Real.sqrt_eq_rpow]
  · rw [Real.sqrt_lt' one_pos]; simpa using hρ1

/-- §4.C. `wH_f` is marginal: two operators (`ρ^{-3/2}` each), the measure (`ρ³`) and
`ω(ρq) = ρ ω(q)` give `S_ρ(H_f) = ρ H_f`, and the prefactor `ρ⁻¹` restores `H_f`. -/
theorem field_energy_scaling (ρ : ℝ) (hρ : 0 < ρ) :
    ρ⁻¹ * (ρ ^ (-(3 / 2) : ℝ) * ρ ^ (-(3 / 2) : ℝ) * ρ ^ (3 : ℝ) * ρ) = 1 := by
  rw [← Real.rpow_add hρ, ← Real.rpow_add hρ]
  norm_num
  field_simp

/-- §4.D, Lemma 24.5: on the range of `χ̄_ρ`, where `r ≥ ¾ρ`, with `β ≤ ⅛` and `α ≤ ρ/8`:
`r(1 - β) - α ≥ ½ρ`, and an interaction of norm `ρ/8` is smaller than this gap. -/
theorem gap_lemma (ρ r α β : ℝ) (hρ : 0 < ρ) (hr : 3 / 4 * ρ ≤ r) (hβ : β ≤ 1 / 8)
    (hα : α ≤ ρ / 8) : ρ / 2 ≤ r * (1 - β) - α ∧ ρ / 8 < ρ / 2 := by
  have h : 3 / 4 * ρ * (7 / 8) ≤ r * (1 - β) :=
    mul_le_mul hr (by linarith) (by norm_num) (by linarith)
  constructor <;> linarith

/-- §4.D, the worked example with `a = 0`, `d = 2`, `b = 0.1`: `λ = 1 - √1.01` solves
`-λ - 0.01/(2 - λ) = 0`, lies between `-0.00499` and `-0.00498`, and second-order perturbation
theory gives `-b²/d = -0.005`. -/
theorem decimation_example :
    -(1 - √1.01) - 0.01 / (2 - (1 - √1.01)) = 0
      ∧ -0.00499 < 1 - √1.01 ∧ 1 - √1.01 < -0.00498 ∧ -(0.1 : ℝ) ^ 2 / 2 = -0.005 := by
  have hs : √1.01 ^ 2 = 1.01 := Real.sq_sqrt (by norm_num)
  have h1 : (1.00498 : ℝ) < √1.01 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √1.01 < 1.00499 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, by linarith, by linarith, by norm_num⟩
  have h3 : (2 - (1 - √1.01)) ≠ 0 := by linarith
  field_simp
  nlinarith [hs]

/-- §4.E on the smallest model: the matrix with rows `(z, g)`, `(g, z + w)` is `z + wH_f` with
`H_f = diag(0, 1)` plus a coupling `g`; decimating the upper level (a Schur complement) and
rescaling gives `ρ⁻¹(z - g²/(z + w))`, which is the linear flow `ρ⁻¹z` plus a correction
quadratic in the coupling. -/
theorem toy_renormalization (ρ z w g : ℝ) (hρ : ρ ≠ 0) (h : z + w ≠ 0) :
    ρ⁻¹ * (z - g ^ 2 / (z + w)) = ρ⁻¹ * z - g ^ 2 / (ρ * (z + w)) := by
  field_simp

/-- §4.E. Of the constants `z·1`, only `z = 0` is fixed by `z ↦ ρ⁻¹ z` when `ρ ≠ 1`. -/
theorem fixed_line (ρ z : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) : ρ⁻¹ * z = z ↔ z = 0 := by
  constructor
  · intro h
    have h2 : z * (1 - ρ) = 0 := by field_simp at h; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact h3
    · exact absurd (by linarith : ρ = 1) hρ1
  · rintro rfl; simp

/-- §4.E, §4.F. The relevant direction: for `0 < ρ < 1` and `z ≠ 0` the orbit `ρ⁻ⁿ |z|` of the
vacuum energy escapes to infinity. -/
theorem relevant_escapes (ρ z : ℝ) (hρ : 0 < ρ) (hρ1 : ρ < 1) (hz : z ≠ 0) :
    Filter.Tendsto (fun n : ℕ => ρ⁻¹ ^ n * |z|) Filter.atTop Filter.atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hρ).mpr hρ1)).atTop_mul_const (abs_pos.mpr hz)

/-- §4.E. The irrelevant direction: an interaction multiplied by `q < 1` at every step,
`γ_n = qⁿ γ₀`, tends to zero. -/
theorem irrelevant_dies (q γ : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) :
    Filter.Tendsto (fun n : ℕ => q ^ n * γ) Filter.atTop (nhds 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const γ

/-- §4.F. `∑ γ_j ≤ 2γ₀` when the interaction at least halves at every step. -/
theorem gamma_sum (q γ : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1 / 2) (hγ : 0 ≤ γ) (n : ℕ) :
    ∑ j ∈ Finset.range n, q ^ j * γ ≤ 2 * γ := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range n, q ^ j ≤ 2 - 2 * q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [pow_nonneg h0 n]
  rw [← Finset.sum_mul]
  nlinarith [key n, pow_nonneg h0 n]

/-- §4.F. The approximations `e_n` converge: if `|e_{n+1} - e_n| ≤ C ρⁿ` with `ρ < 1`, the
sequence has a limit (Mathlib's `cauchySeq_of_le_geometric`). -/
theorem tuning_cauchy (e : ℕ → ℂ) (C ρ : ℝ) (hρ : ρ < 1)
    (h : ∀ n, ‖e (n + 1) - e n‖ ≤ C * ρ ^ n) :
    ∃ l : ℂ, Filter.Tendsto e Filter.atTop (nhds l) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric ρ C hρ fun n => by rw [dist_comm, dist_eq_norm]; exact h n)

/-- §4.F. `∏ (1 + λ_j) ≤ e^{∑ λ_j}` for `λ_j ≥ 0`. -/
theorem prod_le_exp_sum (lam : ℕ → ℝ) (h : ∀ j, 0 ≤ lam j) (k : ℕ) :
    ∏ j ∈ Finset.range k, (1 + lam j) ≤ rexp (∑ j ∈ Finset.range k, lam j) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun j _ => by linarith [h j])
    (fun j _ => by linarith [Real.add_one_le_exp (lam j)])

/-- §4.F. The telescoping estimate summed: if `∑_{k<n} γ_k ≤ 2γ₀`, then
`∑_{k<n} (16γ_k/ρ) e^{32γ₀/ρ} ≤ (32γ₀/ρ) e^{32γ₀/ρ}`. -/
theorem telescoping_bound (γ : ℕ → ℝ) (γ0 ρ : ℝ) (hρ : 0 < ρ) (n : ℕ)
    (hsum : ∑ k ∈ Finset.range n, γ k ≤ 2 * γ0) :
    ∑ k ∈ Finset.range n, 16 * γ k / ρ * rexp (32 * γ0 / ρ)
      ≤ 32 * γ0 / ρ * rexp (32 * γ0 / ρ) := by
  have e : ∑ k ∈ Finset.range n, 16 * γ k / ρ * rexp (32 * γ0 / ρ)
      = 16 * (∑ k ∈ Finset.range n, γ k) / ρ * rexp (32 * γ0 / ρ) := by
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply div_le_div_of_nonneg_right _ hρ.le
  linarith

/-- §4.F. The bound is below `1` (so `Ψ_∞ ≠ 0`) as soon as `x = 32γ₀/ρ ≤ ½`: then
`x eˣ < 1`. -/
theorem dressing_nonzero (x : ℝ) (h1 : x ≤ 1 / 2) : x * rexp x < 1 := by
  have h2 : rexp (1 / 2) * rexp (1 / 2) = rexp 1 := by rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 : rexp (1 / 2) < 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have h5 : rexp x ≤ rexp (1 / 2) := Real.exp_le_exp.mpr h1
  nlinarith [Real.exp_pos x]

/-- §4.F, no spectrum below `e`: if the vacuum coordinate `f` decreases with slope at most
`-c < 0` and `f(e) = 0`, then `f(λ) ≥ c (e - λ) > 0` for `λ < e`. -/
theorem below_e_positive (f : ℝ → ℝ) (c e : ℝ) (hc : 0 < c)
    (hf : ∀ x y, x < y → f y - f x ≤ -c * (y - x)) (he : f e = 0) (lam : ℝ) (hlam : lam < e) :
    c * (e - lam) ≤ f lam ∧ 0 < f lam := by
  have h1 := hf lam e hlam
  have h2 : 0 < c * (e - lam) := mul_pos hc (sub_pos.mpr hlam)
  constructor <;> linarith

/-- §4.F. The set `S = {Re w ≥ 0, |Im w| ≤ ⅓ Re w}` of Thm 24.1 is a cone with its tip at `0`:
it is closed under addition, and its only point with `Re w = 0` is `0`. -/
theorem cone_tip (w w' : ℂ) (h1 : |w.im| ≤ w.re / 3) (h1' : |w'.im| ≤ w'.re / 3) :
    |(w + w').im| ≤ (w + w').re / 3 ∧ (w.re = 0 → w = 0) := by
  constructor
  · rw [Complex.add_im, Complex.add_re]
    exact (abs_add_le _ _).trans (by linarith)
  · intro h
    rw [h, zero_div] at h1
    exact Complex.ext h (abs_nonpos_iff.mp h1)

end RG

end QMFields
