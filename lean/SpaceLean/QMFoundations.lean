import Mathlib
import SpaceLean.Reflections
import SpaceLean.MatrixExp

/-!
# Foundations of quantum mechanics (lesson `qm_foundations`)

What a computer can check of book chapters 1–5 of Gustafson & Sigal, *Mathematical Concepts of
Quantum Mechanics*: identities of explicit functions (by derivatives), identities in a complex
algebra with the commutation relation `X P - P X = iħ`, statements about symmetric operators on a
complex inner product space (no boundedness and no completeness assumed), and one-variable
estimates.

* **§1, waves and the classical limit.** Interference (`interference`, `fringes`); the free action
  solves the Hamilton–Jacobi equation (`hamilton_jacobi_free`); the polar form `a e^{iS/α}` splits
  the Schrödinger equation into Hamilton–Jacobi and transport (`polar_deriv`, `polar_deriv2`,
  `wkb_split`), leaving the residual `(α²/2m) e^{iS/α} a''` (`wkb_residual`); the transport
  equation is the continuity equation (`continuity_from_transport`).
* **§2, dynamics.** The estimate `‖(A - z)ψ‖² = ‖(A - μ)ψ‖² + ν²‖ψ‖²` for a symmetric operator
  (`resolvent_identity`) with its consequences (`resolvent_lower_bound`, `resolvent_injective`,
  `resolvent_bound`); the Neumann series (`neumann`) and the spreading of invertibility to a disc
  (`resolvent_disc`); the estimate of Kato and Rellich (`kato_rellich_estimate`,
  `kato_rellich_small`); the bounded approximations of an operator (`yosida_operator`,
  `yosida_bounded`, `yosida_tendsto`); the kernel of the free propagator solves the free
  Schrödinger equation (`freeKernel_solves`), and so does a plane wave (`plane_wave_solves`).
* **§3, observables.** `(i/ħ)[H, X] = P/m` (`velocity_commutator`), `[V, p] = iħV'`
  (`potential_momentum_commutator`), the oscillator (`oscillator_commutators`), the Lie algebra of
  rotations (`so3_relations`) and `[ℓ₁, ℓ₂] = -ℓ₃` for commuting derivations
  (`angular_momentum_commutator`, `angular_momentum_polynomials`), the continuity equation
  (`current_divergence`, `continuity_equation`, `current_polar`).
* **§4, quantization.** The commutation relation on polynomials (`ccr_polynomial`), the symmetric
  ordering (`symmetric_ordering`, `xp_px_three`), the symplectic pairing as a commutator
  (`weyl_exponent_commutator`), gauge covariance (`gauge_momentum`, `gauge_covariance`), spin one
  half (`spin_half`), `SU(2)` acting by rotations (`det_hx`, `hx_surjective`, `su2_rotates`),
  permutations and two particles (`permAct_mul`, `trivial_or_sign`, `two_particles`), the
  Hamiltonian of a charged particle (`legendre_charged`).
* **§5, uncertainty and stability.** Heisenberg's inequality from the commutation relation
  (`heisenberg`), its minimizer (`gaussian_minimizer`, `coherent_density`,
  `coherent_uncertainty`), Hardy's inequality for radial functions (`hardy_pointwise`,
  `hardy_shell`, `hardy_exponential`), scaling (`scaling`, `scaling_min`,
  `inverse_square_collapse`) and the lower bounds for hydrogen and for atoms (`hydrogen_min`,
  `hydrogen_factor_four`, `atom_bound`).

Not here, because Mathlib does not have them: self-adjointness of Schrödinger operators, the
theorems of Kato–Rellich and Stone for unbounded operators, the free propagator as an operator on
`L²`, Weyl quantization, Hardy's inequality on `ℝ³`. The finite-dimensional statements (Robertson's
inequality, the unitary group `e^{-itH}`, Ehrenfest's equation, the Pauli matrices) are in
`QMConcepts`, `Hamilton`, `MatrixExp` and `Reflections`.
-/

open Complex ComplexConjugate Filter Topology MeasureTheory

namespace QMFoundations

/-! ## §1. Wave functions, the Schrödinger equation and the classical limit -/

/-- **§1.B, interference.** `|ψ₁ + ψ₂|² = |ψ₁|² + |ψ₂|² + 2 Re(ψ̄₁ ψ₂)` for two complex numbers. -/
theorem interference (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 + 2 * (conj z * w).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **§1.B, a global phase is invisible**: `|e^{iθ} ψ| = |ψ|`. -/
theorem global_phase (θ : ℝ) (z : ℂ) : ‖exp (θ * I) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **§1.B, a relative phase is visible**: two waves of modulus one with the phase difference `θ`
give the intensity `|1 + e^{iθ}|² = 2 + 2 cos θ`, which runs from `4` (bright) to `0` (dark). -/
theorem fringes (θ : ℝ) : ‖1 + exp (θ * I)‖ ^ 2 = 2 + 2 * Real.cos θ := by
  rw [interference, Complex.norm_exp_ofReal_mul_I, norm_one, map_one, one_mul,
    Complex.exp_ofReal_mul_I_re]
  ring

/-- **§1.C, the Hamilton–Jacobi equation for the free action.** For `S(x, t) = m (x - y)² / (2t)`
the derivative in `x` is `m (x - y) / t` and the derivative in `t` is `-(∂ₓS)² / (2m)`:
`∂ₜS = -h(x, ∂ₓS)` with `h = k² / (2m)`. -/
theorem hamilton_jacobi_free {m t : ℝ} (hm : m ≠ 0) (ht : t ≠ 0) (x y : ℝ) :
    HasDerivAt (fun x : ℝ => m * (x - y) ^ 2 / (2 * t)) (m * (x - y) / t) x ∧
      HasDerivAt (fun t : ℝ => m * (x - y) ^ 2 / (2 * t))
        (-(1 / (2 * m)) * (m * (x - y) / t) ^ 2) t := by
  constructor
  · convert ((((hasDerivAt_id' x).sub_const y).pow 2).const_mul m).div_const (2 * t) using 1
    field_simp
    ring
  · convert (hasDerivAt_inv ht).const_mul (m * (x - y) ^ 2 / 2) using 1
    · funext s
      ring
    · field_simp

/-- **§1.D, the momentum of a stationary state.** In the allowed region `V ≤ E` the number
`k = √(2m(E - V))` satisfies `k² / (2m) + V = E`. -/
theorem stationary_momentum {m E V : ℝ} (hm : 0 < m) (hV : V ≤ E) :
    √(2 * m * (E - V)) ^ 2 / (2 * m) + V = E := by
  rw [Real.sq_sqrt (by have := sub_nonneg.mpr hV; positivity)]
  field_simp
  ring

/-- **§1.D, the derivative of the polar form.** If `a` and `S` are real functions with the
derivatives `a'`, `S'` at `x`, then `ψ = a e^{iS/α}` has the derivative
`(a' + i a S' / α) e^{iS/α}`. -/
theorem polar_deriv {a S : ℝ → ℝ} {a' S' x : ℝ} (α : ℝ) (ha : HasDerivAt a a' x)
    (hS : HasDerivAt S S' x) :
    HasDerivAt (fun x : ℝ => (a x : ℂ) * exp (I * S x / α))
      (((a' : ℂ) + I * a x * S' / α) * exp (I * S x / α)) x := by
  have h1 : HasDerivAt (fun x : ℝ => (a x : ℂ)) a' x := ha.ofReal_comp
  have h2 : HasDerivAt (fun x : ℝ => I * (S x : ℂ) / α) (I * S' / α) x :=
    (hS.ofReal_comp.const_mul I).div_const _
  convert h1.mul h2.cexp using 1
  ring

/-- **§1.D, the second derivative of the polar form**:
`ψ'' = (a'' + 2i a' S' / α + i a S'' / α - a S'² / α²) e^{iS/α}`. -/
theorem polar_deriv2 {a a' S S' : ℝ → ℝ} {a'' S'' x : ℝ} (α : ℝ)
    (ha : HasDerivAt a (a' x) x) (hS : HasDerivAt S (S' x) x)
    (ha' : HasDerivAt a' a'' x) (hS' : HasDerivAt S' S'' x) :
    HasDerivAt (fun x : ℝ => ((a' x : ℂ) + I * a x * S' x / α) * exp (I * S x / α))
      (((a'' : ℂ) + 2 * I * a' x * S' x / α + I * a x * S'' / α - a x * S' x ^ 2 / α ^ 2) *
        exp (I * S x / α)) x := by
  have h2 : HasDerivAt (fun x : ℝ => I * (S x : ℂ) / α) (I * S' x / α) x :=
    (hS.ofReal_comp.const_mul I).div_const _
  have h3 : HasDerivAt (fun x : ℝ => (a' x : ℂ) + I * a x * S' x / α)
      ((a'' : ℂ) + (I * a' x * S' x + I * a x * S'') / α) x :=
    ha'.ofReal_comp.add (((ha.ofReal_comp.const_mul I).mul hS'.ofReal_comp).div_const _)
  convert h3.mul h2.cexp using 1
  linear_combination (-(a x : ℂ) * S' x ^ 2 / α ^ 2 * exp (I * S x / α)) * I_sq

/-- **§1.D, the Schrödinger equation in polar form** (the algebraic step). With `ψ = a e^{iS/α}`,
whose derivatives are those of `polar_deriv` and `polar_deriv2`, the expression
`iα ∂ₜψ + (α²/2m) ∂ₓ²ψ - Vψ` is `e^{iS/α}` times a real part, which is the Hamilton–Jacobi equation
with the correction `α² a'' / (2m)`, plus `iα` times the transport equation. -/
theorem wkb_split {α : ℝ} (hα : α ≠ 0) (m V a aₜ a' a'' Sₜ S' S'' : ℝ) (E : ℂ) :
    I * α * (((aₜ : ℂ) + I * a * Sₜ / α) * E) +
        (α : ℂ) ^ 2 / (2 * m) *
          (((a'' : ℂ) + 2 * I * a' * S' / α + I * a * S'' / α - a * S' ^ 2 / α ^ 2) * E) -
        V * (a * E) =
      ((-(a * Sₜ) - a * S' ^ 2 / (2 * m) - V * a + α ^ 2 * a'' / (2 * m) : ℂ) +
          I * α * (aₜ + a' * S' / m + a * S'' / (2 * m))) * E := by
  have hα' : (α : ℂ) ≠ 0 := by exact_mod_cast hα
  have e1 : I * α * (I * a * Sₜ / α) = (I * I) * (α / α) * (a * Sₜ) := by ring
  have e2 : (α : ℂ) ^ 2 / (2 * m) * (2 * I * a' * S' / α) = (α / α) * (I * α * (a' * S' / m)) := by
    ring
  have e3 : (α : ℂ) ^ 2 / (2 * m) * (I * a * S'' / α) = (α / α) * (I * α * (a * S'' / (2 * m))) := by
    ring
  have e4 : (α : ℂ) ^ 2 / (2 * m) * (a * S' ^ 2 / α ^ 2) = (α / α) ^ 2 * (a * S' ^ 2 / (2 * m)) := by
    ring
  rw [div_self hα', I_mul_I] at e1
  rw [div_self hα'] at e2 e3 e4
  linear_combination E * e1 + E * e2 + E * e3 - E * e4

/-- **§1.D and §2.F, the residual of the semiclassical wave.** If `S` solves the Hamilton–Jacobi
equation `Sₜ + S'² / (2m) + V = 0` and `a` the transport equation `aₜ = -S' a' / m - a S'' / (2m)`,
then `(iα ∂ₜ - H_α)(a e^{iS/α}) = (α² / 2m) e^{iS/α} a''`: only the dropped term is left. -/
theorem wkb_residual {α : ℝ} (hα : α ≠ 0) (m V a aₜ a' a'' Sₜ S' S'' : ℝ) (E : ℂ)
    (hHJ : Sₜ + S' ^ 2 / (2 * m) + V = 0) (hT : aₜ = -(1 / m) * S' * a' - 1 / (2 * m) * a * S'') :
    I * α * (((aₜ : ℂ) + I * a * Sₜ / α) * E) +
        (α : ℂ) ^ 2 / (2 * m) *
          (((a'' : ℂ) + 2 * I * a' * S' / α + I * a * S'' / α - a * S' ^ 2 / α ^ 2) * E) -
        V * (a * E) =
      (α : ℂ) ^ 2 / (2 * m) * E * a'' := by
  rw [wkb_split hα]
  have h1 : (Sₜ : ℂ) + S' ^ 2 / (2 * m) + V = 0 := by exact_mod_cast hHJ
  have h2 : (aₜ : ℂ) = -(1 / m) * S' * a' - 1 / (2 * m) * a * S'' := by exact_mod_cast hT
  linear_combination (-(a : ℂ) * E) * h1 + (I * α * E) * h2

/-- **§1.D, the continuity equation from the transport equation.** With `ρ = a²` and
`j = a² S' / m`, the derivative of `j` in `x` is `(2 a a' S' + a² S'') / m`, and the transport
equation `aₜ = -S' a' / m - a S'' / (2m)` makes `∂ₜρ = 2 a aₜ` equal to minus that. -/
theorem continuity_from_transport {a a' S' : ℝ → ℝ} {S'' x : ℝ} (m aₜ : ℝ)
    (ha : HasDerivAt a (a' x) x) (hS' : HasDerivAt S' S'' x)
    (hT : aₜ = -(1 / m) * S' x * a' x - 1 / (2 * m) * a x * S'') :
    HasDerivAt (fun x : ℝ => a x ^ 2 * S' x / m) ((2 * a x * a' x * S' x + a x ^ 2 * S'') / m) x ∧
      2 * a x * aₜ = -((2 * a x * a' x * S' x + a x ^ 2 * S'') / m) := by
  constructor
  · convert ((ha.pow 2).mul hS').div_const m using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
  · rw [hT]
    ring

/-- **§2.F, the method of characteristics.** Along a curve with the velocity `ẋ = S' / m` the
derivative of the amplitude, `aₜ + a' ẋ`, is `-(S'' / 2m) a`: the transport equation is a scalar
linear equation on each classical path. -/
theorem transport_along_ray (m a aₜ a' S' S'' : ℝ)
    (hT : aₜ = -(1 / m) * S' * a' - 1 / (2 * m) * a * S'') :
    aₜ + a' * (S' / m) = -(1 / (2 * m)) * S'' * a := by
  rw [hT]
  ring

/-- **§2.F, the free amplitude.** For the free action `S = m x² / (2t)`, with `S'' = m / t`, the
amplitude `a = 1 / √t` (constant in `x`) solves the transport equation `aₜ = -a S'' / (2m)`. -/
theorem free_amplitude {m t : ℝ} (hm : m ≠ 0) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => 1 / √t) (-(1 / (2 * m)) * (1 / √t) * (m / t)) t := by
  have hs : √t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have h := (Real.hasDerivAt_sqrt ht.ne').inv hs
  have e : √t ^ 2 = t := Real.sq_sqrt ht.le
  convert h using 1
  · funext s
    simp
  · rw [e]
    field_simp

/-! ## §2. Dynamics -/

/-- **§2.A, the worked example.** For `H = σ₁` (`H² = 1`, `ħ = 1`) the propagator is
`e^{-itH} = cos t - i sin t · H` (this is `MatrixExp.exp_involution`), and applied to `(1, 0)` it
gives `(cos t, -i sin t)`. -/
theorem flip_propagator (t : ℝ) :
    NormedSpace.exp (t • ((-I) • Reflections.σx)) =
        Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin t • ((-I) • Reflections.σx) ∧
      (Real.cos t • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Real.sin t • ((-I) • Reflections.σx)).mulVec
          ![1, 0] = ![(Real.cos t : ℂ), -I * Real.sin t] := by
  refine ⟨MatrixExp.exp_involution _ Reflections.pauli_sq.1 t, ?_⟩
  ext i
  fin_cases i <;> simp [Reflections.σx, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

/-- **§2.A, the probabilities of the worked example add up to one**:
`|cos t|² + |-i sin t|² = 1`. -/
theorem flip_probability (t : ℝ) : ‖(Real.cos t : ℂ)‖ ^ 2 + ‖-I * (Real.sin t : ℂ)‖ ^ 2 = 1 := by
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact Real.cos_sq_add_sin_sq t

/-- **§2.A, momentum is unbounded.** The plane wave `e^{ikx/ħ}` is an eigenfunction of
`p = -iħ d/dx` with the eigenvalue `k`, for every real `k`: no constant `C` bounds `|pψ|` by
`C |ψ|`. -/
theorem momentum_eigen {ħ : ℝ} (hħ : ħ ≠ 0) (k x : ℝ) :
    HasDerivAt (fun x : ℝ => exp (I * k * x / ħ)) (I * k / ħ * exp (I * k * x / ħ)) x ∧
      -(I * ħ) * (I * k / ħ * exp (I * k * x / ħ)) = k * exp (I * k * x / ħ) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  constructor
  · have h : HasDerivAt (fun x : ℝ => I * k * (x : ℂ) / ħ) (I * k / ħ) x := by
      simpa using (((hasDerivAt_id x).ofReal_comp).const_mul (I * k)).div_const (ħ : ℂ)
    convert h.cexp using 1
    ring
  · rw [show -(I * ħ) * (I * k / ħ * exp (I * k * x / ħ)) =
        -(I * I) * (ħ / ħ) * (k * exp (I * k * x / ħ)) by ring, I_mul_I, div_self hħ']
    ring

/-- **§2.A, the oscillating bump.** For `ψₙ = e^{inx} g` the derivative is
`(i n g + g') e^{inx}`: the first term grows with `n` while `|ψₙ| = |g|` does not. -/
theorem oscillating_bump {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (n : ℝ) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x : ℝ => exp (I * n * x) * g x) ((I * n * g x + g') * exp (I * n * x)) x ∧
      ‖exp (I * n * x) * g x‖ = ‖g x‖ := by
  constructor
  · have h : HasDerivAt (fun x : ℝ => I * n * (x : ℂ)) (I * n) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (I * n)
    convert h.cexp.mul hg using 1
    ring
  · rw [norm_mul, show I * (n : ℂ) * x = ((n * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- **§2.B, the polarization identity** (Mathlib's `inner_eq_sum_norm_sq_div_four`): the inner
product, conjugate-linear in the first slot, is recovered from four norms. -/
theorem polarization (ψ φ : E) :
    ⟪ψ, φ⟫ = ((‖ψ + φ‖ : ℂ) ^ 2 - (‖ψ - φ‖ : ℂ) ^ 2 - I * (‖ψ + I • φ‖ : ℂ) ^ 2 +
      I * (‖ψ - I • φ‖ : ℂ) ^ 2) / 4 := by
  have h := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) ψ φ
  simp only [RCLike.I_to_complex, RCLike.ofReal_eq_complex_ofReal] at h
  rw [h]
  ring

/-- The mean of a symmetric operator, shifted by a real number, is real. -/
theorem shifted_mean_real (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (μ : ℝ) (ψ : E) :
    (⟪A ψ - (μ : ℂ) • ψ, ψ⟫).im = 0 := by
  have h1 : (⟪A ψ, ψ⟫).im = 0 := Complex.conj_eq_iff_im.mp (hA.conj_inner_sym ψ ψ)
  rw [inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, Complex.sub_im, h1]
  simp [← Complex.ofReal_pow]

/-- **§2.C, the estimate behind self-adjointness.** For a symmetric operator `A` and
`z = μ + iν`: `‖(A - z)ψ‖² = ‖(A - μ)ψ‖² + ν² ‖ψ‖²`. The operator is any linear map of a complex
inner product space into itself (no boundedness, no completeness). -/
theorem resolvent_identity (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (μ ν : ℝ) (ψ : E) :
    ‖A ψ - ((μ : ℂ) + ν * I) • ψ‖ ^ 2 = ‖A ψ - (μ : ℂ) • ψ‖ ^ 2 + ν ^ 2 * ‖ψ‖ ^ 2 := by
  have e : A ψ - ((μ : ℂ) + ν * I) • ψ = (A ψ - (μ : ℂ) • ψ) - ((ν : ℂ) * I) • ψ := by
    rw [add_smul]
    abel
  have hre := shifted_mean_real A hA μ ψ
  rw [e, @norm_sub_sq ℂ, inner_smul_right, norm_smul]
  have h0 : RCLike.re ((ν : ℂ) * I * ⟪A ψ - (μ : ℂ) • ψ, ψ⟫) = 0 := by
    change ((ν : ℂ) * I * ⟪A ψ - (μ : ℂ) • ψ, ψ⟫).re = 0
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, hre]
    ring
  rw [h0]
  simp only [norm_mul, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, mul_one, mul_pow,
    sq_abs]
  ring

/-- **§2.C, the lower bound** `‖(A - z)ψ‖ ≥ |Im z| ‖ψ‖` for a symmetric `A`. -/
theorem resolvent_lower_bound (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (z : ℂ) (ψ : E) :
    |z.im| * ‖ψ‖ ≤ ‖A ψ - z • ψ‖ := by
  have h := resolvent_identity A hA z.re z.im ψ
  rw [Complex.re_add_im] at h
  apply le_of_sq_le_sq
  · rw [mul_pow, sq_abs, h]
    nlinarith [sq_nonneg ‖A ψ - (z.re : ℂ) • ψ‖]
  · exact norm_nonneg _

/-- **§2.C, `A - z` is injective** for a symmetric `A` and `Im z ≠ 0`: a symmetric operator has
no eigenvalue off the real axis. -/
theorem resolvent_injective (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) {z : ℂ} (hz : z.im ≠ 0) (ψ : E)
    (h : A ψ = z • ψ) : ψ = 0 := by
  have h1 := resolvent_lower_bound A hA z ψ
  rw [h, sub_self, norm_zero] at h1
  have h2 : 0 < |z.im| := abs_pos.mpr hz
  have h3 : ‖ψ‖ ≤ 0 := by nlinarith [norm_nonneg ψ]
  exact norm_le_zero_iff.mp h3

/-- **§2.C, the bound on the resolvent**, the book's (2.6): if `R` is a right inverse of `A - z`
for a symmetric `A`, then `‖R f‖ ≤ ‖f‖ / |Im z|`. -/
theorem resolvent_bound (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) {z : ℂ} (hz : z.im ≠ 0)
    (R : E → E) (hR : ∀ f, A (R f) - z • R f = f) (f : E) : ‖R f‖ ≤ ‖f‖ / |z.im| := by
  have h1 := resolvent_lower_bound A hA z (R f)
  rw [hR f] at h1
  rw [le_div_iff₀ (abs_pos.mpr hz)]
  linarith

/-- **§2.C, Example 2.5.** In Fourier space `p + i` is the multiplication by `k + i`, which is
never zero and has the modulus `(1 + k²)^{1/2}`. -/
theorem momentum_symbol (k : ℝ) : ‖(k : ℂ) + I‖ = √(1 + k ^ 2) ∧ (k : ℂ) + I ≠ 0 := by
  have h : ‖(k : ℂ) + I‖ = √(1 + k ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp
    ring
  refine ⟨h, ?_⟩
  rw [← norm_pos_iff, h]
  positivity

/-- **§2.C, the Neumann series** (Mathlib's `geom_series_mul_neg` and `mul_neg_geom_series`): in a
complete normed ring, `‖K‖ < 1` makes `∑ (-K)ⁿ` a two-sided inverse of `1 + K`. -/
theorem neumann {R : Type*} [NormedRing R] [CompleteSpace R] (K : R) (hK : ‖K‖ < 1) :
    (∑' n : ℕ, (-K) ^ n) * (1 + K) = 1 ∧ (1 + K) * (∑' n : ℕ, (-K) ^ n) = 1 := by
  have hK' : ‖-K‖ < 1 := by rwa [norm_neg]
  have h1 := geom_series_mul_neg (-K) hK'
  have h2 := mul_neg_geom_series (-K) hK'
  rw [sub_neg_eq_add] at h1 h2
  exact ⟨h1, h2⟩

/-- **§2.C, invertibility spreads to a disc.** In a complex Banach algebra, if `R` is the inverse
of `A - z₀` with `‖R‖ ≤ 1 / |Im z₀|` and `|z - z₀| < |Im z₀|`, then `A - z` is invertible: it is
`(A - z₀)(1 - (z - z₀) R)` and the second factor is inverted by a Neumann series. -/
theorem resolvent_disc {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (A R : 𝔸) (z z₀ : ℂ) (h1 : (A - z₀ • 1) * R = 1) (h2 : R * (A - z₀ • 1) = 1)
    (hR : ‖R‖ ≤ 1 / |z₀.im|) (hz : ‖z - z₀‖ < |z₀.im|) :
    A - z • 1 = (A - z₀ • 1) * (1 - (z - z₀) • R) ∧ IsUnit (A - z • 1) := by
  have e : A - z • 1 = (A - z₀ • 1) * (1 - (z - z₀) • R) := by
    rw [mul_sub, mul_one, mul_smul_comm, h1, sub_smul]
    abel
  refine ⟨e, ?_⟩
  have hpos : 0 < |z₀.im| := lt_of_le_of_lt (norm_nonneg _) hz
  have hsmall : ‖(z - z₀) • R‖ < 1 := by
    rw [norm_smul]
    calc ‖z - z₀‖ * ‖R‖ ≤ ‖z - z₀‖ * (1 / |z₀.im|) :=
          mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ = ‖z - z₀‖ / |z₀.im| := by ring
      _ < 1 := (div_lt_one hpos).mpr hz
  rw [e]
  exact (Units.isUnit ⟨A - z₀ • 1, R, h1, h2⟩).mul (isUnit_one_sub_of_norm_lt_one hsmall)

/-- **§2.C, the estimate of the Kato–Rellich theorem.** Let `H₀` be symmetric and
`‖Vψ‖ ≤ a ‖H₀ψ‖ + b ‖ψ‖`. Then for every real `λ ≠ 0`:
`‖Vψ‖ ≤ (a + b / |λ|) ‖(H₀ - iλ)ψ‖`. -/
theorem kato_rellich_estimate (H₀ V : E →ₗ[ℂ] E) (hH : H₀.IsSymmetric) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hV : ∀ ψ, ‖V ψ‖ ≤ a * ‖H₀ ψ‖ + b * ‖ψ‖) {lam : ℝ} (hlam : lam ≠ 0) (ψ : E) :
    ‖V ψ‖ ≤ (a + b / |lam|) * ‖H₀ ψ - ((lam : ℂ) * I) • ψ‖ := by
  have hid := resolvent_identity H₀ hH 0 lam ψ
  simp only [Complex.ofReal_zero, zero_add, zero_smul, sub_zero] at hid
  set N := ‖H₀ ψ - ((lam : ℂ) * I) • ψ‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hpos : 0 < |lam| := abs_pos.mpr hlam
  have k1 : ‖H₀ ψ‖ ≤ N := by
    apply le_of_sq_le_sq _ hN0
    rw [hid]
    nlinarith [sq_nonneg (lam * ‖ψ‖)]
  have k2 : ‖ψ‖ ≤ N / |lam| := by
    rw [le_div_iff₀ hpos]
    apply le_of_sq_le_sq _ hN0
    rw [hid, mul_pow, sq_abs]
    nlinarith [sq_nonneg ‖H₀ ψ‖]
  calc ‖V ψ‖ ≤ a * ‖H₀ ψ‖ + b * ‖ψ‖ := hV ψ
    _ ≤ a * N + b * (N / |lam|) :=
        add_le_add (mul_le_mul_of_nonneg_left k1 ha) (mul_le_mul_of_nonneg_left k2 hb)
    _ = (a + b / |lam|) * N := by ring

/-- **§2.C, the relative bound wins for large `λ`**: if `a < 1` and `b ≥ 0`, then
`a + b / |λ| < 1` as soon as `|λ| > b / (1 - a)`. -/
theorem kato_rellich_small {a b lam : ℝ} (ha : a < 1) (h : b / (1 - a) < |lam|) (hb : 0 ≤ b) :
    a + b / |lam| < 1 := by
  have h1 : 0 < 1 - a := by linarith
  have hpos : 0 < |lam| := lt_of_le_of_lt (by positivity) h
  have h2 : b < |lam| * (1 - a) := (div_lt_iff₀ h1).mp h
  have h3 : b / |lam| < 1 - a := by
    rw [div_lt_iff₀ hpos]
    linarith
  linarith

/-- **§2.C, hydrogen: the singular part of the Coulomb potential is square-integrable.** In
spherical coordinates `∫_{|x| ≤ 1} |x|⁻² dx` is the radial integral of `4π r² · r⁻²` over
`(0, 1]`, and that is `4π`. (The passage to spherical coordinates is `IntroMultiple.ball_integral`.) -/
theorem coulomb_local_square :
    ∫ r in Set.Ioc (0 : ℝ) 1, 4 * Real.pi * r ^ 2 * (1 / r) ^ 2 = 4 * Real.pi := by
  have h : ∫ r in Set.Ioc (0 : ℝ) 1, 4 * Real.pi * r ^ 2 * (1 / r) ^ 2 =
      ∫ _ in Set.Ioc (0 : ℝ) 1, 4 * Real.pi := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have : r ≠ 0 := hr.1.ne'
    simp only
    field_simp
  rw [h]
  simp

/-- **§2.D, the bounded approximations of an operator.** If `P` inverts `A + iλ` and `Q` inverts
`A - iλ` from the left, then `(P + Q)(A² + λ²) = 2A`: the operator
`A_λ = (λ²/2)[(A + iλ)⁻¹ + (A - iλ)⁻¹]` is `λ² A (A² + λ²)⁻¹`. An identity in any complex algebra. -/
theorem yosida_operator {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (A P Q : 𝔸) (lam : ℝ)
    (hP : P * (A + ((lam : ℂ) * I) • 1) = 1) (hQ : Q * (A - ((lam : ℂ) * I) • 1) = 1) :
    (P + Q) * (A * A + ((lam : ℂ) ^ 2) • 1) = A + A := by
  have hc : ((lam : ℂ) * I) * ((lam : ℂ) * I) = -(lam : ℂ) ^ 2 := by
    linear_combination (lam : ℂ) ^ 2 * I_sq
  have hAB : A * (((lam : ℂ) * I) • (1 : 𝔸)) = (((lam : ℂ) * I) • (1 : 𝔸)) * A := by
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  have hBB : (((lam : ℂ) * I) • (1 : 𝔸)) * (((lam : ℂ) * I) • (1 : 𝔸)) =
      (-(lam : ℂ) ^ 2) • (1 : 𝔸) := by
    rw [smul_mul_smul_comm, mul_one, hc]
  have f1 : A * A + ((lam : ℂ) ^ 2) • (1 : 𝔸) =
      (A + ((lam : ℂ) * I) • 1) * (A - ((lam : ℂ) * I) • 1) := by
    rw [add_mul, mul_sub, mul_sub, hAB, hBB, neg_smul]
    abel
  have f2 : A * A + ((lam : ℂ) ^ 2) • (1 : 𝔸) =
      (A - ((lam : ℂ) * I) • 1) * (A + ((lam : ℂ) * I) • 1) := by
    rw [sub_mul, mul_add, mul_add, hAB, hBB, neg_smul]
    abel
  rw [add_mul]
  nth_rewrite 1 [f1]
  rw [f2, ← mul_assoc, ← mul_assoc, hP, hQ, one_mul, one_mul]
  abel

/-- **§2.D, the approximation on a number.** `λ² a / (a² + λ²)` is bounded by `λ / 2` in modulus
for `λ > 0`. -/
theorem yosida_bounded (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    |lam ^ 2 * a / (a ^ 2 + lam ^ 2)| ≤ lam / 2 := by
  have hpos : 0 < a ^ 2 + lam ^ 2 := by positivity
  rw [abs_le]
  constructor
  · rw [le_div_iff₀ hpos]
    nlinarith [mul_nonneg hlam.le (sq_nonneg (a + lam))]
  · rw [div_le_iff₀ hpos]
    nlinarith [mul_nonneg hlam.le (sq_nonneg (a - lam))]

/-- **§2.D, the approximation converges**: `λ² a / (a² + λ²) → a` as `λ → ∞`. -/
theorem yosida_tendsto (a : ℝ) :
    Tendsto (fun lam : ℝ => lam ^ 2 * a / (a ^ 2 + lam ^ 2)) atTop (𝓝 a) := by
  have h1 : Tendsto (fun lam : ℝ => a ^ 2 + lam ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
  have h2 : Tendsto (fun lam : ℝ => a - a ^ 3 * (a ^ 2 + lam ^ 2)⁻¹) atTop (𝓝 (a - a ^ 3 * 0)) :=
    tendsto_const_nhds.sub (h1.inv_tendsto_atTop.const_mul (a ^ 3))
  rw [mul_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with lam hlam
  have hpos : 0 < a ^ 2 + lam ^ 2 := by positivity
  field_simp
  ring

/-- **§2.D, translations are generated by momentum.** The derivative of `b ↦ ψ(x + b)` at `b = 0`
is `ψ'(x) = (i/ħ)(pψ)(x)` with `p = -iħ d/dx`, and on a plane wave the translation by `b` is the
multiplication by `e^{ibk/ħ}`. -/
theorem translation_generator {ψ : ℝ → ℂ} {ψ' : ℂ} {x : ℝ} {ħ : ℝ} (hħ : ħ ≠ 0)
    (hψ : HasDerivAt ψ ψ' x) (k b : ℝ) :
    HasDerivAt (fun b : ℝ => ψ (x + b)) ψ' 0 ∧ ψ' = I / ħ * (-(I * ħ) * ψ') ∧
      exp (I * b * k / ħ) * exp (I * k * x / ħ) = exp (I * k * ((x + b : ℝ) : ℂ) / ħ) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  refine ⟨?_, ?_, ?_⟩
  · have h : HasDerivAt ψ ψ' (x + 0) := by simpa using hψ
    exact h.comp_const_add
  · rw [show I / ħ * (-(I * ħ) * ψ') = -(I * I) * (ħ / ħ) * ψ' by ring, I_mul_I, div_self hħ']
    ring
  · rw [← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- **§2.E, the kernel of the free propagator has a constant modulus and factorizes.**
`e^{im(x-y)²/(2ħt)} = e^{imx²/(2ħt)} · e^{-i(mx/t)y/ħ} · e^{imy²/(2ħt)}`, and each factor has the
modulus one. -/
theorem kernel_factor (m ħ t x y : ℝ) :
    exp (I * (m * (x - y) ^ 2 / (2 * ħ * t) : ℝ)) =
        exp (I * (m * x ^ 2 / (2 * ħ * t) : ℝ)) * exp (-(I * (m * x / t * y / ħ : ℝ))) *
          exp (I * (m * y ^ 2 / (2 * ħ * t) : ℝ)) ∧
      ‖exp (I * (m * (x - y) ^ 2 / (2 * ħ * t) : ℝ))‖ = 1 := by
  constructor
  · rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- **§2.E, dispersive decay** (on the line). An integral operator whose kernel is a constant `c`
times a phase is bounded by `|c| ∫ |ψ|`; for the free propagator `|c| = (2πħt/m)^{-1/2}` on the
line and its cube in space. -/
theorem dispersive_bound (ψ : ℝ → ℂ) (θ : ℝ → ℝ) (c : ℂ) :
    ‖∫ y, c * exp (I * θ y) * ψ y‖ ≤ ‖c‖ * ∫ y, ‖ψ y‖ := by
  calc ‖∫ y, c * exp (I * θ y) * ψ y‖ ≤ ∫ y, ‖c * exp (I * θ y) * ψ y‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ y, ‖c‖ * ‖ψ y‖ := by
        congr 1
        funext y
        rw [norm_mul, norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = ‖c‖ * ∫ y, ‖ψ y‖ := integral_const_mul _ _

/-- The kernel of the free propagator on the line, without its constant factor:
`K(x, t) = t^{-1/2} e^{imx²/(2ħt)}`. -/
noncomputable def freeKernel (m ħ x t : ℝ) : ℂ :=
  ((1 / √t : ℝ) : ℂ) * exp (I * (m * x ^ 2 / (2 * ħ * t) : ℝ))

/-- The derivative of the free kernel in time. -/
theorem freeKernel_dt {m ħ t : ℝ} (hħ : ħ ≠ 0) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t : ℝ => freeKernel m ħ x t)
      ((-(1 / (2 * t)) - I * (m * x ^ 2 / (2 * ħ * t ^ 2))) * freeKernel m ħ x t) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / √t) (-(1 / (2 * t)) * (1 / √t)) t := by
    convert free_amplitude one_ne_zero ht using 1
    field_simp
  have h2 : HasDerivAt (fun t : ℝ => m * x ^ 2 / (2 * ħ * t)) (-(m * x ^ 2 / (2 * ħ * t ^ 2))) t := by
    convert (hasDerivAt_inv ht.ne').const_mul (m * x ^ 2 / (2 * ħ)) using 1
    · funext s
      ring
    · field_simp
  have h := h1.ofReal_comp.mul ((h2.ofReal_comp.const_mul I).cexp)
  unfold freeKernel
  convert h using 1
  push_cast
  ring

/-- The first derivative of the free kernel in space. -/
theorem freeKernel_dx (m ħ t x : ℝ) :
    HasDerivAt (fun x : ℝ => freeKernel m ħ x t)
      (I * (m * x / (ħ * t)) * freeKernel m ħ x t) x := by
  have h2 : HasDerivAt (fun x : ℝ => m * x ^ 2 / (2 * ħ * t)) (m * x / (ħ * t)) x := by
    convert ((hasDerivAt_pow 2 x).const_mul m).div_const (2 * ħ * t) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [mul_comm ħ t, mul_comm (2 * ħ) t, ← mul_assoc t 2 ħ, mul_comm t 2, mul_assoc 2 t ħ,
      ← mul_assoc m 2 x, mul_comm m 2, mul_assoc 2 m x, mul_div_mul_left _ _ two_ne_zero]
  have h := ((h2.ofReal_comp.const_mul I).cexp).const_mul (((1 / √t : ℝ) : ℂ))
  unfold freeKernel
  convert h using 1
  push_cast
  ring

/-- The second derivative of the free kernel in space. -/
theorem freeKernel_dxx (m ħ t x : ℝ) :
    HasDerivAt (fun x : ℝ => I * (m * x / (ħ * t)) * freeKernel m ħ x t)
      ((I * (m / (ħ * t)) - (m * x / (ħ * t)) ^ 2) * freeKernel m ħ x t) x := by
  have h1 : HasDerivAt (fun x : ℝ => I * ((m : ℂ) * x / (ħ * t))) (I * (m / (ħ * t))) x := by
    have := ((((hasDerivAt_id x).ofReal_comp).const_mul (m : ℂ)).div_const ((ħ : ℂ) * t)).const_mul I
    simpa using this
  convert h1.mul (freeKernel_dx m ħ t x) using 1
  linear_combination (-((m : ℂ) * x / (ħ * t)) ^ 2 * freeKernel m ħ x t) * I_sq

/-- **§2.E, the kernel of the free propagator solves the free Schrödinger equation** (on the
line): `iħ ∂ₜK = -(ħ²/2m) ∂ₓ²K` for `t > 0`. -/
theorem freeKernel_solves {m ħ t : ℝ} (hm : m ≠ 0) (hħ : ħ ≠ 0) (ht : 0 < t) (x : ℝ) :
    I * ħ * deriv (fun t : ℝ => freeKernel m ħ x t) t =
      -((ħ : ℂ) ^ 2 / (2 * m)) *
        deriv (fun x : ℝ => deriv (fun x : ℝ => freeKernel m ħ x t) x) x := by
  have h1 : deriv (fun x : ℝ => freeKernel m ħ x t) =
      fun x : ℝ => I * (m * x / (ħ * t)) * freeKernel m ħ x t :=
    funext fun x => (freeKernel_dx m ħ t x).deriv
  rw [h1, (freeKernel_dt hħ ht x).deriv, (freeKernel_dxx m ħ t x).deriv]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e1 : (ħ : ℂ) ^ 2 / (2 * m) * (I * (m / (ħ * t))) = (ħ / ħ) * (m / m) * (I * ħ / (2 * t)) := by
    ring
  have e2 : (ħ : ℂ) ^ 2 / (2 * m) * ((m : ℂ) * x / (ħ * t)) ^ 2 =
      (ħ / ħ) ^ 2 * (m / m) * (m * x ^ 2 / (2 * t ^ 2)) := by
    ring
  have e3 : I * ħ * (I * ((m : ℂ) * x ^ 2 / (2 * ħ * t ^ 2))) =
      (I * I) * (ħ / ħ) * (m * x ^ 2 / (2 * t ^ 2)) := by
    ring
  rw [div_self hħ', div_self hm'] at e1 e2
  rw [div_self hħ', I_mul_I] at e3
  linear_combination (-freeKernel m ħ x t) * e3 + freeKernel m ħ x t * e1 -
    freeKernel m ħ x t * e2

/-- **§2.E, a plane wave solves the free Schrödinger equation** with the energy `k² / (2m)`:
for `ψ = e^{i(kx - k²t/(2m))/ħ}`, `∂ₜψ = -(i k²/(2mħ)) ψ`, `∂ₓψ = (ik/ħ) ψ`,
`∂ₓ²ψ = -(k²/ħ²) ψ`, and `iħ ∂ₜψ = -(ħ²/2m) ∂ₓ²ψ`. -/
theorem plane_wave_solves {ħ : ℝ} (hħ : ħ ≠ 0) (m k x t : ℝ) :
    HasDerivAt (fun t : ℝ => exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ))
        (-(I * (k ^ 2 / (2 * m * ħ))) * exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ)) t ∧
      HasDerivAt (fun x : ℝ => exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ))
        (I * k / ħ * exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ)) x ∧
      HasDerivAt (fun x : ℝ => I * k / ħ * exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ))
        (-((k : ℂ) ^ 2 / ħ ^ 2) * exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ)) x ∧
      I * ħ * (-(I * (k ^ 2 / (2 * m * ħ))) * exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ)) =
        -((ħ : ℂ) ^ 2 / (2 * m)) *
          (-((k : ℂ) ^ 2 / ħ ^ 2) * exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ)) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have ht : HasDerivAt (fun t : ℝ => I * ((k : ℂ) * x - k ^ 2 * t / (2 * m)) / ħ)
      (-(I * (k ^ 2 / (2 * m * ħ)))) t := by
    have := (((((hasDerivAt_id t).ofReal_comp).const_mul ((k : ℂ) ^ 2)).div_const
      (2 * (m : ℂ))).const_sub ((k : ℂ) * x)).const_mul I |>.div_const (ħ : ℂ)
    simp only [id_eq, Complex.ofReal_one] at this
    convert this using 1
    ring
  have hx : HasDerivAt (fun x : ℝ => I * ((k : ℂ) * x - k ^ 2 * t / (2 * m)) / ħ) (I * k / ħ) x := by
    have := (((((hasDerivAt_id x).ofReal_comp).const_mul (k : ℂ)).sub_const
      ((k : ℂ) ^ 2 * t / (2 * m))).const_mul I).div_const (ħ : ℂ)
    simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert ht.cexp using 1
    ring
  · convert hx.cexp using 1
    ring
  · convert hx.cexp.const_mul (I * k / ħ) using 1
    linear_combination (-((k : ℂ) ^ 2 / ħ ^ 2) * exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ)) * I_sq
  · have e1 : I * ħ * (I * ((k : ℂ) ^ 2 / (2 * m * ħ))) = (I * I) * (ħ / ħ) * (k ^ 2 / (2 * m)) := by
      ring
    have e2 : (ħ : ℂ) ^ 2 / (2 * m) * ((k : ℂ) ^ 2 / ħ ^ 2) = (ħ / ħ) ^ 2 * (k ^ 2 / (2 * m)) := by
      ring
    rw [div_self hħ', I_mul_I] at e1
    rw [div_self hħ'] at e2
    linear_combination (-exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ)) * e1 -
      exp (I * (k * x - k ^ 2 * t / (2 * m)) / ħ) * e2

/-! ## §3. Observables -/

/-- **§3.B, the rule `Δ(xψ) = xΔψ + 2∂ψ`** on the line: the first derivative of `xψ` is
`xψ' + ψ` and the second is `xψ'' + 2ψ'`. -/
theorem laplacian_x_mul {ψ ψ' : ℝ → ℂ} {ψ'' : ℂ} {x : ℝ} (hψ : ∀ y, HasDerivAt ψ (ψ' y) y)
    (hψ' : HasDerivAt ψ' ψ'' x) :
    (∀ y : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ) * ψ y) ((y : ℂ) * ψ' y + ψ y) y) ∧
      HasDerivAt (fun y : ℝ => (y : ℂ) * ψ' y + ψ y) ((x : ℂ) * ψ'' + 2 * ψ' x) x := by
  have hid : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := fun y => by
    simpa using (hasDerivAt_id y).ofReal_comp
  constructor
  · intro y
    convert (hid y).mul (hψ y) using 1
    ring
  · convert ((hid x).mul hψ').add (hψ x) using 1
    ring

/-- **§3.B, velocity is momentum over mass** (the algebraic step). In any complex algebra, if
`X P - P X = iħ` and `V` commutes with `X`, then for `H = P²/(2m) + V`:
`(i/ħ)[H, X] = P/m`. -/
theorem velocity_commutator {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (X P V : 𝔸) {ħ : ℝ} (hħ : ħ ≠ 0)
    (m : ℝ) (hc : X * P - P * X = (I * ħ) • (1 : 𝔸)) (hV : V * X = X * V) :
    (I / ħ) • (((1 / (2 * m) : ℂ) • (P * P) + V) * X - X * ((1 / (2 * m) : ℂ) • (P * P) + V)) =
      (1 / m : ℂ) • P := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have k1 : P * P * X - X * (P * P) = (-(2 * I * ħ)) • P := by
    have e : P * P * X - X * (P * P) = -(P * (X * P - P * X)) - (X * P - P * X) * P := by
      noncomm_ring
    rw [e, hc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    module
  have k2 : ((1 / (2 * m) : ℂ) • (P * P) + V) * X - X * ((1 / (2 * m) : ℂ) • (P * P) + V) =
      (1 / (2 * m) : ℂ) • (P * P * X - X * (P * P)) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hV, smul_sub]
    abel
  rw [k2, k1, smul_smul, smul_smul]
  congr 1
  have e : I / ħ * (1 / (2 * m)) * -(2 * I * ħ) = -(I * I) * (ħ / ħ) * (1 / (m : ℂ)) := by ring
  rw [e, I_mul_I, div_self hħ']
  ring

/-- **§3.C, the force is minus the gradient**: `[V, p]ψ = iħ V'ψ` for `p = -iħ d/dx`, a
differentiable real potential `V` and a differentiable `ψ`. -/
theorem potential_momentum_commutator {V : ℝ → ℝ} {ψ : ℝ → ℂ} {V' : ℝ} {ψ' : ℂ} {x : ℝ} (ħ : ℝ)
    (hV : HasDerivAt V V' x) (hψ : HasDerivAt ψ ψ' x) :
    (V x : ℂ) * (-(I * ħ) * ψ') - -(I * ħ) * deriv (fun y : ℝ => (V y : ℂ) * ψ y) x =
      I * ħ * V' * ψ x := by
  have h : HasDerivAt (fun y : ℝ => (V y : ℂ) * ψ y) (V' * ψ x + V x * ψ') x :=
    hV.ofReal_comp.mul hψ
  rw [h.deriv]
  ring

/-- **§3.C, the harmonic oscillator: Heisenberg's equations are Hamilton's.** In any complex
algebra with `X P - P X = iħ`, for `H = P²/(2m) + (mω²/2) X²`:
`(i/ħ)[H, X] = P/m` and `(i/ħ)[H, P] = -mω² X`. -/
theorem oscillator_commutators {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (X P : 𝔸) {ħ : ℝ} (hħ : ħ ≠ 0)
    (m ω : ℝ) (hc : X * P - P * X = (I * ħ) • (1 : 𝔸)) :
    (I / ħ) • (((1 / (2 * m) : ℂ) • (P * P) + (m * ω ^ 2 / 2 : ℂ) • (X * X)) * X -
          X * ((1 / (2 * m) : ℂ) • (P * P) + (m * ω ^ 2 / 2 : ℂ) • (X * X))) = (1 / m : ℂ) • P ∧
      (I / ħ) • (((1 / (2 * m) : ℂ) • (P * P) + (m * ω ^ 2 / 2 : ℂ) • (X * X)) * P -
          P * ((1 / (2 * m) : ℂ) • (P * P) + (m * ω ^ 2 / 2 : ℂ) • (X * X))) =
        (-(m * ω ^ 2) : ℂ) • X := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  constructor
  · refine velocity_commutator X P ((m * ω ^ 2 / 2 : ℂ) • (X * X)) hħ m hc ?_
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc]
  · have k1 : X * X * P - P * (X * X) = (2 * I * ħ) • X := by
      have e : X * X * P - P * (X * X) = X * (X * P - P * X) + (X * P - P * X) * X := by
        noncomm_ring
      rw [e, hc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
      module
    have k2 : ((1 / (2 * m) : ℂ) • (P * P) + (m * ω ^ 2 / 2 : ℂ) • (X * X)) * P -
        P * ((1 / (2 * m) : ℂ) • (P * P) + (m * ω ^ 2 / 2 : ℂ) • (X * X)) =
        (m * ω ^ 2 / 2 : ℂ) • (X * X * P - P * (X * X)) := by
      rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
        mul_assoc P P P, smul_sub]
      abel
    rw [k2, k1, smul_smul, smul_smul]
    congr 1
    have e : I / ħ * (m * ω ^ 2 / 2) * (2 * I * ħ) = (I * I) * (ħ / ħ) * ((m : ℂ) * ω ^ 2) := by
      ring
    rw [e, I_mul_I, div_self hħ']
    ring

/-- The three matrices of `𝔰𝔬(3)`: `Aⱼ x = eⱼ × x`. -/
def A₁ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, -1; 0, 1, 0]
/-- The second matrix of `𝔰𝔬(3)`. -/
def A₂ : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; -1, 0, 0]
/-- The third matrix of `𝔰𝔬(3)`. -/
def A₃ : Matrix (Fin 3) (Fin 3) ℝ := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

open Matrix in
/-- **§3.E, the Lie algebra of rotations.** `Aⱼ x = eⱼ × x`, and `[A₁, A₂] = A₃` cyclically. -/
theorem so3_relations :
    (∀ x : Fin 3 → ℝ, A₁ *ᵥ x = ![1, 0, 0] ⨯₃ x ∧ A₂ *ᵥ x = ![0, 1, 0] ⨯₃ x ∧
        A₃ *ᵥ x = ![0, 0, 1] ⨯₃ x) ∧
      A₁ * A₂ - A₂ * A₁ = A₃ ∧ A₂ * A₃ - A₃ * A₂ = A₁ ∧ A₃ * A₁ - A₁ * A₃ = A₂ := by
  refine ⟨fun x => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [A₁, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [A₂, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i; fin_cases i <;> simp [A₃, cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂, A₃]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂, A₃]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂, A₃]

open Matrix in
/-- **§3.E, the triple product behind the generator of rotations** (Mathlib's
`triple_product_permutation`): `g · (ω × x) = ω · (x × g)`. -/
theorem rotation_generator (g ω x : Fin 3 → ℝ) : g ⬝ᵥ ω ⨯₃ x = ω ⬝ᵥ x ⨯₃ g :=
  triple_product_permutation g ω x

section Derivations

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The operator `x ∂_y - y ∂_x` built from two coordinates and two derivations. -/
def ang (x y : R) (Dx Dy : Derivation ℂ R R) (f : R) : R := x * Dy f - y * Dx f

/-- **§3.E, the commutation relations of angular momentum.** Let `D₁`, `D₂`, `D₃` be commuting
derivations of a commutative algebra with `Dᵢ xⱼ = δᵢⱼ` (the partial derivatives), and
`ℓ₁ = x₂D₃ - x₃D₂`, `ℓ₂ = x₃D₁ - x₁D₃`, `ℓ₃ = x₁D₂ - x₂D₁`. Then `[ℓ₁, ℓ₂] = -ℓ₃`; with
`Lⱼ = -iħ ℓⱼ` this is `[L₁, L₂] = iħ L₃`. -/
theorem angular_momentum_commutator (D₁ D₂ D₃ : Derivation ℂ R R) (x₁ x₂ x₃ : R)
    (h12 : D₁ x₂ = 0) (h13 : D₁ x₃ = 0) (h21 : D₂ x₁ = 0) (h23 : D₂ x₃ = 0)
    (h31 : D₃ x₁ = 0) (h32 : D₃ x₂ = 0) (h33 : D₃ x₃ = 1)
    (c21 : ∀ f, D₂ (D₁ f) = D₁ (D₂ f)) (c31 : ∀ f, D₃ (D₁ f) = D₁ (D₃ f))
    (c32 : ∀ f, D₃ (D₂ f) = D₂ (D₃ f)) (ħ : ℝ) (f : R) :
    ang x₂ x₃ D₂ D₃ (ang x₃ x₁ D₃ D₁ f) - ang x₃ x₁ D₃ D₁ (ang x₂ x₃ D₂ D₃ f) =
        -ang x₁ x₂ D₁ D₂ f ∧
      (-(I * ħ)) • ang x₂ x₃ D₂ D₃ ((-(I * ħ)) • ang x₃ x₁ D₃ D₁ f) -
          (-(I * ħ)) • ang x₃ x₁ D₃ D₁ ((-(I * ħ)) • ang x₂ x₃ D₂ D₃ f) =
        (I * ħ) • ((-(I * ħ)) • ang x₁ x₂ D₁ D₂ f) := by
  have key : ang x₂ x₃ D₂ D₃ (ang x₃ x₁ D₃ D₁ f) - ang x₃ x₁ D₃ D₁ (ang x₂ x₃ D₂ D₃ f) =
      -ang x₁ x₂ D₁ D₂ f := by
    simp only [ang, map_sub, Derivation.leibniz, smul_eq_mul, h12, h13, h21, h23, h31,
      h32, h33, c21, c31, c32]
    ring
  refine ⟨key, ?_⟩
  have lin : ∀ (x y : R) (Dx Dy : Derivation ℂ R R) (c : ℂ) (g : R),
      ang x y Dx Dy (c • g) = c • ang x y Dx Dy g := by
    intro x y Dx Dy c g
    simp only [ang, Derivation.map_smul, mul_smul_comm, smul_sub]
  rw [lin, lin, ← smul_sub, ← smul_sub, key, smul_smul, smul_smul, smul_neg, ← neg_smul]
  congr 1
  ring

/-- **§4.B, the ordering problem in numbers**: with the same derivations,
`∑ⱼ xⱼ Dⱼ f - ∑ⱼ Dⱼ(xⱼ f) = -3f`; multiplied by `-iħ` this is `x·p - p·x = 3iħ`. -/
theorem xp_px_three (D₁ D₂ D₃ : Derivation ℂ R R) (x₁ x₂ x₃ : R)
    (h11 : D₁ x₁ = 1) (h22 : D₂ x₂ = 1) (h33 : D₃ x₃ = 1) (f : R) :
    (x₁ * D₁ f + x₂ * D₂ f + x₃ * D₃ f) - (D₁ (x₁ * f) + D₂ (x₂ * f) + D₃ (x₃ * f)) = -(3 * f) := by
  simp only [Derivation.leibniz, smul_eq_mul, h11, h22, h33]
  ring

/-- **§4.A and §4.H, the bracket of §4.1.** For two derivations `Dx`, `Dk` with `Dx x = 1`,
`Dk x = 0`, `Dx k = 0`, `Dk k = 1`, the bracket `{f, g} = Dk f · Dx g - Dx f · Dk g` has
`{k, x} = 1`, `{h, x} = Dk h` and `{h, k} = -Dx h` (Hamilton's equations), and `{h, x}` equals the
bracket of §4.7, `Dx f · Dk g - Dk f · Dx g`, taken in the opposite order. -/
theorem bracket_conventions (Dx Dk : Derivation ℂ R R) (x k h : R) (hxx : Dx x = 1)
    (hkx : Dk x = 0) (hxk : Dx k = 0) (hkk : Dk k = 1) :
    Dk k * Dx x - Dx k * Dk x = 1 ∧ Dk h * Dx x - Dx h * Dk x = Dk h ∧
      Dk h * Dx k - Dx h * Dk k = -Dx h ∧
      Dk h * Dx x - Dx h * Dk x = Dx x * Dk h - Dk x * Dx h := by
  rw [hxx, hkx, hxk, hkk]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end Derivations

/-- **§3.E, the hypotheses of `angular_momentum_commutator` hold for polynomials** in three
variables with their partial derivatives, so `[ℓ₁, ℓ₂] = -ℓ₃` there. -/
theorem angular_momentum_polynomials (f : MvPolynomial (Fin 3) ℂ) :
    ang (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.pderiv 1) (MvPolynomial.pderiv 2)
          (ang (MvPolynomial.X 2) (MvPolynomial.X 0) (MvPolynomial.pderiv 2)
            (MvPolynomial.pderiv 0) f) -
        ang (MvPolynomial.X 2) (MvPolynomial.X 0) (MvPolynomial.pderiv 2) (MvPolynomial.pderiv 0)
          (ang (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.pderiv 1)
            (MvPolynomial.pderiv 2) f) =
      -ang (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.pderiv 0)
        (MvPolynomial.pderiv 1) f :=
  (angular_momentum_commutator (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1)
    (MvPolynomial.pderiv 2) (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)
    (by simp [MvPolynomial.pderiv_X]) (by simp [MvPolynomial.pderiv_X])
    (by simp [MvPolynomial.pderiv_X]) (by simp [MvPolynomial.pderiv_X])
    (by simp [MvPolynomial.pderiv_X]) (by simp [MvPolynomial.pderiv_X]) (by simp)
    (fun f => MvPolynomial.pderiv_comm 1 0 f) (fun f => MvPolynomial.pderiv_comm 2 0 f)
    (fun f => MvPolynomial.pderiv_comm 2 1 f) 1 f).1

/-- **§3.F, the Laplacians turn into a divergence** (on the line):
`(f̄ g' - g f̄')' = f̄ g'' - g f̄''`. -/
theorem current_divergence {f f' g g' : ℝ → ℂ} {f'' g'' : ℂ} {x : ℝ}
    (hf : HasDerivAt f (f' x) x) (hg : HasDerivAt g (g' x) x) (hf' : HasDerivAt f' f'' x)
    (hg' : HasDerivAt g' g'' x) :
    HasDerivAt (fun x : ℝ => conj (f x) * g' x - g x * conj (f' x))
      (conj (f x) * g'' - g x * conj f'') x := by
  have cf : HasDerivAt (fun x : ℝ => conj (f x)) (conj (f' x)) x := hf.star
  have cf' : HasDerivAt (fun x : ℝ => conj (f' x)) (conj f'') x := hf'.star
  convert (cf.mul hg').sub (hg.mul cf') using 1
  ring

/-- **§3.F, conservation of probability in differential form** (the algebraic step). If
`iħ ∂ₜψ = -(ħ²/2m) ∂ₓ²ψ + Vψ` with a real `V`, then
`∂ₜ|ψ|² = ψ̄ ∂ₜψ + ψ ∂ₜψ̄ = (iħ/2m)(ψ̄ ∂ₓ²ψ - ψ ∂ₓ²ψ̄)`, which by `current_divergence` is minus the
derivative of `j = (ħ/m) Im(ψ̄ ∂ₓψ) = -(iħ/2m)(ψ̄ ∂ₓψ - ψ ∂ₓψ̄)`. -/
theorem continuity_equation {ħ : ℝ} (hħ : ħ ≠ 0) (m V : ℝ) (ψ ψₜ ψ'' : ℂ)
    (h : I * ħ * ψₜ = -((ħ : ℂ) ^ 2 / (2 * m)) * ψ'' + V * ψ) :
    conj ψ * ψₜ + ψ * conj ψₜ = I * ħ / (2 * m) * (conj ψ * ψ'' - ψ * conj ψ'') := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have hne : I * (ħ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero hħ'
  have h2 : -I * ħ * conj ψₜ = -((ħ : ℂ) ^ 2 / (2 * m)) * conj ψ'' + V * conj ψ := by
    have := congrArg conj h
    simp only [map_mul, map_add, map_neg, map_div₀, map_pow, Complex.conj_I, Complex.conj_ofReal,
      Complex.conj_ofNat] at this
    linear_combination this
  apply mul_left_cancel₀ hne
  linear_combination conj ψ * h - ψ * h2 -
    ((ħ : ℂ) ^ 2 / (2 * m) * (conj ψ * ψ'' - ψ * conj ψ'')) * I_sq

/-- **§3.F, the current in polar form and for a plane wave.** For `ψ = a e^{iS/ħ}`, with the
derivative of `polar_deriv`, `(ħ/m) Im(ψ̄ ψ') = a² S' / m`: density times the velocity `S'/m` of
§1.D. For the plane wave (`a = 1`, `S = kx`) the current is `k/m`. -/
theorem current_polar {ħ : ℝ} (hħ : ħ ≠ 0) (m a a' S S' : ℝ) :
    ħ / m * (conj ((a : ℂ) * exp (I * S / ħ)) * (((a' : ℂ) + I * a * S' / ħ) * exp (I * S / ħ))).im =
      a ^ 2 * S' / m := by
  have hE : conj (exp (I * S / ħ)) * exp (I * S / ħ) = 1 := by
    have h0 : conj (I * (S : ℂ) / ħ) + I * S / ħ = 0 := by
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [← Complex.exp_conj, ← Complex.exp_add, h0, Complex.exp_zero]
  have e : conj ((a : ℂ) * exp (I * S / ħ)) * (((a' : ℂ) + I * a * S' / ħ) * exp (I * S / ħ)) =
      ((a * a' : ℝ) : ℂ) + ((a ^ 2 * S' / ħ : ℝ) : ℂ) * I := by
    rw [map_mul, Complex.conj_ofReal]
    push_cast
    linear_combination ((a : ℂ) * (a' + I * a * S' / ħ)) * hE
  rw [e, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re]
  field_simp
  ring

/-- **§3.F, the worked example**: the plane wave `e^{ikx/ħ}` has the current `k/m`. -/
theorem plane_wave_current {ħ : ℝ} (hħ : ħ ≠ 0) (m k x : ℝ) :
    ħ / m * (conj (exp (I * (k * x : ℝ) / ħ)) * (I * k / ħ * exp (I * (k * x : ℝ) / ħ))).im =
      k / m := by
  have h := current_polar hħ m 1 0 (k * x) k
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_add, mul_one, one_pow] at h
  exact h

/-! ## §4. Quantization -/

open Polynomial in
/-- **§4.A, the canonical commutation relation on polynomials**, and `[V, p] = iħ V'` with it.
For `p = -iħ d/dx` on `ℂ[x]` and a polynomial `V`: `V · (p f) - p (V f) = iħ V' f`; with `V = x`
this is `[x, p] = iħ`. -/
theorem ccr_polynomial (ħ : ℂ) (V f : ℂ[X]) :
    V * (C (-(I * ħ)) * derivative f) - C (-(I * ħ)) * derivative (V * f) =
        C (I * ħ) * (derivative V * f) ∧
      X * (C (-(I * ħ)) * derivative f) - C (-(I * ħ)) * derivative (X * f) = C (I * ħ) * f := by
  constructor
  · rw [derivative_mul, C_neg]
    ring
  · rw [derivative_mul, derivative_X, C_neg]
    ring

/-- **§4.B, the symmetric ordering is symmetric and `x p` is not.** In a complex star algebra
with self-adjoint `X`, `P` and `X P - P X = c` for a number `c ≠ 0`: the adjoint of `X P` is
`P X = X P - c`, different from `X P`, while `(X P + P X)/2 = X P - c/2` is self-adjoint. -/
theorem symmetric_ordering {𝔸 : Type*} [Ring 𝔸] [StarRing 𝔸] [Algebra ℂ 𝔸] [StarModule ℂ 𝔸]
    [Nontrivial 𝔸] (X P : 𝔸) (hX : IsSelfAdjoint X) (hP : IsSelfAdjoint P) {c : ℂ} (hc : c ≠ 0)
    (h : X * P - P * X = c • (1 : 𝔸)) :
    star (X * P) = X * P - c • 1 ∧ ¬ IsSelfAdjoint (X * P) ∧
      IsSelfAdjoint ((1 / 2 : ℂ) • (X * P + P * X)) ∧
      (1 / 2 : ℂ) • (X * P + P * X) = X * P - (c / 2) • 1 := by
  have h1 : star (X * P) = X * P - c • 1 := by
    rw [star_mul, hX.star_eq, hP.star_eq, ← h]
    abel
  have hc1 : c • (1 : 𝔸) ≠ 0 := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (map_ne_zero_iff _ (algebraMap ℂ 𝔸).injective).mpr hc
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro hs
    rw [IsSelfAdjoint, h1] at hs
    exact hc1 (by simpa using hs)
  · rw [IsSelfAdjoint, star_smul, star_add, star_mul, star_mul, hX.star_eq, hP.star_eq]
    simp [add_comm]
  · have e : P * X = X * P - c • 1 := by
      rw [← h]
      abel
    rw [e]
    module

/-- **§4.C, the commutator of two exponents of plane waves** is a number, the symplectic pairing:
if `X P - P X = iħ`, then `[ξX - ηP, ξ'X - η'P] = -iħ (ξη' - ηξ')`. -/
theorem weyl_exponent_commutator {𝔸 : Type*} [Ring 𝔸] [Algebra ℂ 𝔸] (X P : 𝔸) (ħ ξ η ξ' η' : ℂ)
    (h : X * P - P * X = (I * ħ) • (1 : 𝔸)) :
    (ξ • X - η • P) * (ξ' • X - η' • P) - (ξ' • X - η' • P) * (ξ • X - η • P) =
      (-(I * ħ * (ξ * η' - η * ξ'))) • (1 : 𝔸) := by
  have e : P * X = X * P - (I * ħ) • 1 := by
    rw [← h]
    abel
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, e, smul_sub]
  module

/-- **§4.D, a gauge transformation shifts the momentum.** For `p = -iħ d/dx`, a differentiable
real `χ` and a differentiable `ψ`: `e^{ieχ/ħ} p (e^{-ieχ/ħ} ψ) = pψ - eχ'ψ`. -/
theorem gauge_momentum {χ : ℝ → ℝ} {ψ : ℝ → ℂ} {χ' : ℝ} {ψ' : ℂ} {x : ℝ} {ħ : ℝ} (hħ : ħ ≠ 0)
    (e : ℝ) (hχ : HasDerivAt χ χ' x) (hψ : HasDerivAt ψ ψ' x) :
    exp (I * e * χ x / ħ) * (-(I * ħ) * deriv (fun y : ℝ => exp (-(I * e * χ y / ħ)) * ψ y) x) =
      -(I * ħ) * ψ' - e * χ' * ψ x := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 : HasDerivAt (fun y : ℝ => -(I * e * (χ y : ℂ) / ħ)) (-(I * e * χ' / ħ)) x :=
    ((hχ.ofReal_comp.const_mul (I * e)).div_const _).neg
  have h2 : HasDerivAt (fun y : ℝ => exp (-(I * e * χ y / ħ)) * ψ y)
      (exp (-(I * e * χ x / ħ)) * -(I * e * χ' / ħ) * ψ x + exp (-(I * e * χ x / ħ)) * ψ') x :=
    h1.cexp.mul hψ
  rw [h2.deriv]
  have hE : exp (I * e * χ x / ħ) * exp (-(I * e * χ x / ħ)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have e1 : I * ħ * (I * e * χ' / ħ) = (I * I) * (ħ / ħ) * (e * χ') := by ring
  rw [div_self hħ', I_mul_I] at e1
  linear_combination (-(I * ħ) * ψ' - e * χ' * ψ x) * hE +
    (exp (I * e * χ x / ħ) * exp (-(I * e * χ x / ħ)) * ψ x) * e1

/-- **§4.D, gauge covariance.** The covariant momentum `p - eA` with the potential `A + χ'`,
applied to `e^{ieχ/ħ} ψ`, is `e^{ieχ/ħ}` times `(p - eA)ψ`. Applied twice, this is
`H(A + ∇χ) e^{ieχ/ħ} = e^{ieχ/ħ} H(A)` on the line. -/
theorem gauge_covariance {χ : ℝ → ℝ} {ψ : ℝ → ℂ} {χ' : ℝ} {ψ' : ℂ} {x : ℝ} {ħ : ℝ} (hħ : ħ ≠ 0)
    (e A : ℝ) (hχ : HasDerivAt χ χ' x) (hψ : HasDerivAt ψ ψ' x) :
    -(I * ħ) * deriv (fun y : ℝ => exp (I * e * χ y / ħ) * ψ y) x -
        e * (A + χ') * (exp (I * e * χ x / ħ) * ψ x) =
      exp (I * e * χ x / ħ) * (-(I * ħ) * ψ' - e * A * ψ x) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  have h1 : HasDerivAt (fun y : ℝ => I * e * (χ y : ℂ) / ħ) (I * e * χ' / ħ) x :=
    (hχ.ofReal_comp.const_mul (I * e)).div_const _
  have h2 : HasDerivAt (fun y : ℝ => exp (I * e * χ y / ħ) * ψ y)
      (exp (I * e * χ x / ħ) * (I * e * χ' / ħ) * ψ x + exp (I * e * χ x / ħ) * ψ') x :=
    h1.cexp.mul hψ
  rw [h2.deriv]
  have e1 : I * ħ * (I * e * χ' / ħ) = (I * I) * (ħ / ħ) * (e * χ') := by ring
  rw [div_self hħ', I_mul_I] at e1
  linear_combination (-(exp (I * e * χ x / ħ) * ψ x)) * e1

open Matrix Reflections in
/-- **§4.E, the Lie algebra of `SU(2)` and spin one half.** The matrices `Aⱼ = -(i/2)σⱼ` satisfy
`[A₁, A₂] = A₃` cyclically, as the matrices of `so3_relations` do; `Sⱼ = (ħ/2)σⱼ` satisfy
`[S₁, S₂] = iħ S₃` cyclically, and `S₁² + S₂² + S₃² = (3/4)ħ²`. -/
theorem spin_half (ħ : ℂ) :
    ((-(I / 2)) • σx * (-(I / 2)) • σy - (-(I / 2)) • σy * (-(I / 2)) • σx = (-(I / 2)) • σz ∧
      (-(I / 2)) • σy * (-(I / 2)) • σz - (-(I / 2)) • σz * (-(I / 2)) • σy = (-(I / 2)) • σx ∧
      (-(I / 2)) • σz * (-(I / 2)) • σx - (-(I / 2)) • σx * (-(I / 2)) • σz = (-(I / 2)) • σy) ∧
    ((ħ / 2) • σx * (ħ / 2) • σy - (ħ / 2) • σy * (ħ / 2) • σx = (I * ħ) • (ħ / 2) • σz ∧
      (ħ / 2) • σy * (ħ / 2) • σz - (ħ / 2) • σz * (ħ / 2) • σy = (I * ħ) • (ħ / 2) • σx ∧
      (ħ / 2) • σz * (ħ / 2) • σx - (ħ / 2) • σx * (ħ / 2) • σz = (I * ħ) • (ħ / 2) • σy) ∧
    (ħ / 2) • σx * (ħ / 2) • σx + (ħ / 2) • σy * (ħ / 2) • σy + (ħ / 2) • σz * (ħ / 2) • σz =
      (3 / 4 * ħ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [σx, σy, σz] <;>
        first | ring1 | (ring_nf; simp only [I_sq, h3]; ring1)

open Matrix Reflections in
/-- **§4.E, `det h_x = -|x|²`** for `h_x = x·σ`. -/
theorem det_hx (x : Fin 3 → ℝ) :
    (dotσ x).det = -((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 : ℝ) : ℂ) := by
  simp [dotσ, σx, σy, σz, Matrix.det_fin_two]
  linear_combination ((x 1 : ℂ) ^ 2) * I_sq

open Matrix Reflections in
/-- `h_x = x·σ` is Hermitian and traceless. -/
theorem hx_hermitian_traceless (x : Fin 3 → ℝ) : (dotσ x).IsHermitian ∧ (dotσ x).trace = 0 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dotσ, σx, σy, σz, Matrix.conjTranspose_apply]
  · simp [dotσ, σx, σy, σz, Matrix.trace_fin_two]

open Matrix Reflections in
/-- **§4.E, every traceless Hermitian `2 × 2` matrix is `h_x`** for a real vector `x`. -/
theorem hx_surjective (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) (ht : H.trace = 0) :
    ∃ x : Fin 3 → ℝ, H = dotσ x := by
  refine ⟨![(H 1 0).re, (H 1 0).im, (H 0 0).re], ?_⟩
  have h00 : conj (H 0 0) = H 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 0) 0
  have h01 : conj (H 1 0) = H 0 1 := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 0) 1
  have htr : H 0 0 + H 1 1 = 0 := by rwa [Matrix.trace_fin_two] at ht
  have r00 : ((H 0 0).re : ℂ) = H 0 0 := Complex.conj_eq_iff_re.mp h00
  have r10 : ((H 1 0).re : ℂ) + (H 1 0).im * I = H 1 0 := Complex.re_add_im _
  have r01 : ((H 1 0).re : ℂ) - (H 1 0).im * I = H 0 1 := by
    rw [← h01]
    apply Complex.ext <;> simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dotσ, σx, σy, σz]
  all_goals first
    | exact r00.symm
    | (rw [← r01]; ring1)
    | (rw [r00]; linear_combination htr)

open Matrix in
/-- **§4.E, conjugation by a unitary matrix keeps the determinant**, and keeps a matrix Hermitian
and traceless. -/
theorem conj_unitary {n : Type*} [Fintype n] [DecidableEq n] (U H : Matrix n n ℂ)
    (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) :
    (U * H * Uᴴ).det = H.det ∧ (H.IsHermitian → (U * H * Uᴴ).IsHermitian) ∧
      (U * H * Uᴴ).trace = H.trace := by
  refine ⟨?_, ?_, ?_⟩
  · have h : U.det * Uᴴ.det = 1 := by rw [← det_mul, hU, det_one]
    rw [det_mul, det_mul]
    linear_combination H.det * h
  · intro hH
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq,
      mul_assoc]
  · rw [trace_mul_cycle, hU', one_mul]

open Matrix Reflections in
/-- **§4.E, `SU(2)` acts on space by rotations.** For a unitary `u` and a real vector `x` there
is a real vector `y` with `u h_x u* = h_y`, and `|y| = |x|`: conjugation keeps the three properties
"Hermitian", "traceless" and the determinant `-|x|²`. -/
theorem su2_rotates (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1)
    (x : Fin 3 → ℝ) :
    ∃ y : Fin 3 → ℝ, U * dotσ x * Uᴴ = dotσ y ∧
      y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  obtain ⟨hd, hh, htr⟩ := conj_unitary U (dotσ x) hU hU'
  obtain ⟨hx1, hx2⟩ := hx_hermitian_traceless x
  obtain ⟨y, hy⟩ := hx_surjective _ (hh hx1) (by rw [htr, hx2])
  refine ⟨y, hy, ?_⟩
  rw [hy, det_hx, det_hx] at hd
  have := neg_injective hd
  exact_mod_cast this

section Particles

variable {X : Type*}

/-- The action of a permutation on a function of `n` positions: `(T_π Ψ)(x) = Ψ(π⁻¹x)`, where
`(π⁻¹x)ᵢ = x_{π(i)}`. -/
def permAct {n : ℕ} (π : Equiv.Perm (Fin n)) (Ψ : (Fin n → X) → ℂ) : (Fin n → X) → ℂ :=
  fun x => Ψ (x ∘ π)

/-- **§4.G, permutations act as a representation**: `T_{π₁π₂} = T_{π₁} T_{π₂}` and `T₁ = 1`. -/
theorem permAct_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (Ψ : (Fin n → X) → ℂ) :
    permAct (π₁ * π₂) Ψ = permAct π₁ (permAct π₂ Ψ) ∧ permAct 1 Ψ = Ψ :=
  ⟨rfl, rfl⟩

/-- **§4.G, the two one-dimensional representations with the values `±1`.** A homomorphism from
the symmetric group to `{1, -1}` is trivial or it is the sign (the second case is Mathlib's
`Equiv.Perm.eq_sign_of_surjective_hom`). -/
theorem trivial_or_sign {n : ℕ} (s : Equiv.Perm (Fin n) →* ℤˣ) : s = 1 ∨ s = Equiv.Perm.sign := by
  by_cases h : ∃ π, s π = -1
  · right
    obtain ⟨π, hπ⟩ := h
    apply Equiv.Perm.eq_sign_of_surjective_hom
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one s⟩
    · exact ⟨π, hπ⟩
  · left
    ext π
    rcases Int.units_eq_one_or (s π) with h1 | h1
    · simp [h1]
    · exact absurd ⟨π, h1⟩ h

/-- **§4.G, a transposition has the sign `-1`** (Mathlib's `Equiv.Perm.sign_swap`). -/
theorem sign_transposition {n : ℕ} {i j : Fin n} (h : i ≠ j) :
    Equiv.Perm.sign (Equiv.swap i j) = -1 :=
  Equiv.Perm.sign_swap h

/-- **§4.G, two particles.** Every function of two positions is the sum of a symmetric and an
antisymmetric one; an antisymmetric function vanishes where the two positions agree; and the
Slater determinant `φ(x)χ(y) - χ(x)φ(y)` is antisymmetric and vanishes identically when `φ = χ`
(Pauli's exclusion principle). -/
theorem two_particles (Ψ : X → X → ℂ) (φ χ : X → ℂ) (x y : X) :
    Ψ x y = (Ψ x y + Ψ y x) / 2 + (Ψ x y - Ψ y x) / 2 ∧
      ((∀ x y, Ψ y x = -Ψ x y) → Ψ x x = 0) ∧
      φ y * χ x - χ y * φ x = -(φ x * χ y - χ x * φ y) ∧ φ x * φ y - φ x * φ y = 0 := by
  refine ⟨by ring, fun h => ?_, by ring, by ring⟩
  have h1 := h x x
  have h2 : (2 : ℂ) * Ψ x x = 0 := by linear_combination h1
  simpa using h2

end Particles

/-- **§4.H, the Hamiltonian of a charged particle.** For
`L = m v²/2 - eΦ + (e/c) v A` the momentum is `k = m v + (e/c) A`, and `k v - L` at that velocity
is `(k - (e/c) A)² / (2m) + eΦ`. -/
theorem legendre_charged {m : ℝ} (hm : m ≠ 0) (e c A Φ k : ℝ) :
    m * ((k - e / c * A) / m) + e / c * A = k ∧
      k * ((k - e / c * A) / m) -
          (m * ((k - e / c * A) / m) ^ 2 / 2 - e * Φ + e / c * ((k - e / c * A) / m) * A) =
        (k - e / c * A) ^ 2 / (2 * m) + e * Φ := by
  constructor <;> field_simp <;> ring

/-! ## §5. The uncertainty principle and the stability of atoms -/

/-- **§5.B, the mean of a commutator**: for symmetric `A`, `B`,
`⟨ψ, i[A, B]ψ⟩ = -2 Im⟨Aψ, Bψ⟩`. -/
theorem commutator_expectation (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (ψ : E) : ⟪ψ, I • (A (B ψ) - B (A ψ))⟫ = ((-2 * (⟪A ψ, B ψ⟫).im : ℝ) : ℂ) := by
  have e1 : ⟪ψ, A (B ψ)⟫ = ⟪A ψ, B ψ⟫ := (hA ψ (B ψ)).symm
  have e2 : ⟪ψ, B (A ψ)⟫ = conj ⟪A ψ, B ψ⟫ := by
    rw [← hB ψ (A ψ), inner_conj_symm]
  rw [inner_smul_right, inner_sub_right, e1, e2]
  generalize ⟪A ψ, B ψ⟫ = w
  apply Complex.ext <;> simp
  ring

/-- **§5.B, Heisenberg's uncertainty principle (Theorem 5.1), from the commutation relation.**
Let `P`, `X` be symmetric operators on a complex inner product space (bounded or not) and `ψ` a
vector with `(i/ħ)[P, X]ψ = ψ`, written `P X ψ - X P ψ = -iħ ψ`. Then for all real `q`, `y`:
`(|ħ|/2) ‖ψ‖² ≤ ‖(P - q)ψ‖ ‖(X - y)ψ‖`. With `‖ψ‖ = 1` and `q`, `y` the means, this is
`Δp Δx ≥ ħ/2`. -/
theorem heisenberg (P X : E →ₗ[ℂ] E) (hP : P.IsSymmetric) (hX : X.IsSymmetric) (ħ : ℝ) (ψ : E)
    (hc : P (X ψ) - X (P ψ) = (-(I * ħ)) • ψ) (q y : ℝ) :
    |ħ| / 2 * ‖ψ‖ ^ 2 ≤ ‖P ψ - (q : ℂ) • ψ‖ * ‖X ψ - (y : ℂ) • ψ‖ := by
  have key : ⟪ψ, P (X ψ) - X (P ψ)⟫ =
      ⟪P ψ - (q : ℂ) • ψ, X ψ - (y : ℂ) • ψ⟫ - ⟪X ψ - (y : ℂ) • ψ, P ψ - (q : ℂ) • ψ⟫ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_ofReal,
      ← hP ψ (X ψ), ← hX ψ (P ψ), hP ψ ψ, hX ψ ψ]
    ring
  have h1 : ‖⟪ψ, P (X ψ) - X (P ψ)⟫‖ = |ħ| * ‖ψ‖ ^ 2 := by
    rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, norm_neg, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    simp
  have h2 : ‖⟪ψ, P (X ψ) - X (P ψ)⟫‖ ≤ 2 * (‖P ψ - (q : ℂ) • ψ‖ * ‖X ψ - (y : ℂ) • ψ‖) := by
    rw [key]
    calc _ ≤ ‖⟪P ψ - (q : ℂ) • ψ, X ψ - (y : ℂ) • ψ⟫‖ + ‖⟪X ψ - (y : ℂ) • ψ, P ψ - (q : ℂ) • ψ⟫‖ :=
          norm_sub_le _ _
      _ ≤ ‖P ψ - (q : ℂ) • ψ‖ * ‖X ψ - (y : ℂ) • ψ‖ + ‖X ψ - (y : ℂ) • ψ‖ * ‖P ψ - (q : ℂ) • ψ‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = _ := by ring
  rw [h1] at h2
  linarith

/-- **§5.B, the minimizer.** The Gaussian `ψ = e^{-μx²/(2ħ)}` has `ψ' = -(μx/ħ)ψ`, so
`pψ = -iħψ' = iμxψ`: the equation of equality in the Cauchy–Schwarz step. In particular
`|pψ|² = μ² x² |ψ|²` at every point, so the mean of `p²` is `μ²` times the mean of `x²`. -/
theorem gaussian_minimizer {ħ : ℝ} (hħ : ħ ≠ 0) (μ x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.exp (-(μ * x ^ 2) / (2 * ħ)))
        (-(μ * x / ħ) * Real.exp (-(μ * x ^ 2) / (2 * ħ))) x ∧
      -(I * ħ) * ((-(μ * x / ħ) * Real.exp (-(μ * x ^ 2) / (2 * ħ)) : ℝ) : ℂ) =
        I * μ * x * (Real.exp (-(μ * x ^ 2) / (2 * ħ)) : ℝ) := by
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  constructor
  · have h1 : HasDerivAt (fun x : ℝ => -(μ * x ^ 2) / (2 * ħ)) (-(μ * x / ħ)) x := by
      convert (((hasDerivAt_pow 2 x).const_mul μ).neg).div_const (2 * ħ) using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    convert h1.exp using 1
    ring
  · push_cast
    field_simp

/-- **§5.B, the density of a coherent state.** `|ψ|² = (μ/(πħ))^{1/2} e^{-μ(x-y)²/ħ}` is the
normal density with the mean `y` and the variance `ħ/(2μ)`. -/
theorem coherent_density {ħ μ : ℝ} (hħ : 0 < ħ) (hμ : 0 < μ) (y x : ℝ) :
    ProbabilityTheory.gaussianPDFReal y (Real.toNNReal (ħ / (2 * μ))) x =
      √(μ / (Real.pi * ħ)) * Real.exp (-(μ * (x - y) ^ 2) / ħ) := by
  have hv : (0 : ℝ) ≤ ħ / (2 * μ) := by positivity
  simp only [ProbabilityTheory.gaussianPDFReal, Real.coe_toNNReal _ hv]
  congr 1
  · rw [← Real.sqrt_inv]
    congr 1
    field_simp
  · congr 1
    field_simp

/-- **§5.B, a coherent state has the least uncertainty.** The normal density of
`coherent_density` has the variance `ħ/(2μ)` (Mathlib's `variance_id_gaussianReal`); by
`gaussian_minimizer` the mean of `(p - q)²` is `μ²` times that, `ħμ/2`; the product of the two is
exactly `ħ²/4`. -/
theorem coherent_uncertainty {ħ μ : ℝ} (hħ : 0 < ħ) (hμ : 0 < μ) (y : ℝ) :
    ProbabilityTheory.variance id
        (ProbabilityTheory.gaussianReal y (Real.toNNReal (ħ / (2 * μ)))) = ħ / (2 * μ) ∧
      μ ^ 2 * (ħ / (2 * μ)) = ħ * μ / 2 ∧ ħ / (2 * μ) * (ħ * μ / 2) = ħ ^ 2 / 4 := by
  have hv : (0 : ℝ) ≤ ħ / (2 * μ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [ProbabilityTheory.variance_id_gaussianReal, Real.coe_toNNReal _ hv]
  · field_simp
  · field_simp
    ring

/-- **§5.C, Hardy's inequality: the identity under the integral** for a radial function `u(r)` in
space. `r² u'² - u²/4 = (r u' + u/2)² - (r u²)'/2`, where `(r u²)' = u² + 2 r u u'`. -/
theorem hardy_pointwise {u : ℝ → ℝ} {u' r : ℝ} (hu : HasDerivAt u u' r) :
    HasDerivAt (fun r : ℝ => r * u r ^ 2) (u r ^ 2 + 2 * r * u r * u') r ∧
      r ^ 2 * u' ^ 2 - u r ^ 2 / 4 = (r * u' + u r / 2) ^ 2 - (u r ^ 2 + 2 * r * u r * u') / 2 := by
  constructor
  · convert (hasDerivAt_id' r).mul (hu.pow 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    ring
  · ring

/-- **§5.C, Hardy's inequality for radial functions on a shell.** For a continuously
differentiable `u` on `a ≤ r ≤ b`:
`(1/4) ∫ u² dr ≤ ∫ r² u'² dr + (b u(b)² - a u(a)²)/2`. Multiplied by `4π` the two integrals are
`∫ |ψ|²/|x|²` and `∫ |∇ψ|²` of the radial function `ψ(x) = u(|x|)` over the shell, so for `u`
vanishing at `b` (and any `a ≥ 0`) this is Theorem 5.3 with its constant `1/4`. -/
theorem hardy_shell {u u' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hu : ∀ r, HasDerivAt u (u' r) r)
    (hc : Continuous u') :
    1 / 4 * ∫ r in a..b, u r ^ 2 ≤
      (∫ r in a..b, r ^ 2 * u' r ^ 2) + (b * u b ^ 2 - a * u a ^ 2) / 2 := by
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun r => (hu r).continuousAt
  have hD : ∫ r in a..b, (u r ^ 2 + 2 * r * u r * u' r) = b * u b ^ 2 - a * u a ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => (hardy_pointwise (hu r)).1)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hsq : 0 ≤ ∫ r in a..b, (r * u' r + u r / 2) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun r _ => sq_nonneg _
  have e : ∫ r in a..b, (r * u' r + u r / 2) ^ 2 =
      (∫ r in a..b, r ^ 2 * u' r ^ 2) - 1 / 4 * (∫ r in a..b, u r ^ 2) +
        1 / 2 * ∫ r in a..b, (u r ^ 2 + 2 * r * u r * u' r) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub, ← intervalIntegral.integral_add]
    · congr 1
      funext r
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [e, hD] at hsq
  linarith

/-- **§5.C, Hardy's inequality on one function.** For `ψ = e^{-|x|}` the radial integrals are
`∫₀^∞ r² e^{-2r} dr = 1/4` (the gradient) and `∫₀^∞ e^{-2r} dr = 1/2` (the term `|ψ|²/|x|²`), and
`1/4 ≥ (1/4) · (1/2)`. -/
theorem hardy_exponential :
    ∫ r in Set.Ioi (0 : ℝ), r ^ ((3 : ℝ) - 1) * Real.exp (-(2 * r)) = 1 / 4 ∧
      ∫ r in Set.Ioi (0 : ℝ), r ^ ((1 : ℝ) - 1) * Real.exp (-(2 * r)) = 1 / 2 ∧
      (1 / 4 : ℝ) * (1 / 2) ≤ 1 / 4 := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by norm_num)]
    have : Real.Gamma 3 = 2 := by simp
    rw [this]
    norm_num
  · rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by norm_num), Real.Gamma_one]
    norm_num

/-- **§5.C, the last step of the commutator method.** From
`c N² ≤ 2 √K N` with `c ≥ 0` (here `c = ħ(d - 2)`, `N = ‖|x|⁻¹ψ‖`, `K = ⟨ψ, |p|²ψ⟩`) follows
`(c²/4) N² ≤ K`. -/
theorem hardy_square_step {c N K : ℝ} (hc : 0 ≤ c) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (h : c * N ^ 2 ≤ 2 * √K * N) : c ^ 2 / 4 * N ^ 2 ≤ K := by
  rcases hN.eq_or_lt with h0 | hpos
  · rw [← h0]
    simpa using hK
  · have h1 : c * N ≤ 2 * √K := by
      have : c * N * N ≤ 2 * √K * N := by nlinarith
      exact le_of_mul_le_mul_right this hpos
    have h2 : (c * N) ^ 2 ≤ (2 * √K) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hK] at h2
    nlinarith

/-- **§5.C, the scaling of the three terms** (on the line, where the normalizing power is
`λ^{1/2}`; in space it is `λ^{3/2}`). For `ψ_λ(x) = λ^{1/2} ψ(λx)` with `λ > 0`: the norm is
unchanged, the kinetic energy `∫ ψ_λ'²` is multiplied by `λ²`, and the Coulomb-type energy
`∫ ψ_λ²/|x|` by `λ`. -/
theorem scaling (ψ ψ' : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ∫ x, (√lam * ψ (lam * x)) ^ 2 = ∫ x, ψ x ^ 2 ∧
      ∫ x, (√lam * (lam * ψ' (lam * x))) ^ 2 = lam ^ 2 * ∫ x, ψ' x ^ 2 ∧
      ∫ x, (√lam * ψ (lam * x)) ^ 2 / |x| = lam * ∫ x, ψ x ^ 2 / |x| := by
  have hs : √lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have habs : |lam⁻¹| = lam⁻¹ := abs_of_pos (inv_pos.mpr hlam)
  refine ⟨?_, ?_, ?_⟩
  · have h := Measure.integral_comp_mul_left (fun x : ℝ => ψ x ^ 2) lam
    simp only [mul_pow, hs, integral_const_mul]
    rw [h, habs, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
  · have h := Measure.integral_comp_mul_left (fun x : ℝ => ψ' x ^ 2) lam
    simp only [mul_pow, hs, integral_const_mul]
    rw [h, habs, smul_eq_mul]
    field_simp
  · have h := Measure.integral_comp_mul_left (fun x : ℝ => ψ x ^ 2 / |x|) lam
    simp only [abs_mul, abs_of_pos hlam] at h
    have e : (fun x : ℝ => (√lam * ψ (lam * x)) ^ 2 / |x|) =
        fun x : ℝ => lam ^ 2 * (ψ (lam * x) ^ 2 / (lam * |x|)) := by
      funext x
      rw [mul_pow, hs]
      field_simp
    rw [e, integral_const_mul, h, habs, smul_eq_mul]
    field_simp

/-- **§5.C and §5.D, the minimum over the scale.** For `a > 0` the least value of `a λ² - b λ`
is `-b²/(4a)`, taken at `λ = b/(2a)`: kinetic energy `a λ²` against Coulomb energy `-b λ`. -/
theorem scaling_min {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsLeast (Set.range fun lam : ℝ => a * lam ^ 2 - b * lam) (-(b ^ 2 / (4 * a))) := by
  constructor
  · refine ⟨b / (2 * a), ?_⟩
    simp only
    field_simp
    ring
  · rintro _ ⟨lam, rfl⟩
    simp only
    rw [neg_le, neg_sub, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * a * lam - b)]

/-- **§5.C, an inverse-square potential beyond Hardy's constant has no ground state.** If one
state has the negative energy `e = T - c W`, its squeezed copies have the energies `λ² e`, which
go below every bound. -/
theorem inverse_square_collapse {e : ℝ} (he : e < 0) (M : ℝ) : ∃ lam : ℝ, 0 < lam ∧ lam ^ 2 * e < M := by
  have h1 : 0 < -e := by linarith
  have h2 : 0 ≤ |M| / (-e) := by positivity
  refine ⟨1 + |M| / (-e), by linarith, ?_⟩
  have h3 : |M| / (-e) * (-e) = |M| := div_mul_cancel₀ _ h1.ne'
  have h4 : -|M| ≤ M := neg_abs_le M
  nlinarith [mul_nonneg (sq_nonneg (|M| / (-e))) h1.le, abs_nonneg M]

/-- **§5.D, the stability of hydrogen: the minimum over the radius.** For `r > 0`,
`ħ²/(8mr²) - e²Z/r ≥ -2me⁴Z²/ħ²`, with equality at `1/r = 4me²Z/ħ²`. -/
theorem hydrogen_min {ħ m e Z : ℝ} (hħ : 0 < ħ) (hm : 0 < m) (he : 0 < e) (hZ : 0 < Z) :
    IsLeast ((fun r : ℝ => ħ ^ 2 / (8 * m * r ^ 2) - e ^ 2 * Z / r) '' Set.Ioi 0)
      (-(2 * m * e ^ 4 * Z ^ 2 / ħ ^ 2)) := by
  constructor
  · refine ⟨ħ ^ 2 / (4 * m * e ^ 2 * Z), by simp only [Set.mem_Ioi]; positivity, ?_⟩
    simp only
    field_simp
    ring
  · rintro _ ⟨r, hr, rfl⟩
    have hr' : (0 : ℝ) < r := hr
    simp only
    rw [neg_le, ← sub_nonneg]
    have key : ħ ^ 2 / (8 * m * r ^ 2) - e ^ 2 * Z / r - -(2 * m * e ^ 4 * Z ^ 2 / ħ ^ 2) =
        (ħ ^ 2 - 4 * m * e ^ 2 * Z * r) ^ 2 / (8 * m * r ^ 2 * ħ ^ 2) := by
      field_simp
      ring
    have : 0 ≤ ħ ^ 2 / (8 * m * r ^ 2) - e ^ 2 * Z / r - -(2 * m * e ^ 4 * Z ^ 2 / ħ ^ 2) := by
      rw [key]
      positivity
    linarith

/-- **§5.D, the worked example.** The bound `-2me⁴Z²/ħ²` is four times the exact ground-state
energy `-me⁴Z²/(2ħ²)`, and the minimizing radius `ħ²/(4me²Z)` is a quarter of the Bohr radius
`ħ²/(me²)` divided by `Z`. -/
theorem hydrogen_factor_four {ħ m e Z : ℝ} (hħ : ħ ≠ 0) (hm : m ≠ 0) (he : e ≠ 0) (hZ : Z ≠ 0) :
    -(2 * m * e ^ 4 * Z ^ 2 / ħ ^ 2) = 4 * -(m * e ^ 4 * Z ^ 2 / (2 * ħ ^ 2)) ∧
      ħ ^ 2 / (4 * m * e ^ 2 * Z) = 1 / 4 * (ħ ^ 2 / (m * e ^ 2)) / Z := by
  constructor <;> field_simp
  ring

/-- **§5.E, dropping a positive term lowers an operator.** If `⟨ψ, Aψ⟩ ≥ c ‖ψ‖²` and
`⟨ψ, Bψ⟩ ≥ 0` (real parts), then `⟨ψ, (A + B)ψ⟩ ≥ c ‖ψ‖²`. -/
theorem drop_repulsion (A B : E →ₗ[ℂ] E) (c : ℝ) (ψ : E) (hA : c * ‖ψ‖ ^ 2 ≤ (⟪ψ, A ψ⟫).re)
    (hB : 0 ≤ (⟪ψ, B ψ⟫).re) : c * ‖ψ‖ ^ 2 ≤ (⟪ψ, (A + B) ψ⟫).re := by
  rw [LinearMap.add_apply, inner_add_right, Complex.add_re]
  linarith

/-- **§5.E, the bound for an atom.** A sum of `N` energies, each at least `-2m(e²Z)²/ħ²`, is at
least `-N · 2m(e²Z)²/ħ²`; for the neutral atom `Z = N` the bound is `-(2me⁴/ħ²) N³`. -/
theorem atom_bound (N : ℕ) (ħ m e Z : ℝ) (E : Fin N → ℝ)
    (h : ∀ j, -(2 * m * (e ^ 2 * Z) ^ 2 / ħ ^ 2) ≤ E j) :
    -(N * (2 * m * (e ^ 2 * Z) ^ 2 / ħ ^ 2)) ≤ ∑ j, E j ∧
      -((N : ℝ) * (2 * m * (e ^ 2 * N) ^ 2 / ħ ^ 2)) = -(2 * m * e ^ 4 / ħ ^ 2) * (N : ℝ) ^ 3 := by
  constructor
  · have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h j
    simpa using this
  · ring

/-- **§1.C, the constant.** The book's `6.6255 · 10⁻²⁷` is Planck's `h`; divided by `2π` it gives
`ħ` between `1.0544 · 10⁻²⁷` and `1.0545 · 10⁻²⁷` (the powers of ten are left out). -/
theorem hbar_value : (1.0544 : ℝ) < 6.6255 / (2 * Real.pi) ∧ 6.6255 / (2 * Real.pi) < (1.0545 : ℝ) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith

end QMFoundations
