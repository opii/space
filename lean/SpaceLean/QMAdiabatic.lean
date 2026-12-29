import Mathlib
import SpaceLean.QMPerturbation
import SpaceLean.HyperbolicQuantum
import SpaceLean.Bundles
import SpaceLean.Reflections

/-!
# Born–Oppenheimer, adiabatic transport and geometric phases (lesson `qm_born_oppenheimer_berry`)

The lesson is a guide to book chapter 12 of Gustafson & Sigal. Lean follows it wherever the
statement is one of finite matrices, of a ring with a derivative, of explicit functions or of
numbers.

* **Born–Oppenheimer as a Schur complement** (§2, §3). The small parameter in numbers
  (`kappa_range`, `kappa_eq_eps_pow`); the two by two example (`fs_example`, `fs_example_root`,
  `fs_example_eigen`, `fs_example_second_order`); the exact reduction `λ ∈ σ(H) ⟺ λ ∈ σ(H_nucl(λ))`
  for block matrices (`nuclear_isospectral`, from `QMPerturbation.feshbach_isospectral`); the
  partial expectation (`partial_expectation`); the coupling `P H P̄ = [P, T] P̄`
  (`coupling_commutator`).
* **The gauge field** (§4, §5). `Re ⟨ψ, ψ'⟩ = 0` (`connection_real`, `real_state_no_connection`),
  the covariant derivative (`covariant_derivative`), the gauge transformation `A ↦ A + χ'`
  (`gauge_shift`, `bo_state_gauge`), its matrix form (`connection_hermitian`, `yang_mills_gauge`),
  the Legendre transformation and the Lorentz force (`legendre_magnetic`, `lorentz_curl`,
  `lorentz_force`).
* **Adiabatic transport** (§6). Kato's generator (`kato_generator_commutator`,
  `kato_generator_selfadjoint`, `kato_offdiagonal`), the exact intertwining property
  (`kato_intertwining`), integration by parts of an oscillating integral (`oscillatory_by_parts`,
  `oscillatory_bound`), the avoided crossing (`avoided_crossing`).
* **Geometric phases** (§7). Parallel transport (`parallel_transport_phase`,
  `phase_gauge_invariant`); spin one half: eigenvectors, connection, curvature, the phase of a
  latitude, the Chern number (`spin_up_eigen`, `spin_down_eigen`, `spin_projection`,
  `berry_connection`, `berry_curvature`, `berry_phase_latitude`, `berry_stokes_cap`, `chern_spin`,
  `chern_tangent`, `equator_phase`, `berry_two_gauges`); the discrete phase of three states
  (`bargmann_gauge`, `pancharatnam_octant`); conical intersections (`symmetric_gap`,
  `crossing_codim_two`, `crossing_codim_three`, `cone_hamiltonian_sq`, `cone_eigenvalues`,
  `cone_polar`, `cone_connection_zero`, `cone_kato_generator`, `cone_intertwining`,
  `cone_kato_lap`); Wilson loops (`wilson_triangle`, `wilson_trace`).
* **The quantum geometric tensor** (§8): `qgt_projection`, `qgt_hermitian`,
  `geometric_potential_norm`, `projection_commutator_derivative`, `qgt_spin`,
  `qgt_spin_curvature`.

Not here: Theorem 12.1 (the error `O(κ²)` for Schrödinger operators), the adiabatic theorem
12.10 and 12.11 with its error `O(ε^k)`, Chern–Weil theory (the integrality of the flux of a
general line bundle). Mathlib has no unbounded self-adjoint operators with their spectral
projections; it has a covariant derivative on a vector bundle (`CovariantDerivative`), but neither
its curvature nor parallel transport and holonomy.
-/

namespace QMAdiabatic

open Matrix Real

/-! ## §2.D: the small parameter -/

/-- §2.D. The parameter of 1927 is the fourth root: `ε = κ^{1/4}` means `ε⁴ = κ`. -/
theorem kappa_eq_eps_pow (κ : ℝ) (h : 0 ≤ κ) : (κ ^ (1 / 4 : ℝ)) ^ 4 = κ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]
  norm_num

/-- §2.D. In numbers: for hydrogen `κ = 1/1836` gives `0.1527 < ε < 0.1528`, and for a heavy
nucleus `κ = 1/367000` gives `0.0406 < ε < 0.0407`. -/
theorem kappa_range :
    (0.1527 : ℝ) ^ 4 < 1 / 1836 ∧ (1 : ℝ) / 1836 < 0.1528 ^ 4 ∧
    (0.0406 : ℝ) ^ 4 < 1 / 367000 ∧ (1 : ℝ) / 367000 < 0.0407 ^ 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## §3: the Feshbach–Schur map and the Born–Oppenheimer reduction -/

/-- §3.A, the worked example: for the matrix with rows `(0, 1)`, `(1, 10)` and `λ ≠ 10`,
`det (H - λ) = (10 - λ) F_P(H - λ)` with `F_P(H - λ) = -λ - 1/(10 - λ)`
(`QMPerturbation.schur_two`). -/
theorem fs_example (lam : ℝ) (h : lam ≠ 10) :
    (!![(0:ℝ), 1; 1, 10] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
      = (10 - lam) * (-lam - 1 / (10 - lam)) := by
  rw [QMPerturbation.schur_two 0 1 10 lam h]
  ring

/-- §3.A. The exact root: `λ = 5 - √26` solves `-λ - 1/(10 - λ) = 0`, and
`-0.09902 < 5 - √26 < -0.09901`. -/
theorem fs_example_root :
    -(5 - √26) - 1 / (10 - (5 - √26)) = 0 ∧ -0.09902 < 5 - √26 ∧ 5 - √26 < -0.09901 := by
  have h : √26 * √26 = 26 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √26 := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (10 - (5 - √26)) ≠ 0 := by nlinarith
    field_simp
    nlinarith
  · nlinarith
  · nlinarith

/-- §3.A. It is an eigenvalue of the matrix, with the eigenvector `(1, -1/(10 - λ))` rebuilt by
the method (`QMPerturbation.eigenvector_two`). -/
theorem fs_example_eigen :
    !![(0:ℝ), 1; 1, 10] *ᵥ ![1, -(1 / (10 - (5 - √26)))]
      = (5 - √26) • ![1, -(1 / (10 - (5 - √26)))] := by
  have h : √26 * √26 = 26 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √26 := Real.sqrt_nonneg _
  refine QMPerturbation.eigenvector_two 0 1 10 (5 - √26) (by nlinarith) ?_
  linear_combination fs_example_root.1

/-- §3.A. With `λ = 0` in the denominator the equation becomes `-λ - 1/10 = 0`, whose root is
`-0.1`; it differs from the exact eigenvalue by less than `0.001`. -/
theorem fs_example_second_order :
    (∀ lam : ℝ, -lam - 1 / (10 - 0) = 0 ↔ lam = -0.1) ∧ |5 - √26 - (-0.1)| < 0.001 := by
  have h : √26 * √26 = 26 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √26 := Real.sqrt_nonneg _
  refine ⟨fun lam => ⟨fun h1 => by norm_num at h1 ⊢; linarith, fun h1 => by rw [h1]; norm_num⟩, ?_⟩
  rw [abs_lt]
  constructor <;> nlinarith

section Block

variable {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]

/-- §3.F, for block matrices: with `H_nucl(λ) = F_P(H - λ) + λ = A - B (D - λ)⁻¹ C`, and
`D - λ` invertible, `λ` is an eigenvalue of `H` exactly when `λ` is an eigenvalue of
`H_nucl(λ)` (from `QMPerturbation.feshbach_isospectral`). -/
theorem nuclear_isospectral (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (lam : K) (hD : IsUnit (D - lam • 1).det) :
    (∃ ψ ≠ 0, fromBlocks A B C D *ᵥ ψ = lam • ψ) ↔
      ∃ φ ≠ 0, (A - B * (D - lam • 1)⁻¹ * C) *ᵥ φ = lam • φ := by
  rw [QMPerturbation.feshbach_isospectral A B C D lam hD, ← exists_mulVec_eq_zero_iff]
  have h1 : ∀ φ : m → K, QMPerturbation.fs (A - lam • 1) B C (D - lam • 1) *ᵥ φ = 0 ↔
      (A - B * (D - lam • 1)⁻¹ * C) *ᵥ φ = lam • φ := by
    intro φ
    have e : QMPerturbation.fs (A - lam • 1) B C (D - lam • 1)
        = (A - B * (D - lam • 1)⁻¹ * C) - lam • 1 := by
      simp only [QMPerturbation.fs]
      abel
    rw [e, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  simp_rw [h1]

end Block

open Kronecker in
/-- §3.B, projecting out (§12.7 of the book) for matrices: with `P = |φ⟩⟨φ| ⊗ 1`,
`P A P = |φ⟩⟨φ| ⊗ A₂`, where `A₂ = ⟨φ, A φ⟩` is the partial expectation, a matrix on the second
factor. -/
theorem partial_expectation {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (φ : m → ℂ) (A : Matrix (m × n) (m × n) ℂ) :
    (vecMulVec φ (star φ) ⊗ₖ (1 : Matrix n n ℂ)) * A * (vecMulVec φ (star φ) ⊗ₖ (1 : Matrix n n ℂ))
      = vecMulVec φ (star φ) ⊗ₖ
          (Matrix.of fun j j' => ∑ a, ∑ c, star (φ a) * A (a, j) (c, j') * φ c) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, vecMulVec_apply,
    Matrix.one_apply, Matrix.of_apply, Pi.star_apply, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- §3.C. If `P` commutes with the electronic Hamiltonian, the coupling of the two blocks comes
from the kinetic energy of the nuclei alone, and it is a commutator:
`P (H_el + T) P̄ = P T P̄ = [P, T] P̄`. -/
theorem coupling_commutator {R : Type*} [Ring R] (P Hel T : R) (hP : P * P = P)
    (hc : P * Hel = Hel * P) :
    P * (Hel + T) * (1 - P) = P * T * (1 - P) ∧ P * T * (1 - P) = (P * T - T * P) * (1 - P) := by
  have h1 : P * Hel * (1 - P) = 0 := by
    rw [hc, mul_assoc, mul_sub, mul_one, hP, sub_self, mul_zero]
  have h2 : T * P * (1 - P) = 0 := by
    rw [mul_assoc, mul_sub, mul_one, hP, sub_self, mul_zero]
  constructor
  · rw [mul_add, add_mul, h1, zero_add]
  · rw [sub_mul, h2, sub_zero]

/-! ## §4: the gauge field of the electrons -/

section Gauge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- §4.A. Differentiating `⟨ψ, ψ⟩ = 1` gives `Re ⟨ψ, ψ'⟩ = 0`: the potential `A = i ⟨ψ, ψ'⟩` is
real. -/
theorem connection_real (ψ : ℝ → E) (ψ' : E) (t : ℝ) (hn : ∀ s, ‖ψ s‖ = 1)
    (hd : HasDerivAt ψ ψ' t) :
    (inner ℂ (ψ t) ψ').re = 0 ∧ (Complex.I * inner ℂ (ψ t) ψ').im = 0 := by
  have h := hd.inner ℂ hd
  have hc : (fun s => inner ℂ (ψ s) (ψ s)) = fun _ => (1 : ℂ) := by
    funext s
    rw [inner_self_eq_norm_sq_to_K, hn s]
    simp
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const t (1 : ℂ))
  have h1 := congrArg Complex.re h0
  simp only [Complex.add_re, Complex.zero_re] at h1
  have h3 : (inner ℂ ψ' (ψ t)).re = (inner ℂ (ψ t) ψ').re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have h2 : (inner ℂ (ψ t) ψ').re = 0 := by linarith
  exact ⟨h2, by simp [h2]⟩

/-- §3.E. For a real state the same computation gives `⟨ψ, ψ'⟩ = 0`: a real ground state has no
vector potential. -/
theorem real_state_no_connection {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ψ : ℝ → F) (ψ' : F) (t : ℝ) (hn : ∀ s, ‖ψ s‖ = 1) (hd : HasDerivAt ψ ψ' t) :
    inner ℝ (ψ t) ψ' = 0 := by
  have h := hd.inner ℝ hd
  have hc : (fun s => inner ℝ (ψ s) (ψ s)) = fun _ => (1 : ℝ) := by
    funext s
    rw [real_inner_self_eq_norm_sq, hn s]
    simp
  rw [hc] at h
  have h0 := h.unique (hasDerivAt_const t (1 : ℝ))
  have h1 := real_inner_comm ψ' (ψ t)
  linarith

/-- §4.A, §5.A. The derivative of a Born–Oppenheimer state `f(s) ψ(s)`, projected back on
`ψ`, is the covariant derivative `f' - i A f` with `A = i ⟨ψ, ψ'⟩`. -/
theorem covariant_derivative (ψ : ℝ → E) (ψ' : E) (f : ℝ → ℂ) (f' : ℂ) (t : ℝ)
    (hn : ‖ψ t‖ = 1) (hd : HasDerivAt ψ ψ' t) (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => f s • ψ s) (f' • ψ t + f t • ψ') t ∧
    inner ℂ (ψ t) (f' • ψ t + f t • ψ')
      = f' - Complex.I * (Complex.I * inner ℂ (ψ t) ψ') * f t := by
  refine ⟨(hf.smul hd).congr_deriv (add_comm _ _), ?_⟩
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  push_cast
  linear_combination (f t * inner ℂ (ψ t) ψ') * Complex.I_sq

/-- §4.B. The gauge transformation: the state `e^{-iχ} ψ` has the derivative
`e^{-iχ} (ψ' - i χ' ψ)` and the potential `A + χ'`. -/
theorem gauge_shift (ψ : ℝ → E) (ψ' : E) (χ : ℝ → ℝ) (χ' : ℝ) (t : ℝ) (hn : ‖ψ t‖ = 1)
    (hd : HasDerivAt ψ ψ' t) (hχ : HasDerivAt χ χ' t) :
    HasDerivAt (fun s => Complex.exp (-(Complex.I * χ s)) • ψ s)
      (Complex.exp (-(Complex.I * χ t)) • (ψ' - (Complex.I * χ') • ψ t)) t ∧
    Complex.I * inner ℂ (Complex.exp (-(Complex.I * χ t)) • ψ t)
        (Complex.exp (-(Complex.I * χ t)) • (ψ' - (Complex.I * χ') • ψ t))
      = Complex.I * inner ℂ (ψ t) ψ' + χ' := by
  have h1 : HasDerivAt (fun s => Complex.exp (-(Complex.I * χ s)))
      (Complex.exp (-(Complex.I * χ t)) * -(Complex.I * χ')) t :=
    ((hχ.ofReal_comp.const_mul Complex.I).neg).cexp
  have he : (starRingEnd ℂ) (Complex.exp (-(Complex.I * χ t))) * Complex.exp (-(Complex.I * χ t))
      = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  constructor
  · refine (h1.smul hd).congr_deriv ?_
    module
  · rw [inner_smul_left, inner_smul_right, ← mul_assoc ((starRingEnd ℂ) _), he, one_mul,
      inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
    push_cast
    linear_combination (-(χ' : ℂ)) * Complex.I_sq

/-- §4.B. The physical state does not change: `(e^{iχ} f) (e^{-iχ} ψ) = f ψ`. -/
theorem bo_state_gauge (ψ : E) (f : ℂ) (χ : ℝ) :
    (Complex.exp (Complex.I * χ) * f) • (Complex.exp (-(Complex.I * χ)) • ψ) = f • ψ := by
  rw [smul_smul]
  congr 1
  rw [mul_right_comm, ← Complex.exp_add]
  simp

end Gauge

section YangMills

variable {n k : Type*} [Fintype n] [Fintype k]

omit [Fintype k] in
/-- §4.C. For a frame `Ψ` of `k` orthonormal states (the columns), differentiating `Ψ* Ψ = 1`
gives `Ψ'* Ψ + Ψ* Ψ' = 0`; then the matrix potential `A = i Ψ* Ψ'` is Hermitian. -/
theorem connection_hermitian (Ψ Ψ' : Matrix n k ℂ) (h : Ψ'ᴴ * Ψ + Ψᴴ * Ψ' = 0) :
    (Complex.I • (Ψᴴ * Ψ')).IsHermitian := by
  have h1 : Ψ'ᴴ * Ψ = -(Ψᴴ * Ψ') := eq_neg_of_add_eq_zero_left h
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_conjTranspose, h1]
  simp

/-- §4.C, the algebraic step of the rule `A ↦ g A g⁻¹ - i (dg) g⁻¹`: a change of basis
`Ψ ↦ Ψ g*` with `g g* = 1`, whose derivative is `g' g* + g g'* = 0`, changes `A = i Ψ* Ψ'` into
`g A g* - i g' g*`. -/
theorem yang_mills_gauge [DecidableEq k] (Ψ Ψ' : Matrix n k ℂ) (G G' : Matrix k k ℂ)
    (hΨ : Ψᴴ * Ψ = 1) (hG' : G' * Gᴴ + G * G'ᴴ = 0) :
    Complex.I • ((Ψ * Gᴴ)ᴴ * (Ψ' * Gᴴ + Ψ * G'ᴴ))
      = G * (Complex.I • (Ψᴴ * Ψ')) * Gᴴ - Complex.I • (G' * Gᴴ) := by
  have e1 : G * Ψᴴ * (Ψ * G'ᴴ) = G * G'ᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ψᴴ, hΨ, Matrix.one_mul]
  have e2 : G * G'ᴴ = -(G' * Gᴴ) := eq_neg_of_add_eq_zero_right hG'
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_add, e1, e2]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_add, smul_neg]
  abel

end YangMills

/-! ## §5.B: the effective Lagrangian and the Lorentz force -/

/-- §5.B. The momentum of `L = v²/2 + v a - E` (one coordinate) is `p = v + a`. -/
theorem legendre_momentum (v a E : ℝ) :
    HasDerivAt (fun v => 1 / 2 * v ^ 2 + v * a - E) (v + a) v := by
  have h1 : HasDerivAt (fun v : ℝ => v ^ 2) (2 * v) v := by simpa using hasDerivAt_pow 2 v
  have h : HasDerivAt (fun v : ℝ => 1 / 2 * v ^ 2 + v * a - E) (1 / 2 * (2 * v) + 1 * a) v :=
    ((h1.const_mul (1 / 2 : ℝ)).add ((hasDerivAt_id v).mul_const a)).sub_const E
  exact h.congr_deriv (by ring)

/-- §5.B. The Legendre transformation of `L = |v|²/2 + v·A - E` with `p = v + A`:
`p·v - L = |p - A|²/2 + E`. -/
theorem legendre_magnetic (p v A : Fin 3 → ℝ) (E : ℝ) (hp : p = v + A) :
    p ⬝ᵥ v - (1 / 2 * (v ⬝ᵥ v) + v ⬝ᵥ A - E) = 1 / 2 * ((p - A) ⬝ᵥ (p - A)) + E := by
  subst hp
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- §5.B. With `J i j = ∂_j A_i` the matrix of partial derivatives of the potential,
`(Jᵀ - J) v = v × B`, where `B = ∇ × A`. -/
theorem lorentz_curl (J : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    Jᵀ *ᵥ v - J *ᵥ v = v ⨯₃ ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1] := by
  ext i
  fin_cases i <;>
    simp [cross_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- §5.B. The Euler–Lagrange equation of `L = |y'|²/2 + y'·A(y) - E(y)`: along a path the
momentum `y' + A(y)` has the derivative `y'' + J y'`, and the equation
`y'' + J y' = Jᵀ y' - ∇E` is the same as `y'' = -∇E + y' × B`. -/
theorem lorentz_force (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (J : Matrix (Fin 3) (Fin 3) ℝ)
    (y y' : ℝ → Fin 3 → ℝ) (a gradE : Fin 3 → ℝ) (t : ℝ)
    (hA : HasFDerivAt A (Matrix.toLin' J).toContinuousLinearMap (y t))
    (hy : HasDerivAt y (y' t) t) (hy' : HasDerivAt y' a t) :
    HasDerivAt (fun s => y' s + A (y s)) (a + J *ᵥ y' t) t ∧
    (a + J *ᵥ y' t = Jᵀ *ᵥ y' t - gradE ↔
      a = -gradE + y' t ⨯₃ ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1]) := by
  constructor
  · refine (hy'.add (hA.comp_hasDerivAt t hy)).congr_deriv ?_
    simp
  · rw [← lorentz_curl]
    constructor
    · intro h
      rw [eq_sub_of_add_eq h]
      abel
    · intro h
      rw [h]
      abel

/-! ## §6: the adiabatic theorem, Kato's generator -/

section Kato

/-- §6.C. Kato's adiabatic generator `G = H + [P', P]` (here `H` stands for `-(i/ε) H_s`), with
`H` commuting with `P`, satisfies `[G, P] = P'` (from `HyperbolicQuantum.kato_intertwine`). -/
theorem kato_generator_commutator {R : Type*} [Ring R] (P P' H : R) (hP : P * P = P)
    (h : P' * P + P * P' = P') (hH : H * P = P * H) :
    (H + (P' * P - P * P')) * P - P * (H + (P' * P - P * P')) = P' := by
  have h1 := HyperbolicQuantum.kato_intertwine P P' hP h
  calc (H + (P' * P - P * P')) * P - P * (H + (P' * P - P * P'))
      = (H * P - P * H) + ((P' * P - P * P') * P - P * (P' * P - P * P')) := by noncomm_ring
    _ = P' := by rw [hH, sub_self, zero_add, h1]

/-- §6.D, item 1. The generator `[P', P]` is off-diagonal: `P [P', P] P = 0` and
`P̄ [P', P] P̄ = 0`; it only moves states between the two subspaces. -/
theorem kato_offdiagonal {R : Type*} [Ring R] (P P' : R) (hP : P * P = P) :
    P * (P' * P - P * P') * P = 0 ∧ (1 - P) * (P' * P - P * P') * (1 - P) = 0 := by
  constructor
  · calc P * (P' * P - P * P') * P = P * P' * (P * P) - (P * P) * P' * P := by noncomm_ring
      _ = 0 := by rw [hP, sub_self]
  · calc (1 - P) * (P' * P - P * P') * (1 - P)
        = P' * P - P * P' - P' * (P * P) + P * P' * P - P * P' * P + (P * P) * P'
            + P * P' * (P * P) - (P * P) * P' * P := by noncomm_ring
      _ = 0 := by rw [hP]; abel

/-- §6.D, item 1. For self-adjoint `P` and `P'` the operator `i [P', P]` is self-adjoint. -/
theorem kato_generator_selfadjoint {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (P P' : A) (hP : star P = P) (hP' : star P' = P') :
    star (Complex.I • (P' * P - P * P')) = Complex.I • (P' * P - P * P') := by
  rw [star_smul, star_sub, star_mul, star_mul, hP, hP']
  simp only [Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg, neg_sub]

/-- §6.C, Proposition 12.12 in a normed algebra. Let `P(s)` be a differentiable family and
`G(s)` a generator with `[G, P] = P'` (Kato's generator, `kato_generator_commutator`). If
`U' = G U`, `U(0) = 1`, and `V` is the inverse of `U` with `V' = -V G`, then
`P(s) U(s) = U(s) P(0)`: the evolution carries the subspace at time `0` onto the subspace at
time `s`. -/
theorem kato_intertwining {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (P P' G U V : ℝ → A)
    (hP : ∀ s, HasDerivAt P (P' s) s) (hG : ∀ s, G s * P s - P s * G s = P' s)
    (hU : ∀ s, HasDerivAt U (G s * U s) s) (hV : ∀ s, HasDerivAt V (-(V s * G s)) s)
    (hUV : ∀ s, U s * V s = 1) (hU0 : U 0 = 1) (hV0 : V 0 = 1) (s : ℝ) :
    P s * U s = U s * P 0 := by
  have hd : ∀ r, HasDerivAt (fun r => V r * P r * U r) 0 r := by
    intro r
    have h : HasDerivAt (fun r => V r * P r * U r)
        ((-(V r * G r) * P r + V r * P' r) * U r + V r * P r * (G r * U r)) r :=
      ((hV r).mul (hP r)).mul (hU r)
    have h0 : (-(V r * G r) * P r + V r * P' r) * U r + V r * P r * (G r * U r) = 0 := by
      rw [← hG r]
      noncomm_ring
    rwa [h0] at h
  have hc : V s * P s * U s = V 0 * P 0 * U 0 :=
    is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0
  rw [hU0, hV0, one_mul, mul_one] at hc
  calc P s * U s = (U s * V s) * P s * U s := by rw [hUV, one_mul]
    _ = U s * (V s * P s * U s) := by noncomm_ring
    _ = U s * P 0 := by rw [hc]

end Kato

/-- §6.D, item 4. One integration by parts of an oscillating integral:
`∫₀¹ e^{is/ε} g = -iε [e^{is/ε} g]₀¹ + iε ∫₀¹ e^{is/ε} g'`. -/
theorem oscillatory_by_parts (ε : ℝ) (hε : ε ≠ 0) (g g' : ℝ → ℂ)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g') :
    ∫ s in (0:ℝ)..1, Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I) * g s
      = -(Complex.I * ε) * (Complex.exp (((1 / ε : ℝ) : ℂ) * Complex.I) * g 1
            - Complex.exp (((0 / ε : ℝ) : ℂ) * Complex.I) * g 0)
        + Complex.I * ε * ∫ s in (0:ℝ)..1, Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I) * g' s := by
  have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε
  have he : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I) * (((1 / ε : ℝ) : ℂ) * Complex.I)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s / ε) (1 / ε) s := (hasDerivAt_id s).div_const ε
    exact (h1.ofReal_comp.mul_const Complex.I).cexp
  have hu : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => -(Complex.I * ε) * Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I)) s := by
    intro s
    refine ((he s).const_mul (-(Complex.I * ε))).congr_deriv ?_
    generalize Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I) = e
    have h1 : (ε : ℂ) * ((1 / ε : ℝ) : ℂ) = 1 := by
      push_cast
      field_simp
    linear_combination (-(Complex.I ^ 2 * e)) * h1 + (-e) * Complex.I_sq
  have hcont : Continuous fun s : ℝ => Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun s _ => hu s) (fun s _ => hg s) (hcont.intervalIntegrable _ _)
    (hg'.intervalIntegrable _ _)
  simp only [mul_assoc] at h
  rw [intervalIntegral.integral_const_mul] at h
  simp only [mul_assoc]
  linear_combination h

/-- §6.D, item 4. Hence the integral is of order `ε`: if `|g'| ≤ C`, then
`|∫₀¹ e^{is/ε} g| ≤ ε (|g(1)| + |g(0)| + C)`. -/
theorem oscillatory_bound (ε : ℝ) (hε : 0 < ε) (g g' : ℝ → ℂ)
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : Continuous g') (C : ℝ) (hC : ∀ s, ‖g' s‖ ≤ C) :
    ‖∫ s in (0:ℝ)..1, Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I) * g s‖
      ≤ ε * (‖g 1‖ + ‖g 0‖ + C) := by
  rw [oscillatory_by_parts ε hε.ne' g g' hg hg']
  have hn : ∀ x : ℝ, ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hI : ‖Complex.I * (ε : ℂ)‖ = ε := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hε.le]
  have h3 : ‖∫ s in (0:ℝ)..1, Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I) * g' s‖ ≤ C := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C)
      (f := fun s : ℝ => Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I) * g' s)
      (fun s _ => by rw [norm_mul, hn, one_mul]; exact hC s)
    simpa using this
  have h1 : ‖Complex.exp (((1 / ε : ℝ) : ℂ) * Complex.I) * g 1
      - Complex.exp (((0 / ε : ℝ) : ℂ) * Complex.I) * g 0‖ ≤ ‖g 1‖ + ‖g 0‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hn, hn, one_mul, one_mul]
  calc _ ≤ ‖-(Complex.I * ε) * (Complex.exp (((1 / ε : ℝ) : ℂ) * Complex.I) * g 1
            - Complex.exp (((0 / ε : ℝ) : ℂ) * Complex.I) * g 0)‖
        + ‖Complex.I * ε * ∫ s in (0:ℝ)..1, Complex.exp (((s / ε : ℝ) : ℂ) * Complex.I) * g' s‖ :=
        norm_add_le _ _
    _ ≤ ε * (‖g 1‖ + ‖g 0‖) + ε * C := by
        rw [norm_mul, norm_mul, norm_neg, hI]
        gcongr
    _ = ε * (‖g 1‖ + ‖g 0‖ + C) := by ring

/-- §6.E. An avoided crossing: the levels `±√(t² + δ²)` of the matrix with rows `(t, δ)`,
`(δ, -t)` stay at least `2|δ|` apart, and the smallest distance is reached only at `t = 0`. -/
theorem avoided_crossing (t δ : ℝ) :
    (!![t, δ; δ, -t] * !![t, δ; δ, -t] = (t ^ 2 + δ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    |δ| ≤ √(t ^ 2 + δ ^ 2) ∧ (√(t ^ 2 + δ ^ 2) = |δ| ↔ t = 0) := by
  refine ⟨?_, Real.abs_le_sqrt (by nlinarith [sq_nonneg t]), ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rw [← Real.sqrt_sq_eq_abs, Real.sqrt_inj (by positivity) (by positivity)]
    constructor
    · intro h
      have : t ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    · intro h
      rw [h]
      ring

/-! ## §7.A, §7.B: the geometric phase as parallel transport -/

section Phase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- §7.A, Proposition 12.14, the algebraic step: if `γ' = i ⟨φ, φ'⟩`, the state
`Ψ = e^{iγ} φ` has the derivative `e^{iγ} (φ' + i γ' φ)` and is transported in parallel,
`⟨Ψ, Ψ'⟩ = 0`. -/
theorem parallel_transport_phase (φ : ℝ → E) (φ' : E) (γ : ℝ → ℝ) (γ' : ℝ) (t : ℝ)
    (hn : ‖φ t‖ = 1) (hd : HasDerivAt φ φ' t) (hγ : HasDerivAt γ γ' t)
    (h : (γ' : ℂ) = Complex.I * inner ℂ (φ t) φ') :
    HasDerivAt (fun s => Complex.exp (Complex.I * γ s) • φ s)
      (Complex.exp (Complex.I * γ t) • (φ' + (Complex.I * γ') • φ t)) t ∧
    inner ℂ (Complex.exp (Complex.I * γ t) • φ t)
        (Complex.exp (Complex.I * γ t) • (φ' + (Complex.I * γ') • φ t)) = 0 := by
  have h1 : HasDerivAt (fun s => Complex.exp (Complex.I * γ s))
      (Complex.exp (Complex.I * γ t) * (Complex.I * γ')) t :=
    (hγ.ofReal_comp.const_mul Complex.I).cexp
  have he : (starRingEnd ℂ) (Complex.exp (Complex.I * γ t)) * Complex.exp (Complex.I * γ t)
      = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  constructor
  · refine (h1.smul hd).congr_deriv ?_
    module
  · rw [inner_smul_left, inner_smul_right, ← mul_assoc ((starRingEnd ℂ) _), he, one_mul,
      inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hn, h]
    push_cast
    linear_combination (inner ℂ (φ t) φ') * Complex.I_sq

end Phase

/-- §7.B. A change of gauge adds `∮ dχ = χ(1) - χ(0)` to the phase of a closed loop; if this is
`2π n`, the factor `e^{iγ}` does not change. -/
theorem phase_gauge_invariant (γ : ℝ) (χ χ' : ℝ → ℝ) (hχ : ∀ s, HasDerivAt χ (χ' s) s)
    (hχ' : Continuous χ') (n : ℤ) (hn : χ 1 - χ 0 = 2 * π * n) :
    ∫ s in (0:ℝ)..1, χ' s = 2 * π * n ∧
    Complex.exp (Complex.I * ((γ + ∫ s in (0:ℝ)..1, χ' s : ℝ) : ℂ))
      = Complex.exp (Complex.I * γ) := by
  have h1 : ∫ s in (0:ℝ)..1, χ' s = 2 * π * n := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hχ s)
      (hχ'.intervalIntegrable _ _), hn]
  refine ⟨h1, ?_⟩
  rw [h1]
  push_cast
  rw [mul_add, Complex.exp_add]
  have h2 : Complex.I * (2 * (π : ℂ) * n) = n * (2 * π * Complex.I) := by ring
  rw [h2, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ## §7.C, §7.D: spin one half in a field of direction `(θ, φ)` -/

/-- The direction of the field: the point of the unit sphere with colatitude `θ` and
longitude `φ`. -/
noncomputable def nvec (θ φ : ℝ) : Fin 3 → ℝ := ![sin θ * cos φ, sin θ * sin φ, cos θ]

/-- The matrix `n·σ` written out. -/
noncomputable def spinH (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((cos θ : ℝ) : ℂ), ((sin θ : ℝ) : ℂ) * Complex.exp (-(φ * Complex.I));
     ((sin θ : ℝ) : ℂ) * Complex.exp (φ * Complex.I), -((cos θ : ℝ) : ℂ)]

/-- The state with spin along `n`: `(cos (θ/2), e^{iφ} sin (θ/2))`, the gauge that is regular at
the north pole. -/
noncomputable def spinUp (θ φ : ℝ) : Fin 2 → ℂ :=
  ![((cos (θ / 2) : ℝ) : ℂ), Complex.exp (φ * Complex.I) * ((sin (θ / 2) : ℝ) : ℂ)]

/-- The state with spin against `n`. -/
noncomputable def spinDown (θ φ : ℝ) : Fin 2 → ℂ :=
  ![-(Complex.exp (-(φ * Complex.I)) * ((sin (θ / 2) : ℝ) : ℂ)), ((cos (θ / 2) : ℝ) : ℂ)]

/-- The derivative of `spinUp` in `θ`. -/
noncomputable def spinUpθ (θ φ : ℝ) : Fin 2 → ℂ :=
  ![((-sin (θ / 2) * (1 / 2) : ℝ) : ℂ),
    Complex.exp (φ * Complex.I) * ((cos (θ / 2) * (1 / 2) : ℝ) : ℂ)]

/-- The derivative of `spinUp` in `φ`. -/
noncomputable def spinUpφ (θ φ : ℝ) : Fin 2 → ℂ :=
  ![0, Complex.exp (φ * Complex.I) * Complex.I * ((sin (θ / 2) : ℝ) : ℂ)]

/-- `e^{iφ} = cos φ + i sin φ`, with real cosine and sine. -/
theorem exp_phase (φ : ℝ) :
    Complex.exp (φ * Complex.I) = ((cos φ : ℝ) : ℂ) + ((sin φ : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- `e^{-iφ} = cos φ - i sin φ`. -/
theorem exp_phase_neg (φ : ℝ) :
    Complex.exp (-(φ * Complex.I)) = ((cos φ : ℝ) : ℂ) - ((sin φ : ℝ) : ℂ) * Complex.I := by
  rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos,
    Complex.ofReal_sin]
  ring

/-- The two phases are inverse to each other. -/
theorem phase_mul (φ : ℝ) :
    Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) = 1 := by
  rw [← Complex.exp_add]
  simp

/-- The conjugate of the phase. -/
theorem conj_phase (φ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (φ * Complex.I)) = Complex.exp (-(φ * Complex.I)) := by
  rw [← Complex.exp_conj]
  simp

/-- The half-angle formulas, as complex numbers. -/
theorem half_angle (θ : ℝ) :
    ((cos θ : ℝ) : ℂ) = 2 * ((cos (θ / 2) : ℝ) : ℂ) ^ 2 - 1 ∧
    ((sin θ : ℝ) : ℂ) = 2 * ((sin (θ / 2) : ℝ) : ℂ) * ((cos (θ / 2) : ℝ) : ℂ) ∧
    ((sin (θ / 2) : ℝ) : ℂ) ^ 2 + ((cos (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
  have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; congr 1; ring
  have hs : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have h1 := sin_sq_add_cos_sq (θ / 2)
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_one]
  · rw [hs]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  · rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, h1, Complex.ofReal_one]

/-- §7.C. The Hamiltonian is `H(n) = -n·σ`, and `n·σ` is the matrix `spinH`. -/
theorem spin_hamiltonian (θ φ : ℝ) : Reflections.dotσ (nvec θ φ) = spinH θ φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Reflections.dotσ, Reflections.σx, Reflections.σy, Reflections.σz, nvec, spinH,
      exp_phase, exp_phase_neg, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring

/-- §7.C. `(n·σ)² = 1` for every direction, so the eigenvalues of `H(n)` are `±1` and the gap is
`2` on the whole sphere (from `Reflections.dotσ_mul`). -/
theorem spin_hamiltonian_sq (θ φ : ℝ) :
    Reflections.dotσ (nvec θ φ) * Reflections.dotσ (nvec θ φ) = 1 := by
  have h1 : nvec θ φ ⬝ᵥ nvec θ φ = 1 := by
    simp [nvec, dotProduct, Fin.sum_univ_three]
    nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq φ]
  rw [Reflections.dotσ_mul, h1, cross_self]
  simp [Reflections.dotσ]

/-- §7.C. The state `spinUp` has spin along `n`: `(n·σ) ψ = ψ`, so `H(n) ψ = -ψ`, the ground
state. -/
theorem spin_up_eigen (θ φ : ℝ) :
    Reflections.dotσ (nvec θ φ) *ᵥ spinUp θ φ = spinUp θ φ := by
  obtain ⟨hc, hs, h1⟩ := half_angle θ
  have he := phase_mul φ
  rw [spin_hamiltonian]
  ext i
  fin_cases i
  · simp [spinH, spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    rw [hc, hs]
    linear_combination (2 * ((cos (θ / 2) : ℝ) : ℂ)) * h1
      + (2 * ((sin (θ / 2) : ℝ) : ℂ) ^ 2 * ((cos (θ / 2) : ℝ) : ℂ)) * he
  · simp [spinH, spinUp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    rw [hc, hs]
    ring

/-- §7.C. The orthogonal state has `(n·σ) ψ = -ψ`: the excited state of `H(n)`. -/
theorem spin_down_eigen (θ φ : ℝ) :
    Reflections.dotσ (nvec θ φ) *ᵥ spinDown θ φ = -spinDown θ φ := by
  obtain ⟨hc, hs, h1⟩ := half_angle θ
  have he := phase_mul φ
  rw [spin_hamiltonian]
  ext i
  fin_cases i
  · simp [spinH, spinDown, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    rw [hc, hs]
    ring
  · simp [spinH, spinDown, Matrix.mulVec, dotProduct, Fin.sum_univ_two, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    rw [hc, hs]
    linear_combination (-2 * ((cos (θ / 2) : ℝ) : ℂ)) * h1
      + (-2 * ((sin (θ / 2) : ℝ) : ℂ) ^ 2 * ((cos (θ / 2) : ℝ) : ℂ)) * he

/-- §7.C. The spectral projection of the ground state is `P = |ψ⟩⟨ψ| = (1 + n·σ)/2`. -/
theorem spin_projection (θ φ : ℝ) :
    vecMulVec (spinUp θ φ) (star (spinUp θ φ))
      = (1 / 2 : ℂ) • (1 + Reflections.dotσ (nvec θ φ)) := by
  obtain ⟨hc, hs, h1⟩ := half_angle θ
  have he := phase_mul φ
  rw [spin_hamiltonian]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinH, spinUp, vecMulVec_apply, conj_phase, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination (-(1 / 2 : ℂ)) * hc
  · linear_combination (-(1 / 2 : ℂ) * Complex.exp (-(φ * Complex.I))) * hs
  · linear_combination (-(1 / 2 : ℂ) * Complex.exp (φ * Complex.I)) * hs
  · linear_combination (((sin (θ / 2) : ℝ) : ℂ) ^ 2) * he + h1 + (1 / 2 : ℂ) * hc

/-- §7.B. The state and its two derivatives: `∂_θ ψ` and `∂_φ ψ`. -/
theorem hasDerivAt_spinUp (θ φ : ℝ) :
    HasDerivAt (fun θ => spinUp θ φ) (spinUpθ θ φ) θ ∧
    HasDerivAt (fun φ => spinUp θ φ) (spinUpφ θ φ) φ := by
  have h2 : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  constructor
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    simp only [spinUp, spinUpθ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h5 := h2.sin.ofReal_comp
    have h6 := h2.cos.ofReal_comp
    exact ⟨h6, h5.const_mul (Complex.exp (φ * Complex.I))⟩
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    simp only [spinUp, spinUpφ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ) * Complex.I) Complex.I φ := by
      simpa using (hasDerivAt_id φ).ofReal_comp.mul_const Complex.I
    exact ⟨hasDerivAt_const φ _, (h1.cexp).mul_const _⟩

/-- §7.B, §7.C. The Berry connection `𝒜 = i ⟨ψ, dψ⟩` of spin one half in this gauge:
`𝒜_φ = -(1 - cos θ)/2` and `𝒜_θ = 0`. -/
theorem berry_connection (θ φ : ℝ) :
    Complex.I * (star (spinUp θ φ) ⬝ᵥ spinUpφ θ φ) = ((-(1 - cos θ) / 2 : ℝ) : ℂ) ∧
    Complex.I * (star (spinUp θ φ) ⬝ᵥ spinUpθ θ φ) = 0 := by
  obtain ⟨hc, hs, h1⟩ := half_angle θ
  have he := phase_mul φ
  constructor
  · simp [spinUp, spinUpφ, dotProduct, Fin.sum_univ_two, conj_phase, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    rw [hc]
    linear_combination (Complex.I ^ 2 * ((sin (θ / 2) : ℝ) : ℂ) ^ 2) * he
      + (((sin (θ / 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq - h1
  · simp [spinUp, spinUpθ, dotProduct, Fin.sum_univ_two, conj_phase, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    linear_combination (((cos (θ / 2) : ℝ) : ℂ) * ((sin (θ / 2) : ℝ) : ℂ) / 2) * he

/-- §7.C. The Berry curvature `ℱ = d𝒜`: `∂_θ 𝒜_φ - ∂_φ 𝒜_θ = -(1/2) sin θ`, minus one half of
the area form of the sphere (`𝒜_θ = 0` does not depend on `φ`). -/
theorem berry_curvature (θ : ℝ) :
    HasDerivAt (fun θ => -(1 - cos θ) / 2) (-(1 / 2) * sin θ) θ := by
  refine ((((hasDerivAt_cos θ).const_sub 1).neg).div_const 2).congr_deriv ?_
  ring

/-- §7.C. The phase of the latitude of colatitude `θ`: `∮ 𝒜 = -(1/2) Ω`, where
`Ω = ∫₀^θ 2π sin u du = 2π (1 - cos θ)` is the solid angle of the cap
(`Transport.cap_area`), which is also the angle of the holonomy of a tangent vector
(`Bundles.latitude_holonomy`). -/
theorem berry_phase_latitude (θ : ℝ) :
    ∫ _φ in (0:ℝ)..2 * π, -(1 - cos θ) / 2 = -(1 / 2) * ∫ u in (0:ℝ)..θ, 2 * π * sin u := by
  rw [Transport.cap_area]
  simp
  ring

/-- §7.B, §7.C. Stokes' theorem on the cap: the integral of the curvature `-(1/2) sin u` over
the cap equals the integral of the connection along its boundary. -/
theorem berry_stokes_cap (θ : ℝ) :
    ∫ u in (0:ℝ)..θ, ∫ _φ in (0:ℝ)..2 * π, -(1 / 2) * sin u
      = ∫ _φ in (0:ℝ)..2 * π, -(1 - cos θ) / 2 := by
  have h : ∀ u : ℝ, ∫ _φ in (0:ℝ)..2 * π, -(1 / 2) * sin u = -π * sin u := by
    intro u
    simp
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_sin]
  simp
  ring

/-- §7.D. The Chern number of the ground state bundle of spin one half:
`(1/2π) ∬ ℱ = -1`; the total flux is `-2π`. -/
theorem chern_spin :
    (∫ θ in (0:ℝ)..π, ∫ _φ in (0:ℝ)..2 * π, -(1 / 2) * sin θ) = -(2 * π) ∧
    1 / (2 * π) * (∫ θ in (0:ℝ)..π, ∫ _φ in (0:ℝ)..2 * π, -(1 / 2) * sin θ) = -1 := by
  have h : ∀ u : ℝ, ∫ _φ in (0:ℝ)..2 * π, -(1 / 2) * sin u = -π * sin u := by
    intro u
    simp
    ring
  have h1 : (∫ θ in (0:ℝ)..π, ∫ _φ in (0:ℝ)..2 * π, -(1 / 2) * sin θ) = -(2 * π) := by
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul, integral_sin]
    simp
    ring
  refine ⟨h1, ?_⟩
  rw [h1]
  field_simp

/-- §7.D. For comparison, the tangent bundle of the sphere: the curvature is the area form
`sin θ`, and `(1/2π) ∬ sin θ = 2`, the Euler characteristic. -/
theorem chern_tangent :
    1 / (2 * π) * (∫ θ in (0:ℝ)..π, ∫ _φ in (0:ℝ)..2 * π, sin θ) = 2 := by
  have h : ∀ u : ℝ, ∫ _φ in (0:ℝ)..2 * π, sin u = 2 * π * sin u := by
    intro u
    simp
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_sin]
  simp
  field_simp
  ring

/-- §7.C. On the equator `Ω = 2π`, the phase is `-π` and the state returns with the factor
`e^{-iπ} = -1`. -/
theorem equator_phase :
    -(1 / 2) * (2 * π * (1 - cos (π / 2))) = -π ∧
    Complex.exp (Complex.I * ((-π : ℝ) : ℂ)) = -1 := by
  constructor
  · simp
  · have h : Complex.I * ((-π : ℝ) : ℂ) = -(π * Complex.I) := by
      push_cast
      ring
    rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num

/-- The same state in the gauge that is regular at the south pole:
`e^{-iφ} ψ = (e^{-iφ} cos (θ/2), sin (θ/2))`. -/
noncomputable def spinSouth (θ φ : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-(φ * Complex.I)) * ((cos (θ / 2) : ℝ) : ℂ), ((sin (θ / 2) : ℝ) : ℂ)]

/-- The derivative of `spinSouth` in `φ`. -/
noncomputable def spinSouthφ (θ φ : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp (-(φ * Complex.I)) * (-Complex.I) * ((cos (θ / 2) : ℝ) : ℂ), 0]

/-- §7.B, §7.D. Two gauges on the sphere. The southern state is `e^{-iφ}` times the northern
one; its connection is `𝒜_φ = (1 + cos θ)/2`; the two connections differ by `dφ`, whose integral
around a latitude is `2π`: one full turn of the phase, the absolute value of the Chern
number. -/
theorem berry_two_gauges (θ φ : ℝ) :
    spinSouth θ φ = Complex.exp (-(φ * Complex.I)) • spinUp θ φ ∧
    HasDerivAt (fun φ => spinSouth θ φ) (spinSouthφ θ φ) φ ∧
    Complex.I * (star (spinSouth θ φ) ⬝ᵥ spinSouthφ θ φ) = (((1 + cos θ) / 2 : ℝ) : ℂ) ∧
    (1 + cos θ) / 2 - -(1 - cos θ) / 2 = 1 ∧
    ∫ _φ in (0:ℝ)..2 * π, ((1 + cos θ) / 2 - -(1 - cos θ) / 2) = 2 * π := by
  obtain ⟨hc, hs, h1⟩ := half_angle θ
  have he := phase_mul φ
  have h4 : (1 + cos θ) / 2 - -(1 - cos θ) / 2 = 1 := by ring
  refine ⟨?_, ?_, ?_, h4, ?_⟩
  · ext i
    fin_cases i
    · simp [spinSouth, spinUp, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · simp [spinSouth, spinUp, -Complex.ofReal_cos, -Complex.ofReal_sin]
      linear_combination (-((sin (θ / 2) : ℝ) : ℂ)) * he
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    simp only [spinSouth, spinSouthφ, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : HasDerivAt (fun φ : ℝ => (φ : ℂ) * Complex.I) Complex.I φ := by
      simpa using (hasDerivAt_id φ).ofReal_comp.mul_const Complex.I
    have h2 : HasDerivAt (fun φ : ℝ => -((φ : ℂ) * Complex.I)) (-Complex.I) φ := h0.neg
    exact ⟨(h2.cexp).mul_const _, hasDerivAt_const φ _⟩
  · have hconj : (starRingEnd ℂ) (Complex.exp (-(φ * Complex.I)))
        = Complex.exp (φ * Complex.I) := by
      rw [← Complex.exp_conj]
      simp
    simp [spinSouth, spinSouthφ, dotProduct, Fin.sum_univ_two, hconj, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    rw [hc]
    linear_combination (-(Complex.I ^ 2) * ((cos (θ / 2) : ℝ) : ℂ) ^ 2) * he
      + (-((cos (θ / 2) : ℝ) : ℂ) ^ 2) * Complex.I_sq
  · simp_rw [h4]
    simp

/-! ## §1, §7.B: the discrete phase of Pancharatnam -/

/-- §7.B. The discrete form of the phase of a loop: the product of the three overlaps
`⟨a, b⟩ ⟨b, c⟩ ⟨c, a⟩` does not change when each state is multiplied by its own phase factor;
only its argument is the geometric phase. -/
theorem bargmann_gauge {n : Type*} [Fintype n] (a b c : n → ℂ) (u v w : ℂ)
    (hu : (starRingEnd ℂ) u * u = 1) (hv : (starRingEnd ℂ) v * v = 1)
    (hw : (starRingEnd ℂ) w * w = 1) :
    (star (u • a) ⬝ᵥ (v • b)) * (star (v • b) ⬝ᵥ (w • c)) * (star (w • c) ⬝ᵥ (u • a))
      = (star a ⬝ᵥ b) * (star b ⬝ᵥ c) * (star c ⬝ᵥ a) := by
  simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, Complex.star_def]
  linear_combination
    ((star a ⬝ᵥ b) * (star b ⬝ᵥ c) * (star c ⬝ᵥ a) * ((starRingEnd ℂ) v * v)
        * ((starRingEnd ℂ) w * w)) * hu
      + ((star a ⬝ᵥ b) * (star b ⬝ᵥ c) * (star c ⬝ᵥ a) * ((starRingEnd ℂ) w * w)) * hv
      + ((star a ⬝ᵥ b) * (star b ⬝ᵥ c) * (star c ⬝ᵥ a)) * hw

/-- §7.C in three steps. For the spin states along the axes `z`, `x`, `y` (multiples of
`(1, 0)`, `(1, 1)`, `(1, i)`) the product of the overlaps is `1 + i = √2 e^{iπ/4}`: its argument
`π/4` is one half of the solid angle `π/2` of the octant they span. -/
theorem pancharatnam_octant :
    (star ![(1:ℂ), 0] ⬝ᵥ ![1, 1]) * (star ![(1:ℂ), 1] ⬝ᵥ ![1, Complex.I])
        * (star ![(1:ℂ), Complex.I] ⬝ᵥ ![1, 0]) = 1 + Complex.I ∧
    (1 + Complex.I : ℂ) = (√2 : ℝ) * Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) ∧
    π / 4 = 1 / 2 * (4 * π / 8) := by
  refine ⟨?_, ?_, by ring⟩
  · simp [dotProduct, Fin.sum_univ_two]
  · rw [exp_phase, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have h : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h' : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by exact_mod_cast h
    push_cast
    linear_combination (-(1 + Complex.I) / 2) * h'

/-! ## §7.E: conical intersections -/

/-- §7.E. The characteristic polynomial of a real symmetric two by two matrix: the two levels
are `(a + d)/2 ± √((a - d)² + 4b²)/2`. -/
theorem symmetric_gap (a b d lam : ℝ) :
    (!![a, b; b, d] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
      = (lam - (a + d) / 2) ^ 2 - ((a - d) ^ 2 + 4 * b ^ 2) / 4 := by
  rw [Matrix.det_fin_two]
  simp
  ring

/-- §7.E. Codimension two: the two levels of a real symmetric matrix touch exactly when the two
conditions `a = d` and `b = 0` hold. -/
theorem crossing_codim_two (a b d : ℝ) : (a - d) ^ 2 + 4 * b ^ 2 = 0 ↔ a = d ∧ b = 0 := by
  constructor
  · intro h
    have h1 : (a - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b]
    have h2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b]
    exact ⟨sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h1),
      pow_eq_zero_iff (by norm_num) |>.mp h2⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- §7.C, §7.E. For a Hermitian matrix with rows `(a, b)`, `(b̄, d)` the discriminant is
`(a - d)² + 4|b|²`, and it vanishes exactly when the three real conditions `a = d`,
`Re b = 0`, `Im b = 0` hold: codimension three, a point of the space of fields `B`. -/
theorem crossing_codim_three (a d lam : ℝ) (b : ℂ) :
    (!![(a : ℂ), b; (starRingEnd ℂ) b, (d : ℂ)] - (lam : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det
      = (((lam - (a + d) / 2) ^ 2 - ((a - d) ^ 2 + 4 * Complex.normSq b) / 4 : ℝ) : ℂ) ∧
    ((a - d) ^ 2 + 4 * Complex.normSq b = 0 ↔ a = d ∧ b.re = 0 ∧ b.im = 0) := by
  constructor
  · rw [Matrix.det_fin_two]
    simp
    rw [← Complex.mul_conj]
    ring
  · rw [Complex.normSq_apply]
    constructor
    · intro h
      have h1 : (a - d) ^ 2 = 0 := by
        nlinarith [sq_nonneg (a - d), mul_self_nonneg b.re, mul_self_nonneg b.im]
      have h2 : b.re * b.re = 0 := by
        nlinarith [sq_nonneg (a - d), mul_self_nonneg b.re, mul_self_nonneg b.im]
      have h3 : b.im * b.im = 0 := by
        nlinarith [sq_nonneg (a - d), mul_self_nonneg b.re, mul_self_nonneg b.im]
      exact ⟨sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp h1),
        mul_self_eq_zero.mp h2, mul_self_eq_zero.mp h3⟩
    · rintro ⟨rfl, h2, h3⟩
      rw [h2, h3]
      ring

/-- §7.E. The model of a conical intersection, `H(x, y) = x σ_x + y σ_z`: `H² = (x² + y²) 1`. -/
theorem cone_hamiltonian_sq (x y : ℝ) :
    !![y, x; x, -y] * !![y, x; x, -y] = (x ^ 2 + y ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- §7.E. Its eigenvalues are `±√(x² + y²)`: a double cone with the tip at the origin. -/
theorem cone_eigenvalues (x y lam : ℝ) :
    (!![y, x; x, -y] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0
      ↔ lam = √(x ^ 2 + y ^ 2) ∨ lam = -√(x ^ 2 + y ^ 2) := by
  have hr : √(x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have h : (!![y, x; x, -y] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
      = (lam - √(x ^ 2 + y ^ 2)) * (lam + √(x ^ 2 + y ^ 2)) := by
    rw [Matrix.det_fin_two]
    simp
    linear_combination hr
  rw [h, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

/-- §7.E. In polar coordinates around the tip, `x = r sin θ`, `y = r cos θ`, the Hamiltonian is
`r` times the mirror `HyperbolicQuantum.coneMirror θ`, whose real eigenvectors
`(cos (θ/2), sin (θ/2))` turn by half the angle (`HyperbolicQuantum.coneMirror_upper`). -/
theorem cone_polar (r θ : ℝ) :
    !![r * cos θ, r * sin θ; r * sin θ, -(r * cos θ)] = r • HyperbolicQuantum.coneMirror θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [HyperbolicQuantum.coneMirror]

/-- §7.E. The real eigenvector `u(θ) = (cos (θ/2), sin (θ/2))` has `⟨u, u'⟩ = 0`: the connection
vanishes along the loop, and the sign `-1` after one lap
(`HyperbolicQuantum.longuetHiggins_sign`) is the holonomy of a flat connection. -/
theorem cone_connection_zero (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => ![cos (θ / 2), sin (θ / 2)])
      ![-sin (θ / 2) * (1 / 2), cos (θ / 2) * (1 / 2)] θ ∧
    ![cos (θ / 2), sin (θ / 2)] ⬝ᵥ ![-sin (θ / 2) * (1 / 2), cos (θ / 2) * (1 / 2)] = 0 := by
  have h2 : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  constructor
  · rw [hasDerivAt_pi, Fin.forall_fin_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨h2.cos, h2.sin⟩
  · simp [dotProduct, Fin.sum_univ_two]
    ring

/-- The spectral projection of the upper sheet of the cone, `P(θ) = (1 + S(θ))/2`. -/
noncomputable def coneProj (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + cos θ) / 2, sin θ / 2; sin θ / 2, (1 - cos θ) / 2]

/-- Its derivative in `θ`. -/
noncomputable def coneProjDeriv (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-sin θ / 2, cos θ / 2; cos θ / 2, sin θ / 2]

/-- §6.C, §7.E. On the cone, `P(θ) = (1 + S(θ))/2` with the mirror `S` of
`HyperbolicQuantum.coneMirror`, `P² = P`, and Kato's generator `[P', P]` is one half of the
generator of rotations: the adiabatic transport turns the plane at half the speed of `θ`. -/
theorem cone_kato_generator (θ : ℝ) :
    coneProj θ = (1 / 2 : ℝ) • (1 + HyperbolicQuantum.coneMirror θ) ∧
    coneProj θ * coneProj θ = coneProj θ ∧
    (∀ i j, HasDerivAt (fun θ => coneProj θ i j) (coneProjDeriv θ i j) θ) ∧
    coneProjDeriv θ * coneProj θ - coneProj θ * coneProjDeriv θ
      = (1 / 2 : ℝ) • !![0, -1; 1, 0] := by
  have h := sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [coneProj, HyperbolicQuantum.coneMirror] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [coneProj, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 4 : ℝ) * h
    · ring
    · ring
    · linear_combination (1 / 4 : ℝ) * h
  · rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [coneProj, coneProjDeriv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact (((hasDerivAt_cos θ).const_add 1).div_const 2).congr_deriv (by ring)
    · exact (hasDerivAt_sin θ).div_const 2
    · exact (hasDerivAt_sin θ).div_const 2
    · exact (((hasDerivAt_cos θ).const_sub 1).div_const 2).congr_deriv (by ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coneProj, coneProjDeriv]
    · ring
    · linear_combination (-1 / 2 : ℝ) * h
    · linear_combination (1 / 2 : ℝ) * h
    · ring

/-- §6.C, §7.E. Proposition 12.12 on the cone, exactly: the rotation by half the angle
intertwines the projections, `R(α) P(0) = P(2α) R(α)`, and it solves the equation of Kato's
transport, `U' = [P', P] U` (in the entries). -/
theorem cone_intertwining (α θ : ℝ) :
    HyperbolicQuantum.rot α * coneProj 0 = coneProj (2 * α) * HyperbolicQuantum.rot α ∧
    (∀ i j, HasDerivAt (fun θ => HyperbolicQuantum.rot (θ / 2) i j)
      (((1 / 2 : ℝ) • (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)
        * HyperbolicQuantum.rot (θ / 2)) i j) θ) := by
  have h := sin_sq_add_cos_sq α
  have h2 : HasDerivAt (fun θ : ℝ => θ / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coneProj, HyperbolicQuantum.rot, Matrix.mul_apply, Fin.sum_univ_two, cos_two_mul,
        sin_two_mul]
    · linear_combination (-cos α) * h
    · ring
    · ring
    · linear_combination (cos α) * h
  · rw [Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
    simp only [HyperbolicQuantum.rot, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact h2.cos.congr_deriv (by ring)
    · exact h2.sin.neg.congr_deriv (by ring)
    · exact h2.sin.congr_deriv (by ring)
    · exact h2.cos.congr_deriv (by ring)

/-- §7.E. One lap around the cone, `θ = 2π`: Kato's transport is the rotation by `π`, that
is `-1`. The real state comes back with the opposite sign, although the connection is zero. -/
theorem cone_kato_lap : HyperbolicQuantum.rot (2 * π / 2) = -1 := by
  have h : 2 * π / 2 = π := by ring
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [HyperbolicQuantum.rot]

/-! ## §7.F: Wilson loops -/

/-- §7.F. A Wilson loop of three steps: under a change of basis `g₀, g₁, g₂` at the three
corners every step changes as `U ↦ g' U g⁻¹`, and the loop changes by conjugation at the base
point only. -/
theorem wilson_triangle {G : Type*} [Group G] (g₀ g₁ g₂ U₁ U₂ U₃ : G) :
    (g₀ * U₃ * g₂⁻¹) * (g₂ * U₂ * g₁⁻¹) * (g₁ * U₁ * g₀⁻¹) = g₀ * (U₃ * U₂ * U₁) * g₀⁻¹ := by
  group

/-- §7.F. Hence the trace of a Wilson loop of matrices does not depend on the basis (Mathlib's
`Matrix.trace_units_conj`). -/
theorem wilson_trace {k : Type*} [Fintype k] [DecidableEq k] (g : (Matrix k k ℂ)ˣ)
    (W : Matrix k k ℂ) : Matrix.trace ((g : Matrix k k ℂ) * W * ((g⁻¹ : (Matrix k k ℂ)ˣ) :
      Matrix k k ℂ)) = Matrix.trace W :=
  Matrix.trace_units_conj g W

/-! ## §8: the quantum geometric tensor -/

/-- §8. The quantum geometric tensor on two tangent vectors `u = ∂_μ φ`, `v = ∂_ν φ` at the
state `ψ`: `Q(u, v) = ⟨u, v⟩ - ⟨u, ψ⟩ ⟨ψ, v⟩`. -/
def qgt {n : Type*} [Fintype n] (ψ u v : n → ℂ) : ℂ :=
  star u ⬝ᵥ v - (star u ⬝ᵥ ψ) * (star ψ ⬝ᵥ v)

section QGT

variable {n : Type*} [Fintype n]

/-- §8. This is `⟨u, (1 - P) v⟩` with the projection `P = |ψ⟩⟨ψ|`. -/
theorem qgt_projection [DecidableEq n] (ψ u v : n → ℂ) :
    qgt ψ u v = star u ⬝ᵥ ((1 - vecMulVec ψ (star ψ)) *ᵥ v) := by
  have h : vecMulVec ψ (star ψ) *ᵥ v = (star ψ ⬝ᵥ v) • ψ := by
    ext i
    simp only [Matrix.mulVec, vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [sub_mulVec, one_mulVec, dotProduct_sub, h, dotProduct_smul, smul_eq_mul, qgt]
  ring

/-- §8. `Q` is Hermitian, `Q(v, u) = conj Q(u, v)`: its real part is symmetric (a metric) and its
imaginary part antisymmetric (a 2-form). -/
theorem qgt_hermitian (ψ u v : n → ℂ) : qgt ψ v u = star (qgt ψ u v) := by
  simp only [qgt, star_sub, star_mul']
  rw [← Matrix.star_dotProduct, ← Matrix.star_dotProduct, ← Matrix.star_dotProduct]
  ring

/-- §8. For a unit vector `ψ`, the squared norm of `(1 - P) u = u - ⟨ψ, u⟩ ψ` is `Q(u, u)`: the
geometric potential `‖[P, ∇] ψ‖²` is a diagonal entry of the tensor. -/
theorem geometric_potential_norm (ψ u : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    star (u - (star ψ ⬝ᵥ u) • ψ) ⬝ᵥ (u - (star ψ ⬝ᵥ u) • ψ) = qgt ψ u u := by
  have h : star (star ψ ⬝ᵥ u) = star u ⬝ᵥ ψ := (Matrix.star_dotProduct u ψ).symm
  simp only [qgt, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hψ, h]
  ring

end QGT

/-- §8. `[P, ∇] φ = -(1 - P) ∇φ` in an algebra: if `P(s) X(s) = X(s)` along a path, then
`P' X = (1 - P) X'`. -/
theorem projection_commutator_derivative {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (P X : ℝ → A) (P' X' : A) (t : ℝ) (hPX : ∀ s, P s * X s = X s) (hP : HasDerivAt P P' t)
    (hX : HasDerivAt X X' t) : P' * X t = (1 - P t) * X' := by
  have h : HasDerivAt (fun s => P s * X s) (P' * X t + P t * X') t := hP.mul hX
  have h2 : (fun s => P s * X s) = X := funext hPX
  rw [h2] at h
  have h3 := h.unique hX
  rw [sub_mul, one_mul]
  exact eq_sub_of_add_eq h3

/-- §8, the qubit. On the sphere of directions the tensor of the state `spinUp` is
`Q_θθ = 1/4`, `Q_φφ = sin² θ / 4`, `Q_θφ = (i/4) sin θ`: the metric `g = Re Q` is one quarter of
the round metric `dθ² + sin² θ dφ²` (Fubini–Study). -/
theorem qgt_spin (θ φ : ℝ) :
    qgt (spinUp θ φ) (spinUpθ θ φ) (spinUpθ θ φ) = 1 / 4 ∧
    qgt (spinUp θ φ) (spinUpφ θ φ) (spinUpφ θ φ) = ((sin θ ^ 2 / 4 : ℝ) : ℂ) ∧
    qgt (spinUp θ φ) (spinUpθ θ φ) (spinUpφ θ φ) = ((sin θ / 4 : ℝ) : ℂ) * Complex.I := by
  obtain ⟨hc, hs, h1⟩ := half_angle θ
  have he := phase_mul φ
  have hsq : ((sin θ ^ 2 / 4 : ℝ) : ℂ) = ((sin θ : ℝ) : ℂ) ^ 2 / 4 := by
    simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
  have hq : ((sin θ / 4 : ℝ) : ℂ) = ((sin θ : ℝ) : ℂ) / 4 := by
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
  have h2c : (starRingEnd ℂ) (2 : ℂ) = 2 := by
    rw [← Complex.ofReal_ofNat, Complex.conj_ofReal]
  refine ⟨?_, ?_, ?_⟩
  · simp [qgt, spinUp, spinUpθ, dotProduct, Fin.sum_univ_two, conj_phase, h2c,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination (1 / 4 : ℂ) * h1
      + (((cos (θ / 2) : ℝ) : ℂ) ^ 2 / 4
          - ((sin (θ / 2) : ℝ) : ℂ) ^ 2 * ((cos (θ / 2) : ℝ) : ℂ) ^ 2 / 4
            * (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) - 1)) * he
  · rw [hsq, hs]
    simp [qgt, spinUp, spinUpφ, dotProduct, Fin.sum_univ_two, conj_phase, -Complex.ofReal_cos,
      -Complex.ofReal_sin]
    linear_combination
      (((sin (θ / 2) : ℝ) : ℂ) ^ 4
          * (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I)) ^ 2
        - ((sin (θ / 2) : ℝ) : ℂ) ^ 2
          * (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I))) * Complex.I_sq
      + (((sin (θ / 2) : ℝ) : ℂ) ^ 2 - ((sin (θ / 2) : ℝ) : ℂ) ^ 4
          * (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I) + 1)) * he
      - (((sin (θ / 2) : ℝ) : ℂ) ^ 2) * h1
  · rw [hq, hs]
    simp [qgt, spinUp, spinUpθ, spinUpφ, dotProduct, Fin.sum_univ_two, conj_phase, h2c,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
    linear_combination
      (Complex.I * ((sin (θ / 2) : ℝ) : ℂ) * ((cos (θ / 2) : ℝ) : ℂ) / 2
        - Complex.I * ((sin (θ / 2) : ℝ) : ℂ) ^ 3 * ((cos (θ / 2) : ℝ) : ℂ)
          * (Complex.exp (-(φ * Complex.I)) * Complex.exp (φ * Complex.I)) / 2) * he

/-- §8. The imaginary part is the Berry curvature: `Re Q_θφ = 0` and
`-2 Im Q_θφ = -(1/2) sin θ`, the value of `berry_curvature`. -/
theorem qgt_spin_curvature (θ φ : ℝ) :
    (qgt (spinUp θ φ) (spinUpθ θ φ) (spinUpφ θ φ)).re = 0 ∧
    -2 * (qgt (spinUp θ φ) (spinUpθ θ φ) (spinUpφ θ φ)).im = -(1 / 2) * sin θ := by
  rw [(qgt_spin θ φ).2.2]
  constructor
  · simp [-Complex.ofReal_sin]
  · simp [-Complex.ofReal_sin]
    ring

end QMAdiabatic
