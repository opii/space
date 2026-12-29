import Mathlib
import SpaceLean.Reflections
import SpaceLean.NormalForms
import SpaceLean.MatrixExp

/-!
# The concepts of quantum mechanics in finite dimension (lesson `qm_concepts`)

Every basic concept of Gustafson & Sigal, *Mathematical Concepts of Quantum Mechanics*, stated
where a computer can check it: on matrices, and where it costs nothing more, on any complex inner
product space.

* **Observables**: the Pauli matrices are Hermitian, traceless, square to one and do not commute;
  the mean of a symmetric operator is real; the mean of a Hermitian matrix is the sum of its
  eigenvalues weighted by Born's probabilities, which add up to one.
* **Uncertainty**: Robertson's inequality `|⟨[A, B]⟩| ≤ 2 ΔA ΔB` for symmetric operators on any
  complex inner product space (bounded or not), and with it for Hermitian matrices of any size.
* **Dynamics**: the norm is conserved along `ψ' = -iHψ`; the propagator `e^{-itH}` is a unitary
  group whose derivative at zero is `-iH`; the mean of `A` moves by `⟨i[H, A]⟩`, so an observable
  that commutes with `H` is conserved; Heisenberg's equation for `e^{itH} A e^{-itH}`.
* **Spin**: the density matrix `(1 + v·σ)/2` of a point `v` of the Bloch ball, its purity, and the
  Larmor precession `e^{-itσz}` as a rotation by `2t`, with `e^{-iπσz} = -1`.
* **Composite systems**: the partial trace, the reduced density matrix `C C*` of a pure state with
  the matrix of coefficients `C`, and the singlet, whose halves are completely mixed.
* **Ladders**: the trace of a commutator is zero, so `[a, a*] = 1` has no solution in matrices;
  the truncated ladder of four levels satisfies it on all levels but the last.

The spectral theorem itself is `NormalForms.spectral_hermitian`, the exponential as the solution of
a linear system is `MatrixExp.exp_solves` and `MatrixExp.exp_unique`, and the mirrors behind the
Pauli matrices are in `Reflections`.
-/

open Matrix Complex ComplexConjugate NormedSpace
open Reflections (σx σy σz dotσ)

namespace QMConcepts

set_option linter.unusedSectionVars false

/-! ## The Pauli matrices as observables -/

/-- The three Pauli matrices are Hermitian: they are observables. -/
theorem pauli_hermitian : σxᴴ = σx ∧ σyᴴ = σy ∧ σzᴴ = σz := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz, Matrix.conjTranspose_apply]

/-- The Pauli matrices have trace zero: the two outcomes `+1` and `-1` add up to nothing. -/
theorem pauli_trace : σx.trace = 0 ∧ σy.trace = 0 ∧ σz.trace = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [σx, σy, σz, Matrix.trace_fin_two]

/-- The Pauli matrices have determinant `-1`: each is a mirror. -/
theorem pauli_det : σx.det = -1 ∧ σy.det = -1 ∧ σz.det = -1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [σx, σy, σz, Matrix.det_fin_two]

/-- The commutators of the Pauli matrices: `[σx, σy] = 2iσz`, and cyclically. -/
theorem pauli_comm :
    σx * σy - σy * σx = (2 * I) • σz ∧ σy * σz - σz * σy = (2 * I) • σx ∧
      σz * σx - σx * σz = (2 * I) • σy := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [σx, σy, σz] <;> ring_nf <;> simp

/-- The eigenvectors of `σz`: "up" with the outcome `+1`, "down" with the outcome `-1`. -/
theorem pauli_eigen_z : σz *ᵥ ![1, 0] = ![1, 0] ∧ σz *ᵥ ![0, 1] = (-1 : ℂ) • ![0, 1] := by
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [σz]

/-- The eigenvectors of `σx`: the sum and the difference of "up" and "down". -/
theorem pauli_eigen_x : σx *ᵥ ![1, 1] = ![1, 1] ∧ σx *ᵥ ![1, -1] = (-1 : ℂ) • ![1, -1] := by
  refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [σx]

/-! ## Means, variances and Robertson's inequality on an inner product space -/

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped InnerProductSpace

/-- The mean `⟨ψ, Aψ⟩` of a symmetric operator is a real number. -/
theorem expect_real (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (ψ : E) : (⟪ψ, A ψ⟫_ℂ).im = 0 := by
  have h : conj ⟪ψ, A ψ⟫_ℂ = ⟪ψ, A ψ⟫_ℂ := by rw [inner_conj_symm, hA ψ ψ]
  exact Complex.conj_eq_iff_im.mp h

/-- In an eigenstate the mean is the eigenvalue. -/
theorem expect_eigen (A : E →ₗ[ℂ] E) (ψ : E) (hψ : ‖ψ‖ = 1) (a : ℂ) (h : A ψ = a • ψ) :
    ⟪ψ, A ψ⟫_ℂ = a := by
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]; simp

/-- The eigenvalues of a symmetric operator are real: an outcome of a measurement is a real
number. -/
theorem eigenvalue_real (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (ψ : E) (hψ : ‖ψ‖ = 1) (a : ℂ)
    (h : A ψ = a • ψ) : a.im = 0 := by
  rw [← expect_eigen A ψ hψ a h]; exact expect_real A hA ψ

/-- Eigenvectors of a symmetric operator with different eigenvalues are orthogonal. -/
theorem eigen_orthogonal (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (φ ψ : E) (a b : ℝ) (hab : a ≠ b)
    (hφ : A φ = (a : ℂ) • φ) (hψ : A ψ = (b : ℂ) • ψ) : ⟪φ, ψ⟫_ℂ = 0 := by
  have h := hA φ ψ
  rw [hφ, hψ, inner_smul_left, inner_smul_right, conj_ofReal] at h
  have h2 : ((a : ℂ) - b) * ⟪φ, ψ⟫_ℂ = 0 := by linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h3) hab
  · exact h3

/-- The variance is the squared length of `(A - ⟨A⟩)ψ`:
`‖Aψ - aψ‖² = ⟨ψ, A²ψ⟩ - a²` for `a = ⟨ψ, Aψ⟩` and a unit vector `ψ`. -/
theorem variance_eq (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (ψ : E) (hψ : ‖ψ‖ = 1) (a : ℝ)
    (ha : ⟪ψ, A ψ⟫_ℂ = a) : ‖A ψ - (a : ℂ) • ψ‖ ^ 2 = (⟪ψ, A (A ψ)⟫_ℂ).re - a ^ 2 := by
  have h1 : ⟪A ψ - (a : ℂ) • ψ, A ψ - (a : ℂ) • ψ⟫_ℂ = ⟪ψ, A (A ψ)⟫_ℂ - (a : ℂ) ^ 2 := by
    have h2 : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_ofReal,
      hA ψ ψ, hA ψ (A ψ), ha, h2]
    ring
  have h3 := congrArg Complex.re h1
  rw [inner_self_eq_norm_sq_to_K] at h3
  have h5 : (⟪ψ, A (A ψ)⟫_ℂ - (a : ℂ) ^ 2).re = (⟪ψ, A (A ψ)⟫_ℂ).re - a ^ 2 := by
    rw [Complex.sub_re]; norm_cast
  rw [h5] at h3
  rw [← h3]
  norm_cast

/-- A state has no spread exactly when it is an eigenstate: if `Aψ = aψ`, the vector
`(A - a)ψ` is zero. -/
theorem variance_eigen (A : E →ₗ[ℂ] E) (ψ : E) (a : ℂ) (h : A ψ = a • ψ) : ‖A ψ - a • ψ‖ = 0 := by
  rw [h, sub_self, norm_zero]

/-- **Robertson's inequality, with any two real shifts.** For symmetric operators `A`, `B` and any
real `a`, `b`: `|⟨ψ, [A, B]ψ⟩| ≤ 2 ‖(A - a)ψ‖ ‖(B - b)ψ‖`. The proof is the Cauchy–Schwarz
inequality for the two vectors `(A - a)ψ` and `(B - b)ψ`. No dimension and no boundedness is
assumed. -/
theorem robertson_shift (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric) (ψ : E)
    (a b : ℝ) :
    ‖⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ‖ ≤ 2 * ‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖ := by
  have key : ⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ =
      ⟪A ψ - (a : ℂ) • ψ, B ψ - (b : ℂ) • ψ⟫_ℂ - ⟪B ψ - (b : ℂ) • ψ, A ψ - (a : ℂ) • ψ⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_ofReal,
      ← hA ψ (B ψ), ← hB ψ (A ψ), hA ψ ψ, hB ψ ψ]
    ring
  rw [key]
  calc ‖⟪A ψ - (a : ℂ) • ψ, B ψ - (b : ℂ) • ψ⟫_ℂ - ⟪B ψ - (b : ℂ) • ψ, A ψ - (a : ℂ) • ψ⟫_ℂ‖
      ≤ ‖⟪A ψ - (a : ℂ) • ψ, B ψ - (b : ℂ) • ψ⟫_ℂ‖ + ‖⟪B ψ - (b : ℂ) • ψ, A ψ - (a : ℂ) • ψ⟫_ℂ‖ :=
        norm_sub_le _ _
    _ ≤ ‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖ + ‖B ψ - (b : ℂ) • ψ‖ * ‖A ψ - (a : ℂ) • ψ‖ :=
        add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = 2 * ‖A ψ - (a : ℂ) • ψ‖ * ‖B ψ - (b : ℂ) • ψ‖ := by ring

/-- **Robertson's inequality** (1929): `|⟨[A, B]⟩|² ≤ 4 Var A · Var B` for symmetric operators on
a complex inner product space and a unit vector `ψ`, with
`Var A = ⟨ψ, A²ψ⟩ - ⟨ψ, Aψ⟩²`. -/
theorem robertson (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (ψ : E) (hψ : ‖ψ‖ = 1) :
    ‖⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ‖ ^ 2 ≤
      4 * ((⟪ψ, A (A ψ)⟫_ℂ).re - (⟪ψ, A ψ⟫_ℂ).re ^ 2) *
        ((⟪ψ, B (B ψ)⟫_ℂ).re - (⟪ψ, B ψ⟫_ℂ).re ^ 2) := by
  have ha : ⟪ψ, A ψ⟫_ℂ = ((⟪ψ, A ψ⟫_ℂ).re : ℝ) :=
    Complex.ext (by simp) (by simpa using expect_real A hA ψ)
  have hb : ⟪ψ, B ψ⟫_ℂ = ((⟪ψ, B ψ⟫_ℂ).re : ℝ) :=
    Complex.ext (by simp) (by simpa using expect_real B hB ψ)
  rw [← variance_eq A hA ψ hψ _ ha, ← variance_eq B hB ψ hψ _ hb]
  have h := robertson_shift A B hA hB ψ (⟪ψ, A ψ⟫_ℂ).re (⟪ψ, B ψ⟫_ℂ).re
  have h0 : 0 ≤ ‖⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ‖ := norm_nonneg _
  calc ‖⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ‖ ^ 2
      ≤ (2 * ‖A ψ - ((⟪ψ, A ψ⟫_ℂ).re : ℂ) • ψ‖ * ‖B ψ - ((⟪ψ, B ψ⟫_ℂ).re : ℂ) • ψ‖) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = _ := by ring

/-! ## Dynamics on an inner product space -/

/-- **The norm is conserved.** If `ψ' = -iHψ` with `H` symmetric, then `‖ψ(t)‖ = ‖ψ(0)‖`: the
total probability stays one. -/
theorem norm_conserved (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (ψ : ℝ → E)
    (hψ : ∀ t, HasDerivAt ψ (-(I • H (ψ t))) t) (t : ℝ) : ‖ψ t‖ = ‖ψ 0‖ := by
  have hd : ∀ s, HasDerivAt (fun u => ⟪ψ u, ψ u⟫_ℂ) 0 s := by
    intro s
    have h := (hψ s).inner ℂ (hψ s)
    convert h using 1
    simp only [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right, conj_I,
      hH (ψ s) (ψ s)]
    ring
  have hc : ∀ s, (fun u => ⟪ψ u, ψ u⟫_ℂ) s = (fun u => ⟪ψ u, ψ u⟫_ℂ) 0 :=
    fun s => is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) s 0
  have h := hc t
  simp only [inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖ψ t‖ ^ 2 = ‖ψ 0‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- **The equation of motion of a mean** (Ehrenfest): along `ψ' = -iHψ` the mean of a bounded
operator `A` has the derivative `⟨ψ, i(HA - AH)ψ⟩`. -/
theorem ehrenfest (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (A : E →L[ℂ] E) (ψ : ℝ → E)
    (hψ : ∀ t, HasDerivAt ψ (-(I • H (ψ t))) t) (t : ℝ) :
    HasDerivAt (fun s => ⟪ψ s, A (ψ s)⟫_ℂ) ⟪ψ t, I • (H (A (ψ t)) - A (H (ψ t)))⟫_ℂ t := by
  have hA : HasDerivAt (fun s => A (ψ s)) (A (-(I • H (ψ t)))) t := by
    exact (A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hψ t)
  have h := (hψ t).inner ℂ hA
  convert h using 1
  simp only [map_neg, map_smul, inner_neg_left, inner_neg_right, inner_smul_left,
    inner_smul_right, inner_sub_right, conj_I, hH (ψ t) (A (ψ t))]
  ring

/-- **A conservation law.** If `A` commutes with `H`, its mean does not change along
`ψ' = -iHψ`. -/
theorem conserved_of_commute (H : E →ₗ[ℂ] E) (hH : H.IsSymmetric) (A : E →L[ℂ] E)
    (hAH : ∀ x, H (A x) = A (H x)) (ψ : ℝ → E)
    (hψ : ∀ t, HasDerivAt ψ (-(I • H (ψ t))) t) (t : ℝ) :
    ⟪ψ t, A (ψ t)⟫_ℂ = ⟪ψ 0, A (ψ 0)⟫_ℂ := by
  have hd : ∀ s, HasDerivAt (fun u => ⟪ψ u, A (ψ u)⟫_ℂ) 0 s := by
    intro s
    have h := ehrenfest H hH A ψ hψ s
    rwa [hAH, sub_self, smul_zero, inner_zero_right] at h
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- Energy is conserved: the mean of a bounded symmetric `H` is constant along its own flow. -/
theorem energy_conserved (H : E →L[ℂ] E) (hH : (H : E →ₗ[ℂ] E).IsSymmetric) (ψ : ℝ → E)
    (hψ : ∀ t, HasDerivAt ψ (-(I • H (ψ t))) t) (t : ℝ) :
    ⟪ψ t, H (ψ t)⟫_ℂ = ⟪ψ 0, H (ψ 0)⟫_ℂ :=
  conserved_of_commute (H : E →ₗ[ℂ] E) hH H (fun _ => rfl) ψ hψ t

end Hilbert

/-! ## Hermitian matrices: Born's rule -/

section Born
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The mean of the matrix `A` in the state `ψ`: `⟨ψ, Aψ⟩ = Σ ψ̄ᵢ Aᵢⱼ ψⱼ`. -/
def expect (A : Matrix n n ℂ) (ψ : n → ℂ) : ℂ := star ψ ⬝ᵥ A *ᵥ ψ

/-- The squared length of a vector is the sum of the squared moduli of its coordinates. -/
theorem star_dot_self (ψ : n → ℂ) : star ψ ⬝ᵥ ψ = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul']
  push_cast
  rfl

/-- The mean of the identity is the squared length of the state. -/
theorem expect_one (ψ : n → ℂ) : expect 1 ψ = star ψ ⬝ᵥ ψ := by
  simp [expect]

/-- The mean of a Hermitian matrix is real. -/
theorem expect_hermitian (A : Matrix n n ℂ) (hA : A.IsHermitian) (ψ : n → ℂ) :
    conj (expect A ψ) = expect A ψ := by
  have h : star (expect A ψ) = expect A ψ := by
    unfold expect
    rw [← star_dotProduct, star_mulVec, hA.eq, ← dotProduct_mulVec]
  exact h

/-- A change to an orthonormal basis keeps the squared length: `‖U*ψ‖² = ‖ψ‖²`. -/
theorem unitary_dot (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) (ψ : n → ℂ) :
    star (Uᴴ *ᵥ ψ) ⬝ᵥ (Uᴴ *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, hU,
    one_mulVec]

/-- **Born's probabilities add up to one.** If the columns of the unitary `U` are the eigenvectors
of an observable, the numbers `|⟨uᵢ, ψ⟩|²` add up to `‖ψ‖²`, which is `1` for a state. -/
theorem born_total (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) (ψ : n → ℂ) :
    ∑ i, ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  have h := unitary_dot U hU ψ
  rw [star_dot_self, star_dot_self] at h
  exact_mod_cast h

/-- **The mean is the sum of the outcomes weighted by Born's probabilities.** If
`A = U D U*` with `D` the diagonal matrix of the eigenvalues `d`, then
`⟨ψ, Aψ⟩ = Σ dᵢ |⟨uᵢ, ψ⟩|²`. -/
theorem expect_spectral (U : Matrix n n ℂ) (d : n → ℝ) (ψ : n → ℂ) :
    expect (U * diagonal (fun i => (d i : ℂ)) * Uᴴ) ψ =
      ((∑ i, d i * ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 : ℝ) : ℂ) := by
  have h : expect (U * diagonal (fun i => (d i : ℂ)) * Uᴴ) ψ =
      star (Uᴴ *ᵥ ψ) ⬝ᵥ (diagonal (fun i => (d i : ℂ)) *ᵥ (Uᴴ *ᵥ ψ)) := by
    unfold expect
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc]
  rw [h]
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, RCLike.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul' ((Uᴴ *ᵥ ψ) i)]
  ring

/-- Every Hermitian matrix has such a decomposition (the spectral theorem,
`NormalForms.spectral_hermitian`), so its mean in any state is a weighted sum of real
eigenvalues, with weights that add up to the squared length of the state. -/
theorem born_rule (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    ∃ (U : Matrix n n ℂ) (d : n → ℝ), U * Uᴴ = 1 ∧ ∀ ψ : n → ℂ,
      expect A ψ = ((∑ i, d i * ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 : ℝ) : ℂ) ∧
        ∑ i, ‖(Uᴴ *ᵥ ψ) i‖ ^ 2 = ∑ i, ‖ψ i‖ ^ 2 := by
  obtain ⟨U, hU, d, hd⟩ := NormalForms.spectral_hermitian A hA
  have hU' : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  refine ⟨U, d, hU', fun ψ => ⟨?_, born_total U hU' ψ⟩⟩
  rw [← expect_spectral U d ψ]
  congr 1

/-- The mean is a trace against the density matrix `|ψ⟩⟨ψ|`: `⟨ψ, Aψ⟩ = tr(A ρ)`. -/
theorem expect_eq_trace (A : Matrix n n ℂ) (ψ : n → ℂ) :
    (A * vecMulVec ψ (star ψ)).trace = expect A ψ := by
  simp only [expect, Matrix.trace, diag_apply, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
    Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The density matrix of a pure state has trace `‖ψ‖²`, so trace one for a state. -/
theorem pure_trace (ψ : n → ℂ) : (vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ ψ := by
  rw [trace_vecMulVec, dotProduct_comm]

/-- The density matrix of a pure state is a projection: `ρ² = ρ` when `‖ψ‖ = 1`. -/
theorem pure_idempotent (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    vecMulVec ψ (star ψ) * vecMulVec ψ (star ψ) = vecMulVec ψ (star ψ) := by
  rw [vecMulVec_mul_vecMulVec, hψ, one_smul]

/-- The density matrix of a pure state is Hermitian. -/
theorem pure_hermitian (ψ : n → ℂ) : (vecMulVec ψ (star ψ))ᴴ = vecMulVec ψ (star ψ) := by
  ext i j
  simp [vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]

/-- A phase does not change the density matrix: the state is the ray, not the vector. -/
theorem pure_phase (ψ : n → ℂ) (c : ℂ) (hc : conj c * c = 1) :
    vecMulVec (c • ψ) (star (c • ψ)) = vecMulVec ψ (star ψ) := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul',
    RCLike.star_def]
  linear_combination (ψ i * conj (ψ j)) * hc

/-- The inner product of `ℂⁿ` gives the same mean: `⟨ψ, Aψ⟩ = Σ ψ̄ᵢ Aᵢⱼ ψⱼ`. -/
theorem expect_eq_inner (A : Matrix n n ℂ) (ψ : n → ℂ) :
    inner ℂ (WithLp.toLp 2 ψ) (toEuclideanLin A (WithLp.toLp 2 ψ)) = expect A ψ := by
  rw [toLpLin_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl

/-- **Robertson's inequality for Hermitian matrices of any size**:
`|⟨[A, B]⟩|² ≤ 4 Var A · Var B` in every unit vector of `ℂⁿ`. -/
theorem robertson_matrix (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ : EuclideanSpace ℂ n) (hψ : ‖ψ‖ = 1) :
    ‖inner ℂ ψ (toEuclideanLin (A * B - B * A) ψ)‖ ^ 2 ≤
      4 * ((inner ℂ ψ (toEuclideanLin (A * A) ψ)).re - (inner ℂ ψ (toEuclideanLin A ψ)).re ^ 2) *
        ((inner ℂ ψ (toEuclideanLin (B * B) ψ)).re - (inner ℂ ψ (toEuclideanLin B ψ)).re ^ 2) := by
  have h := robertson (toEuclideanLin A) (toEuclideanLin B)
    (isSymmetric_toEuclideanLin_iff.mpr hA) (isSymmetric_toEuclideanLin_iff.mpr hB) ψ hψ
  simpa [map_sub, toLpLin_mul_same] using h

end Born

/-! ## The propagator of a Hermitian matrix -/

section Propagator
open scoped Matrix.Norms.Operator
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The propagator `U(t) = e^{-itH}` solves `U' = -iH U`. -/
theorem propagator_solves (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • ((-I) • H))) (((-I) • H) * exp (t • ((-I) • H))) t :=
  MatrixExp.exp_solves _ t

/-- The generator is read off at `t = 0`: `U'(0) = -iH` (Stone's theorem, the easy direction). -/
theorem propagator_generator (H : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => exp (s • ((-I) • H))) ((-I) • H) 0 := by
  simpa using propagator_solves H 0

/-- The group law `U(s + t) = U(s) U(t)`. -/
theorem propagator_group (H : Matrix n n ℂ) (s t : ℝ) :
    exp ((s + t) • ((-I) • H)) = exp (s • ((-I) • H)) * exp (t • ((-I) • H)) :=
  MatrixExp.exp_group _ s t

/-- The adjoint of the propagator of a Hermitian matrix is the propagator run backwards. -/
theorem propagator_adjoint (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    (exp (t • ((-I) • H)))ᴴ = exp ((-t) • ((-I) • H)) := by
  rw [← Matrix.exp_conjTranspose]
  congr 1
  rw [conjTranspose_smul, conjTranspose_smul, hH.eq]
  simp

/-- **The propagator of a Hermitian matrix is unitary**: `U(t) U(t)* = 1`. -/
theorem propagator_unitary (H : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    exp (t • ((-I) • H)) * (exp (t • ((-I) • H)))ᴴ = 1 := by
  rw [propagator_adjoint H hH]
  exact MatrixExp.exp_inverse _ t

/-- **Stone's theorem in finite dimension, the uniqueness half.** A differentiable family with
`Y' = -iH Y` and `Y(0) = 1` is the exponential. -/
theorem propagator_unique (H : Matrix n n ℂ) (Y : ℝ → Matrix n n ℂ)
    (hY : ∀ t, HasDerivAt Y (((-I) • H) * Y t) t) (h0 : Y 0 = 1) (t : ℝ) :
    Y t = exp (t • ((-I) • H)) :=
  MatrixExp.exp_unique _ Y hY h0 t

/-- **Heisenberg's equation.** The observable `A(t) = e^{itH} A e^{-itH}` satisfies
`A' = i(H A(t) - A(t) H)`. -/
theorem heisenberg (H A : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • (I • H)) * A * exp (s • (-(I • H))))
      (I • (H * (exp (t • (I • H)) * A * exp (t • (-(I • H)))) -
        (exp (t • (I • H)) * A * exp (t • (-(I • H)))) * H)) t := by
  have h1 : HasDerivAt (fun s : ℝ => exp (s • (I • H))) ((I • H) * exp (t • (I • H))) t :=
    hasDerivAt_exp_smul_const' _ t
  have h2 : HasDerivAt (fun s : ℝ => exp (s • (-(I • H))))
      (exp (t • (-(I • H))) * (-(I • H))) t := hasDerivAt_exp_smul_const _ t
  have h : HasDerivAt (fun s : ℝ => exp (s • (I • H)) * A * exp (s • (-(I • H))))
      ((I • H) * exp (t • (I • H)) * A * exp (t • (-(I • H))) +
        exp (t • (I • H)) * A * (exp (t • (-(I • H))) * (-(I • H)))) t := (h1.mul_const A).mul h2
  refine h.congr_deriv ?_
  simp only [smul_mul_assoc, mul_smul_comm, mul_neg, smul_sub, Matrix.mul_assoc]
  abel

/-- If `A` commutes with `H`, the Heisenberg observable does not move:
`e^{itH} A e^{-itH} = A`. -/
theorem heisenberg_commute (H A : Matrix n n ℂ) (hAH : H * A = A * H) (t : ℝ) :
    exp (t • (I • H)) * A * exp (t • (-(I • H))) = A := by
  have hc : Commute (t • (I • H)) A := by
    change (t • (I • H)) * A = A * (t • (I • H))
    simp [hAH]
  have h : exp (t • (I • H)) * A = A * exp (t • (I • H)) := (hc.exp_left).eq
  rw [h, Matrix.mul_assoc]
  have h2 : exp (t • (I • H)) * exp (t • (-(I • H))) = 1 := by
    have h3 : t • (-(I • H)) = (-t) • (I • H) := by simp
    rw [h3]
    exact MatrixExp.exp_inverse (I • H) t
  rw [h2, Matrix.mul_one]

end Propagator

/-! ## The qubit: the Bloch ball and the Larmor precession -/

/-- The density matrix of the point `v` of the Bloch ball: `ρ = (1 + v·σ)/2`. -/
noncomputable def bloch (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + dotσ v)

/-- `v·σ` written out: `[[v₃, v₁ - iv₂], [v₁ + iv₂, -v₃]]`. -/
theorem dotσ_eq (v : Fin 3 → ℝ) :
    dotσ v = !![(v 2 : ℂ), v 0 - v 1 * I; v 0 + v 1 * I, -v 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dotσ, σx, σy, σz]; ring

/-- The density matrix of a qubit written out. -/
theorem bloch_eq (v : Fin 3 → ℝ) :
    bloch v = !![(1 + (v 2 : ℂ)) / 2, (v 0 - v 1 * I) / 2; (v 0 + v 1 * I) / 2, (1 - v 2) / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bloch, dotσ_eq] <;> ring

/-- `ρ = (1 + v·σ)/2` has trace one. -/
theorem bloch_trace (v : Fin 3 → ℝ) : (bloch v).trace = 1 := by
  rw [bloch_eq]
  simp [Matrix.trace_fin_two]
  ring

/-- `ρ = (1 + v·σ)/2` is Hermitian. -/
theorem bloch_hermitian (v : Fin 3 → ℝ) : (bloch v)ᴴ = bloch v := by
  rw [bloch_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]; ring

/-- **The Bloch vector is the vector of the three means**: `tr(ρσx) = v₁`, `tr(ρσy) = v₂`,
`tr(ρσz) = v₃`. -/
theorem bloch_expect (v : Fin 3 → ℝ) :
    (bloch v * σx).trace = v 0 ∧ (bloch v * σy).trace = v 1 ∧ (bloch v * σz).trace = v 2 := by
  rw [bloch_eq]
  refine ⟨?_, ?_, ?_⟩
  · simp [σx, Matrix.trace_fin_two]
    ring
  · simp [σy, Matrix.trace_fin_two]
    linear_combination (-(v 1 : ℂ)) * Complex.I_sq
  · simp [σz, Matrix.trace_fin_two]
    ring

/-- The purity of a qubit: `tr ρ² = (1 + |v|²)/2`. -/
theorem bloch_purity (v : Fin 3 → ℝ) :
    (bloch v * bloch v).trace = (1 + ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 : ℝ) : ℂ)) / 2 := by
  rw [bloch_eq]
  simp [Matrix.trace_fin_two]
  linear_combination (-(v 1 : ℂ) ^ 2 / 2) * Complex.I_sq

/-- The determinant of a qubit state: `det ρ = (1 - |v|²)/4`, so `ρ ≥ 0` exactly on the ball. -/
theorem bloch_det (v : Fin 3 → ℝ) :
    (bloch v).det = (1 - ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 : ℝ) : ℂ)) / 4 := by
  rw [bloch_eq]
  simp [Matrix.det_fin_two]
  linear_combination ((v 1 : ℂ) ^ 2 / 4) * Complex.I_sq

/-- On the sphere `|v| = 1` the state is pure: `ρ² = ρ`. -/
theorem bloch_pure (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    bloch v * bloch v = bloch v := by
  have hc : ((v 0 : ℂ)) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hv
  rw [bloch_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination (1 / 4 : ℂ) * hc - ((v 1 : ℂ) ^ 2 / 4) * Complex.I_sq
  · ring
  · ring
  · linear_combination (1 / 4 : ℂ) * hc - ((v 1 : ℂ) ^ 2 / 4) * Complex.I_sq

/-- The Bloch sphere with abstract cosines and sines. -/
theorem bloch_state_aux (ca sa cp sp : ℝ) (ha : ca ^ 2 + sa ^ 2 = 1) (hp : cp ^ 2 + sp ^ 2 = 1) :
    vecMulVec ![(ca : ℂ), (cp + sp * I) * sa] (star ![(ca : ℂ), (cp + sp * I) * sa]) =
      bloch ![2 * sa * ca * cp, 2 * sa * ca * sp, 2 * ca ^ 2 - 1] := by
  have ha' : (ca : ℂ) ^ 2 + (sa : ℂ) ^ 2 = 1 := by exact_mod_cast ha
  have hp' : (cp : ℂ) ^ 2 + (sp : ℂ) ^ 2 = 1 := by exact_mod_cast hp
  rw [bloch_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
  · ring
  · ring
  · ring
  · linear_combination (sa : ℂ) ^ 2 * hp' + ha' - ((sa : ℂ) ^ 2 * (sp : ℂ) ^ 2) * Complex.I_sq

/-- **The Bloch sphere.** The state `ψ = (cos α, e^{iφ} sin α)` has the density matrix of the
point with the polar angle `2α` and the azimuth `φ`. -/
theorem bloch_state (α φ : ℝ) :
    vecMulVec ![(Real.cos α : ℂ), (Real.cos φ + Real.sin φ * I) * Real.sin α]
        (star ![(Real.cos α : ℂ), (Real.cos φ + Real.sin φ * I) * Real.sin α]) =
      bloch ![Real.sin (2 * α) * Real.cos φ, Real.sin (2 * α) * Real.sin φ, Real.cos (2 * α)] := by
  rw [Real.sin_two_mul, Real.cos_two_mul]
  exact bloch_state_aux _ _ _ _ (Real.cos_sq_add_sin_sq α) (Real.cos_sq_add_sin_sq φ)

/-- Born's rule for a qubit: the probability of "up" along `z` is `(1 + v₃)/2`. -/
theorem bloch_prob_up (v : Fin 3 → ℝ) :
    (bloch v * ((1 / 2 : ℂ) • (1 + σz))).trace = (1 + (v 2 : ℂ)) / 2 := by
  obtain ⟨-, -, hz⟩ := bloch_expect v
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_add,
    bloch_trace, hz, smul_eq_mul]
  ring

/-- The variance of `σx` and of `σy` in a qubit state: `1 - v₁²` and `1 - v₂²`. -/
theorem bloch_variance (v : Fin 3 → ℝ) :
    (bloch v * (σx * σx)).trace - (bloch v * σx).trace ^ 2 = 1 - (v 0 : ℂ) ^ 2 ∧
      (bloch v * (σy * σy)).trace - (bloch v * σy).trace ^ 2 = 1 - (v 1 : ℂ) ^ 2 := by
  obtain ⟨hx, hy, -⟩ := bloch_expect v
  obtain ⟨sx, sy, -⟩ := Reflections.pauli_sq
  rw [hx, hy, sx, sy, Matrix.mul_one, bloch_trace]
  exact ⟨rfl, rfl⟩

/-- The mean of the commutator `[σx, σy] = 2iσz` in a qubit state: `2i v₃`. -/
theorem bloch_commutator (v : Fin 3 → ℝ) :
    (bloch v * (σx * σy - σy * σx)).trace = 2 * I * v 2 := by
  obtain ⟨h, -, -⟩ := pauli_comm
  obtain ⟨-, -, hz⟩ := bloch_expect v
  rw [h, Matrix.mul_smul, Matrix.trace_smul, hz, smul_eq_mul]

/-- **Robertson's inequality for the Pauli matrices**, seen on the Bloch ball:
`v₃² ≤ (1 - v₁²)(1 - v₂²)` whenever `|v| ≤ 1`. -/
theorem pauli_uncertainty (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1) :
    v 2 ^ 2 ≤ (1 - v 0 ^ 2) * (1 - v 1 ^ 2) := by
  nlinarith [mul_nonneg (sq_nonneg (v 0)) (sq_nonneg (v 1))]

/-- On the Bloch sphere the two sides differ by `v₁² v₂²`: equality holds exactly on the two
great circles `v₁ = 0` and `v₂ = 0`. -/
theorem pauli_uncertainty_gap (v : Fin 3 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1) :
    (1 - v 0 ^ 2) * (1 - v 1 ^ 2) - v 2 ^ 2 = v 0 ^ 2 * v 1 ^ 2 := by
  linear_combination -hv

/-- The matrix of the Larmor precession, `diag(e^{-it}, e^{it})`. -/
noncomputable def larmorU (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Real.cos t - Real.sin t * I, 0; 0, Real.cos t + Real.sin t * I]

open scoped Matrix.Norms.Operator in
/-- The propagator of `H = σz`: `e^{-itσz} = cos t - i sin t σz = diag(e^{-it}, e^{it})`
(by `MatrixExp.exp_involution`). -/
theorem larmor_exp (t : ℝ) : exp (t • ((-I) • σz)) = larmorU t := by
  rw [MatrixExp.exp_involution σz Reflections.pauli_sq.2.2 t]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σz, larmorU]; ring

/-- The matrix `diag(c - is, c + is)` with `c² + s² = 1` is unitary. -/
theorem larmor_unitary_aux (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (!![(c : ℂ) - s * I, 0; 0, c + s * I] : Matrix (Fin 2) (Fin 2) ℂ) *
      (!![(c : ℂ) - s * I, 0; 0, c + s * I])ᴴ = 1 := by
  have h' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    linear_combination h' - (s : ℂ) ^ 2 * Complex.I_sq

/-- Conjugation by `diag(c - is, c + is)` with abstract `c² + s² = 1`. -/
theorem larmor_aux (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (v : Fin 3 → ℝ) :
    (!![(c : ℂ) - s * I, 0; 0, c + s * I] : Matrix (Fin 2) (Fin 2) ℂ) * dotσ v *
      (!![(c : ℂ) - s * I, 0; 0, c + s * I])ᴴ =
      dotσ ![(2 * c ^ 2 - 1) * v 0 - 2 * s * c * v 1, 2 * s * c * v 0 + (2 * c ^ 2 - 1) * v 1,
        v 2] := by
  have h' : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [dotσ_eq, dotσ_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · linear_combination (v 2 : ℂ) * h' - ((v 2 : ℂ) * (s : ℂ) ^ 2) * Complex.I_sq
  · linear_combination (-((v 0 : ℂ) - v 1 * I)) * h' +
      (((v 0 : ℂ) - v 1 * I) * (s : ℂ) ^ 2 + 2 * s * c * v 1) * Complex.I_sq
  · linear_combination (-((v 0 : ℂ) + v 1 * I)) * h' +
      (((v 0 : ℂ) + v 1 * I) * (s : ℂ) ^ 2 + 2 * s * c * v 1) * Complex.I_sq
  · linear_combination (v 2 : ℂ) * h' - ((v 2 : ℂ) * (s : ℂ) ^ 2) * Complex.I_sq

/-- The Larmor matrix is unitary. -/
theorem larmor_unitary (t : ℝ) : larmorU t * (larmorU t)ᴴ = 1 :=
  larmor_unitary_aux _ _ (Real.cos_sq_add_sin_sq t)

/-- **Larmor precession.** Conjugation by `e^{-itσz}` turns the Bloch vector about the `z` axis
by the angle `2t`. -/
theorem larmor_precession (t : ℝ) (v : Fin 3 → ℝ) :
    larmorU t * dotσ v * (larmorU t)ᴴ =
      dotσ ![Real.cos (2 * t) * v 0 - Real.sin (2 * t) * v 1,
        Real.sin (2 * t) * v 0 + Real.cos (2 * t) * v 1, v 2] := by
  rw [Real.sin_two_mul, Real.cos_two_mul]
  exact larmor_aux _ _ (Real.cos_sq_add_sin_sq t) v

/-- The same for the density matrix: the state `(1 + v·σ)/2` moves to the turned point. -/
theorem larmor_bloch (t : ℝ) (v : Fin 3 → ℝ) :
    larmorU t * bloch v * (larmorU t)ᴴ =
      bloch ![Real.cos (2 * t) * v 0 - Real.sin (2 * t) * v 1,
        Real.sin (2 * t) * v 0 + Real.cos (2 * t) * v 1, v 2] := by
  unfold bloch
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    larmor_unitary, larmor_precession]

/-- **A full turn is `-1`.** At `t = π` the Bloch vector has turned by `2π` and the matrix is
`-1`: the spinor changes sign. -/
theorem larmor_full_turn : larmorU Real.pi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [larmorU]

/-- `U` and `-U` turn the Bloch vector in the same way: the map from `SU(2)` to the rotations is
two-to-one. -/
theorem two_to_one (U A : Matrix (Fin 2) (Fin 2) ℂ) : (-U) * A * (-U)ᴴ = U * A * Uᴴ := by
  simp

/-! ## Composite systems: the partial trace -/

section Composite
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- The partial trace over the second factor: `(tr₂ ρ)ᵢⱼ = Σₗ ρ_{(i,l),(j,l)}`. -/
def ptrace (ρ : Matrix (m × k) (m × k) ℂ) : Matrix m m ℂ := fun i j => ∑ l, ρ (i, l) (j, l)

/-- The partial trace keeps the trace. -/
theorem trace_ptrace (ρ : Matrix (m × k) (m × k) ℂ) : (ptrace ρ).trace = ρ.trace := by
  simp [ptrace, Matrix.trace, Fintype.sum_prod_type]

/-- The partial trace of a product: `tr₂(A ⊗ B) = (tr B) A`. -/
theorem ptrace_kronecker (A : Matrix m m ℂ) (B : Matrix k k ℂ) :
    ptrace (kroneckerMap (· * ·) A B) = B.trace • A := by
  ext i j
  simp [ptrace, Matrix.trace, Finset.mul_sum, mul_comm]

/-- **The defining property of the reduced state**: for an observable `A` of the first part,
`tr(ρ (A ⊗ 1)) = tr((tr₂ ρ) A)`. -/
theorem ptrace_expect (ρ : Matrix (m × k) (m × k) ℂ) (A : Matrix m m ℂ) :
    (ρ * kroneckerMap (· * ·) A (1 : Matrix k k ℂ)).trace = (ptrace ρ * A).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, ptrace, Fintype.sum_prod_type,
    kroneckerMap_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  simp [Matrix.one_apply]

/-- **The reduced state of a pure state.** If `ψ(i, l) = C i l`, the reduced density matrix of
the first part is `C C*`. -/
theorem ptrace_pure (C : Matrix m k ℂ) :
    ptrace (vecMulVec (fun p : m × k => C p.1 p.2) (star fun p : m × k => C p.1 p.2)) =
      C * Cᴴ := by
  ext i j
  simp [ptrace, vecMulVec_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- A product state `ψ(i, l) = aᵢ bₗ` has a reduced state proportional to `|a⟩⟨a|`. -/
theorem ptrace_product (a : m → ℂ) (b : k → ℂ) :
    ptrace (vecMulVec (fun p : m × k => a p.1 * b p.2) (star fun p : m × k => a p.1 * b p.2)) =
      (b ⬝ᵥ star b : ℂ) • vecMulVec a (star a) := by
  ext i j
  simp only [ptrace, vecMulVec_apply, Pi.star_apply, star_mul', Matrix.smul_apply, smul_eq_mul,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

end Composite

/-- The coefficients of the singlet, up to the factor `1/√2`: `ψ = (|01⟩ - |10⟩)/√2`. -/
def singletC : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]

/-- The density matrix of the singlet on `ℂ² ⊗ ℂ²`. -/
noncomputable def singlet : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 2 : ℂ) • vecMulVec (fun p : Fin 2 × Fin 2 => singletC p.1 p.2)
    (star fun p : Fin 2 × Fin 2 => singletC p.1 p.2)

/-- The singlet is a state: its density matrix has trace one. -/
theorem singlet_trace : singlet.trace = 1 := by
  simp [singlet, Matrix.trace, Fintype.sum_prod_type, vecMulVec_apply, singletC]
  norm_num

/-- **Each half of the singlet is completely mixed**: the reduced density matrix is `½·1`. -/
theorem singlet_reduced : ptrace singlet = (1 / 2 : ℂ) • 1 := by
  have h : ptrace singlet = (1 / 2 : ℂ) • (singletC * singletCᴴ) := by
    rw [← ptrace_pure]
    ext i j
    simp [ptrace, singlet]
    ring
  rw [h]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [singletC, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- The purity of one half of the singlet is `½`, the least possible for a qubit. -/
theorem singlet_purity : (ptrace singlet * ptrace singlet).trace = 1 / 2 := by
  rw [singlet_reduced]
  simp

/-- The reduced state of the singlet is the centre of the Bloch ball. -/
theorem singlet_bloch : ptrace singlet = bloch ![0, 0, 0] := by
  rw [singlet_reduced]
  simp [bloch, dotσ]

/-- **The singlet is entangled**: its coefficients are not a product `aᵢ bₗ`. -/
theorem singlet_entangled : ¬ ∃ a b : Fin 2 → ℂ, ∀ i l, singletC i l = a i * b l := by
  rintro ⟨a, b, h⟩
  have h00 := h 0 0
  have h01 := h 0 1
  have h10 := h 1 0
  simp [singletC] at h00 h01 h10
  rcases h00 with h0 | h0
  · rw [h0] at h01; simp at h01
  · rw [h0] at h10; simp at h10

/-- **Perfect anticorrelation**: in the singlet the mean of `σz ⊗ σz` is `-1`. -/
theorem singlet_zz : (singlet * kroneckerMap (· * ·) σz σz).trace = -1 := by
  simp [singlet, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, vecMulVec_apply,
    singletC, σz]
  norm_num

/-- The same along `x`: the mean of `σx ⊗ σx` in the singlet is `-1`. -/
theorem singlet_xx : (singlet * kroneckerMap (· * ·) σx σx).trace = -1 := by
  simp [singlet, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, vecMulVec_apply,
    singletC, σx]
  norm_num

/-! ## Ladder operators and the trace -/

section Ladder
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of a commutator is zero. -/
theorem trace_commutator (A B : Matrix n n ℂ) : (A * B - B * A).trace = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- **No canonical commutation relation in finite dimension.** There are no matrices with
`A B - B A = 1`: the left side has trace `0`, the right side the dimension. -/
theorem no_ccr [Nonempty n] (A B : Matrix n n ℂ) : A * B - B * A ≠ 1 := by
  intro h
  have h1 := trace_commutator A B
  rw [h, Matrix.trace_one] at h1
  have h2 : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact h2 h1

/-- The same for position and momentum: no matrices with `[X, P] = iħ`, `ħ ≠ 0`. -/
theorem no_heisenberg [Nonempty n] (X P : Matrix n n ℂ) (ħ : ℂ) (hħ : ħ ≠ 0) :
    X * P - P * X ≠ (I * ħ) • 1 := by
  intro h
  have h1 := trace_commutator X P
  rw [h, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at h1
  have h2 : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_ne_zero (mul_ne_zero I_ne_zero hħ) h2 h1

end Ladder

/-- The lowering matrix of the oscillator cut to four levels:
`a e₁ = e₀`, `a e₂ = √2 e₁`, `a e₃ = √3 e₂`. -/
noncomputable def lower4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 0, 0, √2, 0; 0, 0, 0, √3; 0, 0, 0, 0]

/-- The raising matrix, the transpose of the lowering one. -/
noncomputable def raise4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 1, 0, 0, 0; 0, √2, 0, 0; 0, 0, √3, 0]

/-- The raising matrix is the adjoint (here: the transpose) of the lowering matrix. -/
theorem raise4_eq : lower4ᵀ = raise4 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The number matrix `a* a = diag(0, 1, 2, 3)`. -/
theorem ladder_number :
    raise4 * lower4 = !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 2, 0; 0, 0, 0, 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower4, raise4, Matrix.mul_apply, Fin.sum_univ_four]

/-- **The truncated commutator**: `a a* - a* a = diag(1, 1, 1, -3)`. It is the identity on the
first three levels; the last entry is what makes the trace zero. -/
theorem ladder_commutator :
    lower4 * raise4 - raise4 * lower4 = !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower4, raise4] <;> norm_num

/-- The number matrix counts the steps exactly, even after the cut: `[N, a] = -a`. -/
theorem ladder_step :
    (raise4 * lower4) * lower4 - lower4 * (raise4 * lower4) = -lower4 := by
  rw [ladder_number]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower4] <;> ring

/-- The cut ladder ends: four steps down give zero. -/
theorem ladder_nilpotent : lower4 * lower4 * lower4 * lower4 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lower4, Matrix.mul_apply, Fin.sum_univ_four]

/-- The energy `H = a* a + ½` of the cut oscillator has the levels `½, 3/2, 5/2, 7/2`. -/
theorem ladder_energy :
    raise4 * lower4 + (1 / 2 : ℝ) • 1 =
      !![1 / 2, 0, 0, 0; 0, 3 / 2, 0, 0; 0, 0, 5 / 2, 0; 0, 0, 0, 7 / 2] := by
  rw [ladder_number]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- The square of the position matrix `x = (a + a*)/√2` of the cut oscillator has the diagonal
`½, 3/2, 5/2, 3/2`: the first three entries are the exact `n + ½`, the last one feels the cut. -/
theorem ladder_x_sq_diag :
    ((lower4 + raise4) * (lower4 + raise4)) 0 0 = 2 * (1 / 2) ∧
      ((lower4 + raise4) * (lower4 + raise4)) 1 1 = 2 * (3 / 2) ∧
      ((lower4 + raise4) * (lower4 + raise4)) 2 2 = 2 * (5 / 2) ∧
      ((lower4 + raise4) * (lower4 + raise4)) 3 3 = 2 * (3 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [lower4, raise4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

end QMConcepts
