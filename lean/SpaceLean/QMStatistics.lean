import Mathlib
import SpaceLean.Reflections
import SpaceLean.NormalForms
import SpaceLean.MatrixExp
import SpaceLean.QMConcepts

/-!
# Quantum statistics and open systems in finite dimension (lesson `qm_statistics_open_systems`)

The statements of Gustafson & Sigal, book chapters 18–19, that a computer can check on matrices
and on explicit functions.

* **Density matrices** (§1): mixtures, convexity, purity at most one, the Bloch ball as the set of
  positive matrices, unitary conjugation, the von Neumann equation and its stationary states.
* **Gibbs states** (§2): the thermal qubit and its limits, the free energy `-T ln Z` of a finite
  spectrum, the variational principle `F(q) = F(T) + T·S(q, p)` with `S(q, p) ≥ 0` for
  probability vectors (density matrices that commute with `H`), the Liouville operator.
* **Semiclassics and self-consistent fields** (§3): the Wigner function at the origin, the
  Fermi–Dirac and Bose–Einstein functions and their inverses.
* **Open systems** (§4–§5): the partial trace, Kraus maps, the transpose as a positive map that
  is not completely positive, the Stinespring isometry, three channels of a qubit.
* **Lindblad's equation** (§6–§7): the generator, its dual, the dissipation function, the qubit
  that dephases and the qubit that thermalizes.

Not here, because Mathlib has no such objects yet: trace-class operators on a Hilbert space, the
von Neumann entropy of a matrix and its monotonicity (Lindblad's H-theorem), Kraus's and
Stinespring's theorems as equivalences, the semiclassical limit of the Wigner transform.
-/

open Matrix Complex ComplexConjugate NormedSpace
open Reflections (σx σy σz dotσ)
open QMConcepts (bloch ptrace)
open scoped ComplexOrder

namespace QMStatistics

/-! ## §1 Density matrices -/

section States
variable {n : Type*} [Fintype n]

/-- §1.A. The mean in a mixture has no interference terms:
`tr(A Σ pᵢ |ψᵢ⟩⟨ψᵢ|) = Σ pᵢ ⟨ψᵢ, Aψᵢ⟩`. -/
theorem mixture_expect [DecidableEq n] {ι : Type*} [Fintype ι] (p : ι → ℝ) (ψ : ι → n → ℂ)
    (A : Matrix n n ℂ) :
    (A * ∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i))).trace =
      ∑ i, (p i : ℂ) * QMConcepts.expect A (ψ i) := by
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    QMConcepts.expect_eq_trace]

/-- §1.B. A mixture of unit vectors with weights that add up to one has trace one. -/
theorem mixture_trace [DecidableEq n] {ι : Type*} [Fintype ι] (p : ι → ℝ) (ψ : ι → n → ℂ)
    (hψ : ∀ i, star (ψ i) ⬝ᵥ ψ i = 1) (hp : ∑ i, p i = 1) :
    (∑ i, (p i : ℂ) • vecMulVec (ψ i) (star (ψ i))).trace = 1 := by
  simp only [Matrix.trace_sum, Matrix.trace_smul, QMConcepts.pure_trace, hψ, smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sum, hp, Complex.ofReal_one]

omit [Fintype n] in
/-- §1.B. A mixture with nonnegative weights is a positive semidefinite matrix. -/
theorem mixture_posSemidef {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (ψ : ι → n → ℂ) :
    (∑ i, (p i) • vecMulVec (ψ i) (star (ψ i))).PosSemidef :=
  posSemidef_sum _ fun i _ => (posSemidef_vecMulVec_self_star (ψ i)).smul (hp i)

/-- §0, §1.B. Density matrices form a convex set: a mixture of two positive semidefinite matrices
of trace one is again one. -/
theorem convex_state (ρ₁ ρ₂ : Matrix n n ℂ) (h₁ : ρ₁.PosSemidef) (h₂ : ρ₂.PosSemidef)
    (t₁ : ρ₁.trace = 1) (t₂ : ρ₂.trace = 1) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (p • ρ₁ + (1 - p) • ρ₂).PosSemidef ∧ (p • ρ₁ + (1 - p) • ρ₂).trace = 1 := by
  refine ⟨(h₁.smul hp0).add (h₂.smul (by linarith)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, t₁, t₂]
  simp

/-- §1.B. **The purity is at most one**: `tr ρ² ≤ 1` for every positive semidefinite matrix of
trace one. The proof is the lesson's: `tr ρ² = Σ λⱼ²` with `0 ≤ λⱼ ≤ 1`. -/
theorem purity_le_one [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    (ρ * ρ).trace.re ≤ 1 := by
  obtain ⟨U, hU, d, hd⟩ := NormalForms.spectral_hermitian ρ hρ.1
  have hUU : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  have hD : diagonal (fun i => (d i : ℂ)) = star U * ρ * U := by
    rw [hd]
    simp only [Matrix.mul_assoc, hUU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  have hpos : (diagonal (fun i => (d i : ℂ))).PosSemidef := by
    rw [hD]
    exact hρ.conjTranspose_mul_mul_same U
  have hd0 : ∀ i, 0 ≤ d i := fun i => by
    have h := hpos.diag_nonneg (i := i)
    simpa using h
  have htr : ∑ i, d i = 1 := by
    have h : ρ.trace = ((∑ i, d i : ℝ) : ℂ) := by
      rw [hd, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
      push_cast
      rfl
    rw [ht] at h
    exact_mod_cast h.symm
  have hsq : (ρ * ρ).trace = ((∑ i, d i ^ 2 : ℝ) : ℂ) := by
    have h2 : ρ * ρ = U * diagonal (fun i => ((d i : ℂ)) ^ 2) * star U := by
      conv_lhs => rw [hd]
      have : U * diagonal (fun i => (d i : ℂ)) * star U *
          (U * diagonal (fun i => (d i : ℂ)) * star U) =
          U * (diagonal (fun i => (d i : ℂ)) * (star U * U) * diagonal (fun i => (d i : ℂ)))
            * star U := by
        simp only [Matrix.mul_assoc]
      rw [this, hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      congr 2
      simp only [sq]
    rw [h2, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal]
    push_cast
    rfl
  rw [hsq, Complex.ofReal_re, ← htr]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : d i ≤ 1 := by
    rw [← htr]
    exact Finset.single_le_sum (fun j _ => hd0 j) (Finset.mem_univ i)
  nlinarith [hd0 i]

/-- §1.D. Unitary conjugation keeps the trace. -/
theorem conj_trace [DecidableEq n] (U ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    (U * ρ * Uᴴ).trace = ρ.trace := by
  rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- §1.D. Conjugation keeps hermiticity. -/
theorem conj_hermitian (U ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) : (U * ρ * Uᴴ).IsHermitian :=
  isHermitian_mul_mul_conjTranspose U hρ

/-- §1.D, §8.A. Conjugation keeps positivity (the propagator argument; Mathlib's
`Matrix.PosSemidef.mul_mul_conjTranspose_same`). -/
theorem conj_posSemidef (U ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) : (U * ρ * Uᴴ).PosSemidef :=
  hρ.mul_mul_conjTranspose_same U

/-- §1.D. Unitary conjugation keeps the purity `tr ρ²`: a closed system never turns a pure state
into a mixed one. -/
theorem conj_purity [DecidableEq n] (U ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    ((U * ρ * Uᴴ) * (U * ρ * Uᴴ)).trace = (ρ * ρ).trace := by
  have h : (U * ρ * Uᴴ) * (U * ρ * Uᴴ) = U * (ρ * ρ) * Uᴴ := by
    calc (U * ρ * Uᴴ) * (U * ρ * Uᴴ) = U * ρ * (Uᴴ * U) * ρ * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (ρ * ρ) * Uᴴ := by rw [hU]; simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [h, conj_trace _ _ hU]

/-- §1.D. Unitary conjugation keeps all eigenvalues: the characteristic polynomial of `U ρ U*`
is that of `ρ`. -/
theorem conj_charpoly [DecidableEq n] (U ρ : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    (U * ρ * Uᴴ).charpoly = ρ.charpoly := by
  rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- §1.D. The Schrödinger and the Heisenberg picture give the same means:
`tr((U* A U) ρ) = tr(A (U ρ U*))`. -/
theorem heisenberg_duality (U A ρ : Matrix n n ℂ) :
    (Uᴴ * A * U * ρ).trace = (A * (U * ρ * Uᴴ)).trace := by
  rw [Matrix.mul_assoc Uᴴ, Matrix.mul_assoc Uᴴ, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- §1.D. The right-hand side of the von Neumann equation has trace zero. -/
theorem vonNeumann_trace [DecidableEq n] (H ρ : Matrix n n ℂ) :
    ((-I) • (H * ρ - ρ * H)).trace = 0 := by
  rw [Matrix.trace_smul, QMConcepts.trace_commutator, smul_zero]

/-- §1.D. The right-hand side of the von Neumann equation is Hermitian when `H` and `ρ` are. -/
theorem vonNeumann_hermitian (H ρ : Matrix n n ℂ) (hH : H.IsHermitian) (hρ : ρ.IsHermitian) :
    ((-I) • (H * ρ - ρ * H)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH.eq, hρ.eq]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg]
  rw [neg_smul, ← smul_neg, neg_sub]

open scoped Matrix.Norms.Operator in
/-- §1.D. **The flow solves the von Neumann equation** (`ħ = 1`): `ρ(t) = e^{-itH} ρ₀ e^{itH}`
has the derivative `-i[H, ρ(t)]`. -/
theorem vonNeumann_solves [DecidableEq n] (H ρ₀ : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • ((-I) • H)) * ρ₀ * exp (s • (I • H)))
      ((-I) • (H * (exp (t • ((-I) • H)) * ρ₀ * exp (t • (I • H))) -
        (exp (t • ((-I) • H)) * ρ₀ * exp (t • (I • H))) * H)) t := by
  have h := QMConcepts.heisenberg (-H) ρ₀ t
  have e1 : I • (-H) = (-I) • H := by simp
  have e2 : -((-I) • H) = I • H := by simp
  rw [e1] at h
  simp only [e2] at h
  refine h.congr_deriv ?_
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_smul, smul_sub, smul_neg]

open scoped Matrix.Norms.Operator in
/-- §1.D. For a Hermitian `H` the flow is a unitary conjugation: `e^{itH} = (e^{-itH})*`. -/
theorem flow_eq_conj [DecidableEq n] (H ρ₀ : Matrix n n ℂ) (hH : H.IsHermitian) (t : ℝ) :
    exp (t • ((-I) • H)) * ρ₀ * exp (t • (I • H)) =
      exp (t • ((-I) • H)) * ρ₀ * (exp (t • ((-I) • H)))ᴴ := by
  rw [QMConcepts.propagator_adjoint H hH]
  congr 2
  simp

open scoped Matrix.Norms.Operator in
/-- §1.D. **The trace is conserved** along every solution of the von Neumann equation. -/
theorem vonNeumann_trace_const [DecidableEq n] (H : Matrix n n ℂ) (ρ : ℝ → Matrix n n ℂ)
    (hρ : ∀ t, HasDerivAt ρ ((-I) • (H * ρ t - ρ t * H)) t) (t : ℝ) :
    (ρ t).trace = (ρ 0).trace := by
  let L : Matrix n n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap n ℂ ℂ)
  have hL : ∀ A, L A = A.trace := fun A => rfl
  have hd : ∀ s, HasDerivAt (fun u => (ρ u).trace) 0 s := fun s => by
    have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hρ s)
    have h0 : (L.restrictScalars ℝ) ((-I) • (H * ρ s - ρ s * H)) = 0 := by
      change L _ = 0
      rw [hL, vonNeumann_trace]
    exact h.congr_deriv h0
  have hdiff : Differentiable ℝ (fun u => (ρ u).trace) := fun s => (hd s).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) t 0

open scoped Matrix.Norms.Operator in
/-- §1.D, §2.A. **A state that commutes with `H` is stationary**: `e^{-itH} ρ e^{itH} = ρ`. -/
theorem stationary_of_commute [DecidableEq n] (H ρ : Matrix n n ℂ) (h : H * ρ = ρ * H) (t : ℝ) :
    exp (t • ((-I) • H)) * ρ * exp (t • (I • H)) = ρ := by
  have h' := QMConcepts.heisenberg_commute (-H) ρ (by simp [h]) t
  have e1 : I • (-H) = (-I) • H := by simp
  have e2 : -((-I) • H) = I • H := by simp
  rw [e1] at h'
  simpa only [e2] using h'

/-- §1.D (Problem 18.5). The projection on an eigenvector of a Hermitian `H` commutes with `H`,
so every mixture `Σ pᵢ |ψᵢ⟩⟨ψᵢ|` of eigenvectors is stationary. -/
theorem eigen_projection_commute (H : Matrix n n ℂ) (hH : H.IsHermitian) (ψ : n → ℂ) (E : ℝ)
    (hψ : H *ᵥ ψ = (E : ℂ) • ψ) :
    H * vecMulVec ψ (star ψ) = vecMulVec ψ (star ψ) * H := by
  have h2 : star ψ ᵥ* H = (E : ℂ) • star ψ := by
    have := congrArg star hψ
    rw [star_mulVec, hH.eq] at this
    rw [this, star_smul]
    simp
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hψ, h2]
  ext i j
  simp [vecMulVec_apply]
  ring_nf

/-- §2.E. The Bohr frequencies: if `Hψ = Eψ` and `Hφ = E'φ`, then
`[H, |ψ⟩⟨φ|] = (E - E') |ψ⟩⟨φ|`. -/
theorem liouville_bohr (H : Matrix n n ℂ) (hH : H.IsHermitian) (ψ φ : n → ℂ) (E E' : ℝ)
    (hψ : H *ᵥ ψ = (E : ℂ) • ψ) (hφ : H *ᵥ φ = (E' : ℂ) • φ) :
    H * vecMulVec ψ (star φ) - vecMulVec ψ (star φ) * H =
      ((E - E' : ℝ) : ℂ) • vecMulVec ψ (star φ) := by
  have h2 : star φ ᵥ* H = (E' : ℂ) • star φ := by
    have := congrArg star hφ
    rw [star_mulVec, hH.eq] at this
    rw [this, star_smul]
    simp
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hψ, h2]
  ext i j
  simp [vecMulVec_apply]
  ring_nf

/-- §2.E. The Liouville operator `K ↦ [H, K]` is symmetric in the Hilbert–Schmidt inner product
`⟨F, K⟩ = tr(F* K)`. -/
theorem liouville_symmetric (H F K : Matrix n n ℂ) (hH : H.IsHermitian) :
    (Fᴴ * (H * K - K * H)).trace = ((H * F - F * H)ᴴ * K).trace := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH.eq, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
  congr 1
  · rw [Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- §2.E. If the amplitude `k` moves by `-i[H, k]`, then `ρ = k* k` moves by `-i[H, ρ]`: the
product rule gives the von Neumann equation (the algebraic step). -/
theorem liouville_lift (H k : Matrix n n ℂ) (hH : H.IsHermitian) :
    ((-I) • (H * k - k * H))ᴴ * k + kᴴ * ((-I) • (H * k - k * H)) =
      (-I) • (H * (kᴴ * k) - (kᴴ * k) * H) := by
  rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hH.eq]
  simp only [star_neg, Complex.star_def, Complex.conj_I, neg_neg, neg_smul,
    Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, smul_sub]
  abel

/-- §2.E. The Hilbert–Schmidt norm of the amplitude is the trace of the state, and it is a
nonnegative real number: `tr(k* k) = Σ |kᵢⱼ|²`. -/
theorem hs_norm (k : Matrix n n ℂ) : (kᴴ * k).trace = ((∑ i, ∑ j, ‖k j i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

end States

/-! ## §1.C The qubit and the Bloch ball -/

/-- Cayley–Hamilton for a `2 × 2` matrix: `A² = (tr A) A - (det A) 1`. -/
theorem sq_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) : A * A = A.trace • A - A.det • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

/-- The characteristic polynomial of a `2 × 2` matrix: `det(A - λ) = λ² - (tr A) λ + det A`. -/
theorem det_sub_fin_two (A : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) :
    (A - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = z ^ 2 - A.trace * z + A.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]
  ring

/-- §1.C. **Positivity is exactly the Bloch ball**: `(1 + r·σ)/2 ≥ 0` if and only if
`|r| ≤ 1`. -/
theorem bloch_posSemidef_iff (v : Fin 3 → ℝ) :
    (bloch v).PosSemidef ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 := by
  have hc : (bloch v).det = (((1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / 4 : ℝ) : ℂ) := by
    rw [QMConcepts.bloch_det]
    push_cast
    ring
  constructor
  · intro h
    have hd := h.det_nonneg
    rw [hc] at hd
    have hd' : (0 : ℝ) ≤ (1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / 4 := by exact_mod_cast hd
    linarith
  · intro h
    have hsq : bloch v = (bloch v)ᴴ * bloch v +
        ((1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [QMConcepts.bloch_hermitian, sq_fin_two, QMConcepts.bloch_trace, hc]
      ext i j
      simp
    rw [hsq]
    exact (posSemidef_conjTranspose_mul_self _).add (PosSemidef.one.smul (by linarith))

/-- §1.C. The eigenvalues of a qubit state are `(1 ± |r|)/2`: both are roots of the characteristic
polynomial, for `r ≥ 0` with `r² = |r⃗|²`. -/
theorem bloch_eigenvalues (v : Fin 3 → ℝ) (r : ℝ) (hr : r ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) :
    (bloch v - (((1 + r) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 ∧
      (bloch v - (((1 - r) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
  rw [det_sub_fin_two, det_sub_fin_two, QMConcepts.bloch_trace, QMConcepts.bloch_det, ← hr]
  constructor <;> (push_cast; ring)

/-- §1.C. **Two ensembles, one density matrix**: the equal mixture of `|0⟩, |1⟩` and the equal
mixture of `|+⟩, |-⟩` are both `½·1`. -/
theorem two_ensembles :
    (1 / 2 : ℂ) • (vecMulVec ![1, 0] (star ![1, 0]) + vecMulVec ![0, 1] (star ![0, 1])) =
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (1 / 2 : ℂ) • ((1 / 2 : ℂ) • vecMulVec ![1, 1] (star ![1, 1]) +
          (1 / 2 : ℂ) • vecMulVec ![1, -1] (star ![1, -1])) =
        (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vecMulVec_apply, -vecMulVec_cons, -cons_vecMulVec] <;> norm_num

/-- §1.C. The centre of the ball and the point `|+⟩⟨+|` of the sphere have the same diagonal; the
second is the Bloch point `(1, 0, 0)`. -/
theorem plus_state :
    bloch ![1, 0, 0] = (1 / 2 : ℂ) • vecMulVec ![1, 1] (star ![1, 1]) ∧
      ∀ i, bloch ![1, 0, 0] i i = bloch ![0, 0, 0] i i := by
  rw [QMConcepts.bloch_eq, QMConcepts.bloch_eq]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply, -vecMulVec_cons, -cons_vecMulVec]
  · intro i
    fin_cases i <;> simp

/-- §1.D. **Larmor precession.** For `H = ½ ω·σ` the von Neumann equation of `ρ = (1 + r·σ)/2` is
`ṙ = ω × r`: `-i[H, ρ] = ½ (ω × r)·σ`. -/
theorem larmor_cross (w r : Fin 3 → ℝ) :
    (-I) • (((1 / 2 : ℂ) • dotσ w) * bloch r - bloch r * ((1 / 2 : ℂ) • dotσ w)) =
      (1 / 2 : ℂ) • dotσ (w ⨯₃ r) := by
  have h : dotσ w * dotσ r - dotσ r * dotσ w = (2 * I) • dotσ (w ⨯₃ r) := by
    rw [Reflections.dotσ_mul, Reflections.dotσ_mul, dotProduct_comm r w, ← cross_anticomm w r]
    have hneg : dotσ (-(w ⨯₃ r)) = -dotσ (w ⨯₃ r) := by
      simp [dotσ]
      abel
    rw [hneg, two_mul, add_smul]
    simp only [smul_neg]
    abel
  have h2 : ((1 / 2 : ℂ) • dotσ w) * bloch r - bloch r * ((1 / 2 : ℂ) • dotσ w) =
      (1 / 4 : ℂ) • (dotσ w * dotσ r - dotσ r * dotσ w) := by
    simp only [bloch, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul, smul_add, smul_sub]
    rw [show (1 / 2 : ℂ) * (1 / 2) = 1 / 4 by norm_num]
    abel
  rw [h2, h, smul_smul, smul_smul]
  congr 1
  linear_combination (-1 / 2 : ℂ) * Complex.I_sq

/-- §1.D. The length of the Bloch vector does not change: `(ω × r)·r = 0`. -/
theorem larmor_length (w r : Fin 3 → ℝ) : (w ⨯₃ r) ⬝ᵥ r = 0 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]
  ring

/-! ## §2 Gibbs states -/

section Gibbs
open Real Filter Topology

/-- A Boltzmann weight with a positive gap dies at zero temperature:
`e^{-Δ/T} → 0` as `T → 0⁺`. -/
theorem boltzmann_zero (Δ : ℝ) (hΔ : 0 < Δ) :
    Tendsto (fun T : ℝ => Real.exp (-Δ / T)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun T : ℝ => Δ * T⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hΔ
  have h2 := tendsto_exp_neg_atTop_nhds_zero.comp h1
  refine h2.congr fun T => ?_
  simp only [Function.comp_apply]
  congr 1
  ring

/-- The Gibbs state of the qubit with the levels `0` and `ε` at the temperature `T`. -/
noncomputable def gibbsQubit (ε T : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 / (1 + Real.exp (-ε / T)) : ℝ) : ℂ), 0;
    0, ((Real.exp (-ε / T) / (1 + Real.exp (-ε / T)) : ℝ) : ℂ)]

/-- §2.D. The thermal qubit has trace one. -/
theorem gibbsQubit_trace (ε T : ℝ) : (gibbsQubit ε T).trace = 1 := by
  have h : (1 + Real.exp (-ε / T)) ≠ 0 := by positivity
  simp only [gibbsQubit, Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Complex.ofReal_add]
  rw [show 1 / (1 + Real.exp (-ε / T)) + Real.exp (-ε / T) / (1 + Real.exp (-ε / T)) = 1 by
    field_simp]
  simp

/-- §2.D. The mean energy of the thermal qubit has the Fermi–Dirac shape:
`tr(H ρ_T) = ε/(e^{ε/T} + 1)`. -/
theorem gibbsQubit_energy (ε T : ℝ) :
    ((!![0, 0; 0, (ε : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) * gibbsQubit ε T).trace =
      ((ε / (Real.exp (ε / T) + 1) : ℝ) : ℂ) := by
  have h : Real.exp (-ε / T) = (Real.exp (ε / T))⁻¹ := by rw [neg_div, Real.exp_neg]
  have h2 : 0 < Real.exp (ε / T) := Real.exp_pos _
  simp only [gibbsQubit, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [zero_mul, mul_zero, add_zero, zero_add]
  rw [← Complex.ofReal_mul, h]
  congr 1
  field_simp

/-- §2.D. The population of the ground level is `(1 + tanh(ε/2T))/2`. -/
theorem gibbs_population (ε T : ℝ) (hT : T ≠ 0) :
    1 / (1 + Real.exp (-ε / T)) = (1 + Real.tanh (ε / (2 * T))) / 2 := by
  have ha : Real.exp (-ε / T) = Real.exp (-(ε / (2 * T))) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hab : Real.exp (ε / (2 * T)) * Real.exp (-(ε / (2 * T))) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, ha]
  have hp : 0 < Real.exp (ε / (2 * T)) := Real.exp_pos _
  have hq : 0 < Real.exp (-(ε / (2 * T))) := Real.exp_pos _
  have h3 : Real.exp (ε / (2 * T)) + Real.exp (-(ε / (2 * T))) ≠ 0 := by positivity
  have h4 : 1 + Real.exp (-(ε / (2 * T))) ^ 2 ≠ 0 := by positivity
  field_simp
  linear_combination (-2 * Real.exp (-(ε / (2 * T)))) * hab

/-- §2.D. **The Gibbs states of a qubit are the segment from the north pole to the centre**:
`ρ_T` is the Bloch point `(0, 0, tanh(ε/2T))`. -/
theorem gibbsQubit_bloch (ε T : ℝ) (hT : T ≠ 0) :
    gibbsQubit ε T = bloch ![0, 0, Real.tanh (ε / (2 * T))] := by
  have h := gibbs_population ε T hT
  have h1 : (1 + Real.exp (-ε / T)) ≠ 0 := by positivity
  have h' : Real.exp (-ε / T) / (1 + Real.exp (-ε / T)) = (1 - Real.tanh (ε / (2 * T))) / 2 := by
    rw [show Real.exp (-ε / T) / (1 + Real.exp (-ε / T)) = 1 - 1 / (1 + Real.exp (-ε / T)) by
      field_simp; ring, h]
    ring
  rw [QMConcepts.bloch_eq, gibbsQubit, h, h']
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- §2.D (Theorem 18.10 for the qubit). As `T → 0⁺` the population of the ground level tends
to `1`: `ρ_T → |0⟩⟨0|`. -/
theorem gibbsQubit_zero_temp (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T : ℝ => 1 / (1 + Real.exp (-ε / T))) (𝓝[>] 0) (𝓝 1) := by
  have h := (boltzmann_zero ε hε).const_add 1
  have h2 := h.inv₀ (by norm_num)
  simpa using h2

/-- §2.D (Theorem 18.10 for the qubit). As `T → 0⁺` the free energy `-T ln(1 + e^{-ε/T})` tends
to the ground energy `0`. -/
theorem gibbsQubit_free_energy_zero_temp (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun T : ℝ => -T * Real.log (1 + Real.exp (-ε / T))) (𝓝[>] 0) (𝓝 0) := by
  have h := (boltzmann_zero ε hε).const_add 1
  have hl : Tendsto (fun T : ℝ => Real.log (1 + Real.exp (-ε / T))) (𝓝[>] 0) (𝓝 0) := by
    simpa using h.log (by norm_num)
  have hT : Tendsto (fun T : ℝ => -T) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun T : ℝ => -T) (𝓝 0) (𝓝 (-0)) := tendsto_id.neg
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  simpa using hT.mul hl

/-- §2.D. As `T → ∞` both populations tend to `½`: `ρ_T → ½·1`. -/
theorem gibbsQubit_high_temp (ε : ℝ) :
    Tendsto (fun T : ℝ => 1 / (1 + Real.exp (-ε / T))) atTop (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun T : ℝ => -ε / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h1 : Tendsto (fun T : ℝ => Real.exp (-ε / T)) atTop (𝓝 1) := by
    simpa using h0.rexp
  have h2 := (h1.const_add 1).inv₀ (by norm_num)
  convert h2 using 1
  · funext T
    simp
  · norm_num

/-- §2.D. As `T → ∞` the entropy of the thermal qubit tends to `ln 2`. -/
theorem gibbsQubit_entropy_high_temp (ε : ℝ) :
    Tendsto (fun T : ℝ => Real.binEntropy (1 / (1 + Real.exp (-ε / T)))) atTop
      (𝓝 (Real.log 2)) := by
  have h := (Real.binEntropy_continuous.tendsto (1 / 2)).comp (gibbsQubit_high_temp ε)
  have e : Real.binEntropy (1 / 2) = Real.log 2 := by
    rw [one_div]
    exact Real.binEntropy_two_inv
  rwa [e] at h

/-- §2.D, §4.C. The entropy of a qubit with the Bloch radius `r` is the binary entropy of the
eigenvalue `(1 + r)/2`: at most `ln 2`, equal to `ln 2` exactly at the centre `r = 0`, and zero on
the sphere `r = 1` (the bounds are Mathlib's `Real.binEntropy_le_log_two` and
`Real.binEntropy_eq_log_two`). -/
theorem qubit_entropy (r : ℝ) :
    Real.binEntropy ((1 + r) / 2) ≤ Real.log 2 ∧
      (Real.binEntropy ((1 + r) / 2) = Real.log 2 ↔ r = 0) ∧
      Real.binEntropy ((1 + 1) / 2) = 0 := by
  refine ⟨Real.binEntropy_le_log_two, ?_, by norm_num⟩
  rw [Real.binEntropy_eq_log_two]
  constructor
  · intro h
    linarith
  · intro h
    rw [h]
    norm_num

/-- §2.E. The Liouville operator of the thermal qubit has the eigenvalues `0, 0, ±ε`: the two
off-diagonal matrix units are eigenvectors with `-ε` and `+ε`, the diagonal ones with `0`. -/
theorem liouville_qubit (ε : ℂ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, ε]
    H * !![0, 1; 0, 0] - !![0, 1; 0, 0] * H = (-ε) • !![0, 1; 0, 0] ∧
      H * !![0, 0; 1, 0] - !![0, 0; 1, 0] * H = ε • !![0, 0; 1, 0] ∧
      H * !![1, 0; 0, 0] - !![1, 0; 0, 0] * H = 0 ∧
      H * !![0, 0; 0, 1] - !![0, 0; 0, 1] * H = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

variable {ι : Type*} [Fintype ι]

/-- The partition function of a finite spectrum: `Z(T) = Σ e^{-Eᵢ/T}`. -/
noncomputable def partition (E : ι → ℝ) (T : ℝ) : ℝ := ∑ i, Real.exp (-E i / T)

/-- The Boltzmann probabilities `pᵢ = e^{-Eᵢ/T}/Z(T)`: the eigenvalues of the Gibbs state. -/
noncomputable def gibbs (E : ι → ℝ) (T : ℝ) (i : ι) : ℝ := Real.exp (-E i / T) / partition E T

/-- The partition function is positive. -/
theorem partition_pos [Nonempty ι] (E : ι → ℝ) (T : ℝ) : 0 < partition E T :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- §2.B. The Boltzmann probabilities are positive and add up to one. -/
theorem gibbs_prob [Nonempty ι] (E : ι → ℝ) (T : ℝ) :
    (∀ i, 0 < gibbs E T i) ∧ ∑ i, gibbs E T i = 1 := by
  refine ⟨fun i => div_pos (Real.exp_pos _) (partition_pos E T), ?_⟩
  simp only [gibbs]
  rw [← Finset.sum_div]
  exact div_self (partition_pos E T).ne'

/-- The logarithm of a Boltzmann probability: `ln pᵢ = -Eᵢ/T - ln Z`. -/
theorem log_gibbs [Nonempty ι] (E : ι → ℝ) (T : ℝ) (i : ι) :
    Real.log (gibbs E T i) = -E i / T - Real.log (partition E T) := by
  rw [gibbs, Real.log_div (Real.exp_pos _).ne' (partition_pos E T).ne', Real.log_exp]

/-- §2.B. **The Euler–Lagrange equation of the Gibbs state**, in the eigenbasis of `H`:
`Eᵢ + T(ln pᵢ + 1) - μ = 0` with `μ = T(1 - ln Z)`. -/
theorem gibbs_euler_lagrange [Nonempty ι] (E : ι → ℝ) (T : ℝ) (hT : T ≠ 0) (i : ι) :
    E i + T * (Real.log (gibbs E T i) + 1) - T * (1 - Real.log (partition E T)) = 0 := by
  rw [log_gibbs]
  field_simp
  ring

/-- §2.C. **The free energy of the Gibbs state is `-T ln Z`**:
`Σ pᵢEᵢ + T Σ pᵢ ln pᵢ = -T ln Z(T)`, that is `F = E - TS`. -/
theorem gibbs_free_energy [Nonempty ι] (E : ι → ℝ) (T : ℝ) (hT : T ≠ 0) :
    ∑ i, gibbs E T i * E i + T * ∑ i, gibbs E T i * Real.log (gibbs E T i) =
      -T * Real.log (partition E T) := by
  have h : ∀ i, gibbs E T i * E i + T * (gibbs E T i * Real.log (gibbs E T i)) =
      gibbs E T i * (-T * Real.log (partition E T)) := fun i => by
    rw [log_gibbs]
    field_simp
    ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h i,
    ← Finset.sum_mul, (gibbs_prob E T).2, one_mul]

/-- §2.C, §6.F. **The relative entropy of two probability vectors is nonnegative** (Gibbs'
inequality): `Σ qᵢ(ln qᵢ - ln pᵢ) ≥ 0` when `pᵢ > 0`. It is the relative entropy
`S(ρ₁, ρ₂)` of two density matrices that commute. -/
theorem relative_entropy_nonneg (q p : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 < p i)
    (hq1 : ∑ i, q i = 1) (hp1 : ∑ i, p i = 1) :
    0 ≤ ∑ i, q i * (Real.log (q i) - Real.log (p i)) := by
  have h : ∀ i, q i - p i ≤ q i * (Real.log (q i) - Real.log (p i)) := fun i => by
    rcases (hq i).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [zero_mul, zero_sub]
      linarith [hp i]
    · have hl := Real.log_le_sub_one_of_pos (div_pos (hp i) hpos)
      rw [Real.log_div (hp i).ne' hpos.ne'] at hl
      have : q i * (Real.log (p i) - Real.log (q i)) ≤ q i * (p i / q i - 1) :=
        mul_le_mul_of_nonneg_left hl hpos.le
      have e : q i * (p i / q i - 1) = p i - q i := by
        field_simp
      linarith
  calc (0 : ℝ) = ∑ i, (q i - p i) := by rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

/-- §2.C, §6.F (Proposition 19.40, the identity). **Free energy is relative entropy**: for every
probability vector `q`, `F_T(q) = -T ln Z + T·S(q, p_T)`. -/
theorem free_energy_relative_entropy [Nonempty ι] (E : ι → ℝ) (T : ℝ) (hT : T ≠ 0) (q : ι → ℝ)
    (hq1 : ∑ i, q i = 1) :
    ∑ i, q i * E i + T * ∑ i, q i * Real.log (q i) =
      -T * Real.log (partition E T) +
        T * ∑ i, q i * (Real.log (q i) - Real.log (gibbs E T i)) := by
  have h : ∀ i, q i * E i + T * (q i * Real.log (q i)) =
      q i * (-T * Real.log (partition E T)) +
        T * (q i * (Real.log (q i) - Real.log (gibbs E T i))) := fun i => by
    rw [log_gibbs]
    field_simp
    ring
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => h i,
    Finset.sum_add_distrib, ← Finset.sum_mul, hq1, one_mul, ← Finset.mul_sum]

/-- §2.C. **The Gibbs state minimizes the free energy** among the states that commute with `H`:
`Σ qᵢEᵢ + T Σ qᵢ ln qᵢ ≥ -T ln Z(T)` for every probability vector `q` and `T > 0`. -/
theorem gibbs_variational [Nonempty ι] (E : ι → ℝ) (T : ℝ) (hT : 0 < T) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1) :
    -T * Real.log (partition E T) ≤ ∑ i, q i * E i + T * ∑ i, q i * Real.log (q i) := by
  rw [free_energy_relative_entropy E T hT.ne' q hq1]
  have h := relative_entropy_nonneg q (gibbs E T) hq (gibbs_prob E T).1 hq1 (gibbs_prob E T).2
  nlinarith

/-- §2.B. **The Gibbs state maximizes the entropy at fixed energy** among the states that commute
with `H`: if `q` has the energy of `p_T`, then `-Σ qᵢ ln qᵢ ≤ -Σ pᵢ ln pᵢ`. -/
theorem gibbs_max_entropy [Nonempty ι] (E : ι → ℝ) (T : ℝ) (hT : 0 < T) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hq1 : ∑ i, q i = 1)
    (hE : ∑ i, q i * E i = ∑ i, gibbs E T i * E i) :
    -∑ i, q i * Real.log (q i) ≤ -∑ i, gibbs E T i * Real.log (gibbs E T i) := by
  have h1 := gibbs_variational E T hT q hq hq1
  have h2 := gibbs_free_energy E T hT.ne'
  have h3 : T * ∑ i, gibbs E T i * Real.log (gibbs E T i) ≤ T * ∑ i, q i * Real.log (q i) := by
    linarith
  have := le_of_mul_le_mul_left h3 hT
  linarith

/-- §2.C (Theorem 18.10, the free energy). For a finite spectrum with the lowest level `E₀` and
`N` levels, `E₀ - T ln N ≤ F(T) ≤ E₀` for every `T > 0`. -/
theorem free_energy_bounds [Nonempty ι] (E : ι → ℝ) (i₀ : ι) (h₀ : ∀ i, E i₀ ≤ E i) (T : ℝ)
    (hT : 0 < T) :
    E i₀ - T * Real.log (Fintype.card ι) ≤ -T * Real.log (partition E T) ∧
      -T * Real.log (partition E T) ≤ E i₀ := by
  have hlow : Real.exp (-E i₀ / T) ≤ partition E T :=
    Finset.single_le_sum (f := fun i => Real.exp (-E i / T)) (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_univ i₀)
  have hup : partition E T ≤ Fintype.card ι * Real.exp (-E i₀ / T) := by
    have : ∀ i ∈ (Finset.univ : Finset ι), Real.exp (-E i / T) ≤ Real.exp (-E i₀ / T) :=
      fun i _ => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [h₀ i]) hT.le)
    have h := Finset.sum_le_card_nsmul _ _ _ this
    simpa [partition] using h
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have l1 : -E i₀ / T ≤ Real.log (partition E T) := by
    have := Real.log_le_log (Real.exp_pos _) hlow
    rwa [Real.log_exp] at this
  have l2 : Real.log (partition E T) ≤ Real.log (Fintype.card ι) + -E i₀ / T := by
    have := Real.log_le_log (partition_pos E T) hup
    rwa [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have e : T * (-E i₀ / T) = -E i₀ := by field_simp
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left l2 hT.le]
  · nlinarith [mul_le_mul_of_nonneg_left l1 hT.le]

/-- §2.C (**Theorem 18.10**, the free energy). For a finite spectrum, `F(T) = -T ln Z(T)` tends
to the ground energy as `T → 0⁺`. -/
theorem free_energy_zero_temp [Nonempty ι] (E : ι → ℝ) (i₀ : ι) (h₀ : ∀ i, E i₀ ≤ E i) :
    Tendsto (fun T : ℝ => -T * Real.log (partition E T)) (𝓝[>] 0) (𝓝 (E i₀)) := by
  have hlow : Tendsto (fun T : ℝ => E i₀ - T * Real.log (Fintype.card ι)) (𝓝[>] 0) (𝓝 (E i₀)) := by
    have : Tendsto (fun T : ℝ => E i₀ - T * Real.log (Fintype.card ι)) (𝓝 0)
        (𝓝 (E i₀ - 0 * Real.log (Fintype.card ι))) :=
      tendsto_const_nhds.sub (tendsto_id.mul_const _)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT using (free_energy_bounds E i₀ h₀ T hT).1
  · filter_upwards [self_mem_nhdsWithin] with T hT using (free_energy_bounds E i₀ h₀ T hT).2

/-- §2.C (**Theorem 18.10**, the state). For a finite spectrum with a non-degenerate ground level,
the Boltzmann probability of the ground level tends to `1` as `T → 0⁺`: `ρ_T → P_{ψ₀}`. -/
theorem gibbs_ground_limit [Nonempty ι] [DecidableEq ι] (E : ι → ℝ) (i₀ : ι)
    (h₀ : ∀ i, i ≠ i₀ → E i₀ < E i) :
    Tendsto (fun T : ℝ => gibbs E T i₀) (𝓝[>] 0) (𝓝 1) := by
  have hS : Tendsto (fun T : ℝ => ∑ i, Real.exp (-(E i - E i₀) / T)) (𝓝[>] 0)
      (𝓝 (∑ i, if i = i₀ then (1 : ℝ) else 0)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp only [hi, ↓reduceIte]
      exact boltzmann_zero _ (by linarith [h₀ i hi])
  rw [Finset.sum_ite_eq' Finset.univ i₀ (fun _ => (1 : ℝ))] at hS
  simp only [Finset.mem_univ, ↓reduceIte] at hS
  have h := hS.inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun T => ?_
  have hsum : ∑ i, Real.exp (-(E i - E i₀) / T) = partition E T / Real.exp (-E i₀ / T) := by
    rw [partition, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hsum, gibbs, inv_div]

end Gibbs

/-! ## §3 The Wigner function and the occupation functions -/

section Semiclassics
open Real Filter Topology MeasureTheory

/-- §3.A. **The Wigner function of an odd state is negative at the origin.** For an odd wave
function of norm one on the line, `W(0, 0) = (2πħ)⁻¹ ∫ ψ(x/2) ψ̄(-x/2) dx = -1/(πħ)`; the first
excited state of the oscillator is one such. -/
theorem wigner_origin_odd (ψ : ℝ → ℂ) (hodd : ∀ x, ψ (-x) = -ψ x)
    (hnorm : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1) (ħ : ℝ) :
    ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * ∫ x : ℝ, ψ (x / 2) * conj (ψ (-(x / 2))) =
      ((-1 / (Real.pi * ħ) : ℝ) : ℂ) := by
  have h1 : ∀ x : ℝ, ψ (x / 2) * conj (ψ (-(x / 2))) = ((-(‖ψ (x / 2)‖ ^ 2) : ℝ) : ℂ) := fun x => by
    rw [hodd, map_neg, mul_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  simp_rw [h1]
  rw [integral_complex_ofReal, integral_neg, Measure.integral_comp_div (fun y => ‖ψ y‖ ^ 2) 2,
    hnorm]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  simp only [smul_eq_mul, abs_two, mul_one]
  ring

/-- §3.A. For an even state the same integral gives `+1/(πħ)`. -/
theorem wigner_origin_even (ψ : ℝ → ℂ) (heven : ∀ x, ψ (-x) = ψ x)
    (hnorm : ∫ x : ℝ, ‖ψ x‖ ^ 2 = 1) (ħ : ℝ) :
    ((2 * Real.pi * ħ : ℝ) : ℂ)⁻¹ * ∫ x : ℝ, ψ (x / 2) * conj (ψ (-(x / 2))) =
      ((1 / (Real.pi * ħ) : ℝ) : ℂ) := by
  have h1 : ∀ x : ℝ, ψ (x / 2) * conj (ψ (-(x / 2))) = ((‖ψ (x / 2)‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [heven, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1]
  rw [integral_complex_ofReal, Measure.integral_comp_div (fun y => ‖ψ y‖ ^ 2) 2, hnorm]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  congr 1
  simp only [smul_eq_mul, abs_two, mul_one]
  ring

/-- §3.A (Theorem 18.12, the first property). **The Wigner function of a Hermitian kernel is
real**: if `ρ(b, a)` is the conjugate of `ρ(a, b)`, the integral
`∫ e^{-ikx/ħ} ρ(y + x/2, y - x/2) dx` equals its conjugate. -/
theorem wigner_real (ρ : ℝ → ℝ → ℂ) (hρ : ∀ a b, conj (ρ a b) = ρ b a) (y k ħ : ℝ) :
    conj (∫ x : ℝ, Complex.exp (-(I * k * x / ħ)) * ρ (y + x / 2) (y - x / 2)) =
      ∫ x : ℝ, Complex.exp (-(I * k * x / ħ)) * ρ (y + x / 2) (y - x / 2) := by
  rw [← integral_conj]
  rw [← integral_neg_eq_self
    (fun x : ℝ => Complex.exp (-(I * k * x / ħ)) * ρ (y + x / 2) (y - x / 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul, hρ, ← Complex.exp_conj]
  congr 2
  · simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  · ring
  · ring

/-- §3.B. The step of Theorem 18.14 that makes quadratic potentials exact: for
`V(t) = at² + bt + c` the difference `V(y + x/2) - V(y - x/2)` is `V'(y) x` with no remainder,
while for `V(t) = t³` the remainder is `x³/4`. -/
theorem potential_difference (a b c y x : ℝ) :
    (a * (y + x / 2) ^ 2 + b * (y + x / 2) + c) - (a * (y - x / 2) ^ 2 + b * (y - x / 2) + c) =
        (2 * a * y + b) * x ∧
      (y + x / 2) ^ 3 - (y - x / 2) ^ 3 = 3 * y ^ 2 * x + x ^ 3 / 4 := by
  constructor <;> ring

/-- §3.D. The Fermi–Dirac function takes its values strictly between `0` and `1`. -/
theorem fermiDirac_mem (x : ℝ) : 0 < 1 / (1 + Real.exp x) ∧ 1 / (1 + Real.exp x) < 1 := by
  have h := Real.exp_pos x
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]
    linarith

/-- §3.D. **`g'` inverts the Fermi–Dirac function**: with `g'(λ) = -ln(λ/(1 - λ))`,
`g'(1/(1 + e^x)) = x`. -/
theorem fermiDirac_inverse (x : ℝ) :
    -Real.log ((1 / (1 + Real.exp x)) / (1 - 1 / (1 + Real.exp x))) = x := by
  have h := Real.exp_pos x
  have e : (1 / (1 + Real.exp x)) / (1 - 1 / (1 + Real.exp x)) = (Real.exp x)⁻¹ := by
    field_simp
    ring
  rw [e, Real.log_inv, Real.log_exp, neg_neg]

/-- §3.D. The stationary equation `h - μ - T g'(γ) = 0` holds level by level for the Fermi–Dirac
occupation `γ = f((ε - μ)/T)`. -/
theorem fermiDirac_stationary (ε μ T : ℝ) (hT : T ≠ 0) :
    ε - μ - T * (-Real.log ((1 / (1 + Real.exp ((ε - μ) / T))) /
      (1 - 1 / (1 + Real.exp ((ε - μ) / T))))) = 0 := by
  rw [fermiDirac_inverse]
  field_simp
  ring

/-- §3.D. The entropy of one state occupied with the probability `λ` is Mathlib's binary entropy,
and its derivative on `0 < λ < 1` is `g'(λ) = -ln(λ/(1 - λ))` (Mathlib's
`Real.hasDerivAt_binEntropy`). -/
theorem fermi_entropy (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    -(p * Real.log p + (1 - p) * Real.log (1 - p)) = Real.binEntropy p ∧
      HasDerivAt Real.binEntropy (-Real.log (p / (1 - p))) p := by
  constructor
  · simp only [Real.binEntropy, Real.log_inv]
    ring
  · have h := Real.hasDerivAt_binEntropy h0.ne' h1.ne
    rw [Real.log_div h0.ne' (by linarith)]
    convert h using 1
    ring

/-- §3.D. **The Fermi sea at zero temperature**: `f((ε - μ)/T) → 1` for a level below `μ` and
`→ 0` for a level above it, as `T → 0⁺`. -/
theorem fermiDirac_zero_temp (ε μ : ℝ) :
    (ε < μ → Tendsto (fun T : ℝ => 1 / (1 + Real.exp ((ε - μ) / T))) (𝓝[>] 0) (𝓝 1)) ∧
      (μ < ε → Tendsto (fun T : ℝ => 1 / (1 + Real.exp ((ε - μ) / T))) (𝓝[>] 0) (𝓝 0)) := by
  constructor
  · intro h
    have hb := boltzmann_zero (μ - ε) (by linarith)
    have h2 := (hb.const_add 1).inv₀ (by norm_num)
    have e : (fun T : ℝ => 1 / (1 + Real.exp ((ε - μ) / T))) =
        fun T : ℝ => (1 + Real.exp (-(μ - ε) / T))⁻¹ := by
      funext T
      rw [one_div, neg_sub]
    rw [e]
    simpa using h2
  · intro h
    have hb := boltzmann_zero (ε - μ) (by linarith)
    have e : ∀ T : ℝ, 1 / (1 + Real.exp ((ε - μ) / T)) =
        Real.exp (-(ε - μ) / T) / (1 + Real.exp (-(ε - μ) / T)) := fun T => by
      have hh : Real.exp (-(ε - μ) / T) = (Real.exp ((ε - μ) / T))⁻¹ := by
        rw [neg_div, Real.exp_neg]
      have := Real.exp_pos ((ε - μ) / T)
      rw [hh]
      field_simp
      ring
    simp_rw [e]
    have h2 : Tendsto (fun T : ℝ => Real.exp (-(ε - μ) / T) / (1 + Real.exp (-(ε - μ) / T)))
        (𝓝[>] 0) (𝓝 (0 / (1 + 0))) := hb.div (hb.const_add 1) (by norm_num)
    convert h2 using 2
    norm_num

/-- §3.D. The Bose–Einstein function `f(x) = 1/(e^x - 1)`, `x > 0`, is inverted by
`ln((1 + f)/f)`. -/
theorem boseEinstein_inverse (x : ℝ) (hx : 0 < x) :
    0 < 1 / (Real.exp x - 1) ∧
      Real.log ((1 + 1 / (Real.exp x - 1)) / (1 / (Real.exp x - 1))) = x := by
  have h : 0 < Real.exp x - 1 := by linarith [Real.add_one_lt_exp hx.ne']
  refine ⟨by positivity, ?_⟩
  have e : (1 + 1 / (Real.exp x - 1)) / (1 / (Real.exp x - 1)) = Real.exp x := by
    field_simp
    ring
  rw [e, Real.log_exp]

end Semiclassics

/-! ## §4 The partial trace -/

section Partial
open scoped Kronecker
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- The inclusion of the system into the slot `a` of the environment: the matrix of
`φ ↦ φ ⊗ e_a`. -/
def slot (m : Type*) {k : Type*} [DecidableEq m] [DecidableEq k] (a : k) :
    Matrix (m × k) m ℂ := Matrix.of fun p j => if p = (j, a) then 1 else 0

/-- Attaching the environment vector `χ`: the matrix of `φ ↦ φ ⊗ χ`. -/
def attach (m : Type*) {k : Type*} [DecidableEq m] (χ : k → ℂ) : Matrix (m × k) m ℂ :=
  Matrix.of fun p j => if p.1 = j then χ p.2 else 0

/-- §4.B. The partial trace is a sum of compressions, one for each basis vector of the
environment: `Tr_E R = Σ_a ⟨e_a| R |e_a⟩` (G&S (19.3)). -/
theorem ptrace_eq_sum (R : Matrix (m × k) (m × k) ℂ) :
    ptrace R = ∑ a : k, (slot m a)ᴴ * R * slot m a := by
  ext i j
  simp [ptrace, slot, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, apply_ite,
    Fintype.sum_prod_type, Prod.ext_iff, ite_and]

/-- §4.B. **The partial trace preserves positivity.** -/
theorem ptrace_posSemidef (R : Matrix (m × k) (m × k) ℂ) (hR : R.PosSemidef) :
    (ptrace R).PosSemidef := by
  rw [ptrace_eq_sum]
  exact posSemidef_sum _ fun a _ => hR.conjTranspose_mul_mul_same (slot m a)

omit [DecidableEq m] in
/-- §4.B. A system observable can be pulled out of the partial trace:
`Tr_E((A ⊗ 1) R) = A Tr_E R`. -/
theorem ptrace_mul_left (A : Matrix m m ℂ) (R : Matrix (m × k) (m × k) ℂ) :
    ptrace ((A ⊗ₖ (1 : Matrix k k ℂ)) * R) = A * ptrace R := by
  ext i j
  simp only [ptrace, Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  simp

/-- §4.B (**Theorem 19.5**). The reduced density matrix predicts every measurement on the system:
`Tr((A ⊗ 1) R) = Tr_S(A Tr_E R)`, proved as in the lesson from the two properties of `Tr_E`. -/
theorem reduced_expect (A : Matrix m m ℂ) (R : Matrix (m × k) (m × k) ℂ) :
    ((A ⊗ₖ (1 : Matrix k k ℂ)) * R).trace = (A * ptrace R).trace := by
  rw [← ptrace_mul_left, QMConcepts.trace_ptrace]

/-- §4.D. The conditional expectation in a product state, on a product observable:
`Tr_E((B ⊗ C)(1 ⊗ ρ_e)) = Tr(C ρ_e) B`. -/
theorem cond_expect_product (B : Matrix m m ℂ) (C ρe : Matrix k k ℂ) :
    ptrace ((B ⊗ₖ C) * ((1 : Matrix m m ℂ) ⊗ₖ ρe)) = (C * ρe).trace • B := by
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  exact QMConcepts.ptrace_kronecker B (C * ρe)

omit [DecidableEq k] in
/-- §5.A. Attaching a vector of norm one is an isometry: `(φ ↦ φ ⊗ χ)* (φ ↦ φ ⊗ χ) = ‖χ‖² 1`. -/
theorem attach_isometry (χ : k → ℂ) :
    (attach m χ)ᴴ * attach m χ = (star χ ⬝ᵥ χ) • (1 : Matrix m m ℂ) := by
  ext i j
  simp only [attach, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, dotProduct, Pi.star_apply]
  by_cases h : i = j
  · subst h
    simp
  · have h' : ¬j = i := fun e => h e.symm
    simp [h, h']

omit [Fintype k] [DecidableEq k] in
/-- §5.A. Attaching the environment in the pure state `χ`: `W ρ W* = ρ ⊗ |χ⟩⟨χ|`. -/
theorem attach_state (ρ : Matrix m m ℂ) (χ : k → ℂ) :
    attach m χ * ρ * (attach m χ)ᴴ = ρ ⊗ₖ vecMulVec χ (star χ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [attach, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply]
  ring

/-- The slots of the environment resolve the identity: `Σ_a |e_a⟩⟨e_a| = 1`. -/
theorem slot_complete : ∑ a : k, slot m a * (slot m a)ᴴ = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [slot, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
    Prod.ext_iff, ite_and]

end Partial

/-! ## §4.C, §5.C The Bell state and the transpose -/

/-- The projection on the Bell state `(|00⟩ + |11⟩)/√2` of two qubits. -/
noncomputable def bell : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = p.2 ∧ q.1 = q.2 then 1 / 2 else 0

/-- The coefficients of the Bell state, up to the factor `1/√2`. -/
def bellVec : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- The Bell projection is `½ |Ω'⟩⟨Ω'|` with `Ω' = |00⟩ + |11⟩`. -/
theorem bell_eq : bell = (1 / 2 : ℂ) • vecMulVec bellVec (star bellVec) := by
  ext p q
  simp only [bell, bellVec, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, smul_eq_mul]
  by_cases h1 : p.1 = p.2 <;> by_cases h2 : q.1 = q.2 <;> simp [h1, h2]

/-- §4.C. The Bell state is a pure state: positive semidefinite, of trace one, and a projection. -/
theorem bell_pure : bell.PosSemidef ∧ bell.trace = 1 ∧ bell * bell = bell := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bell_eq]
    exact (posSemidef_vecMulVec_self_star bellVec).smul (by rw [Complex.le_def]; norm_num)
  · simp [bell, Matrix.trace, Fintype.sum_prod_type]
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [bell, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp <;> norm_num

/-- §4.C. **Half of the Bell state is maximally mixed**: `Tr_E P_Ω = ½·1`. -/
theorem bell_reduced : ptrace bell = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ptrace, bell, Fin.sum_univ_two]

/-- §4.C. The purity of the half is `½`, while the whole is pure. -/
theorem bell_reduced_purity : (ptrace bell * ptrace bell).trace = 1 / 2 := by
  rw [bell_reduced]
  simp

/-- The transpose on the first factor: `(T ⊗ 1)(R)`. -/
def ptranspose {m k : Type*} (R : Matrix (m × k) (m × k) ℂ) : Matrix (m × k) (m × k) ℂ :=
  fun p q => R (q.1, p.2) (p.1, q.2)

open scoped Kronecker in
/-- `ptranspose` is the transpose tensored with the identity map: on products,
`(T ⊗ 1)(A ⊗ B) = Aᵀ ⊗ B`. -/
theorem ptranspose_kronecker {m k : Type*} (A : Matrix m m ℂ) (B : Matrix k k ℂ) :
    ptranspose (A ⊗ₖ B) = Aᵀ ⊗ₖ B := by
  ext p q
  simp [ptranspose]

/-- §5.C. **The transpose is a positive map that keeps the trace** (positivity is Mathlib's
`Matrix.PosSemidef.transpose`). -/
theorem transpose_positive {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
    ρᵀ.PosSemidef ∧ ρᵀ.trace = ρ.trace :=
  ⟨hρ.transpose, Matrix.trace_transpose ρ⟩

/-- The exchange of the two qubits: `SWAP(φ ⊗ ψ) = ψ ⊗ φ`. -/
def swap : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- §5.C. The transpose on one half of the Bell state gives `½ SWAP`. -/
theorem ptranspose_bell : ptranspose bell = (1 / 2 : ℂ) • swap := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [ptranspose, bell, swap, Matrix.smul_apply, smul_eq_mul]
  by_cases h1 : b = c <;> by_cases h2 : a = d <;> simp [h1, h2, eq_comm]

/-- The antisymmetric vector `|01⟩ - |10⟩`. -/
def antisym : Fin 2 × Fin 2 → ℂ :=
  fun p => if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0

/-- §5.C. `|01⟩ - |10⟩` is an eigenvector of `(T ⊗ 1)(P_Ω)` with the eigenvalue `-½`. -/
theorem ptranspose_bell_eigen : ptranspose bell *ᵥ antisym = (-1 / 2 : ℂ) • antisym := by
  rw [ptranspose_bell]
  ext ⟨a, b⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, swap, antisym,
    Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp <;> norm_num

/-- §5.C. **The transpose is not completely positive**: the Bell projection is positive
semidefinite, its partial transpose is not. -/
theorem transpose_not_completely_positive : bell.PosSemidef ∧ ¬ (ptranspose bell).PosSemidef := by
  refine ⟨bell_pure.1, fun h => ?_⟩
  have h1 := h.dotProduct_mulVec_nonneg antisym
  rw [ptranspose_bell_eigen] at h1
  have h2 : star antisym ⬝ᵥ ((-1 / 2 : ℂ) • antisym) = -1 := by
    simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, antisym]
  rw [h2] at h1
  have := (Complex.le_def.mp h1).1
  norm_num at this

/-! ## §5 Kraus maps and channels -/

section Kraus
open scoped Kronecker
variable {n : Type*} [Fintype n] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The Kraus map `β(ρ) = Σ_a V_a ρ V_a*`. -/
def kraus (V : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ := ∑ a, V a * ρ * (V a)ᴴ

/-- The dual map on observables, `β'(A) = Σ_a V_a* A V_a`. -/
def krausDual (V : ι → Matrix n n ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ := ∑ a, (V a)ᴴ * A * V a

/-- §5.C. **Duality**: `Tr(A β(ρ)) = Tr(β'(A) ρ)`. -/
theorem kraus_duality (V : ι → Matrix n n ℂ) (A ρ : Matrix n n ℂ) :
    (A * kraus V ρ).trace = (krausDual V A * ρ).trace := by
  simp only [kraus, krausDual, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- §5.B. `Tr β(ρ) = Tr((Σ V_a* V_a) ρ)`. -/
theorem kraus_trace_eq (V : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (kraus V ρ).trace = ((∑ a, (V a)ᴴ * V a) * ρ).trace := by
  simp only [kraus, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- §5.B. **A Kraus map preserves the trace exactly when `Σ V_a* V_a = 1`.** -/
theorem kraus_trace_iff [DecidableEq n] (V : ι → Matrix n n ℂ) :
    (∀ ρ, (kraus V ρ).trace = ρ.trace) ↔ ∑ a, (V a)ᴴ * V a = 1 := by
  constructor
  · intro h
    rw [Matrix.ext_iff_trace_mul_right]
    intro ρ
    rw [← kraus_trace_eq, h, Matrix.one_mul]
  · intro h ρ
    rw [kraus_trace_eq, h, Matrix.one_mul]

/-- §5.C. The dual map is unital exactly when the completeness relation holds:
`β'(1) = Σ V_a* V_a`. -/
theorem krausDual_one [DecidableEq n] (V : ι → Matrix n n ℂ) :
    krausDual V 1 = ∑ a, (V a)ᴴ * V a := by
  simp [krausDual]

/-- §5.A (Theorem 19.15). A Kraus map preserves hermiticity. -/
theorem kraus_hermitian (V : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) (hρ : ρ.IsHermitian) :
    (kraus V ρ).IsHermitian := by
  unfold kraus Matrix.IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact isHermitian_mul_mul_conjTranspose (V a) hρ

/-- §5.A, §5.C. **A Kraus map is positive**: it sends positive semidefinite matrices to positive
semidefinite matrices. -/
theorem kraus_posSemidef (V : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
    (kraus V ρ).PosSemidef :=
  posSemidef_sum _ fun a _ => hρ.mul_mul_conjTranspose_same (V a)

/-- §5.C (Theorem 19.21, the easy direction). **A Kraus map is completely positive**: tensored
with the identity on any `ℂ^k` it is again a Kraus map, with the operators `V_a ⊗ 1`, and hence
positive. -/
theorem kraus_completely_positive [DecidableEq n] {k : Type*} [Fintype k] [DecidableEq k]
    (V : ι → Matrix n n ℂ) (R : Matrix (n × k) (n × k) ℂ) (hR : R.PosSemidef) :
    (∑ a, (V a ⊗ₖ (1 : Matrix k k ℂ)) * R * (V a ⊗ₖ (1 : Matrix k k ℂ))ᴴ).PosSemidef :=
  kraus_posSemidef (fun a => V a ⊗ₖ (1 : Matrix k k ℂ)) R hR

/-- §5.C (Problem 19.23). **A composition of Kraus maps is a Kraus map** with the operators
`V_a W_b`. -/
theorem kraus_comp (V : ι → Matrix n n ℂ) (W : κ → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    kraus V (kraus W ρ) = kraus (fun p : ι × κ => V p.1 * W p.2) ρ := by
  simp only [kraus, Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul,
    Matrix.mul_assoc]

/-- §5.C (Problem 19.23). The composed operators `V_a W_b` satisfy the completeness relation when
both families do. -/
theorem kraus_comp_complete [DecidableEq n] (V : ι → Matrix n n ℂ) (W : κ → Matrix n n ℂ)
    (hV : ∑ a, (V a)ᴴ * V a = 1) (hW : ∑ b, (W b)ᴴ * W b = 1) :
    ∑ p : ι × κ, (V p.1 * W p.2)ᴴ * (V p.1 * W p.2) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ b : κ, ∑ a, (V a * W b)ᴴ * (V a * W b) = (W b)ᴴ * W b := fun b => by
    have : ∀ a, (V a * W b)ᴴ * (V a * W b) = (W b)ᴴ * ((V a)ᴴ * V a) * W b := fun a => by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    simp only [this]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hV, Matrix.mul_one]
  simp only [h, hW]

/-- §5.C (Theorem 19.21 (ii), one direction). **Unitary mixing of the Kraus operators does not
change the map**: if `W_b = Σ_a u_{ba} V_a` with `u* u = 1`, then `Σ W_b ρ W_b* = Σ V_a ρ V_a*`. -/
theorem kraus_unitary_mixing [DecidableEq ι] (V : ι → Matrix n n ℂ) (u : Matrix κ ι ℂ)
    (hu : uᴴ * u = 1) (ρ : Matrix n n ℂ) :
    kraus (fun b => ∑ a, u b a • V a) ρ = kraus V ρ := by
  have hentry : ∀ a a', ∑ b, star (u b a) * u b a' = if a = a' then 1 else 0 := fun a a' => by
    have := congrFun (congrFun hu a) a'
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using this
  simp only [kraus, conjTranspose_sum, conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hentry, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- The Stinespring matrix of a Kraus family: `W f = Σ_a V_a f ⊗ e_a`. -/
def dilation (V : ι → Matrix n n ℂ) : Matrix (n × ι) n ℂ := Matrix.of fun p j => V p.2 p.1 j

/-- §5.D (**Stinespring, from Kraus**). `W* (A ⊗ 1) W = Σ V_a* A V_a = β'(A)`. -/
theorem stinespring [DecidableEq ι] (V : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    (dilation V)ᴴ * (A ⊗ₖ (1 : Matrix ι ι ℂ)) * dilation V = krausDual V A := by
  ext i j
  simp only [dilation, krausDual, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply, Matrix.sum_apply, Finset.sum_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- §5.D. `W* W = Σ V_a* V_a`, so `W` is an isometry when the completeness relation holds. -/
theorem dilation_isometry (V : ι → Matrix n n ℂ) :
    (dilation V)ᴴ * dilation V = ∑ a, (V a)ᴴ * V a := by
  ext i j
  simp only [dilation, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]
  rw [Finset.sum_comm]

/-- §5.E. The outcomes of a measurement `{M_x}` with `Σ M_x = 1` have total weight `Tr ρ`. -/
theorem povm_total [DecidableEq n] (M : ι → Matrix n n ℂ) (hM : ∑ x, M x = 1)
    (ρ : Matrix n n ℂ) : ∑ x, (M x * ρ).trace = ρ.trace := by
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hM, Matrix.one_mul]

open scoped MatrixOrder in
/-- A positive semidefinite matrix is `B* B` for some `B` (its square root). -/
theorem exists_factor [DecidableEq n] (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) :
    ∃ B : Matrix n n ℂ, ρ = Bᴴ * B := by
  have h0 : (0 : Matrix n n ℂ) ≤ ρ := hρ.nonneg
  have hs : (CFC.sqrt ρ).PosSemidef := (CFC.sqrt_nonneg ρ).posSemidef
  exact ⟨CFC.sqrt ρ, by rw [hs.1.eq, CFC.sqrt_mul_sqrt_self ρ h0]⟩

/-- §5.E. Each weight `Tr(M ρ)` of a measurement is nonnegative when `M ≥ 0` and `ρ ≥ 0`. -/
theorem povm_nonneg [DecidableEq n] (M ρ : Matrix n n ℂ) (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (M * ρ).trace := by
  obtain ⟨B, rfl⟩ := exists_factor ρ hρ
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hM.mul_mul_conjTranspose_same B).trace_nonneg

end Kraus

/-! ## §5.A–B The reduced map is a Kraus map -/

section Reduced
open scoped Kronecker
variable {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]

/-- The Kraus operators of the reduced map for the environment in the pure state `χ`:
`V_a = ⟨e_a| U |χ⟩`, a partial matrix element of `U`. -/
def reducedKraus (U : Matrix (m × k) (m × k) ℂ) (χ : k → ℂ) (a : k) : Matrix m m ℂ :=
  (slot m a)ᴴ * U * attach m χ

/-- §5.B. The entries of the Kraus operators: `(V_a)_{ij} = Σ_l U_{(i,a),(j,l)} χ_l`. -/
theorem reducedKraus_apply (U : Matrix (m × k) (m × k) ℂ) (χ : k → ℂ) (a : k) (i j : m) :
    reducedKraus U χ a i j = ∑ l, U (i, a) (j, l) * χ l := by
  simp [reducedKraus, slot, attach, Matrix.mul_apply, conjTranspose_apply, apply_ite,
    Fintype.sum_prod_type, Prod.ext_iff, ite_and]

/-- §5.B (**Theorem 19.17**, environment in a pure state). The reduced map
`ρ ↦ Tr_E(U (ρ ⊗ |χ⟩⟨χ|) U*)` is the Kraus map with the operators `V_a = ⟨e_a| U |χ⟩`. -/
theorem reduced_kraus (U : Matrix (m × k) (m × k) ℂ) (χ : k → ℂ) (ρ : Matrix m m ℂ) :
    ptrace (U * (ρ ⊗ₖ vecMulVec χ (star χ)) * Uᴴ) = kraus (reducedKraus U χ) ρ := by
  rw [ptrace_eq_sum, ← attach_state]
  simp only [kraus, reducedKraus, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- §5.B (Theorem 19.17). The Kraus operators of the reduced map satisfy `Σ V_a* V_a = 1` when
`U` is unitary and `χ` has norm one. -/
theorem reduced_kraus_complete (U : Matrix (m × k) (m × k) ℂ) (hU : Uᴴ * U = 1) (χ : k → ℂ)
    (hχ : star χ ⬝ᵥ χ = 1) :
    ∑ a, (reducedKraus U χ a)ᴴ * reducedKraus U χ a = 1 := by
  have h : ∀ a : k, (reducedKraus U χ a)ᴴ * reducedKraus U χ a =
      (attach m χ)ᴴ * Uᴴ * (slot m a * (slot m a)ᴴ) * U * attach m χ := fun a => by
    simp only [reducedKraus, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  simp only [h]
  rw [← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum, slot_complete, Matrix.mul_one,
    Matrix.mul_assoc (attach m χ)ᴴ, hU, Matrix.mul_one, attach_isometry, hχ, one_smul]

/-- §5.A (**Theorem 19.15**). For any environment state `ρ_e ≥ 0` of trace one and any unitary
`U`, the reduced map `ρ ↦ Tr_E(U (ρ ⊗ ρ_e) U*)` sends positive semidefinite matrices to positive
semidefinite matrices and keeps the trace. -/
theorem reduced_positive (U : Matrix (m × k) (m × k) ℂ) (hU : Uᴴ * U = 1) (ρe : Matrix k k ℂ)
    (he : ρe.PosSemidef) (het : ρe.trace = 1) (ρ : Matrix m m ℂ) (hρ : ρ.PosSemidef) :
    (ptrace (U * (ρ ⊗ₖ ρe) * Uᴴ)).PosSemidef ∧ (ptrace (U * (ρ ⊗ₖ ρe) * Uᴴ)).trace = ρ.trace := by
  refine ⟨ptrace_posSemidef _ ((hρ.kronecker he).mul_mul_conjTranspose_same U), ?_⟩
  rw [QMConcepts.trace_ptrace, conj_trace _ _ hU, Matrix.trace_kronecker, het, mul_one]

end Reduced

/-! ## §5.F Three channels of a qubit -/

section Channels

/-- Conjugation by `σz` changes the sign of the two coherences. -/
theorem sigma_z_sandwich (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    σz * ρ * σz = !![ρ 0 0, -ρ 0 1; -ρ 1 0, ρ 1 1] := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [σz]

/-- The sum of the three Pauli conjugations: `Σ σⱼ ρ σⱼ = 2 (tr ρ) 1 - ρ`. -/
theorem pauli_twirl (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    σx * ρ * σx + σy * ρ * σy + σz * ρ * σz =
      (2 * ρ.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - ρ := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.trace_fin_two, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [σx, σy, σz] <;> ring_nf <;> simp <;> ring

/-- The Kraus operators of the dephasing channel: `√(1-p) 1` and `√p σz`. -/
noncomputable def dephasingK (p : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Real.sqrt (1 - p) • (1 : Matrix (Fin 2) (Fin 2) ℂ), Real.sqrt p • σz]

/-- §5.F. The dephasing channel is `ρ ↦ (1 - p) ρ + p σz ρ σz`. -/
theorem dephasing_eq (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    kraus (dephasingK p) ρ = (1 - p) • ρ + p • (σz * ρ * σz) := by
  simp only [kraus, dephasingK, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    conjTranspose_smul, star_trivial, conjTranspose_one, QMConcepts.pauli_hermitian.2.2,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul,
    Real.mul_self_sqrt h0, Real.mul_self_sqrt (sub_nonneg.mpr h1)]

/-- §5.F. The Kraus operators of the dephasing channel satisfy `Σ V* V = 1`. -/
theorem dephasing_complete (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ a, (dephasingK p a)ᴴ * dephasingK p a = 1 := by
  have hz : σz * σz = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σz, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [dephasingK, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    conjTranspose_smul, star_trivial, conjTranspose_one, QMConcepts.pauli_hermitian.2.2,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, hz,
    Real.mul_self_sqrt h0, Real.mul_self_sqrt (sub_nonneg.mpr h1)]
  rw [← add_smul]
  simp

/-- §5.F. **Dephasing** multiplies the two coherences by `1 - 2p` and keeps the populations. -/
theorem dephasing_matrix (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    kraus (dephasingK p) ρ =
      !![ρ 0 0, (1 - 2 * p) * ρ 0 1; (1 - 2 * p) * ρ 1 0, ρ 1 1] := by
  rw [dephasing_eq p h0 h1, sigma_z_sandwich]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- §5.F. Dephasing on the Bloch ball: `(r_x, r_y, r_z) ↦ ((1-2p) r_x, (1-2p) r_y, r_z)`. -/
theorem dephasing_bloch (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (v : Fin 3 → ℝ) :
    kraus (dephasingK p) (bloch v) = bloch ![(1 - 2 * p) * v 0, (1 - 2 * p) * v 1, v 2] := by
  rw [dephasing_matrix p h0 h1, QMConcepts.bloch_eq, QMConcepts.bloch_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The Kraus operators of amplitude damping. -/
noncomputable def dampingK (γ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, (Real.sqrt (1 - γ) : ℂ)], !![0, (Real.sqrt γ : ℂ); 0, 0]]

/-- §5.F. The Kraus operators of amplitude damping satisfy `Σ V* V = 1`. -/
theorem damping_complete (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∑ a, (dampingK γ a)ᴴ * dampingK γ a = 1 := by
  have hs : ((Real.sqrt γ : ℝ) : ℂ) * (Real.sqrt γ : ℝ) = (γ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h0
  have hc : ((Real.sqrt (1 - γ) : ℝ) : ℂ) * (Real.sqrt (1 - γ) : ℝ) = 1 - (γ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr h1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dampingK, Fin.sum_univ_two, Matrix.mul_apply, conjTranspose_apply, hs, hc]

/-- §5.F. **Amplitude damping**: the excited population decays by the factor `1 - γ` into the
ground level, the coherences by `√(1-γ)`. -/
theorem damping_matrix (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    kraus (dampingK γ) ρ =
      !![ρ 0 0 + γ * ρ 1 1, Real.sqrt (1 - γ) * ρ 0 1;
        Real.sqrt (1 - γ) * ρ 1 0, (1 - γ) * ρ 1 1] := by
  have hs : ((Real.sqrt γ : ℝ) : ℂ) * (Real.sqrt γ : ℝ) = (γ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h0
  have hc : ((Real.sqrt (1 - γ) : ℝ) : ℂ) * (Real.sqrt (1 - γ) : ℝ) = 1 - (γ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (sub_nonneg.mpr h1)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kraus, dampingK, Fin.sum_univ_two, Matrix.mul_apply, conjTranspose_apply] <;>
    first
      | ring1
      | linear_combination (ρ 1 1) * hs
      | linear_combination (ρ 1 1) * hc

/-- §5.F. The ground state is the fixed point of amplitude damping. -/
theorem damping_fixed (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    kraus (dampingK γ) !![1, 0; 0, 0] = !![1, 0; 0, 0] := by
  rw [damping_matrix γ h0 h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- §6.F. **The entropy is not monotone under channels**: amplitude damping with `γ = 1` sends the
maximally mixed state `½·1` (entropy `ln 2`) to the pure ground state (entropy `0`). -/
theorem damping_purifies :
    kraus (dampingK 1) ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = !![1, 0; 0, 0] := by
  rw [damping_matrix 1 (by norm_num) le_rfl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  norm_num

/-- The Kraus operators of the depolarizing channel: `√(1 - 3p/4) 1` and `(√p/2) σⱼ`. -/
noncomputable def depolarizingK (p : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![Real.sqrt (1 - 3 * p / 4) • (1 : Matrix (Fin 2) (Fin 2) ℂ), (Real.sqrt p / 2) • σx,
    (Real.sqrt p / 2) • σy, (Real.sqrt p / 2) • σz]

/-- §5.F. **The depolarizing channel** with these Kraus operators is
`ρ ↦ (1 - p) ρ + p (tr ρ) ½·1`. -/
theorem depolarizing_eq (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    kraus (depolarizingK p) ρ =
      (1 - p) • ρ + (p / 2) • (ρ.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hs : Real.sqrt p / 2 * (Real.sqrt p / 2) = p / 4 := by
    have := Real.mul_self_sqrt h0
    nlinarith
  have hc : Real.sqrt (1 - 3 * p / 4) * Real.sqrt (1 - 3 * p / 4) = 1 - 3 * p / 4 :=
    Real.mul_self_sqrt (by linarith)
  have ht := pauli_twirl ρ
  have hsum : kraus (depolarizingK p) ρ =
      (1 - 3 * p / 4) • ρ + (p / 4) • (σx * ρ * σx + σy * ρ * σy + σz * ρ * σz) := by
    simp only [kraus, depolarizingK, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      conjTranspose_smul, star_trivial, conjTranspose_one, QMConcepts.pauli_hermitian.1,
      QMConcepts.pauli_hermitian.2.1, QMConcepts.pauli_hermitian.2.2,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, smul_smul, hs, hc,
      smul_add, add_assoc]
  rw [hsum, ht]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- §5.F. The Kraus operators of the depolarizing channel satisfy `Σ V* V = 1`. -/
theorem depolarizing_complete (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    ∑ a, (depolarizingK p a)ᴴ * depolarizingK p a = 1 := by
  have h := (kraus_trace_iff (depolarizingK p)).mp
  apply h
  intro ρ
  rw [depolarizing_eq p h0 h1]
  simp [Matrix.trace_fin_two]
  ring

/-- §5.F. Depolarizing shrinks the Bloch ball towards its centre: `r ↦ (1 - p) r`. -/
theorem depolarizing_bloch (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (v : Fin 3 → ℝ) :
    kraus (depolarizingK p) (bloch v) = bloch ((1 - p) • v) := by
  rw [depolarizing_eq p h0 h1, QMConcepts.bloch_trace, QMConcepts.bloch_eq, QMConcepts.bloch_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- §6.E. **The depolarizing channel cannot be undone by a quantum map**: the inverse
`r ↦ r/(1 - p)` sends the north pole outside the Bloch ball, to a matrix that is not positive. -/
theorem depolarizing_inverse_not_positive (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    ¬ (bloch ((1 - p)⁻¹ • ![0, 0, 1])).PosSemidef := by
  rw [bloch_posSemidef_iff]
  have h : 1 < (1 - p)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
  simp only [Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, mul_zero, mul_one]
  nlinarith

end Channels

/-! ## §6 The Lindblad generator -/

section Lindblad
variable {n : Type*} [Fintype n] {ι : Type*} [Fintype ι]

/-- The dissipative part of the Lindblad generator:
`G(ρ) = Σⱼ (Wⱼ ρ Wⱼ* - ½ {Wⱼ* Wⱼ, ρ})`. -/
noncomputable def dissipator (W : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ j, (W j * ρ * (W j)ᴴ - (1 / 2 : ℂ) • ((W j)ᴴ * W j * ρ + ρ * ((W j)ᴴ * W j)))

/-- **The Lindblad generator** (`ħ = 1`): `L(ρ) = -i[H, ρ] + G(ρ)`. -/
noncomputable def lindblad (H : Matrix n n ℂ) (W : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    Matrix n n ℂ :=
  (-I) • (H * ρ - ρ * H) + dissipator W ρ

/-- The dual dissipator on observables: `G'(A) = Σⱼ (Wⱼ* A Wⱼ - ½ {Wⱼ* Wⱼ, A})`. -/
noncomputable def dissipatorDual (W : ι → Matrix n n ℂ) (A : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ j, ((W j)ᴴ * A * W j - (1 / 2 : ℂ) • ((W j)ᴴ * W j * A + A * ((W j)ᴴ * W j)))

/-- The dual generator: `L'(A) = i[H, A] + G'(A)`. -/
noncomputable def lindbladDual (H : Matrix n n ℂ) (W : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  I • (H * A - A * H) + dissipatorDual W A

/-- §6.B. **The Lindblad generator has trace zero**, so the flow keeps the trace: each jump term
is matched by the loss in the no-jump branch. -/
theorem lindblad_trace (H : Matrix n n ℂ) (W : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) :
    (lindblad H W ρ).trace = 0 := by
  simp only [lindblad, dissipator, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_sum]
  rw [Matrix.trace_mul_comm H ρ, sub_self, smul_zero, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Matrix.trace_mul_cycle (W j) ρ, Matrix.trace_mul_comm ρ]
  simp only [smul_eq_mul]
  ring

/-- §6.B. The Lindblad generator sends Hermitian matrices to Hermitian matrices. -/
theorem lindblad_hermitian (H : Matrix n n ℂ) (W : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (hH : H.IsHermitian) (hρ : ρ.IsHermitian) : (lindblad H W ρ).IsHermitian := by
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hd : (dissipator W ρ).IsHermitian := by
    unfold Matrix.IsHermitian dissipator
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, hρ.eq, h2, Matrix.mul_assoc]
    rw [add_comm]
  exact (vonNeumann_hermitian H ρ hH hρ).add hd

/-- One jump operator: `Tr(A G(ρ)) = Tr(G'(A) ρ)`. -/
theorem dissipator_duality_one (W A ρ : Matrix n n ℂ) :
    (A * (W * ρ * Wᴴ - (1 / 2 : ℂ) • (Wᴴ * W * ρ + ρ * (Wᴴ * W)))).trace =
      ((Wᴴ * A * W - (1 / 2 : ℂ) • (Wᴴ * W * A + A * (Wᴴ * W))) * ρ).trace := by
  have e1 : (A * (W * ρ * Wᴴ)).trace = (Wᴴ * A * W * ρ).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : (A * (ρ * (Wᴴ * W))).trace = (Wᴴ * W * A * ρ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e3 : (A * (Wᴴ * W * ρ)).trace = (A * (Wᴴ * W) * ρ).trace := by
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, e1, e2, e3]
  rw [add_comm]

/-- §6.B. **Duality of the generators**: `Tr(A L(ρ)) = Tr(L'(A) ρ)`. -/
theorem lindblad_duality (H : Matrix n n ℂ) (W : ι → Matrix n n ℂ) (A ρ : Matrix n n ℂ) :
    (A * lindblad H W ρ).trace = (lindbladDual H W A * ρ).trace := by
  have hH : (A * ((-I) • (H * ρ - ρ * H))).trace = ((I • (H * A - A * H)) * ρ).trace := by
    have e : (A * (ρ * H)).trace = (H * A * ρ).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_smul,
      Matrix.trace_sub, e, Matrix.mul_assoc, smul_eq_mul]
    ring
  simp only [lindblad, lindbladDual, dissipator, dissipatorDual, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add, hH, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => dissipator_duality_one (W j) A ρ

/-- §6.B. `L'(1) = 0`: the dual generator kills the identity, the counterpart of trace
preservation. -/
theorem lindbladDual_one [DecidableEq n] (H : Matrix n n ℂ) (W : ι → Matrix n n ℂ) :
    lindbladDual H W 1 = 0 := by
  simp only [lindbladDual, dissipatorDual, Matrix.mul_one, Matrix.one_mul, sub_self, smul_zero,
    zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← two_smul ℂ ((W j)ᴴ * W j), smul_smul]
  norm_num

/-- One jump operator: the dissipation function is `[A, W]* [B, W]`. -/
theorem dissipation_one (W A B : Matrix n n ℂ) :
    (Wᴴ * (Aᴴ * B) * W - (1 / 2 : ℂ) • (Wᴴ * W * (Aᴴ * B) + Aᴴ * B * (Wᴴ * W))) -
        (Wᴴ * Aᴴ * W - (1 / 2 : ℂ) • (Wᴴ * W * Aᴴ + Aᴴ * (Wᴴ * W))) * B -
        Aᴴ * (Wᴴ * B * W - (1 / 2 : ℂ) • (Wᴴ * W * B + B * (Wᴴ * W))) =
      (A * W - W * A)ᴴ * (B * W - W * B) := by
  simp only [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, smul_add]
  module

/-- §6.C. **The dissipation function of the Lindblad form**:
`D(A, B) = L'(A* B) - L'(A*) B - A* L'(B) = Σⱼ [A, Wⱼ]* [B, Wⱼ]`; the Hamiltonian part drops out
because a commutator is a derivation. -/
theorem dissipation_function (H : Matrix n n ℂ) (W : ι → Matrix n n ℂ) (A B : Matrix n n ℂ) :
    lindbladDual H W (Aᴴ * B) - lindbladDual H W Aᴴ * B - Aᴴ * lindbladDual H W B =
      ∑ j, (A * W j - W j * A)ᴴ * (B * W j - W j * B) := by
  have hH : I • (H * (Aᴴ * B) - Aᴴ * B * H) - (I • (H * Aᴴ - Aᴴ * H)) * B -
      Aᴴ * (I • (H * B - B * H)) = 0 := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
      smul_sub]
    abel
  have hd : dissipatorDual W (Aᴴ * B) - dissipatorDual W Aᴴ * B - Aᴴ * dissipatorDual W B =
      ∑ j, (A * W j - W j * A)ᴴ * (B * W j - W j * B) := by
    simp only [dissipatorDual, Matrix.sum_mul, Matrix.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => dissipation_one (W j) A B
  have hsplit : lindbladDual H W (Aᴴ * B) - lindbladDual H W Aᴴ * B - Aᴴ * lindbladDual H W B =
      (I • (H * (Aᴴ * B) - Aᴴ * B * H) - (I • (H * Aᴴ - Aᴴ * H)) * B -
        Aᴴ * (I • (H * B - B * H))) +
      (dissipatorDual W (Aᴴ * B) - dissipatorDual W Aᴴ * B - Aᴴ * dissipatorDual W B) := by
    simp only [lindbladDual, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hsplit, hH, zero_add, hd]

/-- §6.C. `D(A, A) ≥ 0` for the Lindblad form: a sum of matrices `X* X`. -/
theorem dissipation_nonneg (H : Matrix n n ℂ) (W : ι → Matrix n n ℂ) (A : Matrix n n ℂ) :
    (lindbladDual H W (Aᴴ * A) - lindbladDual H W Aᴴ * A - Aᴴ * lindbladDual H W A).PosSemidef := by
  rw [dissipation_function]
  exact posSemidef_sum _ fun j _ => posSemidef_conjTranspose_mul_self _

/-- One Hermitian jump operator: `Tr(ρ G(ρ)) = -½ Tr([W, ρ]* [W, ρ])`. -/
theorem dissipative_one (W ρ : Matrix n n ℂ) (hW : W.IsHermitian) (hρ : ρ.IsHermitian) :
    (ρ * (W * ρ * Wᴴ - (1 / 2 : ℂ) • (Wᴴ * W * ρ + ρ * (Wᴴ * W)))).trace =
      -(1 / 2 : ℂ) * ((W * ρ - ρ * W)ᴴ * (W * ρ - ρ * W)).trace := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hW.eq, hρ.eq]
  have e1 : (W * (ρ * (W * ρ))).trace = (ρ * (W * (ρ * W))).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have e2 : (W * (ρ * (ρ * W))).trace = (ρ * (ρ * (W * W))).trace := by
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_add, Matrix.mul_assoc, e1, e2, smul_eq_mul]
  ring

/-- §6.C (Problem 19.34). **The dissipator is dissipative**: for Hermitian jump operators and a
Hermitian `ρ`, `Tr(ρ G(ρ)) = -½ Σⱼ Tr([Wⱼ, ρ]* [Wⱼ, ρ])`, and this number is real and `≤ 0`, so
the purity `Tr ρ²` can only decrease. -/
theorem dissipative (W : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) (hW : ∀ j, (W j).IsHermitian)
    (hρ : ρ.IsHermitian) :
    (ρ * dissipator W ρ).trace =
        -(1 / 2 : ℂ) * ∑ j, ((W j * ρ - ρ * W j)ᴴ * (W j * ρ - ρ * W j)).trace ∧
      (ρ * dissipator W ρ).trace ≤ 0 := by
  have h : (ρ * dissipator W ρ).trace =
      -(1 / 2 : ℂ) * ∑ j, ((W j * ρ - ρ * W j)ᴴ * (W j * ρ - ρ * W j)).trace := by
    simp only [dissipator, Matrix.trace_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => dissipative_one (W j) ρ (hW j) hρ
  refine ⟨h, ?_⟩
  rw [h]
  have hs : 0 ≤ ∑ j, ((W j * ρ - ρ * W j)ᴴ * (W j * ρ - ρ * W j)).trace :=
    Finset.sum_nonneg fun j _ => (posSemidef_conjTranspose_mul_self _).trace_nonneg
  have h2 : (-(1 / 2 : ℂ)) ≤ 0 := by
    rw [Complex.le_def]
    norm_num
  exact mul_nonpos_of_nonpos_of_nonneg h2 hs

/-- §6.B (the heuristic made exact). **The short-time Kraus expansion**: with
`K = iH + ½ Σ Wⱼ* Wⱼ`, `V₀ = 1 - dt K` and `Vⱼ = √dt Wⱼ`,
`V₀ ρ V₀* + dt Σ Wⱼ ρ Wⱼ* = ρ + dt L(ρ) + dt² K ρ K*`. -/
theorem short_time_kraus [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian)
    (W : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ) (dt : ℝ) :
    let K : Matrix n n ℂ := I • H + (1 / 2 : ℂ) • ∑ j, (W j)ᴴ * W j
    (1 - (dt : ℂ) • K) * ρ * (1 - (dt : ℂ) • K)ᴴ + (dt : ℂ) • ∑ j, W j * ρ * (W j)ᴴ =
      ρ + (dt : ℂ) • lindblad H W ρ + ((dt : ℂ) * dt) • (K * ρ * Kᴴ) := by
  intro K
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  have hS : (∑ j, (W j)ᴴ * W j)ᴴ = ∑ j, (W j)ᴴ * W j := by
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [conjTranspose_mul, conjTranspose_conjTranspose]
  have hK : Kᴴ = (-I) • H + (1 / 2 : ℂ) • ∑ j, (W j)ᴴ * W j := by
    simp only [K, conjTranspose_add, conjTranspose_smul, hH.eq, hS, h2, Complex.star_def,
      Complex.conj_I]
  have hL : lindblad H W ρ = (-I) • (H * ρ - ρ * H) + (∑ j, W j * ρ * (W j)ᴴ) -
      (1 / 2 : ℂ) • ((∑ j, (W j)ᴴ * W j) * ρ + ρ * ∑ j, (W j)ᴴ * W j) := by
    simp only [lindblad, dissipator, Finset.sum_sub_distrib, ← Finset.smul_sum,
      Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum]
    abel
  rw [hL, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal]
  generalize hKs : Kᴴ = K' at hK ⊢
  have hK0 : K = I • H + (1 / 2 : ℂ) • ∑ j, (W j)ᴴ * W j := rfl
  generalize (∑ j, (W j)ᴴ * W j) = S at hK hK0 ⊢
  generalize (∑ j, W j * ρ * (W j)ᴴ) = J
  clear_value K
  subst hK0 hK
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul,
    Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, smul_add, smul_sub,
    smul_smul]
  module

end Lindblad

/-! ## §6.D The qubit that dephases and the qubit that thermalizes -/

section QubitLindblad
open Real Filter Topology

/-- The Hamiltonian `H = ω |1⟩⟨1|` of the qubit. -/
def qubitH (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, (ω : ℂ)]

/-- The emission operator `|0⟩⟨1|`. -/
def lower : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- The absorption operator `|1⟩⟨0|`. -/
def raise : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The generator of pure dephasing with the jump operator `s σz`. -/
theorem dephasing_generator_aux (ω s : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    lindblad (qubitH ω) (fun _ : Fin 1 => (s : ℂ) • σz) ρ =
      !![0, (I * ω - 2 * (s : ℂ) ^ 2) * ρ 0 1; (-(I * ω) - 2 * (s : ℂ) ^ 2) * ρ 1 0, 0] := by
  ext i j
  simp only [lindblad, dissipator, Finset.univ_unique, Finset.sum_singleton, Matrix.add_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp [σz, qubitH] <;> ring

/-- §6.D. **Pure dephasing**, `W = √(γ/2) σz`: the Lindblad generator leaves the populations
alone and multiplies `ρ₀₁` by `iω - γ`. -/
theorem dephasing_generator (ω γ : ℝ) (hγ : 0 ≤ γ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    lindblad (qubitH ω) (fun _ : Fin 1 => (Real.sqrt (γ / 2) : ℂ) • σz) ρ =
      !![0, (I * ω - γ) * ρ 0 1; (-(I * ω) - γ) * ρ 1 0, 0] := by
  have h : ((Real.sqrt (γ / 2) : ℝ) : ℂ) ^ 2 = (γ : ℂ) / 2 := by
    exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ γ / 2)
  have e : 2 * ((γ : ℂ) / 2) = γ := by ring
  rw [dephasing_generator_aux, h, e]

/-- §6.D. The coherence `ρ₀₁(t) = e^{(iω - γ)t} ρ₀₁(0)` solves `ρ̇₀₁ = (iω - γ) ρ₀₁`, and its
modulus is `e^{-γt} |ρ₀₁(0)|`. -/
theorem coherence_decay (ω γ : ℝ) (b : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp ((I * ω - γ) * s) * b)
        ((I * ω - γ) * (Complex.exp ((I * ω - γ) * t) * b)) t ∧
      ‖Complex.exp ((I * ω - γ) * t) * b‖ = Real.exp (-γ * t) * ‖b‖ := by
  constructor
  · have h1 : HasDerivAt (fun s : ℝ => (I * ω - γ) * (s : ℂ)) (I * ω - γ) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (I * ω - γ)
    have h2 := (h1.cexp).mul_const b
    convert h2 using 1
    ring
  · rw [norm_mul, Complex.norm_exp]
    congr 2
    simp

/-- The generator of thermal relaxation with the jump operators `d |0⟩⟨1|` and `u |1⟩⟨0|`. -/
theorem thermal_generator_aux (ω d u : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    lindblad (qubitH ω) ![(d : ℂ) • lower, (u : ℂ) • raise] ρ =
      !![(d : ℂ) ^ 2 * ρ 1 1 - (u : ℂ) ^ 2 * ρ 0 0,
          (I * ω - ((d : ℂ) ^ 2 + (u : ℂ) ^ 2) / 2) * ρ 0 1;
        (-(I * ω) - ((d : ℂ) ^ 2 + (u : ℂ) ^ 2) / 2) * ρ 1 0,
          -(d : ℂ) ^ 2 * ρ 1 1 + (u : ℂ) ^ 2 * ρ 0 0] := by
  ext i j
  simp only [lindblad, dissipator, Fin.sum_univ_two, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  fin_cases i <;> fin_cases j <;> simp [lower, raise, qubitH] <;> ring

/-- The Lindblad generator of the thermalizing qubit: emission at the rate `Γ↓`, absorption at
the rate `Γ↑`. -/
noncomputable def thermalL (ω Γd Γu : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  lindblad (qubitH ω) ![(Real.sqrt Γd : ℂ) • lower, (Real.sqrt Γu : ℂ) • raise] ρ

/-- §6.D. **Thermal relaxation**: the Lindblad equation of the qubit, entry by entry:
`ρ̇₁₁ = -Γ↓ρ₁₁ + Γ↑ρ₀₀`, `ρ̇₀₁ = (iω - (Γ↓ + Γ↑)/2) ρ₀₁`. -/
theorem thermal_generator (ω Γd Γu : ℝ) (hd : 0 ≤ Γd) (hu : 0 ≤ Γu)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    thermalL ω Γd Γu ρ =
      !![Γd * ρ 1 1 - Γu * ρ 0 0, (I * ω - ((Γd : ℂ) + Γu) / 2) * ρ 0 1;
        (-(I * ω) - ((Γd : ℂ) + Γu) / 2) * ρ 1 0, -Γd * ρ 1 1 + Γu * ρ 0 0] := by
  have h1 : ((Real.sqrt Γd : ℝ) : ℂ) ^ 2 = (Γd : ℂ) := by exact_mod_cast Real.sq_sqrt hd
  have h2 : ((Real.sqrt Γu : ℝ) : ℂ) ^ 2 = (Γu : ℂ) := by exact_mod_cast Real.sq_sqrt hu
  rw [thermalL, thermal_generator_aux, h1, h2]

/-- §6.C, §6.D. **Detailed balance makes the Gibbs state stationary**: if
`Γ↑/Γ↓ = e^{-ω/T}`, then `L(ρ_T) = 0` for the Gibbs state of §2.D. -/
theorem thermal_stationary (ω T Γd : ℝ) (hd : 0 ≤ Γd) :
    thermalL ω Γd (Γd * Real.exp (-ω / T)) (gibbsQubit ω T) = 0 := by
  rw [thermal_generator ω Γd _ hd (mul_nonneg hd (Real.exp_pos _).le)]
  have hne : (1 + (Real.exp (-ω / T) : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 1 + Real.exp (-ω / T) := by positivity
    exact_mod_cast this.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gibbsQubit] <;> field_simp <;> ring

/-- §6.D. **The stationary state is unique**: for positive rates, the only matrix of trace one
with `L(ρ) = 0` is `diag(Γ↓, Γ↑)/(Γ↓ + Γ↑)`. -/
theorem thermal_unique (ω Γd Γu : ℝ) (hd : 0 < Γd) (hu : 0 < Γu)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hL : thermalL ω Γd Γu ρ = 0) (ht : ρ.trace = 1) :
    ρ = !![(Γd : ℂ) / (Γd + Γu), 0; 0, (Γu : ℂ) / (Γd + Γu)] := by
  rw [thermal_generator ω Γd Γu hd.le hu.le] at hL
  have h00 := congrFun (congrFun hL 0) 0
  have h01 := congrFun (congrFun hL 0) 1
  have h10 := congrFun (congrFun hL 1) 0
  simp at h00 h01 h10
  rw [Matrix.trace_fin_two] at ht
  have hsum : ((Γd : ℂ) + Γu) ≠ 0 := by
    have : (0 : ℝ) < Γd + Γu := by linarith
    exact_mod_cast this.ne'
  have hc1 : (I * ω - ((Γd : ℂ) + Γu) / 2) ≠ 0 := by
    intro hz
    have := congrArg Complex.re hz
    simp at this
    linarith
  have hc2 : (-(I * ω) - ((Γd : ℂ) + Γu) / 2) ≠ 0 := by
    intro hz
    have := congrArg Complex.re hz
    simp at this
    linarith
  have e01 : ρ 0 1 = 0 := by
    rcases h01 with h | h
    · exact absurd h hc1
    · exact h
  have e10 : ρ 1 0 = 0 := by
    rcases h10 with h | h
    · exact absurd h hc2
    · exact h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e01, e10]
  · rw [eq_div_iff hsum]
    linear_combination (Γd : ℂ) * ht - h00
  · rw [eq_div_iff hsum]
    linear_combination (Γu : ℂ) * ht + h00

/-- §6.D. **The populations relax exponentially**: with `p_∞ = Γ↑/(Γ↓ + Γ↑)`, the function
`p(t) = p_∞ + (p₀ - p_∞) e^{-(Γ↓ + Γ↑)t}` solves `ṗ = -Γ↓ p + Γ↑ (1 - p)`, the equation of `ρ₁₁`
when `ρ₀₀ = 1 - ρ₁₁`. -/
theorem population_relaxation (Γd Γu p₀ : ℝ) (h : Γd + Γu ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Γu / (Γd + Γu) + (p₀ - Γu / (Γd + Γu)) * Real.exp (-(Γd + Γu) * s))
      (-Γd * (Γu / (Γd + Γu) + (p₀ - Γu / (Γd + Γu)) * Real.exp (-(Γd + Γu) * t)) +
        Γu * (1 - (Γu / (Γd + Γu) + (p₀ - Γu / (Γd + Γu)) * Real.exp (-(Γd + Γu) * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(Γd + Γu) * s) (-(Γd + Γu)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(Γd + Γu))
  have h2 := ((h1.exp).const_mul (p₀ - Γu / (Γd + Γu))).const_add (Γu / (Γd + Γu))
  convert h2 using 1
  field_simp
  ring

/-- §6.D, §7.C. **Thermalization of the populations**: for positive total rate,
`p(t) → Γ↑/(Γ↓ + Γ↑)` as `t → ∞`, whatever the initial value. -/
theorem population_limit (Γd Γu p₀ : ℝ) (h : 0 < Γd + Γu) :
    Tendsto (fun s : ℝ => Γu / (Γd + Γu) + (p₀ - Γu / (Γd + Γu)) * Real.exp (-(Γd + Γu) * s))
      atTop (𝓝 (Γu / (Γd + Γu))) := by
  have h1 : Tendsto (fun s : ℝ => (Γd + Γu) * s) atTop atTop := tendsto_id.const_mul_atTop h
  have h2 : Tendsto (fun s : ℝ => Real.exp (-(Γd + Γu) * s)) atTop (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun s => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have h3 := (h2.const_mul (p₀ - Γu / (Γd + Γu))).const_add (Γu / (Γd + Γu))
  simpa using h3

/-- §6.D, §7.A. **Decoherence**: the coherence of the thermalizing qubit tends to zero,
`|e^{(iω - κ)t} b| → 0` for `κ > 0` (here `κ = (Γ↓ + Γ↑)/2`, half the rate of the populations). -/
theorem coherence_limit (ω κ : ℝ) (hκ : 0 < κ) (b : ℂ) :
    Tendsto (fun t : ℝ => ‖Complex.exp ((I * ω - κ) * t) * b‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => κ * s) atTop atTop := tendsto_id.const_mul_atTop hκ
  have h2 : Tendsto (fun s : ℝ => Real.exp (-κ * s)) atTop (𝓝 0) := by
    refine (tendsto_exp_neg_atTop_nhds_zero.comp h1).congr fun s => ?_
    simp only [Function.comp_apply]
    congr 1
    ring
  have h3 := h2.mul_const ‖b‖
  rw [zero_mul] at h3
  refine h3.congr fun t => ?_
  exact ((coherence_decay ω κ b t).2).symm

/-- §6.D. **Detailed balance gives the Boltzmann weights**: if `Γ↑ = Γ↓ e^{-ω/T}`, the
stationary populations are those of the Gibbs state, and the Bloch vector ends at
`(0, 0, tanh(ω/2T))`. -/
theorem detailed_balance (ω T Γd : ℝ) (hd : 0 < Γd) (hT : T ≠ 0) :
    Γd / (Γd + Γd * Real.exp (-ω / T)) = 1 / (1 + Real.exp (-ω / T)) ∧
      Γd / (Γd + Γd * Real.exp (-ω / T)) -
          Γd * Real.exp (-ω / T) / (Γd + Γd * Real.exp (-ω / T)) =
        Real.tanh (ω / (2 * T)) := by
  have he := Real.exp_pos (-ω / T)
  have h1 : Γd / (Γd + Γd * Real.exp (-ω / T)) = 1 / (1 + Real.exp (-ω / T)) := by
    field_simp
  have h2 : Γd * Real.exp (-ω / T) / (Γd + Γd * Real.exp (-ω / T)) =
      1 - 1 / (1 + Real.exp (-ω / T)) := by
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [h2, h1, gibbs_population ω T hT]
  ring

/-- §6.C, §6.D. Only the multiples of `1` commute with both jump operators `|0⟩⟨1|` and
`|1⟩⟨0|`: the criterion for a unique stationary state. -/
theorem commutant_trivial (A : Matrix (Fin 2) (Fin 2) ℂ) (h1 : A * lower = lower * A)
    (h2 : A * raise = raise * A) : A = A 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have a : A 1 0 = 0 := by
    have := congrFun (congrFun h1 0) 0
    simp [lower, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this.symm
  have b : A 1 1 = A 0 0 := by
    have := congrFun (congrFun h1 0) 1
    simp [lower, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this.symm
  have c : A 0 1 = 0 := by
    have := congrFun (congrFun h2 0) 0
    simp [raise, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c]

end QubitLindblad

/-! ## §7 Decoherence -/

section Decoherence
open Filter Topology
variable {m k : Type*} [Fintype m] [Fintype k]

omit [Fintype m] in
/-- §7.B. **The environment-overlap formula**: for `Ψ = Σ_i c_i φ_i ⊗ e_i` the reduced matrix is
`[ρ]_{ij} = c_i c̄_j ⟨e_j, e_i⟩`: the coherences are multiplied by the overlaps of the records. -/
theorem record_overlap (c : m → ℂ) (e : m → k → ℂ) (i j : m) :
    ptrace (vecMulVec (fun p : m × k => c p.1 * e p.1 p.2)
        (star fun p : m × k => c p.1 * e p.1 p.2)) i j =
      c i * star (c j) * (star (e j) ⬝ᵥ e i) := by
  simp only [ptrace, vecMulVec_apply, Pi.star_apply, star_mul', dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- §7.B. `N` independent records with the overlap `c`, `|c| < 1`, give the total overlap
`c^N → 0` (Mathlib's `tendsto_pow_atTop_nhds_zero_of_norm_lt_one`). -/
theorem records_decay (c : ℂ) (hc : ‖c‖ < 1) : Tendsto (fun N : ℕ => c ^ N) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc

omit [Fintype k] in
/-- §7.A. The mean as a double sum over the preferred basis:
`Tr(Aρ) = Σ_{m,n} ρ_{mn} A_{nm}`. -/
theorem mean_entries (A ρ : Matrix m m ℂ) : (A * ρ).trace = ∑ i, ∑ j, ρ i j * A j i := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype k] in
/-- §7.A. **After decoherence the mean is a classical sum**: for a state that is diagonal in the
preferred basis, `Tr(Aρ) = Σ_m p_m A_{mm}`. -/
theorem decohered_mean [DecidableEq m] (A : Matrix m m ℂ) (p : m → ℂ) :
    (A * diagonal p).trace = ∑ i, p i * A i i := by
  simp [Matrix.trace, mul_comm]

end Decoherence

end QMStatistics
