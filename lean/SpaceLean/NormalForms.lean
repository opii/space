/-
Normal forms of a matrix (lesson `normal_forms_jordan_schur`): what can be made diagonal, what only triangular, and what
neither.

* `Diagonalizable`: `A = P D P⁻¹`. A nonzero nilpotent matrix is not (`nilpotent_not_diagonalizable`),
  and neither is a matrix with `(A - a)(A - b) ≠ 0 = ((A - a)(A - b))²` (`not_diagonalizable_of_sq_zero`).
* The spectral theorem, from Mathlib: a Hermitian matrix is unitarily diagonal with real eigenvalues
  (`spectral_hermitian`), a real symmetric one orthogonally (`spectral_symmetric`).
* Schur's theorem in every dimension: every complex matrix is unitarily upper triangular
  (`schur_matrix`, from the operator form `schur_flag`); a normal triangular matrix is diagonal
  (`normal_triangular`), which gives the spectral theorem for normal matrices (`spectral_normal`).
* One `3 × 3` example in the three forms: Jordan, Schur, and the splitting `A = S + N`.
* Forms are not operators: a pair of forms with a definite one has real roots (`definite_pair`), a pair
  without one can give a Jordan block (`indefinite_pair`).
* The counts and the Petrov types used in lessons `normal_forms_jordan_schur` and `rotating_frames_torsion_crystals`.

Mathlib has no Jordan normal form and no Schur decomposition yet (the second is proved here); it has
the Jordan–Chevalley decomposition (`Module.End.exists_isNilpotent_isSemisimple`).
-/
import Mathlib

namespace NormalForms

open Matrix

/-! ## Diagonalizable matrices -/

section Diagonalizable
variable {n K : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- `A = P D P⁻¹` with `D` diagonal. -/
def Diagonalizable (A : Matrix n n K) : Prop :=
  ∃ (P Q : Matrix n n K) (d : n → K), P * Q = 1 ∧ A = P * diagonal d * Q

/-- A nonzero matrix with `N² = 0` is not diagonalizable: a diagonal matrix with the square zero
is zero. -/
theorem nilpotent_not_diagonalizable (N : Matrix n n K) (hN : N ≠ 0)
    (h2 : N * N = 0) :
    ¬ Diagonalizable N := by
  rintro ⟨P, Q, d, hPQ, rfl⟩
  apply hN
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  have hD : diagonal d * diagonal d = 0 := by
    have h3 := congrArg (fun M => Q * M * P) h2
    simp only [mul_zero, zero_mul] at h3
    calc diagonal d * diagonal d
        = (Q * P) * diagonal d * (Q * P) * diagonal d * (Q * P) := by simp [hQP]
      _ = Q * (P * diagonal d * Q * (P * diagonal d * Q)) * P := by
          simp only [Matrix.mul_assoc]
      _ = 0 := h3
  have hd : ∀ i, d i = 0 := by
    intro i
    have h4 := congrFun (congrFun hD i) i
    simpa [diagonal_mul_diagonal] using h4
  have h5 : diagonal d = 0 := by
    ext i j; by_cases h : i = j <;> simp [diagonal, h, hd]
  simp [h5]

/-- If `A` is diagonalizable, so is `(A - a)(A - b)`, by the same `P`. -/
theorem Diagonalizable.quadratic {A : Matrix n n K} (h : Diagonalizable A) (a b : K) :
    Diagonalizable ((A - a • 1) * (A - b • 1)) := by
  obtain ⟨P, Q, d, hPQ, rfl⟩ := h
  have hQP : Q * P = 1 := mul_eq_one_comm.mp hPQ
  refine ⟨P, Q, fun i => (d i - a) * (d i - b), hPQ, ?_⟩
  have key : ∀ c : K, P * diagonal d * Q - c • 1 = P * diagonal (fun i => d i - c) * Q := by
    intro c
    have e : diagonal (fun i => d i - c) = diagonal d - c • (1 : Matrix n n K) := by
      ext i j; by_cases h : i = j <;> simp [diagonal, h]
    rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hPQ]
  rw [key a, key b]
  calc P * diagonal (fun i => d i - a) * Q * (P * diagonal (fun i => d i - b) * Q)
      = P * diagonal (fun i => d i - a) * (Q * P) * diagonal (fun i => d i - b) * Q := by
        simp only [Matrix.mul_assoc]
    _ = P * diagonal (fun i => (d i - a) * (d i - b)) * Q := by
        rw [hQP, Matrix.mul_one, Matrix.mul_assoc P, diagonal_mul_diagonal]

/-- A matrix with `(A - a)(A - b) ≠ 0` whose square vanishes is not diagonalizable: the eigenvalue
`a` (or `b`) has too few eigenvectors. -/
theorem not_diagonalizable_of_sq_zero (A : Matrix n n K) (a b : K)
    (h0 : (A - a • 1) * (A - b • 1) ≠ 0)
    (h2 : (A - a • 1) * (A - b • 1) * ((A - a • 1) * (A - b • 1)) = 0) : ¬ Diagonalizable A :=
  fun h => nilpotent_not_diagonalizable _ h0 h2 (h.quadratic a b)

end Diagonalizable

/-- The curvature operator of a plane gravitational wave (lesson `rotating_frames_torsion_crystals`, §2.C) is nilpotent, hence not
diagonalizable: no change of frame makes it diagonal. -/
theorem ppwave_not_diagonalizable :
    ¬ Diagonalizable (!![(1 : ℝ), -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  refine nilpotent_not_diagonalizable _ ?_ ?_
  · intro h
    have := congrFun (congrFun h 0) 0
    simp at this
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Two distinct roots: if `(A - λ)(A - μ) = 0` with `λ ≠ μ`, then `P = (A - μ)/(λ - μ)` and
`Q = (A - λ)/(μ - λ)` are complementary projections and `A = λ P + μ Q`. -/
theorem two_roots_projectors {R : Type*} [Ring R] [Algebra ℝ R] (A : R) (lam mu : ℝ)
    (hne : lam ≠ mu) (hA : (A - lam • 1) * (A - mu • 1) = 0) :
    (1 / (lam - mu)) • (A - mu • (1 : R)) + (1 / (mu - lam)) • (A - lam • (1 : R)) = 1 ∧
    lam • ((1 / (lam - mu)) • (A - mu • (1 : R))) + mu • ((1 / (mu - lam)) • (A - lam • (1 : R))) = A ∧
    ((1 / (mu - lam)) • (A - lam • (1 : R))) * ((1 / (lam - mu)) • (A - mu • (1 : R))) = 0 := by
  have h1 : lam - mu ≠ 0 := sub_ne_zero.mpr hne
  have h2 : mu - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  refine ⟨?_, ?_, ?_⟩
  · have e : 1 / (mu - lam) = -(1 / (lam - mu)) := by field_simp; ring
    rw [e, neg_smul, ← sub_eq_add_neg, ← smul_sub]
    have e2 : A - mu • (1 : R) - (A - lam • (1 : R)) = (lam - mu) • (1 : R) := by module
    rw [e2, smul_smul, one_div, inv_mul_cancel₀ h1, one_smul]
  · have e : 1 / (mu - lam) = -(1 / (lam - mu)) := by field_simp; ring
    rw [e]
    have e3 : lam • (1 / (lam - mu)) • (A - mu • (1 : R)) + mu • (-(1 / (lam - mu))) • (A - lam • (1 : R))
        = ((lam - mu) * (1 / (lam - mu))) • A := by module
    rw [e3, mul_one_div_cancel h1, one_smul]
  · rw [smul_mul_smul_comm, hA, smul_zero]

/-- Cayley–Hamilton for a `2 × 2` matrix: `A² = (tr A) A - (det A) 1`. -/
theorem cayley_hamilton_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring

/-! ## The spectral theorem (Mathlib) -/

/-- **The spectral theorem.** A Hermitian matrix is `U D U*` with `U` unitary and `D` real
diagonal: its eigenvectors can be chosen orthonormal. -/
theorem spectral_hermitian {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (hA : A.IsHermitian) :
    ∃ U : Matrix n n ℂ, U ∈ Matrix.unitaryGroup n ℂ ∧ ∃ d : n → ℝ,
      A = U * diagonal (fun i => (d i : ℂ)) * star U := by
  refine ⟨hA.eigenvectorUnitary, hA.eigenvectorUnitary.2, hA.eigenvalues, ?_⟩
  have h := hA.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  exact h

/-- The real case: a symmetric real matrix is `U D Uᵀ` with `U` orthogonal. -/
theorem spectral_symmetric {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ)
    (hA : A.IsSymm) :
    ∃ U : Matrix n n ℝ, U ∈ Matrix.orthogonalGroup n ℝ ∧ ∃ d : n → ℝ,
      A = U * diagonal d * Uᵀ := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA
  refine ⟨hH.eigenvectorUnitary, hH.eigenvectorUnitary.2, hH.eigenvalues, ?_⟩
  have h := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The eigenvalues of a real symmetric `2 × 2` matrix are real: the discriminant of
`λ² - (a + d)λ + (ad - b²)` is `(a - d)² + 4b² ≥ 0`. -/
theorem symmetric_two_discriminant (a b d : ℝ) :
    (a + d) ^ 2 - 4 * (a * d - b ^ 2) = (a - d) ^ 2 + 4 * b ^ 2 ∧ 0 ≤ (a - d) ^ 2 + 4 * b ^ 2 :=
  ⟨by ring, by positivity⟩

/-! ## Schur's induction -/

/-- **The step of Schur's induction.** If the column `j` of a unitary `U` is an eigenvector of `A`
with the eigenvalue `μ`, then the column `j` of `U* A U` is `μ` on the diagonal and zero
elsewhere. -/
theorem schur_step {n : Type*} [Fintype n] [DecidableEq n] (A U : Matrix n n ℂ)
    (hU : star U * U = 1) (j : n) (mu : ℂ)
    (hv : A *ᵥ (fun i => U i j) = mu • (fun i => U i j)) (i : n) :
    (star U * A * U) i j = if i = j then mu else 0 := by
  have h1 : (star U * A * U) i j = (star U *ᵥ (A *ᵥ (fun k => U k j))) i := by
    rw [Matrix.mul_assoc]; rfl
  have h2 : (star U *ᵥ (fun k => U k j)) i = (star U * U) i j := rfl
  rw [h1, hv, Matrix.mulVec_smul, Pi.smul_apply, h2, hU, Matrix.one_apply]
  simp

/-- A normal upper triangular `2 × 2` matrix is diagonal: compare the corner entries of `T T*`
and `T* T`. With Schur's theorem this is the spectral theorem for normal matrices. -/
theorem normal_triangular_two (a b d : ℂ)
    (h : !![a, b; 0, d] * (!![a, b; 0, d])ᴴ = (!![a, b; 0, d])ᴴ * !![a, b; 0, d]) : b = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  have h1 : b * (starRingEnd ℂ) b = 0 := by linear_combination h00
  simpa using h1

/-! ## Schur's theorem in every dimension -/

section Schur
open Module
open scoped InnerProductSpace

/-- **Schur's theorem, operator form.** Every operator of a complex inner product space of
dimension `n` has an orthonormal basis `v` with `T (v j)` in the span of `v 0, …, v j`. Induction:
take a unit eigenvector `e`, and apply the statement to the compression of `T` to `e^⊥`. -/
theorem schur_flag : ∀ (n : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E], finrank ℂ E = n → ∀ T : E →ₗ[ℂ] E,
    ∃ v : Fin n → E, Orthonormal ℂ v ∧
      ∀ j, T (v j) ∈ Submodule.span ℂ (v '' {i | i ≤ j}) := by
  intro n
  induction n with
  | zero =>
    intro E _ _ _ _ T
    exact ⟨Fin.elim0, by simp, fun j => j.elim0⟩
  | succ n ih =>
    intro E _ _ _ hn T
    have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx0 : x ≠ 0 := hx.2
    have hTx : T x = μ • x := hx.apply_eq_smul
    set e : E := ((‖x‖⁻¹ : ℝ) : ℂ) • x with he
    have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hne : ‖e‖ = 1 := by
      rw [he, norm_smul]; simp [hnx]
    have he0 : e ≠ 0 := by
      intro h; rw [h, norm_zero] at hne; exact zero_ne_one hne
    have hTe : T e = μ • e := by
      rw [he, map_smul, hTx, smul_comm]
    set W : Submodule ℂ E := (ℂ ∙ e)ᗮ with hW
    have : Fact (finrank ℂ E = n + 1) := ⟨hn⟩
    have hWn : finrank ℂ W = n := Submodule.finrank_orthogonal_span_singleton he0
    let T' : W →ₗ[ℂ] W := (W.orthogonalProjectionOnto : E →L[ℂ] W).toLinearMap ∘ₗ T ∘ₗ W.subtype
    obtain ⟨w, hw, hwT⟩ := ih W hWn T'
    refine ⟨Fin.cons e (fun i => (w i : E)), ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [inner_self_eq_norm_sq_to_K, hne]
      · have : ⟪e, (w j : E)⟫_ℂ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp (w j).2
        simpa [Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm] using this
      · have : ⟪(w i : E), e⟫_ℂ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_left.mp (w i).2
        simpa [Fin.succ_ne_zero] using this
      · have h := (orthonormal_iff_ite.mp hw) i j
        simpa [Fin.succ_inj, Submodule.coe_inner] using h
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        rw [hTe]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, by simp⟩)
      · simp only [Fin.cons_succ]
        set S := Submodule.span ℂ ((Fin.cons e (fun i => (w i : E)) : Fin (n + 1) → E) ''
          {i | i ≤ j.succ}) with hS
        have h1 : T (w j : E) - (W.orthogonalProjectionOnto (T (w j : E)) : E) ∈ S := by
          have hm : T (w j : E) - (W.orthogonalProjectionOnto (T (w j : E)) : E) ∈ Wᗮ :=
            by simp
          have hm' : Wᗮ = ℂ ∙ e := by rw [hW, Submodule.orthogonal_orthogonal]
          rw [hm'] at hm
          obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hm
          rw [← hc]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, by simp⟩)
        have h2 : (W.orthogonalProjectionOnto (T (w j : E)) : E) ∈ S := by
          have h3 : T' (w j) ∈ Submodule.span ℂ (w '' {i | i ≤ j}) := hwT j
          have h4 : (W.subtype (T' (w j))) ∈
              (Submodule.span ℂ (w '' {i | i ≤ j})).map W.subtype := Submodule.mem_map_of_mem h3
          rw [Submodule.map_span] at h4
          refine Submodule.span_mono ?_ h4
          rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
          exact ⟨i.succ, by simpa using hi, by simp⟩
        have := Submodule.add_mem _ h1 h2
        simpa using this

/-- In an orthonormal basis of this kind the matrix of `T` is upper triangular. -/
theorem schur_triangular {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hn : finrank ℂ E = n) (T : E →ₗ[ℂ] E) :
    ∃ v : Fin n → E, Orthonormal ℂ v ∧ ∀ i j, j < i → ⟪v i, T (v j)⟫_ℂ = 0 := by
  obtain ⟨v, hv, hT⟩ := schur_flag n E hn T
  refine ⟨v, hv, fun i j hij => ?_⟩
  have h : ∀ y ∈ Submodule.span ℂ (v '' {k | k ≤ j}), ⟪v i, y⟫_ℂ = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, hk, rfl⟩ := hy
      exact hv.2 (by intro h; subst h; exact absurd hij (not_lt.mpr hk))
    | zero => simp
    | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
  exact h _ (hT j)

/-- **Schur's theorem.** Every complex square matrix is unitarily similar to an upper triangular
one: `U* A U` vanishes below the diagonal. -/
theorem schur_matrix (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, star U * U = 1 ∧
      ∀ i j, j < i → (star U * A * U) i j = 0 := by
  obtain ⟨v, hv, hT⟩ := schur_triangular (E := EuclideanSpace ℂ (Fin n)) (n := n) (by simp)
    (Matrix.toEuclideanLin A)
  have hin : ∀ x y : EuclideanSpace ℂ (Fin n), ⟪x, y⟫_ℂ = ∑ k, star (x k) * y k := by
    intro x y
    simp [PiLp.inner_apply, mul_comm]
  refine ⟨Matrix.of fun i j => v j i, ?_, ?_⟩
  · ext i j
    have h := (orthonormal_iff_ite.mp hv) i j
    rw [hin] at h
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  · intro i j hij
    have h := hT i j hij
    rw [hin] at h
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h

/-- A normal upper triangular matrix is diagonal, in every dimension: compare the diagonal entries
of `T T*` and `T* T`, row by row. -/
theorem normal_triangular {n : ℕ} (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : ∀ i j, j < i → T i j = 0) (hN : T * Tᴴ = Tᴴ * T) :
    ∀ i j, i < j → T i j = 0 := by
  suffices H : ∀ m (i : Fin n), i.val = m → ∀ j, i < j → T i j = 0 from fun i j => H i.val i rfl j
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi j hij
    have key : ∑ k, T i k * (starRingEnd ℂ) (T i k) = ∑ k, (starRingEnd ℂ) (T k i) * T k i := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hN i) i
    have h1 : ∑ k, Complex.normSq (T i k) = ∑ k, Complex.normSq (T k i) := by
      apply Complex.ofReal_injective
      push_cast
      simp only [← Complex.mul_conj]
      rw [key]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)
    have h2 : ∑ k, Complex.normSq (T k i) = Complex.normSq (T i i) := by
      refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
      rcases lt_or_gt_of_ne hk with h | h
      · rw [ih k.val (by rw [← hi]; exact h) k rfl i h]; simp
      · rw [hT k i h]; simp
    have h3 : ∑ k ∈ Finset.univ.erase i, Complex.normSq (T i k) = 0 := by
      have := Finset.add_sum_erase Finset.univ (fun k => Complex.normSq (T i k)) (Finset.mem_univ i)
      linarith
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg _)).mp h3 j
      (by simp [ne_of_gt hij])
    exact Complex.normSq_eq_zero.mp h4

/-- **The spectral theorem for normal matrices**, from Schur's theorem: if `A A* = A* A`, then
`U* A U` is diagonal for a unitary `U`. -/
theorem spectral_normal (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A * Aᴴ = Aᴴ * A) :
    ∃ U : Matrix (Fin n) (Fin n) ℂ, star U * U = 1 ∧
      ∀ i j, i ≠ j → (star U * A * U) i j = 0 := by
  obtain ⟨U, hU, hT⟩ := schur_matrix n A
  refine ⟨U, hU, ?_⟩
  rw [Matrix.star_eq_conjTranspose] at hU hT ⊢
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hN : Uᴴ * A * U * (Uᴴ * A * U)ᴴ = (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) := by
    calc Uᴴ * A * U * (Uᴴ * A * U)ᴴ = Uᴴ * A * (U * Uᴴ) * Aᴴ * U := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * (A * Aᴴ) * U := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Uᴴ * (Aᴴ * A) * U := by rw [hA]
      _ = Uᴴ * Aᴴ * (U * Uᴴ) * A * U := by rw [hUU]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Uᴴ * A * U)ᴴ * (Uᴴ * A * U) := by
          simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact normal_triangular _ hT hN i j h
  · exact hT i j h

end Schur

/-! ## One matrix in three forms -/

/-- The example of lesson `normal_forms_jordan_schur`: eigenvalues `2, 2, 1`, and only one eigenvector for `2`. -/
def exA : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, -1; 2, 2, -1; 2, 0, 1]
/-- A Jordan basis: an eigenvector for `2`, a generalized one, an eigenvector for `1`. -/
def exP : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 2, 1, 1; 2, 0, 1]
/-- The Jordan form. -/
def exJ : Matrix (Fin 3) (Fin 3) ℝ := !![2, 1, 0; 0, 2, 0; 0, 0, 1]
/-- An orthogonal (and symmetric) matrix with rational entries. -/
noncomputable def exU : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 3, 2 / 3, 2 / 3; 2 / 3, 1 / 3, -2 / 3; 2 / 3, -2 / 3, 1 / 3]
/-- The Schur form. -/
def exT : Matrix (Fin 3) (Fin 3) ℝ := !![2, 3, 1; 0, 2, -1; 0, 0, 1]
/-- The diagonalizable part. -/
def exS : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 2, 0, 1; 2, -2, 3]
/-- The nilpotent part. -/
def exN : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, -1; 0, 2, -2; 0, 2, -2]

/-- The Jordan form: `A P = P J` with `det P = 1`. -/
theorem example_jordan : exA * exP = exP * exJ ∧ exP.det = 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exA, exP, exJ, Matrix.mul_apply, Fin.sum_univ_three]
  · norm_num [exP, Matrix.det_fin_three]

/-- The Schur form: `A = U T Uᵀ` with `Uᵀ U = 1` and `T` upper triangular. -/
theorem example_schur : exA = exU * exT * exUᵀ ∧ exUᵀ * exU = 1 := by
  constructor <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exA, exU, exT, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- The splitting: `A = S + N` with `S N = N S`, `N² = 0`, and `S` diagonal in the basis `P`. -/
theorem example_split :
    exA = exS + exN ∧ exS * exN = exN * exS ∧ exN * exN = 0 ∧
      exS * exP = exP * !![2, 0, 0; 0, 2, 0; 0, 0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exA, exS, exN, exP, Matrix.mul_apply, Fin.sum_univ_three]

/-- The nilpotent part is `(A - 2)(A - 1)`, a polynomial in `A`. -/
theorem example_nilpotent : (exA - (2 : ℝ) • 1) * (exA - (1 : ℝ) • 1) = exN := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [exA, exN, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- The example is not diagonalizable. -/
theorem example_not_diagonalizable : ¬ Diagonalizable exA := by
  refine not_diagonalizable_of_sq_zero exA 2 1 ?_ ?_
  · rw [example_nilpotent]
    intro h
    have := congrFun (congrFun h 0) 1
    norm_num [exN] at this
  · rw [example_nilpotent]; exact example_split.2.2.1

/-! ## Why the Jordan form is not computed -/

/-- A Jordan block of order two with `ε` in the corner: its square is `ε`, so its eigenvalues are
`± √ε`, far from `0` for small `ε`. -/
theorem perturbed_block_two (ε : ℝ) :
    (!![0, 1; ε, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; ε, 0] = ε • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Order three: the cube is `ε`, the eigenvalues are the cube roots of `ε`. -/
theorem perturbed_block_three (ε : ℝ) :
    (!![0, 1, 0; 0, 0, 1; ε, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ) * !![0, 1, 0; 0, 0, 1; ε, 0, 0]
      * !![0, 1, 0; 0, 0, 1; ε, 0, 0] = ε • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-! ## Forms are not operators -/

/-- A pair of forms with `g` positive definite: the equation `det (h - λ g) = 0` has real roots.
Its discriminant, times `a²`, is a sum of squares. -/
theorem definite_pair (a b c p q r : ℝ) (ha : 0 < a)
    (hdet : 0 < a * c - b ^ 2) :
    0 ≤ (p * c + r * a - 2 * q * b) ^ 2
      - 4 * (a * c - b ^ 2) * (p * r - q ^ 2) := by
  have key : a ^ 2 * ((p * c + r * a - 2 * q * b) ^ 2 - 4 * (a * c - b ^ 2) * (p * r - q ^ 2))
      = (a ^ 2 * r - 2 * a * b * q + (2 * b ^ 2 - a * c) * p) ^ 2
        + 4 * (a * c - b ^ 2) * (a * q - b * p) ^ 2 := by ring
  have h1 : 0 ≤ a ^ 2 * ((p * c + r * a - 2 * q * b) ^ 2 - 4 * (a * c - b ^ 2) * (p * r - q ^ 2)) := by
    rw [key]; positivity
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

/-- A pair without a definite form: for `g = dx dy` (Lorentzian) and `h = dy²` the operator
`g⁻¹ h` is a Jordan block. -/
theorem indefinite_pair :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 ∧
    ¬ Diagonalizable ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; 0, 1]) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have e : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 0; 0, 1] = !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [e]
    refine nilpotent_not_diagonalizable _ ?_ ?_
    · intro h
      have := congrFun (congrFun h 0) 1
      simp at this
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- A pair without a definite form, second failure: for `g = diag(1, -1)` and `h = 2 dx dy` the
operator `g⁻¹ h` squares to `-1`, so its eigenvalues are `± i`. -/
theorem indefinite_pair_complex :
    ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0])
      * ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0]) = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-! ## Counts -/

/-- The number of independent components of the Riemann tensor in dimension `n`: symmetric pairs
of bivectors minus the first Bianchi identity. -/
theorem riemann_count (n : ℚ) :
    (n * (n - 1) / 2) * (n * (n - 1) / 2 + 1) / 2 - n * (n - 1) * (n - 2) * (n - 3) / 24
      = n ^ 2 * (n ^ 2 - 1) / 12 := by
  ring

/-- A metric has `n(n-1)/2` off-diagonal components and a change of coordinates has `n` free
functions: the count allows a diagonal metric exactly for `n ≤ 3`. -/
theorem orthogonal_count (n : ℕ) : n * (n - 1) ≤ 2 * n ↔ n ≤ 3 := by
  constructor
  · intro h
    by_contra hn
    have h3 : 3 ≤ n - 1 := by omega
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : 0 < n := by omega
    linarith
  · intro h
    interval_cases n <;> simp

/-! ## Petrov types: Jordan forms of a complex symmetric matrix -/

/-- Type N: a complex symmetric trace-free matrix with `Q² = 0`, `Q ≠ 0`. -/
theorem petrov_N :
    (!![(1 : ℂ), Complex.I, 0; Complex.I, -1, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℂ)
      * !![(1 : ℂ), Complex.I, 0; Complex.I, -1, 0; 0, 0, 0] = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- Type III: `Q³ = 0` but `Q² ≠ 0`, one Jordan block of order three. -/
theorem petrov_III :
    (!![(0 : ℂ), 1, 0; 1, 0, Complex.I; 0, Complex.I, 0] : Matrix (Fin 3) (Fin 3) ℂ)
      * !![(0 : ℂ), 1, 0; 1, 0, Complex.I; 0, Complex.I, 0]
      * !![(0 : ℂ), 1, 0; 1, 0, Complex.I; 0, Complex.I, 0] = 0 ∧
    (!![(0 : ℂ), 1, 0; 1, 0, Complex.I; 0, Complex.I, 0] : Matrix (Fin 3) (Fin 3) ℂ)
      * !![(0 : ℂ), 1, 0; 1, 0, Complex.I; 0, Complex.I, 0] ≠ 0 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this

/-- A trace-free matrix with the eigenvalues `a`, `b`, `-(a + b)`: `(tr Q²)³ - 6 (tr Q³)²` is twice
the square of the product of their differences. It vanishes exactly when two eigenvalues
coincide: the algebraically special types. -/
theorem algebraically_special (a b : ℝ) :
    (a ^ 2 + b ^ 2 + (a + b) ^ 2) ^ 3 - 6 * (a ^ 3 + b ^ 3 - (a + b) ^ 3) ^ 2
      = 2 * ((a - b) * (a + 2 * b) * (2 * a + b)) ^ 2 := by
  ring

end NormalForms
