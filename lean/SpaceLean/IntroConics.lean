/-
Eigenvalues, quadratic forms and conics
(lesson `eigenvalues_quadratic_forms_conics`).

* Eigenvalues: the characteristic equation, trace and determinant, diagonal
  form and powers, the shear and the rotation, symmetric matrices. The
  spectral theorem itself is `NormalForms.spectral_symmetric`.
* Quadratic forms: principal axes, extreme values, the law of inertia with
  its count of dimensions, the tests of positivity. Sylvester's test by the
  upper left corners (`positive_minors`) is not in Mathlib.
* Curves of the second order: `conic M x y` is the left side of the equation
  with the symmetric matrix `M`, `corner M` is the matrix `A` of its form,
  and `Becomes M C` says that a rotation and a translation turn the curve
  into the one described by `C`. One theorem for every row of the table, then
  focus and directrix, the polar equation and the orbits.
* Surfaces of the second order: `quadric A b k x` is the left side
  `⟨x, A x⟩ + 2 ⟨b, x⟩ + k`, `QuadricType` lists the seventeen types,
  `whole A b k` is the matrix `M` of order four. The sign of `det M` decides
  how many straight lines pass through a point (`lines_by_determinant`), and
  the Gaussian curvature is `-det M / |A x + b|⁴` (`quadric_curvature`).
-/
import Mathlib
import SpaceLean.NormalForms

namespace IntroConics

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ## Eigenvalues -/

/-- A number `l` is an eigenvalue of `A` exactly when `det (A - l) = 0`. -/
theorem eigenvalue_iff (A : Matrix n n ℝ) (l : ℝ) :
    (∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = l • v) ↔ (A - l • 1).det = 0 := by
  rw [← exists_mulVec_eq_zero_iff]
  simp [sub_mulVec, sub_eq_zero, smul_mulVec]

/-- The characteristic equation of a `2 × 2` matrix, and what its roots
know: if it has the roots `l₁` and `l₂`, their sum is the trace and their
product is the determinant. -/
theorem char_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ l : ℝ, (A - l • 1).det = l ^ 2 - A.trace * l + A.det) ∧
    ∀ l₁ l₂ : ℝ, (∀ l : ℝ, (A - l • 1).det = (l - l₁) * (l - l₂)) →
      A.trace = l₁ + l₂ ∧ A.det = l₁ * l₂ := by
  have h : ∀ l : ℝ, (A - l • 1).det = l ^ 2 - A.trace * l + A.det := by
    intro l
    simp [det_fin_two, trace_fin_two]
    ring
  refine ⟨h, fun l₁ l₂ hl => ?_⟩
  have h0 := (h 0).symm.trans (hl 0)
  have h1 := (h 1).symm.trans (hl 1)
  constructor <;> linarith

/-- In every order, over the complex numbers: the trace is the sum and the
determinant the product of the eigenvalues, each counted as often as it is
a root. -/
theorem trace_det_roots (A : Matrix n n ℂ) :
    A.trace = A.charpoly.roots.sum ∧ A.det = A.charpoly.roots.prod :=
  ⟨trace_eq_sum_roots_charpoly A, det_eq_prod_roots_charpoly A⟩

/-- Eigenvectors that belong to different eigenvalues are independent. -/
theorem eigenvectors_independent {ι : Type*} (A : Matrix n n ℝ)
    (l : ι → ℝ) (hl : Function.Injective l) (v : ι → n → ℝ)
    (h0 : ∀ i, v i ≠ 0) (hv : ∀ i, A *ᵥ v i = l i • v i) :
    LinearIndependent ℝ v :=
  Module.End.eigenvectors_linearIndependent' (toLin' A) l hl v fun i =>
    Module.End.hasEigenvector_iff.2
      ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hv i), h0 i⟩

/-- The equation `A P = P D` with a diagonal `D` says, column by column, that
the columns of `P` are eigenvectors of `A`. -/
theorem columns_eigen (A P : Matrix n n ℝ) (d : n → ℝ) :
    A * P = P * diagonal d ↔ ∀ i, A *ᵥ P.col i = d i • P.col i := by
  constructor
  · intro h i
    ext j
    have := congrFun (congrFun h j) i
    rw [mul_diagonal] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using this
  · intro h
    ext j i
    have := congrFun (h i) j
    rw [mul_diagonal]
    simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using this

/-- **A diagonal form is a basis of eigenvectors.** `A = P D P⁻¹` with a
diagonal `D` exactly when there is a basis of eigenvectors of `A`. -/
theorem diagonal_iff (A : Matrix n n ℝ) : NormalForms.Diagonalizable A ↔
    ∃ (v : Module.Basis n ℝ (n → ℝ)) (l : n → ℝ),
      ∀ i, A *ᵥ v i = l i • v i := by
  constructor
  · rintro ⟨P, Q, d, hPQ, h⟩
    have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
    have hAP : A * P = P * diagonal d := by
      rw [h, Matrix.mul_assoc, hQP, Matrix.mul_one]
    let e : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
      LinearEquiv.ofLinearMap P.mulVecLin Q.mulVecLin
        (by rw [← mulVecLin_mul, hPQ, mulVecLin_one])
        (by rw [← mulVecLin_mul, hQP, mulVecLin_one])
    refine ⟨(Pi.basisFun ℝ n).map e, d, fun i => ?_⟩
    have h1 : (Pi.basisFun ℝ n).map e i = P.col i := by simp [e]
    rw [h1]
    ext j
    have h2 := congrFun (congrFun hAP j) i
    rw [mul_diagonal] at h2
    simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using h2
  · rintro ⟨v, l, h⟩
    let P : Matrix n n ℝ := (Pi.basisFun ℝ n).toMatrix v
    have hPQ : P * v.toMatrix (Pi.basisFun ℝ n) = 1 :=
      Module.Basis.toMatrix_mul_toMatrix_flip _ _
    have hAP : A * P = P * diagonal l := by
      ext j i
      have h2 := congrFun (h i) j
      rw [mul_diagonal]
      simpa [P, mulVec, dotProduct, Matrix.mul_apply, mul_comm,
        Module.Basis.toMatrix_apply] using h2
    exact ⟨P, _, l, hPQ, by rw [← hAP, Matrix.mul_assoc, hPQ, Matrix.mul_one]⟩

/-- As many different eigenvalues as the order of the matrix are enough for a
diagonal form. -/
theorem distinct_diagonal (A : Matrix n n ℝ) (l : n → ℝ)
    (hl : Function.Injective l) (h : ∀ i, (A - l i • 1).det = 0) :
    NormalForms.Diagonalizable A := by
  have h1 : ∀ i, ∃ v : n → ℝ, v ≠ 0 ∧ A *ᵥ v = l i • v := by
    intro i
    obtain ⟨v, hv, h2⟩ := exists_mulVec_eq_zero_iff.2 (h i)
    exact ⟨v, hv, by simpa [sub_mulVec, sub_eq_zero, smul_mulVec] using h2⟩
  choose v hv hA using h1
  have hi : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' (toLin' A) l hl v fun i =>
      Module.End.hasEigenvector_iff.2
        ⟨Module.End.mem_eigenspace_iff.2 (by simpa using hA i), hv i⟩
  rw [diagonal_iff]
  rcases isEmpty_or_nonempty n with h0 | h0
  · exact ⟨Module.Basis.empty _, l, fun i => h0.elim i⟩
  · refine ⟨basisOfLinearIndependentOfCardEqFinrank hi (by simp), l,
      fun i => ?_⟩
    simpa using hA i

/-- They are not necessary: the identity has the only eigenvalue `1` and is
diagonal. -/
theorem identity_diagonal : NormalForms.Diagonalizable (1 : Matrix n n ℝ) ∧
    ∀ (l : ℝ) (v : n → ℝ), v ≠ 0 → (1 : Matrix n n ℝ) *ᵥ v = l • v →
      l = 1 := by
  refine ⟨(diagonal_iff 1).2 ⟨Pi.basisFun ℝ n, fun _ => 1, fun i => by
    rw [one_mulVec, one_smul]⟩, fun l v hv h => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have h1 : v i = l * v i := by simpa using congrFun h i
  have h2 : (1 - l) * v i = 0 := by linarith
  linarith [(mul_eq_zero.1 h2).resolve_right hi]

/-- Powers through a basis of eigenvectors: if the columns of `P` are
eigenvectors, `A P = P D`, then `A ^ k = P D ^ k P⁻¹`. -/
theorem power_diagonal (A P : Matrix n n ℝ) (d : n → ℝ)
    (hP : IsUnit P.det) (h : A * P = P * diagonal d) (k : ℕ) :
    A ^ k = P * diagonal (fun i => d i ^ k) * P⁻¹ := by
  have hk : A ^ k * P = P * diagonal (fun i => d i ^ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih,
        Matrix.mul_assoc, diagonal_mul_diagonal]
      simp [pow_succ]
  rw [← hk, Matrix.mul_assoc, mul_nonsing_inv P hP, Matrix.mul_one]

/-- The worked example: the matrix multiplies `(1, 1)` by `3` and keeps
`(1, -1)`; so its powers are known, the tenth one in whole numbers, and the
determinant of the tenth power is `3 ^ 10`. -/
theorem power_example :
    !![(2 : ℝ), 1; 1, 2] *ᵥ ![1, 1] = (3 : ℝ) • ![1, 1] ∧
    !![(2 : ℝ), 1; 1, 2] *ᵥ ![1, -1] = (1 : ℝ) • ![1, -1] ∧
    (∀ k : ℕ, !![(2 : ℝ), 1; 1, 2] ^ k = (1 / 2 : ℝ) •
      !![3 ^ k + 1, 3 ^ k - 1; 3 ^ k - 1, 3 ^ k + 1]) ∧
    !![(2 : ℤ), 1; 1, 2] ^ 10 = !![29525, 29524; 29524, 29525] ∧
    (29525 : ℤ) ^ 2 - 29524 ^ 2 = 3 ^ 10 := by
  refine ⟨?_, ?_, fun k => ?_, by decide +kernel, by norm_num⟩
  · ext i; fin_cases i <;> simp <;> norm_num
  · ext i; fin_cases i <;> simp <;> norm_num
  · induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> norm_num
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring

/-- A shear has one eigenvalue and one line of eigenvectors, so it has no
diagonal form; and its powers grow along that line in equal steps. -/
theorem shear_eigen {t : ℝ} (ht : t ≠ 0) :
    (∀ l x y : ℝ, ¬(x = 0 ∧ y = 0) →
      !![1, t; 0, 1] *ᵥ ![x, y] = l • ![x, y] → l = 1 ∧ y = 0) ∧
    ¬ NormalForms.Diagonalizable !![1, t; 0, 1] ∧
    ∀ k : ℕ, !![1, t; 0, 1] ^ k = !![1, k * t; 0, 1] := by
  have hE : ∀ l x y : ℝ, ¬(x = 0 ∧ y = 0) →
      !![1, t; 0, 1] *ᵥ ![x, y] = l • ![x, y] → l = 1 ∧ y = 0 := by
    intro l x y hv h
    have h1 : x + y * t = l * x := by simpa using congrFun h 0
    have h2 : y = l * y := by simpa using congrFun h 1
    by_cases hy : y = 0
    · refine ⟨?_, hy⟩
      have hx : x ≠ 0 := fun hx => hv ⟨hx, hy⟩
      subst hy
      have : (l - 1) * x = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_right hx
      linarith
    · exfalso
      have hl : l = 1 := by
        have : (l - 1) * y = 0 := by linarith
        have := (mul_eq_zero.1 this).resolve_right hy
        linarith
      subst hl
      exact mul_ne_zero ht hy (by linarith)
  refine ⟨hE, ?_, fun k => ?_⟩
  · rintro ⟨P, Q, d, hPQ, h⟩
    have hP : !![1, t; 0, 1] * P = P * diagonal d := by
      rw [h, Matrix.mul_assoc, mul_eq_one_comm.1 hPQ, Matrix.mul_one]
    have h0 : ∀ i, P 1 i = 0 := by
      intro i
      by_contra hi
      refine hi (hE (d i) (P 0 i) (P 1 i) (fun h => hi h.2) ?_).2
      have h1 := congrFun (congrFun hP 0) i
      have h2 := congrFun (congrFun hP 1) i
      rw [mul_diagonal] at h1 h2
      ext j
      fin_cases j
      · simpa [Matrix.mul_apply, mul_comm] using h1
      · simpa [Matrix.mul_apply, mul_comm] using h2
    have := congrFun (congrFun hPQ 1) 1
    simp [Matrix.mul_apply, h0] at this
  · induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
      ring

/-- A rotation that is not a half turn or a full turn keeps no line: it has
no real eigenvector. -/
theorem rotation_no_eigenvector {θ : ℝ} (h : Real.sin θ ≠ 0) (l : ℝ)
    (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] *ᵥ v ≠ l • v := by
  intro hl
  have h0 := (eigenvalue_iff _ l).1 ⟨v, hv, hl⟩
  rw [(char_two _).1 l] at h0
  simp [det_fin_two, trace_fin_two] at h0
  have : (l - Real.cos θ) ^ 2 + Real.sin θ ^ 2 = 0 := by linarith
  have h1 : 0 < Real.sin θ ^ 2 := by positivity
  nlinarith [sq_nonneg (l - Real.cos θ)]

/-- **The eigenvalues of a symmetric `2 × 2` matrix are real.** The
discriminant is a sum of squares, these are the two roots, and they are equal
only for a multiple of the identity. -/
theorem symmetric_two (a b d : ℝ) :
    (a + d) ^ 2 - 4 * (a * d - b ^ 2) = (a - d) ^ 2 + 4 * b ^ 2 ∧
    (∀ l : ℝ, (!![a, b; b, d] - l • 1).det =
      (l - ((a + d) / 2 + √((a - d) ^ 2 + 4 * b ^ 2) / 2)) *
      (l - ((a + d) / 2 - √((a - d) ^ 2 + 4 * b ^ 2) / 2))) ∧
    ((a - d) ^ 2 + 4 * b ^ 2 = 0 ↔ a = d ∧ b = 0) := by
  refine ⟨by ring, fun l => ?_, fun h => ?_, ?_⟩
  · have h : √((a - d) ^ 2 + 4 * b ^ 2) ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [(char_two _).1 l]
    simp [det_fin_two, trace_fin_two]
    linear_combination (1 / 4) * h
  · have h1 : (a - d) ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b]
    have h2 : b ^ 2 = 0 := by nlinarith [sq_nonneg (a - d), sq_nonneg b]
    exact ⟨by linarith [pow_eq_zero_iff two_ne_zero |>.1 h1],
      pow_eq_zero_iff two_ne_zero |>.1 h2⟩
  · rintro ⟨rfl, rfl⟩
    ring

omit [DecidableEq n] in
/-- Eigenvectors of a symmetric matrix that belong to different eigenvalues
are orthogonal, in every order. -/
theorem eigenvectors_orthogonal (A : Matrix n n ℝ) (hA : A.IsSymm)
    {l m : ℝ} (hlm : l ≠ m) {v w : n → ℝ} (hv : A *ᵥ v = l • v)
    (hw : A *ᵥ w = m • w) : v ⬝ᵥ w = 0 := by
  have h : (A *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  rw [hv, hw, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul] at h
  have : (l - m) * (v ⬝ᵥ w) = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hlm)

/-- In every order: a complex root of the characteristic equation of a real
symmetric matrix is real. -/
theorem symmetric_real (A : Matrix n n ℝ) (hA : A.IsSymm) (z : ℂ)
    (hz : (A.map ((↑) : ℝ → ℂ) - z • 1).det = 0) : z.im = 0 := by
  obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 hz
  have h1 : A.map ((↑) : ℝ → ℂ) *ᵥ v = z • v := by
    simpa [sub_mulVec, sub_eq_zero, smul_mulVec] using h
  have hH : (A.map ((↑) : ℝ → ℂ)).IsHermitian := by
    ext i j
    simp [conjTranspose_apply, hA.apply i j]
  have h2 := hH.im_star_dotProduct_mulVec_self v
  rw [h1, dotProduct_smul, smul_eq_mul] at h2
  have h3 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp [dotProduct, Complex.conj_mul']
  rw [h3] at h2
  change (z * ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ)).im = 0 at h2
  rw [Complex.im_mul_ofReal] at h2
  have h4 : 0 < ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun i _ => by positivity)
      ⟨i, Finset.mem_univ i, by have : 0 < ‖v i‖ := norm_pos_iff.2 hi
                                positivity⟩
  exact (mul_eq_zero.1 h2).resolve_right h4.ne'

/-- **The three types by the trace.** For `det A = 1` the characteristic
equation is `l² - tr A · l + 1 = 0`. For `|tr A| < 2` it has no real root,
for `|tr A| = 2` one, and for `|tr A| > 2` two, a number and its inverse. -/
theorem trace_types (A : Matrix (Fin 2) (Fin 2) ℝ) (h : A.det = 1) :
    (|A.trace| < 2 → ∀ l : ℝ, (A - l • 1).det ≠ 0) ∧
    (|A.trace| = 2 → ∀ l : ℝ, (A - l • 1).det = 0 ↔ l = A.trace / 2) ∧
    (2 < |A.trace| → ∃ k : ℝ, k ≠ 0 ∧ k ≠ k⁻¹ ∧
      ∀ l : ℝ, (A - l • 1).det = 0 ↔ l = k ∨ l = k⁻¹) := by
  have h1 := (char_two A).1
  simp only [h1, h]
  set t := A.trace
  refine ⟨fun ht l hl => ?_, fun ht l => ?_, fun ht => ?_⟩
  · have h2 : t ^ 2 < 2 ^ 2 := sq_lt_sq.2 (by simpa using ht)
    nlinarith [sq_nonneg (2 * l - t)]
  · have h2 : t ^ 2 = 4 := by rw [← sq_abs, ht]; norm_num
    have h3 : l ^ 2 - t * l + 1 = (l - t / 2) ^ 2 := by
      linear_combination -(1 / 4) * h2
    rw [h3, sq_eq_zero_iff, sub_eq_zero]
  · have h2 : 2 ^ 2 < t ^ 2 := sq_lt_sq.2 (by simpa using ht)
    have h3 : 0 < t ^ 2 - 4 := by linarith
    have h4 : √(t ^ 2 - 4) ^ 2 = t ^ 2 - 4 := Real.sq_sqrt h3.le
    set r := √(t ^ 2 - 4)
    have hr : 0 < r := Real.sqrt_pos.2 h3
    have h5 : (t + r) / 2 * ((t - r) / 2) = 1 := by
      linear_combination -(1 / 4) * h4
    have h6 : (t + r) / 2 ≠ 0 := left_ne_zero_of_mul_eq_one h5
    have h7 : ((t + r) / 2)⁻¹ = (t - r) / 2 := inv_eq_of_mul_eq_one_right h5
    refine ⟨(t + r) / 2, h6, ?_, fun l => ?_⟩
    · rw [h7]; intro h8; linarith
    · have h8 : l ^ 2 - t * l + 1 =
          (l - (t + r) / 2) * (l - (t - r) / 2) := by
        linear_combination -h5
      rw [h7, h8, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-! ## Quadratic forms -/

/-- The form `a x² + 2 b x y + d y²` and its symmetric matrix. -/
theorem form_two (a b d x y : ℝ) :
    ![x, y] ⬝ᵥ (!![a, b; b, d] *ᵥ ![x, y]) =
      a * x ^ 2 + 2 * b * x * y + d * y ^ 2 := by
  simp [dotProduct, Fin.sum_univ_two, mulVec]
  ring

/-- **One form, one symmetric matrix.** The matrix `(A + Aᵀ) / 2` has the
same form as `A`, and two symmetric matrices with the same form are equal. -/
theorem form_matrix :
    (∀ (A : Matrix n n ℝ) (v : n → ℝ),
      v ⬝ᵥ (((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ v) = v ⬝ᵥ (A *ᵥ v)) ∧
    ∀ A B : Matrix n n ℝ, A.IsSymm → B.IsSymm →
      (∀ v, v ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (B *ᵥ v)) → A = B := by
  constructor
  · intro A v
    have h : v ⬝ᵥ (Aᵀ *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rw [smul_mulVec, dotProduct_smul, add_mulVec, dotProduct_add, h,
      smul_eq_mul]
    ring
  · intro A B hA hB h
    have h1 : ∀ i, A i i = B i i := fun i => by
      simpa using h (Pi.single i 1)
    ext i j
    have h2 := h (Pi.single i 1 + Pi.single j 1)
    simp only [mulVec_add, dotProduct_add, add_dotProduct,
      mulVec_single_one, single_one_dotProduct, col_apply] at h2
    have h3 := hA.apply i j
    have h4 := hB.apply i j
    linarith [h1 i, h1 j]

omit [DecidableEq n] in
/-- In the new coordinates `v = P w` the form of `A` is the form of
`Pᵀ A P`. -/
theorem form_change (A P : Matrix n n ℝ) (w : n → ℝ) :
    (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) = w ⬝ᵥ ((Pᵀ * A * P) *ᵥ w) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec w Pᵀ,
    vecMul_transpose]

/-- **Principal axes.** For a symmetric matrix there is an orthogonal `Q`
whose columns are eigenvectors, and in the coordinates `v = Q w` the form
is a sum of squares with the eigenvalues as coefficients. -/
theorem principal_axes (A : Matrix n n ℝ) (hA : A.IsSymm) :
    ∃ Q ∈ orthogonalGroup n ℝ, ∃ l : n → ℝ,
      (∀ i, A *ᵥ Q.col i = l i • Q.col i) ∧
      ∀ w, (Q *ᵥ w) ⬝ᵥ (A *ᵥ (Q *ᵥ w)) = ∑ i, l i * w i ^ 2 := by
  obtain ⟨Q, hQ, l, h⟩ := NormalForms.spectral_symmetric A hA
  have hQ' : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' n ℝ).1 hQ
  have hAQ : A * Q = Q * diagonal l := by
    rw [h, Matrix.mul_assoc, hQ', Matrix.mul_one]
  refine ⟨Q, hQ, l, fun i => ?_, fun w => ?_⟩
  · ext j
    have := congrFun (congrFun hAQ j) i
    rw [mul_diagonal] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using this
  · rw [form_change, Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hQ',
      Matrix.one_mul]
    simp [dotProduct, mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The worked example: in the axes turned by `45°` the form
`2x² + 2xy + 2y²` is `3ξ² + η²`, and lengths are kept. -/
theorem turned_ellipse (ξ η : ℝ) :
    2 * ((ξ - η) / √2) ^ 2 + 2 * ((ξ - η) / √2) * ((ξ + η) / √2) +
      2 * ((ξ + η) / √2) ^ 2 = 3 * ξ ^ 2 + η ^ 2 ∧
    ((ξ - η) / √2) ^ 2 + ((ξ + η) / √2) ^ 2 = ξ ^ 2 + η ^ 2 := by
  have h : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : √(2 : ℝ) ≠ 0 := by positivity
  constructor <;> field_simp <;> rw [h] <;> ring

/-- The ellipse `2x² + 2xy + 2y² = 3` lies between the circles of the radii
`1` and `√3`, and touches both on the diagonals. -/
theorem ellipse_between_circles (x y : ℝ)
    (h : 2 * x ^ 2 + 2 * x * y + 2 * y ^ 2 = 3) :
    (1 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ 3) ∧
    (x ^ 2 + y ^ 2 = 1 ↔ x = y) ∧ (x ^ 2 + y ^ 2 = 3 ↔ x = -y) := by
  refine ⟨⟨?_, ?_⟩, ⟨fun h1 => ?_, ?_⟩, ⟨fun h1 => ?_, ?_⟩⟩
  · nlinarith [sq_nonneg (x - y)]
  · nlinarith [sq_nonneg (x + y)]
  · have : (x - y) ^ 2 = 0 := by nlinarith
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · rintro rfl; linarith
  · have : (x + y) ^ 2 = 0 := by nlinarith
    linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]
  · rintro rfl; nlinarith

/-- The curve `q = c` of a form with positive eigenvalues, in its principal
axes: an ellipse with the semi-axes `√(c / l₁)` and `√(c / l₂)`. -/
theorem level_ellipse {l₁ l₂ c : ℝ} (h1 : 0 < l₁) (h2 : 0 < l₂) (hc : 0 < c)
    (ξ η : ℝ) : l₁ * ξ ^ 2 + l₂ * η ^ 2 = c ↔
      ξ ^ 2 / √(c / l₁) ^ 2 + η ^ 2 / √(c / l₂) ^ 2 = 1 := by
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have : ξ ^ 2 / (c / l₁) + η ^ 2 / (c / l₂) =
      (l₁ * ξ ^ 2 + l₂ * η ^ 2) / c := by field_simp
  rw [this, div_eq_one_iff_eq hc.ne']

/-- **The extreme values.** If all eigenvalues of a symmetric matrix lie
between `m` and `M`, its form lies between `m |v|²` and `M |v|²`; on a unit
eigenvector its value is the eigenvalue. -/
theorem form_between (A : Matrix n n ℝ) (hA : A.IsSymm) (m M : ℝ)
    (h : ∀ (l : ℝ) (u : n → ℝ), u ≠ 0 → A *ᵥ u = l • u → m ≤ l ∧ l ≤ M) :
    (∀ v : n → ℝ, m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) ∧
      v ⬝ᵥ (A *ᵥ v) ≤ M * (v ⬝ᵥ v)) ∧
    ∀ (l : ℝ) (u : n → ℝ), u ⬝ᵥ u = 1 → A *ᵥ u = l • u →
      u ⬝ᵥ (A *ᵥ u) = l := by
  refine ⟨fun v => ?_, fun l u hu hl => ?_⟩
  · obtain ⟨Q, hQ, l, hl, hq⟩ := principal_axes A hA
    have h1 : Qᵀ * Q = 1 := (mem_orthogonalGroup_iff' n ℝ).1 hQ
    have h2 : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff n ℝ).1 hQ
    have hl' : ∀ i, m ≤ l i ∧ l i ≤ M := by
      intro i
      refine h (l i) (Q.col i) ?_ (hl i)
      intro h0
      have := congrFun (congrFun h1 i) i
      rw [Matrix.mul_apply] at this
      have h3 : ∀ j, Q j i = 0 := fun j => congrFun h0 j
      simp [h3] at this
    obtain ⟨w, rfl⟩ : ∃ w, v = Q *ᵥ w :=
      ⟨Qᵀ *ᵥ v, by rw [mulVec_mulVec, h2, one_mulVec]⟩
    have hn : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = ∑ i, w i ^ 2 := by
      have := form_change 1 Q w
      rw [one_mulVec, Matrix.mul_one, h1, one_mulVec] at this
      rw [this]
      simp [dotProduct, sq]
    rw [hq, hn, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hl' i).1 (sq_nonneg _),
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (hl' i).2 (sq_nonneg _)⟩
  · rw [hl, dotProduct_smul, hu, smul_eq_mul, mul_one]

/-- **The extreme values.** If `m` is the smallest and `M` the largest
eigenvalue of a symmetric matrix, they are the smallest and the largest
value of its form on the unit sphere. -/
theorem form_extremes (A : Matrix n n ℝ) (hA : A.IsSymm) {m M : ℝ}
    (hm : (A - m • 1).det = 0) (hM : (A - M • 1).det = 0)
    (h : ∀ l : ℝ, (A - l • 1).det = 0 → m ≤ l ∧ l ≤ M) :
    IsLeast {y | ∃ v : n → ℝ, v ⬝ᵥ v = 1 ∧ y = v ⬝ᵥ (A *ᵥ v)} m ∧
    IsGreatest {y | ∃ v : n → ℝ, v ⬝ᵥ v = 1 ∧ y = v ⬝ᵥ (A *ᵥ v)} M := by
  have key : ∀ l : ℝ, (A - l • 1).det = 0 →
      ∃ v : n → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = l • v := by
    intro l hl
    obtain ⟨v, hv, h1⟩ := exists_mulVec_eq_zero_iff.2 hl
    have h2 : A *ᵥ v = l • v := by
      simpa [sub_mulVec, sub_eq_zero, smul_mulVec] using h1
    have h3 : 0 < v ⬝ᵥ v := by
      have := dotProduct_self_star_pos_iff.2 hv
      simpa using this
    refine ⟨(√(v ⬝ᵥ v))⁻¹ • v, ?_, by rw [mulVec_smul, h2, smul_comm]⟩
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← mul_inv, Real.mul_self_sqrt h3.le,
      inv_mul_cancel₀ h3.ne']
  have hb := form_between A hA m M fun l u hu hl => h l <| by
    refine exists_mulVec_eq_zero_iff.1 ⟨u, hu, ?_⟩
    simp [sub_mulVec, smul_mulVec, hl]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨v, h1, h2⟩ := key m hm
    exact ⟨v, h1, (hb.2 m v h1 h2).symm⟩
  · rintro y ⟨v, h1, rfl⟩
    simpa [h1] using (hb.1 v).1
  · obtain ⟨v, h1, h2⟩ := key M hM
    exact ⟨v, h1, (hb.2 M v h1 h2).symm⟩
  · rintro y ⟨v, h1, rfl⟩
    simpa [h1] using (hb.1 v).2

omit [DecidableEq n] in
/-- On the unit circle spanned by two orthonormal eigenvectors the form is
`l₁ cos² θ + l₂ sin² θ`. -/
theorem form_on_circle (A : Matrix n n ℝ) {l₁ l₂ : ℝ} {u₁ u₂ : n → ℝ}
    (h1 : A *ᵥ u₁ = l₁ • u₁) (h2 : A *ᵥ u₂ = l₂ • u₂)
    (n1 : u₁ ⬝ᵥ u₁ = 1) (n2 : u₂ ⬝ᵥ u₂ = 1) (n12 : u₁ ⬝ᵥ u₂ = 0) (θ : ℝ) :
    let v := Real.cos θ • u₁ + Real.sin θ • u₂
    v ⬝ᵥ (A *ᵥ v) = l₁ * Real.cos θ ^ 2 + l₂ * Real.sin θ ^ 2 := by
  intro v
  have n21 : u₂ ⬝ᵥ u₁ = 0 := by rw [dotProduct_comm]; exact n12
  simp only [v, mulVec_add, mulVec_smul, h1, h2, dotProduct_add,
    add_dotProduct, smul_dotProduct, dotProduct_smul, n1, n2, n12, n21,
    smul_eq_mul]
  ring

/-- Completing the square. -/
theorem complete_square {a : ℝ} (ha : a ≠ 0) (b d x y : ℝ) :
    a * x ^ 2 + 2 * b * x * y + d * y ^ 2 =
      a * (x + b / a * y) ^ 2 + (a * d - b ^ 2) / a * y ^ 2 := by
  field_simp
  ring

open QuadraticMap in
/-- **Sylvester's law of inertia.** In a suitable basis a real quadratic
form is a sum of squares with the coefficients `1`, `-1` and `0`; and in
every basis in which it is a sum of squares the number of positive
coefficients is the same, and so is the number of negative ones. -/
theorem inertia {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V) :
    (∃ w : Fin (Module.finrank ℝ V) → ℝ,
      (∀ i, w i = -1 ∨ w i = 0 ∨ w i = 1) ∧
      Equivalent Q (weightedSumSquares ℝ w)) ∧
    ∀ {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → ℝ) (w' : κ → ℝ),
      Equivalent Q (weightedSumSquares ℝ w) →
      Equivalent Q (weightedSumSquares ℝ w') →
      {i | 0 < w i}.ncard = {i | 0 < w' i}.ncard ∧
      {i | w i < 0}.ncard = {i | w' i < 0}.ncard := by
  refine ⟨Q.equivalent_one_zero_neg_one_weighted_sum_squared, ?_⟩
  intro ι κ _ _ w w' h h'
  rw [← QuadraticForm.sigPos_of_equiv_weightedSumSquares h,
    ← QuadraticForm.sigPos_of_equiv_weightedSumSquares h',
    ← QuadraticForm.sigNeg_of_equiv_weightedSumSquares h,
    ← QuadraticForm.sigNeg_of_equiv_weightedSumSquares h']
  exact ⟨rfl, rfl⟩

/-- The step of its proof: a subspace on which the form is positive and a
subspace on which it is not positive have only the zero vector in common, so
their dimensions add up to at most the dimension of the space. -/
theorem inertia_count {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (Q : QuadraticForm ℝ V)
    (P N : Submodule ℝ V) (hP : ∀ x ∈ P, x ≠ 0 → 0 < Q x)
    (hN : ∀ x ∈ N, Q x ≤ 0) :
    Module.finrank ℝ P + Module.finrank ℝ N ≤ Module.finrank ℝ V := by
  apply Submodule.finrank_add_finrank_le_of_disjoint
  rw [Submodule.disjoint_def]
  intro x hxP hxN
  by_contra hx
  exact absurd (hP x hxP hx) (not_lt.2 (hN x hxN))

/-- The same law for a symmetric matrix: some invertible change of the
coordinates gives the coefficients `1`, `-1`, `0`, and all invertible
changes that give squares agree in the number of the positive and in the
number of the negative coefficients. -/
theorem inertia_matrix (A : Matrix n n ℝ) (hA : A.IsSymm) :
    (∃ (P : Matrix n n ℝ) (c : n → ℝ), P.det ≠ 0 ∧
      (∀ i, c i = 1 ∨ c i = -1 ∨ c i = 0) ∧
      ∀ w, (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) = ∑ i, c i * w i ^ 2) ∧
    ∀ (P P' : Matrix n n ℝ) (c c' : n → ℝ), P.det ≠ 0 → P'.det ≠ 0 →
      (∀ w, (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) = ∑ i, c i * w i ^ 2) →
      (∀ w, (P' *ᵥ w) ⬝ᵥ (A *ᵥ (P' *ᵥ w)) = ∑ i, c' i * w i ^ 2) →
      {i | 0 < c i}.ncard = {i | 0 < c' i}.ncard ∧
      {i | c i < 0}.ncard = {i | c' i < 0}.ncard := by
  constructor
  · obtain ⟨Q, hQ, l, -, hq⟩ := principal_axes A hA
    let s : n → ℝ := fun i => if l i = 0 then 1 else (√|l i|)⁻¹
    have hs : ∀ i, s i ≠ 0 := by
      intro i
      by_cases h : l i = 0
      · simp [s, h]
      · have : 0 < √|l i| := Real.sqrt_pos.2 (abs_pos.2 h)
        simp [s, h, this.ne']
    have hQd : Q.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det ((mem_orthogonalGroup_iff n ℝ).1 hQ)
      rw [det_mul, h0, zero_mul, det_one] at this
      exact zero_ne_one this
    refine ⟨Q * diagonal s, fun i => l i * s i ^ 2, ?_, fun i => ?_,
      fun w => ?_⟩
    · rw [det_mul, det_diagonal]
      exact mul_ne_zero hQd (Finset.prod_ne_zero_iff.2 fun i _ => hs i)
    · by_cases h : l i = 0
      · simp [h]
      · have h1 : s i ^ 2 = |l i|⁻¹ := by
          simp [s, h, inv_pow, Real.sq_sqrt (abs_nonneg _)]
        change l i * s i ^ 2 = 1 ∨ l i * s i ^ 2 = -1 ∨ l i * s i ^ 2 = 0
        rw [h1]
        rcases lt_or_gt_of_ne h with h2 | h2
        · right; left; rw [abs_of_neg h2]; field_simp
        · left; rw [abs_of_pos h2]; field_simp
    · rw [← mulVec_mulVec, hq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_diagonal]
      ring
  · intro P P' c c' hP hP' h h'
    have key : ∀ (P : Matrix n n ℝ) (c : n → ℝ), P.det ≠ 0 →
        (∀ w, (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) = ∑ i, c i * w i ^ 2) →
        QuadraticMap.Equivalent A.toQuadraticForm'
          (QuadraticMap.weightedSumSquares ℝ c) := by
      intro P c hP h
      have h1 : P * P⁻¹ = 1 := mul_nonsing_inv P (isUnit_iff_ne_zero.2 hP)
      have h2 : P⁻¹ * P = 1 := nonsing_inv_mul P (isUnit_iff_ne_zero.2 hP)
      let e : (n → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
        LinearEquiv.ofLinearMap P.mulVecLin P⁻¹.mulVecLin
          (by rw [← mulVecLin_mul, h1, mulVecLin_one])
          (by rw [← mulVecLin_mul, h2, mulVecLin_one])
      refine QuadraticMap.Equivalent.symm ⟨⟨e, fun w => ?_⟩⟩
      have h3 : A.toQuadraticForm' (P *ᵥ w) = ∑ i, c i * w i ^ 2 := by
        rw [← h w]
        simp [toQuadraticForm', toLinearMap₂'_apply']
      rw [QuadraticMap.weightedSumSquares_apply]
      refine h3.trans (Finset.sum_congr rfl fun i _ => ?_)
      rw [smul_eq_mul, sq]
    exact (inertia A.toQuadraticForm').2 c c'
      (key P c hP h) (key P' c' hP' h')

/-- **The signature counts the eigenvalues.** However an invertible change of
the coordinates turns the form of a symmetric matrix into squares, there are
as many positive coefficients as positive eigenvalues, and as many negative
ones as negative eigenvalues, each counted as often as it stands in the
diagonal form. -/
theorem signature_count (A : Matrix n n ℝ) (hA : A.IsSymm) :
    ∃ Q ∈ orthogonalGroup n ℝ, ∃ l : n → ℝ,
      (∀ i, A *ᵥ Q.col i = l i • Q.col i) ∧
      ∀ (P : Matrix n n ℝ) (c : n → ℝ), P.det ≠ 0 →
        (∀ w, (P *ᵥ w) ⬝ᵥ (A *ᵥ (P *ᵥ w)) = ∑ i, c i * w i ^ 2) →
        {i | 0 < c i}.ncard = {i | 0 < l i}.ncard ∧
        {i | c i < 0}.ncard = {i | l i < 0}.ncard := by
  obtain ⟨Q, hQ, l, hl, hq⟩ := principal_axes A hA
  have hQd : Q.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det ((mem_orthogonalGroup_iff n ℝ).1 hQ)
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  exact ⟨Q, hQ, l, hl, fun P c hP h =>
    (inertia_matrix A hA).2 P Q c l hP hQd h hq⟩

/-- **The test of positivity for two variables.** The form is positive away
from the origin exactly when `a > 0` and `a d - b² > 0`. -/
theorem positive_two (a b d : ℝ) :
    (∀ x y : ℝ, ¬(x = 0 ∧ y = 0) →
      0 < a * x ^ 2 + 2 * b * x * y + d * y ^ 2) ↔
    0 < a ∧ 0 < a * d - b ^ 2 := by
  constructor
  · intro h
    have ha : 0 < a := by simpa using h 1 0 (by simp)
    have h1 := h (-b) a (by simp [ha.ne'])
    have h2 : 0 < a * (a * d - b ^ 2) := by nlinarith
    exact ⟨ha, (mul_pos_iff_of_pos_left ha).1 h2⟩
  · rintro ⟨ha, hd⟩ x y hxy
    rw [complete_square ha.ne']
    by_cases hy : y = 0
    · subst hy
      have hx : x ≠ 0 := fun hx => hxy ⟨hx, rfl⟩
      have : 0 < a * x ^ 2 := by positivity
      simpa using this
    · have h1 : 0 < (a * d - b ^ 2) / a * y ^ 2 := by positivity
      have h2 : 0 ≤ a * (x + b / a * y) ^ 2 := by positivity
      linarith

/-- The other signs for two variables: the form is negative away from the
origin exactly when `a < 0` and `a d - b² > 0`, and it takes both signs
exactly when `a d - b² < 0`. -/
theorem signs_two (a b d : ℝ) :
    ((∀ x y : ℝ, ¬(x = 0 ∧ y = 0) →
      a * x ^ 2 + 2 * b * x * y + d * y ^ 2 < 0) ↔
        a < 0 ∧ 0 < a * d - b ^ 2) ∧
    (((∃ x y : ℝ, 0 < a * x ^ 2 + 2 * b * x * y + d * y ^ 2) ∧
      ∃ x y : ℝ, a * x ^ 2 + 2 * b * x * y + d * y ^ 2 < 0) ↔
        a * d - b ^ 2 < 0) := by
  constructor
  · have h := positive_two (-a) (-b) (-d)
    constructor
    · intro h1
      have h2 := h.1 fun x y hxy => by linarith [h1 x y hxy]
      exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
    · rintro ⟨h1, h2⟩ x y hxy
      linarith [h.2 ⟨by linarith, by linarith⟩ x y hxy]
  · constructor
    · rintro ⟨⟨x, y, h1⟩, z, w, h2⟩
      by_contra h
      have h3 : 0 ≤ a * d - b ^ 2 := not_lt.1 h
      have key : ∀ x y : ℝ, a * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) =
          (a * x + b * y) ^ 2 + (a * d - b ^ 2) * y ^ 2 := by
        intro x y; ring
      have key' : ∀ x y : ℝ, d * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2) =
          (b * x + d * y) ^ 2 + (a * d - b ^ 2) * x ^ 2 := by
        intro x y; ring
      have ha1 : 0 ≤ a := by
        refine nonneg_of_mul_nonneg_left (b := _) ?_ h1
        rw [key]; positivity
      have ha2 : a ≤ 0 := by
        by_contra ha
        have h4 : a * (a * z ^ 2 + 2 * b * z * w + d * w ^ 2) < 0 :=
          mul_neg_of_pos_of_neg (not_le.1 ha) h2
        rw [key] at h4
        have : 0 ≤ (a * z + b * w) ^ 2 + (a * d - b ^ 2) * w ^ 2 := by
          positivity
        linarith
      have hd1 : 0 ≤ d := by
        refine nonneg_of_mul_nonneg_left (b := _) ?_ h1
        rw [key']; positivity
      have hd2 : d ≤ 0 := by
        by_contra hd
        have h4 : d * (a * z ^ 2 + 2 * b * z * w + d * w ^ 2) < 0 :=
          mul_neg_of_pos_of_neg (not_le.1 hd) h2
        rw [key'] at h4
        have : 0 ≤ (b * z + d * w) ^ 2 + (a * d - b ^ 2) * z ^ 2 := by
          positivity
        linarith
      have ha : a = 0 := le_antisymm ha2 ha1
      have hd : d = 0 := le_antisymm hd2 hd1
      subst ha hd
      have hb : b = 0 := by nlinarith
      subst hb
      simp at h1
    · intro h
      rcases lt_trichotomy a 0 with ha | ha | ha
      · refine ⟨⟨-b, a, ?_⟩, 1, 0, by simpa using ha⟩
        have : a * (-b) ^ 2 + 2 * b * -b * a + d * a ^ 2 =
          a * (a * d - b ^ 2) := by ring
        rw [this]; exact mul_pos_of_neg_of_neg ha h
      · subst ha
        have hb : b ≠ 0 := by rintro rfl; simp at h
        refine ⟨⟨(1 - d) / (2 * b), 1, ?_⟩, (-1 - d) / (2 * b), 1, ?_⟩
        · have : 0 * ((1 - d) / (2 * b)) ^ 2 +
              2 * b * ((1 - d) / (2 * b)) * 1 + d * 1 ^ 2 = 1 := by
            field_simp; ring
          rw [this]; exact one_pos
        · have : 0 * ((-1 - d) / (2 * b)) ^ 2 +
              2 * b * ((-1 - d) / (2 * b)) * 1 + d * 1 ^ 2 = -1 := by
            field_simp; ring
          rw [this]; norm_num
      · refine ⟨⟨1, 0, by simpa using ha⟩, -b, a, ?_⟩
        have : a * (-b) ^ 2 + 2 * b * -b * a + d * a ^ 2 =
          a * (a * d - b ^ 2) := by ring
        rw [this]; exact mul_neg_of_pos_of_neg ha h

/-- Positive coefficients are not enough: `x² + 4xy + y²` is `-2` at the
point `(1, -1)`, and its matrix has the eigenvalues `3` and `-1`. -/
theorem positive_coefficients :
    (1 : ℝ) ^ 2 + 4 * 1 * (-1) + (-1) ^ 2 = -2 ∧
    ∀ l : ℝ, (!![1, 2; 2, 1] - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (l - 3) * (l - (-1)) := by
  refine ⟨by norm_num, fun l => ?_⟩
  rw [(char_two _).1 l]
  simp [trace_fin_two, det_fin_two]
  ring

/-- In every order: a symmetric matrix has a positive form exactly when all
its eigenvalues are positive. -/
theorem positive_iff (A : Matrix n n ℝ) (hA : A.IsSymm) :
    (∀ v : n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)) ↔
    ∀ (l : ℝ) (u : n → ℝ), u ≠ 0 → A *ᵥ u = l • u → 0 < l := by
  constructor
  · intro h l u hu hl
    have h1 := h u hu
    rw [hl, dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 < u ⬝ᵥ u := by
      have := dotProduct_self_star_pos_iff.2 hu
      simpa using this
    exact (mul_pos_iff_of_pos_right h2).1 h1
  · intro h v hv
    have hH : A.IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
    have hP : A.PosDef := hH.posDef_iff_eigenvalues_pos.2 fun i => by
      refine h _ (hH.eigenvectorBasis i) ?_ ?_
      · intro h0
        have h1 := hH.eigenvectorBasis.orthonormal.ne_zero i
        exact h1 (by ext j; exact congrFun h0 j)
      · simpa using hH.mulVec_eigenvectorBasis i
    simpa using hP.dotProduct_mulVec_pos hv

/-- Sylvester's test by induction: split off the last row and column, and
divide the determinant by the determinant of the corner. -/
private lemma posDef_of_minors : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℝ),
    A.IsHermitian → (∀ (k : ℕ) (hk : k ≤ m),
      0 < (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det) →
    A.PosDef := by
  intro m
  induction m with
  | zero =>
    intro A hA _
    exact PosDef.of_dotProduct_mulVec_pos hA
      fun x hx => (hx (Subsingleton.elim _ _)).elim
  | succ m ih =>
    intro A hA h
    have hB : (A.submatrix Fin.castSucc Fin.castSucc).PosDef :=
      ih _ (hA.submatrix _) fun k hk => h k (hk.trans m.le_succ)
    set e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    set A' := A.submatrix e e with hA'
    have hH : A'.IsHermitian := hA.submatrix _
    have h11 : A'.toBlocks₁₁ = A.submatrix Fin.castSucc Fin.castSucc := by
      ext i j; rfl
    have hb : A' = fromBlocks A'.toBlocks₁₁ A'.toBlocks₁₂ A'.toBlocks₁₂ᴴ
        A'.toBlocks₂₂ := by
      conv_lhs => rw [← fromBlocks_toBlocks A']
      congr 1
      ext i j
      exact (hH.apply _ _).symm
    have hP : A'.toBlocks₁₁.PosDef := h11 ▸ hB
    have hd : 0 < A'.det := by
      rw [hA', det_submatrix_equiv_self]
      simpa using h (m + 1) le_rfl
    let _ : Invertible A'.toBlocks₁₁ := hP.isUnit.invertible
    have hS : (A'.toBlocks₂₂ -
        A'.toBlocks₁₂ᴴ * A'.toBlocks₁₁⁻¹ * A'.toBlocks₁₂).PosSemidef := by
      have h1 := hd
      rw [hb, det_fromBlocks₁₁] at h1
      have h2 := (mul_pos_iff_of_pos_left hP.det_pos).1 h1
      rw [← invOf_eq_nonsing_inv]
      set T := A'.toBlocks₂₂ - A'.toBlocks₁₂ᴴ * ⅟A'.toBlocks₁₁ * A'.toBlocks₁₂
      rw [det_fin_one] at h2
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · ext i j
        rw [conjTranspose_apply, Subsingleton.elim i j]
        simp
      · simp only [dotProduct, mulVec, Fin.sum_univ_one, Pi.star_apply,
          star_trivial]
        have : x 0 * (T 0 0 * x 0) = T 0 0 * x 0 ^ 2 := by ring
        rw [this]
        positivity
    have hs : A'.PosSemidef := by
      rw [hb]
      exact (PosDef.fromBlocks₁₁ _ _ hP).2 hS
    have hD : A'.PosDef := hs.posDef_iff_det_ne_zero.2 hd.ne'
    have : A = A'.submatrix e.symm e.symm := by
      ext i j; simp [A']
    rw [this]
    exact hD.submatrix e.symm.injective

/-- **Sylvester's test** in every order: a symmetric matrix has a positive
form exactly when all its upper left corners have positive determinants. -/
theorem positive_minors {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A.IsSymm) : (∀ v : Fin m → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (A *ᵥ v)) ↔
    ∀ (k : ℕ) (hk : k ≤ m),
      0 < (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).det := by
  have hH : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  constructor
  · intro h k hk
    have hP : A.PosDef := PosDef.of_dotProduct_mulVec_pos hH
      fun x hx => by simpa using h x hx
    exact (hP.submatrix (Fin.castLE_injective hk)).det_pos
  · intro h v hv
    simpa using (posDef_of_minors m A hH h).dotProduct_mulVec_pos hv

open Real

/-! ## Curves of the second order -/

/-- The left side of the general equation of the second order, with its
coefficients in a matrix `M` of the order three. -/
def conic (M : Matrix (Fin 3) (Fin 3) ℝ) (x y : ℝ) : ℝ :=
  ![x, y, 1] ⬝ᵥ (M *ᵥ ![x, y, 1])

/-- The matrix of the quadratic part: the upper left corner of `M`. -/
def corner (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![M 0 0, M 0 1; M 1 0, M 1 1]

/-- After a motion of the plane, a rotation with the cosine `c` and the sine
`s` followed by the translation by `(p, q)`, the curve `conic M = 0` is
described by the condition `C` on the new coordinates. -/
def Becomes (M : Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ → ℝ → Prop) : Prop :=
  ∃ c s p q : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ∀ ξ η : ℝ,
    conic M (c * ξ - s * η + p) (s * ξ + c * η + q) = 0 ↔ C ξ η

variable {M : Matrix (Fin 3) (Fin 3) ℝ}

/-- The matrix form and the expanded form of the equation agree. -/
theorem conic_expand (hM : M.IsSymm) (x y : ℝ) :
    conic M x y = M 0 0 * x ^ 2 + 2 * M 0 1 * x * y + M 1 1 * y ^ 2 +
      2 * M 0 2 * x + 2 * M 1 2 * y + M 2 2 := by
  have h1 := hM.apply 0 1
  have h2 := hM.apply 0 2
  have h3 := hM.apply 1 2
  simp only [conic, dotProduct, mulVec, Fin.sum_univ_three]
  simp [h1, h2, h3]
  ring

/-- The turning angle. In axes turned by `θ` the coefficient of the mixed
term is `2 b cos 2θ - (a - d) sin 2θ`. For `a ≠ d` it is zero when
`tan 2θ = 2 b / (a - d)`, for `a = d` when `θ` is an eighth of a turn. -/
theorem turn_angle (a b d θ : ℝ) :
    (∀ ξ η : ℝ, let x := cos θ * ξ - sin θ * η
      let y := sin θ * ξ + cos θ * η
      a * x ^ 2 + 2 * b * x * y + d * y ^ 2 =
        (a * cos θ ^ 2 + 2 * b * cos θ * sin θ + d * sin θ ^ 2) * ξ ^ 2 +
        (a * sin θ ^ 2 - 2 * b * cos θ * sin θ + d * cos θ ^ 2) * η ^ 2 +
        (2 * b * cos (2 * θ) - (a - d) * sin (2 * θ)) * ξ * η) ∧
    (a ≠ d → cos (2 * θ) ≠ 0 →
      (2 * b * cos (2 * θ) - (a - d) * sin (2 * θ) = 0 ↔
        tan (2 * θ) = 2 * b / (a - d))) ∧
    (a = d → θ = π / 4 →
      2 * b * cos (2 * θ) - (a - d) * sin (2 * θ) = 0) := by
  refine ⟨fun ξ η => ?_, fun h hc => ?_, ?_⟩
  · intro x y
    simp only [x, y, cos_two_mul', sin_two_mul]
    ring
  · have h1 : a - d ≠ 0 := sub_ne_zero.2 h
    rw [tan_eq_sin_div_cos, div_eq_div_iff hc h1]
    constructor <;> intro h <;> linarith
  · rintro rfl rfl
    rw [show 2 * (π / 4) = π / 2 by ring, cos_pi_div_two]
    ring

/-- **The three numbers that a motion does not change.** In the new
coordinates the matrix is `Tᵀ M T` with `det T = 1`; the determinant of `M`,
the determinant of its corner and the trace of its corner stay the same. -/
theorem conic_invariants (M : Matrix (Fin 3) (Fin 3) ℝ) {c s : ℝ}
    (h : c ^ 2 + s ^ 2 = 1) (p q : ℝ) :
    let T := !![c, -s, p; s, c, q; 0, 0, 1]
    T.det = 1 ∧
    (∀ ξ η, conic M (c * ξ - s * η + p) (s * ξ + c * η + q) =
      conic (Tᵀ * M * T) ξ η) ∧
    (Tᵀ * M * T).det = M.det ∧
    (corner (Tᵀ * M * T)).det = (corner M).det ∧
    (corner (Tᵀ * M * T)).trace = (corner M).trace := by
  intro T
  have hT : T.det = 1 := by
    simp [T, det_fin_three]
    linarith
  refine ⟨hT, fun ξ η => ?_, ?_, ?_, ?_⟩
  · have : T *ᵥ ![ξ, η, 1] =
        ![c * ξ - s * η + p, s * ξ + c * η + q, 1] := by
      ext i
      fin_cases i <;> simp [T, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [conic, conic, ← this, form_change]
  · rw [det_mul, det_mul, det_transpose, hT, one_mul, mul_one]
  · simp [corner, T, det_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
      (c ^ 2 + s ^ 2 + 1) * h
  · simp [corner, T, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (M 0 0 + M 1 1) * h

/-- A factor `k` in front of the equation multiplies the three numbers by
`k ^ 2`, `k ^ 3` and `k`; so for `k ≠ 0` the sign of `det A` and the sign of
`tr A · det M` stay, and these are the signs that the list below uses. -/
theorem conic_scale (M : Matrix (Fin 3) (Fin 3) ℝ) (k : ℝ) :
    (∀ x y, conic (k • M) x y = k * conic M x y) ∧
    (corner (k • M)).det = k ^ 2 * (corner M).det ∧
    (k • M).det = k ^ 3 * M.det ∧
    (corner (k • M)).trace * (k • M).det =
      k ^ 4 * ((corner M).trace * M.det) := by
  have h3 : (k • M).det = k ^ 3 * M.det := by simp
  refine ⟨fun x y => ?_, ?_, h3, ?_⟩
  · simp [conic, smul_mulVec]
  · simp [corner, det_fin_two]; ring
  · rw [h3]; simp [corner, trace_fin_two]; ring

/-- The mixed term disappears in suitable axes. -/
private lemma exists_axes (a b d : ℝ) : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
    (d - a) * (c * s) + b * (c ^ 2 - s ^ 2) = 0 := by
  let z : ℂ := ⟨(a - d) / 2, b⟩
  refine ⟨Real.cos (z.arg / 2), Real.sin (z.arg / 2),
    by rw [add_comm]; exact Real.sin_sq_add_cos_sq _, ?_⟩
  have h1 : ‖z‖ * Real.cos z.arg = (a - d) / 2 :=
    Complex.norm_mul_cos_arg z
  have h2 : ‖z‖ * Real.sin z.arg = b := Complex.norm_mul_sin_arg z
  have h3 : Real.cos z.arg =
      Real.cos (z.arg / 2) ^ 2 - Real.sin (z.arg / 2) ^ 2 := by
    rw [← Real.cos_two_mul']; ring_nf
  have h4 : Real.sin z.arg =
      2 * Real.sin (z.arg / 2) * Real.cos (z.arg / 2) := by
    rw [← Real.sin_two_mul]; ring_nf
  rw [h3] at h1
  rw [h4] at h2
  linear_combination
    (2 * Real.cos (z.arg / 2) * Real.sin (z.arg / 2)) * h1 -
    (Real.cos (z.arg / 2) ^ 2 - Real.sin (z.arg / 2) ^ 2) * h2

/-- The recipe in one statement: axes without the mixed term, the two
eigenvalues, and the equation after a translation along these axes. -/
private lemma axes (hM : M.IsSymm) : ∃ c s l₁ l₂ m₁ m₂ : ℝ,
    c ^ 2 + s ^ 2 = 1 ∧ l₁ * l₂ = (corner M).det ∧
    l₁ + l₂ = (corner M).trace ∧
    M.det = l₁ * l₂ * M 2 2 - l₁ * m₂ ^ 2 - l₂ * m₁ ^ 2 ∧
    m₁ ^ 2 + m₂ ^ 2 = M 0 2 ^ 2 + M 1 2 ^ 2 ∧
    ∀ p q ξ η, conic M (c * ξ - s * η + (c * p - s * q))
        (s * ξ + c * η + (s * p + c * q)) =
      l₁ * (ξ + p) ^ 2 + l₂ * (η + q) ^ 2 + 2 * m₁ * (ξ + p) +
        2 * m₂ * (η + q) + M 2 2 := by
  obtain ⟨c, s, h, h0⟩ := exists_axes (M 0 0) (M 0 1) (M 1 1)
  have h1 := hM.apply 0 1
  have h2 := hM.apply 0 2
  have h3 := hM.apply 1 2
  refine ⟨c, s, M 0 0 * c ^ 2 + 2 * M 0 1 * c * s + M 1 1 * s ^ 2,
    M 0 0 * s ^ 2 - 2 * M 0 1 * c * s + M 1 1 * c ^ 2,
    M 0 2 * c + M 1 2 * s, -M 0 2 * s + M 1 2 * c, h, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [corner, det_fin_two_of, h1]
    linear_combination
      ((M 1 1 - M 0 0) * (c * s) + M 0 1 * (c ^ 2 - s ^ 2)) * h0 +
      (M 0 0 * M 1 1 - M 0 1 ^ 2) * (c ^ 2 + s ^ 2 + 1) * h
  · simp only [corner, trace_fin_two_of]
    linear_combination (M 0 0 + M 1 1) * h
  · rw [det_fin_three, h1, h2, h3]
    linear_combination
      (2 * (M 0 2 * c + M 1 2 * s) * (-M 0 2 * s + M 1 2 * c) -
        ((M 1 1 - M 0 0) * (c * s) + M 0 1 * (c ^ 2 - s ^ 2)) * M 2 2) *
        h0 -
      (M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2 -
        M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2) *
        (c ^ 2 + s ^ 2 + 1) * h
  · linear_combination (M 0 2 ^ 2 + M 1 2 ^ 2) * h
  · intro p q ξ η
    rw [conic_expand hM]
    linear_combination (2 * (ξ + p) * (η + q)) * h0

private lemma Becomes.congr {C C' : ℝ → ℝ → Prop} (h : Becomes M C)
    (hC : ∀ ξ η, C ξ η ↔ C' ξ η) : Becomes M C' := by
  obtain ⟨c, s, p, q, h1, h2⟩ := h
  exact ⟨c, s, p, q, h1, fun ξ η => (h2 ξ η).trans (hC ξ η)⟩

/-- A further quarter turn exchanges the two axes. -/
private lemma Becomes.turn {C : ℝ → ℝ → Prop} (h : Becomes M C) :
    Becomes M (fun ξ η => C (-η) ξ) := by
  obtain ⟨c, s, p, q, h1, h2⟩ := h
  refine ⟨-s, c, p, q, by linarith, fun ξ η => ?_⟩
  change _ ↔ C (-η) ξ
  rw [← h2]
  ring_nf

private lemma Becomes.empty (h : Becomes M (fun _ _ => False)) (x y : ℝ) :
    conic M x y ≠ 0 := by
  obtain ⟨c, s, p, q, h1, h2⟩ := h
  intro h0
  refine (h2 (c * (x - p) + s * (y - q)) (-s * (x - p) + c * (y - q))).1 ?_
  convert h0 using 2
  · linear_combination (x - p) * h1
  · linear_combination (y - q) * h1

/-- **A conic with a centre.** If the corner has a determinant different
from zero, a motion brings the equation to `l₁ ξ² + l₂ η² + κ = 0`, where
`l₁`, `l₂` are the eigenvalues of the corner and `κ` is the quotient of the
two determinants. -/
theorem conic_centre (hM : M.IsSymm) (hA : (corner M).det ≠ 0) :
    ∃ l₁ l₂ : ℝ, l₁ * l₂ = (corner M).det ∧ l₁ + l₂ = (corner M).trace ∧
      Becomes M (fun ξ η =>
        l₁ * ξ ^ 2 + l₂ * η ^ 2 + M.det / (corner M).det = 0) := by
  obtain ⟨c, s, l₁, l₂, m₁, m₂, h, hd, ht, hD, -, hF⟩ := axes hM
  have h1 : l₁ ≠ 0 := by rintro rfl; simp at hd; exact hA hd.symm
  have h2 : l₂ ≠ 0 := by rintro rfl; simp at hd; exact hA hd.symm
  refine ⟨l₁, l₂, hd, ht, c, s, c * (-m₁ / l₁) - s * (-m₂ / l₂),
    s * (-m₁ / l₁) + c * (-m₂ / l₂), h, fun ξ η => ?_⟩
  rw [hF (-m₁ / l₁) (-m₂ / l₂) ξ η, hD, ← hd]
  have : l₁ * (ξ + -m₁ / l₁) ^ 2 + l₂ * (η + -m₂ / l₂) ^ 2 +
      2 * m₁ * (ξ + -m₁ / l₁) + 2 * m₂ * (η + -m₂ / l₂) + M 2 2 =
      l₁ * ξ ^ 2 + l₂ * η ^ 2 +
        (l₁ * l₂ * M 2 2 - l₁ * m₂ ^ 2 - l₂ * m₁ ^ 2) / (l₁ * l₂) := by
    field_simp
    ring
  rw [this]

/-- In these axes the left side of the equation has the same value at
`(ξ, η)`, `(-ξ, η)` and `(ξ, -η)`: the mirrors in the two axes keep the
curve. -/
theorem centre_mirrors (hM : M.IsSymm) (hA : (corner M).det ≠ 0) :
    ∃ c s p q : ℝ, c ^ 2 + s ^ 2 = 1 ∧ ∀ ξ η : ℝ,
      let F := fun ξ η => conic M (c * ξ - s * η + p) (s * ξ + c * η + q)
      F (-ξ) η = F ξ η ∧ F ξ (-η) = F ξ η := by
  obtain ⟨c, s, l₁, l₂, m₁, m₂, h, hd, -, -, -, hF⟩ := axes hM
  have h1 : l₁ ≠ 0 := by rintro rfl; simp at hd; exact hA hd.symm
  have h2 : l₂ ≠ 0 := by rintro rfl; simp at hd; exact hA hd.symm
  refine ⟨c, s, c * (-m₁ / l₁) - s * (-m₂ / l₂),
    s * (-m₁ / l₁) + c * (-m₂ / l₂), h, fun ξ η => ?_⟩
  simp only [hF (-m₁ / l₁) (-m₂ / l₂)]
  constructor <;> field_simp <;> ring

/-- The equation `l₁ ξ² + l₂ η² + κ = 0` divided by `-κ`, when `κ` and the
first eigenvalue have opposite signs. -/
private lemma quotient_form {l₁ l₂ κ : ℝ} (h1 : κ * l₁ < 0) (ξ η : ℝ) :
    l₁ * ξ ^ 2 + l₂ * η ^ 2 + κ = 0 ↔
      ξ ^ 2 / √(-κ / l₁) ^ 2 + η ^ 2 / (-κ / l₂) = 1 := by
  have hl : l₁ ≠ 0 := by rintro rfl; simp at h1
  have hκ : κ ≠ 0 := by rintro rfl; simp at h1
  have h3 : 0 < -κ / l₁ := by
    have : -κ / l₁ = -(κ * l₁) / l₁ ^ 2 := by field_simp
    rw [this]
    exact div_pos (by linarith) (by positivity)
  rw [Real.sq_sqrt h3.le]
  have : ξ ^ 2 / (-κ / l₁) + η ^ 2 / (-κ / l₂) =
      -(l₁ * ξ ^ 2 + l₂ * η ^ 2) / κ := by
    field_simp
    ring
  rw [this, div_eq_iff hκ]
  constructor <;> intro h <;> linarith

/-- **Ellipse**: the determinant of the corner is positive, and the big
determinant has the sign opposite to the trace. -/
theorem conic_ellipse (hM : M.IsSymm) (hA : 0 < (corner M).det)
    (hD : (corner M).trace * M.det < 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Becomes M (fun ξ η => ξ ^ 2 / a ^ 2 + η ^ 2 / b ^ 2 = 1) := by
  obtain ⟨l₁, l₂, hd, ht, hB⟩ := conic_centre hM hA.ne'
  rw [← hd] at hA
  rw [← ht] at hD
  rw [← hd] at hB
  have h1 : M.det / (l₁ * l₂) * l₁ < 0 := by
    have : M.det / (l₁ * l₂) * l₁ * (l₁ + l₂) ^ 2 =
        (l₁ + l₂) * M.det * (l₁ ^ 2 + l₁ * l₂) / (l₁ * l₂) := by ring
    have h2 : (l₁ + l₂) * M.det * (l₁ ^ 2 + l₁ * l₂) / (l₁ * l₂) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hD (by positivity)) hA
    rw [← this] at h2
    exact neg_of_mul_neg_left h2 (sq_nonneg _)
  have h2 : M.det / (l₁ * l₂) * l₂ < 0 := by
    have : M.det / (l₁ * l₂) * l₂ * (l₁ + l₂) ^ 2 =
        (l₁ + l₂) * M.det * (l₂ ^ 2 + l₁ * l₂) / (l₁ * l₂) := by ring
    have h2 : (l₁ + l₂) * M.det * (l₂ ^ 2 + l₁ * l₂) / (l₁ * l₂) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hD (by positivity)) hA
    rw [← this] at h2
    exact neg_of_mul_neg_left h2 (sq_nonneg _)
  set κ := M.det / (l₁ * l₂)
  have hl₁ : l₁ ≠ 0 := by rintro h; simp [h] at h1
  have hl₂ : l₂ ≠ 0 := by rintro h; simp [h] at h2
  have h3 : 0 < -κ / l₁ := by
    have : -κ / l₁ = -(κ * l₁) / l₁ ^ 2 := by field_simp
    rw [this]
    exact div_pos (by linarith) (by positivity)
  have h4 : 0 < -κ / l₂ := by
    have : -κ / l₂ = -(κ * l₂) / l₂ ^ 2 := by field_simp
    rw [this]
    exact div_pos (by linarith) (by positivity)
  refine ⟨√(-κ / l₁), √(-κ / l₂), Real.sqrt_pos.2 h3, Real.sqrt_pos.2 h4,
    hB.congr fun ξ η => ?_⟩
  rw [quotient_form h1, Real.sq_sqrt h4.le]

/-- **The empty set**: the determinant of the corner is positive, and the
big determinant has the sign of the trace. -/
theorem conic_empty (hM : M.IsSymm) (hA : 0 < (corner M).det)
    (hD : 0 < (corner M).trace * M.det) (x y : ℝ) : conic M x y ≠ 0 := by
  obtain ⟨l₁, l₂, hd, ht, hB⟩ := conic_centre hM hA.ne'
  refine (hB.congr fun ξ η => iff_false_intro fun h => ?_).empty x y
  rw [← hd] at hA h
  rw [← ht] at hD
  have h1 : (l₁ + l₂) * (l₁ * ξ ^ 2 + l₂ * η ^ 2 + M.det / (l₁ * l₂)) =
      (l₁ ^ 2 + l₁ * l₂) * ξ ^ 2 + (l₂ ^ 2 + l₁ * l₂) * η ^ 2 +
        (l₁ + l₂) * M.det / (l₁ * l₂) := by ring
  rw [h, mul_zero] at h1
  have : 0 < (l₁ + l₂) * M.det / (l₁ * l₂) := div_pos hD hA
  have : 0 ≤ (l₁ ^ 2 + l₁ * l₂) * ξ ^ 2 := by positivity
  have : 0 ≤ (l₂ ^ 2 + l₁ * l₂) * η ^ 2 := by positivity
  linarith

/-- **A point**: the determinant of the corner is positive and the big
determinant is zero. -/
theorem conic_point (hM : M.IsSymm) (hA : 0 < (corner M).det)
    (hD : M.det = 0) : Becomes M (fun ξ η => ξ = 0 ∧ η = 0) := by
  obtain ⟨l₁, l₂, hd, ht, hB⟩ := conic_centre hM hA.ne'
  refine hB.congr fun ξ η => ⟨fun h => ?_, ?_⟩
  · rw [← hd] at hA
    rw [hD, zero_div, add_zero] at h
    have hl₁ : l₁ ≠ 0 := by rintro h; simp [h] at hA
    have hl₂ : l₂ ≠ 0 := by rintro h; simp [h] at hA
    have h1 : l₁ ^ 2 * ξ ^ 2 + l₁ * l₂ * η ^ 2 = 0 := by
      linear_combination l₁ * h
    have h2 : 0 ≤ l₁ ^ 2 * ξ ^ 2 := by positivity
    have h3 : 0 ≤ l₁ * l₂ * η ^ 2 := by positivity
    have h4 : l₁ ^ 2 * ξ ^ 2 = 0 := by linarith
    have h5 : l₁ * l₂ * η ^ 2 = 0 := by linarith
    constructor
    · simpa [hl₁] using h4
    · simpa [hl₁, hl₂] using h5
  · rintro ⟨rfl, rfl⟩
    simp [hD]

/-- **Hyperbola**: the determinant of the corner is negative and the big
determinant is not zero. -/
theorem conic_hyperbola (hM : M.IsSymm) (hA : (corner M).det < 0)
    (hD : M.det ≠ 0) : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Becomes M (fun ξ η => ξ ^ 2 / a ^ 2 - η ^ 2 / b ^ 2 = 1) := by
  obtain ⟨l₁, l₂, hd, -, hB⟩ := conic_centre hM hA.ne
  rw [← hd] at hA hB
  have key : ∀ l m κ : ℝ, l * m < 0 → κ * l < 0 →
      Becomes M (fun ξ η => l * ξ ^ 2 + m * η ^ 2 + κ = 0) →
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
        Becomes M (fun ξ η => ξ ^ 2 / a ^ 2 - η ^ 2 / b ^ 2 = 1) := by
    intro l m κ hlm hκ hB
    have hl : l ≠ 0 := by rintro rfl; simp at hκ
    have hm : m ≠ 0 := by rintro rfl; simp at hlm
    have h3 : 0 < -κ / l := by
      have : -κ / l = -(κ * l) / l ^ 2 := by field_simp
      rw [this]
      exact div_pos (by linarith) (by positivity)
    have h4 : 0 < κ / m := by
      have : κ / m = κ * l * (l * m) / (l * m) ^ 2 := by field_simp
      rw [this]
      exact div_pos (mul_pos_of_neg_of_neg hκ hlm) (by positivity)
    refine ⟨√(-κ / l), √(κ / m), Real.sqrt_pos.2 h3, Real.sqrt_pos.2 h4,
      hB.congr fun ξ η => ?_⟩
    have : -κ / m = -(κ / m) := by ring
    rw [quotient_form hκ, Real.sq_sqrt h4.le, this, div_neg,
      sub_eq_add_neg]
  have hκ : M.det / (l₁ * l₂) ≠ 0 := div_ne_zero hD hA.ne
  have hl₁ : l₁ ≠ 0 := by rintro rfl; simp at hA
  rcases lt_or_gt_of_ne (mul_ne_zero hκ hl₁) with h | h
  · exact key l₁ l₂ _ hA h hB
  · refine key l₂ l₁ (M.det / (l₁ * l₂)) (by linarith) ?_
      (hB.turn.congr fun ξ η => ?_)
    · have : M.det / (l₁ * l₂) * l₂ * l₁ ^ 2 =
          M.det / (l₁ * l₂) * l₁ * (l₁ * l₂) := by ring
      have h2 : M.det / (l₁ * l₂) * l₂ * l₁ ^ 2 < 0 := by
        rw [this]; exact mul_neg_of_pos_of_neg h hA
      exact neg_of_mul_neg_left h2 (sq_nonneg _)
    · constructor <;> intro h <;> linarith [neg_sq η]

/-- **Two intersecting lines**: the determinant of the corner is negative
and the big determinant is zero. -/
theorem conic_two_lines (hM : M.IsSymm) (hA : (corner M).det < 0)
    (hD : M.det = 0) : ∃ k : ℝ, 0 < k ∧
      Becomes M (fun ξ η => η = k * ξ ∨ η = -(k * ξ)) := by
  obtain ⟨l₁, l₂, hd, -, hB⟩ := conic_centre hM hA.ne
  rw [← hd] at hA
  have hl₂ : l₂ ≠ 0 := by rintro rfl; simp at hA
  have h : 0 < -l₁ / l₂ := by
    have : -l₁ / l₂ = -(l₁ * l₂) / l₂ ^ 2 := by field_simp
    rw [this]
    exact div_pos (by linarith) (by positivity)
  refine ⟨√(-l₁ / l₂), Real.sqrt_pos.2 h, hB.congr fun ξ η => ?_⟩
  rw [← sq_eq_sq_iff_eq_or_eq_neg, mul_pow, Real.sq_sqrt h.le, hD,
    zero_div, add_zero, div_mul_eq_mul_div, eq_div_iff hl₂]
  constructor <;> intro h <;> linarith

/-- The axes when the determinant of the corner is zero: one eigenvalue is
zero and the other one is the trace. -/
private lemma axes_zero (hM : M.IsSymm) (hA : (corner M).det = 0) :
    ∃ c s m₁ m₂ : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      M.det = -(corner M).trace * m₂ ^ 2 ∧
      m₁ ^ 2 + m₂ ^ 2 = M 0 2 ^ 2 + M 1 2 ^ 2 ∧
      ∀ p q ξ η, conic M (c * ξ - s * η + (c * p - s * q))
          (s * ξ + c * η + (s * p + c * q)) =
        (corner M).trace * (ξ + p) ^ 2 + 2 * m₁ * (ξ + p) +
          2 * m₂ * (η + q) + M 2 2 := by
  obtain ⟨c, s, l₁, l₂, m₁, m₂, h, hd, ht, hD, hm, hF⟩ := axes hM
  rw [hA] at hd
  rcases mul_eq_zero.1 hd with h0 | h0
  · subst h0
    rw [zero_add] at ht
    refine ⟨-s, c, m₂, -m₁, by linarith, ?_, by linarith, ?_⟩
    · rw [hD, ← ht]; ring
    · intro p q ξ η
      have := hF (-q) p (-η) ξ
      rw [← ht]
      convert this using 2 <;> ring
  · subst h0
    rw [add_zero] at ht
    refine ⟨c, s, m₁, m₂, h, ?_, hm, ?_⟩
    · rw [hD, ← ht]; ring
    · intro p q ξ η
      rw [hF, ← ht]; ring

/-- **Parabola**: the determinant of the corner is zero and the big
determinant is not. -/
theorem conic_parabola (hM : M.IsSymm) (hA : (corner M).det = 0)
    (hD : M.det ≠ 0) :
    ∃ p : ℝ, 0 < p ∧ Becomes M (fun ξ η => ξ ^ 2 = 2 * p * η) := by
  obtain ⟨c, s, m₁, m₂, h, hd, -, hF⟩ := axes_zero hM hA
  set t := (corner M).trace
  have ht : t ≠ 0 := by rintro h0; simp [h0] at hd; exact hD hd
  have hm : m₂ ≠ 0 := by rintro rfl; simp at hd; exact hD hd
  have hB : Becomes M (fun ξ η => ξ ^ 2 = 2 * (-m₂ / t) * η) := by
    refine ⟨c, s,
      c * (-m₁ / t) - s * ((m₁ ^ 2 / t - M 2 2) / (2 * m₂)),
      s * (-m₁ / t) + c * ((m₁ ^ 2 / t - M 2 2) / (2 * m₂)), h,
      fun ξ η => ?_⟩
    rw [hF]
    have : t * (ξ + -m₁ / t) ^ 2 + 2 * m₁ * (ξ + -m₁ / t) +
        2 * m₂ * (η + (m₁ ^ 2 / t - M 2 2) / (2 * m₂)) + M 2 2 =
        t * (ξ ^ 2 - 2 * (-m₂ / t) * η) := by
      field_simp
      ring
    rw [this, mul_eq_zero, or_iff_right ht, sub_eq_zero]
  rcases lt_or_gt_of_ne (div_ne_zero (neg_ne_zero.2 hm) ht) with h0 | h0
  · refine ⟨-(-m₂ / t), by linarith, hB.turn.turn.congr fun ξ η => ?_⟩
    constructor <;> intro h <;> nlinarith
  · exact ⟨-m₂ / t, h0, hB⟩

/-- **Two parallel lines, a double line or nothing**: both determinants are
zero, but the quadratic part is not. The sign of the number on the right
decides. -/
theorem conic_parallel (hM : M.IsSymm) (hA : (corner M).det = 0)
    (h0 : corner M ≠ 0) (hD : M.det = 0) :
    Becomes M (fun ξ _ => ξ ^ 2 = (M 0 2 ^ 2 + M 1 2 ^ 2 -
      (corner M).trace * M 2 2) / (corner M).trace ^ 2) := by
  obtain ⟨c, s, m₁, m₂, h, hd, hm, hF⟩ := axes_zero hM hA
  have h1 := hM.apply 0 1
  have ht : (corner M).trace ≠ 0 := by
    intro ht
    refine h0 ?_
    simp only [corner, det_fin_two_of, trace_fin_two_of, h1] at hA ht
    have h2 : M 0 0 ^ 2 + M 0 1 ^ 2 = 0 := by
      have : M 1 1 = -M 0 0 := by linarith
      rw [this] at hA
      linarith
    have h3 : M 0 0 = 0 := by nlinarith [sq_nonneg (M 0 1)]
    have h4 : M 0 1 = 0 := by nlinarith [sq_nonneg (M 0 0)]
    have h5 : M 1 1 = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;> simp [corner, h1, h3, h4, h5]
  set t := (corner M).trace
  have hm₂ : m₂ = 0 := by
    rw [hD] at hd
    have : t * m₂ ^ 2 = 0 := by linarith
    simpa [ht] using this
  subst hm₂
  refine ⟨c, s, c * (-m₁ / t) - s * 0, s * (-m₁ / t) + c * 0, h,
    fun ξ η => ?_⟩
  change _ ↔ ξ ^ 2 = _
  rw [hF, ← hm, eq_div_iff (pow_ne_zero 2 ht)]
  have : t * (ξ + -m₁ / t) ^ 2 + 2 * m₁ * (ξ + -m₁ / t) +
      2 * 0 * (η + 0) + M 2 2 =
      (ξ ^ 2 * t ^ 2 - (m₁ ^ 2 + 0 ^ 2 - t * M 2 2)) / t := by
    field_simp
    ring
  rw [this, div_eq_zero_iff, or_iff_left ht, sub_eq_zero]

/-- **Every curve of the second order** is, after a motion, an ellipse, a
hyperbola, a parabola, two intersecting lines, two parallel lines, a double
line, a point, or it has no point at all. -/
theorem conic_classification (hM : M.IsSymm) (h0 : corner M ≠ 0) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Becomes M (fun ξ η => ξ ^ 2 / a ^ 2 + η ^ 2 / b ^ 2 = 1)) ∨
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Becomes M (fun ξ η => ξ ^ 2 / a ^ 2 - η ^ 2 / b ^ 2 = 1)) ∨
    (∃ p : ℝ, 0 < p ∧ Becomes M (fun ξ η => ξ ^ 2 = 2 * p * η)) ∨
    (∃ k : ℝ, 0 < k ∧
      Becomes M (fun ξ η => η = k * ξ ∨ η = -(k * ξ))) ∨
    (∃ a : ℝ, 0 < a ∧ Becomes M (fun ξ _ => ξ = a ∨ ξ = -a)) ∨
    Becomes M (fun ξ _ => ξ = 0) ∨
    Becomes M (fun ξ η => ξ = 0 ∧ η = 0) ∨ ∀ x y, conic M x y ≠ 0 := by
  rcases lt_trichotomy (corner M).det 0 with hA | hA | hA
  · by_cases hD : M.det = 0
    · exact .inr (.inr (.inr (.inl (conic_two_lines hM hA hD))))
    · exact .inr (.inl (conic_hyperbola hM hA hD))
  · by_cases hD : M.det = 0
    · have h := conic_parallel hM hA h0 hD
      set k := (M 0 2 ^ 2 + M 1 2 ^ 2 - (corner M).trace * M 2 2) /
        (corner M).trace ^ 2
      rcases lt_trichotomy k 0 with hk | hk | hk
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ?_))))))
        exact (h.congr fun ξ η => iff_false_intro fun h1 => by
          nlinarith [sq_nonneg ξ]).empty
      · refine .inr (.inr (.inr (.inr (.inr (.inl (h.congr ?_))))))
        intro ξ η
        rw [hk, sq_eq_zero_iff]
      · refine .inr (.inr (.inr (.inr (.inl ⟨√k, Real.sqrt_pos.2 hk,
          h.congr fun ξ η => ?_⟩))))
        rw [← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt hk.le]
    · exact .inr (.inr (.inl (conic_parabola hM hA hD)))
  · have ht : (corner M).trace ≠ 0 := by
      intro ht
      have h1 := hM.apply 0 1
      simp only [corner, det_fin_two_of, trace_fin_two_of, h1] at hA ht
      have h2 : M 1 1 = -M 0 0 := by linarith
      rw [h2] at hA
      nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1)]
    rcases lt_trichotomy ((corner M).trace * M.det) 0 with hD | hD | hD
    · exact .inl (conic_ellipse hM hA hD)
    · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
      exact conic_point hM hA ((mul_eq_zero.1 hD).resolve_left ht)
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
        (conic_empty hM hA hD)))))))

/-- The worked example: the two determinants and the trace; the turned axes,
in which `5x² + 4xy + 8y² - 16x + 8y - 16` loses its mixed term, and the
shift that leaves `4ξ² + 9η² - 36`; two points of the curve; and the same
equation as `9 (x² + y²) = (2x - y + 4)²`, which says that the origin is a
focus and `2x - y + 4 = 0` its directrix. -/
theorem conic_example :
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![5, 2, -8; 2, 8, 4; -8, 4, -16]
    (∀ x y, conic M x y =
      5 * x ^ 2 + 4 * x * y + 8 * y ^ 2 - 16 * x + 8 * y - 16) ∧
    (corner M).det = 36 ∧ (corner M).trace = 13 ∧ M.det = -1296 ∧
    (∀ ξ η, conic M ((2 * ξ + η) / √5) ((-ξ + 2 * η) / √5) =
      4 * ξ ^ 2 + 9 * η ^ 2 - 8 * √5 * ξ - 16) ∧
    (∀ ξ η, conic M ((2 * ξ + η) / √5 + 2) ((-ξ + 2 * η) / √5 - 1) =
      4 * ξ ^ 2 + 9 * η ^ 2 - 36) ∧
    conic M 0 1 = 0 ∧ conic M 0 (-2) = 0 ∧
    ∀ x y, conic M x y = 9 * (x ^ 2 + y ^ 2) - (2 * x - y + 4) ^ 2 := by
  intro M
  have h : ∀ x y, conic M x y =
      5 * x ^ 2 + 4 * x * y + 8 * y ^ 2 - 16 * x + 8 * y - 16 := by
    intro x y
    rw [conic_expand (by ext i j; fin_cases i <;> fin_cases j <;> rfl)]
    simp [M]
    ring
  have h5 : √(5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : √(5 : ℝ) ≠ 0 := by positivity
  refine ⟨h, ?_, ?_, ?_, fun ξ η => ?_, fun ξ η => ?_, ?_, ?_,
    fun x y => ?_⟩
  · simp [M, corner, det_fin_two]; norm_num
  · simp [M, corner, trace_fin_two]; norm_num
  · simp [M, det_fin_three]; norm_num
  · rw [h]
    field_simp
    ring_nf
    rw [show √(5 : ℝ) ^ 3 = √5 ^ 2 * √5 by ring, h5]
    ring
  · rw [h]
    field_simp
    ring_nf
    rw [h5]
    ring
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [h]; ring

/-- The curve `x² - xy - y² = 1` through the pairs `(2, 1)`, `(5, 3)` and
`(13, 8)` of Fibonacci numbers: `det A = -5 / 4` and `det M = 5 / 4`, so it is
a hyperbola. -/
theorem fibonacci_conic :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, -1 / 2, 0; -1 / 2, -1, 0; 0, 0, -1]
    (∀ x y, conic M x y = x ^ 2 - x * y - y ^ 2 - 1) ∧
    (conic M 2 1 = 0 ∧ conic M 5 3 = 0 ∧ conic M 13 8 = 0) ∧
    (corner M).det = -5 / 4 ∧ M.det = 5 / 4 ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Becomes M (fun ξ η => ξ ^ 2 / a ^ 2 - η ^ 2 / b ^ 2 = 1) := by
  intro M
  have hM : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have h1 : (corner M).det = -5 / 4 := by
    simp [M, corner, det_fin_two]; norm_num
  have h2 : M.det = 5 / 4 := by simp [M, det_fin_three]; norm_num
  have h3 : ∀ x y, conic M x y = x ^ 2 - x * y - y ^ 2 - 1 := fun x y => by
    rw [conic_expand hM]
    simp [M]
    ring
  refine ⟨h3, ⟨?_, ?_, ?_⟩, h1, h2, conic_hyperbola hM
    (by rw [h1]; norm_num) (by rw [h2]; norm_num)⟩ <;> rw [h3] <;> norm_num

/-! ## Focus, directrix, orbits -/

/-- **Focus and directrix.** The points whose distance from the origin is
`e` times the distance from the line `x = p / e` are the points of one curve
of the second order. -/
theorem focus_directrix {e : ℝ} (he : 0 < e) (p x y : ℝ) :
    √(x ^ 2 + y ^ 2) = e * |p / e - x| ↔
      (1 - e ^ 2) * x ^ 2 + y ^ 2 + 2 * e * p * x - p ^ 2 = 0 := by
  have h : e * |p / e - x| = |p - e * x| := by
    rw [← abs_of_pos he, ← abs_mul, abs_of_pos he]
    congr 1
    field_simp
  rw [h]
  constructor
  · intro h1
    have h2 := congrArg (fun z => z ^ 2) h1
    simp only [Real.sq_sqrt (by positivity : 0 ≤ x ^ 2 + y ^ 2),
      sq_abs] at h2
    linarith
  · intro h1
    rw [show x ^ 2 + y ^ 2 = (p - e * x) ^ 2 by linarith,
      Real.sqrt_sq_eq_abs]

/-- **The eccentricity decides the type.** The curve of the focus and the
directrix has `det A = 1 - e²` and `det M = -p²`; so it is an ellipse for
`e < 1`, a parabola for `e = 1` and a hyperbola for `e > 1`. -/
theorem focus_type {e p : ℝ} (he : 0 < e) (hp : 0 < p) :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1 - e ^ 2, 0, e * p; 0, 1, 0; e * p, 0, -p ^ 2]
    (∀ x y, conic M x y = 0 ↔ √(x ^ 2 + y ^ 2) = e * |p / e - x|) ∧
    (corner M).det = 1 - e ^ 2 ∧ M.det = -p ^ 2 ∧
    (e < 1 → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Becomes M (fun ξ η => ξ ^ 2 / a ^ 2 + η ^ 2 / b ^ 2 = 1)) ∧
    (e = 1 → ∃ q : ℝ, 0 < q ∧ Becomes M (fun ξ η => ξ ^ 2 = 2 * q * η)) ∧
    (1 < e → ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      Becomes M (fun ξ η => ξ ^ 2 / a ^ 2 - η ^ 2 / b ^ 2 = 1)) := by
  intro M
  have hM : M.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA : (corner M).det = 1 - e ^ 2 := by
    simp [M, corner, det_fin_two]
  have ht : (corner M).trace = 2 - e ^ 2 := by
    simp [M, corner, trace_fin_two]; ring
  have hD : M.det = -p ^ 2 := by
    simp [M, det_fin_three]; ring
  have hD0 : M.det ≠ 0 := by
    rw [hD]; exact neg_ne_zero.2 (pow_ne_zero 2 hp.ne')
  refine ⟨fun x y => ?_, hA, hD, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [focus_directrix he, conic_expand hM]
    simp only [M, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_two, tail_cons, head_cons, empty_val', cons_val_fin_one,
      head_fin_const]
    constructor <;> intro h <;> linarith
  · refine conic_ellipse hM (by rw [hA]; nlinarith) ?_
    rw [ht, hD]
    have : 0 < (2 - e ^ 2) * p ^ 2 :=
      mul_pos (by nlinarith) (by positivity)
    linarith
  · exact conic_parabola hM (by rw [hA, h]; norm_num) hD0
  · exact conic_hyperbola hM (by rw [hA]; nlinarith) hD0

/-- **The polar equation.** For every `e > 0` the equation `r = p / (1 + e
cos φ)`, written without the fraction, describes the points of the curve of
the focus and the directrix that lie on the same side of the directrix as
the focus; for `e ≤ 1` these are all points of the curve. -/
theorem polar_equation {e p r φ : ℝ} (he : 0 < e) (hp : 0 < p)
    (hr : 0 < r) : let x := r * cos φ
    let y := r * sin φ
    (r * (1 + e * cos φ) = p ↔
      √(x ^ 2 + y ^ 2) = e * |p / e - x| ∧ x < p / e) ∧
    (r * (1 + e * cos φ) = p ↔ r = p - e * x) ∧
    (e ≤ 1 → √(x ^ 2 + y ^ 2) = e * |p / e - x| → x < p / e) := by
  intro x y
  have hxy : √(x ^ 2 + y ^ 2) = r := by
    have : x ^ 2 + y ^ 2 = r ^ 2 := by
      simp only [x, y]
      linear_combination r ^ 2 * sin_sq_add_cos_sq φ
    rw [this, sqrt_sq hr.le]
  have h1 : e * |p / e - x| = |p - e * x| := by
    rw [← abs_of_pos he, ← abs_mul, abs_of_pos he]
    congr 1
    field_simp
  have h2 : r * (1 + e * cos φ) = r + e * x := by simp only [x]; ring
  rw [hxy, h1, h2]
  refine ⟨⟨fun h => ?_, fun ⟨h, h3⟩ => ?_⟩, ?_, fun he1 h => ?_⟩
  · have h3 : 0 < p - e * x := by linarith
    refine ⟨by rw [abs_of_pos h3]; linarith, ?_⟩
    rw [lt_div_iff₀ he]; linarith
  · rw [lt_div_iff₀ he] at h3
    rw [abs_of_pos (by linarith)] at h
    linarith
  · constructor <;> intro h <;> linarith
  · by_contra h3
    have h4 : p ≤ e * x := by
      have := (div_le_iff₀ he).1 (not_lt.1 h3)
      linarith
    rw [abs_of_nonpos (by linarith)] at h
    have h5 : x ≤ r := by
      have := cos_le_one φ
      simp only [x]
      nlinarith
    have h6 : e * x ≤ r := by
      rcases le_or_gt 0 x with h7 | h7
      · nlinarith
      · nlinarith
    linarith

/-- **One ellipse, four descriptions**, for `0 < e < 1` and a point at the
distance `r > 0` from the origin, in the direction `φ`: focus and directrix;
the polar equation; the equation in the axes, with the centre `(-e a, 0)`;
the two foci, with a constant sum of the distances. -/
theorem ellipse_four_ways {e p a b r φ : ℝ} (he : 0 < e) (he1 : e < 1)
    (hp : 0 < p) (ha : a = p / (1 - e ^ 2)) (hb : b = p / √(1 - e ^ 2))
    (hr : 0 < r) : let x := r * Real.cos φ
    let y := r * Real.sin φ
    [√(x ^ 2 + y ^ 2) = e * |p / e - x|,
      r = p / (1 + e * Real.cos φ),
      (x + e * a) ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 = 1,
      r + √((x + 2 * e * a) ^ 2 + y ^ 2) = 2 * a].TFAE := by
  intro x y
  have hxy : x ^ 2 + y ^ 2 = r ^ 2 := by
    simp only [x, y]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  have h1 : 0 < 1 - e ^ 2 := by nlinarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have hpa : p = a * (1 - e ^ 2) := by rw [ha]; field_simp
  have hb2 : b ^ 2 = a ^ 2 * (1 - e ^ 2) := by
    rw [hb, div_pow, Real.sq_sqrt h1.le, ha]; field_simp
  have hx : |x| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg y]) hr.le
  have hx1 := (abs_le.1 hx).1
  have hx2 := (abs_le.1 hx).2
  have key : (1 - e ^ 2) * x ^ 2 + y ^ 2 + 2 * e * p * x - p ^ 2 = 0 ↔
      r = p - e * x := by
    constructor
    · intro h
      have h2 : (r - (p - e * x)) * (r + (p - e * x)) = 0 := by
        linear_combination h - hxy
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · nlinarith
    · intro h
      rw [h] at hxy
      linarith
  tfae_have 1 ↔ 2 := by
    rw [focus_directrix he, key]
    have h2 : 0 < 1 + e * Real.cos φ := by
      nlinarith [Real.neg_one_le_cos φ]
    rw [eq_div_iff h2.ne']
    constructor <;> intro h <;> simp only [x] at * <;> linarith
  tfae_have 1 ↔ 3 := by
    rw [focus_directrix he, hb2]
    have : (x + e * a) ^ 2 / a ^ 2 + y ^ 2 / (a ^ 2 * (1 - e ^ 2)) - 1 =
        ((1 - e ^ 2) * x ^ 2 + y ^ 2 + 2 * e * p * x - p ^ 2) /
          (a ^ 2 * (1 - e ^ 2)) := by
      rw [hpa]
      field_simp
      ring
    rw [← sub_eq_zero (a := _ / a ^ 2 + _), this, div_eq_zero_iff,
      or_iff_left (by positivity)]
  tfae_have 1 ↔ 4 := by
    rw [focus_directrix he, key]
    constructor
    · intro h
      have h2 : (x + 2 * e * a) ^ 2 + y ^ 2 = (2 * a - r) ^ 2 := by
        rw [hpa] at h
        linear_combination hxy + 4 * a * h
      have h3 : 0 ≤ 2 * a - r := by
        rw [h, hpa]
        nlinarith [mul_pos ha0 he, mul_pos he hr]
      rw [h2, Real.sqrt_sq h3]
      ring
    · intro h
      have h2 : √((x + 2 * e * a) ^ 2 + y ^ 2) = 2 * a - r := by linarith
      have h3 := congrArg (fun z => z ^ 2) h2
      simp only [Real.sq_sqrt
        (by positivity : 0 ≤ (x + 2 * e * a) ^ 2 + y ^ 2)] at h3
      rw [hpa]
      have h4 : a * (r - (a * (1 - e ^ 2) - e * x)) = 0 := by
        linear_combination (1 / 4) * h3 - (1 / 4) * hxy
      have := (mul_eq_zero.1 h4).resolve_left ha0.ne'
      linarith
  tfae_finish

/-- What `p` and `e` say about the ellipse: the axes, the distance `e a` of
the focus from the centre, and the nearest and the farthest point. -/
theorem semi_axes {e p a b : ℝ} (he : 0 < e) (he1 : e < 1) (hp : 0 < p)
    (ha : a = p / (1 - e ^ 2)) (hb : b = p / √(1 - e ^ 2)) :
    b ^ 2 = a ^ 2 * (1 - e ^ 2) ∧ p = b ^ 2 / a ∧
      (e * a) ^ 2 = a ^ 2 - b ^ 2 ∧
      p / (1 + e) = a * (1 - e) ∧ p / (1 - e) = a * (1 + e) := by
  have h1 : 0 < 1 - e ^ 2 := by nlinarith
  have h2 : (0 : ℝ) < 1 - e := by linarith
  have h3 : (0 : ℝ) < 1 + e := by linarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have hpa : p = a * (1 - e ^ 2) := by rw [ha]; field_simp
  have hb2 : b ^ 2 = a ^ 2 * (1 - e ^ 2) := by
    rw [hb, div_pow, Real.sq_sqrt h1.le, ha]; field_simp
  refine ⟨hb2, ?_, ?_, ?_, ?_⟩
  · rw [hb2, eq_div_iff ha0.ne', hpa]; ring
  · rw [hb2]; ring
  · rw [div_eq_iff h3.ne', hpa]; ring
  · rw [div_eq_iff h2.ne', hpa]; ring

/-- The parabola, `e = 1`: the same distance from the focus and from the
directrix `x = p`. -/
theorem parabola_focus (p x y : ℝ) :
    √(x ^ 2 + y ^ 2) = |p - x| ↔ y ^ 2 = 2 * p * (p / 2 - x) := by
  have h := focus_directrix one_pos p x y
  simp only [one_mul, div_one] at h
  rw [h]
  constructor <;> intro h <;> linarith

/-- **The hyperbola**: for `e > 1` the polar equation describes the branch
that bends around the focus, and only that branch. -/
theorem hyperbola_branch {e p a r φ : ℝ} (he : 1 < e) (hp : 0 < p)
    (ha : a = p / (e ^ 2 - 1)) (hr : 0 < r) : let x := r * Real.cos φ
    let y := r * Real.sin φ
    r * (1 + e * Real.cos φ) = p ↔
      (x - e * a) ^ 2 / a ^ 2 - y ^ 2 / (a ^ 2 * (e ^ 2 - 1)) = 1 ∧
        x ≤ a * (e - 1) := by
  intro x y
  have hxy : x ^ 2 + y ^ 2 = r ^ 2 := by
    simp only [x, y]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  have h1 : 0 < e ^ 2 - 1 := by nlinarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have hpa : p = a * (e ^ 2 - 1) := by rw [ha]; field_simp
  have h2 : (x - e * a) ^ 2 / a ^ 2 - y ^ 2 / (a ^ 2 * (e ^ 2 - 1)) - 1 =
      ((p - e * x) ^ 2 - r ^ 2) / (a ^ 2 * (e ^ 2 - 1)) := by
    rw [← hxy, hpa]
    field_simp
    ring
  have h3 : r * (1 + e * Real.cos φ) = r + e * x := by simp only [x]; ring
  rw [← sub_eq_zero (a := _ - _), h2, div_eq_zero_iff,
    or_iff_left (by positivity), h3]
  constructor
  · intro h
    refine ⟨by rw [← h]; ring, ?_⟩
    have h4 : x ≤ r := by
      have := Real.cos_le_one φ
      simp only [x]
      nlinarith
    rw [hpa] at h
    have h5 : (1 + e) * x ≤ (1 + e) * (a * (e - 1)) := by nlinarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  · rintro ⟨h, h4⟩
    have h5 : (p - e * x - r) * (p - e * x + r) = 0 := by
      linear_combination h
    have h6 : 0 < p - e * x := by rw [hpa]; nlinarith
    rcases mul_eq_zero.1 h5 with h7 | h7 <;> linarith

/-- **The two foci of a hyperbola.** The same branch, with the second focus
`(2 e a, 0)`: the difference of the distances from the two foci is `2 a`. -/
theorem hyperbola_two_foci {e p a r φ : ℝ} (he : 1 < e) (hp : 0 < p)
    (ha : a = p / (e ^ 2 - 1)) (hr : 0 < r) : let x := r * Real.cos φ
    let y := r * Real.sin φ
    r * (1 + e * Real.cos φ) = p ↔
      √((x - 2 * e * a) ^ 2 + y ^ 2) - r = 2 * a := by
  intro x y
  have hxy : x ^ 2 + y ^ 2 = r ^ 2 := by
    simp only [x, y]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  have h1 : 0 < e ^ 2 - 1 := by nlinarith
  have ha0 : 0 < a := by rw [ha]; positivity
  have hpa : p = a * (e ^ 2 - 1) := by rw [ha]; field_simp
  have h3 : r * (1 + e * Real.cos φ) = r + e * x := by simp only [x]; ring
  rw [h3, sub_eq_iff_eq_add,
    Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  constructor
  · intro h
    linear_combination hxy - 4 * a * h - 4 * a * hpa
  · intro h
    have h4 : 4 * a * (r + e * x - p) = 0 := by
      linear_combination hxy - h - 4 * a * hpa
    have := (mul_eq_zero.1 h4).resolve_left (by positivity)
    linarith

/-- **Every ellipse that is not a circle and every hyperbola has a focus and
a directrix**: from the semi-axes to the eccentricity and the parameter. -/
theorem axes_to_focus {a b : ℝ} (hb : 0 < b) (ha : 0 < a) :
    (b < a → let e := √(a ^ 2 - b ^ 2) / a
      let p := b ^ 2 / a
      0 < e ∧ e < 1 ∧ 0 < p ∧ a = p / (1 - e ^ 2) ∧
        b = p / √(1 - e ^ 2)) ∧
    (let e := √(a ^ 2 + b ^ 2) / a
      let p := b ^ 2 / a
      1 < e ∧ 0 < p ∧ a = p / (e ^ 2 - 1) ∧
        b ^ 2 = a ^ 2 * (e ^ 2 - 1)) := by
  constructor
  · intro hba e p
    have h1 : 0 < a ^ 2 - b ^ 2 := by nlinarith
    have h2 : e ^ 2 = (a ^ 2 - b ^ 2) / a ^ 2 := by
      simp only [e]; rw [div_pow, sq_sqrt h1.le]
    have h3 : 1 - e ^ 2 = b ^ 2 / a ^ 2 := by rw [h2]; field_simp; ring
    have h4 : 0 < e := div_pos (sqrt_pos.2 h1) ha
    refine ⟨h4, ?_, by positivity, ?_, ?_⟩
    · have : 0 < b ^ 2 / a ^ 2 := by positivity
      nlinarith
    · rw [h3]; simp only [p]; field_simp
    · rw [h3, ← div_pow, sqrt_sq (by positivity)]
      simp only [p]; field_simp
  · intro e p
    have h1 : 0 < a ^ 2 + b ^ 2 := by positivity
    have h2 : e ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 := by
      simp only [e]; rw [div_pow, sq_sqrt h1.le]
    have h3 : e ^ 2 - 1 = b ^ 2 / a ^ 2 := by rw [h2]; field_simp; ring
    have h4 : 0 < e := div_pos (sqrt_pos.2 h1) ha
    refine ⟨?_, by positivity, ?_, ?_⟩
    · have : 0 < b ^ 2 / a ^ 2 := by positivity
      nlinarith
    · rw [h3]; simp only [p]; field_simp
    · rw [h3]; field_simp

/-- For every eccentricity the point nearest to the focus lies in the
direction `φ = 0`, at the distance `p / (1 + e)`. -/
theorem nearest_point {e p : ℝ} (he : 0 ≤ e) (hp : 0 < p) :
    p / (1 + e) * (1 + e * cos 0) = p ∧
    ∀ r φ : ℝ, 0 < r → r * (1 + e * cos φ) = p → p / (1 + e) ≤ r := by
  have h1 : 0 < 1 + e := by linarith
  refine ⟨by rw [cos_zero, mul_one]; field_simp, fun r φ hr h => ?_⟩
  rw [div_le_iff₀ h1, ← h]
  have := mul_le_mul_of_nonneg_left (cos_le_one φ) he
  exact mul_le_mul_of_nonneg_left (by linarith) hr.le

/-- For `e > 1` the distance is finite only in the directions closer to
`φ = 0` than the angle with the cosine `-1 / e`; so along the whole path the
direction of the motion turns by `2 arcsin (1 / e)`. -/
theorem open_directions {e φ : ℝ} (he : 1 < e) (hφ : |φ| ≤ π) :
    (0 < 1 + e * cos φ ↔ |φ| < arccos (-(1 / e))) ∧
    2 * arccos (-(1 / e)) - π = 2 * arcsin (1 / e) := by
  have h0 : 0 < e := by linarith
  have h1 : 1 / e ≤ 1 := by rw [div_le_one h0]; exact he.le
  have h2 : 0 < 1 / e := by positivity
  constructor
  · have h3 : 1 + e * cos φ = e * (cos φ + 1 / e) := by field_simp; ring
    rw [← strictAntiOn_cos.lt_iff_gt
      ⟨arccos_nonneg _, arccos_le_pi _⟩ ⟨abs_nonneg φ, hφ⟩,
      cos_arccos (by linarith) (by linarith), cos_abs, neg_lt_iff_pos_add,
      h3, mul_pos_iff_of_pos_left h0]
  · rw [arccos_eq_pi_div_two_sub_arcsin, arcsin_neg]; ring

/-- On an elliptic orbit the distance from the focus runs from `a (1 - e)`,
at `φ = 0`, to `a (1 + e)`, at `φ = π`. For the orbit of the Earth, with
`a = 149.6` and `e = 0.0167`, these are `147.10` and `152.10`; the Sun is
`2.50` away from the centre, and the axes differ by `0.021`. All in millions
of kilometres, to the digits shown. -/
theorem orbit_extremes {a e : ℝ} (ha : 0 < a) (he : 0 ≤ e) (he1 : e < 1) :
    let r := fun φ => a * (1 - e ^ 2) / (1 + e * Real.cos φ)
    (∀ φ, a * (1 - e) ≤ r φ ∧ r φ ≤ a * (1 + e)) ∧
    r 0 = a * (1 - e) ∧ r Real.pi = a * (1 + e) ∧
    |149.6 * (1 - 0.0167) - 147.10| < (0.005 : ℝ) ∧
    |149.6 * (1 + 0.0167) - 152.10| < (0.005 : ℝ) ∧
    |149.6 * 0.0167 - 2.50| < (0.005 : ℝ) ∧
    |149.6 * (1 - √(1 - 0.0167 ^ 2)) - 0.021| < (0.0005 : ℝ) := by
  intro r
  have h2 : (0 : ℝ) < 1 - e := by linarith
  have h3 : (0 : ℝ) < 1 + e := by linarith
  refine ⟨fun φ => ?_, ?_, ?_, by norm_num [abs_lt], by norm_num [abs_lt],
    by norm_num [abs_lt], ?_⟩
  · have hc := Real.neg_one_le_cos φ
    have hc1 := Real.cos_le_one φ
    have h : 0 < 1 + e * Real.cos φ := by nlinarith
    have h4 : 0 ≤ a * (1 - e) := by positivity
    have h5 : 0 ≤ a * (1 + e) := by positivity
    constructor
    · rw [le_div_iff₀ h]
      nlinarith [mul_nonneg h4 (mul_nonneg he (sub_nonneg.2 hc1))]
    · rw [div_le_iff₀ h]
      nlinarith [mul_nonneg h5 (mul_nonneg he (neg_le_iff_add_nonneg.1 hc))]
  · simp only [r, Real.cos_zero, mul_one]
    rw [div_eq_iff h3.ne']; ring
  · simp only [r, Real.cos_pi]
    rw [div_eq_iff (by linarith)]; ring
  · have h4 : (0.99986 : ℝ) < √(1 - 0.0167 ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have h5 : √(1 - 0.0167 ^ 2) < (0.999861 : ℝ) := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]
    constructor <;> linarith

/-- The numbers of two visitors. Halley's comet, with `a = 17.93` and
`e = 0.96794`, comes as near as `0.575` and goes as far as `35.3`. The
interstellar object 3I/ATLAS, on its orbit near the Sun with the nearest
distance `1.356` and `e = 6.137`, has `p = 9.68`, and is seen from the Sun
only in directions up to `99.4` degrees from the nearest point, so its path
turns by `18.8` degrees. All to the digits shown. -/
theorem visitors :
    |17.93 * (1 - 0.96794) - 0.575| < (0.0005 : ℝ) ∧
    |17.93 * (1 + 0.96794) - 35.3| < (0.05 : ℝ) ∧
    |1.356 * (1 + 6.137) - 9.68| < (0.005 : ℝ) ∧
    |arccos (-(1 / 6.137)) * (180 / π) - 99.4| < 0.05 ∧
    |2 * arcsin (1 / 6.137) * (180 / π) - 18.8| < 0.05 := by
  refine ⟨by norm_num [abs_lt], by norm_num [abs_lt], by norm_num [abs_lt],
    ?_⟩
  have hp1 := pi_gt_d4
  have hp2 := pi_lt_d4
  have hpi : 0 < π := pi_pos
  have h1 : 9.375 * (π / 180) < arcsin (1 / 6.137) := by
    set x := 9.375 * (π / 180) with hx
    have h0 : 0.1636 < x := by rw [hx]; linarith
    have h2 : x < 0.16363 := by rw [hx]; linarith
    rw [lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ (by norm_num)]
    have h3 := sin_bound (x := x) (by rw [abs_of_pos (by linarith)]; linarith)
    rw [abs_of_pos (by linarith : 0 < x)] at h3
    have h4 := (abs_le.1 h3).2
    have h5 : 0.1636 ^ 3 ≤ x ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h0.le 3
    have h6 : x ^ 5 ≤ 0.16363 ^ 5 :=
      pow_le_pow_left₀ (by linarith) h2.le 5
    norm_num at h5 h6 ⊢
    linarith
  have h2 : arcsin (1 / 6.137) < 9.425 * (π / 180) := by
    set x := 9.425 * (π / 180) with hx
    have h0 : 0.16449 < x := by rw [hx]; linarith
    have h2 : x < 0.1645 := by rw [hx]; linarith
    rw [arcsin_lt_iff_lt_sin (by norm_num) ⟨by linarith, by linarith⟩]
    have h3 := sin_gt_sub_cube (x := x) (by linarith)
    have h4 : x ^ 3 ≤ 0.1645 ^ 3 :=
      pow_le_pow_left₀ (by linarith) h2.le 3
    norm_num at h4 ⊢
    linarith
  have h3 : arccos (-(1 / 6.137)) = π / 2 + arcsin (1 / 6.137) := by
    rw [arccos_eq_pi_div_two_sub_arcsin, arcsin_neg]; ring
  have h4 : arccos (-(1 / 6.137)) * (180 / π) =
      90 + arcsin (1 / 6.137) * (180 / π) := by
    rw [h3]; field_simp; ring
  have h5 : 9.375 < arcsin (1 / 6.137) * (180 / π) := by
    have := mul_lt_mul_of_pos_right h1 (by positivity : 0 < 180 / π)
    rwa [mul_assoc, show π / 180 * (180 / π) = 1 by field_simp,
      mul_one] at this
  have h6 : arcsin (1 / 6.137) * (180 / π) < 9.425 := by
    have := mul_lt_mul_of_pos_right h2 (by positivity : 0 < 180 / π)
    rwa [mul_assoc, show π / 180 * (180 / π) = 1 by field_simp,
      mul_one] at this
  rw [h4, abs_lt, abs_lt, mul_assoc]
  refine ⟨?_, ?_⟩ <;> constructor <;> linarith

/-! ## Surfaces of the second order -/

/-- The left side of the general equation of the second order in any number
of variables. -/
def quadric (A : Matrix n n ℝ) (b : n → ℝ) (k : ℝ) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x) + 2 * (b ⬝ᵥ x) + k

/-- Turn the axes and move the origin: a linear term is left only where the
eigenvalue is zero. -/
private lemma turn_and_move (A : Matrix n n ℝ) (hA : A.IsSymm) (b : n → ℝ)
    (k : ℝ) : ∃ Q ∈ orthogonalGroup n ℝ, ∃ (p l m : n → ℝ) (k' : ℝ),
      (∀ i, A *ᵥ Q.col i = l i • Q.col i) ∧ (∀ i, l i = 0 ∨ m i = 0) ∧
      ∀ w, quadric A b k (Q *ᵥ w + p) =
        ∑ i, l i * w i ^ 2 + 2 * (m ⬝ᵥ w) + k' := by
  obtain ⟨Q, hQ, l, hl, hq⟩ := principal_axes A hA
  let u : n → ℝ := fun i => -(b ᵥ* Q) i / l i
  refine ⟨Q, hQ, Q *ᵥ u, l, fun i => if l i = 0 then (b ᵥ* Q) i else 0,
    k + ∑ i, (l i * u i ^ 2 + 2 * (b ᵥ* Q) i * u i), hl, fun i => ?_,
    fun w => ?_⟩
  · by_cases h : l i = 0 <;> simp [h]
  · rw [← mulVec_add, quadric, hq, dotProduct_mulVec, dotProduct, dotProduct,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, add_comm k,
      ← add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : l i = 0
    · simp [h, u]
    · simp only [h, ite_false, u, Pi.add_apply]
      field_simp
      ring

/-- Columns that turn the form into squares are eigenvectors. -/
private lemma eigen_of_form {A Q : Matrix n n ℝ} (hA : A.IsSymm)
    (hQ : Q ∈ orthogonalGroup n ℝ) {l : n → ℝ}
    (h : ∀ w, (Q *ᵥ w) ⬝ᵥ (A *ᵥ (Q *ᵥ w)) = ∑ i, l i * w i ^ 2) (i : n) :
    A *ᵥ Q.col i = l i • Q.col i := by
  have h1 : Qᵀ * A * Q = diagonal l := by
    refine form_matrix.2 _ _ ?_ (isSymm_diagonal l) fun w => ?_
    · simp [IsSymm, hA.eq, Matrix.mul_assoc]
    · rw [← form_change, h]
      simp [dotProduct, mulVec_diagonal]
      exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : A * Q = Q * diagonal l := by
    rw [← h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (mem_orthogonalGroup_iff n ℝ).1 hQ, Matrix.one_mul]
  ext j
  have := congrFun (congrFun h2 j) i
  rw [mul_diagonal] at this
  simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using this

/-- And eigenvectors as columns turn the form into squares. -/
private lemma form_of_eigen {A Q : Matrix n n ℝ}
    (hQ : Q ∈ orthogonalGroup n ℝ) {l : n → ℝ}
    (h : ∀ i, A *ᵥ Q.col i = l i • Q.col i) (w : n → ℝ) :
    (Q *ᵥ w) ⬝ᵥ (A *ᵥ (Q *ᵥ w)) = ∑ i, l i * w i ^ 2 := by
  have h1 : A * Q = Q * diagonal l := by
    ext j i
    have := congrFun (h i) j
    rw [mul_diagonal]
    simpa [mulVec, dotProduct, Matrix.mul_apply, mul_comm] using this
  rw [form_change, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
    (mem_orthogonalGroup_iff' n ℝ).1 hQ, Matrix.one_mul]
  simp [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The mirror in the hyperplane orthogonal to `u`. -/
private noncomputable def mir (u : n → ℝ) : Matrix n n ℝ :=
  1 - (2 / (u ⬝ᵥ u)) • vecMulVec u u

private lemma mir_mulVec (u w : n → ℝ) :
    mir u *ᵥ w = w - (2 * (u ⬝ᵥ w) / (u ⬝ᵥ u)) • u := by
  ext i
  simp [mir, sub_mulVec, smul_mulVec, vecMulVec_mulVec]
  ring

private lemma mir_mem (u : n → ℝ) : mir u ∈ orthogonalGroup n ℝ := by
  rw [mem_orthogonalGroup_iff]
  have hs : (mir u)ᵀ = mir u := by
    simp [mir, transpose_vecMulVec]
  rw [hs]
  by_cases h : u ⬝ᵥ u = 0
  · simp [mir, h]
  · simp only [mir, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, smul_mul_smul_comm, vecMulVec_mul_vecMulVec]
    ext i j
    simp [vecMulVec_apply]
    field_simp
    ring

/-- **The equation in its simplest form, in every dimension.** Orthogonal
axes along eigenvectors and a shift leave only squares and a constant, or
only squares and one linear term in a direction whose eigenvalue is zero. -/
theorem simplest_form (A : Matrix n n ℝ) (hA : A.IsSymm) (b : n → ℝ)
    (k : ℝ) : ∃ Q ∈ orthogonalGroup n ℝ, ∃ p l : n → ℝ,
      (∀ i, A *ᵥ Q.col i = l i • Q.col i) ∧
      ((∃ c : ℝ, ∀ w, quadric A b k (Q *ᵥ w + p) =
          ∑ i, l i * w i ^ 2 + c) ∨
        ∃ (j : n) (r : ℝ), l j = 0 ∧ 0 < r ∧
          ∀ w, quadric A b k (Q *ᵥ w + p) =
            ∑ i, l i * w i ^ 2 + 2 * r * w j) := by
  obtain ⟨Q, hQ, p, l, m, k', hl, hm, hF⟩ := turn_and_move A hA b k
  by_cases h0 : m = 0
  · refine ⟨Q, hQ, p, l, hl, Or.inl ⟨k', fun w => ?_⟩⟩
    rw [hF, h0]
    simp
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
    have hlj : l j = 0 := (hm j).resolve_right hj
    have hmm : 0 < m ⬝ᵥ m := by
      have := dotProduct_self_star_pos_iff.2 h0
      simpa using this
    set r := √(m ⬝ᵥ m)
    have hr : 0 < r := Real.sqrt_pos.2 hmm
    have hr2 : r ^ 2 = m ⬝ᵥ m := Real.sq_sqrt hmm.le
    let u : n → ℝ := m - r • Pi.single j 1
    have hu : ∀ i, l i ≠ 0 → u i = 0 := by
      intro i hi
      have hij : i ≠ j := by rintro rfl; exact hi hlj
      simp [u, (hm i).resolve_left hi, hij]
    have hS : ∀ w, ∑ i, l i * (mir u *ᵥ w) i ^ 2 = ∑ i, l i * w i ^ 2 := by
      intro w
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : l i = 0
      · simp [hi]
      · rw [mir_mulVec, Pi.sub_apply, Pi.smul_apply, hu i hi]
        simp
    have huu : u ⬝ᵥ u = 2 * (r ^ 2 - r * m j) := by
      simp [u, sub_dotProduct, dotProduct_sub, ← hr2]
      ring
    have hL : ∀ w, m ⬝ᵥ (mir u *ᵥ w) = r * w j := by
      intro w
      have h1 : m ⬝ᵥ u = r ^ 2 - r * m j := by
        simp [u, dotProduct_sub, ← hr2]
      have h2 : u ⬝ᵥ w = m ⬝ᵥ w - r * w j := by
        simp [u, sub_dotProduct]
      rw [mir_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2]
      by_cases h3 : r ^ 2 - r * m j = 0
      · have h4 : u = 0 := by
          have : u ⬝ᵥ u = 0 := by rw [huu, h3, mul_zero]
          exact dotProduct_self_eq_zero.1 this
        have h5 : m ⬝ᵥ w - r * w j = 0 := by rw [← h2, h4]; simp
        rw [h3, mul_zero, sub_zero]
        linarith
      · rw [huu, mul_div_mul_left _ _ two_ne_zero, div_mul_cancel₀ _ h3]
        ring
    have hR := mir_mem u
    have hQR : Q * mir u ∈ orthogonalGroup n ℝ := mul_mem hQ hR
    refine ⟨Q * mir u, hQR,
      (Q * mir u) *ᵥ (-(k' / (2 * r)) • Pi.single j 1) + p, l, ?_,
      Or.inr ⟨j, r, hlj, hr, fun w => ?_⟩⟩
    · refine eigen_of_form hA hQR fun w => ?_
      rw [← mulVec_mulVec, form_of_eigen hQ hl, hS]
    · rw [← add_assoc, ← mulVec_add, ← mulVec_mulVec, hF, hS, hL]
      have h1 : ∑ i, l i * (w + -(k' / (2 * r)) • Pi.single j 1 : n → ℝ) i ^ 2
          = ∑ i, l i * w i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij; simp [hlj]
        · simp [hij]
      rw [h1]
      simp
      field_simp
      ring

/-- The names of the seventeen types of the surfaces of the second order. -/
inductive QuadricType
  | ellipsoid | point | emptyThree
  | oneSheet | cone | twoSheets
  | ellipticCylinder | line | emptyTwo | ellipticParaboloid
  | hyperbolicCylinder | twoPlanes | hyperbolicParaboloid
  | parallelPlanes | doublePlane | emptyOne | parabolicCylinder
  deriving DecidableEq, Fintype

/-- The normal equation of each type is `side = 0`: the left side of the
equation in the table minus its right side. The numbers `a`, `b` and `c` are
positive. -/
noncomputable def QuadricType.side (a b c x y z : ℝ) : QuadricType → ℝ
  | ellipsoid => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 + z ^ 2 / c ^ 2 - 1
  | point => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 + z ^ 2 / c ^ 2
  | emptyThree => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 + z ^ 2 / c ^ 2 + 1
  | oneSheet => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - z ^ 2 / c ^ 2 - 1
  | cone => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - z ^ 2 / c ^ 2
  | twoSheets => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - z ^ 2 / c ^ 2 + 1
  | ellipticCylinder => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1
  | line => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2
  | emptyTwo => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 + 1
  | ellipticParaboloid => x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 2 * z
  | hyperbolicCylinder => x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 - 1
  | twoPlanes => x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2
  | hyperbolicParaboloid => x ^ 2 / a ^ 2 - y ^ 2 / b ^ 2 - 2 * z
  | parallelPlanes => x ^ 2 / a ^ 2 - 1
  | doublePlane => x ^ 2 / a ^ 2
  | emptyOne => x ^ 2 / a ^ 2 + 1
  | parabolicCylinder => x ^ 2 / a ^ 2 - 2 * z

private lemma root_sq {t : ℝ} (ht : 0 < t) (x : ℝ) :
    x ^ 2 / √t ^ 2 = x ^ 2 / t := by rw [Real.sq_sqrt ht.le]

/-- Squares and a constant: the type, when the signs stand in order. -/
private lemma type_const {a b d c : ℝ} (ha : 0 < a)
    (h : (0 < b ∧ (0 < d ∨ d < 0 ∨ d = 0)) ∨ (b < 0 ∧ d = 0 ∧ c ≤ 0) ∨
      (b = 0 ∧ d = 0)) : ∃ T : QuadricType, ∃ α β γ k : ℝ, 0 < α ∧ 0 < β ∧
      0 < γ ∧ k ≠ 0 ∧ ∀ x y z,
        a * x ^ 2 + b * y ^ 2 + d * z ^ 2 + c = k * T.side α β γ x y z := by
  have pos : ∀ {s t : ℝ}, 0 < s * t → 0 < s / t := fun {s t} h => by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_pos h1 h2
    · exact div_pos_of_neg_of_neg h1 h2
  have root : ∀ {t : ℝ}, 0 < t → 0 < √t := Real.sqrt_pos.2
  rcases h with ⟨hb, hd | hd | rfl⟩ | ⟨hb, rfl, hc⟩ | ⟨rfl, rfl⟩
  · rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h1 : 0 < -c / a := pos (by nlinarith)
      have h2 : 0 < -c / b := pos (by nlinarith)
      have h3 : 0 < -c / d := pos (by nlinarith)
      refine ⟨.ellipsoid, _, _, _, -c, root h1, root h2, root h3,
        by linarith, fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2, root_sq h3]
      have h0 := hc.ne
      field_simp
      ring
    · have h1 : 0 < 1 / a := pos (by linarith)
      have h2 : 0 < 1 / b := pos (by linarith)
      have h3 : 0 < 1 / d := pos (by linarith)
      refine ⟨.point, _, _, _, 1, root h1, root h2, root h3, one_ne_zero,
        fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2, root_sq h3]
      field_simp
      ring
    · have h1 : 0 < c / a := pos (by positivity)
      have h2 : 0 < c / b := pos (by positivity)
      have h3 : 0 < c / d := pos (by positivity)
      refine ⟨.emptyThree, _, _, _, c, root h1, root h2, root h3, hc.ne',
        fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2, root_sq h3]
      field_simp
  · rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h1 : 0 < -c / a := pos (by nlinarith)
      have h2 : 0 < -c / b := pos (by nlinarith)
      have h3 : 0 < c / d := pos (by nlinarith)
      refine ⟨.oneSheet, _, _, _, -c, root h1, root h2, root h3,
        by linarith, fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2, root_sq h3]
      have h0 := hc.ne
      field_simp
      ring
    · have h1 : 0 < 1 / a := pos (by linarith)
      have h2 : 0 < 1 / b := pos (by linarith)
      have h3 : 0 < -1 / d := pos (by linarith)
      refine ⟨.cone, _, _, _, 1, root h1, root h2, root h3, one_ne_zero,
        fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2, root_sq h3]
      field_simp
      ring
    · have h1 : 0 < c / a := pos (by positivity)
      have h2 : 0 < c / b := pos (by positivity)
      have h3 : 0 < -c / d := pos (by nlinarith)
      refine ⟨.twoSheets, _, _, _, c, root h1, root h2, root h3, hc.ne',
        fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2, root_sq h3]
      field_simp
      ring
  · rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h1 : 0 < -c / a := pos (by nlinarith)
      have h2 : 0 < -c / b := pos (by nlinarith)
      refine ⟨.ellipticCylinder, _, _, 1, -c, root h1, root h2, one_pos,
        by linarith, fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2]
      have h0 := hc.ne
      field_simp
      ring
    · have h1 : 0 < 1 / a := pos (by linarith)
      have h2 : 0 < 1 / b := pos (by linarith)
      refine ⟨.line, _, _, 1, 1, root h1, root h2, one_pos, one_ne_zero,
        fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2]
      field_simp
      ring
    · have h1 : 0 < c / a := pos (by positivity)
      have h2 : 0 < c / b := pos (by positivity)
      refine ⟨.emptyTwo, _, _, 1, c, root h1, root h2, one_pos, hc.ne',
        fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2]
      field_simp
      ring
  · rcases hc.lt_or_eq with hc | rfl
    · have h1 : 0 < -c / a := pos (by nlinarith)
      have h2 : 0 < c / b := pos (by nlinarith)
      refine ⟨.hyperbolicCylinder, _, _, 1, -c, root h1, root h2, one_pos,
        by linarith, fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2]
      have h0 := hc.ne
      field_simp
      ring
    · have h1 : 0 < 1 / a := pos (by linarith)
      have h2 : 0 < -1 / b := pos (by linarith)
      refine ⟨.twoPlanes, _, _, 1, 1, root h1, root h2, one_pos,
        one_ne_zero, fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1, root_sq h2]
      field_simp
      ring
  · rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h1 : 0 < -c / a := pos (by nlinarith)
      refine ⟨.parallelPlanes, _, 1, 1, -c, root h1, one_pos, one_pos,
        by linarith, fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1]
      have h0 := hc.ne
      field_simp
      ring
    · exact ⟨.doublePlane, 1, 1, 1, a, one_pos, one_pos, one_pos, ha.ne',
        fun x y z => by rw [QuadricType.side]; ring⟩
    · have h1 : 0 < c / a := pos (by positivity)
      refine ⟨.emptyOne, _, 1, 1, c, root h1, one_pos, one_pos, hc.ne',
        fun x y z => ?_⟩
      rw [QuadricType.side, root_sq h1]
      field_simp
      ring

/-- Squares and one linear term: the type, when the signs stand in order. -/
private lemma type_linear {a b r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∃ T : QuadricType, ∃ α β γ k : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ k ≠ 0 ∧
      ∀ x y z, a * x ^ 2 + b * y ^ 2 - 2 * r * z =
        k * T.side α β γ x y z := by
  have root : ∀ {t : ℝ}, 0 < t → 0 < √t := Real.sqrt_pos.2
  have h1 : 0 < r / a := div_pos hr ha
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have h2 : 0 < r / -b := div_pos hr (neg_pos.2 hb)
    refine ⟨.hyperbolicParaboloid, _, _, 1, r, root h1, root h2, one_pos,
      hr.ne', fun x y z => ?_⟩
    rw [QuadricType.side, root_sq h1, root_sq h2]
    field_simp
    ring
  · refine ⟨.parabolicCylinder, _, 1, 1, r, root h1, one_pos, one_pos,
      hr.ne', fun x y z => ?_⟩
    rw [QuadricType.side, root_sq h1]
    field_simp
    ring
  · have h2 : 0 < r / b := div_pos hr hb
    refine ⟨.ellipticParaboloid, _, _, 1, r, root h1, root h2, one_pos,
      hr.ne', fun x y z => ?_⟩
    rw [QuadricType.side, root_sq h1, root_sq h2]
    field_simp

private lemma order_const : ∀ (s : Fin 3 → SignType) (t : SignType),
    s ≠ 0 → ∃ σ : Equiv.Perm (Fin 3), ∃ e : SignType, e ≠ 0 ∧
      e * s (σ 0) = 1 ∧
      ((e * s (σ 1) = 1 ∧ (e * s (σ 2) = 1 ∨ e * s (σ 2) = -1 ∨
          e * s (σ 2) = 0)) ∨
        (e * s (σ 1) = -1 ∧ e * s (σ 2) = 0 ∧ e * t ≠ 1) ∨
        (e * s (σ 1) = 0 ∧ e * s (σ 2) = 0)) := by
  decide

private lemma order_linear : ∀ (s : Fin 3 → SignType) (j : Fin 3),
    s ≠ 0 → s j = 0 → ∃ σ : Equiv.Perm (Fin 3), ∃ e : SignType, e ≠ 0 ∧
      σ 2 = j ∧ e * s (σ 0) = 1 := by
  decide

private lemma sign_scale {e : SignType} (he : e ≠ 0) :
    ∃ ε : ℝ, ε * ε = 1 ∧ ∀ x : ℝ,
      (e * SignType.sign x = 1 ↔ 0 < ε * x) ∧
      (e * SignType.sign x = -1 ↔ ε * x < 0) ∧
      (e * SignType.sign x = 0 ↔ ε * x = 0) := by
  have h : e = 1 ∨ e = -1 := by revert e; decide
  rcases h with rfl | rfl
  · refine ⟨1, one_mul 1, fun x => ?_⟩
    simp [sign_eq_one_iff, sign_eq_neg_one_iff]
  · refine ⟨-1, by norm_num, fun x => ?_⟩
    simp [neg_eq_iff_eq_neg, sign_eq_one_iff, sign_eq_neg_one_iff]

/-- The matrix that renames the axes. -/
private lemma rename (σ : Equiv.Perm (Fin 3)) :
    ∃ P ∈ orthogonalGroup (Fin 3) ℝ, ∀ w i, (P *ᵥ w) i = w (σ.symm i) := by
  refine ⟨(1 : Matrix (Fin 3) (Fin 3) ℝ).submatrix σ.symm id, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_submatrix, transpose_one]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  · intro w i
    simp [mulVec, dotProduct, Matrix.one_apply]

/-- A motion with a reflection can be replaced by a proper motion, because
every normal equation stays the same when `x` becomes `-x`. -/
private lemma proper {F : (Fin 3 → ℝ) → ℝ} {T : QuadricType} {α β γ c : ℝ}
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ orthogonalGroup (Fin 3) ℝ)
    {p : Fin 3 → ℝ}
    (h : ∀ x y z, F (Q *ᵥ ![x, y, z] + p) = c * T.side α β γ x y z) :
    ∃ Q ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ p : Fin 3 → ℝ,
      ∀ x y z, F (Q *ᵥ ![x, y, z] + p) = c * T.side α β γ x y z := by
  have hd : Q.det * Q.det = 1 := by
    have := congrArg Matrix.det ((mem_orthogonalGroup_iff _ ℝ).1 hQ)
    rwa [det_mul, det_transpose, det_one] at this
  rcases mul_self_eq_one_iff.1 hd with hd | hd
  · exact ⟨Q, mem_specialOrthogonalGroup_iff.2 ⟨hQ, hd⟩, p, h⟩
  · have hD : diagonal ![(-1 : ℝ), 1, 1] ∈ orthogonalGroup (Fin 3) ℝ := by
      rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    refine ⟨Q * diagonal ![-1, 1, 1],
      mem_specialOrthogonalGroup_iff.2 ⟨mul_mem hQ hD, ?_⟩, p,
      fun x y z => ?_⟩
    · rw [det_mul, hd, det_diagonal]
      simp [Fin.prod_univ_three]
    · have h1 : diagonal ![(-1 : ℝ), 1, 1] *ᵥ ![x, y, z] = ![-x, y, z] := by
        ext i
        rw [mulVec_diagonal]
        fin_cases i <;> simp
      rw [← mulVec_mulVec, h1, h]
      cases T <;> simp [QuadricType.side]

/-- Every equation has a type. -/
private lemma exists_type (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A.IsSymm) (h0 : A ≠ 0) (b : Fin 3 → ℝ) (k : ℝ) :
    ∃ T : QuadricType, ∃ α β γ c : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ c ≠ 0 ∧
      ∃ Q ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ p : Fin 3 → ℝ, ∀ x y z,
        quadric A b k (Q *ᵥ ![x, y, z] + p) = c * T.side α β γ x y z := by
  obtain ⟨Q, hQ, p, l, hl, hF⟩ := simplest_form A hA b k
  have hs : (fun i => SignType.sign (l i)) ≠ 0 := by
    intro hs
    have hl0 : ∀ i, l i = 0 := fun i => by simpa using congrFun hs i
    have h1 : A * Q = 0 := by
      ext j i
      have := congrFun (hl i) j
      simpa [hl0 i, mulVec, dotProduct, Matrix.mul_apply] using this
    refine h0 ?_
    rw [← Matrix.mul_one A, ← (mem_orthogonalGroup_iff _ ℝ).1 hQ,
      ← Matrix.mul_assoc, h1, Matrix.zero_mul]
  have hsum : ∀ (σ : Equiv.Perm (Fin 3)) (P : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ w i, (P *ᵥ w) i = w (σ.symm i)) → ∀ w : Fin 3 → ℝ,
      ∑ i, l i * (P *ᵥ w) i ^ 2 =
        l (σ 0) * w 0 ^ 2 + l (σ 1) * w 1 ^ 2 + l (σ 2) * w 2 ^ 2 := by
    intro σ P hP w
    rw [← Equiv.sum_comp σ, Fin.sum_univ_three]
    simp [hP]
  rcases hF with ⟨c, hF⟩ | ⟨j, r, hj, hr, hF⟩
  · obtain ⟨σ, e, he, h1, h2⟩ := order_const _ (SignType.sign c) hs
    obtain ⟨ε, hε, hx⟩ := sign_scale he
    obtain ⟨P, hPO, hP⟩ := rename σ
    have h3 : 0 < ε * l (σ 0) := (hx _).1.1 h1
    obtain ⟨T, α, β, γ, k₁, hα, hβ, hγ, hk, h4⟩ := type_const
      (b := ε * l (σ 1)) (d := ε * l (σ 2)) (c := ε * c) h3 (by
        rcases h2 with ⟨h5, h6 | h6 | h6⟩ | ⟨h5, h6, h7⟩ | ⟨h5, h6⟩
        · exact .inl ⟨(hx _).1.1 h5, .inl ((hx _).1.1 h6)⟩
        · exact .inl ⟨(hx _).1.1 h5, .inr (.inl ((hx _).2.1.1 h6))⟩
        · exact .inl ⟨(hx _).1.1 h5, .inr (.inr ((hx _).2.2.1 h6))⟩
        · exact .inr (.inl ⟨(hx _).2.1.1 h5, (hx _).2.2.1 h6,
            not_lt.1 fun h8 => h7 ((hx _).1.2 h8)⟩)
        · exact .inr (.inr ⟨(hx _).2.2.1 h5, (hx _).2.2.1 h6⟩))
    have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
    refine ⟨T, α, β, γ, ε * k₁, hα, hβ, hγ, mul_ne_zero hε0 hk,
      proper (mul_mem hQ hPO) (p := p) fun x y z => ?_⟩
    rw [← mulVec_mulVec, hF, hsum σ P hP, mul_assoc ε, ← h4]
    simp only [cons_val_zero, cons_val_one, cons_val]
    linear_combination
      -(l (σ 0) * x ^ 2 + l (σ 1) * y ^ 2 + l (σ 2) * z ^ 2 + c) * hε
  · obtain ⟨σ, e, he, h1, h2⟩ := order_linear _ j hs (by simp [hj])
    obtain ⟨ε, hε, hx⟩ := sign_scale he
    obtain ⟨P, hPO, hP⟩ := rename σ
    have h3 : 0 < ε * l (σ 0) := (hx _).1.1 h2
    obtain ⟨T, α, β, γ, k₁, hα, hβ, hγ, hk, h4⟩ :=
      type_linear (b := ε * l (σ 1)) h3 hr
    have hε0 : ε ≠ 0 := by rintro rfl; simp at hε
    have hD : diagonal ![1, 1, -ε] ∈ orthogonalGroup (Fin 3) ℝ := by
      rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hε]
    refine ⟨T, α, β, γ, ε * k₁, hα, hβ, hγ, mul_ne_zero hε0 hk,
      proper (mul_mem hQ (mul_mem hPO hD)) (p := p) fun x y z => ?_⟩
    have h5 : diagonal ![1, 1, -ε] *ᵥ ![x, y, z] = ![x, y, -ε * z] := by
      ext i
      rw [mulVec_diagonal]
      fin_cases i <;> simp
    have h6 : σ.symm j = 2 := by rw [← h1]; simp
    rw [← mulVec_mulVec, ← mulVec_mulVec, h5, hF, hsum σ P hP, hP, h6,
      mul_assoc ε, ← h4, h1, hj]
    simp only [cons_val_zero, cons_val_one, cons_val]
    linear_combination
      -(l (σ 0) * x ^ 2 + l (σ 1) * y ^ 2) * hε

/-- The signs of the three squares. -/
private def sqs : QuadricType → Fin 3 → SignType
  | .ellipsoid | .point | .emptyThree => ![1, 1, 1]
  | .oneSheet | .cone | .twoSheets => ![1, 1, -1]
  | .ellipticCylinder | .line | .emptyTwo | .ellipticParaboloid => ![1, 1, 0]
  | .hyperbolicCylinder | .twoPlanes | .hyperbolicParaboloid => ![1, -1, 0]
  | .parallelPlanes | .doublePlane | .emptyOne
  | .parabolicCylinder => ![1, 0, 0]

/-- The sign of the constant. -/
private def cst : QuadricType → SignType
  | .ellipsoid | .oneSheet | .ellipticCylinder | .hyperbolicCylinder
  | .parallelPlanes => -1
  | .emptyThree | .twoSheets | .emptyTwo | .emptyOne => 1
  | _ => 0

/-- Is there a linear term? -/
private def lin : QuadricType → Bool
  | .ellipticParaboloid | .hyperbolicParaboloid | .parabolicCylinder => true
  | _ => false

/-- The signs of the squares of the homogeneous form in four variables. -/
private def sqh (T : QuadricType) : Fin 3 ⊕ Unit → SignType :=
  if lin T then Sum.elim ![sqs T 0, sqs T 1, -1] (fun _ => 1)
  else Sum.elim (sqs T) (fun _ => cst T)

/-- The numbers of the positive and of the negative squares, of the part of
the second degree and of the homogeneous form, tell the types apart. -/
private lemma types_apart : ∀ (T T' : QuadricType) (e : SignType), e ≠ 0 →
    (Finset.univ.filter fun i => sqs T i = 1).card =
      (Finset.univ.filter fun i => e * sqs T' i = 1).card →
    (Finset.univ.filter fun i => sqs T i = -1).card =
      (Finset.univ.filter fun i => e * sqs T' i = -1).card →
    (Finset.univ.filter fun i => sqh T i = 1).card =
      (Finset.univ.filter fun i => e * sqh T' i = 1).card →
    (Finset.univ.filter fun i => sqh T i = -1).card =
      (Finset.univ.filter fun i => e * sqh T' i = -1).card → T = T' := by
  decide

/-- The matrix of the homogeneous form `x·Ax + 2w (b·x) + k w²`. -/
private def hom (A : Matrix n n ℝ) (b : n → ℝ) (k : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  fromBlocks A (replicateCol Unit b) (replicateRow Unit b) (of fun _ _ => k)

omit [DecidableEq n] in
private lemma hom_form (A : Matrix n n ℝ) (b : n → ℝ) (k : ℝ) (x : n → ℝ)
    (w : ℝ) : Sum.elim x (fun _ => w) ⬝ᵥ
      (hom A b k *ᵥ Sum.elim x (fun _ => w)) =
        x ⬝ᵥ (A *ᵥ x) + 2 * w * (b ⬝ᵥ x) + k * w ^ 2 := by
  have h1 : replicateCol Unit b *ᵥ (fun _ => w) = w • b := by
    ext i
    simp [mulVec, dotProduct, mul_comm]
  have h2 : replicateRow Unit b *ᵥ x = fun _ => b ⬝ᵥ x := by
    ext i
    simp [mulVec, dotProduct]
  have h3 : (of fun _ _ => k : Matrix Unit Unit ℝ) *ᵥ (fun _ => w) =
      fun _ => k * w := by
    ext i
    simp [mulVec, dotProduct]
  rw [hom, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, h1, h2,
    h3, sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_smul,
    dotProduct_comm x b]
  simp [dotProduct]
  ring

omit [DecidableEq n] in
/-- The equation in new coordinates `P x + p`. -/
private lemma quadric_change (A : Matrix n n ℝ) (hA : A.IsSymm) (b : n → ℝ)
    (k : ℝ) (P : Matrix n n ℝ) (p x : n → ℝ) :
    quadric A b k (P *ᵥ x + p) =
      quadric (Pᵀ * A * P) (Pᵀ *ᵥ (A *ᵥ p + b)) (quadric A b k p) x := by
  have h1 : ∀ u : n → ℝ, u ⬝ᵥ (P *ᵥ x) = (Pᵀ *ᵥ u) ⬝ᵥ x := fun u => by
    rw [dotProduct_mulVec, mulVec_transpose]
  have h2 : (P *ᵥ x) ⬝ᵥ (A *ᵥ p) = (A *ᵥ p) ⬝ᵥ (P *ᵥ x) :=
    dotProduct_comm _ _
  have h3 : p ⬝ᵥ (A *ᵥ (P *ᵥ x)) = (A *ᵥ p) ⬝ᵥ (P *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  simp only [quadric, mulVec_add, add_dotProduct, dotProduct_add, h2, h3,
    form_change, h1]
  ring

/-- Two equations with the same left side have the same coefficients. -/
private lemma quadric_inj {A A' : Matrix n n ℝ} (hA : A.IsSymm)
    (hA' : A'.IsSymm) {b b' : n → ℝ} {k k' : ℝ}
    (h : ∀ x, quadric A b k x = quadric A' b' k' x) :
    A = A' ∧ b = b' ∧ k = k' := by
  have h0 : k = k' := by simpa [quadric] using h 0
  have h1 : ∀ x, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A' *ᵥ x) ∧ b ⬝ᵥ x = b' ⬝ᵥ x := by
    intro x
    have h2 := h x
    have h3 := h (-x)
    simp only [quadric, mulVec_neg, neg_dotProduct, dotProduct_neg,
      neg_neg] at *
    constructor <;> linarith
  refine ⟨form_matrix.2 A A' hA hA' fun x => (h1 x).1, ?_, h0⟩
  ext i
  simpa using (h1 (Pi.single i 1)).2

/-- The motion of homogeneous coordinates that belongs to `P x + p`. -/
private def lift (P : Matrix n n ℝ) (p : n → ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  fromBlocks P (replicateCol Unit p) 0 1

private lemma lift_det (P : Matrix n n ℝ) (p : n → ℝ) :
    (lift P p).det = P.det := by
  rw [lift, det_fromBlocks_zero₂₁, det_one, mul_one]

omit [Fintype n] [DecidableEq n] in
private lemma elim_eta (v : n ⊕ Unit → ℝ) :
    v = Sum.elim (v ∘ Sum.inl) (fun _ => v (Sum.inr ())) := by
  ext i
  rcases i with i | ⟨⟩ <;> rfl

omit [DecidableEq n] in
private lemma hom_change (A : Matrix n n ℝ) (hA : A.IsSymm) (b : n → ℝ)
    (k : ℝ) (P : Matrix n n ℝ) (p : n → ℝ) (v : n ⊕ Unit → ℝ) :
    (lift P p *ᵥ v) ⬝ᵥ (hom A b k *ᵥ (lift P p *ᵥ v)) =
      v ⬝ᵥ (hom (Pᵀ * A * P) (Pᵀ *ᵥ (A *ᵥ p + b)) (quadric A b k p) *ᵥ
        v) := by
  rw [elim_eta v]
  set x := v ∘ Sum.inl
  set w := v (Sum.inr ())
  have h0 : lift P p *ᵥ Sum.elim x (fun _ => w) =
      Sum.elim (P *ᵥ x + w • p) (fun _ => w) := by
    rw [lift, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      zero_mulVec, one_mulVec, zero_add]
    congr 2
    ext i
    simp [mulVec, dotProduct, mul_comm]
  have h1 : ∀ u : n → ℝ, u ⬝ᵥ (P *ᵥ x) = (Pᵀ *ᵥ u) ⬝ᵥ x := fun u => by
    rw [dotProduct_mulVec, mulVec_transpose]
  have h2 : (P *ᵥ x) ⬝ᵥ (A *ᵥ p) = (A *ᵥ p) ⬝ᵥ (P *ᵥ x) :=
    dotProduct_comm _ _
  have h3 : p ⬝ᵥ (A *ᵥ (P *ᵥ x)) = (A *ᵥ p) ⬝ᵥ (P *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
  rw [h0, hom_form, hom_form]
  simp only [quadric, mulVec_add, mulVec_smul, add_dotProduct,
    dotProduct_add, smul_dotProduct, dotProduct_smul, h2, h3, form_change,
    h1, smul_eq_mul]
  ring

/-- The coefficients of the three squares of a type. -/
private noncomputable def dg (T : QuadricType) (a b c : ℝ) : Fin 3 → ℝ :=
  ![sqs T 0 / a ^ 2, sqs T 1 / b ^ 2, sqs T 2 / c ^ 2]

/-- The coefficients of its linear part. -/
private def ln (T : QuadricType) : Fin 3 → ℝ :=
  if lin T then ![0, 0, -1] else 0

private lemma side_eq (T : QuadricType) (a b c : ℝ) (x : Fin 3 → ℝ) :
    T.side a b c (x 0) (x 1) (x 2) =
      quadric (diagonal (dg T a b c)) (ln T) (cst T : ℝ) x := by
  cases T <;> simp [QuadricType.side, quadric, dg, ln, sqs, cst, lin,
    dotProduct, Fin.sum_univ_three, mulVec_diagonal] <;> ring

private lemma sign_over (s : SignType) {a : ℝ} (ha : 0 < a) :
    SignType.sign ((s : ℝ) / a ^ 2) = s := by
  have h : 0 < (a ^ 2)⁻¹ := by positivity
  cases s
  · simp
  · exact sign_eq_neg_one_iff.2 (by simpa [neg_div] using h)
  · simpa [sign_eq_one_iff] using h

private lemma diag_hom (T : QuadricType) {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) :
    ∃ E : Matrix (Fin 3 ⊕ Unit) (Fin 3 ⊕ Unit) ℝ, E.det ≠ 0 ∧
      ∃ d : Fin 3 ⊕ Unit → ℝ, (∀ i, SignType.sign (d i) = sqh T i) ∧
        ∀ v, (E *ᵥ v) ⬝ᵥ (hom (diagonal (dg T a b c)) (ln T) (cst T) *ᵥ
          (E *ᵥ v)) = ∑ i, d i * v i ^ 2 := by
  by_cases hT : lin T = true
  · refine ⟨fromBlocks 1 (replicateCol Unit ![0, 0, 1])
      (replicateRow Unit ![0, 0, 1]) (of fun _ _ => -1), ?_,
      Sum.elim ![dg T a b c 0, dg T a b c 1, -2] (fun _ => 2), ?_, ?_⟩
    · rw [det_fromBlocks_one₁₁]
      simp [Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    · rintro (i | i)
      · fin_cases i <;> simp [sqh, hT, dg, sign_over, ha, hb]
      · simp [sqh, hT]
    · intro v
      have h0 : sqs T 2 = 0 ∧ cst T = 0 := by
        revert hT; revert T; decide
      rw [elim_eta v]
      set x := v ∘ Sum.inl
      set w := v (Sum.inr ())
      have h1 : fromBlocks 1 (replicateCol Unit ![(0 : ℝ), 0, 1])
          (replicateRow Unit ![0, 0, 1]) (of fun _ _ => -1) *ᵥ
          Sum.elim x (fun _ => w) =
          Sum.elim ![x 0, x 1, x 2 + w] (fun _ => x 2 - w) := by
        ext i
        rcases i with i | i
        · fin_cases i <;> simp [mulVec, dotProduct, Matrix.one_apply]
        · simp [mulVec, dotProduct, Fin.sum_univ_three]
          ring
      rw [h1, hom_form]
      simp [ln, hT, h0, dg, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
      ring
  · refine ⟨1, by simp, Sum.elim (dg T a b c) (fun _ => cst T), ?_, ?_⟩
    · rintro (i | i)
      · fin_cases i <;> simp [sqh, hT, dg, sign_over, ha, hb, hc]
      · simpa [sqh, hT] using sign_over (cst T) one_pos
    · intro v
      rw [one_mulVec, elim_eta v, hom_form]
      simp [ln, hT, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
      ring

private lemma count_pos {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    {i | 0 < d i}.ncard =
      (Finset.univ.filter fun i => SignType.sign (d i) = 1).card := by
  rw [← Set.ncard_coe_finset]
  congr
  ext i
  simp [sign_eq_one_iff]

private lemma count_neg {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    {i | d i < 0}.ncard =
      (Finset.univ.filter fun i => SignType.sign (d i) = -1).card := by
  rw [← Set.ncard_coe_finset]
  congr
  ext i
  simp [sign_eq_neg_one_iff]

/-- **The seventeen types are different.** No affine change of the
coordinates, not even a skew one, and no factor `k` turn the normal equation
of one type into that of another. -/
theorem quadric_types_differ {T T' : QuadricType} {a b c a' b' c' k : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ha' : 0 < a') (hb' : 0 < b')
    (hc' : 0 < c') (hk : k ≠ 0) {P : Matrix (Fin 3) (Fin 3) ℝ}
    (hP : P.det ≠ 0) {p : Fin 3 → ℝ}
    (h : ∀ x y z u v w, ![u, v, w] = P *ᵥ ![x, y, z] + p →
      T.side a b c u v w = k * T'.side a' b' c' x y z) : T = T' := by
  set A := diagonal (dg T a b c)
  set A' := diagonal (dg T' a' b' c')
  have hA : A.IsSymm := isSymm_diagonal _
  have hA' : A'.IsSymm := isSymm_diagonal _
  have h1 : ∀ x, quadric A (ln T) (cst T : ℝ) (P *ᵥ x + p) =
      quadric (k • A') (k • ln T') (k * (cst T' : ℝ)) x := by
    intro x
    have h2 := h (x 0) (x 1) (x 2) ((P *ᵥ x + p) 0) ((P *ᵥ x + p) 1)
      ((P *ᵥ x + p) 2) (by
        have h3 : ![x 0, x 1, x 2] = x := by
          ext i; fin_cases i <;> rfl
        rw [h3]
        ext i; fin_cases i <;> rfl)
    rw [side_eq, side_eq] at h2
    rw [h2]
    simp only [quadric, smul_mulVec, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨h4, h5, h6⟩ := quadric_inj
    (by simp [IsSymm, hA.eq, Matrix.mul_assoc]) (hA'.smul k)
    fun x => (quadric_change A hA _ _ P p x).symm.trans (h1 x)
  have h7 := (inertia_matrix A hA).2 1 P (dg T a b c)
    (fun i => k * dg T' a' b' c' i) (by simp) hP
    (fun w => by
      rw [one_mulVec]
      simp only [A, mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun w => by
      rw [form_change, h4]
      simp only [A', smul_mulVec, mulVec_diagonal, dotProduct, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring)
  obtain ⟨E, hE, d, hd, hEd⟩ := diag_hom T ha hb hc
  obtain ⟨E', hE', d', hd', hEd'⟩ := diag_hom T' ha' hb' hc'
  have hH : (hom A (ln T) (cst T : ℝ)).IsSymm := by
    simp [hom, IsSymm, fromBlocks_transpose, hA.eq]
  have h8 := (inertia_matrix _ hH).2 E (lift P p * E') d
    (fun i => k * d' i) hE
    (by rw [det_mul, lift_det]; exact mul_ne_zero hP hE') hEd
    (fun w => by
      have h9 : hom (k • A') (k • ln T') (k * (cst T' : ℝ)) =
          k • hom A' (ln T') (cst T' : ℝ) := by
        ext i j
        rcases i with i | i <;> rcases j with j | j <;> simp [hom]
      rw [← mulVec_mulVec, hom_change A hA, h4, h5, h6, h9, smul_mulVec,
        dotProduct_smul, hEd', smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
  have hdg : ∀ (T : QuadricType) {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      ∀ i, SignType.sign (dg T a b c i) = sqs T i := by
    intro T a b c ha hb hc i
    fin_cases i <;> simp [dg, sign_over, ha, hb, hc]
  simp only [count_pos, count_neg, sign_mul, hdg T ha hb hc,
    hdg T' ha' hb' hc', hd, hd'] at h7 h8
  exact types_apart T T' (SignType.sign k) (sign_ne_zero.2 hk) h7.1 h7.2
    h8.1 h8.2

/-- **Every surface of the second order has exactly one of seventeen types.**
After a motion (a rotation `Q` and a translation `p`) the left side of its
equation is a number `c ≠ 0` times the left side of the normal equation of
one type, and of one type only. -/
theorem quadric_classification (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A.IsSymm) (h0 : A ≠ 0) (b : Fin 3 → ℝ) (k : ℝ) :
    ∃! T : QuadricType, ∃ α β γ c : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ c ≠ 0 ∧
      ∃ Q ∈ specialOrthogonalGroup (Fin 3) ℝ, ∃ p : Fin 3 → ℝ, ∀ x y z,
        quadric A b k (Q *ᵥ ![x, y, z] + p) = c * T.side α β γ x y z := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · exact exists_type A hA h0 b k
  · rintro T T' ⟨α, β, γ, c, hα, hβ, hγ, hc, Q, hQ, p, h⟩
      ⟨α', β', γ', c', hα', hβ', hγ', hc', Q', hQ', p', h'⟩
    have hQ1 := (mem_specialOrthogonalGroup_iff.1 hQ).1
    have hQ2 := (mem_specialOrthogonalGroup_iff.1 hQ').1
    have hq : Q * Qᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).1 hQ1
    refine quadric_types_differ (P := Qᵀ * Q') (p := Qᵀ *ᵥ (p' - p)) hα hβ
      hγ hα' hβ' hγ' (div_ne_zero hc' hc) ?_ fun x y z u v w huv => ?_
    · rw [det_mul, det_transpose, (mem_specialOrthogonalGroup_iff.1 hQ).2,
        (mem_specialOrthogonalGroup_iff.1 hQ').2]
      norm_num
    · have h1 : Q *ᵥ ![u, v, w] + p = Q' *ᵥ ![x, y, z] + p' := by
        rw [huv, mulVec_add, mulVec_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc, hq, Matrix.one_mul, one_mulVec]
        abel
      have h2 := h u v w
      rw [h1, h'] at h2
      field_simp
      linarith

/-- What the plain types are: three equations have no solution, and the
others describe a point, a line, two planes that meet, two parallel planes
and one plane. -/
theorem plain_types {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y z : ℝ) :
    QuadricType.emptyThree.side a b c x y z ≠ 0 ∧
    QuadricType.emptyTwo.side a b c x y z ≠ 0 ∧
    QuadricType.emptyOne.side a b c x y z ≠ 0 ∧
    (QuadricType.point.side a b c x y z = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0) ∧
    (QuadricType.line.side a b c x y z = 0 ↔ x = 0 ∧ y = 0) ∧
    (QuadricType.twoPlanes.side a b c x y z = 0 ↔
      y = b / a * x ∨ y = -(b / a * x)) ∧
    (QuadricType.parallelPlanes.side a b c x y z = 0 ↔ x = a ∨ x = -a) ∧
    (QuadricType.doublePlane.side a b c x y z = 0 ↔ x = 0) := by
  simp only [QuadricType.side]
  have hx : 0 ≤ x ^ 2 / a ^ 2 := by positivity
  have hy : 0 ≤ y ^ 2 / b ^ 2 := by positivity
  have hz : 0 ≤ z ^ 2 / c ^ 2 := by positivity
  have x0 : x ^ 2 / a ^ 2 = 0 ↔ x = 0 := by simp [ha.ne']
  have y0 : y ^ 2 / b ^ 2 = 0 ↔ y = 0 := by simp [hb.ne']
  have z0 : z ^ 2 / c ^ 2 = 0 ↔ z = 0 := by simp [hc.ne']
  refine ⟨by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_, x0⟩
  · rw [← x0, ← y0, ← z0]
    constructor
    · intro h; exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩; linarith
  · rw [← x0, ← y0]
    constructor
    · intro h; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; linarith
  · rw [← sq_eq_sq_iff_eq_or_eq_neg, sub_eq_zero]
    constructor
    · intro h; field_simp at h ⊢; linarith
    · intro h; rw [h]; field_simp
  · rw [← sq_eq_sq_iff_eq_or_eq_neg, sub_eq_zero,
      div_eq_one_iff_eq (by positivity)]

/-- The worked example: the surface `xy + yz + zx = k`. With `x = s + t`,
`y = s - t` the form is `(s + z)² - t² - z²`. Along the unit vectors
`(1, 1, 1) / √3`, `(1, -1, 0) / √2`, `(1, 1, -2) / √6` it is
`ξ² - (η² + ζ²) / 2`, and lengths are kept. So `q - k` is, up to a factor,
the normal equation of a hyperboloid of two sheets for `k > 0`, of a cone for
`k = 0`, of a hyperboloid of one sheet for `k < 0`. The three coordinate axes
lie on the cone, and the line of the points `(1, -1, t)` on the surface for
`k = -1`. -/
theorem quadric_example :
    let q := fun x y z : ℝ => x * y + y * z + z * x
    (∀ s t z : ℝ, q (s + t) (s - t) z = (s + z) ^ 2 - t ^ 2 - z ^ 2) ∧
    (∀ ξ η ζ : ℝ, let x := ξ / √3 + η / √2 + ζ / √6
      let y := ξ / √3 - η / √2 + ζ / √6
      let z := ξ / √3 - 2 * ζ / √6
      q x y z = ξ ^ 2 - (η ^ 2 + ζ ^ 2) / 2 ∧
      x ^ 2 + y ^ 2 + z ^ 2 = ξ ^ 2 + η ^ 2 + ζ ^ 2 ∧
      (∀ k : ℝ, 0 < k → q x y z - k = -k *
        QuadricType.twoSheets.side (√(2 * k)) (√(2 * k)) (√k) η ζ ξ) ∧
      q x y z = -1 * QuadricType.cone.side (√2) (√2) 1 η ζ ξ ∧
      ∀ k : ℝ, k < 0 → q x y z - k = k *
        QuadricType.oneSheet.side (√(2 * -k)) (√(2 * -k)) (√(-k)) η ζ ξ) ∧
    ∀ t : ℝ, q t 0 0 = 0 ∧ q 0 t 0 = 0 ∧ q 0 0 t = 0 ∧ q 1 (-1) t = -1 := by
  intro q
  refine ⟨fun s t z => by simp only [q]; ring, fun ξ η ζ => ?_, fun t => by
    simp only [q]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring⟩
  have h2 : (√2 : ℝ)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
  have h3 : (√3 : ℝ)⁻¹ ^ 2 = 1 / 3 := by
    rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
  have h6 : (√6 : ℝ)⁻¹ ^ 2 = 1 / 6 := by
    rw [inv_pow, sq_sqrt (by norm_num)]; norm_num
  intro x y z
  have hq : q x y z = ξ ^ 2 - (η ^ 2 + ζ ^ 2) / 2 := by
    simp only [q, x, y, z, div_eq_mul_inv]
    linear_combination 3 * ξ ^ 2 * h3 - η ^ 2 * h2 - 3 * ζ ^ 2 * h6
  refine ⟨hq, ?_, fun k hk => ?_, ?_, fun k hk => ?_⟩
  · simp only [x, y, z, div_eq_mul_inv]
    linear_combination 3 * ξ ^ 2 * h3 + 2 * η ^ 2 * h2 + 6 * ζ ^ 2 * h6
  · rw [hq, QuadricType.side, sq_sqrt (by positivity), sq_sqrt hk.le]
    field_simp
    ring
  · rw [hq, QuadricType.side, sq_sqrt (by norm_num)]
    ring
  · have h0 : 0 < -k := neg_pos.2 hk
    rw [hq, QuadricType.side, sq_sqrt (by positivity), sq_sqrt h0.le]
    have h1 := hk.ne
    field_simp
    ring

omit [DecidableEq n] in
/-- **When a straight line lies on a surface of the second order**, in every
dimension: its points `x + t v` satisfy the equation for every `t` exactly
when `x` does, `v` is tangent, and the form vanishes on `v`. -/
theorem line_on_quadric {A : Matrix n n ℝ} (hA : A.IsSymm) (b : n → ℝ)
    (k : ℝ) (x v : n → ℝ) :
    (∀ t : ℝ, quadric A b k (x + t • v) = 0) ↔
      quadric A b k x = 0 ∧ (A *ᵥ x + b) ⬝ᵥ v = 0 ∧ v ⬝ᵥ (A *ᵥ v) = 0 := by
  have h : ∀ t : ℝ, quadric A b k (x + t • v) = quadric A b k x +
      2 * t * ((A *ᵥ x + b) ⬝ᵥ v) + t ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
    intro t
    have h1 : x ⬝ᵥ (A *ᵥ v) = (A *ᵥ x) ⬝ᵥ v := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
    simp only [quadric, mulVec_add, mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h1,
      dotProduct_comm v (A *ᵥ x)]
    ring
  constructor
  · intro h0
    have h1 := (h 0).symm.trans (h0 0)
    have h2 := (h 1).symm.trans (h0 1)
    have h3 := (h (-1)).symm.trans (h0 (-1))
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩ t
    rw [h, h1, h2, h3]
    ring

/-- **The straight lines of the saddle.** A line through a point of
`z = x² - y²` lies on the surface exactly when it has one of two directions;
through `(2, 1, 3)` these are the lines below. -/
theorem saddle_lines :
    (∀ x y u v w : ℝ,
      (∀ t : ℝ, x ^ 2 - y ^ 2 + t * w = (x + t * u) ^ 2 - (y + t * v) ^ 2) ↔
      (v = u ∧ w = 2 * (x - y) * u) ∨ (v = -u ∧ w = 2 * (x + y) * u)) ∧
    ∀ t : ℝ, 3 + 2 * t = (2 + t) ^ 2 - (1 + t) ^ 2 ∧
      3 + 6 * t = (2 + t) ^ 2 - (1 - t) ^ 2 := by
  refine ⟨fun x y u v w => ⟨fun h => ?_, ?_⟩, fun t => ⟨by ring, by ring⟩⟩
  · have h1 := h 1
    have h2 := h (-1)
    have h3 : v ^ 2 = u ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
    · left; subst h4; exact ⟨rfl, by linarith⟩
    · right; subst h4; exact ⟨rfl, by linarith⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) t <;> ring

/-- The matrix of order four of the whole equation
`⟨x, A x⟩ + 2 ⟨b, x⟩ + k = 0`. -/
def whole (A : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ) (k : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  !![A 0 0, A 0 1, A 0 2, b 0; A 1 0, A 1 1, A 1 2, b 1;
    A 2 0, A 2 1, A 2 2, b 2; b 0, b 1, b 2, k]

private lemma adj_tangent {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    (U V : Fin 3 → ℝ) :
    ((A *ᵥ U) ⬝ᵥ U) * ((A *ᵥ V) ⬝ᵥ V) - ((A *ᵥ V) ⬝ᵥ U) ^ 2 =
      (U ⨯₃ V) ⬝ᵥ (A.adjugate *ᵥ (U ⨯₃ V)) := by
  have a1 := hA.apply 0 1
  have a2 := hA.apply 0 2
  have a3 := hA.apply 1 2
  simp only [adjugate_fin_three, mulVec, dotProduct, Fin.sum_univ_three,
    cross_apply, a1, a2, a3]
  simp
  ring

private lemma adj_gradient {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    {b x : Fin 3 → ℝ} {k : ℝ} (hx : quadric A b k x = 0) :
    (A *ᵥ x + b) ⬝ᵥ (A.adjugate *ᵥ (A *ᵥ x + b)) = -(whole A b k).det := by
  have a1 := hA.apply 0 1
  have a2 := hA.apply 0 2
  have a3 := hA.apply 1 2
  have h6 : (whole A b k).det = k * A.det - b ⬝ᵥ (A.adjugate *ᵥ b) := by
    simp [whole, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
      adjugate_fin_three, mulVec, dotProduct, a1, a2, a3]
    ring
  have h8 : (A *ᵥ x + b) ⬝ᵥ (A.adjugate *ᵥ (A *ᵥ x + b)) =
      A.det * (x ⬝ᵥ (A *ᵥ x) + 2 * (b ⬝ᵥ x)) +
        b ⬝ᵥ (A.adjugate *ᵥ b) := by
    simp only [adjugate_fin_three, det_fin_three, mulVec, dotProduct,
      Fin.sum_univ_three, Pi.add_apply, a1, a2, a3]
    simp
    ring
  rw [h6, h8]
  simp only [quadric] at hx
  linear_combination A.det * hx

/-- The straight lines through the point `P` that lie on the surface `S`. -/
def linesThrough (S : Set (Fin 3 → ℝ)) (P : Fin 3 → ℝ) :
    Set (AffineSubspace ℝ (Fin 3 → ℝ)) :=
  {L | P ∈ L ∧ Module.finrank ℝ L.direction = 1 ∧ ∀ X ∈ L, X ∈ S}

/-- If the directions of the lines through `P` on `S` are the multiples of
the vectors in `D`, these vectors give all the lines. -/
private lemma lines_of_directions {S : Set (Fin 3 → ℝ)} {P : Fin 3 → ℝ}
    {D : Set (Fin 3 → ℝ)} (h0 : ∀ e ∈ D, e ≠ 0)
    (h : ∀ d : Fin 3 → ℝ, d ≠ 0 →
      ((∀ t : ℝ, P + t • d ∈ S) ↔ ∃ e ∈ D, ∃ k : ℝ, d = k • e)) :
    linesThrough S P = (fun e => AffineSubspace.mk' P (ℝ ∙ e)) '' D := by
  ext L
  constructor
  · rintro ⟨hP, hd, hS⟩
    obtain ⟨⟨d, hdL⟩, hd0, hd1⟩ := finrank_eq_one_iff'.1 hd
    have hd0' : d ≠ 0 := fun h0 => hd0 (Subtype.ext h0)
    have hspan : L.direction = ℝ ∙ d := by
      apply le_antisymm
      · intro w hw
        obtain ⟨c, hc⟩ := hd1 ⟨w, hw⟩
        exact Submodule.mem_span_singleton.2 ⟨c, congrArg Subtype.val hc⟩
      · rw [Submodule.span_singleton_le_iff_mem]; exact hdL
    have hL : L = AffineSubspace.mk' P (ℝ ∙ d) := by
      rw [← hspan, AffineSubspace.mk'_eq hP]
    obtain ⟨e, he, k, hk⟩ := (h d hd0').1 fun t => by
      refine hS _ ?_
      rw [hL, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
      exact ⟨t, by simp⟩
    have hk0 : k ≠ 0 := by rintro rfl; exact hd0' (by simpa using hk)
    refine ⟨e, he, ?_⟩
    rw [hL, hk]
    simp only
    rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 hk0)]
  · rintro ⟨e, he, rfl⟩
    refine ⟨AffineSubspace.self_mem_mk' _ _, ?_, fun X hX => ?_⟩
    · rw [AffineSubspace.direction_mk', finrank_span_singleton (h0 e he)]
    · rw [AffineSubspace.mem_mk', Submodule.mem_span_singleton] at hX
      obtain ⟨t, ht⟩ := hX
      have : X = P + t • e := by rw [ht, vsub_eq_sub, add_sub_cancel]
      rw [this]
      exact (h e (h0 e he)).2 ⟨e, he, 1, (one_smul _ _).symm⟩ t

/-- Two directions that are not proportional give two lines. -/
private lemma lines_ne {P d₁ d₂ : Fin 3 → ℝ} (h12 : ∀ k : ℝ, d₂ ≠ k • d₁) :
    AffineSubspace.mk' P (ℝ ∙ d₁) ≠ AffineSubspace.mk' P (ℝ ∙ d₂) := by
  intro h0
  have h3 := congrArg AffineSubspace.direction h0
  rw [AffineSubspace.direction_mk', AffineSubspace.direction_mk'] at h3
  have h4 : d₂ ∈ (ℝ ∙ d₁ : Submodule ℝ (Fin 3 → ℝ)) := by
    rw [h3]; exact Submodule.mem_span_singleton_self d₂
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 h4
  exact h12 k hk.symm

/-- Axes in the plane orthogonal to `m` in which the form of `A` has no mixed
term. -/
private lemma tangent_axes {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    {m : Fin 3 → ℝ} (hm : m ≠ 0) : ∃ (U V : Fin 3 → ℝ) (ρ : ℝ), 0 < ρ ∧
      U ⨯₃ V = ρ • m ∧ m ⬝ᵥ U = 0 ∧ m ⬝ᵥ V = 0 ∧ U ⬝ᵥ (A *ᵥ V) = 0 ∧
      ∀ d, m ⬝ᵥ d = 0 → ∃ s t : ℝ, d = s • U + t • V := by
  -- a first vector in the plane
  obtain ⟨X, hX0, hX⟩ : ∃ X : Fin 3 → ℝ, X ≠ 0 ∧ m ⬝ᵥ X = 0 := by
    by_cases h : m 0 = 0 ∧ m 1 = 0
    · refine ⟨![1, 0, 0], fun h1 => one_ne_zero (congrFun h1 0), ?_⟩
      simp [dotProduct, Fin.sum_univ_three, h.1]
    · refine ⟨![m 1, -m 0, 0], fun h1 => h ⟨?_, ?_⟩, ?_⟩
      · simpa using congrFun h1 1
      · simpa using congrFun h1 0
      · simp [dotProduct, Fin.sum_univ_three]; ring
  have hXX : 0 < X ⬝ᵥ X := by
    have := dotProduct_self_star_pos_iff.2 hX0
    simpa using this
  set Y := m ⨯₃ X with hY
  have hmY : m ⬝ᵥ Y = 0 := by rw [hY]; exact dot_self_cross m X
  have hXY : X ⨯₃ Y = (X ⬝ᵥ X) • m := by
    rw [hY, cross_cross_eq_smul_sub_smul', hX, zero_smul, sub_zero]
  have hmm : m ⬝ᵥ m ≠ 0 := fun h => hm (dotProduct_self_eq_zero.1 h)
  obtain ⟨c, s, hcs, hax⟩ := exists_axes (X ⬝ᵥ (A *ᵥ X)) (X ⬝ᵥ (A *ᵥ Y))
    (Y ⬝ᵥ (A *ᵥ Y))
  refine ⟨c • X + s • Y, -s • X + c • Y, X ⬝ᵥ X, hXX, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (c • X + s • Y) ⨯₃ (-s • X + c • Y) =
        (c ^ 2 + s ^ 2) • (X ⨯₃ Y) := by
      ext i
      fin_cases i <;> simp [cross_apply] <;> ring
    rw [h1, hcs, one_smul, hXY]
  · simp [dotProduct_add, dotProduct_smul, hX, hmY]
  · simp [dotProduct_add, dotProduct_smul, hX, hmY]
  · have h1 : Y ⬝ᵥ (A *ᵥ X) = X ⬝ᵥ (A *ᵥ Y) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm]
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, h1]
    linear_combination hax
  · intro d hd
    have h1 : (d ⨯₃ X) ⨯₃ m = 0 := by
      rw [cross_cross_eq_smul_sub_smul, dotProduct_comm d, hd,
        dotProduct_comm X, hX, zero_smul, zero_smul, sub_zero]
    have h2 := cross_cross_eq_smul_sub_smul' m (d ⨯₃ X) m
    rw [h1, map_zero] at h2
    have h3 := cross_cross_eq_smul_sub_smul' X d X
    set κ := (d ⨯₃ X) ⬝ᵥ m / (m ⬝ᵥ m) with hκ
    have h4 : d ⨯₃ X = κ • m := by
      ext i
      have := congrFun h2 i
      simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul] at this
      rw [Pi.smul_apply, smul_eq_mul, hκ]
      field_simp
      linarith
    have h5 : X ⨯₃ m = -Y := by rw [hY, cross_anticomm]
    rw [h4, map_smul, h5] at h3
    refine ⟨(d ⬝ᵥ X * c - κ * s) / (X ⬝ᵥ X),
      (-(d ⬝ᵥ X) * s - κ * c) / (X ⬝ᵥ X), ?_⟩
    ext i
    have h6 := congrFun h3 i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, Pi.add_apply,
      smul_eq_mul] at h6 ⊢
    have h7 := hXX.ne'
    field_simp
    linear_combination -(d ⬝ᵥ X * X i - κ * Y i) * hcs - h6

/-- **Straight lines and the determinant.** Let `P` be a point of the surface
`⟨x, A x⟩ + 2 ⟨b, x⟩ + k = 0`, and `M` the matrix of the whole equation. If
`det M < 0`, no straight line of the surface passes through `P`; if
`det M > 0`, exactly two do; if `det M = 0` and `A P + b ≠ 0`, exactly one
does or the whole tangent plane lies on the surface. -/
theorem lines_by_determinant {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    {b : Fin 3 → ℝ} {k : ℝ} {P : Fin 3 → ℝ} (hP : quadric A b k P = 0) :
    let S := {X | quadric A b k X = 0}
    ((whole A b k).det < 0 → linesThrough S P = ∅) ∧
    (0 < (whole A b k).det → (linesThrough S P).ncard = 2) ∧
    ((whole A b k).det = 0 → A *ᵥ P + b ≠ 0 →
      (linesThrough S P).ncard = 1 ∨
      ∀ d, (A *ᵥ P + b) ⬝ᵥ d = 0 → P + d ∈ S) := by
  intro S
  have hg := adj_gradient hA hP
  set m := A *ᵥ P + b with hm
  have main : m ≠ 0 → ∃ (U V : Fin 3 → ℝ) (α γ : ℝ), U ≠ 0 ∧ V ≠ 0 ∧
      (∀ k : ℝ, V ≠ k • U) ∧ (∃ q : ℝ, 0 < q ∧
        α * γ = -(q * (whole A b k).det)) ∧
      (∀ d, m ⬝ᵥ d = 0 → ∃ s t : ℝ, d = s • U + t • V) ∧
      ∀ d, ((∀ t : ℝ, P + t • d ∈ S) ↔
        ∃ s t : ℝ, d = s • U + t • V ∧ α * s ^ 2 + γ * t ^ 2 = 0) := by
    intro hm0
    obtain ⟨U, V, ρ, hρ, hUV, hU, hV, hax, hd⟩ := tangent_axes hA hm0
    have h0 : U ⨯₃ V ≠ 0 := by rw [hUV]; exact smul_ne_zero hρ.ne' hm0
    refine ⟨U, V, U ⬝ᵥ (A *ᵥ U), V ⬝ᵥ (A *ᵥ V), ?_, ?_, ?_,
      ⟨ρ ^ 2, by positivity, ?_⟩, hd, ?_⟩
    · rintro rfl; simp at h0
    · rintro rfl; simp at h0
    · rintro k rfl; simp at h0
    · have h1 := adj_tangent hA U V
      have h2 : (A *ᵥ V) ⬝ᵥ U = 0 := by rw [dotProduct_comm, hax]
      rw [hUV, mulVec_smul, dotProduct_smul, smul_dotProduct, hg, h2,
        smul_eq_mul, smul_eq_mul, dotProduct_comm, dotProduct_comm _ V] at h1
      linarith
    · intro d
      have h1 : (∀ t : ℝ, P + t • d ∈ S) ↔ m ⬝ᵥ d = 0 ∧
          d ⬝ᵥ (A *ᵥ d) = 0 := by
        simp only [S, Set.mem_ofPred_eq, line_on_quadric hA, hP, true_and, hm]
      rw [h1]
      have h2 : V ⬝ᵥ (A *ᵥ U) = 0 := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq, dotProduct_comm,
          hax]
      have h3 : ∀ s t : ℝ, (s • U + t • V) ⬝ᵥ (A *ᵥ (s • U + t • V)) =
          U ⬝ᵥ (A *ᵥ U) * s ^ 2 + V ⬝ᵥ (A *ᵥ V) * t ^ 2 := by
        intro s t
        simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct, smul_eq_mul, hax, h2]
        ring
      constructor
      · rintro ⟨h4, h5⟩
        obtain ⟨s, t, rfl⟩ := hd d h4
        exact ⟨s, t, rfl, by rw [← h3, h5]⟩
      · rintro ⟨s, t, rfl, h4⟩
        exact ⟨by simp [dotProduct_add, dotProduct_smul, hU, hV],
          by rw [h3, h4]⟩
  have hm0 : (whole A b k).det ≠ 0 → m ≠ 0 := by
    intro h1 h2
    rw [h2, zero_dotProduct] at hg
    exact h1 (by linarith)
  refine ⟨fun hD => ?_, fun hD => ?_, fun hD hm1 => ?_⟩
  · obtain ⟨U, V, α, γ, -, -, -, ⟨q, hq, hαγ⟩, -, h⟩ := main (hm0 hD.ne)
    have h1 : 0 < α * γ := by rw [hαγ]; nlinarith
    have h2 := lines_of_directions (S := S) (P := P) (D := ∅)
      (fun e he => absurd he (Set.notMem_empty e)) fun d hd => by
        rw [h d]
        constructor
        · rintro ⟨s, t, rfl, h3⟩
          exfalso
          have h4 : (α * s) ^ 2 + α * γ * t ^ 2 = 0 := by
            linear_combination α * h3
          have h5 : t = 0 := by
            have : α * γ * t ^ 2 = 0 := by
              nlinarith [sq_nonneg (α * s), mul_nonneg h1.le (sq_nonneg t)]
            simpa [h1.ne'] using this
          have h6 : s = 0 := by
            have hα : α ≠ 0 := by rintro rfl; simp at h1
            rw [h5] at h4
            simpa [hα] using h4
          exact hd (by rw [h5, h6]; simp)
        · rintro ⟨e, he, -⟩
          exact absurd he (Set.notMem_empty e)
    rw [h2, Set.image_empty]
  · obtain ⟨U, V, α, γ, hU, -, hUV, ⟨q, hq, hαγ⟩, -, h⟩ := main (hm0 hD.ne')
    have h1 : α * γ < 0 := by rw [hαγ]; nlinarith
    have hα : α ≠ 0 := by rintro rfl; simp at h1
    have hγ : γ ≠ 0 := by rintro rfl; simp at h1
    set p := √|γ|
    set r := √|α|
    have hp : 0 < p := Real.sqrt_pos.2 (abs_pos.2 hγ)
    have hr : 0 < r := Real.sqrt_pos.2 (abs_pos.2 hα)
    have hp2 : p ^ 2 = |γ| := Real.sq_sqrt (abs_nonneg _)
    have hr2 : r ^ 2 = |α| := Real.sq_sqrt (abs_nonneg _)
    have h3 : ∀ s t : ℝ, α * s ^ 2 + γ * t ^ 2 = 0 ↔
        (r * s) ^ 2 = (p * t) ^ 2 := by
      intro s t
      rw [mul_pow, mul_pow, hp2, hr2]
      rcases lt_or_gt_of_ne hα with h4 | h4
      · have h5 : 0 < γ := by nlinarith
        rw [abs_of_neg h4, abs_of_pos h5]
        constructor <;> intro h6 <;> linarith
      · have h5 : γ < 0 := by nlinarith
        rw [abs_of_pos h4, abs_of_neg h5]
        constructor <;> intro h6 <;> linarith
    have ne : ∀ x y : ℝ, y ≠ 0 → x • U + y • V ≠ 0 := by
      intro x y hy h4
      refine hUV (-(x / y)) ?_
      have h5 : y • V = -(x • U) := by
        rw [eq_neg_iff_add_eq_zero, add_comm]; exact h4
      rw [← one_smul ℝ V, ← inv_mul_cancel₀ hy, mul_smul, h5, smul_neg,
        smul_smul, neg_smul]
      congr 2
      ring
    have h2 := lines_of_directions (S := S) (P := P)
      (D := {p • U + r • V, p • U + (-r) • V}) (by
        rintro e (rfl | rfl)
        · exact ne _ _ hr.ne'
        · exact ne _ _ (neg_ne_zero.2 hr.ne')) fun d hd => by
        rw [h d]
        constructor
        · rintro ⟨s, t, rfl, h4⟩
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((h3 s t).1 h4) with h5 | h5
          · refine ⟨_, .inl rfl, s / p, ?_⟩
            have h6 : t = s / p * r := by field_simp; linarith
            have h7 : s = s / p * p := by field_simp
            rw [smul_add, smul_smul, smul_smul, ← h6, ← h7]
          · refine ⟨_, .inr rfl, s / p, ?_⟩
            have h6 : t = s / p * -r := by field_simp; linarith
            have h7 : s = s / p * p := by field_simp
            rw [smul_add, smul_smul, smul_smul, ← h6, ← h7]
        · rintro ⟨e, rfl | rfl, k, rfl⟩
          · exact ⟨k * p, k * r, by rw [smul_add, smul_smul, smul_smul],
              (h3 _ _).2 (by ring)⟩
          · exact ⟨k * p, k * -r, by rw [smul_add, smul_smul, smul_smul],
              (h3 _ _).2 (by ring)⟩
    rw [h2, Set.image_pair, Set.ncard_pair]
    refine lines_ne fun k hk => ?_
    have h4 : (p - k * p) • U + (-r - k * r) • V = 0 := by
      have h5 := sub_eq_zero.2 hk
      rw [← h5]
      module
    by_cases h5 : -r - k * r = 0
    · have h6 : k = -1 := by
        have : (k + 1) * r = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_right hr.ne']
      rw [h5, zero_smul, add_zero, h6] at h4
      rcases smul_eq_zero.1 h4 with h7 | h7
      · linarith
      · exact hU h7
    · exact ne _ _ h5 h4
  · obtain ⟨U, V, α, γ, hU, hV, hUV, ⟨q, hq, hαγ⟩, hd, h⟩ := main hm1
    rw [hD, mul_zero, neg_zero] at hαγ
    by_cases hα : α = 0
    · by_cases hγ : γ = 0
      · right
        intro d h1
        obtain ⟨s, t, h2⟩ := hd d h1
        have := (h d).2 ⟨s, t, h2, by rw [hα, hγ]; ring⟩ 1
        rwa [one_smul] at this
      · left
        have h2 := lines_of_directions (S := S) (P := P) (D := {U})
          (by rintro e rfl; exact hU) fun d _ => by
            rw [h d]
            constructor
            · rintro ⟨s, t, rfl, h3⟩
              have h4 : t = 0 := by simpa [hα, hγ] using h3
              exact ⟨U, rfl, s, by rw [h4]; simp⟩
            · rintro ⟨e, rfl, k, rfl⟩
              exact ⟨k, 0, by simp, by rw [hα]; ring⟩
        rw [h2, Set.image_singleton, Set.ncard_singleton]
    · have hγ : γ = 0 := (mul_eq_zero.1 hαγ).resolve_left hα
      left
      have h2 := lines_of_directions (S := S) (P := P) (D := {V})
        (by rintro e rfl; exact hV) fun d _ => by
          rw [h d]
          constructor
          · rintro ⟨s, t, rfl, h3⟩
            have h4 : s = 0 := by simpa [hα, hγ] using h3
            exact ⟨V, rfl, t, by rw [h4]; simp⟩
          · rintro ⟨e, rfl, k, rfl⟩
            exact ⟨0, k, by simp, by rw [hγ]; ring⟩
      rw [h2, Set.image_singleton, Set.ncard_singleton]

private lemma type_det (T : QuadricType) (a b c : ℝ) :
    (whole (diagonal (dg T a b c)) (ln T) (cst T : ℝ)).det =
      dg T a b c 0 * dg T a b c 1 *
        (dg T a b c 2 * (cst T : ℝ) - ln T 2 ^ 2) := by
  have h0 : ln T 0 = 0 ∧ ln T 1 = 0 := by
    cases T <;> simp [ln, lin]
  simp [whole, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, h0]
  ring

/-- The sign of `det M` for the seventeen normal equations: negative for the
ellipsoid, the hyperboloid of two sheets and the elliptic paraboloid;
positive for the hyperboloid of one sheet, for the hyperbolic paraboloid and
for one equation without solutions; zero for all others. -/
theorem type_determinant (T : QuadricType) {a b c : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (β : Fin 3 → ℝ) (κ : ℝ), A.IsSymm ∧
      (∀ x y z, T.side a b c x y z = quadric A β κ ![x, y, z]) ∧
      ((whole A β κ).det < 0 ↔
        T = .ellipsoid ∨ T = .twoSheets ∨ T = .ellipticParaboloid) ∧
      (0 < (whole A β κ).det ↔
        T = .oneSheet ∨ T = .hyperbolicParaboloid ∨ T = .emptyThree) := by
  refine ⟨diagonal (dg T a b c), ln T, (cst T : ℝ), isSymm_diagonal _,
    fun x y z => by simpa using side_eq T a b c ![x, y, z], ?_⟩
  rw [type_det]
  cases T <;> simp [dg, ln, lin, sqs, cst, neg_div] <;>
    constructor <;> positivity

private lemma two_zero {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : (a * y) ^ 2 + (b * x) ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have h1 : (a * y) ^ 2 = 0 := by
    linarith [sq_nonneg (a * y), sq_nonneg (b * x)]
  have h2 : (b * x) ^ 2 = 0 := by linarith
  exact ⟨by simpa [hb.ne'] using h2, by simpa [ha.ne'] using h1⟩

/-- **One straight line** passes through every point of the three cylinders,
and through every point of a cone except its vertex. -/
theorem one_line {T : QuadricType} (hT : T = .ellipticCylinder ∨
      T = .hyperbolicCylinder ∨ T = .parabolicCylinder ∨ T = .cone)
    {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {P : Fin 3 → ℝ}
    (h0 : T = .cone → P ≠ 0) (hP : T.side a b c (P 0) (P 1) (P 2) = 0) :
    (linesThrough {X | T.side a b c (X 0) (X 1) (X 2) = 0} P).ncard = 1 := by
  have h1 := hP
  simp only [side_eq] at hP ⊢
  have hD : (whole (diagonal (dg T a b c)) (ln T) (cst T : ℝ)).det = 0 := by
    rw [type_det]
    rcases hT with rfl | rfl | rfl | rfl <;> simp [dg, ln, lin, sqs, cst]
  -- a tangent vector on which the form is not zero
  obtain ⟨d, hd, hd0⟩ : ∃ d : Fin 3 → ℝ,
      (diagonal (dg T a b c) *ᵥ P + ln T) ⬝ᵥ d = 0 ∧
        d ⬝ᵥ (diagonal (dg T a b c) *ᵥ d) ≠ 0 := by
    rcases hT with rfl | rfl | rfl | rfl <;>
      simp only [QuadricType.side] at h1
    · refine ⟨![-(a ^ 2 * P 1), b ^ 2 * P 0, 0], ?_, fun h2 => ?_⟩
      · simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal, dg, ln, lin,
          sqs]
        field_simp
        ring
      · have h3 : (a * P 1) ^ 2 + (b * P 0) ^ 2 = 0 := by
          rw [← h2]
          simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal, dg, sqs]
          field_simp
        obtain ⟨h4, h5⟩ := two_zero ha hb h3
        simp [h4, h5] at h1
    · refine ⟨![a ^ 2 * P 1, b ^ 2 * P 0, 0], ?_, fun h2 => ?_⟩
      · simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal, dg, ln, lin,
          sqs]
        field_simp
        ring
      · have h3 : -(a ^ 2 * b ^ 2) * (P 0 ^ 2 / a ^ 2 - P 1 ^ 2 / b ^ 2) =
            0 := by
          rw [← h2]
          simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal, dg, sqs]
          field_simp
          ring
        rw [sub_eq_zero.1 h1, mul_one, neg_eq_zero] at h3
        exact (by positivity : a ^ 2 * b ^ 2 ≠ 0) h3
    · refine ⟨![a ^ 2, 0, P 0], ?_, fun h2 => ?_⟩
      · simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal, dg, ln, lin,
          sqs]
        field_simp
        ring
      · have h3 : a ^ 2 = 0 := by
          rw [← h2]
          simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal, dg, sqs]
          field_simp
        exact (by positivity : a ^ 2 ≠ 0) h3
    · refine ⟨![-(a ^ 2 * P 1), b ^ 2 * P 0, 0], ?_, fun h2 => h0 rfl ?_⟩
      · simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal, dg, ln, lin,
          sqs]
        field_simp
        ring
      · have h3 : (a * P 1) ^ 2 + (b * P 0) ^ 2 = 0 := by
          rw [← h2]
          simp [dotProduct, Fin.sum_univ_three, mulVec_diagonal, dg, sqs]
          field_simp
        obtain ⟨h4, h5⟩ := two_zero ha hb h3
        have h6 : P 2 = 0 := by simpa [h4, h5, hc.ne'] using h1
        ext i
        fin_cases i <;> simp [h4, h5, h6]
  have hm : diagonal (dg T a b c) *ᵥ P + ln T ≠ 0 := by
    intro h2
    have e0 := congrFun h2 0
    have e1 := congrFun h2 1
    have e2 := congrFun h2 2
    rcases hT with rfl | rfl | rfl | rfl <;>
      simp only [QuadricType.side] at h1 <;>
      simp [mulVec_diagonal, dg, ln, lin, sqs, ha.ne', hb.ne',
        hc.ne'] at e0 e1 e2
    · simp [e0, e1] at h1
    · simp [e0, e1] at h1
    · refine h0 rfl ?_
      ext i
      fin_cases i <;> simp [e0, e1, e2]
  refine ((lines_by_determinant (isSymm_diagonal _) hP).2.2
    hD hm).resolve_right fun h => hd0 ?_
  exact ((line_on_quadric (isSymm_diagonal _) _ _ P d).1 fun t =>
    h (t • d) (by rw [dotProduct_smul, hd, smul_zero])).2.2

/-- **The straight lines of the hyperboloid of one sheet.** Through every
point of `x² + y² - z² = 1` pass exactly two lines of the surface; their
directions are the two below, up to a factor. -/
theorem hyperboloid_lines {x y z : ℝ} (h : x ^ 2 + y ^ 2 - z ^ 2 = 1)
    (u v w : ℝ) :
    (∀ t : ℝ, (x + t * u) ^ 2 + (y + t * v) ^ 2 - (z + t * w) ^ 2 = 1) ↔
    ∃ k : ℝ, (u = k * (x * z - y) ∧ v = k * (y * z + x) ∨
      u = k * (x * z + y) ∧ v = k * (y * z - x)) ∧
      w = k * (x ^ 2 + y ^ 2) := by
  have h0 : 0 < x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg z]
  constructor
  · intro ht
    have h1 := ht 1
    have h2 := ht (-1)
    have h3 : x * u + y * v = z * w := by linarith
    have h4 : u ^ 2 + v ^ 2 = w ^ 2 := by linarith
    have h5 : (x * v - y * u) ^ 2 = w ^ 2 := by
      have : (x * v - y * u) ^ 2 + (x * u + y * v) ^ 2 =
          (x ^ 2 + y ^ 2) * (u ^ 2 + v ^ 2) := by ring
      rw [h3, h4] at this
      linear_combination this + w ^ 2 * h
    refine ⟨w / (x ^ 2 + y ^ 2), ?_, by field_simp⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h6 | h6
    · left
      constructor <;> field_simp
      · linear_combination x * h3 - y * h6
      · linear_combination y * h3 + x * h6
    · right
      constructor <;> field_simp
      · linear_combination x * h3 - y * h6
      · linear_combination y * h3 + x * h6
  · rintro ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl⟩ t
    · linear_combination (1 - t ^ 2 * k ^ 2 * (x ^ 2 + y ^ 2)) * h
    · linear_combination (1 - t ^ 2 * k ^ 2 * (x ^ 2 + y ^ 2)) * h

/-- **Two rings and their threads.** A thread joins the point with the angle
`θ - α` on the lower ring of radius one to the point with the angle `θ + α`
on the upper one; `s` runs from `-1` to `1`. All its points lie on the
surface `x² + y² = cos² α + s² sin² α`, which for `0 < α < 90°` and the
height `z = s h` is a hyperboloid of one sheet. -/
theorem twisted_threads (θ α s : ℝ) :
    let x := (1 - s) / 2 * Real.cos (θ - α) + (1 + s) / 2 * Real.cos (θ + α)
    let y := (1 - s) / 2 * Real.sin (θ - α) + (1 + s) / 2 * Real.sin (θ + α)
    x ^ 2 + y ^ 2 = Real.cos α ^ 2 + s ^ 2 * Real.sin α ^ 2 ∧
    ∀ h : ℝ, 0 < h → 0 < α → α < Real.pi / 2 →
      x ^ 2 / Real.cos α ^ 2 + y ^ 2 / Real.cos α ^ 2 -
        (s * h) ^ 2 / (h * Real.cos α / Real.sin α) ^ 2 = 1 := by
  intro x y
  have h0 : x ^ 2 + y ^ 2 =
      Real.cos α ^ 2 + s ^ 2 * Real.sin α ^ 2 := by
    simp only [x, y, Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add]
    linear_combination
      (Real.cos α ^ 2 + s ^ 2 * Real.sin α ^ 2) * Real.sin_sq_add_cos_sq θ
  refine ⟨h0, fun h hh h1 h2 => ?_⟩
  have hc : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2⟩
  have hs : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos])
  rw [← add_div, h0]
  field_simp
  ring

/-- **The tangent plane.** The saddle minus its tangent plane is a product
of two linear factors, so the plane cuts it in the two straight lines; the
bowl minus its tangent plane is a sum of squares, so it stays on one side. -/
theorem tangent_plane (x y a b : ℝ) :
    x ^ 2 - y ^ 2 - (a ^ 2 - b ^ 2 + 2 * a * (x - a) - 2 * b * (y - b)) =
      ((x - a) - (y - b)) * ((x - a) + (y - b)) ∧
    x ^ 2 + y ^ 2 - (a ^ 2 + b ^ 2 + 2 * a * (x - a) + 2 * b * (y - b)) =
      (x - a) ^ 2 + (y - b) ^ 2 := by
  constructor <;> ring

/-- The Gaussian curvature `det b / det g` of a parametrized surface: `g` is
made of the products of the first derivatives, `b` of the products of the
second derivatives with the unit normal. -/
noncomputable def gaussK (f : ℝ → ℝ → Fin 3 → ℝ) (u v : ℝ) : ℝ :=
  let fu := deriv (fun s => f s v) u
  let fv := deriv (fun t => f u t) v
  let fuu := deriv (fun s => deriv (fun r => f r v) s) u
  let fuv := deriv (fun t => deriv (fun s => f s t) u) v
  let fvv := deriv (fun t => deriv (fun r => f u r) t) v
  let N := (√((fu ⨯₃ fv) ⬝ᵥ (fu ⨯₃ fv)))⁻¹ • (fu ⨯₃ fv)
  ((N ⬝ᵥ fuu) * (N ⬝ᵥ fvv) - (N ⬝ᵥ fuv) ^ 2) /
    ((fu ⬝ᵥ fu) * (fv ⬝ᵥ fv) - (fu ⬝ᵥ fv) ^ 2)

/-- **The curvature of the graph of a quadratic form.** The sign is that of
the determinant of the form at every point, and at the vertex the curvature
is four times the determinant. -/
theorem graph_curvature (a b d x y : ℝ) :
    gaussK (fun s t => ![s, t, a * s ^ 2 + 2 * b * s * t + d * t ^ 2]) x y =
      4 * (a * d - b ^ 2) /
        (1 + 4 * (a * x + b * y) ^ 2 + 4 * (b * x + d * y) ^ 2) ^ 2 := by
  have hu : ∀ s t : ℝ, HasDerivAt
      (fun r => ![r, t, a * r ^ 2 + 2 * b * r * t + d * t ^ 2])
      ![1, 0, 2 * (a * s + b * t)] s := by
    intro s t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_id' s
    · simpa using hasDerivAt_const s t
    · have h1 := ((hasDerivAt_pow 2 s).const_mul a).add
        (((hasDerivAt_id s).const_mul (2 * b)).mul_const t)
      have h2 := h1.add_const (d * t ^ 2)
      simp only [Fin.reduceFinMk, cons_val]
      convert h2 using 1
      simp
      ring
  have hv : ∀ s t : ℝ, HasDerivAt
      (fun r => ![s, r, a * s ^ 2 + 2 * b * s * r + d * r ^ 2])
      ![0, 1, 2 * (b * s + d * t)] t := by
    intro s t
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const t s
    · simpa using hasDerivAt_id' t
    · have h1 := ((hasDerivAt_id t).const_mul (2 * b * s)).add
        ((hasDerivAt_pow 2 t).const_mul d)
      have h2 := h1.const_add (a * s ^ 2)
      simp only [Fin.reduceFinMk, cons_val]
      convert h2 using 1
      · ext r; simp; ring
      · simp
        ring
  have huu : HasDerivAt (fun s => ![1, 0, 2 * (a * s + b * y)])
      ![0, 0, 2 * a] x := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const x (1 : ℝ)
    · simpa using hasDerivAt_const x (0 : ℝ)
    · have h1 := (((hasDerivAt_id x).const_mul a).add_const (b * y)).const_mul
        (2 : ℝ)
      simpa using h1
  have huv : HasDerivAt (fun t => ![1, 0, 2 * (a * x + b * t)])
      ![0, 0, 2 * b] y := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const y (1 : ℝ)
    · simpa using hasDerivAt_const y (0 : ℝ)
    · have h1 := (((hasDerivAt_id y).const_mul b).const_add (a * x)).const_mul
        (2 : ℝ)
      simpa using h1
  have hvv : HasDerivAt (fun t => ![0, 1, 2 * (b * x + d * t)])
      ![0, 0, 2 * d] y := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using hasDerivAt_const y (0 : ℝ)
    · simpa using hasDerivAt_const y (1 : ℝ)
    · have h1 := (((hasDerivAt_id y).const_mul d).const_add (b * x)).const_mul
        (2 : ℝ)
      simpa using h1
  simp only [gaussK, (hu _ _).deriv, (hv _ _).deriv, huu.deriv, huv.deriv,
    hvv.deriv]
  set p := 2 * (a * x + b * y) with hp
  set q := 2 * (b * x + d * y) with hq
  have hN : (![1, 0, p] ⨯₃ ![0, 1, q]) = ![-p, -q, 1] := by
    ext i
    fin_cases i <;> simp [crossProduct]
  have hNN : (![-p, -q, 1] : Fin 3 → ℝ) ⬝ᵥ ![-p, -q, 1] =
      1 + p ^ 2 + q ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  have h0 : 0 < 1 + p ^ 2 + q ^ 2 := by positivity
  have hs : (√(1 + p ^ 2 + q ^ 2))⁻¹ ^ 2 = (1 + p ^ 2 + q ^ 2)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h0.le]
  rw [hN, hNN]
  simp [dotProduct, Fin.sum_univ_three]
  have h1 : 1 + 4 * (a * x + b * y) ^ 2 + 4 * (b * x + d * y) ^ 2 =
      1 + p ^ 2 + q ^ 2 := by rw [hp, hq]; ring
  rw [h1]
  have h2 : (1 + p * p) * (1 + q * q) - (p * q) ^ 2 = 1 + p ^ 2 + q ^ 2 := by
    ring
  have h3 : (√(1 + p ^ 2 + q ^ 2))⁻¹ * (2 * a) *
      ((√(1 + p ^ 2 + q ^ 2))⁻¹ * (2 * d)) -
      ((√(1 + p ^ 2 + q ^ 2))⁻¹ * (2 * b)) ^ 2 =
      (√(1 + p ^ 2 + q ^ 2))⁻¹ ^ 2 * (4 * (a * d - b ^ 2)) := by ring
  rw [h2, h3, hs]
  field_simp

/-- The bowl `z = x² + y²` has `K = 4` at its vertex; the saddle
`z = x² - y²` has `K = -4` there and a negative curvature everywhere; the
saddle `z = xy` has `K = -1` at its vertex. -/
theorem vertex_curvature :
    gaussK (fun s t => ![s, t, s ^ 2 + t ^ 2]) 0 0 = 4 ∧
    gaussK (fun s t => ![s, t, s ^ 2 - t ^ 2]) 0 0 = -4 ∧
    (∀ x y, gaussK (fun s t => ![s, t, s ^ 2 - t ^ 2]) x y =
      -4 / (1 + 4 * x ^ 2 + 4 * y ^ 2) ^ 2) ∧
    gaussK (fun s t => ![s, t, s * t]) 0 0 = -1 := by
  have h1 := graph_curvature 1 0 1 0 0
  have h2 : ∀ x y, gaussK (fun s t => ![s, t, s ^ 2 - t ^ 2]) x y =
      -4 / (1 + 4 * x ^ 2 + 4 * y ^ 2) ^ 2 := by
    intro x y
    have := graph_curvature 1 0 (-1) x y
    simp only [mul_zero, zero_mul, add_zero, one_mul, neg_mul,
      ← sub_eq_add_neg] at this
    rw [this]
    norm_num
  have h3 := graph_curvature 0 (1 / 2) 0 0 0
  refine ⟨?_, ?_, h2, ?_⟩
  · simp only [mul_zero, zero_mul, add_zero, one_mul] at h1
    rw [h1]; norm_num
  · rw [h2]; norm_num
  · have h4 : (fun s t : ℝ => ![s, t, s * t]) = fun s t =>
        ![s, t, 0 * s ^ 2 + 2 * (1 / 2) * s * t + 0 * t ^ 2] := by
      ext s t i
      fin_cases i <;> simp
    rw [h4, h3]; norm_num

/-- The formula without the square root: with `n` the vector product of the
first derivatives, `K` is made of the products of `n` with the second
derivatives, over the square of `|n|²`. -/
private lemma gaussK_eq {f fu fv : ℝ → ℝ → Fin 3 → ℝ} {A B C : Fin 3 → ℝ}
    {u v : ℝ} (hu : ∀ s t, HasDerivAt (fun r => f r t) (fu s t) s)
    (hv : ∀ s t, HasDerivAt (fun r => f s r) (fv s t) t)
    (hA : HasDerivAt (fun s => fu s v) A u)
    (hB : HasDerivAt (fun t => fu u t) B v)
    (hC : HasDerivAt (fun t => fv u t) C v) {n : Fin 3 → ℝ}
    (hn : fu u v ⨯₃ fv u v = n) : gaussK f u v =
      ((n ⬝ᵥ A) * (n ⬝ᵥ C) - (n ⬝ᵥ B) ^ 2) / (n ⬝ᵥ n) ^ 2 := by
  have hL : (fu u v ⬝ᵥ fu u v) * (fv u v ⬝ᵥ fv u v) -
      (fu u v ⬝ᵥ fv u v) ^ 2 = n ⬝ᵥ n := by
    rw [← hn, cross_dot_cross, dotProduct_comm (fv u v) (fu u v), sq]
  have h0 : 0 ≤ n ⬝ᵥ n := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hs : (√(n ⬝ᵥ n))⁻¹ ^ 2 = (n ⬝ᵥ n)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt h0]
  simp only [gaussK, (hu _ _).deriv, (hv _ _).deriv, hA.deriv, hB.deriv,
    hC.deriv, hn, hL, smul_dotProduct, smul_eq_mul]
  have : (√(n ⬝ᵥ n))⁻¹ * (n ⬝ᵥ A) * ((√(n ⬝ᵥ n))⁻¹ * (n ⬝ᵥ C)) -
      ((√(n ⬝ᵥ n))⁻¹ * (n ⬝ᵥ B)) ^ 2 =
      (√(n ⬝ᵥ n))⁻¹ ^ 2 * ((n ⬝ᵥ A) * (n ⬝ᵥ C) - (n ⬝ᵥ B) ^ 2) := by ring
  rw [this, hs, sq (n ⬝ᵥ n), ← div_div, inv_mul_eq_div]

private lemma deriv_dot {p q : ℝ → Fin 3 → ℝ} {p' q' : Fin 3 → ℝ} {x : ℝ}
    (hp : HasDerivAt p p' x) (hq : HasDerivAt q q' x) :
    HasDerivAt (fun r => p r ⬝ᵥ q r) (p' ⬝ᵥ q x + p x ⬝ᵥ q') x := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_pi.1 hp i).mul (hasDerivAt_pi.1 hq i)
  simpa [dotProduct, Finset.sum_add_distrib] using h

private lemma deriv_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ)
    {p : ℝ → Fin 3 → ℝ} {p' : Fin 3 → ℝ} {x : ℝ} (hp : HasDerivAt p p' x) :
    HasDerivAt (fun r => A *ᵥ p r) (A *ᵥ p') x :=
  (A.mulVecLin.toContinuousLinearMap.hasFDerivAt (x := p x)).comp_hasDerivAt
    x hp

/-- The algebra behind the curvature of a quadric: `U`, `V` are the first
derivatives, `m = A x + b` is half the gradient, `S`, `R`, `W` are the second
derivatives. -/
private lemma quadric_algebra {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    {b x U V S R W m : Fin 3 → ℝ} {k : ℝ} (hx : quadric A b k x = 0)
    (hm : A *ᵥ x + b = m) (hm0 : m ≠ 0) (hU : m ⬝ᵥ U = 0) (hV : m ⬝ᵥ V = 0)
    (hS : (A *ᵥ U) ⬝ᵥ U + m ⬝ᵥ S = 0) (hR : (A *ᵥ V) ⬝ᵥ U + m ⬝ᵥ R = 0)
    (hW : (A *ᵥ V) ⬝ᵥ V + m ⬝ᵥ W = 0) {n : Fin 3 → ℝ} (hn : U ⨯₃ V = n)
    (hn0 : n ≠ 0) :
    ((n ⬝ᵥ S) * (n ⬝ᵥ W) - (n ⬝ᵥ R) ^ 2) / (n ⬝ᵥ n) ^ 2 =
      -(whole A b k).det / (m ⬝ᵥ m) ^ 2 := by
  have pos : ∀ w : Fin 3 → ℝ, w ≠ 0 → w ⬝ᵥ w ≠ 0 := fun w hw h =>
    hw (dotProduct_self_eq_zero.1 h)
  have hnn := pos n hn0
  have n0 : n 0 = U 1 * V 2 - U 2 * V 1 := by simp [← hn, cross_apply]
  have n1 : n 1 = U 2 * V 0 - U 0 * V 2 := by simp [← hn, cross_apply]
  have n2 : n 2 = U 0 * V 1 - U 1 * V 0 := by simp [← hn, cross_apply]
  -- `m` is a multiple of `n`
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, m = μ • n := by
    refine ⟨(m ⬝ᵥ n) / (n ⬝ᵥ n), ?_⟩
    have h1 : ∀ i, (n ⬝ᵥ n) * m i = (m ⬝ᵥ n) * n i := by
      intro i
      have c0 : U 1 * V 2 - U 2 * V 1 = n 0 := n0.symm
      have c1 : U 2 * V 0 - U 0 * V 2 = n 1 := n1.symm
      have c2 : U 0 * V 1 - U 1 * V 0 = n 2 := n2.symm
      simp only [dotProduct, Fin.sum_univ_three] at hU hV ⊢
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination (n 1 * U 2 - n 2 * U 1) * hV -
          (n 1 * V 2 - n 2 * V 1) * hU + (m 1 * n 1 + m 2 * n 2) * c0 -
          m 0 * (n 1 * c1 + n 2 * c2)
      · linear_combination (n 2 * U 0 - n 0 * U 2) * hV -
          (n 2 * V 0 - n 0 * V 2) * hU + (m 2 * n 2 + m 0 * n 0) * c1 -
          m 1 * (n 2 * c2 + n 0 * c0)
      · linear_combination (n 0 * U 1 - n 1 * U 0) * hV -
          (n 0 * V 1 - n 1 * V 0) * hU + (m 0 * n 0 + m 1 * n 1) * c2 -
          m 2 * (n 0 * c0 + n 1 * c1)
    ext i
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hnn]
    linarith [h1 i]
  have hμ0 : μ ≠ 0 := by rintro rfl; exact hm0 (by simpa using hμ)
  -- the determinant of the form on the tangent plane
  have h2 := adj_tangent hA U V
  rw [hn] at h2
  have h3 : m ⬝ᵥ (A.adjugate *ᵥ m) = -(whole A b k).det := by
    rw [← hm]; exact adj_gradient hA hx
  have hms : ∀ w, m ⬝ᵥ w = μ * (n ⬝ᵥ w) := fun w => by
    rw [hμ, smul_dotProduct, smul_eq_mul]
  have h4 : μ ^ 4 * ((n ⬝ᵥ S) * (n ⬝ᵥ W) - (n ⬝ᵥ R) ^ 2) =
      -(whole A b k).det := by
    have h7 : m ⬝ᵥ (A.adjugate *ᵥ m) =
        μ ^ 2 * (n ⬝ᵥ (A.adjugate *ᵥ n)) := by
      rw [hms, hμ, mulVec_smul, dotProduct_smul, smul_eq_mul]
      ring
    rw [hms] at hS hR hW
    rw [← h3, h7, ← h2]
    linear_combination μ ^ 2 * (μ * (n ⬝ᵥ W) * hS -
      ((A *ᵥ U) ⬝ᵥ U) * hW + ((A *ᵥ V) ⬝ᵥ U - μ * (n ⬝ᵥ R)) * hR)
  have h5 : m ⬝ᵥ m = μ ^ 2 * (n ⬝ᵥ n) := by
    rw [hμ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h5, ← h4]
  field_simp

/-- **The curvature of a surface of the second order.** Let a piece of the
surface `⟨x, A x⟩ + 2 ⟨b, x⟩ + k = 0` be given by a parametrization `f`
that is twice continuously differentiable and regular at the point
`x = f u v`, and let `A x + b ≠ 0`. With the matrix `M` of the whole equation
the curvature is `-det M / |A x + b|⁴`. -/
theorem quadric_curvature {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm)
    {b : Fin 3 → ℝ} {k : ℝ} {f : ℝ → ℝ → Fin 3 → ℝ}
    (hf : ContDiff ℝ 2 fun q : ℝ × ℝ => f q.1 q.2)
    (hS : ∀ s t, quadric A b k (f s t) = 0) (u v : ℝ)
    (hr : deriv (fun s => f s v) u ⨯₃ deriv (fun t => f u t) v ≠ 0)
    (hm : A *ᵥ f u v + b ≠ 0) :
    gaussK f u v = -(whole A b k).det /
      ((A *ᵥ f u v + b) ⬝ᵥ (A *ᵥ f u v + b)) ^ 2 := by
  set F : ℝ × ℝ → Fin 3 → ℝ := fun q => f q.1 q.2 with hF
  have d1 : Differentiable ℝ F := hf.differentiable (by norm_num)
  have d2 : Differentiable ℝ (fderiv ℝ F) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hs : ∀ s t : ℝ, HasDerivAt (fun r : ℝ => (r, t)) (1, 0) s :=
    fun s t => (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  have ht : ∀ s t : ℝ, HasDerivAt (fun r : ℝ => (s, r)) (0, 1) t :=
    fun s t => (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have cu : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {G : ℝ × ℝ → E}, Differentiable ℝ G → ∀ s t : ℝ,
      HasDerivAt (fun r => G (r, t)) (fderiv ℝ G (s, t) (1, 0)) s ∧
      HasDerivAt (fun r => G (s, r)) (fderiv ℝ G (s, t) (0, 1)) t :=
    fun hG s t =>
      ⟨HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (r, t)) s
        (hG (s, t)).hasFDerivAt (hs s t),
       HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (s, r)) t
        (hG (s, t)).hasFDerivAt (ht s t)⟩
  have hu : ∀ s t, HasDerivAt (fun r => f r t) (fderiv ℝ F (s, t) (1, 0)) s :=
    fun s t => (cu d1 s t).1
  have hv : ∀ s t, HasDerivAt (fun r => f s r) (fderiv ℝ F (s, t) (0, 1)) t :=
    fun s t => (cu d1 s t).2
  have ev : ∀ {G : ℝ → ℝ × ℝ →L[ℝ] Fin 3 → ℝ} {G' : ℝ × ℝ →L[ℝ] Fin 3 → ℝ}
      {x : ℝ} (e : ℝ × ℝ), HasDerivAt G G' x →
      HasDerivAt (fun r => G r e) (G' e) x := fun e h => by
    simpa using h.clm_apply (hasDerivAt_const _ e)
  have hA1 := ev (1, 0) (cu d2 u v).1
  have hB1 := ev (1, 0) (cu d2 u v).2
  have hC1 := ev (0, 1) (cu d2 u v).2
  -- the first derivatives are tangent to the surface
  have tan : ∀ {p : ℝ → Fin 3 → ℝ} {p' : Fin 3 → ℝ} {x : ℝ},
      HasDerivAt p p' x → (∀ r, quadric A b k (p r) = 0) →
      (A *ᵥ p x + b) ⬝ᵥ p' = 0 := by
    intro p p' x hp h0
    have h1 := ((deriv_dot hp (deriv_mulVec A hp)).add
      ((deriv_dot (hasDerivAt_const x b) hp).const_mul 2)).add_const k
    have h2 : HasDerivAt (fun r => quadric A b k (p r)) 0 x := by
      simp only [h0]; exact hasDerivAt_const x 0
    have h3 := h1.unique h2
    have h4 : p x ⬝ᵥ (A *ᵥ p') = (A *ᵥ p x) ⬝ᵥ p' := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hA.eq]
    rw [zero_dotProduct, zero_add, h4, dotProduct_comm p'] at h3
    rw [add_dotProduct]
    linarith
  have tu : ∀ s t, (A *ᵥ f s t + b) ⬝ᵥ fderiv ℝ F (s, t) (1, 0) = 0 :=
    fun s t => tan (p := fun r => f r t) (hu s t) fun r => hS r t
  have tv : ∀ s t, (A *ᵥ f s t + b) ⬝ᵥ fderiv ℝ F (s, t) (0, 1) = 0 :=
    fun s t => tan (p := fun r => f s r) (hv s t) fun r => hS s r
  -- and so are they everywhere: differentiate once more
  have two : ∀ {p q : ℝ → Fin 3 → ℝ} {p' q' : Fin 3 → ℝ} {x : ℝ},
      HasDerivAt p p' x → HasDerivAt q q' x →
      (∀ r, (A *ᵥ p r + b) ⬝ᵥ q r = 0) →
      (A *ᵥ p') ⬝ᵥ q x + (A *ᵥ p x + b) ⬝ᵥ q' = 0 := by
    intro p q p' q' x hp hq h0
    have h1 := deriv_dot ((deriv_mulVec A hp).add_const b) hq
    have h2 : HasDerivAt (fun r => (A *ᵥ p r + b) ⬝ᵥ q r) 0 x := by
      simp only [h0]; exact hasDerivAt_const x 0
    exact h1.unique h2
  have e1 := two (p := fun r => f r v)
    (q := fun r => fderiv ℝ F (r, v) (1, 0)) (hu u v) hA1 fun r => tu r v
  have e2 := two (p := fun r => f u r)
    (q := fun r => fderiv ℝ F (u, r) (1, 0)) (hv u v) hB1 fun r => tu u r
  have e3 := two (p := fun r => f u r)
    (q := fun r => fderiv ℝ F (u, r) (0, 1)) (hv u v) hC1 fun r => tv u r
  rw [(hu u v).deriv, (hv u v).deriv] at hr
  rw [gaussK_eq hu hv hA1 hB1 hC1 rfl]
  exact quadric_algebra hA (hS u v) rfl hm (tu u v) (tv u v) e1 e2 e3 rfl hr

/-- Two checks of this formula. On the sphere of radius `R` it gives
`1 / R²`. For the bowl `x² + y² - z = 0` and the saddle `x² - y² - z = 0` at
the origin it gives `4` and `-4`. -/
theorem curvature_example :
    (∀ (R : ℝ) (x : Fin 3 → ℝ), 0 < R → x ⬝ᵥ x = R ^ 2 →
      (whole 1 0 (-R ^ 2)).det = -R ^ 2 ∧
      -(whole 1 0 (-R ^ 2)).det /
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x + 0) ⬝ᵥ (1 *ᵥ x + 0)) ^ 2 =
          1 / R ^ 2) ∧
    let b : Fin 3 → ℝ := ![0, 0, -1 / 2]
    (whole (diagonal ![1, 1, 0]) b 0).det = -1 / 4 ∧
      (whole (diagonal ![1, -1, 0]) b 0).det = 1 / 4 ∧
      (b ⬝ᵥ b) ^ 2 = 1 / 16 ∧
      -(whole (diagonal ![1, 1, 0]) b 0).det / (b ⬝ᵥ b) ^ 2 = 4 ∧
      -(whole (diagonal ![1, -1, 0]) b 0).det / (b ⬝ᵥ b) ^ 2 = -4 := by
  constructor
  · intro R x hR hx
    have h1 : (whole 1 0 (-R ^ 2)).det = -R ^ 2 := by
      simp [whole, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    refine ⟨h1, ?_⟩
    rw [h1, one_mulVec, add_zero, hx]
    field_simp
  · intro b
    have h1 : (whole (diagonal ![1, 1, 0]) b 0).det = -1 / 4 := by
      simp [whole, b, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      norm_num
    have h2 : (whole (diagonal ![1, -1, 0]) b 0).det = 1 / 4 := by
      simp [whole, b, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      norm_num
    have h3 : (b ⬝ᵥ b) ^ 2 = 1 / 16 := by
      simp [b, dotProduct, Fin.sum_univ_three]; norm_num
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rw [h1, h3]; norm_num
    · rw [h2, h3]; norm_num

/-! ## The exercises -/

/-- The matrix with the rows `(4, 1)` and `(2, 3)` has the eigenvalues `5`
and `2`, with the eigenvectors `(1, 1)` and `(1, -2)`; it is not symmetric,
and these two are not orthogonal. -/
theorem exercise_eigen :
    (∀ l : ℝ, (!![4, 1; 2, 3] - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (l - 5) * (l - 2)) ∧
    !![4, 1; 2, 3] *ᵥ ![(1 : ℝ), 1] = (5 : ℝ) • ![1, 1] ∧
    !![4, 1; 2, 3] *ᵥ ![(1 : ℝ), -2] = (2 : ℝ) • ![1, -2] ∧
    ![1, 1] ⬝ᵥ ![(1 : ℝ), -2] = -1 := by
  refine ⟨fun l => ?_, ?_, ?_, ?_⟩
  · rw [(char_two _).1 l]
    simp [trace_fin_two, det_fin_two]
    ring
  · ext i; fin_cases i <;> simp <;> norm_num
  · ext i; fin_cases i <;> simp <;> norm_num
  · simp; norm_num

/-- The form `x² + 2c xy + 4y²` is positive for `-2 < c < 2`; for `c = 2`
the curve on which it is `1` consists of two parallel lines. -/
theorem exercise_form :
    (∀ c : ℝ, (∀ x y : ℝ, ¬(x = 0 ∧ y = 0) →
      0 < 1 * x ^ 2 + 2 * c * x * y + 4 * y ^ 2) ↔ -2 < c ∧ c < 2) ∧
    ∀ x y : ℝ, 1 * x ^ 2 + 2 * 2 * x * y + 4 * y ^ 2 = 1 ↔
      x + 2 * y = 1 ∨ x + 2 * y = -1 := by
  constructor
  · intro c
    rw [positive_two 1 c 4]
    constructor
    · rintro ⟨-, h⟩
      constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      exact ⟨one_pos, by nlinarith⟩
  · intro x y
    constructor
    · intro h
      have : (x + 2 * y - 1) * (x + 2 * y + 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · left; linarith
      · right; linarith
    · rintro (h | h)
      · linear_combination (x + 2 * y + 1) * h
      · linear_combination (x + 2 * y - 1) * h

/-- The curve `x² + 2xy + y² + 2x - 2y = 0`: its two determinants are `0`
and `-4`, and in the axes along the diagonals its equation is
`ξ² = √2 η`, a parabola. -/
theorem exercise_parabola :
    (!![1, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 0 ∧
    (!![1, 1, 1; 1, 1, -1; 1, -1, 0] : Matrix (Fin 3) (Fin 3) ℝ).det = -4 ∧
    ∀ ξ η : ℝ, let x := (ξ - η) / √2
      let y := (ξ + η) / √2
      x ^ 2 + 2 * x * y + y ^ 2 + 2 * x - 2 * y = 0 ↔ ξ ^ 2 = √2 * η := by
  refine ⟨by simp [det_fin_two], by simp [det_fin_three]; norm_num, ?_⟩
  intro ξ η x y
  have h : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : √(2 : ℝ) ≠ 0 := by positivity
  have h1 : x ^ 2 + 2 * x * y + y ^ 2 + 2 * x - 2 * y =
      2 * (ξ ^ 2 - √2 * η) := by
    simp only [x, y]
    field_simp
    rw [h]
    ring
  rw [h1]
  constructor <;> intro h <;> linarith

/-- The curve `r = 3 / (1 + 2 cos φ)`: the branch `x ≤ 1` of the hyperbola
`(x - 2)² - y² / 3 = 1`, with the nearest distance `1`, seen only in the
directions with `|φ| < 120°`. -/
theorem exercise_hyperbola {r φ : ℝ} (hr : 0 < r) :
    (r * (1 + 2 * cos φ) = 3 ↔
      (r * cos φ - 2) ^ 2 - (r * sin φ) ^ 2 / 3 = 1 ∧ r * cos φ ≤ 1) ∧
    (3 : ℝ) / (1 + 2 * cos 0) = 1 ∧
    (|φ| ≤ π → (0 < 1 + 2 * cos φ ↔ |φ| < 2 * π / 3)) := by
  refine ⟨?_, by rw [cos_zero]; norm_num, fun h => ?_⟩
  · have h := hyperbola_branch (e := 2) (p := 3) (a := 1) (φ := φ)
      (by norm_num) (by norm_num) (by norm_num) hr
    simp only at h
    rw [h]
    norm_num
  · have h1 : cos (2 * π / 3) = -(1 / 2) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    rw [← cos_abs φ]
    constructor
    · intro h2
      by_contra h3
      have := cos_le_cos_of_nonneg_of_le_pi (by positivity) h (not_lt.1 h3)
      linarith
    · intro h2
      have := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg φ)
        (by linarith [pi_pos]) h2
      linarith

/-- The surface `x² + y² + z² + 4xy = 1`: along the diagonals of the
`xy`-plane its equation is `3ξ² - η² + z² = 1`, the normal equation of a
hyperboloid of one sheet. -/
theorem exercise_signature (ξ η z : ℝ) :
    let x := (ξ - η) / √2
    let y := (ξ + η) / √2
    x ^ 2 + y ^ 2 + z ^ 2 + 4 * x * y = 3 * ξ ^ 2 - η ^ 2 + z ^ 2 ∧
    3 * ξ ^ 2 - η ^ 2 + z ^ 2 - 1 =
      QuadricType.oneSheet.side (√(1 / 3)) 1 1 ξ z η := by
  intro x y
  have h : √(2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
  have h0 : √(2 : ℝ) ≠ 0 := by positivity
  constructor
  · simp only [x, y]
    field_simp
    rw [h]
    ring
  · rw [QuadricType.side, sq_sqrt (by norm_num)]
    ring

/-- The straight lines of `x² + y² - z² = 1` through the point `(1, 1, 1)`:
their directions are `(0, 1, 1)` and `(1, 0, 1)`. The formula of
`quadric_curvature` gives the curvature `-1 / 9` there. -/
theorem exercise_lines :
    (∀ u v w : ℝ,
      (∀ t : ℝ, (1 + t * u) ^ 2 + (1 + t * v) ^ 2 - (1 + t * w) ^ 2 = 1) ↔
        (u = 0 ∧ v = w) ∨ (v = 0 ∧ u = w)) ∧
    let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]
    (whole A 0 (-1)).det = 1 ∧
      -(whole A 0 (-1)).det /
        ((A *ᵥ ![1, 1, 1] + 0) ⬝ᵥ (A *ᵥ ![1, 1, 1] + 0)) ^ 2 = -1 / 9 := by
  refine ⟨fun u v w => ?_, ?_⟩
  · rw [hyperboloid_lines (by norm_num)]
    constructor
    · rintro ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩, h3⟩
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨w / 2, .inl ⟨by linarith, by linarith⟩, by ring⟩
      · exact ⟨w / 2, .inr ⟨by linarith, by linarith⟩, by ring⟩
  · intro A
    have h1 : (whole A 0 (-1)).det = 1 := by
      simp [whole, A, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    refine ⟨h1, ?_⟩
    rw [h1]
    simp [A, dotProduct, Fin.sum_univ_three, mulVec_diagonal]
    norm_num

end IntroConics
