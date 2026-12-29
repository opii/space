import Mathlib

/-!
# Atoms, molecules and the Feshbach–Schur method (lesson `qm_atoms_perturbation`)

The lesson is a guide to book chapters 10–11 of Gustafson & Sigal. Lean follows it wherever the
statement is one of finite matrices, of explicit functions or of numbers.

* **The Feshbach–Schur map is the Schur complement.** For a block matrix with an invertible
  block `D - λ`, `λ` is an eigenvalue exactly when the Schur complement `A - λ - B (D - λ)⁻¹ C`
  is singular (`feshbach_isospectral`, in every finite dimension, over any field); the kernel
  vector is rebuilt as `(φ, -D⁻¹ C φ)` (`feshbach_kernel`, `feshbach_kernel_converse`); the three
  identities of the proof (`fs_identities`), the block factorization, the determinant and the
  inverse are Mathlib's (`block_factorization`, `det_schur`, `fs_inverse`, `fs_inverse_corner`);
  a Hermitian matrix has a Hermitian complement (`feshbach_hermitian`).
* **Perturbation theory.** The shape `λ₀ - λ + κ W_P - κ² U(λ)` (`level_shift_form`), the sum over
  bound states as the complement of a diagonal block (`arrowhead_schur`), the resolvent identity
  and the Neumann series (`resolvent_identity`, `neumann_series`), the two by two matrix with its
  error bound of fourth order (`second_order_two`), the first order as a derivative
  (`first_order_two`, `hellmann_feynman_step`).
* **Atoms.** The lower bound from Hardy's inequality (`hardy_coulomb_min`), the threshold
  (`threshold_sweep`), the localization formula (`ims_ring`, `ims_one_dim`), the conjugation with
  an exponential weight (`conjugation_one_dim`), scaling (`scaling_minimum`,
  `dilation_negative`), Newton's theorem for a shell (`newton_shell`), the antisymmetrizer
  (`antisym_perm`, `antisym_idem`).
* **Zeeman and Fermi.** Counting of sublevels, the Bohr magneton and the diamagnetic shift in
  numbers; the Lorentzian of total mass `π` behind the formula of Sokhotski and Plemelj
  (`lorentzian_integral`), the decay of a resonance (`resonance_decay`).

Not here, because Mathlib has no unbounded self-adjoint operators with their essential spectrum:
Kato's theorem, the HVZ theorem, Zhislin's theorem, the Fermi golden rule as a theorem.
-/

namespace QMPerturbation

open Matrix

/-! ## §2.B, §2.C, §2.G: the Feshbach–Schur map for block matrices -/

section Block

variable {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]

/-- §2.C. The Feshbach–Schur map of a block matrix: the Schur complement of the block `D`. -/
noncomputable def fs (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) : Matrix m m K := A - B * D⁻¹ * C

/-- §2.B. The block factorization `H = (1, B D⁻¹; 0, 1) (S, 0; 0, D) (1, 0; D⁻¹ C, 1)`
(Mathlib's `Matrix.fromBlocks_eq_of_invertible₂₂`, restated with `D⁻¹`). -/
theorem block_factorization (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hD : IsUnit D.det) :
    fromBlocks A B C D =
      fromBlocks 1 (B * D⁻¹) 0 1 * fromBlocks (fs A B C D) 0 0 D * fromBlocks 1 0 (D⁻¹ * C) 1 := by
  let := invertibleOfIsUnitDet D hD
  have := fromBlocks_eq_of_invertible₂₂ A B C D
  rwa [invOf_eq_nonsing_inv] at this

/-- §2.B. `det H = det D · det (A - B D⁻¹ C)` (Mathlib's `Matrix.det_fromBlocks₂₂`). -/
theorem det_schur (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hD : IsUnit D.det) :
    (fromBlocks A B C D).det = D.det * (fs A B C D).det := by
  let := invertibleOfIsUnitDet D hD
  have := det_fromBlocks₂₂ A B C D
  rwa [invOf_eq_nonsing_inv] at this

/-- §2.C, Theorem 11.1 for matrices, at the point `0`: if the block `D` is invertible, `H` has a
nonzero kernel vector exactly when its Feshbach–Schur map has one. -/
theorem feshbach_zero (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hD : IsUnit D.det) :
    (∃ ψ ≠ 0, fromBlocks A B C D *ᵥ ψ = 0) ↔ ∃ φ ≠ 0, fs A B C D *ᵥ φ = 0 := by
  rw [exists_mulVec_eq_zero_iff, exists_mulVec_eq_zero_iff, det_schur A B C D hD]
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left hD.ne_zero
  · intro h
    rw [h, mul_zero]

omit [Fintype m] [Fintype n] in
/-- The block form of `H - λ`. -/
theorem fromBlocks_sub_smul (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (lam : K) :
    fromBlocks A B C D - lam • (1 : Matrix (m ⊕ n) (m ⊕ n) K) =
      fromBlocks (A - lam • 1) B C (D - lam • 1) := by
  rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp [sub_eq_add_neg]

/-- §2.C, the theorem as it is used: if `D - λ` is invertible, then `λ` is an eigenvalue of the
block matrix `H` exactly when `det (A - λ - B (D - λ)⁻¹ C) = 0`, in every finite dimension. -/
theorem feshbach_isospectral (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (lam : K) (hD : IsUnit (D - lam • 1).det) :
    (∃ ψ ≠ 0, fromBlocks A B C D *ᵥ ψ = lam • ψ) ↔
      (fs (A - lam • 1) B C (D - lam • 1)).det = 0 := by
  have h1 : ∀ ψ : m ⊕ n → K, fromBlocks A B C D *ᵥ ψ = lam • ψ ↔
      (fromBlocks A B C D - lam • (1 : Matrix (m ⊕ n) (m ⊕ n) K)) *ᵥ ψ = 0 := by
    intro ψ
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  simp_rw [h1]
  rw [fromBlocks_sub_smul, feshbach_zero _ _ _ _ hD, exists_mulVec_eq_zero_iff]

omit [DecidableEq m] in
/-- §2.C, the map `Q`: if `F_P(H) φ = 0`, then `ψ = (φ, -D⁻¹ C φ)` satisfies `H ψ = 0`. -/
theorem feshbach_kernel (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hD : IsUnit D.det) (φ : m → K) (h : fs A B C D *ᵥ φ = 0) :
    fromBlocks A B C D *ᵥ Sum.elim φ (-(D⁻¹ *ᵥ (C *ᵥ φ))) = 0 := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h1 : A *ᵥ φ + B *ᵥ (-(D⁻¹ *ᵥ (C *ᵥ φ))) = 0 := by
    rw [← h, fs, sub_mulVec, mulVec_neg, ← sub_eq_add_neg, ← mulVec_mulVec, ← mulVec_mulVec]
  have h2 : C *ᵥ φ + D *ᵥ (-(D⁻¹ *ᵥ (C *ᵥ φ))) = 0 := by
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv D hD, one_mulVec, add_neg_cancel]
  rw [h1, h2]
  ext i
  cases i <;> rfl

omit [DecidableEq m] in
/-- §2.C, the converse: if `H ψ = 0` with `ψ = (u, v)`, then `v = -D⁻¹ C u` (so `ψ = Q P ψ`)
and `F_P(H) u = 0`. -/
theorem feshbach_kernel_converse (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hD : IsUnit D.det) (u : m → K) (v : n → K)
    (h : fromBlocks A B C D *ᵥ Sum.elim u v = 0) :
    v = -(D⁻¹ *ᵥ (C *ᵥ u)) ∧ fs A B C D *ᵥ u = 0 := by
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  have h1 : A *ᵥ u + B *ᵥ v = 0 := by
    ext i
    simpa using congrFun h (Sum.inl i)
  have h2 : C *ᵥ u + D *ᵥ v = 0 := by
    ext i
    simpa using congrFun h (Sum.inr i)
  have hv : v = -(D⁻¹ *ᵥ (C *ᵥ u)) := by
    have h3 : D⁻¹ *ᵥ (C *ᵥ u + D *ᵥ v) = 0 := by rw [h2, mulVec_zero]
    rw [mulVec_add, mulVec_mulVec _ D⁻¹ D, nonsing_inv_mul D hD, one_mulVec] at h3
    exact eq_neg_of_add_eq_zero_right h3
  refine ⟨hv, ?_⟩
  rw [fs, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← h1, hv, mulVec_neg]
  abel

omit [DecidableEq m] in
/-- §2.C. A kernel vector of `H` with vanishing `P`-component vanishes: `P ψ ≠ 0` for `ψ ≠ 0`. -/
theorem feshbach_component_ne_zero (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hD : IsUnit D.det) (u : m → K) (v : n → K)
    (h : fromBlocks A B C D *ᵥ Sum.elim u v = 0) (hu : u = 0) : v = 0 := by
  rw [(feshbach_kernel_converse A B C D hD u v h).1, hu, mulVec_zero, mulVec_zero, neg_zero]

/-- §2.G. The three identities of the proof, `H Q = P F_P(H)`, `Q^# H = F_P(H) P` and
`1 = Q P + R H`, with `P = (1, 0; 0, 0)`, `Q = (1, 0; -D⁻¹ C, 0)`, `Q^# = (1, -B D⁻¹; 0, 0)`,
`R = (0, 0; 0, D⁻¹)` and `F_P(H)` padded with zeros. -/
theorem fs_identities (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hD : IsUnit D.det) :
    fromBlocks A B C D * fromBlocks 1 0 (-(D⁻¹ * C)) 0
        = fromBlocks 1 0 0 0 * fromBlocks (fs A B C D) 0 0 (0 : Matrix n n K)
      ∧ fromBlocks 1 (-(B * D⁻¹)) 0 0 * fromBlocks A B C D
        = fromBlocks (fs A B C D) 0 0 (0 : Matrix n n K) * fromBlocks 1 0 0 0
      ∧ (1 : Matrix (m ⊕ n) (m ⊕ n) K)
        = fromBlocks 1 0 (-(D⁻¹ * C)) 0 * fromBlocks 1 0 0 0
          + fromBlocks 0 0 0 D⁻¹ * fromBlocks A B C D := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [fromBlocks_multiply, fs, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, add_zero, Matrix.mul_neg, ← Matrix.mul_assoc, mul_nonsing_inv D hD,
      add_neg_cancel, sub_eq_add_neg]
  · simp only [fromBlocks_multiply, fs, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, add_zero, Matrix.neg_mul, Matrix.mul_assoc, nonsing_inv_mul D hD,
      add_neg_cancel, sub_eq_add_neg]
  · simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, nonsing_inv_mul D hD, fromBlocks_add, neg_add_cancel, fromBlocks_one]

/-- §2.G. The inverse of a block matrix, `H⁻¹ = R + Q S⁻¹ Q^#` written in blocks
(Mathlib's `Matrix.invOf_fromBlocks₂₂_eq`). -/
theorem fs_inverse (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hD : IsUnit D.det) (hS : IsUnit (fs A B C D).det) :
    (fromBlocks A B C D)⁻¹ =
      fromBlocks (fs A B C D)⁻¹ (-((fs A B C D)⁻¹ * B * D⁻¹))
        (-(D⁻¹ * C * (fs A B C D)⁻¹)) (D⁻¹ + D⁻¹ * C * (fs A B C D)⁻¹ * B * D⁻¹) := by
  let := invertibleOfIsUnitDet D hD
  have hS' : IsUnit (A - B * ⅟D * C).det := by rwa [invOf_eq_nonsing_inv]
  let := invertibleOfIsUnitDet _ hS'
  let := fromBlocks₂₂Invertible A B C D
  have := invOf_fromBlocks₂₂_eq A B C D
  simp only [invOf_eq_nonsing_inv] at this
  exact this

/-- §2.G. `F_P(H)⁻¹ = P H⁻¹ P`: the upper left block of `H⁻¹` is the inverse of the
Feshbach–Schur map. -/
theorem fs_inverse_corner (A : Matrix m m K) (B : Matrix m n K) (C : Matrix n m K)
    (D : Matrix n n K) (hD : IsUnit D.det) (hS : IsUnit (fs A B C D).det) :
    (fromBlocks A B C D)⁻¹.toBlocks₁₁ = (fs A B C D)⁻¹ := by
  rw [fs_inverse A B C D hD hS, toBlocks_fromBlocks₁₁]

omit [Fintype m] in
/-- §2.D. With `P H₀ = λ₀ P`, the blocks of `H_κ - λ` are `λ₀ - λ + κ W_P`, `κ P W P̄`,
`κ P̄ W P`, and the Feshbach–Schur map is `λ₀ - λ + κ W_P - κ² U(λ)`, where
`U(λ) = W₁₂ (D₀ + κ W₂₂ - λ)⁻¹ W₂₁` is the level shift matrix. -/
theorem level_shift_form (W11 : Matrix m m K) (W12 : Matrix m n K) (W21 : Matrix n m K)
    (W22 D0 : Matrix n n K) (lam0 lam kap : K) :
    fs (lam0 • 1 + kap • W11 - lam • 1) (kap • W12) (kap • W21) (D0 + kap • W22 - lam • 1)
      = (lam0 - lam) • 1 + kap • W11
        - kap ^ 2 • (W12 * (D0 + kap • W22 - lam • 1)⁻¹ * W21) := by
  simp only [fs, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_smul, pow_two]
  abel

end Block

/-- §2.C. Self-adjointness is transmitted: the Feshbach–Schur map of a Hermitian block matrix
with an invertible Hermitian block `D` is Hermitian (from Mathlib's
`Matrix.IsHermitian.fromBlocks₂₂`). -/
theorem feshbach_hermitian {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix m n ℂ) (D : Matrix n n ℂ) (hD : D.IsHermitian)
    (hDu : IsUnit D.det) (hH : (fromBlocks A B Bᴴ D).IsHermitian) :
    (fs A B Bᴴ D).IsHermitian := by
  let := invertibleOfIsUnitDet D hDu
  exact (IsHermitian.fromBlocks₂₂ A B hD).mp hH

/-! ## §2.B: the warm-up, two by two and three by three -/

/-- §2.B. For the matrix with rows `(a, b)`, `(b, d)` and `λ ≠ d`:
`det (H - λ) = (d - λ) F_P(H - λ)` with `F_P(H - λ) = a - λ - b²/(d - λ)`. -/
theorem schur_two (a b d lam : ℝ) (h : lam ≠ d) :
    (!![a, b; b, d] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
      = (d - lam) * (a - lam - b ^ 2 / (d - lam)) := by
  have h' : d - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [Matrix.det_fin_two]
  simp
  field_simp

/-- §2.B. No eigenvalue is lost except possibly `λ = d`: for `λ ≠ d`, `det (H - λ) = 0` exactly
when `F_P(H - λ) = 0`. -/
theorem schur_two_iff (a b d lam : ℝ) (h : lam ≠ d) :
    (!![a, b; b, d] - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0
      ↔ a - lam - b ^ 2 / (d - lam) = 0 := by
  have h' : d - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  rw [schur_two a b d lam h, mul_eq_zero]
  exact ⟨fun h1 => h1.resolve_left h', Or.inr⟩

/-- §2.B. The eigenvector is rebuilt as `ψ = (1, -b/(d - λ))`: if `F_P(H - λ) = 0`, then
`H ψ = λ ψ`. -/
theorem eigenvector_two (a b d lam : ℝ) (h : lam ≠ d) (hF : a - lam - b ^ 2 / (d - lam) = 0) :
    !![a, b; b, d] *ᵥ ![1, -(b / (d - lam))] = lam • ![1, -(b / (d - lam))] := by
  have h' : d - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have h1 : a - lam = b ^ 2 / (d - lam) := by linarith
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [show a = lam + b ^ 2 / (d - lam) by linarith]
    field_simp
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp
    ring

/-- §2.B, the numbers `a = 0`, `d = 1`, `b = 0.1`: the lower eigenvalue `λ₋ = (1 - √1.04)/2`
solves `λ² - λ - 0.01 = 0` and lies between `-0.00990196` and `-0.00990195`. -/
theorem lower_eigenvalue :
    ((1 - √1.04) / 2) ^ 2 - (1 - √1.04) / 2 - 0.01 = 0
      ∧ -0.00990196 < (1 - √1.04) / 2 ∧ (1 - √1.04) / 2 < -0.00990195 := by
  have h : √1.04 * √1.04 = 1.04 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √1.04 := Real.sqrt_nonneg _
  refine ⟨by nlinarith, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- §2.B. The fixed-point iteration `λ ↦ -b²/(d - λ)` with `b = 0.1`, `d = 1` from `0`:
`-1/100`, `-1/101`, `-101/10200`, `-102/10301`, in decimals `-0.01`, `-0.0099010`, `-0.0099020`,
`-0.00990195`. -/
theorem fixed_point_iterates :
    (-(0.1 : ℝ) ^ 2 / (1 - 0) = -1 / 100)
      ∧ (-(0.1 : ℝ) ^ 2 / (1 - -1 / 100) = -1 / 101)
      ∧ (-(0.1 : ℝ) ^ 2 / (1 - -1 / 101) = -101 / 10200)
      ∧ (-(0.1 : ℝ) ^ 2 / (1 - -101 / 10200) = -102 / 10301)
      ∧ |(-1 : ℝ) / 101 - -0.0099010| < 1e-7 ∧ |(-101 : ℝ) / 10200 - -0.0099020| < 1e-7
      ∧ |(-102 : ℝ) / 10301 - -0.00990195| < 1e-8 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    rw [abs_lt] <;> constructor <;> norm_num

/-- §2.B, §2.D. The iteration is a contraction: for `x, y ≤ a < d` the map `g(λ) = -b²/(d - λ)`
satisfies `|g(x) - g(y)| ≤ b²/(d - a)² · |x - y|`; with `b = 0.1`, `d = 1`, `a = 0` the factor
is `1/100`. -/
theorem fixed_point_contraction (a b d x y : ℝ) (had : a < d) (hx : x ≤ a) (hy : y ≤ a) :
    |-b ^ 2 / (d - x) - -b ^ 2 / (d - y)| ≤ b ^ 2 / (d - a) ^ 2 * |x - y| := by
  have h1 : 0 < d - a := by linarith
  have hx' : d - a ≤ d - x := by linarith
  have hy' : d - a ≤ d - y := by linarith
  have hx0 : 0 < d - x := by linarith
  have hy0 : 0 < d - y := by linarith
  have e : -b ^ 2 / (d - x) - -b ^ 2 / (d - y) = b ^ 2 / ((d - x) * (d - y)) * (y - x) := by
    field_simp
    ring
  rw [e, abs_mul, abs_sub_comm y x, abs_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  nlinarith

/-- §2.D. Second-order perturbation theory for the matrix with rows `(a, b)`, `(b, d)`, `a < d`:
the lower eigenvalue `λ₋ = (a + d - √((d - a)² + 4b²))/2` is a root of the characteristic
polynomial, lies below `a` (level repulsion), and differs from `a - b²/(d - a)` by at most
`b⁴/(d - a)³`. -/
theorem second_order_two (a b d : ℝ) (had : a < d) :
    let lam := (a + d - √((d - a) ^ 2 + 4 * b ^ 2)) / 2
    (lam ^ 2 - (a + d) * lam + (a * d - b ^ 2) = 0) ∧ lam ≤ a
      ∧ 0 ≤ lam - (a - b ^ 2 / (d - a)) ∧ lam - (a - b ^ 2 / (d - a)) ≤ b ^ 4 / (d - a) ^ 3 := by
  intro lam
  have hg : 0 < d - a := by linarith
  set s := √((d - a) ^ 2 + 4 * b ^ 2) with hs
  have hss : s * s = (d - a) ^ 2 + 4 * b ^ 2 := Real.mul_self_sqrt (by positivity)
  have hsg : d - a ≤ s := by
    rw [hs]
    apply Real.le_sqrt_of_sq_le
    nlinarith [sq_nonneg b]
  have hlam : lam = (a + d - s) / 2 := rfl
  have e : lam - (a - b ^ 2 / (d - a)) = 4 * b ^ 4 / ((d - a) * (d - a + s) ^ 2) := by
    rw [hlam]
    have hs0 : d - a + s ≠ 0 := by positivity
    field_simp
    nlinarith [hss]
  refine ⟨by rw [hlam]; nlinarith, by rw [hlam]; linarith, ?_, ?_⟩
  · rw [e]
    positivity
  · rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 4 * (d - a) ^ 2 ≤ (d - a + s) ^ 2 := by nlinarith
    have hb : 0 ≤ b ^ 4 * (d - a) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h4 hb]

/-- §2.D, the numbers of the sanity check: with `a = 0`, `d = 1`, `b = 0.1` the second-order
value is `-0.01`, and the exact eigenvalue is within `b⁴/(d - a)³ = 0.0001` of it. -/
theorem second_order_numbers :
    (0 - (0.1 : ℝ) ^ 2 / (1 - 0) = -0.01) ∧ ((0.1 : ℝ) ^ 4 / (1 - 0) ^ 3 = 0.0001)
      ∧ |(1 - √1.04) / 2 - -0.01| ≤ 0.0001 := by
  obtain ⟨-, h1, h2⟩ := lower_eigenvalue
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-- §2.D. The first order is the diagonal matrix element: for the family with rows
`(a + κ p, κ w)`, `(κ w, d + κ q)` and `a < d`, the lower eigenvalue has the derivative `p` at
`κ = 0` (Hellmann–Feynman for a two by two family). -/
theorem first_order_two (a d p q w : ℝ) (had : a < d) :
    HasDerivAt (fun κ : ℝ => ((a + κ * p) + (d + κ * q)
      - √(((d + κ * q) - (a + κ * p)) ^ 2 + 4 * (κ * w) ^ 2)) / 2) p 0 := by
  have hg : 0 < d - a := by linarith
  have h1 : HasDerivAt (fun κ : ℝ => ((d + κ * q) - (a + κ * p)) ^ 2 + 4 * (κ * w) ^ 2)
      (2 * (d - a) * (q - p)) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).mul_const q).const_add d).sub
      (((hasDerivAt_id (0 : ℝ)).mul_const p).const_add a)).pow 2 |>.add
      ((((hasDerivAt_id (0 : ℝ)).mul_const w).pow 2).const_mul 4)
    refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun κ => ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    · simp
  have hne : ((d + 0 * q) - (a + 0 * p)) ^ 2 + 4 * ((0 : ℝ) * w) ^ 2 ≠ 0 := by
    simp
    exact hg.ne'
  have h2 := h1.sqrt hne
  have hsq : √(((d + 0 * q) - (a + 0 * p)) ^ 2 + 4 * ((0 : ℝ) * w) ^ 2) = d - a := by
    simp
    exact Real.sqrt_sq hg.le
  rw [hsq] at h2
  have h3 := (((((hasDerivAt_id (0 : ℝ)).mul_const p).const_add a).add
    (((hasDerivAt_id (0 : ℝ)).mul_const q).const_add d)).sub h2).div_const 2
  convert h3 using 1
  simp
  field_simp
  ring

/-- §2.D. The algebraic step of the first-order formula in every dimension: if `A` is symmetric,
`A v = λ v`, and the derivatives satisfy `A' v + A v' = λ' v + λ v'`, then
`⟨v, A' v⟩ = λ' ⟨v, v⟩`. -/
theorem hellmann_feynman_step {n : Type*} [Fintype n] (A A' : Matrix n n ℝ) (v v' : n → ℝ)
    (lam lam' : ℝ) (hA : Aᵀ = A) (hv : A *ᵥ v = lam • v)
    (hd : A' *ᵥ v + A *ᵥ v' = lam' • v + lam • v') :
    v ⬝ᵥ (A' *ᵥ v) = lam' * (v ⬝ᵥ v) := by
  have h1 : v ⬝ᵥ (A *ᵥ v') = lam * (v ⬝ᵥ v') := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, hv, smul_dotProduct, smul_eq_mul]
  have h2 := congrArg (fun u => v ⬝ᵥ u) hd
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul] at h2
  linarith

/-- §2.B, a three by three instance: `H` with rows `(1, 1, 1)`, `(1, 2, 0)`, `(1, 0, 2)` and `P`
on the first coordinate. `F_P(H - λ) = 1 - λ - 2/(2 - λ)` vanishes at `λ = 0` and `λ = 3`, the
rebuilt vectors `(1, -1/(2 - λ), -1/(2 - λ))` are eigenvectors, and the one eigenvalue the map
does not see is `λ = 2`, where the block `D - λ` is not invertible and the eigenvector `(0, 1, -1)`
has no `P`-component. -/
theorem example_three :
    ((1 : ℝ) - 0 - 2 / (2 - 0) = 0) ∧ ((1 : ℝ) - 3 - 2 / (2 - 3) = 0)
      ∧ (!![1, 1, 1; 1, 2, 0; 1, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, -1 / 2, -1 / 2]
          = (0 : ℝ) • ![1, -1 / 2, -1 / 2]
      ∧ (!![1, 1, 1; 1, 2, 0; 1, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![1, 1, 1]
          = (3 : ℝ) • ![1, 1, 1]
      ∧ (!![1, 1, 1; 1, 2, 0; 1, 0, 2] : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 1, -1]
          = (2 : ℝ) • ![0, 1, -1] := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
  · ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- §2.B, the same instance through the general theorem: the Feshbach–Schur map of the blocks of
`H - λ` is the one by one matrix `1 - λ - 2/(2 - λ)`, for `λ ≠ 2`. -/
theorem example_three_fs (lam : ℝ) (h : lam ≠ 2) :
    fs (!![1 - lam] : Matrix (Fin 1) (Fin 1) ℝ) !![1, 1] !![1; 1] (!![2 - lam, 0; 0, 2 - lam])
      = !![1 - lam - 2 / (2 - lam)] := by
  have h' : 2 - lam ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hD : (!![2 - lam, 0; 0, 2 - lam] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹
      = !![(2 - lam)⁻¹, 0; 0, (2 - lam)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h']
  rw [fs, hD]
  ext i j
  fin_cases i
  fin_cases j
  simp
  field_simp
  ring_nf

/-- §2.G. In the two by two case `(H⁻¹)₁₁ = d/(a d - b²) = (a - b²/d)⁻¹`. -/
theorem inverse_corner_two (a b d : ℝ) (hd : d ≠ 0) (hdet : a * d - b ^ 2 ≠ 0) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ 0 0 = d / (a * d - b ^ 2)
      ∧ d / (a * d - b ^ 2) = (a - b ^ 2 / d)⁻¹ := by
  have h1 : (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).det = a * d - b ^ 2 := by
    rw [Matrix.det_fin_two]
    simp
    ring
  constructor
  · rw [Matrix.inv_def, h1, Matrix.adjugate_fin_two]
    simp [Ring.inverse_eq_inv']
    field_simp
  · have : a - b ^ 2 / d ≠ 0 := by
      intro h
      apply hdet
      field_simp at h
      linarith
    field_simp

/-- §2.G. The semigroup property `F_{P₁} ∘ F_{P₂} = F_{P₁P₂}` on a three by three matrix with
rows `(a, b, c)`, `(b', d, e)`, `(c', f, g)`: eliminating the third coordinate and then the second
gives the same number as eliminating the lower two by two block at once (written with the inverse
of that block, of determinant `d g - e f`). -/
theorem semigroup_three (a b c b' d e c' f g : ℝ) (hg : g ≠ 0) (hdet : d * g - e * f ≠ 0) :
    (a - c * c' / g) - (b - c * f / g) * (b' - e * c' / g) / (d - e * f / g)
      = a - (b * (g * b' - e * c') + c * (d * c' - f * b')) / (d * g - e * f) := by
  have h3 : g * d - f * e ≠ 0 := by
    rw [mul_comm g d, mul_comm f e]
    exact hdet
  rw [show d - e * f / g = (d * g - e * f) / g by field_simp]
  field_simp
  ring

/-! ## §2.D: the level shift, the resolvent and the Neumann series -/

/-- §2.D. The sum over bound states is a Schur complement: for a matrix whose complement block is
diagonal with entries `d_j ≠ λ`, the Feshbach–Schur map onto one state is
`a - λ - ∑_j b_j c_j/(d_j - λ)`. -/
theorem arrowhead_schur {n : Type*} [Fintype n] [DecidableEq n] (a lam : ℝ) (b c d : n → ℝ)
    (hd : ∀ j, d j ≠ lam) :
    fs (!![a - lam] : Matrix (Fin 1) (Fin 1) ℝ) (Matrix.of fun _ j => b j)
        (Matrix.of fun j _ => c j) (diagonal fun j => d j - lam)
      = !![a - lam - ∑ j, b j * c j / (d j - lam)] := by
  have hD : (diagonal fun j => d j - lam)⁻¹ = diagonal fun j => (d j - lam)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext j
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (hd j))
  rw [fs, hD]
  ext i j
  fin_cases i
  fin_cases j
  rw [Matrix.sub_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  simp only [div_eq_mul_inv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Fin.zero_eta, Fin.isValue]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

/-- §2.D. For a ground state every denominator `λ_j - λ₀` is positive, so the term of second
order, `-κ² ∑_j |w_j|²/(λ_j - λ₀)`, is not positive. -/
theorem second_order_lowers {n : Type*} [Fintype n] (kap lam0 : ℝ) (lam w : n → ℝ)
    (h : ∀ j, lam0 < lam j) : -kap ^ 2 * ∑ j, w j ^ 2 / (lam j - lam0) ≤ 0 := by
  have h1 : 0 ≤ ∑ j, w j ^ 2 / (lam j - lam0) :=
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (sub_nonneg.mpr (h j).le)
  nlinarith [sq_nonneg kap]

/-- §2.D. The resolvent identity behind `R̄(λ) = R̄₀ + O(|κ| + |λ - λ₀|)`, in any ring: if `R₀` is
a left inverse of `D₀` and `R` a right inverse of `D₀ + E`, then `R = R₀ - R₀ E R`. -/
theorem resolvent_identity {R : Type*} [Ring R] (D0 E R0 Rr : R) (h0 : R0 * D0 = 1)
    (h : (D0 + E) * Rr = 1) : Rr = R0 - R0 * E * Rr := by
  have h1 : R0 * ((D0 + E) * Rr) = R0 := by rw [h, mul_one]
  rw [← mul_assoc, mul_add, h0, add_mul, one_mul] at h1
  exact eq_sub_of_add_eq h1

/-- §0, §2.D. The Neumann series in a complete normed ring (Mathlib's `geom_series_mul_neg` and
`mul_neg_geom_series`): for `‖x‖ < 1`, the sum `∑ xⁿ` is a two-sided inverse of `1 - x`. -/
theorem neumann_series {R : Type*} [NormedRing R] [CompleteSpace R] (x : R) (h : ‖x‖ < 1) :
    (∑' i : ℕ, x ^ i) * (1 - x) = 1 ∧ (1 - x) * ∑' i : ℕ, x ^ i = 1 :=
  ⟨geom_series_mul_neg x h, mul_neg_geom_series x h⟩

/-- §2.D. The size of the Neumann series: `‖∑ xⁿ‖ ≤ ‖1‖ - 1 + (1 - ‖x‖)⁻¹` (Mathlib's
`tsum_geometric_le_of_norm_lt_one`). -/
theorem neumann_bound {R : Type*} [NormedRing R] [CompleteSpace R] (x : R) (h : ‖x‖ < 1) :
    ‖∑' i : ℕ, x ^ i‖ ≤ ‖(1 : R)‖ - 1 + (1 - ‖x‖)⁻¹ :=
  tsum_geometric_le_of_norm_lt_one x h

/-- §2.D, the case (ii) of hypothesis (11.12): if the complement block satisfies `D ≥ λ₁ > λ`
as a quadratic form (real symmetric case), then `D - λ` has no kernel, hence is invertible. -/
theorem gap_invertible {n : Type*} [Fintype n] [DecidableEq n] (D : Matrix n n ℝ) (lam lam1 : ℝ)
    (hgap : lam < lam1) (hD : ∀ v : n → ℝ, lam1 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (D *ᵥ v)) :
    IsUnit (D - lam • 1).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv, hDv⟩ := (exists_mulVec_eq_zero_iff).mpr h0
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hDv
  have h1 := hD v
  rw [hDv, dotProduct_smul, smul_eq_mul] at h1
  have hpos : 0 < v ⬝ᵥ v := by
    have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hv
  nlinarith

/-! ## §1: existence of atoms -/

open Real in
/-- §1.B, the sanity check on hydrogen in atomic units: `u(r) = e^{-r}` has `u' = -e^{-r}`,
`u'' = e^{-r}`, and satisfies the radial equation `-(u'' + 2u'/r)/2 - u/r = -u/2`, so the
ground energy is `-1/2` (the case `n = 1` of `-me⁴/(2ħ²n²)`). -/
theorem hydrogen_ground (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => exp (-r)) (-exp (-r)) r
      ∧ HasDerivAt (fun r : ℝ => -exp (-r)) (exp (-r)) r
      ∧ -(exp (-r) + 2 * -exp (-r) / r) / 2 - exp (-r) / r = -exp (-r) / 2 := by
  have h1 : HasDerivAt (fun r : ℝ => exp (-r)) (-exp (-r)) r := by
    have := (hasDerivAt_id' r).neg.exp
    simpa using this
  refine ⟨h1, ?_, ?_⟩
  · have h2 := h1.neg
    rw [neg_neg] at h2
    exact h2
  · field_simp
    ring

/-- §1.C. The lower bound from Hardy's inequality, the scalar step: for `r > 0`,
`ħ²/(8mr²) - c/r ≥ -2mc²/ħ²` (with `c = Ze²`). -/
theorem hardy_coulomb_min (hbar m c r : ℝ) (hh : 0 < hbar) (hm : 0 < m) (hr : 0 < r) :
    -(2 * m * c ^ 2 / hbar ^ 2) ≤ hbar ^ 2 / (8 * m * r ^ 2) - c / r := by
  have e : hbar ^ 2 / (8 * m * r ^ 2) - c / r + 2 * m * c ^ 2 / hbar ^ 2
      = (hbar ^ 2 - 4 * m * c * r) ^ 2 / (8 * m * r ^ 2 * hbar ^ 2) := by
    field_simp
    ring
  have h : 0 ≤ (hbar ^ 2 - 4 * m * c * r) ^ 2 / (8 * m * r ^ 2 * hbar ^ 2) := by positivity
  linarith

/-- §1.C. The bound is attained at `r = ħ²/(4mc)`, and the constant is four times the true
hydrogen-like ground energy `mc²/(2ħ²)`: the bound is not sharp. -/
theorem hardy_coulomb_attained (hbar m c : ℝ) (hh : 0 < hbar) (hm : 0 < m) (hc : 0 < c) :
    hbar ^ 2 / (8 * m * (hbar ^ 2 / (4 * m * c)) ^ 2) - c / (hbar ^ 2 / (4 * m * c))
        = -(2 * m * c ^ 2 / hbar ^ 2)
      ∧ 2 * m * c ^ 2 / hbar ^ 2 = 4 * (m * c ^ 2 / (2 * hbar ^ 2)) := by
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-- §1.D. The heuristic of the HVZ theorem: the energies `Σ + |k|²/(2m)` of the ion in its ground
state plus a free electron sweep out exactly `[Σ, ∞)`. -/
theorem threshold_sweep (Sig m : ℝ) (hm : 0 < m) :
    Set.range (fun k : ℝ => Sig + k ^ 2 / (2 * m)) = Set.Ici Sig := by
  ext E
  simp only [Set.mem_range, Set.mem_Ici]
  constructor
  · rintro ⟨k, rfl⟩
    have : 0 ≤ k ^ 2 / (2 * m) := by positivity
    linarith
  · intro h
    refine ⟨√(2 * m * (E - Sig)), ?_⟩
    rw [Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr h))]
    field_simp
    ring

/-- §1.D, helium: the ion He⁺ is hydrogen-like with `Z = 2`, so its ground energy is
`4 · (-13.6 eV) = -54.4 eV`; from the ground energy `-79.0 eV` of helium the ionization costs
`24.6 eV`. -/
theorem helium_threshold :
    ((2 : ℝ) ^ 2 * -13.6 = -54.4) ∧ ((-54.4 : ℝ) - -79.0 = 24.6) ∧ ((-79.0 : ℝ) < -54.4) := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- §1.D, §1.F. Helium lies below its threshold, by a trial function: for the product of two
orbitals `e^{-ζ r}` the energy in hartrees is `ζ² - 4ζ + 5ζ/8` (the three integrals are quoted, not
checked here); its minimum is `-(27/16)²` at `ζ = 27/16`, which is below the threshold `-2`, and in
electronvolts (hartree `27.2114 eV`) it is between `-77.5` and `-77.4`. -/
theorem helium_trial :
    (∀ z : ℝ, -(27 / 16 : ℝ) ^ 2 ≤ z ^ 2 - 4 * z + 5 / 8 * z)
      ∧ ((27 / 16 : ℝ) ^ 2 - 4 * (27 / 16) + 5 / 8 * (27 / 16) = -(27 / 16) ^ 2)
      ∧ (-(27 / 16 : ℝ) ^ 2 < -2)
      ∧ (-77.5 < -(27 / 16 : ℝ) ^ 2 * 27.2114) ∧ (-(27 / 16 : ℝ) ^ 2 * 27.2114 < -77.4) := by
  refine ⟨fun z => ?_, by norm_num, by norm_num, by norm_num, by norm_num⟩
  nlinarith [sq_nonneg (z - 27 / 16)]

/-- §1.D. The IMS localization formula as an identity in any ring: if `∑ j_a² = 1`, then
`2H = 2 ∑ j_a H j_a + ∑ [j_a, [j_a, H]]`. -/
theorem ims_ring {R ι : Type*} [Ring R] (s : Finset ι) (j : ι → R) (H : R)
    (h : ∑ a ∈ s, j a * j a = 1) :
    2 • H = 2 • ∑ a ∈ s, j a * H * j a
      + ∑ a ∈ s, (j a * (j a * H - H * j a) - (j a * H - H * j a) * j a) := by
  have e : ∀ a, j a * (j a * H - H * j a) - (j a * H - H * j a) * j a
      = j a * j a * H + H * (j a * j a) - 2 • (j a * H * j a) := by
    intro a
    noncomm_ring
  simp only [e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h, one_mul, mul_one, ← Finset.smul_sum]
  abel

/-- §1.D. The second derivative of a product `j f`, used in the localization formula:
`(j f)' = j' f + j f'` and `(j f)'' = j'' f + 2 j' f' + j f''`. -/
theorem product_second_derivative (j j' f f' : ℝ → ℝ) (j'' f'' x : ℝ)
    (hj : ∀ y, HasDerivAt j (j' y) y) (hj' : HasDerivAt j' j'' x)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' x) :
    (∀ y, HasDerivAt (fun y => j y * f y) (j' y * f y + j y * f' y) y)
      ∧ HasDerivAt (fun y => j' y * f y + j y * f' y)
        (j'' * f x + 2 * j' x * f' x + j x * f'') x := by
  refine ⟨fun y => (hj y).mul (hf y), ?_⟩
  have h := (hj'.mul (hf x)).add ((hj x).mul hf')
  convert h using 1
  ring

/-- §1.D. The IMS formula in one dimension, for `H = -d²/dx²`: if `∑ j_a(y)² = 1` for all `y`,
then at every point `-f'' = ∑ j_a · (-(j_a f)'') - (∑ j_a'²) f`, where
`(j_a f)'' = j_a'' f + 2 j_a' f' + j_a f''` (`product_second_derivative`). -/
theorem ims_one_dim {ι : Type*} (s : Finset ι) (j j' j'' : ι → ℝ → ℝ) (F F' F'' x : ℝ)
    (hj : ∀ a y, HasDerivAt (j a) (j' a y) y) (hj' : ∀ a, HasDerivAt (j' a) (j'' a x) x)
    (h1 : ∀ y, ∑ a ∈ s, j a y ^ 2 = 1) :
    -F'' = ∑ a ∈ s, j a x * (-(j'' a x * F + 2 * j' a x * F' + j a x * F''))
      - (∑ a ∈ s, j' a x ^ 2) * F := by
  have hA : ∀ y, ∑ a ∈ s, j a y * j' a y = 0 := by
    intro y
    have hd : HasDerivAt (fun y => ∑ a ∈ s, j a y ^ 2) (∑ a ∈ s, 2 * (j a y * j' a y)) y := by
      apply HasDerivAt.fun_sum
      intro a _
      have := (hj a y).pow 2
      convert this using 1
      simp
      ring
    have hc : HasDerivAt (fun y => ∑ a ∈ s, j a y ^ 2) 0 y := by
      rw [show (fun y => ∑ a ∈ s, j a y ^ 2) = fun _ => (1 : ℝ) from funext h1]
      exact hasDerivAt_const y 1
    have := hd.unique hc
    rw [← Finset.mul_sum] at this
    linarith
  have hB : ∑ a ∈ s, j' a x ^ 2 + ∑ a ∈ s, j a x * j'' a x = 0 := by
    have hd : HasDerivAt (fun y => ∑ a ∈ s, j a y * j' a y)
        (∑ a ∈ s, (j' a x * j' a x + j a x * j'' a x)) x := by
      apply HasDerivAt.fun_sum
      intro a _
      exact (hj a x).mul (hj' a)
    have hc : HasDerivAt (fun y => ∑ a ∈ s, j a y * j' a y) 0 x := by
      rw [show (fun y => ∑ a ∈ s, j a y * j' a y) = fun _ => (0 : ℝ) from funext hA]
      exact hasDerivAt_const x 0
    have := hd.unique hc
    rw [Finset.sum_add_distrib] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  have e : ∑ a ∈ s, j a x * (-(j'' a x * F + 2 * j' a x * F' + j a x * F''))
      = -F * ∑ a ∈ s, j a x * j'' a x - 2 * F' * ∑ a ∈ s, j a x * j' a x
        - F'' * ∑ a ∈ s, j a x ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e, h1 x, hA x]
  linear_combination F * hB

open Real in
/-- §1.D, an instance: `cos² + sin² = 1` is a partition of unity with `∑ j_a'² = 1`, so
`-f'' = cos · (-(cos f)'') + sin · (-(sin f)'') - f` at every point. -/
theorem ims_cos_sin (F F' F'' x : ℝ) :
    -F'' = cos x * (-(-cos x * F + 2 * -sin x * F' + cos x * F''))
      + sin x * (-(-sin x * F + 2 * cos x * F' + sin x * F'')) - F := by
  linear_combination (F'' - F) * (cos_sq_add_sin_sq x)

open Real in
/-- §1.E. Conjugation with an exponential weight in one dimension:
`(e^{-αy} f)' = e^{-αy}(f' - αf)`, `(e^{-αy} f)'' = e^{-αx}(f'' - 2αf' + α²f)`, hence
`e^{αx} (-(e^{-αy} f)'') = -f'' - α² f + 2α f'`: the weight lowers the energy by `α²` and adds an
antisymmetric term of first order. -/
theorem conjugation_one_dim (α : ℝ) (f f' : ℝ → ℝ) (f'' x : ℝ)
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : HasDerivAt f' f'' x) :
    (∀ y, HasDerivAt (fun y => exp (-(α * y)) * f y) (exp (-(α * y)) * (f' y - α * f y)) y)
      ∧ HasDerivAt (fun y => exp (-(α * y)) * (f' y - α * f y))
        (exp (-(α * x)) * (f'' - 2 * α * f' x + α ^ 2 * f x)) x
      ∧ exp (α * x) * (-(exp (-(α * x)) * (f'' - 2 * α * f' x + α ^ 2 * f x)))
        = -f'' - α ^ 2 * f x + 2 * α * f' x := by
  have he : ∀ y, HasDerivAt (fun y : ℝ => exp (-(α * y))) (exp (-(α * y)) * -α) y := by
    intro y
    have := ((hasDerivAt_id' y).const_mul α).neg.exp
    simpa using this
  refine ⟨fun y => ?_, ?_, ?_⟩
  · have h := (he y).mul (hf y)
    convert h using 1
    ring
  · have h := (he x).mul (hf'.sub ((hf x).const_mul α))
    convert h using 1
    simp only [Pi.sub_apply]
    ring
  · have h1 : exp (α * x) * exp (-(α * x)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination -(f'' - 2 * α * f' x + α ^ 2 * f x) * h1

/-- §1.E, the sanity check on hydrogen: with the binding energy `ħ²/(2ma₀²)`, the limit rate
`√(2m(Σ - E))/ħ` is `1/a₀`. -/
theorem decay_rate_hydrogen (hbar m a : ℝ) (hh : 0 < hbar) (hm : 0 < m) (ha : 0 < a) :
    √(2 * m * (hbar ^ 2 / (2 * m * a ^ 2))) / hbar = 1 / a := by
  have e : 2 * m * (hbar ^ 2 / (2 * m * a ^ 2)) = (hbar / a) ^ 2 := by
    field_simp
  rw [e, Real.sqrt_sq (by positivity)]
  field_simp

/-- A moment of the exponential: `∫₀^∞ tᵏ e^{-ct} dt = k!/c^{k+1}` for `c > 0` (from Mathlib's
`Real.integral_rpow_mul_exp_neg_mul_Ioi`). -/
theorem exp_moment (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-(c * t)) = (k.factorial : ℝ) / c ^ (k + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hc
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  have e : (1 / c) ^ ((k : ℝ) + 1) = 1 / c ^ (k + 1) := by
    rw [← Nat.cast_succ, Real.rpow_natCast, one_div, inv_pow, one_div]
  simp_rw [Real.rpow_natCast] at h
  rw [h, e]
  ring

/-- §1.E, the sanity check on hydrogen (`a₀ = 1`, `ψ = e^{-r}`): for `α < 1` the radial integral
`∫₀^∞ r² e^{-2r} e^{2αr} dr` is finite and equals `1/(4(1 - α)³)`. (That it diverges for `α ≥ 1`
is not checked here.) -/
theorem decay_integral (α : ℝ) (hα : α < 1) :
    ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (Real.exp (-(2 * r)) * Real.exp (2 * α * r))
      = 1 / (4 * (1 - α) ^ 3) := by
  have h := exp_moment 2 (2 * (1 - α)) (by linarith)
  have e : ∀ r : ℝ, r ^ 2 * (Real.exp (-(2 * r)) * Real.exp (2 * α * r))
      = r ^ 2 * Real.exp (-(2 * (1 - α) * r)) := by
    intro r
    rw [← Real.exp_add]
    congr 2
    ring
  simp_rw [e]
  rw [h]
  have : (1 - α) ≠ 0 := by linarith
  simp [Nat.factorial]
  field_simp
  ring

/-- §1.C, Hardy's inequality on one function, `ψ = e^{-r}` in three dimensions (radial integrals,
the common factor `4π` dropped): `∫ |ψ|²/|x|² = ∫₀^∞ e^{-2r} dr = 1/2`,
`∫ |∇ψ|² = ∫₀^∞ r² e^{-2r} dr = 1/4`, and `1/2 ≤ 4 · 1/4`. -/
theorem hardy_example :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 0 * Real.exp (-(2 * r)) = 1 / 2)
      ∧ (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * Real.exp (-(2 * r)) = 1 / 4)
      ∧ ((1 : ℝ) / 2 ≤ 4 * (1 / 4)) := by
  refine ⟨?_, ?_, by norm_num⟩
  · rw [exp_moment 0 2 (by norm_num)]
    norm_num
  · rw [exp_moment 2 2 (by norm_num)]
    norm_num [Nat.factorial]

/-- §1.E. For integers, `N < Z + 1` means `N ≤ Z`, and then the ion left behind has the positive
charge `Z - N + 1`. -/
theorem charge_condition (N Z : ℤ) : (N < Z + 1 ↔ N ≤ Z) ∧ (N < Z + 1 → 0 < Z - N + 1) := by
  constructor
  · exact Int.lt_add_one_iff
  · intro h
    linarith

/-- §0, §1.F. The competition that decides binding: for `T > 0`, the energy `T s² - V s` of a
trial function scaled by `s` is at least `-V²/(4T)`, with equality at `s = V/(2T)`. -/
theorem scaling_minimum (T V s : ℝ) (hT : 0 < T) :
    -(V ^ 2 / (4 * T)) ≤ T * s ^ 2 - V * s
      ∧ T * (V / (2 * T)) ^ 2 - V * (V / (2 * T)) = -(V ^ 2 / (4 * T)) := by
  constructor
  · have e : T * s ^ 2 - V * s + V ^ 2 / (4 * T) = (2 * T * s - V) ^ 2 / (4 * T) := by
      field_simp
      ring
    have : 0 ≤ (2 * T * s - V) ^ 2 / (4 * T) := by positivity
    linarith
  · field_simp
    ring

/-- §1.F, step 3: `c₂/n² - q c₁/n < 0` exactly when `n > c₂/(q c₁)`; the Coulomb tail wins for
large `n`. -/
theorem dilation_negative (c1 c2 q n : ℝ) (h1 : 0 < c1) (hq : 0 < q) (hn : 0 < n) :
    c2 / n ^ 2 - q * c1 / n < 0 ↔ c2 / (q * c1) < n := by
  have e : c2 / n ^ 2 - q * c1 / n = (c2 - q * c1 * n) / n ^ 2 := by
    field_simp
  rw [e, div_lt_iff₀ (by positivity), div_lt_iff₀ (by positivity), zero_mul]
  constructor <;> intro h <;> nlinarith

/-- §1.F, Newton's theorem for a thin shell of radius `R`: the mean of `1/|x - y|` over the
sphere `|y| = R`, written as an integral over the cosine `t` of the angle, is `1/max(|x|, R)`
(for `|x| = r ≠ R`). -/
theorem newton_shell (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (hne : r ≠ R) :
    (1 / 2) * ∫ t in (-1 : ℝ)..1, 1 / √(r ^ 2 + R ^ 2 - 2 * r * R * t) = 1 / max r R := by
  have hrR : 0 < r * R := mul_pos hr hR
  have key : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, 0 < r ^ 2 + R ^ 2 - 2 * r * R * t := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    have h0 : 0 < (r - R) ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne)))
    nlinarith [mul_nonneg hrR.le (sub_nonneg.mpr ht.2)]
  have hderiv : ∀ t ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun t => -√(r ^ 2 + R ^ 2 - 2 * r * R * t) / (r * R))
        (1 / √(r ^ 2 + R ^ 2 - 2 * r * R * t)) t := by
    intro t ht
    have hg : HasDerivAt (fun t => r ^ 2 + R ^ 2 - 2 * r * R * t) (-(2 * r * R)) t := by
      have := ((hasDerivAt_id' t).const_mul (2 * r * R)).const_sub (r ^ 2 + R ^ 2)
      simpa using this
    have h := ((hg.sqrt (key t ht).ne').neg).div_const (r * R)
    convert h using 1
    have hs : √(r ^ 2 + R ^ 2 - 2 * r * R * t) ≠ 0 := (Real.sqrt_pos.mpr (key t ht)).ne'
    field_simp
  have hint : IntervalIntegrable (fun t => 1 / √(r ^ 2 + R ^ 2 - 2 * r * R * t))
      MeasureTheory.volume (-1) 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact (Real.continuous_sqrt.comp (by fun_prop)).continuousOn
    · intro t ht
      exact (Real.sqrt_pos.mpr (key t ht)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [show r ^ 2 + R ^ 2 - 2 * r * R * 1 = (r - R) ^ 2 by ring,
    show r ^ 2 + R ^ 2 - 2 * r * R * -1 = (r + R) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs, abs_of_pos (add_pos hr hR)]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_neg (by linarith), max_eq_right h.le]
    field_simp
    ring
  · rw [abs_of_pos (by linarith), max_eq_left h.le]
    field_simp
    ring

/-- §1.F, step 6: a shell acts outside itself like a point charge and inside itself less than
that: its potential is at most `1/|x|`. -/
theorem newton_shell_le (r R : ℝ) (hr : 0 < r) (hR : 0 < R) (hne : r ≠ R) :
    (1 / 2) * ∫ t in (-1 : ℝ)..1, 1 / √(r ^ 2 + R ^ 2 - 2 * r * R * t) ≤ 1 / r := by
  rw [newton_shell r R hr hR hne]
  exact one_div_le_one_div_of_le hr (le_max_left r R)

/-- §1.F, step 6, screening: if the potential `I` of the unit cloud of the ion is at most `1/r`,
then the far electron feels `W = (N - 1) e² I - e² Z/r ≤ -(Z - N + 1) e²/r`. -/
theorem screening (N Z e I r : ℝ) (hN : 1 ≤ N) (hr : 0 < r) (hI : I ≤ 1 / r) :
    (N - 1) * e ^ 2 * I - e ^ 2 * Z / r ≤ -((Z - N + 1) * e ^ 2 / r) := by
  have h1 : (N - 1) * e ^ 2 * I ≤ (N - 1) * e ^ 2 * (1 / r) :=
    mul_le_mul_of_nonneg_left hI (mul_nonneg (by linarith) (sq_nonneg e))
  have e2 : -((Z - N + 1) * e ^ 2 / r) = (N - 1) * e ^ 2 * (1 / r) - e ^ 2 * Z / r := by
    field_simp
    ring
  linarith

/-- §1.F, Rydberg states: the spacing of the levels `E_n = Σ - 1/n²` is
`1/n² - 1/(n+1)² = (2n + 1)/(n²(n + 1)²)`, between `2/(n + 1)³` and `2/n³`. -/
theorem rydberg_spacing (n : ℝ) (hn : 0 < n) :
    1 / n ^ 2 - 1 / (n + 1) ^ 2 = (2 * n + 1) / (n ^ 2 * (n + 1) ^ 2)
      ∧ 2 / (n + 1) ^ 3 ≤ 1 / n ^ 2 - 1 / (n + 1) ^ 2
      ∧ 1 / n ^ 2 - 1 / (n + 1) ^ 2 ≤ 2 / n ^ 3 := by
  have e : 1 / n ^ 2 - 1 / (n + 1) ^ 2 = (2 * n + 1) / (n ^ 2 * (n + 1) ^ 2) := by
    field_simp
    ring
  refine ⟨e, ?_, ?_⟩
  · rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ (n + 1) ^ 2 * (3 * n + 1) := by positivity
    nlinarith
  · rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : 0 ≤ n ^ 2 * (n + 1) ^ 2 * (3 * n + 2) := by positivity
    nlinarith

/-! ### §1.F, step 5: the antisymmetrizer -/

section Antisym

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

/-- §1.F, step 5. The antisymmetrizer
`P^A Ψ(x) = (1/N!) ∑_π sign(π) Ψ(x_{π(1)}, …, x_{π(N)})` on functions of `N` points. -/
noncomputable def antisym (f : (ι → α) → ℂ) : (ι → α) → ℂ := fun x =>
  (1 / (Fintype.card (Equiv.Perm ι) : ℂ)) * ∑ π : Equiv.Perm ι, (Equiv.Perm.sign π : ℂ) * f (x ∘ π)

/-- §1.F, step 5. `P^A Ψ` is antisymmetric: permuting the points by `σ` multiplies it by the
sign of `σ`. -/
theorem antisym_perm (f : (ι → α) → ℂ) (σ : Equiv.Perm ι) (x : ι → α) :
    antisym f (x ∘ σ) = (Equiv.Perm.sign σ : ℂ) * antisym f x := by
  have hs : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have key : ∑ π : Equiv.Perm ι, ((Equiv.Perm.sign π : ℤ) : ℂ) * f ((x ∘ σ) ∘ π)
      = ((Equiv.Perm.sign σ : ℤ) : ℂ)
        * ∑ π : Equiv.Perm ι, ((Equiv.Perm.sign π : ℤ) : ℂ) * f (x ∘ π) := by
    rw [Finset.mul_sum]
    apply Fintype.sum_equiv (Equiv.mulLeft σ)
    intro π
    simp only [Equiv.coe_mulLeft, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul]
    have hx : (x ∘ σ) ∘ π = x ∘ ⇑(σ * π) := rfl
    rw [hx, ← mul_assoc, ← mul_assoc, hs, one_mul]
  unfold antisym
  rw [key]
  ring

/-- §1.F, step 5. The antisymmetrizer is a projection: `P^A P^A = P^A`. -/
theorem antisym_idem (f : (ι → α) → ℂ) : antisym (antisym f) = antisym f := by
  funext x
  have hN : (Fintype.card (Equiv.Perm ι) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hs : ∀ π : Equiv.Perm ι,
      ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
    intro π
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  have h0 : antisym (antisym f) x = (1 / (Fintype.card (Equiv.Perm ι) : ℂ))
      * ∑ π : Equiv.Perm ι, ((Equiv.Perm.sign π : ℤ) : ℂ) * antisym f (x ∘ π) := rfl
  rw [h0]
  simp only [antisym_perm, ← mul_assoc, hs, one_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

end Antisym

/-! ### §1.F: quasimodes -/

open scoped InnerProductSpace in
/-- §1.F, Rydberg states: `dist(E, σ(H)) ≤ ‖(H - E)φ‖/‖φ‖`, for a symmetric operator on a complex
inner product space of finite dimension: some eigenvalue `μ_i` satisfies
`|μ_i - E| ‖φ‖ ≤ ‖(H - E)φ‖`. -/
theorem quasimode {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (hn : Module.finrank ℂ E = n) (T : E →ₗ[ℂ] E)
    (hT : T.IsSymmetric) (c : ℝ) (v : E) (hv : v ≠ 0) :
    ∃ i : Fin n, |hT.eigenvalues hn i - c| * ‖v‖ ≤ ‖T v - (c : ℂ) • v‖ := by
  have hpos : 0 < n := by
    rw [← hn]
    exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨v, hv⟩
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ
    (fun k => |hT.eigenvalues hn k - c|) Finset.univ_nonempty
  refine ⟨i, ?_⟩
  have hcoef : ∀ k, ⟪hT.eigenvectorBasis hn k, T v - (c : ℂ) • v⟫_ℂ
      = ((hT.eigenvalues hn k - c : ℝ) : ℂ) * ⟪hT.eigenvectorBasis hn k, v⟫_ℂ := by
    intro k
    rw [inner_sub_right, inner_smul_right, ← hT (hT.eigenvectorBasis hn k) v,
      hT.apply_eigenvectorBasis, inner_smul_left]
    simp
    ring
  have h1 : ‖T v - (c : ℂ) • v‖ ^ 2
      = ∑ k, (hT.eigenvalues hn k - c) ^ 2 * ‖⟪hT.eigenvectorBasis hn k, v⟫_ℂ‖ ^ 2 := by
    rw [← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl
    intro k _
    rw [hcoef, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : (|hT.eigenvalues hn i - c| * ‖v‖) ^ 2 ≤ ‖T v - (c : ℂ) • v‖ ^ 2 := by
    rw [h1, mul_pow, ← (hT.eigenvectorBasis hn).sum_sq_norm_inner_right v, Finset.mul_sum, sq_abs]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have := hi k (Finset.mem_univ k)
    rw [← sq_abs (hT.eigenvalues hn i - c), ← sq_abs (hT.eigenvalues hn k - c)]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h2

/-! ## §2.E: the Zeeman effect -/

/-- §2.E. `(B × x) · p = B · (x × p)`, for vectors with commuting components (Mathlib's
`triple_product_permutation`). -/
theorem triple_product (B x p : Fin 3 → ℝ) : (B ⨯₃ x) ⬝ᵥ p = B ⬝ᵥ (x ⨯₃ p) := by
  rw [dotProduct_comm, triple_product_permutation]

/-- §2.E. With the field along the third axis, `(B̂ × x)² = x₁² + x₂²`, and the symmetric gauge
`A = (B × x)/2` is `(|B|/2)(-x₂, x₁, 0)`. -/
theorem diamagnetic_perp (b x1 x2 x3 : ℝ) :
    (![0, 0, 1] ⨯₃ ![x1, x2, x3]) ⬝ᵥ (![0, 0, 1] ⨯₃ ![x1, x2, x3]) = x1 ^ 2 + x2 ^ 2
      ∧ (1 / 2 : ℝ) • (![0, 0, b] ⨯₃ ![x1, x2, x3]) = ![-(b / 2 * x2), b / 2 * x1, 0] := by
  constructor
  · simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  · ext i
    fin_cases i <;> simp [cross_apply] <;> ring

/-- §2.E. The coefficients of `W_B` for commuting quantities: with `A · p = (|B|/2) L` and
`|A|² = (|B|/2)² ρ`, the perturbation `(e/m) A · p + (e²/2m)|A|²` is `κ L + (m/2) κ² ρ` with
`κ = e|B|/(2m)`. -/
theorem zeeman_coefficients (e m B L rho : ℝ) (hm : m ≠ 0) :
    e / m * (B / 2 * L) + e ^ 2 / (2 * m) * ((B / 2) ^ 2 * rho)
      = e * B / (2 * m) * L + m / 2 * (e * B / (2 * m)) ^ 2 * rho := by
  field_simp

/-- §2.E. The level `E_n` is `n²`-fold degenerate: `∑_{l<n} (2l + 1) = n²`. -/
theorem degeneracy (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- §2.E. The magnetic number `k` runs over `2n - 1` values `-(n-1), …, n-1`, and the sublevel
with a given `|k| = j` contains the `n - j` states `j ≤ l ≤ n - 1`. -/
theorem sublevels (n j : ℕ) (hn : 1 ≤ n) :
    (Finset.Icc (-(n : ℤ) + 1) ((n : ℤ) - 1)).card = 2 * n - 1
      ∧ ((Finset.range n).filter (fun l => j ≤ l)).card = n - j := by
  constructor
  · rw [Int.card_Icc]
    omega
  · have : (Finset.range n).filter (fun l => j ≤ l) = Finset.Ico j n := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [this, Nat.card_Ico]

/-- §2.E, the example `n = 2`: one state at `E₂ - μ_B|B|`, two at `E₂`, one at `E₂ + μ_B|B|`;
three sublevels, four states. -/
theorem zeeman_two :
    ((Finset.range 2).filter (fun l => 1 ≤ l)).card = 1
      ∧ ((Finset.range 2).filter (fun l => 0 ≤ l)).card = 2
      ∧ (Finset.Icc (-(2 : ℤ) + 1) ((2 : ℤ) - 1)).card = 3 ∧ 1 + 2 + 1 = 2 ^ 2 := by
  decide

/-- §2.E, the numbers: the Bohr magneton `eħ/(2m)` in electronvolts per tesla is `ħ/(2m)` in SI
units, between `5.788 · 10⁻⁵` and `5.789 · 10⁻⁵`; `|E₂| = 13.6/4 = 3.4 eV`, and the shift at one
tesla is less than `2 · 10⁻⁵` of it. -/
theorem bohr_magneton :
    (5.788e-5 : ℝ) < 1.054571817e-34 / (2 * 9.1093837e-31)
      ∧ (1.054571817e-34 : ℝ) / (2 * 9.1093837e-31) < 5.789e-5
      ∧ ((13.6 : ℝ) / 4 = 3.4) ∧ ((5.789e-5 : ℝ) / 3.4 < 2e-5) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- §2.E, the ground state: for a spherically symmetric state the three means of `x_i²` are equal,
so `⟨r_⊥²⟩ = (2/3)⟨r²⟩`, and the coefficient of the diamagnetic shift is
`κ² (m/2)(2/3) r̄² = (m/3) κ² r̄² = e²|B|² r̄²/(12m)` with `κ = e|B|/(2m)`. -/
theorem diamagnetic_coefficient (e m B X r2 : ℝ) (hm : m ≠ 0) (hr : r2 = X + X + X) :
    X + X = 2 / 3 * r2
      ∧ (e * B / (2 * m)) ^ 2 * (m / 2 * (2 / 3 * r2)) = m / 3 * (e * B / (2 * m)) ^ 2 * r2
      ∧ m / 3 * (e * B / (2 * m)) ^ 2 * r2 = e ^ 2 * B ^ 2 / (12 * m) * r2 := by
  refine ⟨by rw [hr]; ring, by ring, ?_⟩
  field_simp
  ring

/-- §2.E. In the ground state of hydrogen (`a₀ = 1`, radial density `4r²e^{-2r}`): the density
has total mass `1` and the mean of `r²` is `3`, that is `r̄² = 3a₀²`. -/
theorem r2_mean :
    (∫ r in Set.Ioi (0 : ℝ), 4 * (r ^ 2 * Real.exp (-(2 * r))) = 1)
      ∧ (∫ r in Set.Ioi (0 : ℝ), 4 * (r ^ 4 * Real.exp (-(2 * r))) = 3) := by
  constructor
  · rw [MeasureTheory.integral_const_mul, exp_moment 2 2 (by norm_num)]
    norm_num [Nat.factorial]
  · rw [MeasureTheory.integral_const_mul, exp_moment 4 2 (by norm_num)]
    norm_num [Nat.factorial]

/-- §2.E, the number: the diamagnetic shift `e²|B|² · 3a₀²/(12m)` at one tesla, in electronvolts
`e a₀²/(4m)` in SI units, is between `1.23 · 10⁻¹⁰` and `1.24 · 10⁻¹⁰`. -/
theorem diamagnetic_shift :
    (1.23e-10 : ℝ) < 1.602176634e-19 * 5.29177e-11 ^ 2 / (4 * 9.1093837e-31)
      ∧ (1.602176634e-19 : ℝ) * 5.29177e-11 ^ 2 / (4 * 9.1093837e-31) < 1.24e-10 := by
  constructor <;> norm_num

/-- §2.E. The inequality that controls the paramagnetic term, for numbers: with
`L₃ = x₁p₂ - x₂p₁` and `m > 0`, `κ|L₃| ≤ (m/2)κ²(x₁² + x₂²) + (p₁² + p₂²)/(2m)`. -/
theorem zeeman_bound (m kap x1 x2 p1 p2 : ℝ) (hm : 0 < m) :
    |kap * (x1 * p2 - x2 * p1)|
      ≤ m / 2 * kap ^ 2 * (x1 ^ 2 + x2 ^ 2) + (p1 ^ 2 + p2 ^ 2) / (2 * m) := by
  rw [abs_le]
  constructor
  · rw [← sub_nonneg]
    have e : kap * (x1 * p2 - x2 * p1)
        - -(m / 2 * kap ^ 2 * (x1 ^ 2 + x2 ^ 2) + (p1 ^ 2 + p2 ^ 2) / (2 * m))
        = ((m * kap * x1 + p2) ^ 2 + (m * kap * x2 - p1) ^ 2) / (2 * m) := by
      field_simp
      ring
    rw [e]
    positivity
  · rw [← sub_nonneg]
    have e : m / 2 * kap ^ 2 * (x1 ^ 2 + x2 ^ 2) + (p1 ^ 2 + p2 ^ 2) / (2 * m)
        - kap * (x1 * p2 - x2 * p1)
        = ((m * kap * x1 - p2) ^ 2 + (m * kap * x2 + p1) ^ 2) / (2 * m) := by
      field_simp
      ring
    rw [e]
    positivity

/-! ## §2.F: time-periodic perturbations and the Fermi golden rule -/

open Complex in
/-- §2.F. A Fourier mode in time: `e^{-iωnt}` has the derivative `-iωn e^{-iωnt}`, so
`-iħ ∂_t` multiplies it by `-ħωn`; and it has the period `T = 2π/ω`. -/
theorem floquet_mode (hbar ω t : ℝ) (n : ℤ) (hω : ω ≠ 0) :
    HasDerivAt (fun t : ℝ => exp (-(I * ω * n * t))) (-(I * ω * n) * exp (-(I * ω * n * t))) t
      ∧ -(I * hbar) * (-(I * ω * n) * exp (-(I * ω * n * t)))
        = -(hbar * ω * n) * exp (-(I * ω * n * t))
      ∧ exp (-(I * ω * n * (t + 2 * Real.pi / ω : ℝ))) = exp (-(I * ω * n * t)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h : HasDerivAt (fun t : ℝ => -(I * ω * n * (t : ℂ))) (-(I * ω * n)) t := by
      have := ((hasDerivAt_id' (t : ℂ)).const_mul (I * ω * n)).neg.comp_ofReal
      simpa using this
    have h2 := h.cexp
    convert h2 using 1
    ring
  · linear_combination (hbar * ω * n * exp (-(I * ω * n * t))) * I_sq
  · have hω' : (ω : ℂ) ≠ 0 := by exact_mod_cast hω
    have e : -(I * ω * n * ((t + 2 * Real.pi / ω : ℝ) : ℂ))
        = -(I * ω * n * t) + ((-n : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast
      field_simp
      ring
    rw [e, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

/-- §2.F. The spectra of `A ⊗ 1 + 1 ⊗ B` add, for matrices: if `A u = a u` and `B v = b v`, then
`u ⊗ v` is an eigenvector with the eigenvalue `a + b`. -/
theorem spectra_add {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) (u : m → ℂ) (v : n → ℂ) (a b : ℂ)
    (hu : A *ᵥ u = a • u) (hv : B *ᵥ v = b • v) :
    (kroneckerMap (· * ·) A (1 : Matrix n n ℂ) + kroneckerMap (· * ·) (1 : Matrix m m ℂ) B)
        *ᵥ (fun p : m × n => u p.1 * v p.2)
      = (a + b) • (fun p : m × n => u p.1 * v p.2) := by
  ext ⟨i, j⟩
  have hu' := congrFun hu i
  have hv' := congrFun hv j
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hu' hv'
  have e1 : ∑ x, ∑ y, kroneckerMap (· * ·) A (1 : Matrix n n ℂ) (i, j) (x, y) * (u x * v y)
      = (∑ x, A i x * u x) * v j := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp [kroneckerMap_apply, Matrix.one_apply, mul_assoc]
  have e2 : ∑ x, ∑ y, kroneckerMap (· * ·) (1 : Matrix m m ℂ) B (i, j) (x, y) * (u x * v y)
      = u i * ∑ y, B j y * v y := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp [kroneckerMap_apply, Matrix.one_apply, mul_left_comm]
  have key : (∑ x, ∑ y, kroneckerMap (· * ·) A (1 : Matrix n n ℂ) (i, j) (x, y) * (u x * v y))
      + (∑ x, ∑ y, kroneckerMap (· * ·) (1 : Matrix m m ℂ) B (i, j) (x, y) * (u x * v y))
      = (a + b) * (u i * v j) := by
    rw [e1, e2, hu', hv']
    ring
  rw [add_mulVec]
  change (∑ p : m × n, kroneckerMap (· * ·) A (1 : Matrix n n ℂ) (i, j) p * (u p.1 * v p.2))
    + (∑ p : m × n, kroneckerMap (· * ·) (1 : Matrix m m ℂ) B (i, j) p * (u p.1 * v p.2))
    = (a + b) * (u i * v j)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact key

/-- §2.F. Where the imaginary part comes from: for `ε ≠ 0`,
`1/(x - iε) = x/(x² + ε²) + i ε/(x² + ε²)`. -/
theorem resolvent_re_im (x ε : ℝ) (hε : ε ≠ 0) :
    1 / ((x : ℂ) - ε * Complex.I)
      = ((x / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) + ((ε / (x ^ 2 + ε ^ 2) : ℝ) : ℂ) * Complex.I := by
  have hpos : (0 : ℝ) < x ^ 2 + ε ^ 2 := by positivity
  have hne : (x : ℂ) - ε * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
    exact hε this
  have hc : ((x ^ 2 + ε ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast at hc
  rw [div_eq_iff hne]
  push_cast
  field_simp
  linear_combination ((ε : ℂ) ^ 2) * Complex.I_sq

/-- §2.F. The weight behind `πδ(x)` in the formula of Sokhotski and Plemelj: for every `ε > 0` the
Lorentzian `ε/(x² + ε²)` has the total integral `π` (from Mathlib's
`integral_univ_inv_one_add_sq`). -/
theorem lorentzian_integral (ε : ℝ) (hε : 0 < ε) : ∫ x : ℝ, ε / (x ^ 2 + ε ^ 2) = Real.pi := by
  have e : ∀ x : ℝ, ε / (x ^ 2 + ε ^ 2) = ε⁻¹ * (fun y : ℝ => (1 + y ^ 2)⁻¹) (x / ε) := by
    intro x
    field_simp
    ring
  simp_rw [e]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) ε,
    integral_univ_inv_one_add_sq, abs_of_pos hε, smul_eq_mul]
  field_simp

/-- §2.F. The Lorentzian concentrates at `0`: its height there is `1/ε`, and away from `0` it is
at most `ε/x²`. -/
theorem lorentzian_concentrates (x ε : ℝ) (hε : 0 < ε) (hx : x ≠ 0) :
    ε / ((0 : ℝ) ^ 2 + ε ^ 2) = 1 / ε ∧ ε / (x ^ 2 + ε ^ 2) ≤ ε / x ^ 2 := by
  constructor
  · field_simp
    ring
  · apply div_le_div_of_nonneg_left hε.le (by positivity)
    nlinarith [sq_nonneg ε]

/-- §2.F. A complex energy `E - iΓ/2` gives the survival probability
`|e^{-i(E - iΓ/2)t}|² = e^{-Γt}`. -/
theorem resonance_decay (E Γ t : ℝ) :
    ‖Complex.exp (-(Complex.I * ((E : ℂ) - Complex.I * Γ / 2) * t))‖ ^ 2 = Real.exp (-(Γ * t)) := by
  rw [Complex.norm_exp, ← Real.exp_natCast_mul]
  congr 1
  simp
  ring

/-- §2.F. The amplitude of first order of the textbook derivation of the golden rule:
`|(e^{iωt} - 1)/ω|² = 4 sin²(ωt/2)/ω²`. -/
theorem amplitude_sq (ω t : ℝ) (hω : ω ≠ 0) :
    Complex.normSq ((Complex.exp (Complex.I * (ω * t)) - 1) / ω)
      = 4 * Real.sin (ω * t / 2) ^ 2 / ω ^ 2 := by
  have h1 : Complex.exp (Complex.I * (ω * t))
      = (Real.cos (ω * t) : ℂ) + Real.sin (ω * t) * Complex.I := by
    rw [mul_comm, ← Complex.ofReal_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h2 : Real.sin (ω * t / 2) ^ 2 = 1 / 2 - Real.cos (ω * t) / 2 := by
    rw [Real.sin_sq_eq_half_sub]
    congr 3
    ring
  have h3 : Complex.exp (Complex.I * (ω * t)) - 1
      = ((Real.cos (ω * t) - 1 : ℝ) : ℂ) + ((Real.sin (ω * t) : ℝ) : ℂ) * Complex.I := by
    rw [h1]
    push_cast
    ring
  rw [map_div₀, Complex.normSq_ofReal, h3, Complex.normSq_add_mul_I, h2]
  field_simp
  linear_combination 2 * Real.sin_sq_add_cos_sq (ω * t)

/-- §2.F, the monochromatic field: `2 cos ωt = e^{iωt} + e^{-iωt}` (Mathlib's `Complex.two_cos`),
so only the modes `n = ±1` are present, and the average of `cos ωt` over a period vanishes, so
`E_{j1} = 0`. -/
theorem monochromatic (ω t : ℝ) (hω : ω ≠ 0) :
    2 * Complex.cos (ω * t) = Complex.exp (ω * t * Complex.I) + Complex.exp (-(ω * t) * Complex.I)
      ∧ ∫ s in (0 : ℝ)..(2 * Real.pi / ω), Real.cos (ω * s) = 0 := by
  constructor
  · exact Complex.two_cos _
  · rw [intervalIntegral.integral_comp_mul_left (fun s => Real.cos s) hω, integral_cos,
      mul_zero, Real.sin_zero, mul_div_cancel₀ _ hω, Real.sin_two_pi]
    simp

/-- §2.F, the threshold of the photoelectric effect: for a bound state `E_j < 0`, the energy
`E_j + ħω` reaches the continuum `(0, ∞)` exactly when `ħω > |E_j|`. -/
theorem photo_threshold (Ej w : ℝ) (hE : Ej < 0) : 0 < Ej + w ↔ |Ej| < w := by
  rw [abs_of_neg hE]
  constructor <;> intro h <;> linarith

end QMPerturbation
