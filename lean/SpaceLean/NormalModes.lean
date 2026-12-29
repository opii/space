/-
Small oscillations and normal modes (lesson `normal_modes_small_oscillations`).

* **The pair of forms.** A mode `K a = ω² M a` gives the solution `cos(ω t) a` of `M q'' + K q = 0`
  (`mode_solves`); modes of different eigenvalues are `M`-orthogonal (`modes_orthogonal`); the
  mass-weighted matrix `D = M^{-1/2} K M^{-1/2}` is symmetric, has the same modes and is orthogonally
  diagonal (`massWeighted_symm`, `massWeighted_mode`, `massWeighted_spectral`); for any positive
  definite `M` the basis of modes exists (`pair_of_forms`).
* **Rayleigh's quotient.** Its value at a mode (`rayleigh_mode`), no term of the first order at a
  mode (`rayleigh_stationary`), the bounds in modal coordinates (`rayleigh_lower`, `rayleigh_upper`),
  monotonicity in the stiffness and in the mass (`rayleigh_stiffness`, `rayleigh_mass`), a trial vector
  for the chain of three (`chain3_trial`).
* **Symmetry.** A direction along which the potential does not change is a zero mode (`zero_mode`);
  a matrix that commutes with a mirror keeps its two eigenspaces (`mirror_eigenspace`,
  `mirror_blocks`).
* **Examples.** Two coupled pendulums and beats; the chain of `N` masses (the sine vectors satisfy
  the three-term recurrence and both boundary conditions for every `N`; as a matrix statement
  `N = 3`); the chain with two masses; carbon dioxide; the water molecule (the two blocks of the
  valence-force model); isotopes and zero-point energies.

Mathlib has the Rayleigh quotient of one operator (`ContinuousLinearMap.rayleighQuotient`) and the
fact that its extrema on a sphere are eigenvectors; it has neither the min-max principle of Courant
and Fischer nor the eigenvalue problem of a pair of forms.
-/
import Mathlib
import SpaceLean.NormalForms
import SpaceLean.Lagrange
import SpaceLean.Molecule

open Real Matrix

namespace NormalModes

/-! ## The pair of forms -/

section General
variable {n : Type*} [Fintype n]

/-- **A mode is a solution.** If `K a = ω² M a`, then `q(t) = cos(ω t) a` has the velocity
`-ω sin(ω t) a`, the acceleration `-ω² cos(ω t) a`, and solves `M q'' + K q = 0`. -/
theorem mode_solves (M K : Matrix n n ℝ) (a : n → ℝ) (ω : ℝ)
    (h : K *ᵥ a = (ω ^ 2) • (M *ᵥ a)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.cos (ω * s) • a)
      ((-(ω * Real.sin (ω * t))) • a) t ∧
    HasDerivAt (fun s : ℝ => (-(ω * Real.sin (ω * s))) • a)
      ((-(ω ^ 2 * Real.cos (ω * t))) • a) t ∧
    M *ᵥ ((-(ω ^ 2 * Real.cos (ω * t))) • a) + K *ᵥ (Real.cos (ω * t) • a) = 0 := by
  have hlin : HasDerivAt (fun s : ℝ => ω * s) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => Real.cos (ω * s)) (-(ω * Real.sin (ω * t))) t :=
      hlin.cos.congr_deriv (by ring)
    exact h1.smul_const a
  · have h2 : HasDerivAt (fun s : ℝ => -(ω * Real.sin (ω * s))) (-(ω ^ 2 * Real.cos (ω * t))) t :=
      (hlin.sin.const_mul ω).neg.congr_deriv (by ring)
    exact h2.smul_const a
  · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, h, smul_smul, ← add_smul]
    have : -(ω ^ 2 * Real.cos (ω * t)) + Real.cos (ω * t) * ω ^ 2 = 0 := by ring
    rw [this, zero_smul]

/-- **Modes of different frequencies are `M`-orthogonal**, for symmetric `K` and `M`. -/
theorem modes_orthogonal (M K : Matrix n n ℝ) (hM : M.IsSymm) (hK : K.IsSymm) (a b : n → ℝ)
    (l m : ℝ) (ha : K *ᵥ a = l • (M *ᵥ a)) (hb : K *ᵥ b = m • (M *ᵥ b)) (hlm : l ≠ m) :
    a ⬝ᵥ M *ᵥ b = 0 := by
  have hKs : a ⬝ᵥ K *ᵥ b = b ⬝ᵥ K *ᵥ a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, dotProduct_comm]
  have hMs : a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  rw [ha, hb, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hMs] at hKs
  have : (m - l) * (a ⬝ᵥ M *ᵥ b) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h).symm hlm
  · exact h

/-- **Rayleigh's quotient of a mode is its eigenvalue.** -/
theorem rayleigh_mode (M K : Matrix n n ℝ) (a : n → ℝ) (l : ℝ) (ha : K *ᵥ a = l • (M *ᵥ a))
    (hpos : a ⬝ᵥ M *ᵥ a ≠ 0) : (a ⬝ᵥ K *ᵥ a) / (a ⬝ᵥ M *ᵥ a) = l := by
  rw [ha, dotProduct_smul, smul_eq_mul]
  field_simp

/-- **A mode is a stationary point of Rayleigh's quotient.** For symmetric `K`, `M` and a mode
`K a = l M a`, the form `K - l M` on `a + s b` has no term of the first order in `s`. -/
theorem rayleigh_stationary (M K : Matrix n n ℝ) (hM : M.IsSymm) (hK : K.IsSymm) (a b : n → ℝ)
    (l s : ℝ) (ha : K *ᵥ a = l • (M *ᵥ a)) :
    (a + s • b) ⬝ᵥ K *ᵥ (a + s • b) - l * ((a + s • b) ⬝ᵥ M *ᵥ (a + s • b))
      = s ^ 2 * (b ⬝ᵥ K *ᵥ b - l * (b ⬝ᵥ M *ᵥ b)) := by
  have hKs : a ⬝ᵥ K *ᵥ b = b ⬝ᵥ K *ᵥ a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, dotProduct_comm]
  have hMs : a ⬝ᵥ M *ᵥ b = b ⬝ᵥ M *ᵥ a := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  have h1 : a ⬝ᵥ K *ᵥ a = l * (a ⬝ᵥ M *ᵥ a) := by rw [ha, dotProduct_smul, smul_eq_mul]
  have h2 : b ⬝ᵥ K *ᵥ a = l * (b ⬝ᵥ M *ᵥ a) := by rw [ha, dotProduct_smul, smul_eq_mul]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hKs, hMs, h1, h2]
  ring

/-- **The lowest tone is the minimum of Rayleigh's quotient**, in modal coordinates: if every
`d i ≥ c`, then `Σ d i (y i)² ≥ c Σ (y i)²`. -/
theorem rayleigh_lower (d y : n → ℝ) (c : ℝ) (h : ∀ i, c ≤ d i) :
    c * ∑ i, y i ^ 2 ≤ ∑ i, d i * y i ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- The highest tone is the maximum. -/
theorem rayleigh_upper (d y : n → ℝ) (c : ℝ) (h : ∀ i, d i ≤ c) :
    ∑ i, d i * y i ^ 2 ≤ c * ∑ i, y i ^ 2 := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)

/-- **More stiffness, higher quotient.** -/
theorem rayleigh_stiffness (k k' m : ℝ) (hm : 0 < m) (h : k ≤ k') : k / m ≤ k' / m :=
  div_le_div_of_nonneg_right h hm.le

/-- **More mass, lower quotient.** -/
theorem rayleigh_mass (k m m' : ℝ) (hk : 0 ≤ k) (hm : 0 < m) (h : m ≤ m') : k / m' ≤ k / m :=
  div_le_div_of_nonneg_left hk hm h

/-- **A symmetry direction is a zero mode.** If the potential `q ↦ q · K q / 2` with a symmetric
`K` does not change along `ξ`, then `K ξ = 0`. -/
theorem zero_mode (K : Matrix n n ℝ) (hK : K.IsSymm) (ξ : n → ℝ)
    (h : ∀ q : n → ℝ, (q + ξ) ⬝ᵥ K *ᵥ (q + ξ) = q ⬝ᵥ K *ᵥ q) : K *ᵥ ξ = 0 := by
  have hKs : ∀ q : n → ℝ, ξ ⬝ᵥ K *ᵥ q = q ⬝ᵥ K *ᵥ ξ := fun q => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hK.eq, dotProduct_comm]
  have h0 : ξ ⬝ᵥ K *ᵥ ξ = 0 := by simpa using h 0
  have hq : ∀ q : n → ℝ, q ⬝ᵥ K *ᵥ ξ = 0 := fun q => by
    have := h q
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add] at this
    rw [hKs q, h0] at this
    linarith
  exact dotProduct_self_eq_zero.mp (hq (K *ᵥ ξ))

/-- **A matrix that commutes with a mirror keeps its eigenspaces**: if `D S = S D` and
`S v = c v`, then `S (D v) = c (D v)`. With `c = 1` and `c = -1` these are the symmetric and the
antisymmetric modes. -/
theorem mirror_eigenspace (D S : Matrix n n ℝ) (hc : D * S = S * D) (v : n → ℝ) (c : ℝ)
    (hv : S *ᵥ v = c • v) : S *ᵥ (D *ᵥ v) = c • (D *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul]

/-- A symmetric `D` that commutes with a symmetric mirror `S` has no matrix element between a
symmetric and an antisymmetric vector. -/
theorem mirror_blocks (D S : Matrix n n ℝ) (hS : S.IsSymm) (hc : D * S = S * D) (u v : n → ℝ)
    (hu : S *ᵥ u = u) (hv : S *ᵥ v = -v) : u ⬝ᵥ D *ᵥ v = 0 := by
  have h1 : S *ᵥ (D *ᵥ v) = -(D *ᵥ v) := by
    have := mirror_eigenspace D S hc v (-1) (by simpa using hv)
    simpa using this
  have h2 : u ⬝ᵥ S *ᵥ (D *ᵥ v) = u ⬝ᵥ D *ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS.eq, hu]
  rw [h1, dotProduct_neg] at h2
  linarith

/-! ## Mass-weighted coordinates -/

/-- The mass-weighted matrix `D = M^{-1/2} K M^{-1/2}` for a diagonal matrix of masses. -/
noncomputable def massWeighted (m : n → ℝ) (K : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => K i j / (√(m i) * √(m j))

omit [Fintype n] in
/-- `D` is symmetric when `K` is. -/
theorem massWeighted_symm (m : n → ℝ) (K : Matrix n n ℝ) (hK : K.IsSymm) :
    (massWeighted m K).IsSymm := by
  ext i j
  simp only [massWeighted, Matrix.transpose_apply, Matrix.of_apply]
  rw [hK.apply, mul_comm]

/-- **The same modes.** If `x` is an eigenvector of `D` with the eigenvalue `l` and the masses are
positive, then `a i = x i / √(m i)` satisfies `K a = l M a` with `M = diag m`. -/
theorem massWeighted_mode [DecidableEq n] (m : n → ℝ) (hm : ∀ i, 0 < m i) (K : Matrix n n ℝ) (x : n → ℝ) (l : ℝ)
    (h : massWeighted m K *ᵥ x = l • x) :
    K *ᵥ (fun i => x i / √(m i)) = l • (Matrix.diagonal m *ᵥ fun i => x i / √(m i)) := by
  funext i
  have hi := congrFun h i
  simp only [Matrix.mulVec, dotProduct, massWeighted, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul] at hi
  have hs : √(m i) ≠ 0 := (Real.sqrt_pos.mpr (hm i)).ne'
  have hsq : √(m i) * √(m i) = m i := Real.mul_self_sqrt (hm i).le
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have key : ∑ j, K i j * (x j / √(m j)) = √(m i) * ∑ j, K i j / (√(m i) * √(m j)) * x j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : √(m j) ≠ 0 := (Real.sqrt_pos.mpr (hm j)).ne'
    field_simp
  have h3 : m i = √(m i) * √(m i) := hsq.symm
  have h4 : m i * (x i / √(m i)) = √(m i) * x i := by
    calc m i * (x i / √(m i)) = (√(m i) * √(m i)) * (x i / √(m i)) := by rw [← h3]
      _ = √(m i) * x i := by field_simp
  rw [key, hi, h4]; ring

/-- **The spectral theorem for the pair.** The mass-weighted matrix of a symmetric `K` is
`U diag(d) Uᵀ` with an orthogonal `U`: its columns, divided by the roots of the masses, are the
modes. This is `NormalForms.spectral_symmetric`, the real case of RP `spectral-theorem`. -/
theorem massWeighted_spectral [DecidableEq n] (m : n → ℝ) (K : Matrix n n ℝ) (hK : K.IsSymm) :
    ∃ U : Matrix n n ℝ, U ∈ Matrix.orthogonalGroup n ℝ ∧ ∃ d : n → ℝ,
      massWeighted m K = U * Matrix.diagonal d * Uᵀ :=
  NormalForms.spectral_symmetric _ (massWeighted_symm m K hK)

/-- **A pair of forms has a basis of modes.** Let `M` and `K` be real symmetric matrices and let `M`
be positive definite (`0 < xᵀ M x` for `x ≠ 0`). Then there is a matrix `A` (its columns are the
modes) and numbers `d` (the squares of the frequencies) with `Aᵀ M A = 1`, `Aᵀ K A = diag d` and
`K A = M A diag d`. The proof uses the spectral theorem twice: once to take the square root of `M`
away, once for the symmetric matrix that is left. No assumption that `M` is diagonal. -/
theorem pair_of_forms [DecidableEq n] (M K : Matrix n n ℝ) (hM : M.IsSymm) (hK : K.IsSymm)
    (hpos : ∀ x : n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) :
    ∃ A : Matrix n n ℝ, ∃ d : n → ℝ,
      Aᵀ * M * A = 1 ∧ Aᵀ * K * A = Matrix.diagonal d ∧ K * A = M * A * Matrix.diagonal d := by
  obtain ⟨U, hU, e, hMe⟩ := NormalForms.spectral_symmetric M hM
  have hUtU : Uᵀ * U = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (n := n) (R := ℝ) (A := U)).mp hU
    simpa [Matrix.star_eq_conjTranspose] using this
  have hdiag : Uᵀ * M * U = Matrix.diagonal e := by
    rw [hMe]
    calc Uᵀ * (U * Matrix.diagonal e * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal e * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal e := by rw [hUtU]; simp
  have he : ∀ i, 0 < e i := by
    intro i
    have hx : U *ᵥ Pi.single i 1 ≠ 0 := by
      intro h0
      have : (Uᵀ * U) *ᵥ (Pi.single i (1 : ℝ)) = 0 := by
        rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
      rw [hUtU, Matrix.one_mulVec] at this
      have := congrFun this i
      simp at this
    have h := hpos _ hx
    have h2 : (U *ᵥ Pi.single i 1) ⬝ᵥ M *ᵥ (U *ᵥ Pi.single i 1)
        = Pi.single i 1 ⬝ᵥ (Uᵀ * M * U) *ᵥ Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
        ← Matrix.dotProduct_mulVec]
      simp [Matrix.mul_assoc]
    rw [h2, hdiag] at h
    simpa using h
  set r : n → ℝ := fun i => 1 / Real.sqrt (e i) with hr
  set W : Matrix n n ℝ := U * Matrix.diagonal r with hW
  have hWM : Wᵀ * M * W = 1 := by
    have : Wᵀ * M * W = Matrix.diagonal r * (Uᵀ * M * U) * Matrix.diagonal r := by
      simp only [hW, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [this, hdiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    have := he i
    have hs : Real.sqrt (e i) ≠ 0 := (Real.sqrt_pos.mpr this).ne'
    simp only [hr]
    field_simp
    exact (Real.sq_sqrt this.le).symm
  have hKs : (Wᵀ * K * W).IsSymm := by
    unfold Matrix.IsSymm
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hK.eq, Matrix.mul_assoc]
  obtain ⟨V, hV, d, hKd⟩ := NormalForms.spectral_symmetric _ hKs
  have hVtV : Vᵀ * V = 1 := by
    have := (Matrix.mem_orthogonalGroup_iff' (n := n) (R := ℝ) (A := V)).mp hV
    simpa [Matrix.star_eq_conjTranspose] using this
  have h1 : (W * V)ᵀ * M * (W * V) = 1 := by
    calc (W * V)ᵀ * M * (W * V) = Vᵀ * (Wᵀ * M * W) * V := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hWM]; simp [hVtV]
  have h2 : (W * V)ᵀ * K * (W * V) = Matrix.diagonal d := by
    calc (W * V)ᵀ * K * (W * V) = Vᵀ * (Wᵀ * K * W) * V := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Vᵀ * V) * Matrix.diagonal d * (Vᵀ * V) := by rw [hKd]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d := by rw [hVtV]; simp
  refine ⟨W * V, d, h1, h2, ?_⟩
  have h3 : (M * (W * V)) * (W * V)ᵀ = 1 := by
    rw [mul_eq_one_comm, ← Matrix.mul_assoc]; exact h1
  calc K * (W * V) = ((M * (W * V)) * (W * V)ᵀ) * (K * (W * V)) := by rw [h3, Matrix.one_mul]
    _ = M * (W * V) * ((W * V)ᵀ * K * (W * V)) := by simp only [Matrix.mul_assoc]
    _ = M * (W * V) * Matrix.diagonal d := by rw [h2]

end General

/-! ## Two coupled pendulums -/

/-- The two modes of two equal pendulums (`g/l = p`) joined by a spring (`κ/m = c`): together with
`ω² = p`, against each other with `ω² = p + 2c`. -/
theorem coupled_modes (p c : ℝ) :
    !![p + c, -c; -c, p + c] *ᵥ ![1, 1] = p • ![1, 1] ∧
    !![p + c, -c; -c, p + c] *ᵥ ![1, -1] = (p + 2 * c) • ![1, -1] := by
  constructor <;> ext i <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- **Beats.** The motion that starts with the first pendulum displaced and the second at rest:
the half-sum and half-difference of the two modes are a fast swing times a slow envelope. -/
theorem beats (a b t : ℝ) :
    (Real.cos (a * t) + Real.cos (b * t)) / 2
        = Real.cos ((a + b) / 2 * t) * Real.cos ((b - a) / 2 * t) ∧
    (Real.cos (a * t) - Real.cos (b * t)) / 2
        = Real.sin ((a + b) / 2 * t) * Real.sin ((b - a) / 2 * t) := by
  have h1 : a * t = (a + b) / 2 * t - (b - a) / 2 * t := by ring
  have h2 : b * t = (a + b) / 2 * t + (b - a) / 2 * t := by ring
  constructor
  · rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  · rw [h1, h2, Real.cos_sub, Real.cos_add]; ring

/-- The numbers of the example: `g/l = 9.81`, `κ/m = 0.5`, so `ω₁ = √9.81 = 3.132…` and
`ω₂ = √10.81 = 3.287…`; their difference lies between `0.155` and `0.157`. -/
theorem coupled_numbers :
    3.132 < √(9.81 : ℝ) ∧ √(9.81 : ℝ) < 3.1321 ∧ 3.2878 < √(10.81 : ℝ) ∧ √(10.81 : ℝ) < 3.2879 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## The chain of atoms -/

/-- **The sine vector solves the chain**, for every number of masses: with `a j = sin(j θ)` the
three-term equation `-a (j-1) + 2 a j - a (j+1) = (2 - 2 cos θ) a j` holds for every `j`. -/
theorem chain_recurrence (θ j : ℝ) :
    -Real.sin ((j - 1) * θ) + 2 * Real.sin (j * θ) - Real.sin ((j + 1) * θ)
      = (2 - 2 * Real.cos θ) * Real.sin (j * θ) := by
  have h1 : (j - 1) * θ = j * θ - θ := by ring
  have h2 : (j + 1) * θ = j * θ + θ := by ring
  rw [h1, h2, Real.sin_sub, Real.sin_add]; ring

/-- **The fixed ends**: for `θ = k π / (N + 1)` the sine vector vanishes at `j = 0` and at
`j = N + 1`. -/
theorem chain_ends (N k : ℕ) :
    Real.sin ((0 : ℝ) * (k * π / (N + 1))) = 0 ∧
    Real.sin (((N : ℝ) + 1) * (k * π / (N + 1))) = 0 := by
  constructor
  · simp
  · have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
    have : ((N : ℝ) + 1) * (k * π / (N + 1)) = k * π := by field_simp
    rw [this]; exact Real.sin_nat_mul_pi k

/-- **The frequencies of the chain**: `2 - 2 cos θ = 4 sin²(θ/2)`, so
`ω = 2 √(κ/m) |sin(θ/2)|`. -/
theorem chain_frequency (θ : ℝ) : 2 - 2 * Real.cos θ = 4 * Real.sin (θ / 2) ^ 2 := by
  have h : Real.cos θ = Real.cos (2 * (θ / 2)) := by ring_nf
  rw [h, Real.cos_two_mul, Real.cos_sq']; ring

/-- The square root taken: `√(4 s²) = 2 s` for `s ≥ 0`. -/
theorem chain_omega (s : ℝ) (hs : 0 ≤ s) : √(4 * s ^ 2) = 2 * s := by
  have : 4 * s ^ 2 = (2 * s) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by positivity)]

/-- The chain of three masses as a matrix: the eigenvalues `2 - √2`, `2`, `2 + √2` with the sine
vectors `(1, √2, 1)`, `(1, 0, -1)`, `(1, -√2, 1)`. -/
theorem chain3_modes :
    !![2, -1, 0; -1, 2, -1; 0, -1, 2] *ᵥ ![1, √2, 1] = (2 - √2) • ![1, √2, 1] ∧
    !![2, -1, 0; -1, 2, -1; 0, -1, 2] *ᵥ ![1, 0, -1] = (2 : ℝ) • (![1, 0, -1] : Fin 3 → ℝ) ∧
    !![2, -1, 0; -1, 2, -1; 0, -1, 2] *ᵥ ![1, -√2, 1] = (2 + √2) • ![1, -√2, 1] := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> nlinarith

/-- **A trial vector bounds the lowest tone from above.** For the chain of three the vector
`(1, 1, 1)` gives the quotient `2/3`, the vector `(1, 3/2, 1)` gives `10/17`, and the true lowest
eigenvalue `2 - √2` is below both. -/
theorem chain3_trial :
    (![1, 1, 1] ⬝ᵥ !![2, -1, 0; -1, 2, -1; 0, -1, 2] *ᵥ ![1, 1, 1]) / (![1, 1, 1] ⬝ᵥ ![1, 1, 1])
      = (2 / 3 : ℝ) ∧
    (![1, 3 / 2, 1] ⬝ᵥ !![2, -1, 0; -1, 2, -1; 0, -1, 2] *ᵥ ![1, 3 / 2, 1])
      / (![1, 3 / 2, 1] ⬝ᵥ ![1, 3 / 2, 1]) = (10 / 17 : ℝ) ∧
    2 - √2 < (10 / 17 : ℝ) ∧ (10 / 17 : ℝ) < 2 / 3 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · have : (24 / 17 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith

/-- **The chain with two masses.** The condition for a wave of the phase `φ = q a` per cell:
the determinant of the `2 × 2` matrix of the cell, with `|1 + e^{iφ}|² = 2 + 2 cos φ`, is a
quadratic in `x = ω²`. -/
theorem diatomic_equation (κ m₁ m₂ x φ : ℝ) :
    (2 * κ - m₁ * x) * (2 * κ - m₂ * x) - κ ^ 2 * (2 + 2 * Real.cos φ)
      = m₁ * m₂ * x ^ 2 - 2 * κ * (m₁ + m₂) * x + 4 * κ ^ 2 * Real.sin (φ / 2) ^ 2 := by
  have h : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h' : Real.cos φ = Real.cos (2 * (φ / 2)) := by ring_nf
    rw [h', Real.cos_two_mul, Real.cos_sq']; ring
  rw [h]; ring

/-- **The two branches at the ends of the zone.** At `φ = 0` the roots are `0` (acoustic) and
`2κ(1/m₁ + 1/m₂)` (optical); at `φ = π` they are `2κ/m₁` and `2κ/m₂`. -/
theorem diatomic_branches (κ m₁ m₂ : ℝ) (h1 : m₁ ≠ 0) (h2 : m₂ ≠ 0) :
    m₁ * m₂ * (0 : ℝ) ^ 2 - 2 * κ * (m₁ + m₂) * 0 + 4 * κ ^ 2 * 0 = 0 ∧
    m₁ * m₂ * (2 * κ * (1 / m₁ + 1 / m₂)) ^ 2 - 2 * κ * (m₁ + m₂) * (2 * κ * (1 / m₁ + 1 / m₂))
      + 4 * κ ^ 2 * 0 = 0 ∧
    m₁ * m₂ * (2 * κ / m₁) ^ 2 - 2 * κ * (m₁ + m₂) * (2 * κ / m₁) + 4 * κ ^ 2 * 1 = 0 ∧
    m₁ * m₂ * (2 * κ / m₂) ^ 2 - 2 * κ * (m₁ + m₂) * (2 * κ / m₂) + 4 * κ ^ 2 * 1 = 0 := by
  refine ⟨by ring, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **The gap.** For `m₁ < m₂` no frequency lies between `2κ/m₂` and `2κ/m₁`: the quadratic is
negative there for every phase. -/
theorem diatomic_gap (κ m₁ m₂ x s : ℝ) (h1 : 0 < m₁) (h12 : m₁ < m₂)
    (hs : s ^ 2 ≤ 1) (hlo : 2 * κ / m₂ < x) (hhi : x < 2 * κ / m₁) :
    m₁ * m₂ * x ^ 2 - 2 * κ * (m₁ + m₂) * x + 4 * κ ^ 2 * s ^ 2 < 0 := by
  have h2 : 0 < m₂ := h1.trans h12
  rw [div_lt_iff₀ h2] at hlo
  rw [lt_div_iff₀ h1] at hhi
  have hprod : (x * m₂ - 2 * κ) * (2 * κ - x * m₁) > 0 := mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg κ, mul_nonneg (sq_nonneg κ) (sub_nonneg.mpr hs)]

/-- The numbers of the example, `m₂ = 2 m₁` and `κ = m₁ = 1`: the acoustic branch ends at
`ω = 1`, the optical branch runs from `√2` to `√3`. -/
theorem diatomic_numbers :
    (2 * 1 / 2 : ℝ) = 1 ∧ (2 * 1 / 1 : ℝ) = 2 ∧ (2 * 1 * (1 / 1 + 1 / 2) : ℝ) = 3 ∧
    1.414 < √(2 : ℝ) ∧ √(2 : ℝ) < 1.415 ∧ 1.732 < √(3 : ℝ) ∧ √(3 : ℝ) < 1.733 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ## Carbon dioxide -/

/-- The stiffness matrix of three atoms on a line with two equal springs `κ` and the coupling
`c` of the two bonds: the Hessian of `κ (d₁² + d₂²)/2 + c d₁ d₂` with `d₁ = x₂ - x₁`,
`d₂ = x₃ - x₂`. -/
def co2K (κ c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![κ, -κ + c, -c; -κ + c, 2 * κ - 2 * c, -κ + c; -c, -κ + c, κ]

/-- The matrix of the masses, oxygen, carbon, oxygen. -/
def co2M (mO mC : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![mO, mC, mO]

/-- `co2K` is the Hessian of the potential of the two bonds. -/
theorem co2_potential (κ c x₁ x₂ x₃ : ℝ) :
    ![x₁, x₂, x₃] ⬝ᵥ co2K κ c *ᵥ ![x₁, x₂, x₃]
      = κ * ((x₂ - x₁) ^ 2 + (x₃ - x₂) ^ 2) + 2 * c * ((x₂ - x₁) * (x₃ - x₂)) := by
  simp [co2K, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- **The three modes along the axis**: the translation with `ω² = 0`, the symmetric stretch with
`ω² = (κ + c)/m_O` (the carbon atom at rest), the antisymmetric stretch with
`ω² = (κ - c)(1/m_O + 2/m_C)` (the centre of mass at rest). -/
theorem co2_modes (κ c mO mC : ℝ) (hO : mO ≠ 0) (hC : mC ≠ 0) :
    co2K κ c *ᵥ ![1, 1, 1] = (0 : ℝ) • (co2M mO mC *ᵥ ![1, 1, 1]) ∧
    co2K κ c *ᵥ ![1, 0, -1] = ((κ + c) / mO) • (co2M mO mC *ᵥ ![1, 0, -1]) ∧
    co2K κ c *ᵥ ![mC, -2 * mO, mC]
      = ((κ - c) * (1 / mO + 2 / mC)) • (co2M mO mC *ᵥ ![mC, -2 * mO, mC]) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [co2K, co2M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

/-- The antisymmetric mode keeps the centre of mass, and the three modes are `M`-orthogonal. -/
theorem co2_orthogonal (mO mC : ℝ) :
    ![1, 1, 1] ⬝ᵥ co2M mO mC *ᵥ ![mC, -2 * mO, mC] = 0 ∧
    ![1, 1, 1] ⬝ᵥ co2M mO mC *ᵥ ![1, 0, -1] = 0 ∧
    ![1, 0, -1] ⬝ᵥ co2M mO mC *ᵥ ![mC, -2 * mO, mC] = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [co2M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  · simp [co2M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp [co2M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **The ratio of the two stretches from the masses alone** (two springs, no coupling):
`ω₃/ω₁ = √(1 + 2 m_O/m_C)`. -/
theorem co2_ratio (κ mO mC : ℝ) (hκ : 0 < κ) (hO : 0 < mO) (hC : 0 < mC) :
    √(κ * (1 / mO + 2 / mC)) / √(κ / mO) = √(1 + 2 * mO / mC) := by
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  field_simp

/-- With `m_O = 15.9949` and `m_C = 12`: the ratio is `1.9146…`; the measured lines give
`2349/1333 = 1.762…`. -/
theorem co2_ratio_number :
    1.9146 < √(1 + 2 * 15.9949 / 12 : ℝ) ∧ √(1 + 2 * 15.9949 / 12 : ℝ) < 1.9147 ∧
    (1.762 : ℝ) < 2349 / 1333 ∧ (2349 / 1333 : ℝ) < 1.763 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The two measured stretches fix the two constants: `κ + c = ω₁² m_O`,
`κ - c = ω₃² / (1/m_O + 2/m_C)`. -/
theorem co2_constants (κ c mO mC w₁ w₃ : ℝ) (hO : 0 < mO) (hC : 0 < mC)
    (h1 : (κ + c) / mO = w₁) (h3 : (κ - c) * (1 / mO + 2 / mC) = w₃) :
    κ = (w₁ * mO + w₃ / (1 / mO + 2 / mC)) / 2 ∧ c = (w₁ * mO - w₃ / (1 / mO + 2 / mC)) / 2 := by
  have hpos : 0 < 1 / mO + 2 / mC := by positivity
  have e1 : κ + c = w₁ * mO := by rw [← h1]; field_simp
  have e3 : κ - c = w₃ / (1 / mO + 2 / mC) := by rw [← h3]; field_simp
  constructor <;> linarith

/-- The matrix of the form `(y₁ - 2 y₂ + y₃)²`. -/
def bendK : Matrix (Fin 3) (Fin 3) ℝ := !![1, -2, 1; -2, 4, -2; 1, -2, 1]

/-- **The bend.** For the displacements across the axis the potential is
`k (y₁ - 2 y₂ + y₃)² / 2`; its matrix has the translation `(1, 1, 1)` and the rotation `(1, 0, -1)`
as zero modes and one vibration, `ω² = k (2/m_O + 4/m_C)`. -/
theorem co2_bend (k mO mC : ℝ) (hO : mO ≠ 0) (hC : mC ≠ 0) :
    (k • bendK) *ᵥ ![1, 1, 1] = 0 ∧
    (k • bendK) *ᵥ ![1, 0, -1] = 0 ∧
    (k • bendK) *ᵥ ![mC, -2 * mO, mC]
      = (k * (2 / mO + 4 / mC)) • (co2M mO mC *ᵥ ![mC, -2 * mO, mC]) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [bendK, co2M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> field_simp <;> ring

/-! ## Water -/

/-- **The symmetric block of water.** In the coordinates (symmetric stretch, bend) the kinetic
matrix of the bent molecule with the half-angle `α` (`s = sin α`, `c = cos α`, `y = 1/m_H`,
`x = 1/m_O`) has the entries `y + 2xc²`, `2y + 4xs²` and `-2√2 x s c`; its determinant is
`2y(y + 2x)`, free of the angle. So the product of the two symmetric `ω²` is
`2 k k_θ y (y + 2x)`. -/
theorem water_block_det (x y s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    (y + 2 * x * c ^ 2) * (2 * y + 4 * x * s ^ 2) - (-(2 * √2 * x * s * c)) ^ 2
      = 2 * y * (y + 2 * x) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc : c ^ 2 = 1 - s ^ 2 := by linarith
  have : (-(2 * √2 * x * s * c)) ^ 2 = 4 * √2 ^ 2 * x ^ 2 * s ^ 2 * c ^ 2 := by ring
  rw [this, h2, hc]; ring

/-- **The characteristic polynomial of the symmetric block**: for the product `G F` with
`F = diag(k, k_θ)` it is `λ² - (k G₁₁ + k_θ G₂₂) λ + k k_θ det G`. -/
theorem water_charpoly (g₁₁ g₁₂ g₂₂ k kθ l : ℝ) :
    Matrix.det (!![g₁₁ * k, g₁₂ * kθ; g₁₂ * k, g₂₂ * kθ] - l • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      = l ^ 2 - (k * g₁₁ + kθ * g₂₂) * l + k * kθ * (g₁₁ * g₂₂ - g₁₂ ^ 2) := by
  simp [Matrix.det_fin_two]; ring

/-- **The mirror of water.** A symmetric `3 × 3` matrix in the coordinates (first bond, second
bond, angle) that commutes with the swap of the two bonds has the antisymmetric stretch
`(1, -1, 0)` as an eigenvector, and sends the symmetric vectors `(1, 1, 0)`, `(0, 0, 1)` to
symmetric ones: the modes split as `2 + 1`. -/
theorem water_mirror (a b d e : ℝ) :
    !![a, b, d; b, a, d; d, d, e] *ᵥ ![1, -1, 0] = (a - b) • ![1, -1, 0] ∧
    !![a, b, d; b, a, d; d, d, e] *ᵥ ![1, 1, 0] = (a + b) • ![1, 1, 0] + (2 * d) • ![0, 0, 1] ∧
    !![a, b, d; b, a, d; d, d, e] *ᵥ ![0, 0, 1] = d • ![1, 1, 0] + e • ![0, 0, 1] ∧
    !![a, b, d; b, a, d; d, d, e] * !![0, 1, 0; 1, 0, 0; 0, 0, 1]
      = !![0, 1, 0; 1, 0, 0; 0, 0, 1] * !![a, b, d; b, a, d; d, d, e] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]

/-- The count of the vibrations: `3N - 6` for a molecule that is not linear, `3N - 5` for a
linear one; three for water, four for carbon dioxide. -/
theorem mode_count : 3 * 3 - 6 = 3 ∧ 3 * 3 - 5 = 4 ∧ 3 * 2 - 5 = 1 := by norm_num

/-! ## Isotopes and zero-point energy -/

/-- **Isotopes**: on one surface the frequencies are in the ratio `√(μ₁/μ₂)`. -/
theorem isotope_ratio (k μ₁ μ₂ : ℝ) (hk : 0 < k) (h1 : 0 < μ₁) (h2 : 0 < μ₂) :
    √(k / μ₂) / √(k / μ₁) = √(μ₁ / μ₂) := by
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  exact (Molecule.isotope k 1 μ₁ μ₂ hk.ne' one_ne_zero h1.ne' h2.ne').1

/-- The hydrogen molecular ion and its heavy sister, continuing lesson
`many_particle_born_oppenheimer`: `√(918.08/1835.24) = 0.7072…`. -/
theorem isotope_hydrogen_ion :
    0.7072 < √(918.08 / 1835.24 : ℝ) ∧ √(918.08 / 1835.24 : ℝ) < 0.7073 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- **Carbon 13 in carbon dioxide**: the antisymmetric stretch and the bend are both multiplied
by `√((1/m_O + 2/m_C')/(1/m_O + 2/m_C)) = 0.9715…`, whatever the stiffness. -/
theorem co2_carbon13 :
    0.9715 < √((1 / 15.9949 + 2 / 13.00335) / (1 / 15.9949 + 2 / 12) : ℝ) ∧
    √((1 / 15.9949 + 2 / 13.00335) / (1 / 15.9949 + 2 / 12) : ℝ) < 0.9716 ∧
    (2282 : ℝ) < 0.9715 * 2349.16 ∧ (0.9716 * 2349.16 : ℝ) < 2283 := by
  refine ⟨?_, ?_, by norm_num, by norm_num⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- The frequency of a mode in the small parameter `ε = μ^{-1/4}`: `√(k ε⁴) = ε² √k`
(`Molecule.vib_quantum`), so the zero-point energy of a mode is `ε² √k / 2`. -/
theorem zero_point_scale (k ε : ℝ) : √(k * ε ^ 4) / 2 = ε ^ 2 * √k / 2 := by
  rw [Molecule.vib_quantum]

/-- **Zero-point energies** as half the sum of the measured fundamentals, in wavenumbers: carbon
dioxide (the bend counted twice) `2508`, water `4504`. -/
theorem zero_point_sums :
    ((1333 + 2 * 667 + 2349 : ℝ) / 2 = 2508) ∧ ((3657 + 1595 + 3756 : ℝ) / 2 = 4504) := by
  constructor <;> norm_num

/-! ## The double pendulum of lesson `lagrangian_mechanics_inertia` -/

/-- The two modes of the double pendulum as modes of the pair `M = [[2, 1], [1, 1]]`,
`K = [[2, 0], [0, 1]]`: `K a = x M a` with `x = 2 ∓ √2` and `a = (1, ±√2)`. The roots are those of
`Lagrange.normal_modes`. -/
theorem double_pendulum_modes :
    !![2, 0; 0, 1] *ᵥ ![1, √2] = (2 - √2) • (!![2, 1; 1, 1] *ᵥ ![1, √2]) ∧
    !![2, 0; 0, 1] *ᵥ ![1, -√2] = (2 + √2) • (!![2, 1; 1, 1] *ᵥ ![1, -√2]) ∧
    (2 - √2) ^ 2 - 4 * (2 - √2) + 2 = 0 ∧ (2 + √2) ^ 2 - 4 * (2 + √2) + 2 = 0 := by
  have h : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, Lagrange.normal_modes.1, Lagrange.normal_modes.2.1⟩ <;> ext i <;>
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith

end NormalModes

