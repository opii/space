/-
Matrices, linear maps and the determinant
(lesson `matrices_linear_maps_determinant`).

* Dimension: the rules of a vector space, components, one exchange
  (`exchange_step`) and the exchange theorem (`exchange`), and three spaces:
  `Kⁿ`, the polynomials of degree at most `n`, the solutions of `y'' + y = 0`.
* Maps and matrices: the columns are the images of the basis
  (`matrix_in_bases`), the product is the composition, rank and nullity by
  completing a basis (`completed_basis`), the change of basis `P⁻¹ A P` and
  what it leaves alone (`invariants`).
* Systems: elimination by invertible matrices, proved to end in the form of a
  staircase (`elimination_ends`), the pivots and the free unknowns
  (`rank_counts_pivots`, `free_unknowns`), one solution plus the kernel
  (`solution_set`), and a worked system of rank two.
* The determinant: the only function with three properties
  (`det_characterized`), Leibniz's formula, products, elimination, Laplace's
  expansion, the inverse, six statements that say the same (`square_tfae`),
  Cramer's rule, the factor of volume (`volume_factor`), the orientation, and
  the change of variables in an integral.
* The trace: the derivative of the determinant at the identity
  (`trace_is_derivative`), the speed at which the flow of `x' = Ax` changes
  volume (`volume_under_flow`, from Liouville's formula of
  `SpaceLean/MatrixExp.lean`), the sum over the edges of a box, and the mean
  stretch over all directions (`mean_stretch`).
* Linear forms: rows, the dual basis in the rows of `P⁻¹`, the two opposite
  ways to change (`two_ways_to_change`), the transposed matrix, and the test
  of solvability by rows (`solvable_iff`).
* The answers of the seven exercises (`ex_…`).

The rows and columns of a matrix are numbered from `0` here and from `1` in
the lesson. A linear form on `Kⁿ` is written as the vector `φ` of its
coefficients, `φ(x)` as `φ ⬝ᵥ x`, and the row `φA` as `φ ᵥ* A`.
-/
import Mathlib
import SpaceLean.MatrixExp

namespace IntroMatrices

open Matrix Module

/-! ## Vector space, basis, dimension -/

section Dimension

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **The definition.** A commutative group `E` with a multiplication by the
numbers of a field `K` is a vector space over `K` exactly when it obeys the
four rules. -/
theorem vector_space_rules {K E : Type*} [Field K] [AddCommGroup E]
    [s : SMul K E] : (∃ M : Module K E, M.toSMul = s) ↔
      (∀ (a : K) (x y : E), a • (x + y) = a • x + a • y) ∧
      (∀ (a b : K) (x : E), (a + b) • x = a • x + b • x) ∧
      (∀ (a b : K) (x : E), (a * b) • x = a • b • x) ∧
      ∀ x : E, (1 : K) • x = x := by
  constructor
  · rintro ⟨M, rfl⟩
    exact ⟨smul_add, add_smul, mul_smul, one_smul K⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨Module.ofMinimalAxioms h1 h2 h3 h4, rfl⟩

/-- Independence and span in the words of the lesson: only the trivial
combination vanishes; the span is the set of all combinations. -/
theorem independent_and_span {n : ℕ} (v : Fin n → V) :
    (LinearIndependent K v ↔
      ∀ c : Fin n → K, ∑ j, c j • v j = 0 → ∀ j, c j = 0) ∧
    ∀ x, x ∈ Submodule.span K (Set.range v) ↔
      ∃ c : Fin n → K, ∑ j, c j • v j = x :=
  ⟨Fintype.linearIndependent_iff,
    fun _ => Submodule.mem_span_range_iff_exists_fun K⟩

/-- **Basis and components.** A list is independent and spans the space
exactly when every vector is a combination of it in one way only. -/
theorem basis_components {n : ℕ} (e : Fin n → V) :
    (LinearIndependent K e ∧ Submodule.span K (Set.range e) = ⊤) ↔
      ∀ x, ∃! c : Fin n → K, ∑ j, c j • e j = x := by
  constructor
  · rintro ⟨hi, hs⟩ x
    have hx : x ∈ Submodule.span K (Set.range e) := hs ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hx
    refine ⟨c, hc, fun d hd => ?_⟩
    funext j
    have h0 : ∑ j, (d j - c j) • e j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [hc, hd, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hi _ h0 j)
  · intro h
    refine ⟨Fintype.linearIndependent_iff.2 fun c hc j => ?_, ?_⟩
    · have h1 := (h 0).unique hc
        (by simp : ∑ j, (0 : Fin n → K) j • e j = 0)
      exact congrFun h1 j
    · rw [Submodule.eq_top_iff']
      intro x
      obtain ⟨c, hc, -⟩ := h x
      exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨c, hc⟩

/-- **One exchange.** If `v` is a combination of `w₁, …, wₙ` in which `wᵢ`
has a coefficient other than zero, then `v` can take the place of `wᵢ`: the
new list spans the same space. -/
theorem exchange_step {n : ℕ} (w : Fin n → V) (c : Fin n → K) (i : Fin n)
    (hi : c i ≠ 0) :
    Submodule.span K (Set.range (Function.update w i (∑ j, c j • w j))) =
      Submodule.span K (Set.range w) := by
  set v := ∑ j, c j • w j with hv
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · simp only [Function.update_of_ne hk]
      exact Submodule.subset_span ⟨k, rfl⟩
  · have hmem : ∀ k, k ≠ i → w k ∈
        Submodule.span K (Set.range (Function.update w i v)) := fun k hk =>
      Submodule.subset_span ⟨k, Function.update_of_ne hk _ _⟩
    have hvm : v ∈ Submodule.span K (Set.range (Function.update w i v)) :=
      Submodule.subset_span ⟨i, Function.update_self _ _ _⟩
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = i
    · subst hk
      have h1 : c k • w k = v - ∑ j ∈ Finset.univ.erase k, c j • w j := by
        rw [hv, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
        abel
      have h2 : w k =
          (c k)⁻¹ • (v - ∑ j ∈ Finset.univ.erase k, c j • w j) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hi, one_smul]
      rw [SetLike.mem_coe, h2]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hvm
        (Submodule.sum_mem _ fun j hj =>
          Submodule.smul_mem _ _ (hmem j (Finset.ne_of_mem_erase hj))))
    · exact hmem k hk

/-- **The exchange theorem.** An independent list is never longer than a list
that spans the space. -/
theorem exchange {m n : ℕ} {v : Fin m → V} {w : Fin n → V}
    (hv : LinearIndependent K v)
    (hw : Submodule.span K (Set.range w) = ⊤) : m ≤ n := by
  classical
  have h := linearIndependent_le_span v hv (Set.range w) hw
  rw [Cardinal.mk_fin, Nat.cast_le] at h
  exact h.trans ((Fintype.card_range_le w).trans_eq (Fintype.card_fin n))

/-- **The dimension.** Two bases of the same space have the same number of
vectors; this number is the dimension. -/
theorem basis_card {m n : ℕ} (e : Basis (Fin m) K V)
    (f : Basis (Fin n) K V) : m = n ∧ finrank K V = m :=
  ⟨le_antisymm (exchange e.linearIndependent f.span_eq)
    (exchange f.linearIndependent e.span_eq),
    by rw [Module.finrank_eq_card_basis e, Fintype.card_fin]⟩

/-- From every finite list that spans the space one can choose a basis. -/
theorem basis_exists {n : ℕ} (w : Fin n → V)
    (hw : Submodule.span K (Set.range w) = ⊤) :
    ∃ (m : ℕ) (a : Fin m → Fin n), Function.Injective a ∧
      LinearIndependent K (w ∘ a) ∧
      Submodule.span K (Set.range (w ∘ a)) = ⊤ := by
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' K w
  have : Finite κ := Finite.of_injective a ha
  obtain ⟨m, ⟨f⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨m, a ∘ f.symm, ha.comp f.symm.injective,
    hi.comp f.symm f.symm.injective, ?_⟩
  rw [← hw, ← hs]
  congr 1
  rw [← Function.comp_assoc, Set.range_comp (w ∘ a), f.symm.range_eq_univ,
    Set.image_univ]

/-- **Completing a basis.** In a space of finite dimension every independent
list is the beginning of a basis. -/
theorem basis_completion {k : ℕ} [FiniteDimensional K V] {u : Fin k → V}
    (hu : LinearIndependent K u) :
    ∃ (r : ℕ) (e : Basis (Fin k ⊕ Fin r) K V), ∀ i, e (Sum.inl i) = u i := by
  have h1 : Finite (Fin k ⊕ Basis.sumExtendIndex hu) :=
    Module.Finite.finite_basis (Basis.sumExtend hu)
  have h2 : Finite (Basis.sumExtendIndex hu) :=
    Finite.of_injective (Sum.inr : _ → Fin k ⊕ _) Sum.inr_injective
  obtain ⟨r, ⟨g⟩⟩ := Finite.exists_equiv_fin (Basis.sumExtendIndex hu)
  refine ⟨r, (Basis.sumExtend hu).reindex
    (Equiv.sumCongr (Equiv.refl _) g), fun i => ?_⟩
  simp only [Basis.sumExtend, Basis.reindex_apply]
  simp
  rfl

/-- In a space of dimension `n` a list of `n` vectors is independent exactly
when it spans the space: one half of the definition of a basis is enough. -/
theorem basis_by_count {n : ℕ} [FiniteDimensional K V]
    (hn : finrank K V = n) (v : Fin n → V) :
    LinearIndependent K v ↔ Submodule.span K (Set.range v) = ⊤ := by
  constructor
  · intro h
    exact h.span_eq_top_of_card_eq_finrank' (by simp [hn])
  · intro h
    exact linearIndependent_of_top_le_span_of_card_eq_finrank h.ge
      (by simp [hn])

/-- The coordinate space `Kⁿ` has the basis `e₁, …, eₙ` and the dimension
`n`. -/
theorem dim_coordinates (n : ℕ) :
    (∀ x : Fin n → K,
      ∃! c : Fin n → K, ∑ j, c j • (Pi.single j 1 : Fin n → K) = x) ∧
      finrank K (Fin n → K) = n := by
  refine ⟨fun x => ⟨x, ?_, fun c hc => ?_⟩, finrank_fin_fun K⟩
  · ext i; simp [Pi.single_apply]
  · rw [← hc]; ext i; simp [Pi.single_apply]

open Polynomial in
/-- The polynomials of degree at most `n` have the basis `1, x, …, xⁿ` and
the dimension `n + 1`. -/
theorem dim_polynomials (n : ℕ) :
    LinearIndependent K (fun i : Fin (n + 1) => (X : K[X]) ^ (i : ℕ)) ∧
      Submodule.span K (Set.range fun i : Fin (n + 1) =>
        (X : K[X]) ^ (i : ℕ)) = degreeLE K n ∧
      finrank K (degreeLE K n) = n + 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h := (basisMonomials K).linearIndependent.comp
      (fun i : Fin (n + 1) => (i : ℕ)) Fin.val_injective
    convert h using 2 with i
    simp [X_pow_eq_monomial]
  · rw [degreeLE_eq_span_X_pow]
    congr 1
    ext p
    simp only [Set.mem_range, Finset.coe_image, Finset.coe_range,
      Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.isLt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  · rw [← degreeLT_succ_eq_degreeLE,
      (degreeLTEquiv K (n + 1)).finrank_eq, finrank_fin_fun]

/-- No finite list spans the space of all polynomials. -/
theorem polynomials_infinite {n : ℕ} (w : Fin n → Polynomial K) :
    Submodule.span K (Set.range w) ≠ ⊤ := fun h =>
  Polynomial.not_finite
    ⟨⟨(Set.finite_range w).toFinset, by rw [Set.Finite.coe_toFinset, h]⟩⟩

end Dimension

/-- Every solution of `y'' + y = 0` is `y(0) cos t + y'(0) sin t`. -/
theorem oscillator_solution {y z : ℝ → ℝ}
    (hy : ∀ t, HasDerivAt y (z t) t) (hz : ∀ t, HasDerivAt z (-y t) t)
    (t : ℝ) : y t = y 0 * Real.cos t + z 0 * Real.sin t := by
  set u : ℝ → ℝ := fun s => y s - (y 0 * Real.cos s + z 0 * Real.sin s)
  set w : ℝ → ℝ := fun s => z s - (-(y 0 * Real.sin s) + z 0 * Real.cos s)
  have hu : ∀ s, HasDerivAt u (w s) s := fun s => by
    have h := (hy s).sub (((Real.hasDerivAt_cos s).const_mul (y 0)).add
      ((Real.hasDerivAt_sin s).const_mul (z 0)))
    refine h.congr_deriv ?_
    simp only [w]; ring
  have hw : ∀ s, HasDerivAt w (-u s) s := fun s => by
    have h := (hz s).sub ((((Real.hasDerivAt_sin s).const_mul (y 0)).neg).add
      ((Real.hasDerivAt_cos s).const_mul (z 0)))
    refine h.congr_deriv ?_
    simp only [u]; ring
  have hE : ∀ s, HasDerivAt (fun r => u r ^ 2 + w r ^ 2) 0 s := fun s => by
    have h := ((hu s).pow 2).add ((hw s).pow 2)
    refine h.congr_deriv ?_
    push_cast; ring
  have hc := is_const_of_deriv_eq_zero (fun s => (hE s).differentiableAt)
    (fun s => (hE s).deriv) t 0
  have h0 : u 0 ^ 2 + w 0 ^ 2 = 0 := by simp [u, w]
  rw [h0] at hc
  have h1 : u t = 0 := by nlinarith [sq_nonneg (u t), sq_nonneg (w t)]
  have h2 : u t = y t - (y 0 * Real.cos t + z 0 * Real.sin t) := rfl
  linarith

/-- The space of the solutions of `y'' + y = 0` on the line. -/
def oscillators : Submodule ℝ (ℝ → ℝ) where
  carrier := {y | ∃ z : ℝ → ℝ, (∀ t, HasDerivAt y (z t) t) ∧
    ∀ t, HasDerivAt z (-y t) t}
  add_mem' := by
    rintro a b ⟨a', ha, ha'⟩ ⟨b', hb, hb'⟩
    refine ⟨a' + b', fun t => (ha t).add (hb t), fun t => ?_⟩
    refine ((ha' t).add (hb' t)).congr_deriv ?_
    simp only [Pi.add_apply]; ring
  zero_mem' := ⟨0, fun t => hasDerivAt_const t 0, fun t => by simp⟩
  smul_mem' := by
    rintro c a ⟨a', ha, ha'⟩
    refine ⟨c • a', fun t => (ha t).const_smul c, fun t => ?_⟩
    refine ((ha' t).const_smul c).congr_deriv ?_
    simp

private theorem oscillator_mem (a b : ℝ) :
    (a • Real.cos + b • Real.sin) ∈ oscillators := by
  refine ⟨fun t => -(a * Real.sin t) + b * Real.cos t, fun t => ?_,
    fun t => ?_⟩
  · refine (((Real.hasDerivAt_cos t).const_smul a).add
      ((Real.hasDerivAt_sin t).const_smul b)).congr_deriv ?_
    simp only [smul_eq_mul]; ring
  · refine ((((Real.hasDerivAt_sin t).const_mul a).neg).add
      ((Real.hasDerivAt_cos t).const_mul b)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The solutions of `y'' + y = 0` form a space with the basis `cos, sin` and
the dimension two. -/
theorem oscillator_dim :
    LinearIndependent ℝ ![Real.cos, Real.sin] ∧
      Submodule.span ℝ (Set.range ![Real.cos, Real.sin]) = oscillators ∧
      finrank ℝ oscillators = 2 := by
  have hi : LinearIndependent ℝ ![Real.cos, Real.sin] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h (Real.pi / 2)
    simp at h0 h1
    exact ⟨h0, h1⟩
  have hs : Submodule.span ℝ (Set.range ![Real.cos, Real.sin]) =
      oscillators := by
    ext y
    rw [Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      simpa using oscillator_mem (c 0) (c 1)
    · rintro ⟨z, hy, hz⟩
      refine ⟨![y 0, z 0], ?_⟩
      funext t
      simpa using (oscillator_solution hy hz t).symm
  refine ⟨hi, hs, ?_⟩
  rw [← hs, finrank_span_eq_card hi, Fintype.card_fin]

/-! ## Linear maps and their matrices -/

section Maps

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- **The definition.** A function `A` from one vector space to another is a
linear map exactly when it respects sums and multiples. -/
theorem linear_map_rules (A : V → W) : (∃ f : V →ₗ[K] W, ⇑f = A) ↔
    (∀ x y, A (x + y) = A x + A y) ∧ ∀ (c : K) x, A (c • x) = c • A x := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨map_add f, map_smul f⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨⟨A, h1⟩, h2⟩, rfl⟩

/-- **A linear map is known from the images of a basis**, and these images can
be chosen at will: for every list `w` there is exactly one linear map with
`f eⱼ = wⱼ`, and it sends `x` to `∑ xⱼ wⱼ`. -/
theorem map_from_basis {n : ℕ} (e : Basis (Fin n) K V) (w : Fin n → W) :
    ∃! f : V →ₗ[K] W, (∀ j, f (e j) = w j) ∧
      ∀ x, f x = ∑ j, e.repr x j • w j := by
  refine ⟨e.constr K w, ⟨e.constr_basis K w, fun x => ?_⟩, fun g hg => ?_⟩
  · rw [e.constr_apply_fintype K]; rfl
  · refine e.ext fun j => ?_
    rw [hg.1 j, e.constr_basis]

/-- **The matrix of a linear map** in a basis `e` of `V` and a basis `f` of
`W`: column number `j` holds the components of `A eⱼ`, and then the components
of `A x` are the products of the rows with the components of `x`. -/
theorem matrix_in_bases {m n : ℕ} (e : Basis (Fin n) K V)
    (f : Basis (Fin m) K W) (A : V →ₗ[K] W) :
    (∀ j, A (e j) = ∑ i, LinearMap.toMatrix e f A i j • f i) ∧
      ∀ x i, f.repr (A x) i =
        ∑ j, LinearMap.toMatrix e f A i j * e.repr x j := by
  constructor
  · intro j
    simp only [LinearMap.toMatrix_apply]
    exact (f.sum_repr (A (e j))).symm
  · intro x i
    exact (congrFun (LinearMap.toMatrix_mulVec_repr e f A x) i).symm

/-- `A` is the matrix of the linear map `f` exactly when column number `j` of
`A` is the image of the basis vector `eⱼ`, for every `j`. -/
theorem matrix_of_map {m n : ℕ} (f : (Fin n → K) →ₗ[K] (Fin m → K))
    (A : Matrix (Fin m) (Fin n) K) :
    (∀ x, f x = A *ᵥ x) ↔ ∀ i j, A i j = f (Pi.single j 1) i := by
  constructor
  · intro h i j
    rw [h]; simp
  · intro h x
    have hA : A = LinearMap.toMatrix' f := by
      ext i j
      rw [h, LinearMap.toMatrix'_apply]
    rw [hA, LinearMap.toMatrix'_mulVec]

/-- The derivative on the polynomials `a + bx + cx²`, in the basis
`1, x, x²`: the columns are the components of `0`, `1`, `2x`. The third power
of the matrix is zero. -/
theorem derivative_matrix (a b c x : ℝ) :
    !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0] *ᵥ ![a, b, c] = ![b, 2 * c, 0] ∧
      HasDerivAt (fun x => a + b * x + c * x ^ 2)
        (b + 2 * c * x + 0 * x ^ 2) x ∧
      !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0] ^ 3 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · refine ((((hasDerivAt_id' x).const_mul b).const_add a).add
      ((hasDerivAt_pow 2 x).const_mul c)).congr_deriv ?_
    push_cast; ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The derivative on the functions `a cos t + b sin t`, in the basis
`cos, sin`, and its square, which is `-1`. -/
theorem derivative_turn (a b t : ℝ) :
    !![(0:ℝ), 1; -1, 0] *ᵥ ![a, b] = ![b, -a] ∧
      HasDerivAt (fun t => a * Real.cos t + b * Real.sin t)
        (b * Real.cos t + -a * Real.sin t) t ∧
      !![(0:ℝ), 1; -1, 0] * !![(0:ℝ), 1; -1, 0] = -1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · refine (((Real.hasDerivAt_cos t).const_mul a).add
      ((Real.hasDerivAt_sin t).const_mul b)).congr_deriv ?_
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ]

/-- **The product of two matrices is the matrix of the composition**, first
`B` and then `A`; its entries are the products of the rows of `A` with the
columns of `B`. -/
theorem product_is_composition {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K)
    (B : Matrix (Fin m) (Fin n) K) :
    (∀ x, (A * B) *ᵥ x = A *ᵥ (B *ᵥ x)) ∧
      ∀ i k, (A * B) i k = ∑ j, A i j * B j k :=
  ⟨fun x => (Matrix.mulVec_mulVec x A B).symm, fun _ _ => Matrix.mul_apply⟩

/-- The order matters. The quarter turn `R` after the mirror `S` in the first
axis keeps `(1, 1)` and reverses `(1, -1)`: it is the mirror in the line
`x₂ = x₁`. The mirror after the quarter turn is the mirror in the line
`x₂ = -x₁`. -/
theorem order_matters :
    !![(0:ℝ), -1; 1, 0] * !![1, 0; 0, -1] = !![0, 1; 1, 0] ∧
      !![1, 0; 0, -1] * !![(0:ℝ), -1; 1, 0] = !![0, -1; -1, 0] ∧
      !![(0:ℝ), 1; 1, 0] *ᵥ ![1, 1] = ![1, 1] ∧
      !![(0:ℝ), 1; 1, 0] *ᵥ ![1, -1] = -![1, -1] ∧
      !![(0:ℝ), -1; -1, 0] *ᵥ ![1, -1] = ![1, -1] ∧
      !![(0:ℝ), -1; -1, 0] *ᵥ ![1, 1] = -![1, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- The trace does not see the order of two factors: both sides are the sum of
all products `aᵢⱼ bⱼᵢ`. -/
theorem trace_product {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (B : Matrix (Fin n) (Fin m) K) :
    (A * B).trace = ∑ i, ∑ j, A i j * B j i ∧
      (A * B).trace = (B * A).trace :=
  ⟨by simp [Matrix.trace, Matrix.mul_apply], Matrix.trace_mul_comm A B⟩

/-- Kernel and image. A linear map is one-to-one exactly when only `0` is sent
to `0`; the image of a matrix is the span of its columns, and the rank is the
dimension of the image. -/
theorem kernel_and_image {m n : ℕ} (f : V →ₗ[K] W)
    (A : Matrix (Fin m) (Fin n) K) :
    (Function.Injective f ↔ ∀ x, f x = 0 → x = 0) ∧
      LinearMap.range A.mulVecLin =
        Submodule.span K (Set.range fun j i => A i j) ∧
      A.rank = finrank K (LinearMap.range A.mulVecLin) :=
  ⟨injective_iff_map_eq_zero f, Matrix.range_mulVecLin A,
    (Matrix.finrank_range_mulVecLin A).symm⟩

/-- **The proof by completing a basis.** Let `u₁, …, uₖ, v₁, …, vᵣ` be a basis
of `V` whose first `k` vectors span the kernel of `f`. Then the images of
`v₁, …, vᵣ` are a basis of the image of `f`. -/
theorem completed_basis {k r : ℕ} (e : Basis (Fin k ⊕ Fin r) K V)
    (f : V →ₗ[K] W)
    (h : Submodule.span K (Set.range (e ∘ Sum.inl)) = LinearMap.ker f) :
    LinearIndependent K (f ∘ e ∘ Sum.inr) ∧
      Submodule.span K (Set.range (f ∘ e ∘ Sum.inr)) = LinearMap.range f := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∑ j, c j • e (Sum.inr j) ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sum]
      simpa using hc
    rw [← h, Submodule.mem_span_range_iff_exists_fun] at h1
    obtain ⟨d, hd⟩ := h1
    have h2 : ∑ i, Sum.elim (fun i => -d i) c i • e i = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, neg_smul,
        Finset.sum_neg_distrib]
      rw [← hd]
      simp
    intro j
    exact Fintype.linearIndependent_iff.1 e.linearIndependent _ h2 (Sum.inr j)
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨e (Sum.inr j), rfl⟩
    · rintro _ ⟨x, rfl⟩
      rw [← e.sum_repr x, map_sum, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_)
        (Submodule.sum_mem _ fun j _ => ?_)
      · have : e (Sum.inl i) ∈ LinearMap.ker f := by
          rw [← h]; exact Submodule.subset_span ⟨i, rfl⟩
        rw [map_smul, LinearMap.mem_ker.1 this, smul_zero]
        exact Submodule.zero_mem _
      · rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **Rank and nullity.** The dimension of the kernel and the dimension of the
image add up to the dimension of the space the map starts from. -/
theorem rank_nullity [FiniteDimensional K V] (f : V →ₗ[K] W) :
    finrank K (LinearMap.ker f) + finrank K (LinearMap.range f) =
      finrank K V := by
  rw [add_comm]; exact LinearMap.finrank_range_add_finrank_ker f

/-- Rank and nullity for the matrix of the derivative on `a + bx + cx²`: the
kernel is the constants, the image is the polynomials of degree at most one,
and `1 + 2 = 3`. -/
theorem derivative_rank :
    (∀ v, !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0] *ᵥ v = 0 ↔
      v 1 = 0 ∧ v 2 = 0) ∧
    (∀ w, (∃ v, !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0] *ᵥ v = w) ↔ w 2 = 0) ∧
    !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0].rank = 2 ∧
    finrank ℝ (LinearMap.ker
      !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0].mulVecLin) = 1 := by
  have hN : ∀ v, !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0] *ᵥ v =
      ![v 1, 2 * v 2, 0] := fun v => by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  have hr : !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0].rank = 2 := by eval_rank
  refine ⟨fun v => ?_, fun w => ?_, hr, ?_⟩
  · rw [hN]
    constructor
    · intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨h1, h2⟩
      ext i; fin_cases i <;> simp [h1, h2]
  · constructor
    · rintro ⟨v, rfl⟩
      rw [hN]; rfl
    · intro h
      refine ⟨![0, w 0, w 1 / 2], ?_⟩
      rw [hN]
      ext i; fin_cases i <;> simp [h]
      field_simp
  · have h := LinearMap.finrank_range_add_finrank_ker
      !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0].mulVecLin
    rw [Matrix.finrank_range_mulVecLin, hr, finrank_fin_fun] at h
    omega

/-- For a map of a space of finite dimension into itself, one-to-one and onto
are the same. -/
theorem one_to_one_iff_onto [FiniteDimensional K V] (f : V →ₗ[K] V) :
    Function.Injective f ↔ Function.Surjective f :=
  LinearMap.injective_iff_surjective

open Polynomial in
/-- On all polynomials the derivative is onto and not one-to-one: it sends
exactly the constants to zero. There the dimension is infinite. -/
theorem derivative_on_all :
    Function.Surjective (derivative (R := ℝ)) ∧
      ¬ Function.Injective (derivative (R := ℝ)) ∧
      ∀ p : ℝ[X], derivative p = 0 ↔ ∃ c, p = C c := by
  refine ⟨fun p => ?_, fun h => ?_, fun p => ⟨fun h => ?_, ?_⟩⟩
  · induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ a b⟩
    | monomial n a =>
      refine ⟨monomial (n + 1) (a / (n + 1)), ?_⟩
      rw [derivative_monomial, Nat.add_sub_cancel]
      congr 1
      push_cast
      field_simp
  · have h1 : (1 : ℝ[X]) = 0 := h (by simp)
    exact one_ne_zero h1
  · exact ⟨p.coeff 0,
      eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.1 h)⟩
  · rintro ⟨c, rfl⟩
    exact derivative_C

/-- **Change of basis.** Let the columns of `P` be the vectors of the basis
`e'` written in the basis `e`. Then `P` is invertible, the old components are
`x = P x'`, the new ones `x' = P⁻¹ x`, and the matrix `A` of a map becomes
`P⁻¹ A P`. -/
theorem change_of_basis {n : ℕ} (e e' : Basis (Fin n) K V)
    (f : V →ₗ[K] V) (P : Matrix (Fin n) (Fin n) K)
    (hP : ∀ j, e' j = ∑ i, P i j • e i) :
    P.det ≠ 0 ∧
      (∀ x, ⇑(e.repr x) = P *ᵥ e'.repr x ∧ ⇑(e'.repr x) = P⁻¹ *ᵥ e.repr x) ∧
      LinearMap.toMatrix e' e' f = P⁻¹ * LinearMap.toMatrix e e f * P := by
  have hPe : P = e.toMatrix e' := by
    ext i j
    rw [Basis.toMatrix_apply, hP j]
    simp [Finsupp.single_apply]
  have h1 : e'.toMatrix e * P = 1 := by
    rw [hPe]; exact e'.toMatrix_mul_toMatrix_flip e
  have h2 : P⁻¹ = e'.toMatrix e := Matrix.inv_eq_left_inv h1
  refine ⟨fun h0 => ?_, fun x => ⟨?_, ?_⟩, ?_⟩
  · have h3 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h3
    exact zero_ne_one h3
  · rw [hPe, Basis.toMatrix_mulVec_repr]
  · rw [h2, Basis.toMatrix_mulVec_repr]
  · rw [h2, hPe, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]

/-- The trace, the determinant and the rank belong to the map: they are the
same for `A` and for `P⁻¹ A P`. -/
theorem invariants {n : ℕ} (A P : Matrix (Fin n) (Fin n) K)
    (hP : P.det ≠ 0) :
    (P⁻¹ * A * P).trace = A.trace ∧ (P⁻¹ * A * P).det = A.det ∧
      (P⁻¹ * A * P).rank = A.rank := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hP
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mul_nonsing_inv P hu,
      one_mul]
  · rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
      Matrix.nonsing_inv_mul P hu, Matrix.det_one, one_mul]
  · rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
        (Matrix.isUnit_nonsing_inv_det P hu)]

/-- A mirror of the plane sends one vector of a basis to itself and the other
one to its opposite. In every basis its trace is `0` and its determinant
`-1`. -/
theorem mirror_invariants (e e' : Basis (Fin 2) K V) (f : V →ₗ[K] V)
    (h0 : f (e 0) = e 0) (h1 : f (e 1) = -e 1) :
    LinearMap.toMatrix e e f = !![1, 0; 0, -1] ∧
      (LinearMap.toMatrix e' e' f).trace = 0 ∧
      (LinearMap.toMatrix e' e' f).det = -1 := by
  have h : LinearMap.toMatrix e e f = !![1, 0; 0, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [h0, h1]
  refine ⟨h, ?_, ?_⟩
  · rw [← LinearMap.trace_eq_matrix_trace K e' f,
      LinearMap.trace_eq_matrix_trace K e f, h]
    simp [Matrix.trace_fin_two]
  · rw [LinearMap.det_toMatrix, ← LinearMap.det_toMatrix e f, h]
    simp [Matrix.det_fin_two]

end Maps

/-- The example of the figure, the map `x ↦ (x₁ + 2x₂)(1, 1)`: a point off
the line of the image has no original, a point `(c, c)` of it has the whole
line `x₁ + 2x₂ = c`. -/
theorem rank_one_map (x y b c : ℝ) :
    (!![(1:ℝ), 2; 1, 2] *ᵥ ![x, y] = ![b, c] ↔ b = c ∧ x + 2 * y = c) ∧
      !![(1:ℝ), 2; 1, 2].rank = 1 := by
  refine ⟨?_, by eval_rank⟩
  have h : !![(1:ℝ), 2; 1, 2] *ᵥ ![x, y] = ![x + 2 * y, x + 2 * y] := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [h]
  constructor
  · intro h
    have h0 : x + 2 * y = b := congrFun h 0
    have h1 : x + 2 * y = c := congrFun h 1
    exact ⟨h0.symm.trans h1, h1⟩
  · rintro ⟨rfl, h⟩
    rw [h]

/-- The same map in the basis `(1, 1)`, `(-2, 1)`: its matrix is
`diag(3, 0)`. -/
theorem rank_one_new_basis :
    !![(1:ℝ), -2; 1, 1]⁻¹ = !![1 / 3, 2 / 3; -1 / 3, 1 / 3] ∧
      !![(1:ℝ), -2; 1, 1]⁻¹ * !![1, 2; 1, 2] * !![1, -2; 1, 1] =
        !![3, 0; 0, 0] := by
  have h : !![(1:ℝ), -2; 1, 1]⁻¹ = !![1 / 3, 2 / 3; -1 / 3, 1 / 3] := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num
  refine ⟨h, ?_⟩
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-! ## Systems of linear equations -/

section Systems

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {m n : ℕ}

/-- **The three row steps** are products from the left with a matrix `E`:
adding `c` times the row `j` to the row `i` (`det E = 1`), exchanging two rows
(`det E = -1`), multiplying a row by `c` (`det E = c`). So `E` is invertible,
in the last case for `c ≠ 0`. -/
theorem row_steps (A : Matrix (Fin m) (Fin n) K) {i j : Fin m} (hij : i ≠ j)
    (c : K) :
    (∃ E : Matrix (Fin m) (Fin m) K, E.det = 1 ∧
      E * A = A.updateRow i (A i + c • A j)) ∧
    (∃ E : Matrix (Fin m) (Fin m) K, E.det = -1 ∧
      E * A = A.submatrix (Equiv.swap i j) id) ∧
    ∃ E : Matrix (Fin m) (Fin m) K, E.det = c ∧
      E * A = A.updateRow i (c • A i) := by
  refine ⟨⟨Matrix.transvection i j c, Matrix.det_transvection_of_ne i j hij c,
    ?_⟩, ⟨(Equiv.swap i j).permMatrix K, ?_,
      PEquiv.toMatrix_toPEquiv_mul _ _⟩,
    ⟨Matrix.diagonal (Function.update 1 i c), ?_, ?_⟩⟩
  · ext a b
    by_cases ha : a = i
    · subst ha
      simp [Matrix.transvection_mul_apply_same]
    · simp [Matrix.transvection_mul_apply_of_ne, ha]
  · rw [Matrix.det_permutation, Equiv.Perm.sign_swap hij]
    simp
  · rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  · ext a b
    rw [Matrix.diagonal_mul]
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha]

/-- A step of the elimination multiplies both sides by an invertible matrix
`E`, and the set of the solutions stays the same. -/
theorem elimination_step (E : Matrix (Fin m) (Fin m) K) (hE : E.det ≠ 0)
    (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K) (b : Fin m → K) :
    (E * A) *ᵥ x = E *ᵥ b ↔ A *ᵥ x = b := by
  have hu : IsUnit E.det := isUnit_iff_ne_zero.2 hE
  constructor
  · intro h
    have h1 := congrArg (fun y => E⁻¹ *ᵥ y) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul_cancel_left E _ hu,
      Matrix.nonsing_inv_mul E hu] using h1
  · rintro rfl
    rw [Matrix.mulVec_mulVec]

/-- **The staircase.** A matrix has echelon form exactly when, of any two
rows, the lower one is zero or begins further to the right than the upper
one. -/
theorem staircase_iff (B : Matrix (Fin m) (Fin n) K) :
    B.IsRowEchelon ↔ ∀ i₁ i₂, i₁ < i₂ → B i₂ = 0 ∨
      ∃ c₁ c₂, c₁ < c₂ ∧ B.IsLeadingEntry i₁ c₁ ∧ B.IsLeadingEntry i₂ c₂ := by
  constructor
  · intro h i₁ i₂ hi
    by_cases h2 : B i₂ = 0
    · exact Or.inl h2
    · right
      have h1 : B i₁ ≠ 0 := fun h0 => h2 (h.row_eq_zero_of_lt hi h0)
      obtain ⟨c₁, hc₁⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.1 h1
      obtain ⟨c₂, hc₂⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.1 h2
      refine ⟨c₁, c₂, ?_, hc₁, hc₂⟩
      by_contra hle
      exact hc₂.2 (h hi fun j hj => hc₁.1 j (hj.trans_le (not_lt.1 hle)))
  · intro h i₁ i₂ hi j hj
    rcases h i₁ i₂ hi with h0 | ⟨c₁, c₂, hc, h1, h2⟩
    · rw [h0]; rfl
    · refine h2.1 j ?_
      by_contra hle
      exact h1.2 (hj c₁ (hc.trans_le (not_lt.1 hle)))

private lemma clear_column (A : Matrix (Fin (m + 1)) (Fin (n + 1)) K)
    {p : Fin (m + 1)} (hp : A p 0 ≠ 0) :
    ∃ F : Matrix (Fin (m + 1)) (Fin (m + 1)) K, F.det ≠ 0 ∧
      (F * A) 0 0 ≠ 0 ∧ ∀ i : Fin m, (F * A) i.succ 0 = 0 := by
  set S : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    (Equiv.swap 0 p).permMatrix K with hS
  have hSA : S * A = A.submatrix (Equiv.swap 0 p) id :=
    PEquiv.toMatrix_toPEquiv_mul _ _
  have h0 : (S * A) 0 0 ≠ 0 := by rw [hSA]; simpa using hp
  set B := S * A
  let C : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
    Matrix.of (Fin.cons (Pi.single 0 1) fun i =>
      Fin.cons (-(B i.succ 0 / B 0 0)) (Pi.single i 1))
  have hC : C.det = 1 := by
    have h1 : C.submatrix Fin.succ Fin.succ = 1 := by
      ext i j
      simp [C, Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero, h1]
    simp [C]
  have hSd : S.det ≠ 0 := by
    rw [hS, Matrix.det_permutation]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap 0 p)) with h | h
    all_goals rw [h]; simp
  refine ⟨C * S, by rw [Matrix.det_mul, hC, one_mul]; exact hSd, ?_, ?_⟩
  · rw [Matrix.mul_assoc]
    change (C * B) 0 0 ≠ 0
    simpa only [Matrix.mul_apply, C, Fin.sum_univ_succ, Matrix.of_apply,
      Fin.cons_zero, Pi.single_eq_same, one_mul, ne_eq, Fin.succ_ne_zero,
      not_false_eq_true, Pi.single_eq_of_ne, zero_mul,
      Finset.sum_const_zero, add_zero] using h0
  · intro i
    rw [Matrix.mul_assoc]
    change (C * B) i.succ 0 = 0
    simp [Matrix.mul_apply, C, Fin.sum_univ_succ, Pi.single_apply]
    field_simp
    ring

/-- **Elimination always ends.** For every matrix `A` there is an invertible
`E` such that `EA` has the form of a staircase: an entry of a lower row is
zero whenever a higher row is zero everywhere to the left of its column. -/
theorem elimination_ends : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) K),
    ∃ E : Matrix (Fin m) (Fin m) K, E.det ≠ 0 ∧ (E * A).IsRowEchelon
  | m, 0, A => ⟨1, by simp, fun _ _ _ j => j.elim0⟩
  | m, n + 1, A => by
    by_cases h0 : ∀ i, A i 0 = 0
    · obtain ⟨E, hE, h⟩ := elimination_ends (A.submatrix id Fin.succ)
      refine ⟨E, hE, fun i₁ i₂ hi j => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        simp [Matrix.mul_apply, h0]
      · intro hj
        exact h hi fun j₁ hj₁ => hj j₁.succ (Fin.succ_lt_succ_iff.2 hj₁)
    · obtain ⟨p, hp⟩ := not_forall.1 h0
      obtain _ | m := m
      · exact p.elim0
      obtain ⟨F, hF, h00, hcol⟩ := clear_column A hp
      set B := F * A
      obtain ⟨E, hE, h⟩ := elimination_ends (B.submatrix Fin.succ Fin.succ)
      let G : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
        Matrix.of (Fin.cons (Pi.single 0 1) fun i => Fin.cons 0 (E i))
      have hG : G.det = E.det := by
        have h1 : G.submatrix Fin.succ Fin.succ = E := by
          ext i j
          simp [G]
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove_zero,
          h1]
        simp [G]
      have hG0 : ∀ j, (G * B) 0 j = B 0 j := fun j => by
        simp [Matrix.mul_apply, G, Fin.sum_univ_succ]
      have hGs : ∀ i j, (G * B) i.succ j = ∑ k, E i k * B k.succ j :=
        fun i j => by simp [Matrix.mul_apply, G, Fin.sum_univ_succ]
      refine ⟨G * F, by rw [Matrix.det_mul, hG]; exact mul_ne_zero hE hF, ?_⟩
      rw [Matrix.mul_assoc]
      change (G * B).IsRowEchelon
      intro i₁ i₂
      refine Fin.cases (fun hi => absurd hi (Fin.not_lt_zero i₁))
        (fun i₂ hi j => ?_) i₂
      refine Fin.cases (fun _ => by simp [hGs, hcol]) (fun j hj => ?_) j
      revert hi hj
      refine Fin.cases (fun _ hj => ?_) (fun i₁ hi hj => ?_) i₁
      · exact absurd ((hG0 0).symm.trans (hj 0 (Fin.succ_pos j))) h00
      · rw [hGs]
        refine h (Fin.succ_lt_succ_iff.1 hi) fun j₁ hj₁ => ?_
        have := hj j₁.succ (Fin.succ_lt_succ_iff.2 hj₁)
        rwa [hGs] at this

private lemma pivot_function (B : Matrix (Fin m) (Fin n) K)
    (h : B.IsRowEchelon) : ∃ l : Fin m → WithTop (Fin n),
      B.IsPivotedBy l ∧ ∀ i, l i ≠ ⊤ ↔ B i ≠ 0 := by
  classical
  have hex : ∀ i, ∃ a : WithTop (Fin n),
      (∀ j : Fin n, (j : WithTop (Fin n)) < a → B i j = 0) ∧
      ∀ c : Fin n, a = c → B i c ≠ 0 := by
    intro i
    by_cases h0 : B i = 0
    · exact ⟨⊤, fun j _ => by rw [h0]; rfl, fun c hc => absurd hc (by simp)⟩
    · obtain ⟨c, hc⟩ := Matrix.row_ne_zero_iff_exists_isLeadingEntry.1 h0
      refine ⟨c, fun j hj => hc.1 j (WithTop.coe_lt_coe.1 hj), fun d hd => ?_⟩
      rw [← WithTop.coe_inj.1 hd]; exact hc.2
  choose l hl using hex
  have hp : B.IsPivotedBy l := ⟨h, hl⟩
  exact ⟨l, hp, fun i => not_congr hp.eq_top_iff⟩

/-- **The rank is the number of steps.** If an invertible `E` brings `A` to
echelon form, then the rank of `A` is the number of the rows of `EA` other
than zero, that is, the number of the pivots. -/
theorem rank_counts_pivots [DecidableEq K] (A : Matrix (Fin m) (Fin n) K)
    {E : Matrix (Fin m) (Fin m) K} (hE : E.det ≠ 0)
    (h : (E * A).IsRowEchelon) :
    A.rank = (Finset.univ.filter fun i => (E * A) i ≠ 0).card := by
  obtain ⟨l, hl, hl0⟩ := pivot_function _ h
  rw [← Matrix.rank_mul_eq_right_of_isUnit_det E A (isUnit_iff_ne_zero.2 hE),
    hl.rank_eq]
  congr 1
  ext i
  simp [hl0]

private lemma back_substitution {B : Matrix (Fin m) (Fin n) K}
    {x : Fin n → K} (hx : B *ᵥ x = 0)
    (h0 : ∀ j, (∀ i, ¬ B.IsLeadingEntry i j) → x j = 0) : x = 0 := by
  classical
  by_contra hne
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 hne
  obtain ⟨j, hj, hmax⟩ :=
    (Finset.univ.filter fun j => x j ≠ 0).exists_max_image id
      ⟨j₀, by simpa using hj₀⟩
  have hj' : x j ≠ 0 := by simpa using hj
  have hr : ∀ k, j < k → x k = 0 := fun k hk => by
    by_contra hk0
    exact absurd (hmax k (by simpa using hk0)) (not_le.2 hk)
  obtain ⟨i, hi⟩ : ∃ i, B.IsLeadingEntry i j := by
    by_contra hno
    exact hj' (h0 j (not_exists.1 hno))
  have h1 : ∑ k, B i k * x k = 0 := congrFun hx i
  rw [Finset.sum_eq_single j] at h1
  · exact mul_ne_zero hi.2 hj' h1
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · rw [hi.1 k hlt, zero_mul]
    · rw [hr k hgt, mul_zero]
  · simp

/-- **The free unknowns.** Let `B` be a staircase and let `Bx = c` have a
solution. The unknowns that stand in a column without a pivot can be chosen at
will, and every choice belongs to exactly one solution. -/
theorem free_unknowns {B : Matrix (Fin m) (Fin n) K} (h : B.IsRowEchelon)
    {x₀ : Fin n → K} {c : Fin m → K} (hx : B *ᵥ x₀ = c) (t : Fin n → K) :
    ∃! x, B *ᵥ x = c ∧
      ∀ j, (∀ i, ¬ B.IsLeadingEntry i j) → x j = t j := by
  classical
  let F := {j : Fin n // ∀ i, ¬ B.IsLeadingEntry i j}
  let M : LinearMap.ker B.mulVecLin →ₗ[K] (F → K) :=
    (LinearMap.funLeft K K (Subtype.val : F → Fin n)).comp
      (LinearMap.ker B.mulVecLin).subtype
  have hM : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨k, hk⟩ h0
    have h1 : k = 0 := back_substitution hk fun j hj =>
      congrFun h0 (⟨j, hj⟩ : F)
    exact Subtype.ext h1
  obtain ⟨l, hl, -⟩ := pivot_function B h
  have hcard : B.rank ≤
      Fintype.card {j : Fin n // ¬ ∀ i, ¬ B.IsLeadingEntry i j} := by
    rw [hl.rank_eq, ← Fintype.card_subtype]
    refine Fintype.card_le_of_injective
      (fun i => ⟨(l i.1).untop i.2, fun hno => hno i.1 (hl.isLeadingEntry
        (WithTop.coe_untop (l i.1) i.2).symm)⟩) fun i i' hii => ?_
    have h1 : l i.1 = l i'.1 := by
      have h2 := congrArg (fun j => ((j.1 : Fin n) : WithTop (Fin n))) hii
      simpa using h2
    exact Subtype.ext (hl.strictMonoOn.injOn i.2 i'.2 h1)
  have hrn : B.rank + finrank K (LinearMap.ker B.mulVecLin) = n := by
    rw [← Matrix.finrank_range_mulVecLin,
      LinearMap.finrank_range_add_finrank_ker, finrank_fin_fun]
  have hF : Fintype.card F +
      Fintype.card {j : Fin n // ¬ ∀ i, ¬ B.IsLeadingEntry i j} = n := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have := Fintype.card_subtype_le
      fun j : Fin n => ∀ i, ¬ B.IsLeadingEntry i j
    rw [Fintype.card_fin] at this
    change Fintype.card F + (n - Fintype.card F) = n
    exact Nat.add_sub_cancel' this
  have hle := LinearMap.finrank_le_finrank_of_injective hM
  rw [finrank_pi] at hle
  have hdim : finrank K (LinearMap.ker B.mulVecLin) = finrank K (F → K) := by
    rw [finrank_pi]; omega
  have hsurj : Function.Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hM
  obtain ⟨⟨k, hk⟩, hkt⟩ := hsurj fun j => t j.1 - x₀ j.1
  have hk' : B *ᵥ k = 0 := hk
  refine ⟨x₀ + k, ⟨by rw [Matrix.mulVec_add, hx, hk', add_zero],
    fun j hj => ?_⟩, ?_⟩
  · have h1 : k j = t j - x₀ j := congrFun hkt (⟨j, hj⟩ : F)
    rw [Pi.add_apply, h1]; ring
  · rintro y ⟨hy, hyt⟩
    have h1 : y - (x₀ + k) = 0 := by
      refine back_substitution (B := B) ?_ fun j hj => ?_
      · rw [Matrix.mulVec_sub, Matrix.mulVec_add, hy, hx, hk']; simp
      · have h2 : k j = t j - x₀ j := congrFun hkt (⟨j, hj⟩ : F)
        rw [Pi.sub_apply, Pi.add_apply, hyt j hj, h2]; ring
    exact sub_eq_zero.1 h1

/-- The augmented matrix `(A | b)`: the column `b` is written after the
columns of `A`. -/
def augmented (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    Matrix (Fin m) (Fin n ⊕ Fin 1) K :=
  Matrix.fromCols A (Matrix.of fun i _ => b i)

private lemma augmented_mulVec (A : Matrix (Fin m) (Fin n) K)
    (b : Fin m → K) (v : Fin n ⊕ Fin 1 → K) :
    augmented A b *ᵥ v = A *ᵥ (v ∘ Sum.inl) + v (Sum.inr 0) • b := by
  rw [augmented, Matrix.fromCols_mulVec]
  congr 1
  ext i
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **When a system has a solution.** `Ax = b` is solvable exactly when `b` is
a combination of the columns of `A`, and exactly when the column `b` does not
raise the rank. -/
theorem solvable_iff_rank (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    ((∃ x, A *ᵥ x = b) ↔
      b ∈ Submodule.span K (Set.range fun j i => A i j)) ∧
    ((∃ x, A *ᵥ x = b) ↔ (augmented A b).rank = A.rank) := by
  have h0 : (∃ x, A *ᵥ x = b) ↔ b ∈ LinearMap.range A.mulVecLin := Iff.rfl
  refine ⟨by rw [h0, Matrix.range_mulVecLin]; rfl, ?_⟩
  have hle : LinearMap.range A.mulVecLin ≤
      LinearMap.range (augmented A b).mulVecLin := by
    rintro _ ⟨x, rfl⟩
    refine ⟨Sum.elim x 0, ?_⟩
    rw [Matrix.mulVecLin_apply, augmented_mulVec]
    simp
  rw [h0, ← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin]
  constructor
  · intro hb
    have heq : LinearMap.range (augmented A b).mulVecLin =
        LinearMap.range A.mulVecLin := by
      refine le_antisymm ?_ hle
      rintro _ ⟨v, rfl⟩
      rw [Matrix.mulVecLin_apply, augmented_mulVec]
      exact Submodule.add_mem _ ⟨v ∘ Sum.inl, rfl⟩
        (Submodule.smul_mem _ _ hb)
    rw [heq]
  · intro hr
    rw [Submodule.eq_of_le_of_finrank_eq hle hr.symm]
    refine ⟨Sum.elim 0 1, ?_⟩
    rw [Matrix.mulVecLin_apply, augmented_mulVec]
    simp

/-- **One solution plus the kernel.** Let `f` be linear, between any two
spaces. If `f x₀ = b`, then all the solutions of `f x = b` are the vectors
`x₀ + k` with `f k = 0`. -/
theorem solution_set (f : V →ₗ[K] W) {x₀ : V} {b : W} (h : f x₀ = b) :
    {x | f x = b} = {x | ∃ k ∈ LinearMap.ker f, x = x₀ + k} := by
  ext x
  constructor
  · intro hx
    refine ⟨x - x₀, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hx, h, sub_self]
  · rintro ⟨k, hk, rfl⟩
    change f (x₀ + k) = b
    rw [map_add, h, LinearMap.mem_ker.1 hk, add_zero]

end Systems

/-- The matrix of the worked system. -/
def sysA : Matrix (Fin 3) (Fin 4) ℝ := !![1, 2, 1, 1; 2, 4, 3, 1; 1, 2, 2, 0]

/-- The elimination of the worked system in one step: the invertible matrix
`E` brings the table `(A | b)`, for every right side `b`, to a staircase with
the last row `0 0 0 0 | b₁ - b₂ + b₃`. -/
theorem system_elimination (p q r : ℝ) :
    !![(1:ℝ), 0, 0; -2, 1, 0; 1, -1, 1] *
        !![1, 2, 1, 1, p; 2, 4, 3, 1, q; 1, 2, 2, 0, r] =
      !![1, 2, 1, 1, p; 0, 0, 1, -1, q - 2 * p; 0, 0, 0, 0, p - q + r] ∧
      !![(1:ℝ), 0, 0; -2, 1, 0; 1, -1, 1].det = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring
  · simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]

/-- The worked system: its solutions are `(3, 0, 1, 0)` plus all combinations
of `(-2, 1, 0, 0)` and `(-2, 0, 1, 1)`. -/
theorem system_solution (x : Fin 4 → ℝ) : sysA *ᵥ x = ![4, 9, 5] ↔
    ∃ s t : ℝ, x = ![3, 0, 1, 0] + s • ![-2, 1, 0, 0] +
      t • ![-2, 0, 1, 1] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [sysA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] at h0 h1
    refine ⟨x 1, x 3, ?_⟩
    ext i
    fin_cases i <;> simp
    · linarith
    · linarith
  · rintro ⟨s, t, rfl⟩
    ext i
    fin_cases i <;>
      simp [sysA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

/-- The rank of the worked system is two and its kernel has dimension two:
together four, the number of the unknowns. -/
theorem system_rank :
    sysA.rank = 2 ∧ finrank ℝ (LinearMap.ker sysA.mulVecLin) = 2 := by
  have h2 : sysA.rank = 2 := by
    rw [sysA]; eval_rank
  refine ⟨h2, ?_⟩
  have h := LinearMap.finrank_range_add_finrank_ker sysA.mulVecLin
  rw [Matrix.finrank_range_mulVecLin, h2, finrank_fin_fun] at h
  omega

/-! ## The determinant -/

section Determinant

variable {K : Type*} [Field K] {n : ℕ}

/-- The first two properties of the determinant, for a function `D` of `n`
columns `a 0, …, a (n-1)`: linear in each column, and a change of the sign
when two columns are exchanged. -/
structure IsAlternating (D : (Fin n → Fin n → K) → K) : Prop where
  add : ∀ a j u v, D (Function.update a j (u + v)) =
    D (Function.update a j u) + D (Function.update a j v)
  smul : ∀ a j (c : K) u, D (Function.update a j (c • u)) =
    c * D (Function.update a j u)
  swap : ∀ a i j, i ≠ j → D (a ∘ Equiv.swap i j) = -D a

/-- The three properties of the determinant: the two above and the value `1`
on the basis. -/
structure IsDeterminant (D : (Fin n → Fin n → K) → K) : Prop
    extends IsAlternating D where
  one : D (fun j => Pi.single j 1) = 1

private lemma basis_det (a : Fin n → Fin n → K) :
    (Pi.basisFun K (Fin n)).det a = (Matrix.of fun i j => a j i).det := by
  rw [Basis.det_apply]
  congr 1

/-- A function that is linear in each column and changes its sign with an
exchange is zero as soon as two columns are equal. (If `1 + 1 ≠ 0`.) -/
theorem equal_columns_vanish (h2 : (2 : K) ≠ 0)
    {D : (Fin n → Fin n → K) → K} (h : IsAlternating D)
    (a : Fin n → Fin n → K) {i j : Fin n} (hij : i ≠ j) (ha : a i = a j) :
    D a = 0 := by
  have hs : a ∘ Equiv.swap i j = a := by
    funext k
    rcases eq_or_ne k i with rfl | hi
    · simp [ha]
    · rcases eq_or_ne k j with rfl | hj
      · simp [ha]
      · simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have h1 := h.swap a i j hij
  rw [hs] at h1
  have h3 : (2:K) * D a = 0 := by linear_combination h1
  exact (mul_eq_zero.mp h3).resolve_left h2

private lemma alternating_eq {D : (Fin n → Fin n → K) → K}
    (add : ∀ a j u v, D (Function.update a j (u + v)) =
      D (Function.update a j u) + D (Function.update a j v))
    (smul : ∀ a j (c : K) u, D (Function.update a j (c • u)) =
      c * D (Function.update a j u))
    (equal : ∀ a i j, i ≠ j → a i = a j → D a = 0)
    (a : Fin n → Fin n → K) :
    D a = D (fun j => Pi.single j 1) * (Matrix.of fun i j => a j i).det := by
  let f : (Fin n → K) [⋀^Fin n]→ₗ[K] K :=
    { toFun := D
      map_update_add' := by
        intro _ m i x y
        convert add m i x y
      map_update_smul' := by
        intro _ m i c x
        rw [RingHom.id_apply, smul_eq_mul]
        convert smul m i c x
      map_eq_zero_of_eq' := fun v i j hv hij => equal v i j hij hv }
  have h1 : ⇑(Pi.basisFun K (Fin n)) = fun j => Pi.single j 1 := by
    funext j
    simp
  have h3 := AlternatingMap.eq_smul_basis_det (Pi.basisFun K (Fin n)) f
  have h4 : f a = (f (Pi.basisFun K (Fin n)) •
    (Pi.basisFun K (Fin n)).det) a := congrArg (fun g => g a) h3
  rw [_root_.smul_apply, basis_det, h1] at h4
  exact h4

private lemma det_is : IsDeterminant fun a : Fin n → Fin n → K =>
    (Matrix.of fun i j => a j i).det := by
  have hD : (fun a : Fin n → Fin n → K => (Matrix.of fun i j => a j i).det) =
      ⇑(Pi.basisFun K (Fin n)).det := funext fun a => (basis_det a).symm
  rw [hD]
  refine ⟨⟨fun a j u v => AlternatingMap.map_update_add _ a j u v,
    fun a j c u => AlternatingMap.map_update_smul _ a j c u,
    fun a i j hij => AlternatingMap.map_swap _ a hij⟩, ?_⟩
  have h1 : (Matrix.of fun i j => (Pi.single j 1 : Fin n → K) i) =
      (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply]
  rw [basis_det, h1, Matrix.det_one]

/-- **There is exactly one function with the three properties**, the
determinant of the matrix with the columns `a 0, …, a (n-1)`. (If
`1 + 1 ≠ 0`.) -/
theorem det_characterized (h2 : (2 : K) ≠ 0)
    (D : (Fin n → Fin n → K) → K) :
    IsDeterminant D ↔ ∀ a, D a = (Matrix.of fun i j => a j i).det := by
  constructor
  · intro h a
    rw [alternating_eq h.add h.smul
      (fun a i j hij ha => equal_columns_vanish h2 h.toIsAlternating a hij ha)
      a, h.one, one_mul]
  · intro h
    have hD : D = fun a => (Matrix.of fun i j => a j i).det := funext h
    rw [hD]
    exact det_is

/-- In any field, also in one with `1 + 1 = 0`, the determinant is the only
function that is linear in each column, vanishes when two columns are equal,
and has the value `1` on the basis. -/
theorem det_any_field (D : (Fin n → Fin n → K) → K) :
    ((∀ a j u v, D (Function.update a j (u + v)) =
        D (Function.update a j u) + D (Function.update a j v)) ∧
      (∀ a j (c : K) u, D (Function.update a j (c • u)) =
        c * D (Function.update a j u)) ∧
      (∀ a i j, i ≠ j → a i = a j → D a = 0) ∧
      D (fun j => Pi.single j 1) = 1) ↔
    ∀ a, D a = (Matrix.of fun i j => a j i).det := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ a
    rw [alternating_eq h1 h2 h3 a, h4, one_mul]
  · intro h
    have hD : D = fun a => (Matrix.of fun i j => a j i).det := funext h
    rw [hD]
    refine ⟨det_is.add, det_is.smul, fun a i j hij ha => ?_, det_is.one⟩
    exact Matrix.det_zero_of_column_eq hij fun k => congrFun ha k

/-- Why `1 + 1 ≠ 0` is asked for. In the field with two elements the function
`a₁₁a₂₂ + a₂₁a₁₂ + a₁₁a₁₂` has the three properties too, and it is not the
determinant: on two equal columns its value can be `1`. -/
theorem det_two_elements :
    ∃ D : (Fin 2 → Fin 2 → ZMod 2) → ZMod 2,
      (∀ a, D a = a 0 0 * a 1 1 + a 0 1 * a 1 0 + a 0 0 * a 1 0) ∧
      IsDeterminant D ∧ D (fun _ => ![1, 0]) = 1 := by
  refine ⟨_, fun _ => rfl, ⟨⟨fun a j u v => ?_, fun a j c u => ?_,
    fun a i j => ?_⟩, by decide⟩, by decide⟩
  · fin_cases j <;> simp [Function.update] <;> ring
  · fin_cases j <;> simp [Function.update] <;> ring
  · revert a i j; decide

/-- **Leibniz's formula**: a sum over all permutations, each with its
sign. -/
theorem det_leibniz (A : Matrix (Fin n) (Fin n) K) :
    A.det = ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : K) * ∏ j, A (σ j) j :=
  Matrix.det_apply' A

/-- Without the third property the value on the basis stays as a factor. -/
theorem det_scaled (h2 : (2 : K) ≠ 0) {D : (Fin n → Fin n → K) → K}
    (h : IsAlternating D) (a : Fin n → Fin n → K) :
    D a = D (fun j => Pi.single j 1) * (Matrix.of fun i j => a j i).det :=
  alternating_eq h.add h.smul
    (fun a _ _ hij ha => equal_columns_vanish h2 h a hij ha) a

/-- The two terms of the determinant of order two and the six of order
three. -/
theorem det_two_three (a b c d e f g h i : K) :
    !![a, b; c, d].det = a * d - b * c ∧
      !![a, b, c; d, e, f; g, h, i].det =
        a * e * i + b * f * g + c * d * h
          - c * e * g - b * d * i - a * f * h := by
  refine ⟨Matrix.det_fin_two_of a b c d, ?_⟩
  rw [Matrix.det_fin_three]
  simp
  ring

/-- The six permutations of the corners `0, 1, 2` of a triangle: the even ones
keep the cyclic order of the corners, as the three rotations do, the odd ones
reverse it, as the three mirrors do. -/
theorem triangle_signs (σ : Equiv.Perm (Fin 3)) :
    (Equiv.Perm.sign σ = 1 ↔ ∀ i, σ (i + 1) = σ i + 1) ∧
      (Equiv.Perm.sign σ = -1 ↔ ∀ i, σ (i + 1) = σ i - 1) := by
  revert σ; decide

/-- The determinant is not linear in the matrix: a factor `c` comes out `n`
times, and `det (1 + 1) = 4` in the plane, while `det 1 + det 1 = 2`. -/
theorem det_not_linear (A : Matrix (Fin n) (Fin n) K) (c : K) :
    (c • A).det = c ^ n * A.det ∧
      (1 + 1 : Matrix (Fin 2) (Fin 2) ℝ).det = 4 ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).det +
        (1 : Matrix (Fin 2) (Fin 2) ℝ).det = 2 := by
  refine ⟨by rw [Matrix.det_smul, Fintype.card_fin], ?_, ?_⟩
  · rw [Matrix.det_fin_two]; norm_num
  · rw [Matrix.det_one]; norm_num

/-- The determinant of a product is the product of the determinants, and the
transposed matrix has the same determinant. Hence `det P⁻¹ = 1 / det P`. -/
theorem det_rules (A B : Matrix (Fin n) (Fin n) K) :
    (A * B).det = A.det * B.det ∧ Aᵀ.det = A.det ∧
      (A.det ≠ 0 → A⁻¹.det = 1 / A.det) := by
  refine ⟨Matrix.det_mul A B, Matrix.det_transpose A, fun _ => ?_⟩
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', one_div]

/-- **The determinant by elimination.** A multiple of one row added to another
row changes nothing; an exchange of two rows changes the sign; the determinant
of a triangular matrix is the product of its diagonal. -/
theorem det_elimination (A : Matrix (Fin n) (Fin n) K) :
    (∀ i j, i ≠ j → ∀ c : K,
      (A.updateRow i (A i + c • A j)).det = A.det) ∧
    (∀ i j, i ≠ j → (A.submatrix (Equiv.swap i j) id).det = -A.det) ∧
    ((∀ i j, j < i → A i j = 0) → A.det = ∏ i, A i i) := by
  refine ⟨fun i j hij c => Matrix.det_updateRow_add_smul_self A hij c,
    fun i j hij => ?_,
    fun h => Matrix.det_of_isUpperTriangular fun i j hij => h i j hij⟩
  rw [Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

/-- The worked example. The invertible matrix `E` exchanges the first two rows
and clears the columns; the result is a triangle with the diagonal
`1, 1, -3, 2`, so the determinant is `-(1 · 1 · (-3) · 2) = 6`. -/
theorem det_example :
    !![(0:ℝ), 1, 0, 0; 1, 0, 0, 0; -1, -2, 1, 0; -4/3, -5/3, 1/3, 1] *
        !![0, 1, 2, 1; 1, 2, 1, 0; 2, 5, 1, 1; 1, 3, 4, 3] =
      !![1, 2, 1, 0; 0, 1, 2, 1; 0, 0, -3, 0; 0, 0, 0, 2] ∧
    !![(0:ℝ), 1, 0, 0; 1, 0, 0, 0; -1, -2, 1, 0; -4/3, -5/3, 1/3, 1].det =
      -1 ∧
    !![(1:ℝ), 2, 1, 0; 0, 1, 2, 1; 0, 0, -3, 0; 0, 0, 0, 2].det = -6 ∧
    !![(0:ℝ), 1, 2, 1; 1, 2, 1, 0; 2, 5, 1, 1; 1, 3, 4, 3].det = 6 := by
  refine ⟨?_, by eval_det, by eval_det, by eval_det⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- The check of the worked example by Leibniz's formula: `14` of its `24`
terms are not zero, and their sum is `6`. -/
theorem det_example_terms :
    let A : Matrix (Fin 4) (Fin 4) ℤ :=
      !![0, 1, 2, 1; 1, 2, 1, 0; 2, 5, 1, 1; 1, 3, 4, 3]
    Fintype.card (Equiv.Perm (Fin 4)) = 24 ∧
      (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) =>
        ∏ j, A (σ j) j ≠ 0).card = 14 ∧
      ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) * ∏ j, A (σ j) j
        = 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- Leibniz's formula has `n!` products; this is `24` for `n = 4` and more
than `2.4 · 10¹⁸` for `n = 20`. -/
theorem number_of_terms :
    (∀ n, Fintype.card (Equiv.Perm (Fin n)) = n.factorial) ∧
      Nat.factorial 4 = 24 ∧ Nat.factorial 20 = 2432902008176640000 := by
  refine ⟨fun n => by rw [Fintype.card_perm, Fintype.card_fin], ?_, ?_⟩ <;>
    decide

/-- The count of elimination. With `k` rows below the pivot, one step takes
`k` divisions and `k²` multiplications; together with the `n - 1` products of
the diagonal, `n = 20` needs `2679` operations. -/
theorem elimination_count :
    (∀ n : ℕ, 3 * ∑ k ∈ Finset.range n, (k ^ 2 + k) + n = n ^ 3) ∧
      ∑ k ∈ Finset.range 20, (k ^ 2 + k) + 19 = 2679 := by
  refine ⟨fun n => ?_, by decide⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

/-- **Laplace's expansion** along the row `i`; the minor leaves out the row
`i` and the column `j`. -/
theorem det_expansion (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (i : Fin (n + 1)) :
    A.det = ∑ j : Fin (n + 1), (-1) ^ (i + j : ℕ) * A i j *
      (A.submatrix i.succAbove j.succAbove).det :=
  Matrix.det_succ_row A i

/-- The table of the signed minors, transposed, inverts the matrix up to the
factor `det A`. -/
theorem adjugate_inverse (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    (∀ i j, A.adjugate i j = (-1) ^ (j + i : ℕ) *
      (A.submatrix j.succAbove i.succAbove).det) ∧
    A * A.adjugate = A.det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :=
  ⟨Matrix.adjugate_fin_succ_eq_det_submatrix A, Matrix.mul_adjugate A⟩

/-- The inverse of a `2 × 2` matrix. -/
theorem inverse_two {a b c d : K} (h : a * d - b * c ≠ 0) :
    !![a, b; c, d]⁻¹ = (a * d - b * c)⁻¹ • !![d, -b; -c, a] ∧
      !![a, b; c, d] * !![a, b; c, d]⁻¹ = 1 := by
  constructor
  · rw [Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of,
      Ring.inverse_eq_inv']
  · apply Matrix.mul_nonsing_inv
    rwa [Matrix.det_fin_two_of, isUnit_iff_ne_zero]

/-- For a square matrix six statements say the same: the determinant is not
zero; there is an inverse; only `0` is sent to `0`; the columns are
independent; the rank is `n`; every system `Ax = b` has exactly one
solution. -/
theorem square_tfae (A : Matrix (Fin n) (Fin n) K) :
    List.TFAE [A.det ≠ 0, ∃ B, A * B = 1 ∧ B * A = 1,
      ∀ x, A *ᵥ x = 0 → x = 0, LinearIndependent K fun j i => A i j,
      A.rank = n, ∀ b, ∃! x, A *ᵥ x = b] := by
  have hu : A.det ≠ 0 ↔ IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  tfae_have 1 ↔ 2 := by
    rw [hu]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩
    · rintro ⟨B, h1, h2⟩
      exact ⟨⟨A, B, h1, h2⟩, rfl⟩
  tfae_have 1 ↔ 3 := by
    rw [hu, ← Matrix.mulVec_injective_iff_isUnit]
    exact injective_iff_map_eq_zero A.mulVecLin
  tfae_have 1 ↔ 4 := by
    rw [hu]
    exact Matrix.linearIndependent_col_iff_isUnit.symm
  tfae_have 1 ↔ 5 := by
    rw [hu, ← Matrix.mulVec_surjective_iff_isUnit,
      Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
  tfae_have 1 ↔ 6 := by
    rw [hu, ← Function.bijective_iff_existsUnique]
    constructor
    · intro h
      exact ⟨Matrix.mulVec_injective_iff_isUnit.2 h,
        Matrix.mulVec_surjective_iff_isUnit.2 h⟩
    · intro h
      exact Matrix.mulVec_surjective_iff_isUnit.1 h.2
  tfae_finish

/-- **Cramer's rule.** The unknown number `i` is a quotient of two
determinants; in the numerator `b` stands in the place of the column `i`. -/
theorem cramer_rule {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0)
    {x b : Fin n → K} (h : A *ᵥ x = b) (i : Fin n) :
    x i = (A.updateCol i b).det / A.det := by
  rw [← Matrix.cramer_apply, eq_div_iff hA, ← h,
    Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
    smul_eq_mul, mul_comm]

/-- The worked example: `2x + y = 5`, `x + 3y = 10`, with the three
determinants of Cramer's rule. -/
theorem cramer_example (x y : ℝ) :
    (2 * x + y = 5 ∧ x + 3 * y = 10 ↔ x = 1 ∧ y = 3) ∧
      !![(2:ℝ), 1; 1, 3].det = 5 ∧ !![(5:ℝ), 1; 10, 3].det = 5 ∧
      !![(2:ℝ), 5; 1, 10].det = 15 := by
  refine ⟨⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩; norm_num
  all_goals rw [Matrix.det_fin_two_of]; norm_num

private lemma det_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ} {M : E → Matrix (Fin k) (Fin k) ℝ}
    (h : ∀ i j, ContDiff ℝ ⊤ fun p => M p i j) :
    ContDiff ℝ ⊤ fun p => (M p).det := by
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul
    (contDiff_prod fun i _ => h _ _)

/-- **The solution changes smoothly with the data.** As long as `det A` is
not zero, `x = A⁻¹ b` is a smooth function of all the entries of `A` and of
`b`: by Cramer's rule it is a quotient of polynomials. -/
theorem solution_smooth (i : Fin n) :
    ContDiffOn ℝ ⊤
      (fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
        ((Matrix.of p.1)⁻¹ *ᵥ p.2) i)
      {p | (Matrix.of p.1).det ≠ 0} := by
  have hA : ∀ i j, ContDiff ℝ ⊤
      fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => p.1 i j := fun i j => by
    fun_prop
  have hb : ∀ i, ContDiff ℝ ⊤
      fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) => p.2 i := fun i => by
    fun_prop
  have hnum : ContDiff ℝ ⊤ fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
      ((Matrix.of p.1).updateCol i p.2).det := by
    refine det_smooth fun k j => ?_
    by_cases hj : j = i
    · subst hj; simpa using hb k
    · simpa [Matrix.updateCol_ne hj] using hA k j
  have hden : ContDiff ℝ ⊤ fun p : (Fin n → Fin n → ℝ) × (Fin n → ℝ) =>
      (Matrix.of p.1).det := det_smooth fun k j => hA k j
  refine (hnum.contDiffOn.div hden.contDiffOn fun p hp => hp).congr
    fun p hp => ?_
  have hp' : (Matrix.of p.1).det ≠ 0 := hp
  change _ = ((Matrix.of p.1).updateCol i p.2).det / (Matrix.of p.1).det
  rw [eq_div_iff hp', ← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec, Matrix.inv_def,
    Ring.inverse_eq_inv', Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
  field_simp

end Determinant

open MeasureTheory in
/-- **The determinant is the factor of volume.** The map `x ↦ Ax` multiplies
the volume of every set by the absolute value of `det A`. -/
theorem volume_factor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (Fin n → ℝ)) :
    volume ((fun x => A *ᵥ x) '' S) = ENNReal.ofReal |A.det| * volume S := by
  have h := Measure.addHaar_image_linearMap volume A.mulVecLin S
  rwa [Matrix.det_mulVecLin] at h

open MeasureTheory in
/-- **The box of the columns.** The box with the edges `a 0, …, a (n-1)` is
the set of the points `∑ tⱼ aⱼ` with `0 ≤ tⱼ ≤ 1`. Its volume is the absolute
value of the determinant with these columns. -/
theorem box_volume {n : ℕ} (a : Fin n → Fin n → ℝ) :
    volume ((fun t : Fin n → ℝ => ∑ j, t j • a j) '' Set.Icc 0 1) =
      ENNReal.ofReal |(Matrix.of fun i j => a j i).det| := by
  have h : (fun t : Fin n → ℝ => ∑ j, t j • a j) =
      fun t => (Matrix.of fun i j => a j i) *ᵥ t := by
    funext t i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [h, volume_factor, Real.volume_Icc_pi]
  simp

/-- In space the determinant with the columns `u, v, w` is the mixed product
`⟨u × v, w⟩`. -/
theorem det_is_mixed_product (u v w : Fin 3 → ℝ) :
    (Matrix.of fun i j => (![u, v, w] : Fin 3 → Fin 3 → ℝ) j i).det =
      crossProduct u v ⬝ᵥ w := by
  rw [Matrix.det_fin_three, cross_apply]
  simp [dotProduct, Fin.sum_univ_succ]
  ring

/-- **The sign is the orientation.** An invertible linear map `f` sends every
basis to a basis of the same orientation if `det f > 0`, and of the opposite
one if `det f < 0`. -/
theorem orientation_sign {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (e : Basis (Fin n) ℝ V) (f : V ≃ₗ[ℝ] V) :
    ((e.map f).orientation = e.orientation ↔
      0 < LinearMap.det (f : V →ₗ[ℝ] V)) ∧
    ((e.map f).orientation = -e.orientation ↔
      LinearMap.det (f : V →ₗ[ℝ] V) < 0) :=
  ⟨e.orientation_comp_linearEquiv_eq_iff_det_pos f,
    e.orientation_comp_linearEquiv_eq_neg_iff_det_neg f⟩

open MeasureTheory in
/-- The worked example: the ellipsoid with the half-axes `3, 2, 1` is the
image of the unit ball, and its volume is `6 · 4π/3 = 8π`. It fills the same
share `π/6` of its box as the ball fills of its cube. -/
theorem ellipsoid_volume :
    {y : Fin 3 → ℝ | (y 0 / 3) ^ 2 + (y 1 / 2) ^ 2 + y 2 ^ 2 ≤ 1} =
      (fun x => Matrix.diagonal ![3, 2, 1] *ᵥ x) ''
        {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1} ∧
    volume {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1} =
      ENNReal.ofReal (4 * Real.pi / 3) ∧
    volume {y : Fin 3 → ℝ | (y 0 / 3) ^ 2 + (y 1 / 2) ^ 2 + y 2 ^ 2 ≤ 1} =
      ENNReal.ofReal (8 * Real.pi) ∧
    8 * Real.pi / (6 * 4 * 2) = Real.pi / 6 ∧
    4 * Real.pi / 3 / 2 ^ 3 = Real.pi / 6 := by
  have h1 : {y : Fin 3 → ℝ | (y 0 / 3) ^ 2 + (y 1 / 2) ^ 2 + y 2 ^ 2 ≤ 1} =
      (fun x => Matrix.diagonal ![3, 2, 1] *ᵥ x) ''
        {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1} := by
    ext y
    constructor
    · intro hy
      refine ⟨![y 0 / 3, y 1 / 2, y 2], by simpa using hy, ?_⟩
      ext i
      fin_cases i <;> simp [Matrix.mulVec_diagonal] <;> field_simp
    · rintro ⟨x, hx, rfl⟩
      simpa [Matrix.mulVec_diagonal] using hx
  have h2 : volume {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1} =
      ENNReal.ofReal (4 * Real.pi / 3) := by
    have hc : IsClosed {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    rw [← (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      hc.measurableSet.nullMeasurableSet]
    have h3 : WithLp.ofLp ⁻¹'
        {x : Fin 3 → ℝ | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1} =
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      ext x
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq,
        Real.sqrt_le_one]
      simp [Fin.sum_univ_succ, add_assoc]
    rw [h3, EuclideanSpace.volume_closedBall_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    congr 1
    ring
  refine ⟨h1, h2, ?_, by ring, by ring⟩
  rw [h1, volume_factor, h2, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  simp [Matrix.det_diagonal, Fin.prod_univ_succ]
  ring

open MeasureTheory in
/-- **Change of variables.** Let `F` be one-to-one on the measurable set `U`
and differentiable there, and let `J x` be the matrix of its partial
derivatives at `x`. Then `∫ f` over `F(U)` is `∫ |det J(x)| f(F(x))` over
`U`. -/
theorem change_of_variables {n : ℕ} {U : Set (Fin n → ℝ)}
    (hU : MeasurableSet U) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {J : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ x ∈ U, HasFDerivWithinAt F
      (LinearMap.toContinuousLinearMap (J x).mulVecLin) U x)
    (hi : Set.InjOn F U) (f : (Fin n → ℝ) → ℝ) :
    ∫ y in F '' U, f y = ∫ x in U, |(J x).det| * f (F x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hU hF hi f]
  simp [ContinuousLinearMap.det, Matrix.det_mulVecLin]

open MeasureTheory in
/-- Why `F` has to be one-to-one: when `x` runs over `[-1, 1]`, its square
covers `[0, 1]` twice, and the two sides for `f = 1` are `1` and `2`. -/
theorem covered_twice :
    (fun x : ℝ => x ^ 2) '' Set.Icc (-1) 1 = Set.Icc 0 1 ∧
      ∫ _ in (fun x : ℝ => x ^ 2) '' Set.Icc (-1) 1, (1:ℝ) = 1 ∧
      ∫ x in Set.Icc (-1:ℝ) 1, |2 * x| = 2 := by
  have h : (fun x : ℝ => x ^ 2) '' Set.Icc (-1) 1 = Set.Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
      exact ⟨sq_nonneg x, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨√y, ⟨by linarith [Real.sqrt_nonneg y], Real.sqrt_le_one.2 h2⟩,
        Real.sq_sqrt h1⟩
  refine ⟨h, by rw [h]; simp, ?_⟩
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hc : Continuous fun x : ℝ => |2 * x| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h1 : ∫ x in (-1:ℝ)..0, |2 * x| = ∫ x in (-1:ℝ)..0, -2 * x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [abs_of_nonpos (by linarith [hx.2])]; ring
  have h2 : ∫ x in (0:ℝ)..1, |2 * x| = ∫ x in (0:ℝ)..1, 2 * x := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [abs_of_nonneg (by linarith [hx.1])]
  rw [h1, h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_id]
  norm_num

/-! ## The trace -/

section Trace

variable {K : Type*} [Field K] {n : ℕ}

private lemma eval_near (A : Matrix (Fin n) (Fin n) K) (h : K) :
    (det (1 + (Polynomial.X : Polynomial K) • A.map Polynomial.C)).eval h =
      (1 + h • A).det := by
  simp [eval_det, ← Matrix.smul_eq_mul_diagonal]

/-- **The determinant near the identity.** For every square matrix `A` of
order `n` the number `det (I + hA)` is `1 + h tr A + … + hⁿ det A`: a
polynomial in `h` of degree at most `n` with these three coefficients. -/
theorem det_near_identity (A : Matrix (Fin n) (Fin n) K) :
    ∃ c : ℕ → K, c 0 = 1 ∧ c 1 = A.trace ∧ c n = A.det ∧
      ∀ h : K, (1 + h • A).det = ∑ k ∈ Finset.range (n + 1), c k * h ^ k := by
  have hp : det (1 + (Polynomial.X : Polynomial K) • A.map Polynomial.C) =
      det ((Polynomial.X : Polynomial K) • A.map Polynomial.C +
        (1 : Matrix (Fin n) (Fin n) K).map Polynomial.C) := by
    rw [add_comm]
    simp
  have hdeg := Polynomial.natDegree_det_X_add_C_le A 1
  have hcard := Polynomial.coeff_det_X_add_C_card A 1
  rw [← hp, Fintype.card_fin] at hdeg hcard
  refine ⟨_, ?_, Matrix.coeff_det_one_add_X_smul_one A, hcard, fun h => ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, eval_near]
    simp
  · rw [← eval_near, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]

/-- **The trace is the derivative of the determinant at the identity.** -/
theorem trace_is_derivative (A : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun h : ℝ => (1 + h • A).det) A.trace 0 := by
  have h := (det (1 + (Polynomial.X : Polynomial ℝ) •
    A.map Polynomial.C)).hasDerivAt 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  simpa only [eval_near] using h

/-- One entry at a time. A single entry `a` on the diagonal gives
`det (I + hA) = 1 + ha`, a layer on a face of the cube; a single entry off the
diagonal is a shear and gives `1`. -/
theorem one_entry (i j : Fin n) (a h : K) :
    (1 + h • Matrix.single i j a).det = if i = j then 1 + h * a else 1 := by
  split_ifs with hij
  · subst hij
    have : (1 + h • Matrix.single i i a : Matrix (Fin n) (Fin n) K) =
        Matrix.diagonal (Function.update 1 i (1 + h * a)) := by
      ext k l
      by_cases hkl : k = l
      · subst hkl
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk, Ne.symm hk, Matrix.single]
      · by_cases hk : i = k
        · subst hk; simp [hkl, Matrix.single]
        · simp [hkl, hk, Matrix.single]
    rw [this, Matrix.det_diagonal,
      Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  · have : (1 + h • Matrix.single i j a : Matrix (Fin n) (Fin n) K) =
        Matrix.transvection i j (h * a) := by
      simp [Matrix.transvection, Matrix.smul_single]
    rw [this, Matrix.det_transvection_of_ne _ _ hij]

/-- **The trace without a basis.** Let one edge of a box at a time be replaced
by its image under `A`. The determinants add up to `tr A` times the
determinant of the box, in every dimension and over every field. -/
theorem trace_by_columns (A : Matrix (Fin n) (Fin n) K)
    (a : Fin n → Fin n → K) :
    ∑ j, (Matrix.of fun i k => Function.update a j (A *ᵥ a j) k i).det =
      A.trace * (Matrix.of fun i k => a k i).det := by
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => a k i with hM
  have h1 : ∀ j, (Matrix.of fun i k => Function.update a j (A *ᵥ a j) k i) =
      M.updateCol j (A *ᵥ a j) := by
    intro j
    ext i k
    by_cases hk : k = j
    · subst hk; simp
    · simp [hk, hM]
  have h2 : ∀ j, (M.updateCol j (A *ᵥ a j)).det =
      (M.adjugate * (A * M)) j j := by
    intro j
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    rfl
  simp_rw [h1, h2]
  change (M.adjugate * (A * M)).trace = _
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_adjugate,
    Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- The same in every space of dimension `n`, for every function `D` of `n`
vectors that is linear in each of them and alternating. -/
theorem trace_without_basis {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (hV : finrank K V = n) (f : V →ₗ[K] V)
    (D : V [⋀^Fin n]→ₗ[K] K) (v : Fin n → V) :
    ∑ j, D (Function.update v j (f (v j))) = LinearMap.trace K V f * D v := by
  set e := finBasisOfFinrankEq K V hV with he
  have hD : ∀ w, D w = D e * (Matrix.of fun i k => e.repr (w k) i).det := by
    intro w
    conv_lhs => rw [D.eq_smul_basis_det e]
    rw [_root_.smul_apply, Basis.det_apply, smul_eq_mul]
    rfl
  have h1 : ∀ j, (Matrix.of fun i k =>
      e.repr (Function.update v j (f (v j)) k) i) =
      Matrix.of fun i k => Function.update (fun k => ⇑(e.repr (v k))) j
        (LinearMap.toMatrix e e f *ᵥ ⇑(e.repr (v j))) k i := by
    intro j
    ext i k
    by_cases hk : k = j
    · subst hk
      simp [LinearMap.toMatrix_mulVec_repr]
    · simp [hk]
  simp_rw [hD (Function.update _ _ _), h1]
  rw [← Finset.mul_sum, trace_by_columns, hD v,
    LinearMap.trace_eq_matrix_trace K e f]
  ring

end Trace

section Flow

open MeasureTheory Asymptotics Topology

variable {n : ℕ}

/-- **A reparametrization near the identity.** Let `J` be the matrix of the
partial derivatives of the field `v` at `x`. Then `y ↦ y + h v(y)` has the
matrix `I + hJ` at `x`, the trace of `J` is `∑ ∂vᵢ/∂xᵢ`, the divergence, and
the determinant of `I + hJ` is `1 + h tr J` up to a term of the order `h²`. -/
theorem near_identity_jacobian {v : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hv : HasFDerivAt v (LinearMap.toContinuousLinearMap J.mulVecLin) x) :
    (∀ h : ℝ, HasFDerivAt (fun y => y + h • v y)
      (LinearMap.toContinuousLinearMap (1 + h • J).mulVecLin) x) ∧
    (J.trace = ∑ i, deriv (fun t => v (Function.update x i t) i) (x i)) ∧
    (fun h : ℝ => (1 + h • J).det - (1 + h * J.trace)) =O[𝓝 0]
      fun h => h ^ 2 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h1 := (hasFDerivAt_id x).add (hv.const_smul h)
    refine h1.congr_fderiv ?_
    ext w i
    simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : HasDerivAt (fun t => Function.update x i t) (Pi.single i 1)
        (x i) := hasDerivAt_update x i (x i)
    have h2 : HasFDerivAt v (LinearMap.toContinuousLinearMap J.mulVecLin)
        (Function.update x i (x i)) := by simpa using hv
    have h3 := h2.comp_hasDerivAt (x i) h1
    have h4 := (hasDerivAt_pi.1 h3) i
    simp only [Function.comp_def] at h4
    rw [h4.deriv]
    simp
  · set q := (det (1 + (Polynomial.X : Polynomial ℝ) •
      J.map Polynomial.C)).divX.divX
    have h1 : (fun h : ℝ => (1 + h • J).det - (1 + h * J.trace)) =
        fun h => q.eval h * h ^ 2 := by
      funext h
      rw [Matrix.det_one_add_smul]
      ring
    rw [h1]
    have h2 : (fun h : ℝ => q.eval h) =O[𝓝 0] fun _ => (1 : ℝ) :=
      (q.continuous.tendsto 0).isBigO_one ℝ
    simpa using h2.mul (isBigO_refl (fun h : ℝ => h ^ 2) (𝓝 0))

open scoped Matrix.Norms.Operator in
/-- The motions with the velocity `Ax` are `t ↦ e^{tA} x₀`, and no others. -/
private lemma linear_flow (A : Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ) :
    (∀ t, HasDerivAt x (A *ᵥ x t) t) ↔
      ∀ t, x t = NormedSpace.exp (t • A) *ᵥ x 0 := by
  have hexp : ∀ (x₀ : Fin n → ℝ) (t : ℝ),
      HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) *ᵥ x₀)
        (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x₀)) t := by
    intro x₀ t
    have hE := hasDerivAt_exp_smul_const' A t
    refine hasDerivAt_pi.2 fun i => ?_
    have hentry : ∀ j, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A) i j)
        ((A * NormedSpace.exp (t • A)) i j) t := fun j =>
      (⟨Matrix.entryLinearMap ℝ ℝ i j, continuous_id.matrix_elem i j⟩ :
        Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hE
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      fun j _ => (hentry j).mul_const (x₀ j)
    rw [Matrix.mulVec_mulVec]
    exact h
  constructor
  · intro hx t
    set L := LinearMap.toContinuousLinearMap A.mulVecLin with hL
    have h1 := MatrixExp.exp_unique_vector L x (fun t => hx t) t
    have h2 := MatrixExp.exp_unique_vector L
      (fun u : ℝ => NormedSpace.exp (u • A) *ᵥ x 0) (fun t => hexp (x 0) t) t
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at h2
    rw [h1, h2]
  · intro hx t
    have h := hexp (x 0) t
    rw [← hx t] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall hx)

/-- **Liouville's formula for a body.** Let every point move with the velocity
`x' = Ax`: `Φ t x` is the place after the time `t` of the point that starts at
`x`. Then the volume of every body changes by the factor `e^{t tr A}`; it
grows with the speed `tr A` times the volume; and all bodies keep their
volumes for all times exactly when `tr A = 0`. -/
theorem volume_under_flow (A : Matrix (Fin n) (Fin n) ℝ)
    {Φ : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun s => Φ s x) (A *ᵥ Φ t x) t) :
    (∀ t S, volume (Φ t '' S) =
      ENNReal.ofReal (Real.exp (t * A.trace)) * volume S) ∧
    (∀ t S, HasDerivAt (fun s => volume.real (Φ s '' S))
      (A.trace * volume.real (Φ t '' S)) t) ∧
    ((∀ t S, volume (Φ t '' S) = volume S) ↔ A.trace = 0) := by
  have h : ∀ t S, volume (Φ t '' S) =
      ENNReal.ofReal (Real.exp (t * A.trace)) * volume S := by
    intro t S
    have h1 : Φ t = fun x => NormedSpace.exp (t • A) *ᵥ x := by
      funext x
      have := (linear_flow A fun s => Φ s x).1 (hΦ x) t
      rwa [h0] at this
    rw [h1, volume_factor, MatrixExp.det_exp, Matrix.trace_smul, smul_eq_mul,
      abs_of_pos (Real.exp_pos _)]
  have hr : ∀ t S, volume.real (Φ t '' S) =
      Real.exp (t * A.trace) * volume.real S := by
    intro t S
    rw [measureReal_def, h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, measureReal_def]
  refine ⟨h, fun t S => ?_, fun hv => ?_, fun hA t S => by simp [h, hA]⟩
  · simp_rw [hr]
    have h1 := (((hasDerivAt_id t).mul_const A.trace).exp).mul_const
      (volume.real S)
    refine h1.congr_deriv ?_
    simp only [id]
    ring
  · have h1 := h 1 (Set.Icc 0 1)
    rw [hv, Real.volume_Icc_pi] at h1
    simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one,
      Finset.prod_const_one, mul_one, one_mul] at h1
    simpa using ENNReal.ofReal_eq_one.1 h1.symm

open scoped Matrix.Norms.Operator in
/-- **Three fields without divergence.** The three matrices have the trace
zero. The motions with the velocity `Ax` are, in this order, exactly the
rotations by the angle `t`, the shears by `t` and the squeezes by `eᵗ` of the
starting points. -/
theorem three_flows (x : ℝ → Fin 2 → ℝ) :
    ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 ∧
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 ∧
      (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).trace = 0) ∧
    ((∀ t, HasDerivAt x (!![0, -1; 1, 0] *ᵥ x t) t) ↔ ∀ t, x t =
      !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t] *ᵥ x 0) ∧
    ((∀ t, HasDerivAt x (!![0, 1; 0, 0] *ᵥ x t) t) ↔ ∀ t, x t =
      !![1, t; 0, 1] *ᵥ x 0) ∧
    ((∀ t, HasDerivAt x (!![1, 0; 0, -1] *ᵥ x t) t) ↔ ∀ t, x t =
      !![Real.exp t, 0; 0, Real.exp (-t)] *ᵥ x 0) := by
  have h : ∀ t : ℝ, NormedSpace.exp (t • !![(1:ℝ), 0; 0, -1]) =
      !![Real.exp t, 0; 0, Real.exp (-t)] := by
    intro t
    refine (MatrixExp.exp_of_sq (!![(1:ℝ), 0; 0, -1]) (-1) (by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two])
      Real.cosh Real.sinh (fun t => Real.hasDerivAt_sinh t)
      (fun t => by simpa using Real.hasDerivAt_cosh t) Real.sinh_zero
      Real.cosh_zero t).trans ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Real.cosh_eq, Real.sinh_eq] <;> ring
  refine ⟨by simp [Matrix.trace_fin_two], ?_, ?_, ?_⟩ <;> rw [linear_flow]
  · simp_rw [MatrixExp.exp_rotation]
  · simp_rw [MatrixExp.exp_shear]
  · simp_rw [h]

end Flow

section Stretch

open MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The stretch in one direction.** For a unit vector `u` the length of
`u + h f(u)` grows at `h = 0` with the speed `⟨f u, u⟩`. Over any orthonormal
basis these speeds add up to the trace. -/
theorem stretch_speed {ι : Type*} [Fintype ι] (f : E →ₗ[ℝ] E) :
    (∀ u : E, ‖u‖ = 1 →
      HasDerivAt (fun h : ℝ => ‖u + h • f u‖) ⟪f u, u⟫ 0) ∧
    ∀ b : OrthonormalBasis ι ℝ E,
      ∑ i, ⟪f (b i), b i⟫ = LinearMap.trace ℝ E f := by
  refine ⟨fun u hu => ?_, fun b => ?_⟩
  · have h1 : HasDerivAt (fun h : ℝ => u + h • f u) (f u) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const (f u)).const_add u
    have h2 := h1.norm_sq.sqrt (by simp [hu])
    simp only [zero_smul, add_zero, hu, one_pow, Real.sqrt_one] at h2
    convert h2 using 1
    · funext h; rw [Real.sqrt_sq (norm_nonneg _)]
    · rw [real_inner_comm]; ring
  · rw [f.trace_eq_sum_inner b]
    exact Finset.sum_congr rfl fun i _ => real_inner_comm _ _

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A linear isometry, for example a mirror, carries the unit sphere to
itself and keeps the areas on it. -/
private lemma sphere_isometry (T : E ≃ₗᵢ[ℝ] E) (g : E → ℝ) :
    ∫ u : sphere (0:E) 1, g (T u) ∂(volume : Measure E).toSphere =
      ∫ u : sphere (0:E) 1, g u ∂(volume : Measure E).toSphere := by
  let φ : sphere (0:E) 1 ≃ₜ sphere (0:E) 1 :=
    { toFun := fun u => ⟨T u, by simp⟩
      invFun := fun u => ⟨T.symm u, by simp⟩
      left_inv := fun u => by simp
      right_inv := fun u => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hφ : MeasurePreserving φ (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
    refine ⟨φ.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply φ.measurable hs, Measure.toSphere_apply' _ hs,
      Measure.toSphere_apply' _ (φ.measurable hs)]
    congr 1
    have h1 : Set.Ioo (0:ℝ) 1 • ((↑) '' s : Set E) =
        T '' (Set.Ioo (0:ℝ) 1 • ((↑) '' (φ ⁻¹' s) : Set E)) := by
      ext y
      constructor
      · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
        refine ⟨r • T.symm u, ⟨r, hr, _, ⟨φ.symm u, by simpa using hu, rfl⟩,
          rfl⟩, by simp⟩
      · rintro ⟨_, ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        exact ⟨r, hr, _, ⟨φ u, hu, rfl⟩, by simp [φ]⟩
    rw [h1, ← T.measurePreserving.measure_preimage_emb
      T.toHomeomorph.measurableEmbedding (T '' _), T.injective.preimage_image]
  exact hφ.integral_comp φ.measurableEmbedding fun u => g u

private lemma sphere_integrable {g : E → ℝ} (hg : Continuous g) :
    Integrable (fun u : sphere (0:E) 1 => g u)
      (volume : Measure E).toSphere :=
  (hg.comp continuous_subtypeVal).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The mean square of `⟨x, u⟩` depends only on the length of `x`, because a
mirror carries `x` to any vector of the same length. -/
private lemma sphere_square {e : E} (he : ‖e‖ = 1) (x : E) :
    ∫ u : sphere (0:E) 1, ⟪x, (u:E)⟫ ^ 2 ∂(volume : Measure E).toSphere =
      ‖x‖ ^ 2 * ∫ u : sphere (0:E) 1, ⟪e, (u:E)⟫ ^ 2
        ∂(volume : Measure E).toSphere := by
  have h1 : ‖‖x‖ • e‖ = ‖x‖ := by simp [norm_smul, he]
  have hT := Submodule.reflection_sub h1
  set T := (Submodule.span ℝ {‖x‖ • e - x})ᗮ.reflection with hTdef
  rw [← sphere_isometry T fun u => ⟪x, u⟫ ^ 2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change ⟪x, T u⟫ ^ 2 = ‖x‖ ^ 2 * ⟪e, (u:E)⟫ ^ 2
  conv_lhs => rw [← hT, T.inner_map_map, real_inner_smul_left]
  ring

/-- **The mean stretch.** Over all directions `u`, that is, over the unit
sphere of a Euclidean space of dimension `n ≥ 1` with its measure of area, the
mean of the speed `⟨f u, u⟩` is `tr f / n`. -/
theorem mean_stretch [Nontrivial E] (f : E →ₗ[ℝ] E) :
    ⨍ u : sphere (0:E) 1, ⟪f u, (u:E)⟫ ∂(volume : Measure E).toSphere =
      LinearMap.trace ℝ E f / finrank ℝ E := by
  set σ := (volume : Measure E).toSphere with hσ
  obtain ⟨e, he⟩ := exists_norm_eq E zero_le_one
  set c := ∫ u : sphere (0:E) 1, ⟪e, (u:E)⟫ ^ 2 ∂σ with hc
  have hint : ∀ x y : E, Integrable
      (fun u : sphere (0:E) 1 => ⟪x, (u:E)⟫ * ⟪y, (u:E)⟫) σ := fun x y =>
    sphere_integrable (g := fun u => ⟪x, u⟫ * ⟪y, u⟫) (by fun_prop)
  have hB : ∀ x y : E,
      ∫ u : sphere (0:E) 1, ⟪x, (u:E)⟫ * ⟪y, (u:E)⟫ ∂σ = c * ⟪x, y⟫ := by
    intro x y
    have h1 : ∀ u : sphere (0:E) 1, ⟪x, (u:E)⟫ * ⟪y, (u:E)⟫ =
        4⁻¹ * (⟪x + y, (u:E)⟫ ^ 2 - ⟪x - y, (u:E)⟫ ^ 2) := by
      intro u
      rw [inner_add_left, inner_sub_left]
      ring
    simp_rw [h1]
    have h2 : ∀ z : E, Integrable
        (fun u : sphere (0:E) 1 => ⟪z, (u:E)⟫ ^ 2) σ := fun z =>
      sphere_integrable (g := fun u => ⟪z, u⟫ ^ 2) (by fun_prop)
    rw [integral_const_mul, integral_sub (h2 _) (h2 _),
      sphere_square he (x + y), sphere_square he (x - y), norm_add_sq_real,
      norm_sub_sq_real]
    ring
  have hf : ∫ u : sphere (0:E) 1, ⟪f u, (u:E)⟫ ∂σ =
      c * LinearMap.trace ℝ E f := by
    have h1 : ∀ u : sphere (0:E) 1, ⟪f u, (u:E)⟫ =
        ∑ i, ⟪f.adjoint (stdOrthonormalBasis ℝ E i), (u:E)⟫ *
          ⟪stdOrthonormalBasis ℝ E i, (u:E)⟫ := by
      intro u
      rw [← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [f.adjoint_inner_left, real_inner_comm]
    simp_rw [h1]
    rw [integral_finsetSum _ fun i _ => hint _ _,
      ← (stretch_speed f).2 (stdOrthonormalBasis ℝ E), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB, f.adjoint_inner_left, real_inner_comm]
  have hone : σ.real Set.univ = finrank ℝ E * c := by
    have h1 : ∀ u : sphere (0:E) 1,
        ∑ i, ⟪stdOrthonormalBasis ℝ E i, (u:E)⟫ *
          ⟪stdOrthonormalBasis ℝ E i, (u:E)⟫ = 1 := by
      intro u
      have h2 := (stdOrthonormalBasis ℝ E).sum_inner_mul_inner (u:E) (u:E)
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u, one_pow] at h2
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h2
      rw [real_inner_comm]
    have h3 : ∫ _ : sphere (0:E) 1, (1:ℝ) ∂σ = σ.real Set.univ := by simp
    rw [← h3, ← integral_congr_ae (Filter.Eventually.of_forall h1),
      integral_finsetSum _ fun i _ => hint _ _]
    simp_rw [hB, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
    simp
  have hne : σ.real Set.univ ≠ 0 := by
    rw [measureReal_ne_zero_iff]
    exact Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
  have hc0 : c ≠ 0 := fun h => hne (by rw [hone, h, mul_zero])
  have hn : (finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast (finrank_pos (R := ℝ) (M := E)).ne'
  rw [average_eq, hf, hone, smul_eq_mul]
  field_simp

end Stretch

/-- In the plane the directions are `u(φ) = (cos φ, sin φ)`, and the mean of
the speed `⟨A u, u⟩` over the circle is an integral over the angle. -/
theorem mean_stretch_plane (A : Matrix (Fin 2) (Fin 2) ℝ) :
    1 / (2 * Real.pi) * ∫ φ in (0:ℝ)..(2 * Real.pi),
      (A *ᵥ ![Real.cos φ, Real.sin φ]) ⬝ᵥ ![Real.cos φ, Real.sin φ] =
      1 / 2 * A.trace := by
  have h : ∀ φ : ℝ,
      (A *ᵥ ![Real.cos φ, Real.sin φ]) ⬝ᵥ ![Real.cos φ, Real.sin φ] =
      A 0 0 * Real.cos φ ^ 2 + (A 0 1 + A 1 0) * (Real.sin φ * Real.cos φ) +
        A 1 1 * Real.sin φ ^ 2 := by
    intro φ
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp_rw [h]
  have h1 : ∀ f : ℝ → ℝ, Continuous f →
      IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi) :=
    fun f hf => hf.intervalIntegrable _ _
  rw [intervalIntegral.integral_add (h1 _ (by fun_prop)) (h1 _ (by fun_prop)),
    intervalIntegral.integral_add (h1 _ (by fun_prop)) (h1 _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_sq, integral_sin_sq,
    integral_sin_mul_cos₁, Matrix.trace_fin_two]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  field_simp
  ring

/-- The worked example `A = (2 1; 1 1)` with the trace `3` and the determinant
`1`: the exact factor `1 + 3h + h²`, its values for `h = 1/4` and `h = 1/100`,
and the factor `e^{0.03}` of the flow after the same time. -/
theorem trace_example :
    (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).trace = 3 ∧
    (∀ h : ℝ, (1 + h • !![(2:ℝ), 1; 1, 1]).det = 1 + 3 * h + h ^ 2) ∧
    (1 + (1/4 : ℝ) • !![(2:ℝ), 1; 1, 1]).det = 1.8125 ∧
    (1 + (0.01 : ℝ) • !![(2:ℝ), 1; 1, 1]).det = 1.0301 ∧
    1.03045 < Real.exp 0.03 ∧ Real.exp 0.03 < 1.03046 := by
  have h : ∀ h : ℝ, (1 + h • !![(2:ℝ), 1; 1, 1]).det = 1 + 3 * h + h ^ 2 := by
    intro h
    rw [Matrix.det_fin_two]
    simp
    ring
  refine ⟨by norm_num [Matrix.trace_fin_two], h, by rw [h]; norm_num,
    by rw [h]; norm_num, ?_, ?_⟩
  · have := Real.sum_le_exp_of_nonneg (x := 0.03) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  · have := Real.exp_bound' (x := 0.03) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith

/-! ## Linear forms and the dual space -/

section Dual

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {m n : ℕ}

/-- **A covector is a row.** In a basis `e` the linear form `φ` is the row of
the numbers `φⱼ = φ(eⱼ)`, and `φ(x) = φ₁x₁ + … + φₙxₙ`. -/
theorem covector_is_row (e : Basis (Fin n) K V) (φ : V →ₗ[K] K) (x : V) :
    φ x = (fun j => φ (e j)) ⬝ᵥ e.repr x := by
  conv_lhs => rw [← e.sum_repr x, map_sum]
  simp [dotProduct, mul_comm]

/-- Three linear forms on the polynomials `p = a + bx + cx²`, as rows: the
value `p(1)`, the derivative `p'(0)`, the integral from `0` to `1`. -/
theorem three_covectors (a b c : ℝ) :
    a + b * 1 + c * 1 ^ 2 = ![(1:ℝ), 1, 1] ⬝ᵥ ![a, b, c] ∧
      HasDerivAt (fun x => a + b * x + c * x ^ 2)
        (![(0:ℝ), 1, 0] ⬝ᵥ ![a, b, c]) 0 ∧
      ∫ x in (0:ℝ)..1, (a + b * x + c * x ^ 2) =
        ![(1:ℝ), 1 / 2, 1 / 3] ⬝ᵥ ![a, b, c] := by
  refine ⟨?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_succ]; ring
  · refine ((((hasDerivAt_id' (0:ℝ)).const_mul b).const_add a).add
      ((hasDerivAt_pow 2 (0:ℝ)).const_mul c)).congr_deriv ?_
    simp [dotProduct, Fin.sum_univ_succ]
  · have h : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
        (fun x => a * x + b * x ^ 2 / 2 + c * x ^ 3 / 3)
        (a + b * x + c * x ^ 2) x := fun x _ => by
      refine ((((hasDerivAt_id' x).const_mul a).add
        (((hasDerivAt_pow 2 x).const_mul b).div_const 2)).add
        (((hasDerivAt_pow 3 x).const_mul c).div_const 3)).congr_deriv ?_
      push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h
      (by apply Continuous.intervalIntegrable; fun_prop)]
    simp [dotProduct, Fin.sum_univ_succ]
    ring

/-- **Level lines.** If `φ(x)` is the whole number `m`, then the arrow from
`0` to `x` crosses exactly `m` of the lines `φ = k`, `k` a whole number (the
start is not counted, the end is). -/
theorem lines_crossed {V : Type*} [AddCommGroup V] [Module ℝ V]
    (φ : V →ₗ[ℝ] ℝ) (x : V) {m : ℕ} (hx : φ x = m) (hm : m ≠ 0) :
    {t : ℝ | 0 < t ∧ t ≤ 1 ∧ ∃ k : ℤ, φ (t • x) = k}.ncard = m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have h : {t : ℝ | 0 < t ∧ t ≤ 1 ∧ ∃ k : ℤ, φ (t • x) = k} =
      (fun k : ℕ => (k:ℝ) / m) '' (Finset.Icc 1 m : Finset ℕ) := by
    ext t
    simp only [Set.mem_ofPred_eq, map_smul, smul_eq_mul, hx, Set.mem_image,
      Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨h0, h1, k, hk⟩
      have hk0 : 0 < k := by
        have : (0:ℝ) < k := hk ▸ mul_pos h0 hm'
        exact_mod_cast this
      have hk1 : k ≤ m := by
        have : (k:ℝ) ≤ m := by rw [← hk]; nlinarith
        exact_mod_cast this
      obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk0.le
      refine ⟨j, ⟨by exact_mod_cast hk0, by exact_mod_cast hk1⟩, ?_⟩
      rw [div_eq_iff hm'.ne']
      exact_mod_cast hk.symm
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      have h1' : (1:ℝ) ≤ k := by exact_mod_cast h1
      have h2' : (k:ℝ) ≤ m := by exact_mod_cast h2
      refine ⟨by positivity, (div_le_one hm').2 h2', k, ?_⟩
      rw [div_mul_cancel₀ _ hm'.ne']
      simp
  rw [h, Set.ncard_image_of_injective _ fun a b hab => ?_,
    Set.ncard_coe_finset, Nat.card_Icc, Nat.add_sub_cancel]
  exact_mod_cast (div_left_inj₀ hm'.ne').1 hab

/-- The dual basis: `φⁱ` is `1` on `eᵢ` and `0` on the other vectors of the
basis, so it reads off the component number `i`; every linear form is
`φ = ∑ φ(eᵢ) φⁱ`; and the dual space has the dimension of the space. -/
theorem dual_basis (e : Basis (Fin n) K V) :
    (∀ i j, e.dualBasis i (e j) = if j = i then 1 else 0) ∧
      (∀ i x, e.dualBasis i x = e.repr x i) ∧
      (∀ φ : Dual K V, φ = ∑ i, φ (e i) • e.dualBasis i) ∧
      finrank K (Dual K V) = finrank K V := by
  refine ⟨e.dualBasis_apply_self, e.dualBasis_apply, fun φ => ?_,
    Subspace.dual_finrank_eq⟩
  have h := e.dualBasis.sum_repr φ
  simp only [Basis.dualBasis_repr] at h
  exact h.symm

/-- If the basis stands in the columns of `P`, the dual basis stands in the
rows of `P⁻¹`. -/
theorem dual_basis_rows {P : Matrix (Fin n) (Fin n) K} (hP : P.det ≠ 0)
    (i j : Fin n) :
    P⁻¹ i ⬝ᵥ (fun k => P k j) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun
    (Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.2 hP)) i) j
  rwa [Matrix.one_apply] at h

/-- **Two opposite ways to change.** Let the columns of `P` be the vectors of
the new basis `e'` written in the old basis `e`. The components of a vector
change by `P⁻¹`, the components of a covector by `P`, and the number `φ(x)`
is the same in both bases. -/
theorem two_ways_to_change (e e' : Basis (Fin n) K V)
    (P : Matrix (Fin n) (Fin n) K) (hP : ∀ j, e' j = ∑ i, P i j • e i)
    (φ : V →ₗ[K] K) (x : V) :
    ⇑(e'.repr x) = P⁻¹ *ᵥ e.repr x ∧
      (fun j => φ (e' j)) = (fun j => φ (e j)) ᵥ* P ∧
      (fun j => φ (e' j)) ⬝ᵥ e'.repr x = (fun j => φ (e j)) ⬝ᵥ e.repr x := by
  have hPe : P = e.toMatrix e' := by
    ext i j
    rw [Basis.toMatrix_apply, hP j]
    simp [Finsupp.single_apply]
  have h2 : P⁻¹ = e'.toMatrix e :=
    Matrix.inv_eq_left_inv
      (by rw [hPe]; exact e'.toMatrix_mul_toMatrix_flip e)
  refine ⟨by rw [h2, Basis.toMatrix_mulVec_repr], ?_, ?_⟩
  · funext j
    rw [hP j, map_sum]
    simp [Matrix.vecMul, dotProduct, mul_comm]
  · rw [← covector_is_row, ← covector_is_row]

/-- **Two opposite ways to change.** In the basis of the columns of `P` a
vector has the components `P⁻¹x`, a covector the components `φP`, and the
number `φ(x)` stays the same. -/
theorem pairing_invariant {P : Matrix (Fin n) (Fin n) K} (hP : P.det ≠ 0)
    (φ x : Fin n → K) : (φ ᵥ* P) ⬝ᵥ (P⁻¹ *ᵥ x) = φ ⬝ᵥ x := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.2 hP), Matrix.one_mulVec]

/-- The worked example: the covector `(1, 2)`, the vector `(4, 1)` and the
basis `(1, 1)`, `(-2, 1)`. -/
theorem covector_example :
    ![(1:ℝ), 2] ⬝ᵥ ![4, 1] = 6 ∧
      !![(1:ℝ), -2; 1, 1]⁻¹ *ᵥ ![4, 1] = ![2, -1] ∧
      ![(1:ℝ), 2] ᵥ* !![1, -2; 1, 1] = ![3, 0] ∧
      ![(3:ℝ), 0] ⬝ᵥ ![2, -1] = 6 := by
  refine ⟨by norm_num [dotProduct, Fin.sum_univ_succ], ?_, ?_,
    by norm_num [dotProduct, Fin.sum_univ_succ]⟩
  · rw [(inverse_two (by norm_num)).1]
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · ext i
    fin_cases i <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

/-- Units are a change of basis. From metres to centimetres a length grows
from `2` to `200`, a slope falls from `3` to `0.03`, and the product stays
`6`. -/
theorem units_example :
    !![(1:ℝ) / 100]⁻¹ *ᵥ ![2] = ![200] ∧
      ![(3:ℝ)] ᵥ* !![1 / 100] = ![0.03] ∧
      ![(3:ℝ)] ⬝ᵥ ![2] = 6 ∧ ![(0.03:ℝ)] ⬝ᵥ ![200] = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : !![(1:ℝ) / 100]⁻¹ = !![100] := by
      apply Matrix.inv_eq_left_inv
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply]
    rw [h]
    ext i
    fin_cases i
    norm_num [Matrix.mulVec, dotProduct]
  · ext i
    fin_cases i
    norm_num [Matrix.vecMul, dotProduct]
  · norm_num [dotProduct]
  · norm_num [dotProduct]

/-- For an orthogonal `P` the two ways agree: written as columns, a vector and
a covector change by the same matrix. -/
theorem orthogonal_change {P : Matrix (Fin n) (Fin n) K} (hP : Pᵀ * P = 1)
    (φ : Fin n → K) : φ ᵥ* P = P⁻¹ *ᵥ φ := by
  rw [Matrix.inv_eq_left_inv hP, Matrix.mulVec_transpose]

open scoped RealInnerProductSpace Gradient in
/-- The gradient is the vector made from the differential by the scalar
product: the only `g` with `⟨g, v⟩ = df(v)` for every `v`. -/
theorem gradient_from_differential {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (f : F → ℝ) (x g : F) :
    (∀ v, ⟪g, v⟫ = fderiv ℝ f x v) ↔ g = ∇ f x := by
  have h : ∀ v, ⟪∇ f x, v⟫ = fderiv ℝ f x v := fun v => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  constructor
  · intro hg
    exact ext_inner_right ℝ fun v => (hg v).trans (h v).symm
  · rintro rfl
    exact h

/-- **The transposed matrix carries forms back.** For matrices:
`(ψA)x = ψ(Ax)`, and `ψA` written as a column is `Aᵀψ`; the order of a product
is reversed, and the rank stays. -/
theorem transposed_pulls_back {l : ℕ} (A : Matrix (Fin l) (Fin m) K)
    (B : Matrix (Fin m) (Fin n) K) (ψ : Fin l → K) (x : Fin m → K) :
    (ψ ᵥ* A) ⬝ᵥ x = ψ ⬝ᵥ (A *ᵥ x) ∧ ψ ᵥ* A = Aᵀ *ᵥ ψ ∧
      (A * B)ᵀ = Bᵀ * Aᵀ ∧ Aᵀ.rank = A.rank :=
  ⟨(Matrix.dotProduct_mulVec ψ A x).symm, (Matrix.mulVec_transpose A ψ).symm,
    Matrix.transpose_mul A B, Matrix.rank_transpose A⟩

/-- For a linear map `A : V → W`, the map of forms `ψ ↦ ψ ∘ A` has, in the
dual bases, the transposed matrix. -/
theorem matrix_of_dual_map (e : Basis (Fin n) K V) (f : Basis (Fin m) K W)
    (A : V →ₗ[K] W) :
    (∀ (ψ : Dual K W) (x : V), A.dualMap ψ x = ψ (A x)) ∧
      LinearMap.toMatrix f.dualBasis e.dualBasis A.dualMap =
        (LinearMap.toMatrix e f A)ᵀ := by
  refine ⟨fun _ _ => rfl, ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.transpose_apply,
    LinearMap.toMatrix_apply, Basis.dualBasis_repr]
  exact f.dualBasis_apply j (A (e i))

private lemma row_form (φ : (Fin n → K) →ₗ[K] K) (x : Fin n → K) :
    φ x = (fun j => φ (Pi.single j 1)) ⬝ᵥ x := by
  rw [covector_is_row (Pi.basisFun K (Fin n)) φ x]
  simp [dotProduct]

/-- **The test of solvability.** The system `Ax = b` has a solution exactly
when every row `ψ` with `ψA = 0` has `ψ(b) = 0`. -/
theorem solvable_iff (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K) :
    (∃ x, A *ᵥ x = b) ↔ ∀ ψ : Fin m → K, ψ ᵥ* A = 0 → ψ ⬝ᵥ b = 0 := by
  constructor
  · rintro ⟨x, rfl⟩ ψ hψ
    rw [Matrix.dotProduct_mulVec, hψ, zero_dotProduct]
  · intro h
    by_contra hb
    have hb' : b ∉ LinearMap.range A.mulVecLin := by
      rintro ⟨x, hx⟩
      exact hb ⟨x, hx⟩
    obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem hb'
    apply hf
    rw [row_form f b]
    apply h
    ext j
    have hj : A *ᵥ Pi.single j 1 ∈ LinearMap.ker f :=
      hle ⟨Pi.single j 1, rfl⟩
    rw [LinearMap.mem_ker, row_form, Matrix.dotProduct_mulVec] at hj
    simpa using hj

end Dual

/-- For the worked system one row is enough for the test, `ψ = (1, -1, 1)`:
`b = (4, 9, 5)` passes it and `b = (4, 9, 6)` does not. -/
theorem system_test (b : Fin 3 → ℝ) :
    (∃ x, sysA *ᵥ x = b) ↔ b 0 - b 1 + b 2 = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    simp [sysA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    ring
  · intro h
    refine ⟨![3 * b 0 - b 1, 0, b 1 - 2 * b 0, 0], ?_⟩
    ext i
    fin_cases i <;>
      simp [sysA, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;>
      linarith

/-! ## The exercises -/

open Polynomial in
/-- Exercise 1. The polynomials `1 + x`, `1 - x`, `x²` are a basis of the
polynomials of degree at most two; `1 + x`, `x + x²`, `1 - x²` are not
independent, since the first is the sum of the other two. The determinants of
the two tables of components are `-2` and `0`. -/
theorem ex_polynomial_bases :
    (LinearIndependent ℝ ![(1 + X : ℝ[X]), 1 - X, X ^ 2] ∧
      Submodule.span ℝ (Set.range ![(1 + X : ℝ[X]), 1 - X, X ^ 2]) =
        degreeLE ℝ 2) ∧
    ((1 + X : ℝ[X]) = (X + X ^ 2) + (1 - X ^ 2) ∧
      ¬ LinearIndependent ℝ ![(1 + X : ℝ[X]), X + X ^ 2, 1 - X ^ 2]) ∧
    !![(1:ℝ), 1, 0; 1, -1, 0; 0, 0, 1].det = -2 ∧
      !![(1:ℝ), 0, 1; 1, 1, 0; 0, 1, -1].det = 0 := by
  have hi : LinearIndependent ℝ ![(1 + X : ℝ[X]), 1 - X, X ^ 2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    have h0 := congrArg (fun p => p.coeff 0) hc
    have h1 := congrArg (fun p => p.coeff 1) hc
    have h2 := congrArg (fun p => p.coeff 2) hc
    simp [coeff_one, coeff_X, coeff_X_pow] at h0 h1 h2
    intro i
    fin_cases i <;> simp <;> linarith
  have hd := (dim_polynomials (K := ℝ) 2).2.2
  rw [Nat.cast_ofNat] at hd
  have hf : FiniteDimensional ℝ (degreeLE ℝ 2) :=
    Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hle : Submodule.span ℝ (Set.range ![(1 + X : ℝ[X]), 1 - X, X ^ 2]) ≤
      degreeLE ℝ 2 := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, mem_degreeLE]
    fin_cases i <;> simp <;> compute_degree <;> exact one_le_two
  refine ⟨⟨hi, Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card hi, hd, Fintype.card_fin])⟩,
    ⟨by ring, fun h => ?_⟩, by eval_det, by eval_det⟩
  have h1 := Fintype.linearIndependent_iff.1 h ![1, -1, -1]
    (by rw [Fin.sum_univ_three]; simp; ring) 0
  simp at h1

/-- Exercise 2. The map `p(x) ↦ p(x + 1)` on the polynomials
`a + bx + cx²`: its matrix, which is `1 + N + N²/2` with the matrix `N` of
the derivative, and its determinant. -/
theorem ex_shift (a b c x : ℝ) :
    a + b * (x + 1) + c * (x + 1) ^ 2 =
      ![1, x, x ^ 2] ⬝ᵥ (!![(1:ℝ), 1, 1; 0, 1, 2; 0, 0, 1] *ᵥ ![a, b, c]) ∧
    !![(1:ℝ), 1, 1; 0, 1, 2; 0, 0, 1] =
      1 + !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0] +
        (1 / 2 : ℝ) • !![(0:ℝ), 1, 0; 0, 0, 2; 0, 0, 0] ^ 2 ∧
    !![(1:ℝ), 1, 1; 0, 1, 2; 0, 0, 1].det = 1 := by
  refine ⟨?_, ?_, by eval_det⟩
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pow_succ]

/-- Exercise 3. The problem of the *Nine Chapters*: `3x + 2y + z = 39`,
`2x + 3y + z = 34`, `x + 2y + 3z = 26`. -/
theorem ex_grain (x y z : ℝ) :
    3 * x + 2 * y + z = 39 ∧ 2 * x + 3 * y + z = 34 ∧
      x + 2 * y + 3 * z = 26 ↔ x = 37 / 4 ∧ y = 17 / 4 ∧ z = 11 / 4 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- Exercise 4. Vandermonde's determinant of order three, in any field, and
its value for `2, 3, 5`. -/
theorem ex_vandermonde {K : Type*} [Field K] (a b c : K) :
    !![1, 1, 1; a, b, c; a ^ 2, b ^ 2, c ^ 2].det =
      (b - a) * (c - a) * (c - b) ∧
    !![(1:ℝ), 1, 1; 2, 3, 5; 4, 9, 25].det = 6 := by
  refine ⟨?_, by eval_det⟩
  rw [Matrix.det_fin_three]
  simp
  ring

open MeasureTheory in
/-- Exercise 5. A matrix of order three with the determinant `-2`: a body of
volume `5` goes to a body of volume `10`; the determinants of `A⁻¹` and of
`3A` are `-1/2` and `-54`. -/
theorem ex_minus_two (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det = -2)
    (S : Set (Fin 3 → ℝ)) (hS : volume S = 5) :
    volume ((fun x => A *ᵥ x) '' S) = 10 ∧ A⁻¹.det = -1 / 2 ∧
      ((3:ℝ) • A).det = -54 := by
  have h := Measure.addHaar_image_linearMap volume A.mulVecLin S
  rw [Matrix.det_mulVecLin, hA, hS] at h
  refine ⟨h.trans ?_, ?_, ?_⟩
  · norm_num
  · rw [Matrix.det_nonsing_inv, hA, Ring.inverse_eq_inv']; norm_num
  · rw [Matrix.det_smul, hA, Fintype.card_fin]; norm_num

/-- Exercise 6. The basis `(1, 2)`, `(1, 3)`: its dual basis stands in the
rows of `P⁻¹`, and the covector `(5, 2)` has the new components `(9, 11)`. -/
theorem ex_dual_basis :
    !![(1:ℝ), 1; 2, 3]⁻¹ = !![3, -1; -2, 1] ∧
      ![(5:ℝ), 2] ᵥ* !![1, 1; 2, 3] = ![9, 11] ∧
      ![(9:ℝ), 11] ᵥ* !![3, -1; -2, 1] = ![5, 2] := by
  refine ⟨?_, ?_, ?_⟩
  · apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_succ]
  all_goals
    ext i
    fin_cases i <;>
      norm_num [Matrix.vecMul, dotProduct, Fin.sum_univ_succ]

open MeasureTheory in
/-- Exercise 7. A drop `S` of the area `2` in the field `x' = Ax` with the
trace `1/2`: at the start its area grows with the speed `1`, and after the
time `2` it is `2e`. With the number `d` in the place of `-1/2` the drop keeps
its area for all times exactly when `d = -1`. -/
theorem ex_drop {Φ Ψ : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ)} {d : ℝ}
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun s => Φ s x) (!![1, 2; 3, -1/2] *ᵥ Φ t x) t)
    (hΨ0 : ∀ x, Ψ 0 x = x)
    (hΨ : ∀ x t, HasDerivAt (fun s => Ψ s x) (!![1, 2; 3, d] *ᵥ Ψ t x) t)
    (S : Set (Fin 2 → ℝ)) (hS : volume S = 2) :
    HasDerivAt (fun t => volume.real (Φ t '' S)) 1 0 ∧
      volume (Φ 2 '' S) = ENNReal.ofReal (2 * Real.exp 1) ∧
      5.436 < 2 * Real.exp 1 ∧ 2 * Real.exp 1 < 5.437 ∧
      ((∀ t, volume (Ψ t '' S) = 2) ↔ d = -1) := by
  obtain ⟨h1, h2, -⟩ := volume_under_flow _ hΦ0 hΦ
  obtain ⟨h3, -, -⟩ := volume_under_flow _ hΨ0 hΨ
  have ht : (!![1, 2; 3, -1/2] : Matrix (Fin 2) (Fin 2) ℝ).trace = 1 / 2 := by
    norm_num [Matrix.trace_fin_two]
  have hd : (!![1, 2; 3, d] : Matrix (Fin 2) (Fin 2) ℝ).trace = 1 + d := by
    simp [Matrix.trace_fin_two]
  refine ⟨?_, ?_, ?_, ?_, fun h => ?_, fun h t => ?_⟩
  · refine (h2 0 S).congr_deriv ?_
    rw [ht, measureReal_def, h1, hS]
    norm_num
  · rw [h1, ht, hS, mul_comm (2:ℝ) (Real.exp 1),
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    norm_num
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]
  · have h4 := h 1
    rw [h3, hd, hS] at h4
    have h5 : ENNReal.ofReal (Real.exp (1 * (1 + d))) = 1 :=
      (ENNReal.mul_eq_right (by norm_num) (by norm_num)).1 h4
    have h6 := Real.exp_eq_one_iff _ |>.1 (ENNReal.ofReal_eq_one.1 h5)
    linarith
  · rw [h3, hd, hS, h]
    simp

end IntroMatrices
