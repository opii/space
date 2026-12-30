/-
The differential, the chain rule and the Jacobian
(lesson `differential_chain_rule_jacobian`).

* Partial derivatives `∂[j] f` (`partialD`) and derivatives along vectors. Two
  functions have them at the origin and have no differential there
  (`partials_not_enough`, `all_directions_not_enough`).
* The differential is Mathlib's `HasFDerivAt`; `HasJacobian f J p` names its
  matrix. The entries are the partial derivatives (`jacobian_entries`).
  Continuous partial derivatives give a differential, which is proved by a
  walk along the axes (`continuous_partials_suffice`).
* The determinant of the Jacobian matrix is the local factor of volume
  (`local_volume_factor`). The image of a square under `z ↦ z²` and a piece of
  a ring are measured exactly.
* The chain rule for maps and for matrices, the differential of an inverse
  map, the derivative along a curve, Euler's theorem on homogeneous functions,
  new coordinates, `∂/∂r` and `∂/∂φ`.
* The gradient: the steepest direction, the right angle to the level sets, and
  the components `G⁻¹b` in new coordinates (`gradient_new_coordinates`).
* Second derivatives: the order does not matter (`mixed_partials_commute`),
  with Peano's function as the counterexample, and Taylor's formula to the
  second order (`taylor_two`, `taylor_hessian`).
* The test for extrema by the form of the Hessian matrix, in `n` and in two
  variables (`test_extrema`, `test_two`), with a valley, a pass and a case
  that the test does not decide.
* The divergence is the trace of the differential. Along a flow the
  determinant grows with the speed `div v` times itself (`flow_determinant`,
  `flow_formula`), so a field without divergence keeps every volume
  (`flow_keeps_volume`).
* The Laplacian is the trace of the Hessian matrix, `n` times the mean of the
  second derivatives over all directions (`laplacian_mean`), and it compares a
  value with the mean over a small sphere (`laplacian_sphere_mean`).
* The answers of the six exercises (`ex_…`).

That the flow of a field of class `C²` is itself of class `C²` is not proved
here; the theorems on flows have it as a hypothesis.
-/
import Mathlib
import SpaceLean.IntroMatrices
import SpaceLean.IntroConics

namespace IntroDifferential

open Filter Topology Asymptotics Matrix Function

/-! ## Partial derivatives -/

section Partial

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- **The partial derivative** `∂f/∂xⱼ` at `x`: the other variables are held
fixed and `f` is differentiated by the variable with the number `j`. -/
noncomputable def partialD (j : Fin n) (f : (Fin n → ℝ) → F)
    (x : Fin n → ℝ) : F :=
  deriv (fun t => f (update x j t)) (x j)

@[inherit_doc]
scoped notation "∂[" j "]" => partialD j

/-- **The derivative along a vector.** `HasLineDerivAt ℝ f d p v` says that
`(f(p + tv) - f(p)) / t → d` for `t → 0`. -/
theorem directional_definition (f : E → F) (p v : E) (d : F) :
    HasLineDerivAt ℝ f d p v ↔
      Tendsto (fun t : ℝ => t⁻¹ • (f (p + t • v) - f p)) (𝓝[≠] 0) (𝓝 d) :=
  hasLineDerivAt_iff_tendsto_slope_zero

private lemma update_line (p : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    p + t • Pi.single j (1:ℝ) = update p j (p j + t) := by
  ext i
  by_cases h : i = j
  · subst h; simp
  · simp [h]

/-- The derivative along the vector `eⱼ` is the derivative by the variable
`xⱼ`, the other variables being held fixed. -/
theorem partial_is_directional (f : (Fin n → ℝ) → F) (p : Fin n → ℝ)
    (j : Fin n) (d : F) :
    HasLineDerivAt ℝ f d p (Pi.single j 1) ↔
      HasDerivAt (fun t => f (update p j t)) d (p j) := by
  unfold HasLineDerivAt
  simp_rw [update_line]
  constructor
  · intro h
    have h1 := HasDerivAt.comp_const_add (-p j) (p j)
      (f := fun t => f (update p j (p j + t))) (by simpa using h)
    simpa using h1
  · intro h
    exact HasDerivAt.comp_const_add (p j) 0
      (f := fun t => f (update p j t)) (by simpa using h)

/-- The other variables are constants: `f = x²y` has the partial derivatives
`2xy` and `x²`. -/
theorem partial_example {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ q, f q = q 0 ^ 2 * q 1) (q : Fin 2 → ℝ) :
    ∂[0] f q = 2 * q 0 * q 1 ∧ ∂[1] f q = q 0 ^ 2 := by
  constructor
  · have h : HasDerivAt (fun t : ℝ => t ^ 2 * q 1) (2 * q 0 * q 1) (q 0) := by
      simpa using (hasDerivAt_pow 2 (q 0)).mul_const (q 1)
    refine Eq.trans ?_ h.deriv
    simp [partialD, hf]
  · have h : HasDerivAt (fun t : ℝ => q 0 ^ 2 * t) (q 0 ^ 2) (q 1) := by
      simpa using (hasDerivAt_id (q 1)).const_mul (q 0 ^ 2)
    refine Eq.trans ?_ h.deriv
    simp [partialD, hf]

/-- **Two partial derivatives and no limit.** For `f = xy/(x² + y²)`, with
`f(0, 0) = 0`, both partial derivatives at the origin are `0`; on the ray with
the angle `φ` the value is `sin(2φ)/2` all the way to the origin, so it is
`1/2` on the diagonal and `f` is not continuous at the origin. -/
theorem partials_not_enough {f : ℝ → ℝ → ℝ}
    (hf : ∀ x y, f x y = x * y / (x ^ 2 + y ^ 2)) :
    HasDerivAt (fun x => f x 0) 0 0 ∧ HasDerivAt (fun y => f 0 y) 0 0 ∧
    (∀ r φ : ℝ, r ≠ 0 →
      f (r * Real.cos φ) (r * Real.sin φ) = Real.sin (2 * φ) / 2) ∧
    (∀ t : ℝ, t ≠ 0 → f t t = 1 / 2) ∧ f 0 0 = 0 ∧
    ¬ ContinuousAt (fun q : ℝ × ℝ => f q.1 q.2) (0, 0) := by
  have h4 : ∀ t : ℝ, t ≠ 0 → f t t = 1 / 2 := by
    intro t ht
    rw [hf]
    field_simp
    norm_num
  refine ⟨?_, ?_, ?_, h4, by simp [hf], ?_⟩
  · simpa [hf] using hasDerivAt_const (0:ℝ) (0:ℝ)
  · simpa [hf] using hasDerivAt_const (0:ℝ) (0:ℝ)
  · intro r φ hr
    have h1 : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
    rw [hf, h1, Real.sin_two_mul]
    field_simp
  · intro hc
    have h1 : Tendsto (fun t : ℝ => (t, t)) (𝓝[≠] 0) (𝓝 ((0:ℝ), (0:ℝ))) :=
      ((continuous_id.prodMk continuous_id).tendsto (0:ℝ)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => f t t) (𝓝[≠] 0) (𝓝 (f 0 0)) :=
      hc.tendsto.comp h1
    have h3 : Tendsto (fun t : ℝ => f t t) (𝓝[≠] 0) (𝓝 (1 / 2)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with t ht using (h4 t ht).symm)
    have h5 := tendsto_nhds_unique h2 h3
    rw [hf] at h5
    norm_num at h5

/-- **Derivatives in all directions are not enough either.** The function
`g = x²y/(x² + y²)`, with `g(0, 0) = 0`, is continuous and has at the origin
the derivative `g(v)` along every vector `v`; but `g(1, 0) = g(0, 1) = 0` and
`g(1, 1) = 1/2`, so this is not linear in `v` and there is no differential. -/
theorem all_directions_not_enough {g : ℝ × ℝ → ℝ}
    (hg : ∀ q, g q = q.1 ^ 2 * q.2 / (q.1 ^ 2 + q.2 ^ 2)) :
    ContinuousAt g 0 ∧ (∀ v, HasLineDerivAt ℝ g (g v) 0 v) ∧
    g (1, 0) = 0 ∧ g (0, 1) = 0 ∧ g (1, 1) = 1 / 2 ∧
    ¬ DifferentiableAt ℝ g 0 := by
  have h0 : g 0 = 0 := by simp [hg]
  have hb : ∀ q, |g q| ≤ |q.2| := by
    intro q
    rw [hg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg q.1),
      abs_of_nonneg (by positivity : (0:ℝ) ≤ q.1 ^ 2 + q.2 ^ 2)]
    refine div_le_of_le_mul₀ (by positivity) (abs_nonneg _) ?_
    nlinarith [mul_nonneg (abs_nonneg q.2) (sq_nonneg q.2)]
  have hl : ∀ v, HasLineDerivAt ℝ g (g v) 0 v := by
    intro v
    have h1 : (fun t : ℝ => g (0 + t • v)) = fun t => t * g v := by
      funext t
      by_cases ht : t = 0
      · simp [ht, h0]
      · simp only [hg, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        by_cases hv : v.1 ^ 2 + v.2 ^ 2 = 0
        · have hv' : (t * v.1) ^ 2 + (t * v.2) ^ 2 = 0 := by
            linear_combination t ^ 2 * hv
          rw [hv, hv']; simp
        · have hv' : (t * v.1) ^ 2 + (t * v.2) ^ 2 ≠ 0 := by
            have : (t * v.1) ^ 2 + (t * v.2) ^ 2 =
              t ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring
            rw [this]
            exact mul_ne_zero (pow_ne_zero 2 ht) hv
          field_simp
    unfold HasLineDerivAt
    rw [h1]
    simpa using (hasDerivAt_id (0:ℝ)).mul_const (g v)
  have h10 : g (1, 0) = 0 := by simp [hg]
  have h01 : g (0, 1) = 0 := by simp [hg]
  have h11 : g (1, 1) = 1 / 2 := by rw [hg]; norm_num
  refine ⟨?_, hl, h10, h01, h11, ?_⟩
  · unfold ContinuousAt
    rw [h0]
    refine squeeze_zero_norm (fun q => hb q) ?_
    have : Continuous fun q : ℝ × ℝ => |q.2| := by fun_prop
    simpa using this.tendsto 0
  · intro hd
    have h2 : ∀ v, fderiv ℝ g 0 v = g v := fun v =>
      (hd.hasFDerivAt.hasLineDerivAt v).unique (hl v)
    have h3 : fderiv ℝ g 0 (1, 1) =
        fderiv ℝ g 0 (1, 0) + fderiv ℝ g 0 (0, 1) := by
      rw [← map_add]; simp
    rw [h2, h2, h2, h10, h01, h11] at h3
    norm_num at h3

end Partial

/-! ## The differential -/

section Differential

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {m n : ℕ}

/-- **The differential.** `HasFDerivAt f A p` says that the linear map `A` is
the differential of `f` at `p`: `f(p + h) = f(p) + Ah + o(‖h‖)`. -/
theorem differential_definition (f : E → F) (A : E →L[ℝ] F) (p : E) :
    HasFDerivAt f A p ↔
      (fun h => f (p + h) - f p - A h) =o[𝓝 0] fun h => ‖h‖ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_norm_right]

/-- **What follows at once.** Along the vector `v` the function has the
derivative `Av`; so there is only one differential; and a differentiable
function is continuous. -/
theorem differential_properties {f : E → F} {A : E →L[ℝ] F} {p : E}
    (hf : HasFDerivAt f A p) :
    (∀ v, HasLineDerivAt ℝ f (A v) p v) ∧
    (∀ B : E →L[ℝ] F, HasFDerivAt f B p → B = A) ∧ ContinuousAt f p :=
  ⟨hf.hasLineDerivAt, fun _ hB => hB.unique hf, hf.continuousAt⟩

/-- **The Jacobian matrix.** `HasJacobian f J p` says that `f` is
differentiable at `p` and that its differential has the matrix `J`. -/
def HasJacobian (f : (Fin n → ℝ) → Fin m → ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
    (p : Fin n → ℝ) : Prop :=
  HasFDerivAt f (LinearMap.toContinuousLinearMap J.mulVecLin) p

private lemma euclid_theta (l : Filter (Fin n → ℝ)) :
    (fun h : Fin n → ℝ => √(∑ i, h i ^ 2)) =Θ[l] fun h => h := by
  constructor
  · refine IsBigO.of_bound √n (Eventually.of_forall fun h => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← Real.sqrt_sq (norm_nonneg h), ← Real.sqrt_mul (Nat.cast_nonneg n)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ i, h i ^ 2 ≤ ∑ _i : Fin n, ‖h‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm h i) 2
      _ = n * ‖h‖ ^ 2 := by simp
  · refine IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
    rw [one_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun i => h i ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ i)

/-- The definition in coordinates, with the Euclidean length of `h`:
`f(p + h) = f(p) + Jh + o(‖h‖)`. -/
theorem jacobian_definition (f : (Fin n → ℝ) → Fin m → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ) :
    HasJacobian f J p ↔ (fun h => f (p + h) - f p - J *ᵥ h) =o[𝓝 0]
      fun h => √(∑ i, h i ^ 2) := by
  rw [HasJacobian, hasFDerivAt_iff_isLittleO_nhds_zero]
  exact (euclid_theta _).isLittleO_congr_right.symm

private lemma jacobian_apply (J : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    LinearMap.toContinuousLinearMap J.mulVecLin v = J *ᵥ v := rfl

/-- **The columns are the partial derivatives.** If the differential of `f`
at `p` has the matrix `J`, then `Jᵢⱼ = ∂fᵢ/∂xⱼ`, and along every vector `v`
the derivative is `Jv = ∑ vⱼ ∂f/∂xⱼ`. -/
theorem jacobian_entries {f : (Fin n → ℝ) → Fin m → ℝ}
    {J : Matrix (Fin m) (Fin n) ℝ} {p : Fin n → ℝ} (hf : HasJacobian f J p) :
    (∀ i j, HasDerivAt (fun t => f (update p j t) i) (J i j) (p j)) ∧
    (∀ j, ∂[j] f p = J.col j) ∧
    ∀ v, HasLineDerivAt ℝ f (J *ᵥ v) p v ∧
      J *ᵥ v = ∑ j, v j • ∂[j] f p := by
  have h1 : ∀ j, HasDerivAt (fun t => f (update p j t)) (J.col j) (p j) := by
    intro j
    rw [← partial_is_directional]
    have h := HasFDerivAt.hasLineDerivAt hf (Pi.single j 1)
    rwa [jacobian_apply, mulVec_single_one] at h
  have h2 : ∀ j, ∂[j] f p = J.col j := fun j => (h1 j).deriv
  refine ⟨fun i j => (hasDerivAt_pi.1 (h1 j)) i, h2, fun v => ⟨?_, ?_⟩⟩
  · exact HasFDerivAt.hasLineDerivAt hf v
  · simp_rw [h2]
    ext i
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

/-- A map that is differentiable at `p` has there the matrix of its partial
derivatives: this is how a Jacobian matrix is computed. -/
theorem jacobian_of_partials {f : (Fin n → ℝ) → Fin m → ℝ}
    {J : Matrix (Fin m) (Fin n) ℝ} {p : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f p)
    (h : ∀ i j, HasDerivAt (fun t => f (update p j t) i) (J i j) (p j)) :
    HasJacobian f J p := by
  have h1 : HasJacobian f (LinearMap.toMatrix' (fderiv ℝ f p : _ →ₗ[ℝ] _))
      p := by
    refine hf.hasFDerivAt.congr_fderiv ?_
    ext v i
    simp
  have h2 : LinearMap.toMatrix' (fderiv ℝ f p : _ →ₗ[ℝ] _) = J := by
    ext i j
    exact ((jacobian_entries h1).1 i j).unique (h i j)
  rwa [h2] at h1

/-- **The walk along the axes.** From `x` to `y` one coordinate at a time:
each step changes one coordinate only, and the derivative by this coordinate
estimates the increment. -/
private lemma walk {f : (Fin n → ℝ) → F} {D : (Fin n → ℝ) → Fin n → F}
    {p : Fin n → ℝ}
    (hD : ∀ᶠ x in 𝓝 p, ∀ j,
      HasDerivAt (fun t => f (update x j t)) (D x j) (x j))
    (hc : ContinuousAt D p) :
    HasStrictFDerivAt f (∑ j, (ContinuousLinearMap.proj j :
      (Fin n → ℝ) →L[ℝ] ℝ).smulRight (D p j)) p := by
  rw [hasStrictFDerivAt_iff_isLittleO, isLittleO_iff]
  intro ε hε
  set δ := ε / (n + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (hD.and (Metric.tendsto_nhds.1 hc.tendsto δ hδ0))
  have hball : ∀ᶠ q : (Fin n → ℝ) × (Fin n → ℝ) in 𝓝 (p, p),
      q ∈ Metric.ball p η ×ˢ Metric.ball p η :=
    prod_mem_nhds (Metric.ball_mem_nhds p hη) (Metric.ball_mem_nhds p hη)
  filter_upwards [hball] with ⟨y, x⟩ ⟨hy, hx⟩
  have hy' : ∀ i, y i ∈ Metric.ball (p i) η := fun i =>
    (dist_pi_lt_iff hη).1 hy i
  have hx' : ∀ i, x i ∈ Metric.ball (p i) η := fun i =>
    (dist_pi_lt_iff hη).1 hx i
  set z : ℕ → Fin n → ℝ := fun k i => if (i:ℕ) < k then y i else x i
    with hz
  have hzb : ∀ k i, z k i ∈ Metric.ball (p i) η := by
    intro k i
    simp only [hz]
    split_ifs
    exacts [hy' i, hx' i]
  have hstep : ∀ k : Fin n, ‖f (z (k + 1)) - f (z k) -
      (y k - x k) • D p k‖ ≤ δ * ‖y - x‖ := by
    intro k
    have e1 : z (k + 1) = update (z k) k (y k) := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [hz]
      · have : (i:ℕ) ≠ k := fun h => hik (Fin.ext h)
        simp only [hz, update_of_ne hik]
        by_cases h : (i:ℕ) < k
        · simp [h, Nat.lt_succ_of_lt h]
        · have h' : ¬ (i:ℕ) < k + 1 := by omega
          simp [h, h']
    have e2 : z k = update (z k) k (x k) := by
      ext i
      by_cases hik : i = k
      · subst hik; simp [hz]
      · simp [hik]
    set g : ℝ → F := fun t => f (update (z k) k t) - t • D p k with hg
    have hgd : ∀ t ∈ Metric.ball (p k) η, HasDerivWithinAt g
        (D (update (z k) k t) k - D p k) (Metric.ball (p k) η) t := by
      intro t ht
      have hw : update (z k) k t ∈ Metric.ball p η := by
        refine (dist_pi_lt_iff hη).2 fun i => ?_
        by_cases hik : i = k
        · subst hik; simpa using ht
        · simpa [hik] using hzb k i
      have h1 := (hb _ hw).1 k
      simp only [update_idem, update_self] at h1
      have h2 := h1.sub ((hasDerivAt_id t).smul_const (D p k))
      rw [one_smul] at h2
      exact h2.hasDerivWithinAt
    have hbd : ∀ t ∈ Metric.ball (p k) η,
        ‖D (update (z k) k t) k - D p k‖ ≤ δ := by
      intro t ht
      have hw : update (z k) k t ∈ Metric.ball p η := by
        refine (dist_pi_lt_iff hη).2 fun i => ?_
        by_cases hik : i = k
        · subst hik; simpa using ht
        · simpa [hik] using hzb k i
      have h1 := (hb _ hw).2
      rw [dist_eq_norm] at h1
      exact (norm_le_pi_norm (D (update (z k) k t) - D p) k).trans h1.le
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      hgd hbd (convex_ball (p k) η) (hx' k) (hy' k)
    have e3 : g (y k) - g (x k) =
        f (z (k + 1)) - f (z k) - (y k - x k) • D p k := by
      simp only [hg]
      rw [← e1, ← e2, sub_smul]
      abel
    rw [e3] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hδ0.le)
    exact norm_le_pi_norm (y - x) k
  have hz0 : z 0 = x := by ext i; simp [hz]
  have hzn : z n = y := by ext i; simp [hz]
  have htel : f y - f x = ∑ k : Fin n, (f (z (k + 1)) - f (z k)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (z (k + 1)) - f (z k)) n,
      Finset.sum_range_sub (fun k => f (z k)), hz0, hzn]
  have hsum : f y - f x - (∑ j, (ContinuousLinearMap.proj j :
      (Fin n → ℝ) →L[ℝ] ℝ).smulRight (D p j)) (y - x) =
      ∑ k : Fin n, (f (z (k + 1)) - f (z k) - (y k - x k) • D p k) := by
    rw [Finset.sum_sub_distrib, ← htel]
    simp
  rw [hsum]
  calc ‖∑ k : Fin n, (f (z (k + 1)) - f (z k) - (y k - x k) • D p k)‖
      ≤ ∑ _k : Fin n, δ * ‖y - x‖ := norm_sum_le_of_le _ fun k _ => hstep k
    _ = n * δ * ‖y - x‖ := by simp [mul_assoc]
    _ ≤ ε * ‖y - x‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [hδ, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-- **Continuous partial derivatives suffice.** If near `p` all partial
derivatives `∂fᵢ/∂xⱼ` exist and they are continuous at `p`, then `f` is
differentiable at `p`, with the matrix of these numbers. -/
theorem continuous_partials_suffice {f : (Fin n → ℝ) → Fin m → ℝ}
    {J : (Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ} {p : Fin n → ℝ}
    (hJ : ∀ᶠ x in 𝓝 p, ∀ i j,
      HasDerivAt (fun t => f (update x j t) i) (J x i j) (x j))
    (hc : ∀ i j, ContinuousAt (fun x => J x i j) p) :
    HasJacobian f (J p) p := by
  have h := walk (f := f) (D := fun x j i => J x i j) (p := p)
    (hJ.mono fun x hx j => hasDerivAt_pi.2 fun i => hx i j)
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => hc i j)
  refine h.hasFDerivAt.congr_fderiv ?_
  ext v i
  simp [mulVec, dotProduct, mul_comm]

/-- **The classes `C¹, C², …`.** On an open set `f` is of class `C^(k+1)`, in
the sense of its differential, exactly when its partial derivatives exist and
are of class `C^k`; class `C⁰` means that the function is continuous. -/
theorem class_succ {f : (Fin n → ℝ) → F} {U : Set (Fin n → ℝ)}
    (hU : IsOpen U) (k : ℕ) :
    (ContDiffOn ℝ (k + 1) f U ↔
      (∀ x ∈ U, ∀ j, DifferentiableAt ℝ (fun t => f (update x j t)) (x j)) ∧
      ∀ j, ContDiffOn ℝ k (∂[j] f) U) ∧
    (ContDiffOn ℝ 0 f U ↔ ContinuousOn f U) := by
  refine ⟨?_, contDiffOn_zero⟩
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  constructor
  · rintro ⟨h1, -, h2⟩
    have hd : ∀ x ∈ U, ∀ j, HasDerivAt (fun t => f (update x j t))
        (fderiv ℝ f x (Pi.single j 1)) (x j) := fun x hx j =>
      (partial_is_directional f x j _).1
        ((h1.differentiableAt (hU.mem_nhds hx)).hasFDerivAt.hasLineDerivAt _)
    refine ⟨fun x hx j => (hd x hx j).differentiableAt, fun j => ?_⟩
    refine (h2.clm_apply (contDiffOn_const
      (c := (Pi.single j 1 : Fin n → ℝ)))).congr fun x hx => ?_
    exact (hd x hx j).deriv
  · rintro ⟨h1, h2⟩
    have hs : ∀ x ∈ U, HasFDerivAt f (∑ j, (ContinuousLinearMap.proj j :
        (Fin n → ℝ) →L[ℝ] ℝ).smulRight (∂[j] f x)) x := by
      intro x hx
      refine (walk (D := fun x j => ∂[j] f x) ?_ ?_).hasFDerivAt
      · filter_upwards [hU.mem_nhds hx] with y hy j
        exact (h1 y hy j).hasDerivAt
      · exact continuousAt_pi.2 fun j =>
          (h2 j).continuousOn.continuousAt (hU.mem_nhds hx)
    refine ⟨fun x hx => (hs x hx).differentiableAt.differentiableWithinAt,
      fun h => by simp at h, ?_⟩
    have h3 : ContDiffOn ℝ k (fun x => ∑ j, (ContinuousLinearMap.proj j :
        (Fin n → ℝ) →L[ℝ] ℝ).smulRight (∂[j] f x)) U :=
      ContDiffOn.sum fun j _ => contDiffOn_const.smulRight (h2 j)
    exact h3.congr fun x hx => (hs x hx).fderiv

/-- **The differential of a real function** is the row of its partial
derivatives: `Df(p)v = ∑ ∂f/∂xⱼ vⱼ`, or `df = ∑ ∂f/∂xⱼ dxⱼ`. -/
theorem differential_by_partials {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f p) (v : Fin n → ℝ) :
    fderiv ℝ f p v = ∑ j, ∂[j] f p * v j := by
  have h1 : ∀ j, ∂[j] f p = fderiv ℝ f p (Pi.single j 1) := fun j =>
    ((partial_is_directional f p j _).1
      (hf.hasFDerivAt.hasLineDerivAt _)).deriv
  simp_rw [h1]
  conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have : Pi.single j (v j) = v j • (Pi.single j (1:ℝ) : Fin n → ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul, mul_comm]

end Differential

/-- **The converse is false.** `f(x) = x² sin(1/x)`, with `f(0) = 0`, is
differentiable everywhere, and its derivative is not continuous at `0`. -/
theorem converse_fails {f : ℝ → ℝ}
    (hf : ∀ x, f x = x ^ 2 * Real.sin (1 / x)) :
    Differentiable ℝ f ∧ deriv f 0 = 0 ∧ ¬ ContinuousAt (deriv f) 0 := by
  have h0 : HasDerivAt f 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun h : ℝ => f (0 + h) - f 0 - h • (0:ℝ)) =O[𝓝 0]
        fun h : ℝ => h ^ 2 := by
      refine IsBigO.of_bound 1 (Eventually.of_forall fun h => ?_)
      simp only [hf, zero_add, smul_zero, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, norm_mul,
        one_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one _)
    exact h1.trans_isLittleO (by simpa using isLittleO_pow_id one_lt_two)
  have h1 : ∀ x : ℝ, x ≠ 0 → HasDerivAt f
      (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x := by
    intro x hx
    have h2 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x := by
      simpa using hasDerivAt_inv hx
    have h3 := (hasDerivAt_pow 2 x).mul h2.sin
    have h4 : f = fun x => x ^ 2 * Real.sin (1 / x) := funext hf
    rw [h4]
    refine h3.congr_deriv ?_
    field_simp
    push_cast
    ring
  refine ⟨fun x => ?_, h0.deriv, fun hc => ?_⟩
  · by_cases hx : x = 0
    · subst hx; exact h0.differentiableAt
    · exact (h1 x hx).differentiableAt
  · have hu : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℝ) * (2 * Real.pi)))
        atTop (𝓝 0) := by
      have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (1 / (2 * Real.pi))
      rw [zero_mul] at h2
      refine h2.congr fun k => ?_
      rw [div_mul_div_comm, one_mul]
    have h3 := hc.tendsto.comp hu
    rw [h0.deriv] at h3
    have h4 : ∀ k : ℕ, (deriv f ∘ fun k : ℕ =>
        1 / ((k + 1 : ℝ) * (2 * Real.pi))) k = -1 := by
      intro k
      have hk : (1 / ((k + 1 : ℝ) * (2 * Real.pi))) ≠ 0 := by positivity
      have e : 1 / (1 / ((k + 1 : ℝ) * (2 * Real.pi))) =
          ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; field_simp
      simp only [Function.comp_apply]
      rw [(h1 _ hk).deriv, e, Real.cos_nat_mul_two_pi]
      have : Real.sin (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        have := Real.sin_nat_mul_pi ((k + 1) * 2)
        rw [← this]; congr 1; push_cast; ring
      rw [this]; ring
    have h5 := tendsto_nhds_unique (h3.congr h4) tendsto_const_nhds
    norm_num at h5

/-- The map `z ↦ z²` in real coordinates: `(x, y) ↦ (x² - y², 2xy)`. -/
def sq (q : Fin 2 → ℝ) : Fin 2 → ℝ := ![q 0 ^ 2 - q 1 ^ 2, 2 * q 0 * q 1]

/-- **The square of a complex number.** For `z = x + iy` the numbers of
`sq (x, y)` are the two parts of `z²`; the Jacobian matrix is
`2 (x -y; y x)`, its determinant is `4(x² + y²)`; the remainder in
`sq(p + h) = sq(p) + Jh + sq(h)` has the length `‖h‖²`. -/
theorem square_map (x y : ℝ) :
    (⟨x, y⟩ : ℂ) ^ 2 = ⟨sq ![x, y] 0, sq ![x, y] 1⟩ ∧
    HasJacobian sq ((2:ℝ) • !![x, -y; y, x]) ![x, y] ∧
    ((2:ℝ) • !![x, -y; y, x]).det = 4 * (x ^ 2 + y ^ 2) ∧
    ∀ h, sq (![x, y] + h) =
        sq ![x, y] + ((2:ℝ) • !![x, -y; y, x]) *ᵥ h + sq h ∧
      sq h 0 ^ 2 + sq h 1 ^ 2 = (h 0 ^ 2 + h 1 ^ 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, fun h => ⟨?_, ?_⟩⟩
  · apply Complex.ext <;> simp [sq, pow_two] ; ring
  · refine jacobian_of_partials ?_ ?_
    · refine differentiableAt_pi.2 fun i => ?_
      fin_cases i <;> simp [sq] <;> fun_prop
    · intro i j
      have h1 := hasDerivAt_pow 2 x
      have h2 := hasDerivAt_pow 2 y
      fin_cases i <;> fin_cases j <;> simp [sq]
      · simpa using h1.sub_const (y ^ 2)
      · simpa using h2.const_sub (x ^ 2)
      · simpa [mul_comm, mul_assoc, mul_left_comm] using
          (hasDerivAt_id x).const_mul (2 * y)
      · simpa using (hasDerivAt_id y).const_mul (2 * x)
  · simp [det_fin_two]; ring
  · ext i
    fin_cases i <;> simp [sq, dotProduct, Fin.sum_univ_two] <;> ring
  · simp [sq]; ring

/-- At the point with the polar coordinates `r`, `φ` this matrix is the
rotation by `φ` together with the scaling by `2r`; it stretches every length
by `2r` and every area by `4r²`. -/
theorem square_map_polar (r φ : ℝ) :
    ((2:ℝ) • !![r * Real.cos φ, -(r * Real.sin φ);
      r * Real.sin φ, r * Real.cos φ]) =
      (2 * r) • !![Real.cos φ, -Real.sin φ; Real.sin φ, Real.cos φ] ∧
    ((2 * r) • !![Real.cos φ, -Real.sin φ;
      Real.sin φ, Real.cos φ]).det = 4 * r ^ 2 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  · simp [det_fin_two]
    linear_combination 4 * r ^ 2 * Real.cos_sq_add_sin_sq φ

/-! ## The determinant is the local factor of volume -/

section Volume

open MeasureTheory

variable {n : ℕ}

private lemma det_of_matrix (J : Matrix (Fin n) (Fin n) ℝ) :
    (LinearMap.toContinuousLinearMap J.mulVecLin).det = J.det := by
  simp [LinearMap.det_toContinuousLinearMap]

/-- **The determinant is the local factor of volume.** Let `f` be of class
`C¹` near `p` with the Jacobian matrix `J` at `p`. For every `ε > 0` the point
`p` has a neighbourhood `V` such that every set `S ⊆ V`, of any shape, has an
image whose volume lies between `(|det J| - ε) vol S` and
`(|det J| + ε) vol S`. -/
theorem local_volume_factor {f : (Fin n → ℝ) → Fin n → ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 1 f p) (hJ : HasJacobian f J p) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ V ∈ 𝓝 p, ∀ S ⊆ V,
      ENNReal.ofReal (|J.det| - ε) * volume S ≤ volume (f '' S) ∧
      volume (f '' S) ≤ ENNReal.ofReal (|J.det| + ε) * volume S := by
  set A := LinearMap.toContinuousLinearMap J.mulVecLin with hA
  have hdet : A.det = J.det := det_of_matrix J
  have hs : HasStrictFDerivAt f A p := hf.hasStrictFDerivAt hJ one_ne_zero
  have h1 : ENNReal.ofReal |A.det| < ((|J.det| + ε).toNNReal : ENNReal) := by
    rw [hdet]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hup := addHaar_image_le_mul_of_det_lt volume A h1
  have hlow : ∀ᶠ δ in 𝓝[>] (0 : NNReal), ∀ (S : Set (Fin n → ℝ))
      (g : (Fin n → ℝ) → Fin n → ℝ), ApproximatesLinearOn g A S δ →
      ENNReal.ofReal (|J.det| - ε) * volume S ≤ volume (g '' S) := by
    by_cases h : |J.det| - ε ≤ 0
    · refine Eventually.of_forall fun δ S g _ => ?_
      simp [ENNReal.ofReal_of_nonpos h]
    · push Not at h
      have h2 : ((|J.det| - ε).toNNReal : ENNReal) <
          ENNReal.ofReal |A.det| := by
        rw [hdet]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      exact mul_le_addHaar_image_of_lt_det volume A h2
  obtain ⟨δ, ⟨hδ1, hδ2⟩, hδ0⟩ :=
    ((hup.and hlow).and self_mem_nhdsWithin).exists
  obtain ⟨V, hV, hfV⟩ := hs.approximates_deriv_on_nhds (Or.inr hδ0)
  exact ⟨V, hV, fun S hS =>
    ⟨hδ2 S f (hfV.mono_set hS), hδ1 S f (hfV.mono_set hS)⟩⟩

private lemma box_eq (a b c d : ℝ) : Set.Icc ![a, c] ![b, d] =
    (MeasurableEquiv.finTwoArrow : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ) ⁻¹'
      (Set.Icc a b ×ˢ Set.Icc c d) := by
  ext q
  simp [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]

/-- The area of the image of a rectangle, as an iterated integral of the
determinant. -/
private lemma image_area {f : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ} {g : ℝ → ℝ → ℝ}
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ∀ q, HasJacobian f (J q) q)
    (hi : Set.InjOn f (Set.Icc ![a, c] ![b, d]))
    (hg : ∀ q ∈ Set.Icc ![a, c] ![b, d], |(J q).det| = g (q 0) (q 1))
    (hc : Continuous fun q : ℝ × ℝ => g q.1 q.2) :
    volume.real (f '' Set.Icc ![a, c] ![b, d]) =
      ∫ x in a..b, ∫ y in c..d, g x y := by
  have hm : MeasurableSet (Set.Icc ![a, c] ![b, d]) := measurableSet_Icc
  have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun q _ => (hf q).hasFDerivWithinAt) hi (fun _ => (1:ℝ))
  simp only [det_of_matrix, smul_eq_mul, mul_one] at h1
  rw [setIntegral_const, smul_eq_mul, mul_one] at h1
  rw [h1, setIntegral_congr_fun hm hg, box_eq]
  refine ((volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun q : ℝ × ℝ => g q.1 q.2)
    (Set.Icc a b ×ˢ Set.Icc c d)).trans ?_
  rw [Measure.volume_eq_prod, setIntegral_prod _
    (hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd]

/-- **A small square under `z ↦ z²`.** The square with the side `s` and the
corner `(1, 1/2)`. The determinant at the corner is `5`; the image has exactly
the area `(5 + 6s + 8s²/3) s²`. The edge `s e₁` goes to `s (2, 1) + (s², 0)`,
where `s (2, 1)` is its image under the differential. -/
theorem square_example {s : ℝ} (hs : 0 ≤ s) :
    (2:ℝ) • !![(1:ℝ), -(1/2); 1/2, 1] = !![2, -1; 1, 2] ∧
    (!![2, -1; 1, 2] : Matrix (Fin 2) (Fin 2) ℝ).det = 5 ∧
    sq ![1 + s, 1/2] = sq ![1, 1/2] + s • ![2, 1] + ![s ^ 2, 0] ∧
    volume.real (sq '' Set.Icc ![1, 1/2] ![1 + s, 1/2 + s]) =
      (5 + 6 * s + 8 * s ^ 2 / 3) * s ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · norm_num [det_fin_two]
  · ext i; fin_cases i <;> simp [sq] <;> ring
  · rw [image_area (J := fun q => (2:ℝ) • !![q 0, -(q 1); q 1, q 0])
      (g := fun x y => 4 * (x ^ 2 + y ^ 2)) (by linarith) (by linarith)
      ?_ ?_ ?_ (by fun_prop)]
    · simp only [intervalIntegral.integral_const_mul]
      have h1 : ∀ x : ℝ, ∫ y in (1/2:ℝ)..(1/2 + s), (x ^ 2 + y ^ 2) =
          s * x ^ 2 + ((1/2 + s) ^ 3 - (1/2) ^ 3) / 3 := by
        intro x
        rw [intervalIntegral.integral_add (by simp)
          (by exact (continuous_pow 2).intervalIntegrable _ _)]
        simp [integral_pow]
        norm_num
      simp_rw [h1]
      rw [intervalIntegral.integral_add
        (by exact (by fun_prop : Continuous fun x : ℝ =>
          s * x ^ 2).intervalIntegrable _ _) (by simp),
        intervalIntegral.integral_const_mul, integral_pow]
      simp
      ring
    · intro q
      have h := (square_map (q 0) (q 1)).2.1
      have e : ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
      rwa [e] at h
    · intro q hq q' hq' h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [sq, cons_val_zero, cons_val_one] at h0 h1
      have a0 : 1 ≤ q 0 := hq.1 0
      have a1 : 1/2 ≤ q 1 := hq.1 1
      have b0 : 1 ≤ q' 0 := hq'.1 0
      have b1 : 1/2 ≤ q' 1 := hq'.1 1
      have h2 : (q 0 ^ 2 + q 1 ^ 2) ^ 2 = (q' 0 ^ 2 + q' 1 ^ 2) ^ 2 := by
        linear_combination (q 0 ^ 2 - q 1 ^ 2 + q' 0 ^ 2 - q' 1 ^ 2) * h0 +
          (2 * q 0 * q 1 + 2 * q' 0 * q' 1) * h1
      have h3 : q 0 ^ 2 + q 1 ^ 2 = q' 0 ^ 2 + q' 1 ^ 2 :=
        (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 h2
      have h4 : q 0 = q' 0 :=
        (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1
          (by linarith)
      have h5 : q 1 = q' 1 :=
        (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1
          (by linarith)
      ext i
      fin_cases i
      exacts [h4, h5]
    · intro q _
      have h := (square_map (q 0) (q 1)).2.2.1
      simp only [h]
      rw [abs_of_nonneg (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)])]

/-- The numbers: `5.6267` for `s = 0.1`, `5.0603` for `s = 0.01`. In the
centre of the square the determinant `4(x² + y²)` is `5 + 6s + 2s²`. -/
theorem square_example_numbers :
    |(5 + 6 * 0.1 + 8 * 0.1 ^ 2 / 3 : ℝ) - 5.6267| < 0.00005 ∧
    |(5 + 6 * 0.01 + 8 * 0.01 ^ 2 / 3 : ℝ) - 5.0603| < 0.00005 ∧
    ∀ s : ℝ, 4 * ((1 + s / 2) ^ 2 + (1 / 2 + s / 2) ^ 2) =
      5 + 6 * s + 2 * s ^ 2 := by
  refine ⟨?_, ?_, fun s => by ring⟩ <;> norm_num [abs_lt]

/-- Polar coordinates, as a map: `(r, φ) ↦ (r cos φ, r sin φ)`. -/
noncomputable def polar (q : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![q 0 * Real.cos (q 1), q 0 * Real.sin (q 1)]

/-- **The differential of polar coordinates.** Its columns are orthogonal and
have the lengths `1` and `r`, so `JᵀJ = diag(1, r²)`, and `det J = r`. -/
theorem polar_differential (r φ : ℝ) :
    HasJacobian polar !![Real.cos φ, -(r * Real.sin φ);
      Real.sin φ, r * Real.cos φ] ![r, φ] ∧
    !![Real.cos φ, -(r * Real.sin φ); Real.sin φ, r * Real.cos φ].det = r ∧
    !![Real.cos φ, -(r * Real.sin φ); Real.sin φ, r * Real.cos φ]ᵀ *
      !![Real.cos φ, -(r * Real.sin φ); Real.sin φ, r * Real.cos φ] =
      !![1, 0; 0, r ^ 2] := by
  have h := Real.cos_sq_add_sin_sq φ
  refine ⟨?_, ?_, ?_⟩
  · refine jacobian_of_partials ?_ ?_
    · refine differentiableAt_pi.2 fun i => ?_
      fin_cases i <;> simp [polar] <;> fun_prop
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [polar]
      · simpa using (hasDerivAt_id r).mul_const (Real.cos φ)
      · simpa using (Real.hasDerivAt_cos φ).const_mul r
      · simpa using (hasDerivAt_id r).mul_const (Real.sin φ)
      · exact (Real.hasDerivAt_sin φ).const_mul r
  · simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one]
    linear_combination r * h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · ring
    · linear_combination r ^ 2 * h

/-- **A piece of a ring** between the radii `r₁`, `r₂` and the angles `α`,
`β` has the area `(r₂² - r₁²)/2 · (β - α)`, which is the middle radius times
`(r₂ - r₁)(β - α)`; from `2` to `2.1` and for the angle `0.1` it is
`0.0205`. -/
theorem polar_example {r₁ r₂ α β : ℝ} (h1 : 0 < r₁) (h2 : r₁ ≤ r₂)
    (h3 : α ≤ β) (h4 : β < α + 2 * Real.pi) :
    volume.real (polar '' Set.Icc ![r₁, α] ![r₂, β]) =
      (r₂ ^ 2 - r₁ ^ 2) / 2 * (β - α) ∧
    (r₂ ^ 2 - r₁ ^ 2) / 2 * (β - α) =
      (r₁ + r₂) / 2 * ((r₂ - r₁) * (β - α)) ∧
    ((2.1 ^ 2 - 2 ^ 2) / 2 * (0.1 - 0) : ℝ) = 0.0205 := by
  refine ⟨?_, by ring, by norm_num⟩
  rw [image_area (J := fun q => !![Real.cos (q 1), -(q 0 * Real.sin (q 1));
    Real.sin (q 1), q 0 * Real.cos (q 1)])
    (g := fun x _ => x) h2 h3 ?_ ?_ ?_ (by fun_prop)]
  · simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  · intro q
    have h := (polar_differential (q 0) (q 1)).1
    have e : ![q 0, q 1] = q := by ext i; fin_cases i <;> rfl
    rwa [e] at h
  · intro q hq q' hq' h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    simp only [polar, cons_val_zero, cons_val_one] at e0 e1
    have a0 : r₁ ≤ q 0 := hq.1 0
    have a1 : α ≤ q 1 := hq.1 1
    have a2 : q 1 ≤ β := hq.2 1
    have b0 : r₁ ≤ q' 0 := hq'.1 0
    have b1 : α ≤ q' 1 := hq'.1 1
    have b2 : q' 1 ≤ β := hq'.2 1
    have c1 := Real.cos_sq_add_sin_sq (q 1)
    have c2 := Real.cos_sq_add_sin_sq (q' 1)
    have h5 : q 0 ^ 2 = q' 0 ^ 2 := by
      linear_combination
        (q 0 * Real.cos (q 1) + q' 0 * Real.cos (q' 1)) * e0 +
        (q 0 * Real.sin (q 1) + q' 0 * Real.sin (q' 1)) * e1 -
        q 0 ^ 2 * c1 + q' 0 ^ 2 * c2
    have h6 : q 0 = q' 0 :=
      (pow_left_inj₀ (by linarith) (by linarith) two_ne_zero).1 h5
    have hq0 : q' 0 ≠ 0 := by linarith
    rw [h6] at e0 e1
    have h7 : Real.cos (q 1) = Real.cos (q' 1) := mul_left_cancel₀ hq0 e0
    have h8 : Real.sin (q 1) = Real.sin (q' 1) := mul_left_cancel₀ hq0 e1
    have h9 : Real.cos (q 1 - q' 1) = 1 := by
      rw [Real.cos_sub, h7, h8]
      linear_combination c2
    have h10 : q 1 - q' 1 = 0 :=
      (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1 h9
    ext i
    fin_cases i
    exacts [h6, by simpa using sub_eq_zero.1 h10]
  · intro q hq
    have a0 : r₁ ≤ q 0 := hq.1 0
    have h := (polar_differential (q 0) (q 1)).2.1
    simp only [h]
    exact abs_of_nonneg (by linarith)

end Volume

/-! ## The chain rule -/

section Chain

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {k m n : ℕ}

/-- **The chain rule.** The differential of the composition is the
composition of the differentials. -/
theorem chain_rule {f : E → F} {g : F → G} {A : E →L[ℝ] F} {B : F →L[ℝ] G}
    {p : E} (hg : HasFDerivAt g B (f p)) (hf : HasFDerivAt f A p) :
    HasFDerivAt (g ∘ f) (B.comp A) p :=
  hg.comp p hf

/-- **The chain rule for matrices**: the Jacobian matrices are multiplied,
`∂(g ∘ f)ᵢ/∂xⱼ = ∑ ∂gᵢ/∂yₗ ∂fₗ/∂xⱼ`. -/
theorem chain_rule_matrix {f : (Fin n → ℝ) → Fin m → ℝ}
    {g : (Fin m → ℝ) → Fin k → ℝ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin k) (Fin m) ℝ} {p : Fin n → ℝ}
    (hg : HasJacobian g B (f p)) (hf : HasJacobian f A p) :
    HasJacobian (g ∘ f) (B * A) p ∧
    ∀ i j, (B * A) i j = ∑ l, B i l * A l j := by
  refine ⟨?_, fun i j => Matrix.mul_apply⟩
  refine (HasFDerivAt.comp p hg hf).congr_fderiv ?_
  ext v i
  simp [mulVec_mulVec]

/-- **Determinants multiply, and the differential of the inverse map is the
inverse matrix.** If `g(f(x)) = x` near `p`, then `BA = I`; so `A` is
invertible, `B = A⁻¹`, and the two factors of volume are reciprocal. -/
theorem inverse_differential {f g : (Fin n → ℝ) → Fin n → ℝ}
    {A B : Matrix (Fin n) (Fin n) ℝ} {p : Fin n → ℝ}
    (hg : HasJacobian g B (f p)) (hf : HasJacobian f A p) :
    (B * A).det = B.det * A.det ∧
    ((∀ᶠ x in 𝓝 p, g (f x) = x) →
      B * A = 1 ∧ B = A⁻¹ ∧ B.det * A.det = 1) := by
  refine ⟨det_mul B A, fun h => ?_⟩
  have h1 := (chain_rule_matrix hg hf).1
  have h2 : HasJacobian (g ∘ f) 1 p := by
    have h3 : HasFDerivAt (g ∘ f) (ContinuousLinearMap.id ℝ _) p :=
      (hasFDerivAt_id p).congr_of_eventuallyEq h
    refine h3.congr_fderiv ?_
    ext v i
    simp
  have h4 : B * A = 1 := by
    have h5 := HasFDerivAt.unique h1 h2
    have h6 := LinearMap.toContinuousLinearMap.injective h5
    exact Matrix.mulVecLin_injective h6
  exact ⟨h4, (inv_eq_left_inv h4).symm, by rw [← det_mul, h4, det_one]⟩

/-- **The map `z ↦ z²` in polar coordinates** is `(r, φ) ↦ (r², 2φ)`. The two
ways from `(r, φ)` to `z²` have the same matrix, and the determinants agree:
`4r² · r = r² · 4r`. -/
theorem square_in_polar (r φ : ℝ) :
    sq (polar ![r, φ]) = polar ![r ^ 2, 2 * φ] ∧
    HasJacobian (fun q => ![q 0 ^ 2, 2 * q 1]) !![2 * r, 0; 0, 2] ![r, φ] ∧
    ((2:ℝ) • !![r * Real.cos φ, -(r * Real.sin φ);
        r * Real.sin φ, r * Real.cos φ]) *
      !![Real.cos φ, -(r * Real.sin φ); Real.sin φ, r * Real.cos φ] =
    !![Real.cos (2 * φ), -(r ^ 2 * Real.sin (2 * φ));
        Real.sin (2 * φ), r ^ 2 * Real.cos (2 * φ)] * !![2 * r, 0; 0, 2] ∧
    4 * r ^ 2 * r = r ^ 2 * (!![2 * r, 0; 0, 2] : Matrix _ _ ℝ).det := by
  have h := Real.cos_sq_add_sin_sq φ
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [sq, polar, Real.cos_two_mul', Real.sin_two_mul] <;>
      ring
  · refine jacobian_of_partials ?_ ?_
    · refine differentiableAt_pi.2 fun i => ?_
      fin_cases i <;> simp <;> fun_prop
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
      · simpa using hasDerivAt_pow 2 r
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · simpa using (hasDerivAt_id φ).const_mul (2:ℝ)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul',
        Real.sin_two_mul] <;> ring
  · simp [det_fin_two]; ring

/-- **Along a curve.** If `γ` has at the time `t` the velocity `w`, then
`f(γ(t))` changes with the speed `Df(γ(t)) w`. -/
theorem along_curve {f : E → F} {A : E →L[ℝ] F} {γ : ℝ → E} {w : E} {t : ℝ}
    (hf : HasFDerivAt f A (γ t)) (hγ : HasDerivAt γ w t) :
    HasDerivAt (fun s => f (γ s)) (A w) t :=
  hf.comp_hasDerivAt t hγ

/-- The same in coordinates: `d/dt f(γ(t)) = ∑ ∂f/∂xⱼ γⱼ'(t)`. -/
theorem along_curve_coordinates {f : (Fin n → ℝ) → ℝ} {γ : ℝ → Fin n → ℝ}
    {w : Fin n → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f (γ t))
    (hγ : HasDerivAt γ w t) :
    HasDerivAt (fun s => f (γ s)) (∑ j, ∂[j] f (γ t) * w j) t := by
  rw [← differential_by_partials hf]
  exact along_curve hf.hasFDerivAt hγ

/-- **Euler's theorem on homogeneous functions.** If `f(tx) = tᵏ f(x)` for all
`t > 0`, then the derivative of `f` at `x` along the vector `x` itself is
`k f(x)`. The exponent `k` is any real number. -/
theorem euler_homogeneous {f : E → ℝ} {A : E →L[ℝ] ℝ} {x : E} {k : ℝ}
    (hf : HasFDerivAt f A x)
    (hk : ∀ t : ℝ, 0 < t → f (t • x) = t ^ k * f x) : A x = k * f x := by
  have h1 : HasDerivAt (fun t : ℝ => f (t • x)) (A x) 1 := by
    have h2 : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1:ℝ)).smul_const x
    exact along_curve (by simpa using hf) h2
  have h3 : HasDerivAt (fun t : ℝ => t ^ k * f x) (k * f x) 1 := by
    have h4 := Real.hasDerivAt_rpow_const (x := 1) (p := k)
      (Or.inl one_ne_zero)
    simpa using h4.mul_const (f x)
  refine h1.unique (h3.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with t ht
  exact hk t ht

/-- **New coordinates.** If `x = ψ(y)` and `J` is the Jacobian matrix of `ψ`,
then `∂/∂yⱼ = ∑ᵢ ∂xᵢ/∂yⱼ ∂/∂xᵢ`: the coefficients stand in the column `j`. -/
theorem new_coordinates {f : (Fin m → ℝ) → ℝ} {ψ : (Fin n → ℝ) → Fin m → ℝ}
    {J : Matrix (Fin m) (Fin n) ℝ} {q : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f (ψ q)) (hψ : HasJacobian ψ J q) (j : Fin n) :
    ∂[j] (f ∘ ψ) q = ∑ i, J i j * ∂[i] f (ψ q) := by
  have h1 : HasFDerivAt (f ∘ ψ) _ q := HasFDerivAt.comp q hf.hasFDerivAt hψ
  have h2 := ((partial_is_directional (f ∘ ψ) q j _).1
    (h1.hasLineDerivAt _)).deriv
  refine Eq.trans h2 ?_
  rw [ContinuousLinearMap.comp_apply, jacobian_apply,
    differential_by_partials hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_single_one, mul_comm]
  rfl

/-- **The derivatives `∂/∂r` and `∂/∂φ`** through `∂/∂x` and `∂/∂y`, and back
for `r ≠ 0`. -/
theorem polar_fields {f : (Fin 2 → ℝ) → ℝ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ f (polar ![r, φ])) :
    ∂[0] (f ∘ polar) ![r, φ] = Real.cos φ * ∂[0] f (polar ![r, φ]) +
      Real.sin φ * ∂[1] f (polar ![r, φ]) ∧
    ∂[1] (f ∘ polar) ![r, φ] = -(r * Real.sin φ) * ∂[0] f (polar ![r, φ]) +
      r * Real.cos φ * ∂[1] f (polar ![r, φ]) ∧
    (r ≠ 0 →
      ∂[0] f (polar ![r, φ]) = Real.cos φ * ∂[0] (f ∘ polar) ![r, φ] -
        Real.sin φ / r * ∂[1] (f ∘ polar) ![r, φ] ∧
      ∂[1] f (polar ![r, φ]) = Real.sin φ * ∂[0] (f ∘ polar) ![r, φ] +
        Real.cos φ / r * ∂[1] (f ∘ polar) ![r, φ]) := by
  have h0 := new_coordinates hf (polar_differential r φ).1 0
  have h1 := new_coordinates hf (polar_differential r φ).1 1
  simp only [Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one] at h0 h1
  have h := Real.cos_sq_add_sin_sq φ
  refine ⟨h0, h1, fun hr => ?_⟩
  rw [h0, h1]
  constructor
  · field_simp
    linear_combination -(∂[0] f (polar ![r, φ])) * h
  · field_simp
    linear_combination -(∂[1] f (polar ![r, φ])) * h

/-- **The entries of inverse matrices are not reciprocal.** At the point with
the polar coordinates `r > 0`, `φ` both `∂x/∂r`, with `φ` held fixed, and
`∂r/∂x`, with `y` held fixed, are `cos φ`. -/
theorem not_reciprocal {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    HasDerivAt (fun s => s * Real.cos φ) (Real.cos φ) r ∧
    HasDerivAt (fun x => √(x ^ 2 + (r * Real.sin φ) ^ 2)) (Real.cos φ)
      (r * Real.cos φ) ∧
    !![Real.cos φ, Real.sin φ; -Real.sin φ / r, Real.cos φ / r] *
      !![Real.cos φ, -(r * Real.sin φ); Real.sin φ, r * Real.cos φ] = 1 := by
  have h := Real.cos_sq_add_sin_sq φ
  have h1 : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * h
  refine ⟨by simpa using (hasDerivAt_id r).mul_const (Real.cos φ), ?_, ?_⟩
  · have h2 := ((hasDerivAt_pow 2 (r * Real.cos φ)).add_const
      ((r * Real.sin φ) ^ 2)).sqrt (by rw [h1]; positivity)
    refine h2.congr_deriv ?_
    rw [h1, Real.sqrt_sq hr.le]
    field_simp
    push_cast
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination h
    · ring
    · field_simp; ring
    · field_simp; linear_combination h

end Chain

/-! ## The gradient -/

section Gradient

open scoped RealInnerProductSpace Gradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {n : ℕ}

/-- **The gradient** is the vector made from the differential by the scalar
product: `⟨∇f(p), v⟩ = Df(p)v` for every `v`, and no other vector does it. -/
theorem gradient_definition (f : H → ℝ) (p g : H) :
    (∀ v, ⟪g, v⟫ = fderiv ℝ f p v) ↔ g = ∇ f p :=
  IntroMatrices.gradient_from_differential f p g

/-- In the coordinates of an orthonormal basis the components of the gradient
are the partial derivatives. -/
theorem gradient_components {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f p)
    (j : Fin n) :
    ∇ f p j = ∂[j] (fun x => f (WithLp.toLp 2 x)) (WithLp.ofLp p) := by
  have h1 := (gradient_definition f p (∇ f p)).2 rfl
    (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_right] at h1
  have h2 : HasLineDerivAt ℝ (fun x : Fin n → ℝ => f (WithLp.toLp 2 x))
      (fderiv ℝ f p (EuclideanSpace.single j 1)) (WithLp.ofLp p)
      (Pi.single j 1) :=
    hf.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single j 1)
  have h3 := ((partial_is_directional _ _ _ _).1 h2).deriv
  refine Eq.trans ?_ h3.symm
  rw [← h1]
  simp

/-- **The direction of the fastest growth.** For a unit vector `u` the
derivative of `f` along `u` is `‖∇f‖ cos α`, where `α` is the angle between
`u` and the gradient; so it is at most `‖∇f‖`, and it is equal to `‖∇f‖` for
one unit vector only, the direction of the gradient. -/
theorem gradient_steepest {f : H → ℝ} {p : H} (hf : DifferentiableAt ℝ f p)
    {u : H} (hu : ‖u‖ = 1) :
    HasLineDerivAt ℝ f
      (‖∇ f p‖ * Real.cos (InnerProductGeometry.angle (∇ f p) u)) p u ∧
    ‖∇ f p‖ * Real.cos (InnerProductGeometry.angle (∇ f p) u) ≤ ‖∇ f p‖ ∧
    (∇ f p ≠ 0 →
      (‖∇ f p‖ * Real.cos (InnerProductGeometry.angle (∇ f p) u) = ‖∇ f p‖ ↔
        u = ‖∇ f p‖⁻¹ • ∇ f p)) := by
  have h1 : ‖∇ f p‖ * Real.cos (InnerProductGeometry.angle (∇ f p) u) =
      ⟪∇ f p, u⟫ := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (∇ f p) u
    rw [hu, mul_one] at h
    rw [← h, mul_comm]
  refine ⟨?_, ?_, fun h0 => ?_⟩
  · rw [h1, (gradient_definition f p (∇ f p)).2 rfl u]
    exact hf.hasFDerivAt.hasLineDerivAt u
  · exact mul_le_of_le_one_right (norm_nonneg _) (Real.cos_le_one _)
  · have hn : ‖∇ f p‖ ≠ 0 := norm_ne_zero_iff.2 h0
    rw [h1]
    constructor
    · intro h
      have h2 : ⟪∇ f p, u⟫ = ‖∇ f p‖ * ‖u‖ := by rw [h, hu, mul_one]
      have h3 := (inner_eq_norm_mul_iff_real).1 h2
      rw [hu, one_smul] at h3
      calc u = ‖∇ f p‖⁻¹ • (‖∇ f p‖ • u) := by
            rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
        _ = ‖∇ f p‖⁻¹ • ∇ f p := by rw [← h3]
    · intro h
      rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp

/-- **The gradient is perpendicular to the level sets.** If a curve stays in
the set `f = c`, its velocity is orthogonal to the gradient. -/
theorem gradient_perpendicular {f : H → ℝ} {γ : ℝ → H} {w : H} {t c : ℝ}
    (hf : DifferentiableAt ℝ f (γ t)) (hγ : HasDerivAt γ w t)
    (hc : ∀ᶠ s in 𝓝 t, f (γ s) = c) : ⟪∇ f (γ t), w⟫ = 0 := by
  rw [(gradient_definition f (γ t) _).2 rfl w]
  have h1 := along_curve hf.hasFDerivAt hγ
  exact h1.unique ((hasDerivAt_const t c).congr_of_eventuallyEq hc)

/-- **A tangent of an ellipse.** For `f = x² + 4y²` the gradient at `(2, 1)`
is `(4, 8)`; the line through this point orthogonal to it is `x + 2y = 4`, and
it has no other point in common with the level line `f = 8`. -/
theorem tangent_example :
    ∂[0] (fun q : Fin 2 → ℝ => q 0 ^ 2 + 4 * q 1 ^ 2) ![2, 1] = 4 ∧
    ∂[1] (fun q : Fin 2 → ℝ => q 0 ^ 2 + 4 * q 1 ^ 2) ![2, 1] = 8 ∧
    ∀ x y : ℝ, (4 * (x - 2) + 8 * (y - 1) = 0 ↔ x + 2 * y = 4) ∧
      (x + 2 * y = 4 ∧ x ^ 2 + 4 * y ^ 2 = 8 ↔ x = 2 ∧ y = 1) := by
  refine ⟨?_, ?_, fun x y => ⟨?_, ?_⟩⟩
  · have h : HasDerivAt (fun t : ℝ => t ^ 2 + 4 * (1:ℝ) ^ 2) (2 * 2) 2 := by
      simpa using (hasDerivAt_pow 2 (2:ℝ)).add_const (4 * (1:ℝ) ^ 2)
    refine Eq.trans ?_ (h.deriv.trans (by norm_num))
    simp [partialD]
  · have h : HasDerivAt (fun t : ℝ => (2:ℝ) ^ 2 + 4 * t ^ 2)
        (4 * (2 * 1)) 1 := by
      simpa using ((hasDerivAt_pow 2 (1:ℝ)).const_mul 4).const_add ((2:ℝ) ^ 2)
    refine Eq.trans ?_ (h.deriv.trans (by norm_num))
    simp [partialD]
  · constructor <;> intro h <;> linarith
  · constructor
    · rintro ⟨h1, h2⟩
      have hx : x = 4 - 2 * y := by linarith
      subst hx
      have h3 : (y - 1) ^ 2 = 0 := by nlinarith
      have h4 : y = 1 := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 h3
        linarith
      subst h4
      norm_num
    · rintro ⟨rfl, rfl⟩; norm_num

/-- **The gradient in new coordinates needs the scalar product.** Let
`x = ψ(y)` with an invertible Jacobian matrix `J`, and let `G = JᵀJ` be the
matrix of the scalar products of its columns. The gradient of `f` has in the
basis of the columns of `J` the components `G⁻¹b`, where `b` is the column of
the partial derivatives `∂f/∂yⱼ`. -/
theorem gradient_new_coordinates {f : (Fin n → ℝ) → ℝ}
    {ψ : (Fin n → ℝ) → Fin n → ℝ} {J : Matrix (Fin n) (Fin n) ℝ}
    {q : Fin n → ℝ} (hf : DifferentiableAt ℝ f (ψ q))
    (hψ : HasJacobian ψ J q) (hJ : J.det ≠ 0) :
    (fun i => ∂[i] f (ψ q)) =
      ∑ i, ((Jᵀ * J)⁻¹ *ᵥ fun j => ∂[j] (f ∘ ψ) q) i • J.col i := by
  have h1 : (fun j => ∂[j] (f ∘ ψ) q) = Jᵀ *ᵥ fun i => ∂[i] f (ψ q) := by
    ext j
    rw [new_coordinates hf hψ j]
    simp [mulVec, dotProduct]
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  have hut : IsUnit Jᵀ.det := by rwa [det_transpose]
  have h2 : (Jᵀ * J)⁻¹ *ᵥ (Jᵀ *ᵥ fun i => ∂[i] f (ψ q)) =
      J⁻¹ *ᵥ fun i => ∂[i] f (ψ q) := by
    rw [mulVec_mulVec, Matrix.mul_inv_rev, Matrix.mul_assoc,
      nonsing_inv_mul _ hut, Matrix.mul_one]
  have h3 : ∀ w : Fin n → ℝ, ∑ i, w i • J.col i = J *ᵥ w := by
    intro w
    ext i
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [h1, h2, h3, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]

/-- **The gradient in polar coordinates**: `∇f = ∂f/∂r e_r + (1/r) ∂f/∂φ e_φ`
with the unit vectors `e_r = (cos φ, sin φ)`, `e_φ = (-sin φ, cos φ)`. -/
theorem gradient_polar {f : (Fin 2 → ℝ) → ℝ} {r φ : ℝ}
    (hf : DifferentiableAt ℝ f (polar ![r, φ])) (hr : r ≠ 0) :
    ![∂[0] f (polar ![r, φ]), ∂[1] f (polar ![r, φ])] =
      ∂[0] (f ∘ polar) ![r, φ] • ![Real.cos φ, Real.sin φ] +
      (1 / r * ∂[1] (f ∘ polar) ![r, φ]) • ![-Real.sin φ, Real.cos φ] := by
  obtain ⟨h1, h2⟩ := (polar_fields hf).2.2 hr
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, cons_val_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [h1]; ring
  · simp only [Fin.mk_one, cons_val_one, cons_val_fin_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [h2]; ring

end Gradient

/-! ## Second derivatives -/

section Second

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- For a function of class `C²` the second partial derivatives are the values
of the second differential on the vectors of the basis. -/
private lemma second_partial {f : (Fin n → ℝ) → F} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (i j : Fin n) :
    ∂[i] (∂[j] f) p =
      fderiv ℝ (fderiv ℝ f) p (Pi.single i 1) (Pi.single j 1) := by
  have h1 : ∀ᶠ x in 𝓝 p, ∂[j] f x = fderiv ℝ f x (Pi.single j 1) := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact ((partial_is_directional f x j _).1
      ((hx.differentiableAt two_ne_zero).hasFDerivAt.hasLineDerivAt _)).deriv
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  have h3 := h2.clm_apply (hasFDerivAt_const (Pi.single j (1:ℝ)) p)
  have h4 := (h3.congr_of_eventuallyEq h1).hasLineDerivAt (Pi.single i 1)
  have h5 := ((partial_is_directional _ p i _).1 h4).deriv
  refine Eq.trans h5 ?_
  simp

/-- **The order does not matter.** For a function of class `C²` near `p` the
mixed partial derivatives agree: `∂²f/∂xᵢ∂xⱼ = ∂²f/∂xⱼ∂xᵢ` at `p`. -/
theorem mixed_partials_commute {f : (Fin n → ℝ) → F} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (i j : Fin n) :
    ∂[i] (∂[j] f) p = ∂[j] (∂[i] f) p := by
  rw [second_partial hf, second_partial hf]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- **One difference counted in two orders.** The second difference of `f`
over a small square is `s²` times a value of the mixed derivative inside the
square; `f₁` is `∂f/∂x` and `f₂₁` is `∂/∂y ∂f/∂x`. By symmetry it is also
`s²` times a value of the other mixed derivative. -/
theorem square_difference {f f₁ f₂₁ : ℝ → ℝ → ℝ} {a b s : ℝ} (hs : 0 < s)
    (h1 : ∀ x y, HasDerivAt (fun x => f x y) (f₁ x y) x)
    (h2 : ∀ x y, HasDerivAt (fun y => f₁ x y) (f₂₁ x y) y) :
    ∃ x ∈ Set.Ioo a (a + s), ∃ y ∈ Set.Ioo b (b + s),
      f (a + s) (b + s) - f (a + s) b - f a (b + s) + f a b =
        s ^ 2 * f₂₁ x y := by
  have hg : ∀ x, HasDerivAt (fun x => f x (b + s) - f x b)
      (f₁ x (b + s) - f₁ x b) x := fun x => (h1 x _).sub (h1 x _)
  obtain ⟨x, hx, e1⟩ := exists_hasDerivAt_eq_slope
    (fun x => f x (b + s) - f x b) _ (by linarith : a < a + s)
    (fun x _ => (hg x).continuousAt.continuousWithinAt) fun x _ => hg x
  obtain ⟨y, hy, e2⟩ := exists_hasDerivAt_eq_slope
    (fun y => f₁ x y) _ (by linarith : b < b + s)
    (fun y _ => (h2 x y).continuousAt.continuousWithinAt) fun y _ => h2 x y
  refine ⟨x, hx, y, hy, ?_⟩
  rw [eq_div_iff (by linarith)] at e1 e2
  linear_combination -e1 - s * e2

/-- **The hypothesis is needed.** For `f = xy(x² - y²)/(x² + y²)`, with
`f(0, 0) = 0`, the derivative `∂f/∂x` on the axis `x = 0` is `-y` and
`∂f/∂y` on the axis `y = 0` is `x`; so at the origin one mixed derivative is
`-1` and the other is `1`, and `f` is not of class `C²` there. In polar
coordinates `f = r² sin(4φ)/4`. -/
theorem mixed_counterexample {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ q, f q =
      q 0 * q 1 * (q 0 ^ 2 - q 1 ^ 2) / (q 0 ^ 2 + q 1 ^ 2)) :
    (∀ y, ∂[0] f ![0, y] = -y) ∧ (∀ x, ∂[1] f ![x, 0] = x) ∧
    ∂[1] (∂[0] f) 0 = -1 ∧ ∂[0] (∂[1] f) 0 = 1 ∧ ¬ ContDiffAt ℝ 2 f 0 ∧
    ∀ r φ : ℝ, f ![r * Real.cos φ, r * Real.sin φ] =
      r ^ 2 * Real.sin (4 * φ) / 4 := by
  have h1 : ∀ y, ∂[0] f ![0, y] = -y := by
    intro y
    have e : (fun t : ℝ => f (update ![0, y] 0 t)) =
        fun t => t * (y * (t ^ 2 - y ^ 2) / (t ^ 2 + y ^ 2)) := by
      funext t
      rw [hf]
      simp
      ring
    unfold partialD
    rw [e]
    simp only [cons_val_zero]
    by_cases hy : y = 0
    · subst hy
      simp
    · have hc : ContinuousAt (fun t : ℝ =>
          y * (t ^ 2 - y ^ 2) / (t ^ 2 + y ^ 2)) 0 := by
        have c1 : ContinuousAt (fun t : ℝ => y * (t ^ 2 - y ^ 2)) 0 := by
          fun_prop
        have c2 : ContinuousAt (fun t : ℝ => t ^ 2 + y ^ 2) 0 := by fun_prop
        exact c1.div c2 (by simpa using hy)
      have h := hasDerivAt_iff_tendsto_slope_zero (f := fun t : ℝ =>
        t * (y * (t ^ 2 - y ^ 2) / (t ^ 2 + y ^ 2))) (f' := -y) (x := 0) |>.2
        (by
          have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
          have e0 : y * ((0:ℝ) ^ 2 - y ^ 2) / ((0:ℝ) ^ 2 + y ^ 2) = -y := by
            field_simp
            ring
          simp only [e0] at h0
          refine h0.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : t ≠ 0 := ht
          simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
          field_simp)
      exact h.deriv
  have h2 : ∀ x, ∂[1] f ![x, 0] = x := by
    intro x
    have e : (fun t : ℝ => f (update ![x, 0] 1 t)) =
        fun t => t * (x * (x ^ 2 - t ^ 2) / (x ^ 2 + t ^ 2)) := by
      funext t
      rw [hf]
      simp
      ring
    unfold partialD
    rw [e]
    simp only [cons_val_one, cons_val_fin_one]
    by_cases hx : x = 0
    · subst hx
      simp
    · have hc : ContinuousAt (fun t : ℝ =>
          x * (x ^ 2 - t ^ 2) / (x ^ 2 + t ^ 2)) 0 := by
        have c1 : ContinuousAt (fun t : ℝ => x * (x ^ 2 - t ^ 2)) 0 := by
          fun_prop
        have c2 : ContinuousAt (fun t : ℝ => x ^ 2 + t ^ 2) 0 := by fun_prop
        exact c1.div c2 (by simpa using hx)
      have h := hasDerivAt_iff_tendsto_slope_zero (f := fun t : ℝ =>
        t * (x * (x ^ 2 - t ^ 2) / (x ^ 2 + t ^ 2))) (f' := x) (x := 0) |>.2
        (by
          have h0 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
          have e0 : x * (x ^ 2 - (0:ℝ) ^ 2) / (x ^ 2 + (0:ℝ) ^ 2) = x := by
            field_simp
            ring
          simp only [e0] at h0
          refine h0.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht' : t ≠ 0 := ht
          simp only [zero_add, zero_mul, sub_zero, smul_eq_mul]
          field_simp)
      exact h.deriv
  have h3 : ∂[1] (∂[0] f) 0 = -1 := by
    have e : (fun t : ℝ => ∂[0] f (update 0 1 t)) = fun t => -t := by
      funext t
      rw [← h1 t]
      congr 1
      ext i
      fin_cases i <;> simp
    unfold partialD at e ⊢
    rw [e]
    exact (hasDerivAt_neg _).deriv
  have h4 : ∂[0] (∂[1] f) 0 = 1 := by
    have e : (fun t : ℝ => ∂[1] f (update 0 0 t)) = fun t => t := by
      funext t
      conv_rhs => rw [← h2 t]
      congr 1
      ext i
      fin_cases i <;> simp
    unfold partialD at e ⊢
    rw [e]
    exact (hasDerivAt_id _).deriv
  refine ⟨h1, h2, h3, h4, fun hc => ?_, fun r φ => ?_⟩
  · have := mixed_partials_commute hc 1 0
    rw [h3, h4] at this
    norm_num at this
  · rw [hf]
    have h5 : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq φ
    have h6 : Real.sin (4 * φ) =
        4 * Real.sin φ * Real.cos φ * (Real.cos φ ^ 2 - Real.sin φ ^ 2) := by
      rw [show 4 * φ = 2 * (2 * φ) by ring, Real.sin_two_mul,
        Real.sin_two_mul, Real.cos_two_mul']
      ring
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
    rw [h5, h6]
    by_cases hr : r = 0
    · subst hr; simp
    · field_simp

private lemma second_differential {f : E → F} {p : E}
    (hf : ContDiffAt ℝ 2 f p) :
    HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p :=
  ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt

/-- **Taylor's formula to the second order**, in any normed spaces: for `f` of
class `C²` near `p`, with the second differential `D²f(p)`,
`f(p + h) = f(p) + Df(p)h + D²f(p)(h, h)/2 + o(‖h‖²)`. -/
theorem taylor_two {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p) :
    (fun h => f (p + h) - (f p + fderiv ℝ f p h +
      (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) p h h)) =o[𝓝 0]
        fun h => ‖h‖ ^ 2 := by
  set A := fderiv ℝ f p with hA
  set B := fderiv ℝ (fderiv ℝ f) p with hBdef
  have hB : HasFDerivAt (fderiv ℝ f) B p := second_differential hf
  have hsym : ∀ u v, B u v = B v u := fun u v =>
    hf.isSymmSndFDerivAt (by simp) u v
  rw [isLittleO_iff]
  intro ε hε
  have h1 := isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hB) hε
  have h2 : ∀ᶠ h in 𝓝 (0:E),
      HasFDerivAt f (fderiv ℝ f (p + h)) (p + h) := by
    have hc : Continuous fun h : E => p + h := by fun_prop
    have ht : Tendsto (fun h : E => p + h) (𝓝 0) (𝓝 p) := by
      simpa using hc.tendsto 0
    refine ht.eventually (p := fun y => HasFDerivAt f (fderiv ℝ f y) y) ?_
    filter_upwards [hf.eventually (by simp)] with x hx
    exact (hx.differentiableAt two_ne_zero).hasFDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with h hh
  set g : E → F := fun x => f (p + x) - (f p + A x + (1 / 2 : ℝ) • B x x)
    with hg
  have hsub : ∀ x ∈ Metric.closedBall (0:E) ‖h‖, x ∈ Metric.ball (0:E) δ := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_ball_zero_iff] at hh ⊢
    exact hx.trans_lt hh
  have hd : ∀ x ∈ Metric.closedBall (0:E) ‖h‖, HasFDerivWithinAt g
      (fderiv ℝ f (p + x) - A - B x) (Metric.closedBall 0 ‖h‖) x := by
    intro x hx
    have e1 : HasFDerivAt (fun x => f (p + x)) (fderiv ℝ f (p + x)) x := by
      have e0 : HasFDerivAt (fun x : E => p + x) (.id ℝ E) x :=
        (hasFDerivAt_id x).const_add p
      refine ((hball x (hsub x hx)).2.comp x e0).congr_fderiv ?_
      ext v
      rfl
    have e2 : HasFDerivAt (fun x => B x x) (B x + B.flip x) x :=
      B.hasFDerivAt.clm_apply (hasFDerivAt_id x)
    have e3 := e1.sub ((A.hasFDerivAt.const_add (f p)).add
      (e2.const_smul (1 / 2 : ℝ)))
    refine (e3.congr_fderiv ?_).hasFDerivWithinAt
    ext v
    have e4 : B.flip x = B x := by
      ext w; exact hsym w x
    rw [e4]
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply]
    rw [← two_smul ℝ, smul_smul]
    norm_num
    abel
  have hb : ∀ x ∈ Metric.closedBall (0:E) ‖h‖,
      ‖fderiv ℝ f (p + x) - A - B x‖ ≤ ε * ‖h‖ := by
    intro x hx
    refine (hball x (hsub x hx)).1.trans ?_
    rw [mem_closedBall_zero_iff] at hx
    exact mul_le_mul_of_nonneg_left hx hε.le
  have h3 := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (convex_closedBall (0:E) ‖h‖)
    (Metric.mem_closedBall_self (norm_nonneg h))
    (mem_closedBall_zero_iff.2 le_rfl)
  have h4 : g 0 = 0 := by simp [hg]
  rw [h4, sub_zero, sub_zero] at h3
  refine h3.trans (le_of_eq ?_)
  rw [norm_pow, norm_norm]
  ring

/-- **The Hessian matrix** of the second partial derivatives. -/
noncomputable def hessian (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∂[i] (∂[j] f) p

private lemma hessian_form {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (u v : Fin n → ℝ) :
    fderiv ℝ (fderiv ℝ f) p u v = u ⬝ᵥ hessian f p *ᵥ v := by
  have h1 : ∀ w : Fin n → ℝ, w = ∑ i, w i • (Pi.single i 1 : Fin n → ℝ) := by
    intro w
    conv_lhs => rw [← Finset.univ_sum_single w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [h1 u, h1 v]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul, dotProduct, mulVec, hessian, of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [second_partial hf]
  ring

/-- **Taylor's formula with the Hessian matrix.** For `f` of class `C²` near
`p` the matrix is symmetric, and
`f(p + h) = f(p) + ∑ ∂f/∂xⱼ hⱼ + ⟨h, Hess f(p) h⟩/2 + o(‖h‖²)`. -/
theorem taylor_hessian {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    (hessian f p).IsSymm ∧
    (fun h => f (p + h) - (f p + ∑ j, ∂[j] f p * h j +
      1 / 2 * (h ⬝ᵥ hessian f p *ᵥ h))) =o[𝓝 0] fun h => ∑ i, h i ^ 2 := by
  constructor
  · ext i j
    exact mixed_partials_commute hf j i
  · have h1 := taylor_two hf
    simp only [differential_by_partials (hf.differentiableAt two_ne_zero),
      hessian_form hf, smul_eq_mul] at h1
    refine h1.trans_isBigO ?_
    have h2 := ((euclid_theta (n := n) (𝓝 0)).2.norm_left).pow 2
    refine h2.congr_right fun h => ?_
    exact Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

end Second

/-! ## Extrema -/

section Extrema

variable {n : ℕ}

/-- **Critical points.** At a local extremum every partial derivative that
exists is zero. -/
theorem critical_point {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (h : IsLocalExtr f p) (j : Fin n) {d : ℝ}
    (hd : HasDerivAt (fun t => f (update p j t)) d (p j)) : d = 0 := by
  have hc : Continuous fun t : ℝ => update p j t := by fun_prop
  have ht : Tendsto (fun t : ℝ => update p j t) (𝓝 (p j)) (𝓝 p) := by
    simpa using hc.tendsto (p j)
  have h1 : IsLocalExtr (fun t => f (update p j t)) (p j) := by
    rcases h with h | h
    · refine Or.inl ?_
      have := ht.eventually h
      simpa [IsLocalMin, IsMinFilter] using this
    · refine Or.inr ?_
      have := ht.eventually h
      simpa [IsLocalMax, IsMaxFilter] using this
  exact h1.hasDerivAt_eq_zero hd

private lemma form_smul (H : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (u : Fin n → ℝ) :
    (t • u) ⬝ᵥ H *ᵥ (t • u) = t ^ 2 * (u ⬝ᵥ H *ᵥ u) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Compactness of the unit sphere.** A positive definite form has on the
unit sphere a smallest value `m > 0`, so `⟨u, Hu⟩ ≥ m ‖u‖²`. -/
theorem form_lower_bound {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : ∀ u, u ≠ 0 → 0 < u ⬝ᵥ H *ᵥ u) :
    ∃ m > 0, ∀ u : Fin n → ℝ, m * ‖u‖ ^ 2 ≤ u ⬝ᵥ H *ᵥ u := by
  rcases (Metric.sphere (0 : Fin n → ℝ) 1).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, fun u => ?_⟩
    have hu : u = 0 := by
      by_contra hu
      have h1 : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
      rw [h] at h1
      exact h1
    simp [hu]
  · have hc : Continuous fun u : Fin n → ℝ => u ⬝ᵥ H *ᵥ u := by
      unfold dotProduct mulVec dotProduct
      fun_prop
    obtain ⟨e, he, hmin⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).exists_isMinOn h hc.continuousOn
    have he0 : e ≠ 0 := by
      rintro rfl
      simp at he
    refine ⟨_, hH e he0, fun u => ?_⟩
    by_cases hu : u = 0
    · simp [hu]
    · have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
      have h1 : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hn]
      have h2 : e ⬝ᵥ H *ᵥ e ≤ (‖u‖⁻¹ • u) ⬝ᵥ H *ᵥ (‖u‖⁻¹ • u) := hmin h1
      rw [form_smul] at h2
      calc (e ⬝ᵥ H *ᵥ e) * ‖u‖ ^ 2
          ≤ ‖u‖⁻¹ ^ 2 * (u ⬝ᵥ H *ᵥ u) * ‖u‖ ^ 2 := by gcongr
        _ = u ⬝ᵥ H *ᵥ u := by field_simp

/-- Taylor's formula at a critical point. -/
private lemma taylor_critical {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (h0 : ∀ j, ∂[j] f p = 0) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ h in 𝓝 (0 : Fin n → ℝ),
      |f (p + h) - f p - 1 / 2 * (h ⬝ᵥ hessian f p *ᵥ h)| ≤
        ε * ‖h‖ ^ 2 := by
  filter_upwards [isLittleO_iff.1 (taylor_two hf) hε] with h hh
  rw [differential_by_partials (hf.differentiableAt two_ne_zero),
    hessian_form hf, norm_pow, norm_norm] at hh
  simp only [h0, zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul] at hh
  rw [Real.norm_eq_abs] at hh
  rwa [sub_sub]

private lemma min_of_form {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (h0 : ∀ j, ∂[j] f p = 0)
    (hH : ∀ u, u ≠ 0 → 0 < u ⬝ᵥ hessian f p *ᵥ u) :
    ∀ᶠ x in 𝓝[≠] p, f p < f x := by
  obtain ⟨m, hm, hlow⟩ := form_lower_bound hH
  have h1 := taylor_critical hf h0 (by positivity : 0 < m / 4)
  have hc : Continuous fun x : Fin n → ℝ => x - p := by fun_prop
  have ht : Tendsto (fun x : Fin n → ℝ => x - p) (𝓝 p) (𝓝 0) := by
    simpa using hc.tendsto p
  have h2 := ht.eventually h1
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h2] with x hx hxp
  have hne : x - p ≠ 0 := sub_ne_zero.2 hxp
  have hpos : 0 < ‖x - p‖ ^ 2 := by positivity
  rw [add_sub_cancel] at hx
  have h3 := (abs_le.1 hx).1
  have h4 := hlow (x - p)
  nlinarith

private lemma partial_neg (f : (Fin n → ℝ) → ℝ) (j : Fin n) :
    ∂[j] (fun x => -f x) = fun x => -∂[j] f x := by
  funext x
  unfold partialD
  exact deriv.neg

private lemma hessian_neg (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) :
    hessian (fun x => -f x) p = -hessian f p := by
  ext i j
  simp [hessian, partial_neg]

private lemma not_max_of_form {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (h0 : ∀ j, ∂[j] f p = 0) {u : Fin n → ℝ}
    (hu : 0 < u ⬝ᵥ hessian f p *ᵥ u) : ¬ IsLocalMax f p := by
  intro hmax
  set c := u ⬝ᵥ hessian f p *ᵥ u with hc
  have hε : 0 < c / (4 * (‖u‖ ^ 2 + 1)) := by positivity
  have h1 := taylor_critical hf h0 hε
  have hcont : Continuous fun t : ℝ => t • u := by fun_prop
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝 0) (𝓝 0) := by
    simpa using hcont.tendsto 0
  have hcont' : Continuous fun t : ℝ => p + t • u := by fun_prop
  have ht' : Tendsto (fun t : ℝ => p + t • u) (𝓝 0) (𝓝 p) := by
    simpa using hcont'.tendsto 0
  have h2 : ∀ᶠ t : ℝ in 𝓝[≠] 0, False := by
    filter_upwards [nhdsWithin_le_nhds (ht.eventually h1),
      nhdsWithin_le_nhds (ht'.eventually hmax), self_mem_nhdsWithin]
      with t a1 a2 a3
    have ht0 : t ≠ 0 := a3
    have ht2 : 0 < t ^ 2 := by positivity
    simp only [form_smul, ← hc] at a1
    have a4 := (abs_le.1 a1).1
    have a5 : f (p + t • u) ≤ f p := a2
    have a6 : c / (4 * (‖u‖ ^ 2 + 1)) * ‖t • u‖ ^ 2 ≤ c / 4 * t ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hu ht2, sq_nonneg ‖u‖]
    nlinarith [mul_pos hu ht2]
  exact h2.exists.elim fun _ h => h

/-- **The test for extrema.** Let `f` be of class `C²` near a critical point
`p`, and `H` its Hessian matrix there. If `⟨u, Hu⟩ > 0` for all `u ≠ 0`, then
`f` has at `p` a strict local minimum; if `⟨u, Hu⟩ < 0` for all `u ≠ 0`, a
strict local maximum; if the form takes both signs, no extremum. -/
theorem test_extrema {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) (h0 : ∀ j, ∂[j] f p = 0) :
    ((∀ u, u ≠ 0 → 0 < u ⬝ᵥ hessian f p *ᵥ u) →
      ∀ᶠ x in 𝓝[≠] p, f p < f x) ∧
    ((∀ u, u ≠ 0 → u ⬝ᵥ hessian f p *ᵥ u < 0) →
      ∀ᶠ x in 𝓝[≠] p, f x < f p) ∧
    ((∃ u, 0 < u ⬝ᵥ hessian f p *ᵥ u) → (∃ w, w ⬝ᵥ hessian f p *ᵥ w < 0) →
      ¬ IsLocalExtr f p) := by
  have hn0 : ∀ j, ∂[j] (fun x => -f x) p = 0 := fun j => by
    rw [partial_neg]; simp [h0]
  have hform : ∀ u : Fin n → ℝ, u ⬝ᵥ hessian (fun x => -f x) p *ᵥ u =
      -(u ⬝ᵥ hessian f p *ᵥ u) := fun u => by
    rw [hessian_neg, neg_mulVec, dotProduct_neg]
  refine ⟨min_of_form hf h0, fun h => ?_, fun ⟨u, hu⟩ ⟨w, hw⟩ h => ?_⟩
  · have h1 := min_of_form hf.neg hn0 fun u hu => by
      rw [hform]; linarith [h u hu]
    filter_upwards [h1] with x hx
    linarith
  · rcases h with h | h
    · refine not_max_of_form hf.neg hn0 (u := w) (by rw [hform]; linarith) ?_
      exact h.neg
    · exact not_max_of_form hf h0 hu h

/-- **What an extremum forces.** At a local minimum of a function of class
`C²` the form of the Hessian matrix is `≥ 0`, at a local maximum it is `≤ 0`,
and there its trace is `≤ 0` as well. -/
theorem extremum_forces {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    (IsLocalMin f p → ∀ u, 0 ≤ u ⬝ᵥ hessian f p *ᵥ u) ∧
    (IsLocalMax f p → ∀ u, u ⬝ᵥ hessian f p *ᵥ u ≤ 0) ∧
    (IsLocalMax f p → (hessian f p).trace ≤ 0) := by
  have h0 : IsLocalExtr f p → ∀ j, ∂[j] f p = 0 := fun h j => by
    have hd : DifferentiableAt ℝ (fun t => f (update p j t)) (p j) := by
      have h1 : DifferentiableAt ℝ f (update p j (p j)) := by
        simpa using hf.differentiableAt two_ne_zero
      exact h1.comp (p j) (hasDerivAt_update p j (p j)).differentiableAt
    exact critical_point h j hd.hasDerivAt
  have hmax : IsLocalMax f p → ∀ u, u ⬝ᵥ hessian f p *ᵥ u ≤ 0 := by
    intro h u
    by_contra hu
    push Not at hu
    exact not_max_of_form hf (h0 (Or.inr h)) hu h
  refine ⟨fun h u => ?_, hmax, fun h => ?_⟩
  · by_contra hu
    push Not at hu
    have hn0 : ∀ j, ∂[j] (fun x => -f x) p = 0 := fun j => by
      rw [partial_neg]; simp [h0 (Or.inl h)]
    refine not_max_of_form hf.neg hn0 (u := u) ?_ h.neg
    rw [hessian_neg, neg_mulVec, dotProduct_neg]
    linarith
  · refine Finset.sum_nonpos fun i _ => ?_
    have := hmax h (Pi.single i 1)
    simpa [single_dotProduct] using this

/-- **The test in the plane.** With the Hessian matrix `(a b; b d)`: a
minimum for `a > 0`, `ad - b² > 0`; a maximum for `a < 0`, `ad - b² > 0`; a
saddle for `ad - b² < 0`. -/
theorem test_two {f : (Fin 2 → ℝ) → ℝ} {p : Fin 2 → ℝ} {a b d : ℝ}
    (hf : ContDiffAt ℝ 2 f p) (h0 : ∂[0] f p = 0) (h1 : ∂[1] f p = 0)
    (hH : hessian f p = !![a, b; b, d]) :
    (0 < a ∧ 0 < a * d - b ^ 2 → ∀ᶠ x in 𝓝[≠] p, f p < f x) ∧
    (a < 0 ∧ 0 < a * d - b ^ 2 → ∀ᶠ x in 𝓝[≠] p, f x < f p) ∧
    (a * d - b ^ 2 < 0 → ¬ IsLocalExtr f p) := by
  have hall : ∀ j, ∂[j] f p = 0 := by
    intro j; fin_cases j
    exacts [h0, h1]
  have hq : ∀ u : Fin 2 → ℝ, u ⬝ᵥ hessian f p *ᵥ u =
      a * u 0 ^ 2 + 2 * b * u 0 * u 1 + d * u 1 ^ 2 := by
    intro u
    rw [hH]
    simp [dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have hne : ∀ u : Fin 2 → ℝ, u ≠ 0 → ¬(u 0 = 0 ∧ u 1 = 0) := by
    rintro u hu ⟨e0, e1⟩
    refine hu (funext fun i => ?_)
    fin_cases i
    exacts [e0, e1]
  obtain ⟨t1, t2, t3⟩ := test_extrema hf hall
  obtain ⟨s1, s2⟩ := IntroConics.signs_two a b d
  refine ⟨fun h => t1 fun u hu => ?_, fun h => t2 fun u hu => ?_,
    fun h => ?_⟩
  · rw [hq]
    exact (IntroConics.positive_two a b d).2 h _ _ (hne u hu)
  · rw [hq]
    exact s1.2 h _ _ (hne u hu)
  · obtain ⟨⟨x, y, h1⟩, x', y', h2⟩ := s2.2 h
    exact t3 ⟨![x, y], by rw [hq]; simpa using h1⟩
      ⟨![x', y'], by rw [hq]; simpa using h2⟩

end Extrema

section ExtremaExamples

/-- **The valley and the pass.** `f = x³ - 3x + y²` has two critical points:
a strict local minimum with the value `-2` at `(1, 0)`, and a saddle with the
value `2` at `(-1, 0)`. The minimum is only local, since `f(-3, 0) = -18`. -/
theorem valley_and_pass {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ q, f q = q 0 ^ 3 - 3 * q 0 + q 1 ^ 2) :
    (∀ q, ∂[0] f q = 3 * q 0 ^ 2 - 3 ∧ ∂[1] f q = 2 * q 1 ∧
      hessian f q = !![6 * q 0, 0; 0, 2]) ∧
    (∀ q, ∂[0] f q = 0 ∧ ∂[1] f q = 0 ↔ q = ![1, 0] ∨ q = ![-1, 0]) ∧
    (∀ᶠ q in 𝓝[≠] ![1, 0], f ![1, 0] < f q) ∧ f ![1, 0] = -2 ∧
    ¬ IsLocalExtr f ![-1, 0] ∧ f ![-1, 0] = 2 ∧ f ![-3, 0] = -18 ∧
    ∀ s t, f ![1 + s, t] = -2 + 3 * s ^ 2 + t ^ 2 + s ^ 3 ∧
      f ![-1 + s, t] = 2 - 3 * s ^ 2 + t ^ 2 + s ^ 3 := by
  have hf' : f = fun q => q 0 ^ 3 - 3 * q 0 + q 1 ^ 2 := funext hf
  have h0 : ∂[0] f = fun q => 3 * q 0 ^ 2 - 3 := by
    funext q
    have h : HasDerivAt (fun t : ℝ => t ^ 3 - 3 * t + q 1 ^ 2)
        (3 * q 0 ^ 2 - 3) (q 0) := by
      simpa using ((hasDerivAt_pow 3 (q 0)).sub
        ((hasDerivAt_id (q 0)).const_mul 3)).add_const (q 1 ^ 2)
    refine Eq.trans ?_ h.deriv
    simp [partialD, hf]
  have h1 : ∂[1] f = fun q => 2 * q 1 := by
    funext q
    have h : HasDerivAt (fun t : ℝ => q 0 ^ 3 - 3 * q 0 + t ^ 2)
        (2 * q 1) (q 1) := by
      simpa using (hasDerivAt_pow 2 (q 1)).const_add (q 0 ^ 3 - 3 * q 0)
    refine Eq.trans ?_ h.deriv
    simp [partialD, hf]
  have hH : ∀ q, hessian f q = !![6 * q 0, 0; 0, 2] := by
    intro q
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hessian, of_apply, Fin.zero_eta, Fin.mk_one, h0, h1,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] <;>
      simp [partialD]
    ring
  have hc : ∀ p, ContDiffAt ℝ 2 f p := by
    intro p
    rw [hf']
    fun_prop
  refine ⟨fun q => ⟨congrFun h0 q, congrFun h1 q, hH q⟩, fun q => ?_, ?_,
    ?_, ?_, ?_, ?_, fun s t => ⟨?_, ?_⟩⟩
  · rw [h0, h1]
    constructor
    · rintro ⟨a, b⟩
      have hb : q 1 = 0 := by simpa using b
      have ha : (q 0 - 1) * (q 0 + 1) = 0 := by
        simp only at a
        linarith
      rcases mul_eq_zero.1 ha with h | h
      · refine Or.inl (funext fun i => ?_)
        fin_cases i
        exacts [by simpa using sub_eq_zero.1 h, by simpa using hb]
      · refine Or.inr (funext fun i => ?_)
        fin_cases i
        exacts [by simpa using eq_neg_of_add_eq_zero_left h,
          by simpa using hb]
    · rintro (rfl | rfl) <;> norm_num
  · refine (test_two (a := 6) (b := 0) (d := 2) (hc _) ?_ ?_ ?_).1 ?_
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · rw [hH]; norm_num
    · norm_num
  · rw [hf]; norm_num
  · refine (test_two (a := -6) (b := 0) (d := 2) (hc _) ?_ ?_ ?_).2.2 ?_
    · rw [h0]; norm_num
    · rw [h1]; norm_num
    · rw [hH]; norm_num
    · norm_num
  · rw [hf]; norm_num
  · rw [hf]; norm_num
  · rw [hf]; simp; ring
  · rw [hf]; simp; ring

/-- **A case that the test does not decide.** `x² + y⁴` and `x² - y⁴` have at
the origin the same gradient `0` and the same Hessian matrix `(2 0; 0 0)`; the
first has its smallest value there, the second has no extremum. -/
theorem test_undecided {f g : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ q, f q = q 0 ^ 2 + q 1 ^ 4) (hg : ∀ q, g q = q 0 ^ 2 - q 1 ^ 4) :
    (∂[0] f 0 = 0 ∧ ∂[1] f 0 = 0 ∧ hessian f 0 = !![2, 0; 0, 0]) ∧
    (∂[0] g 0 = 0 ∧ ∂[1] g 0 = 0 ∧ hessian g 0 = !![2, 0; 0, 0]) ∧
    (∀ q, q ≠ 0 → f 0 < f q) ∧ ¬ IsLocalExtr g 0 := by
  have key : ∀ (c : ℝ) (k : (Fin 2 → ℝ) → ℝ),
      (∀ q, k q = q 0 ^ 2 + c * q 1 ^ 4) →
      ∂[0] k 0 = 0 ∧ ∂[1] k 0 = 0 ∧ hessian k 0 = !![2, 0; 0, 0] := by
    intro c k hk
    have h0 : ∂[0] k = fun q => 2 * q 0 := by
      funext q
      have h : HasDerivAt (fun t : ℝ => t ^ 2 + c * q 1 ^ 4)
          (2 * q 0) (q 0) := by
        simpa using (hasDerivAt_pow 2 (q 0)).add_const (c * q 1 ^ 4)
      refine Eq.trans ?_ h.deriv
      simp [partialD, hk]
    have h1 : ∂[1] k = fun q => c * (4 * q 1 ^ 3) := by
      funext q
      have h : HasDerivAt (fun t : ℝ => q 0 ^ 2 + c * t ^ 4)
          (c * (4 * q 1 ^ 3)) (q 1) := by
        simpa using ((hasDerivAt_pow 4 (q 1)).const_mul c).const_add
          (q 0 ^ 2)
      refine Eq.trans ?_ h.deriv
      simp [partialD, hk]
    refine ⟨by rw [h0]; simp, by rw [h1]; simp, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hessian, of_apply, Fin.zero_eta, Fin.mk_one, h0, h1,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] <;>
      simp [partialD]
  refine ⟨key 1 f fun q => by rw [hf]; ring,
    key (-1) g fun q => by rw [hg]; ring, fun q hq => ?_, fun h => ?_⟩
  · rw [hf, hf]
    have : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      refine hq (funext fun i => ?_)
      fin_cases i
      exacts [hc.1, hc.2]
    rcases this with h | h <;> simp <;> positivity
  · have hx : Tendsto (fun t : ℝ => ![t, 0]) (𝓝[≠] 0)
        (𝓝 (0 : Fin 2 → ℝ)) := by
      have hc : Continuous fun t : ℝ => ![t, (0:ℝ)] := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      convert this using 2
      ext i; fin_cases i <;> rfl
    have hy : Tendsto (fun t : ℝ => ![0, t]) (𝓝[≠] 0)
        (𝓝 (0 : Fin 2 → ℝ)) := by
      have hc : Continuous fun t : ℝ => ![(0:ℝ), t] := by fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      convert this using 2
      ext i; fin_cases i <;> rfl
    rcases h with h | h
    · obtain ⟨t, h1, h2⟩ := ((hy.eventually h).and self_mem_nhdsWithin).exists
      have ht : 0 < t ^ 4 := by
        have : t ≠ 0 := h2
        positivity
      simp [hg] at h1
      linarith
    · obtain ⟨t, h1, h2⟩ := ((hx.eventually h).and self_mem_nhdsWithin).exists
      simp [hg] at h1
      exact h2 h1

end ExtremaExamples

/-! ## The divergence -/

section Divergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- **The divergence** of a field `v` at `x` is the trace of its
differential. A trace needs no coordinates, so the divergence needs none. -/
noncomputable def divergence (v : E → E) (x : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ v x)

/-- In coordinates `div v = ∂v₁/∂x₁ + … + ∂vₙ/∂xₙ`, the trace of the Jacobian
matrix. -/
theorem divergence_coordinates {v : (Fin n → ℝ) → Fin n → ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hv : HasJacobian v J x) :
    divergence v x = J.trace ∧
    divergence v x = ∑ i, ∂[i] (fun y => v y i) x := by
  have h1 : divergence v x = J.trace := by
    unfold divergence
    rw [HasFDerivAt.fderiv hv, LinearMap.trace_eq_matrix_trace ℝ
      (Pi.basisFun ℝ (Fin n))]
    congr 1
    ext i j
    simp
  refine ⟨h1, h1.trans ?_⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  exact ((jacobian_entries hv).1 i i).deriv.symm

/-- **The divergence does not depend on the coordinates.** In the coordinates
`x = Py` the field has the components `w(y) = P⁻¹ v(Py)`; its Jacobian matrix
is `P⁻¹JP`, and its divergence at `y` is the divergence of `v` at `Py`. -/
theorem divergence_invariant {v : (Fin n → ℝ) → Fin n → ℝ}
    {J P : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
    (hv : HasJacobian v J (P *ᵥ y)) (hP : P.det ≠ 0) :
    HasJacobian (fun y => P⁻¹ *ᵥ v (P *ᵥ y)) (P⁻¹ * J * P) y ∧
    divergence (fun y => P⁻¹ *ᵥ v (P *ᵥ y)) y = divergence v (P *ᵥ y) := by
  have h1 : HasJacobian (fun y => P⁻¹ *ᵥ v (P *ᵥ y)) (P⁻¹ * J * P) y := by
    have e1 : HasFDerivAt (fun y : Fin n → ℝ => P *ᵥ y)
        (LinearMap.toContinuousLinearMap P.mulVecLin) y :=
      (LinearMap.toContinuousLinearMap P.mulVecLin).hasFDerivAt
    have e2 := (LinearMap.toContinuousLinearMap P⁻¹.mulVecLin).hasFDerivAt
      (x := v (P *ᵥ y))
    refine (e2.comp y (HasFDerivAt.comp y hv e1)).congr_fderiv ?_
    ext w i
    simp [mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨h1, ?_⟩
  rw [(divergence_coordinates h1).1, (divergence_coordinates hv).1,
    Matrix.trace_mul_cycle, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hP),
    Matrix.one_mul]

/-- **The near-identity map.** `x ↦ x + h v(x)` has the Jacobian matrix
`I + hJ`, and its determinant is `1 + h div v(x)` up to a term of the order
`h²`: the divergence is the speed at which the factor of volume grows. -/
theorem divergence_near_identity {v : (Fin n → ℝ) → Fin n → ℝ}
    {J : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hv : HasJacobian v J x) :
    (∀ h : ℝ, HasJacobian (fun y => y + h • v y) (1 + h • J) x) ∧
    (fun h : ℝ => (1 + h • J).det - (1 + h * divergence v x)) =O[𝓝 0]
      fun h => h ^ 2 := by
  have h := IntroMatrices.near_identity_jacobian hv
  refine ⟨h.1, ?_⟩
  rw [(divergence_coordinates hv).1]
  exact h.2.2

/-- **Two fields in the plane.** For the field `(x, y)` the divergence is `2`,
for the rotation `(-y, x)` it is `0`. -/
theorem divergence_examples (x y : ℝ) :
    divergence (fun q : Fin 2 → ℝ => q) ![x, y] = 2 ∧
    divergence (fun q : Fin 2 → ℝ => ![-q 1, q 0]) ![x, y] = 0 := by
  constructor
  · have h : HasJacobian (fun q : Fin 2 → ℝ => q) 1 ![x, y] := by
      refine (hasFDerivAt_id _).congr_fderiv ?_
      ext v i
      simp
    rw [(divergence_coordinates h).1]
    simp
  · have h : HasJacobian (fun q : Fin 2 → ℝ => ![-q 1, q 0])
        !![0, -1; 1, 0] ![x, y] := by
      have h1 := (LinearMap.toContinuousLinearMap
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin).hasFDerivAt
          (x := ![x, y])
      refine h1.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
      change _ = !![0, -1; 1, 0] *ᵥ q
      ext i
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    rw [(divergence_coordinates h).1]
    simp [Matrix.trace_fin_two]

/-- The source in the plane, `(x, y)/r²`: its two partial derivatives outside
the origin are opposite numbers, so the divergence is `0`. -/
theorem source_in_plane {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    HasDerivAt (fun s => s / (s ^ 2 + y ^ 2))
      ((y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2) x ∧
    HasDerivAt (fun s => s / (x ^ 2 + s ^ 2))
      ((x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2) y ∧
    (y ^ 2 - x ^ 2) / (x ^ 2 + y ^ 2) ^ 2 +
      (x ^ 2 - y ^ 2) / (x ^ 2 + y ^ 2) ^ 2 = 0 := by
  refine ⟨?_, ?_, by ring⟩
  · have h1 := (hasDerivAt_id x).div
      ((hasDerivAt_pow 2 x).add_const (y ^ 2)) h
    refine h1.congr_deriv ?_
    simp only [id]
    congr 1
    push_cast
    ring
  · have h1 := (hasDerivAt_id y).div
      ((hasDerivAt_pow 2 y).const_add (x ^ 2)) h
    refine h1.congr_deriv ?_
    simp only [id]
    congr 1
    push_cast
    ring

/-- The differential of the norm outside the origin. -/
private lemma norm_differential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have e2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by positivity)
  have e3 : (fun y : E => √(‖y‖ ^ 2)) = fun y => ‖y‖ := by
    funext y; exact Real.sqrt_sq (norm_nonneg y)
  rw [e3] at e2
  refine e2.congr_fderiv ?_
  ext v
  simp [Real.sqrt_sq (norm_nonneg x)]
  field_simp

/-- **A field along the rays.** In a Euclidean space of dimension `n` the
field `h(‖x‖) x` has outside the origin the divergence `n h(r) + r h'(r)`. For
`h = r⁻ⁿ` this is `0`: the field `x/‖x‖ⁿ` neither spreads nor contracts
volumes. -/
theorem divergence_radial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    (∀ (h : ℝ → ℝ) (h' : ℝ), HasDerivAt h h' ‖x‖ →
      divergence (fun y => h ‖y‖ • y) x =
        Module.finrank ℝ E * h ‖x‖ + ‖x‖ * h') ∧
    divergence (fun y => (‖y‖ ^ Module.finrank ℝ E)⁻¹ • y) x = 0 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have key : ∀ (h : ℝ → ℝ) (h' : ℝ), HasDerivAt h h' ‖x‖ →
      divergence (fun y => h ‖y‖ • y) x =
        Module.finrank ℝ E * h ‖x‖ + ‖x‖ * h' := by
    intro h h' hh
    have e4 : HasFDerivAt (fun y : E => h ‖y‖ • y)
        (h ‖x‖ • ContinuousLinearMap.id ℝ E +
          (h' • ‖x‖⁻¹ • innerSL ℝ x).smulRight x) x :=
      (hh.comp_hasFDerivAt x (norm_differential hx)).smul (hasFDerivAt_id x)
    unfold divergence
    rw [e4.fderiv]
    have e5 : (((h ‖x‖) • ContinuousLinearMap.id ℝ E +
        (h' • ‖x‖⁻¹ • innerSL ℝ x).smulRight x : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        h ‖x‖ • LinearMap.id + (h' * ‖x‖⁻¹) •
          ((innerSL ℝ x : E →ₗ[ℝ] ℝ).smulRight x) := by
      ext v
      simp [smul_smul, mul_assoc]
    refine Eq.trans (congrArg _ e5) ?_
    rw [map_add, map_smul, map_smul, LinearMap.trace_id,
      LinearMap.trace_smulRight]
    simp
    field_simp
  refine ⟨key, ?_⟩
  have h1 : HasDerivAt (fun r : ℝ => (r ^ Module.finrank ℝ E)⁻¹)
      (-(Module.finrank ℝ E * ‖x‖ ^ (Module.finrank ℝ E - 1)) /
        (‖x‖ ^ Module.finrank ℝ E) ^ 2) ‖x‖ :=
    (hasDerivAt_pow _ _).inv (pow_ne_zero _ hn)
  have h2 := key _ _ h1
  refine h2.trans ?_
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | h0
  · simp [h0]
  · obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℝ E = k + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
    rw [hk]
    simp only [Nat.add_sub_cancel]
    field_simp
    ring

end Divergence

/-! ## The determinant and the trace along a flow -/

section Flow

variable {n : ℕ}

/-- **The speed of volume along a flow.** Let every point move with the
velocity `v`: `Φ t x` is the place at the time `t` of the point that was at
`x`, and `(t, x) ↦ Φ t x` is of class `C²` near `(t, x)`. The factor of volume
`det DΦₜ(x)` grows with the speed `div v` times itself, where the divergence
is taken at the place `Φ t x`. -/
theorem flow_determinant {v : (Fin n → ℝ) → Fin n → ℝ}
    {Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ} {t : ℝ} {x : Fin n → ℝ}
    (hΦ : ContDiffAt ℝ 2 (fun q : ℝ × (Fin n → ℝ) => Φ q.1 q.2) (t, x))
    (hv : DifferentiableAt ℝ v (Φ t x))
    (hflow : ∀ᶠ q : ℝ × (Fin n → ℝ) in 𝓝 (t, x),
      HasDerivAt (fun s => Φ s q.2) (v (Φ q.1 q.2)) q.1) :
    HasDerivAt (fun s => (fderiv ℝ (Φ s) x).det)
      (divergence v (Φ t x) * (fderiv ℝ (Φ t) x).det) t := by
  set F : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun q => Φ q.1 q.2 with hF
  set D2 := fderiv ℝ (fderiv ℝ F) (t, x) with hD2
  have h1 : ∀ᶠ q in 𝓝 (t, x), HasFDerivAt F (fderiv ℝ F q) q :=
    (hΦ.eventually (by simp)).mono fun q hq =>
      (hq.differentiableAt two_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ F) D2 (t, x) :=
    ((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt
  have hsym : ∀ a b, D2 a b = D2 b a := fun a b =>
    hΦ.isSymmSndFDerivAt (by simp) a b
  -- the differential in the variable `x`
  have h3 : ∀ᶠ q in 𝓝 (t, x), ∀ w,
      fderiv ℝ (Φ q.1) q.2 w = fderiv ℝ F q (0, w) := by
    filter_upwards [h1] with q hq w
    have e : HasFDerivAt (Φ q.1) ((fderiv ℝ F q).comp
        (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ))) q.2 :=
      HasFDerivAt.comp q.2 (f := fun y => (q.1, y)) hq
        (hasFDerivAt_prodMk_right q.1 q.2)
    rw [e.fderiv]
    simp
  -- the differential in the variable `t` is the velocity
  have h4 : ∀ᶠ q in 𝓝 (t, x), fderiv ℝ F q (1, 0) = v (F q) := by
    filter_upwards [h1, hflow] with q hq hq'
    have e1 : HasDerivAt (fun s : ℝ => (s, q.2)) ((1:ℝ), (0 : Fin n → ℝ))
        q.1 := (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    have e2 : HasDerivAt (fun s => F (s, q.2)) (fderiv ℝ F q (1, 0)) q.1 :=
      HasFDerivAt.comp_hasDerivAt q.1 (f := fun s => (s, q.2)) hq e1
    exact e2.unique hq'
  -- the two orders of the second derivatives
  have h5 : ∀ w, D2 (1, 0) (0, w) =
      fderiv ℝ v (Φ t x) (fderiv ℝ (Φ t) x w) := by
    intro w
    rw [hsym]
    have e1 : HasFDerivAt (fun q => fderiv ℝ F q (1, 0))
        (D2.flip (1, 0)) (t, x) := by
      have := h2.clm_apply (hasFDerivAt_const ((1:ℝ), (0 : Fin n → ℝ)) (t, x))
      refine this.congr_fderiv ?_
      ext a <;> simp
    have e2 : HasFDerivAt (fun q => v (F q))
        ((fderiv ℝ v (Φ t x)).comp (fderiv ℝ F (t, x))) (t, x) :=
      HasFDerivAt.comp (t, x) (f := F) (g := v) hv.hasFDerivAt
        h1.self_of_nhds
    have e3 := e1.unique (e2.congr_of_eventuallyEq h4)
    have e4 := congrArg (fun L => L ((0:ℝ), w)) e3
    simp only [ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.comp_apply] at e4
    rw [e4, h3.self_of_nhds w]
  -- the entries of the matrix of the differential
  set Y : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s =>
    LinearMap.toMatrix' (fderiv ℝ (Φ s) x : _ →ₗ[ℝ] _) with hY
  set A : Matrix (Fin n) (Fin n) ℝ :=
    LinearMap.toMatrix' (fderiv ℝ v (Φ t x) : _ →ₗ[ℝ] _) with hA
  have hline : Tendsto (fun s : ℝ => (s, x)) (𝓝 t) (𝓝 (t, x)) := by
    have hc : Continuous fun s : ℝ => (s, x) := by fun_prop
    exact hc.tendsto t
  have h6 : ∀ i j, HasDerivAt (fun s => Y s i j) ((A * Y t) i j) t := by
    intro i j
    have e1 : HasDerivAt (fun s : ℝ => (s, x)) ((1:ℝ), (0 : Fin n → ℝ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have e2 : HasDerivAt (fun s => fderiv ℝ F (s, x)) (D2 (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt t (f := fun s => (s, x)) h2 e1
    have e3 : HasDerivAt (fun s => fderiv ℝ F (s, x) (0, Pi.single j 1))
        (D2 (1, 0) (0, Pi.single j 1)) t := by
      simpa using e2.clm_apply
        (hasDerivAt_const t ((0:ℝ), (Pi.single j 1 : Fin n → ℝ)))
    have e4 := (hasDerivAt_pi.1 e3) i
    have e5 : D2 (1, 0) (0, Pi.single j 1) i = (A * Y t) i j := by
      rw [h5, hA, hY, ← LinearMap.toMatrix'_comp]
      simp [LinearMap.toMatrix'_apply]
    rw [e5] at e4
    refine e4.congr_of_eventuallyEq ?_
    filter_upwards [hline.eventually h3] with s hs
    simp only [hY, LinearMap.toMatrix'_apply]
    exact congrFun (hs _) i
  have h7 := MatrixExp.hasDerivAt_det Y (A * Y t) t h6
  have h8 := IntroMatrices.trace_by_columns A (fun k i => Y t i k)
  have h9 : ∀ k, ((Y t).updateCol k fun i => (A * Y t) i k) =
      Matrix.of fun i l => update (fun k i => Y t i k) k
        (A *ᵥ fun i => Y t i k) l i := by
    intro k
    ext i l
    by_cases hl : l = k
    · subst hl
      simp [Matrix.mul_apply, mulVec, dotProduct]
    · simp [hl]
  simp_rw [h9] at h7
  rw [h8] at h7
  have h10 : ∀ s, (fderiv ℝ (Φ s) x).det = (Y s).det := fun s =>
    (LinearMap.det_toMatrix' _).symm
  have h11 : divergence v (Φ t x) = A.trace := by
    unfold divergence
    rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n))]
    rfl
  simp_rw [h10, h11]
  exact h7

/-- **Liouville's formula for a flow.** Let `(t, x) ↦ Φ t x` be of class `C²`
and `v` of class `C¹`, let `Φ 0 x = x` for every `x`, and let every point move
with the velocity `v`. Then `det DΦₜ(x) = exp ∫₀ᵗ div v(Φ s x) ds`. -/
theorem flow_formula {v : (Fin n → ℝ) → Fin n → ℝ}
    {Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    (hΦ : ContDiff ℝ 2 fun q : ℝ × (Fin n → ℝ) => Φ q.1 q.2)
    (hv : ContDiff ℝ 1 v) (h0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun s => Φ s x) (v (Φ t x)) t) (t : ℝ)
    (x : Fin n → ℝ) :
    (fderiv ℝ (Φ t) x).det =
      Real.exp (∫ s in (0:ℝ)..t, divergence v (Φ s x)) := by
  have hdiv : Continuous fun s => divergence v (Φ s x) := by
    have e1 : Continuous fun s => fderiv ℝ v (Φ s x) :=
      (hv.continuous_fderiv one_ne_zero).comp
        (hΦ.continuous.comp (by fun_prop : Continuous fun s : ℝ => (s, x)))
    have e2 : Continuous fun L : (Fin n → ℝ) →L[ℝ] Fin n → ℝ =>
        LinearMap.trace ℝ (Fin n → ℝ) (L : _ →ₗ[ℝ] _) :=
      ((LinearMap.trace ℝ (Fin n → ℝ)) ∘ₗ
        ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
    exact e2.comp e1
  have h1 : ∀ s, HasDerivAt (fun s => (fderiv ℝ (Φ s) x).det)
      (divergence v (Φ s x) * (fderiv ℝ (Φ s) x).det) s := fun s =>
    flow_determinant hΦ.contDiffAt (hv.differentiable one_ne_zero _)
      (Eventually.of_forall fun q => hflow q.1 q.2)
  have h2 : ∀ s, HasDerivAt (fun s => ∫ u in (0:ℝ)..s, divergence v (Φ u x))
      (divergence v (Φ s x)) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hdiv.intervalIntegrable _ _)
      (hdiv.stronglyMeasurableAtFilter _ _) hdiv.continuousAt
  have h3 : ∀ s, HasDerivAt (fun s => (fderiv ℝ (Φ s) x).det *
      Real.exp (-∫ u in (0:ℝ)..s, divergence v (Φ u x))) 0 s := by
    intro s
    refine ((h1 s).mul (h2 s).neg.exp).congr_deriv ?_
    ring
  have h4 := is_const_of_deriv_eq_zero
    (fun s => (h3 s).differentiableAt) (fun s => (h3 s).deriv) t 0
  have h5 : fderiv ℝ (Φ 0) x = ContinuousLinearMap.id ℝ _ := by
    have : Φ 0 = id := funext h0
    rw [this, fderiv_id]
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero,
    mul_one, h5, Real.exp_neg] at h4
  have h6 : (ContinuousLinearMap.id ℝ (Fin n → ℝ)).det = 1 := by
    simp [ContinuousLinearMap.det]
  rw [h6] at h4
  field_simp at h4
  exact h4

/-- Two points that meet were always together: a motion with the velocity `v`
of class `C¹` is known when one of its places is known. -/
private lemma flow_injective {v : (Fin n → ℝ) → Fin n → ℝ}
    {Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ} (hv : ContDiff ℝ 1 v)
    (h0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun s => Φ s x) (v (Φ t x)) t) (t : ℝ) :
    Injective (Φ t) := by
  intro x y hxy
  set T := |t| + 1 with hT
  have hT0 : 0 < T := by positivity
  have hc : ∀ z, Continuous fun s => Φ s z := fun z =>
    continuous_iff_continuousAt.2 fun s => (hflow s z).continuousAt
  -- both paths stay in one ball during the time between `-T` and `T`
  obtain ⟨R, hR⟩ : ∃ R, ∀ s ∈ Set.Icc (-T) T,
      Φ s x ∈ Metric.closedBall (0 : Fin n → ℝ) R ∧
      Φ s y ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
    have hK : ∀ z, Bornology.IsBounded ((fun s => Φ s z) '' Set.Icc (-T) T) :=
      fun z => (isCompact_Icc.image (hc z)).isBounded
    obtain ⟨R₁, h1⟩ := (hK x).subset_closedBall 0
    obtain ⟨R₂, h2⟩ := (hK y).subset_closedBall 0
    refine ⟨max R₁ R₂, fun s hs => ⟨?_, ?_⟩⟩
    · exact Metric.closedBall_subset_closedBall (le_max_left _ _)
        (h1 ⟨s, hs, rfl⟩)
    · exact Metric.closedBall_subset_closedBall (le_max_right _ _)
        (h2 ⟨s, hs, rfl⟩)
  -- on this ball the field has bounded derivatives
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).bddAbove_image
    (hv.continuous_fderiv one_ne_zero).nnNorm.continuousOn
  have hL : LipschitzOnWith C v (Metric.closedBall 0 R) :=
    (convex_closedBall (0 : Fin n → ℝ) R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z _ => hv.differentiable one_ne_zero z)
      fun z hz => hC ⟨z, hz, rfl⟩
  have ht : t ∈ Set.Ioo (-T) T := by
    rw [Set.mem_Ioo, hT]
    exact ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have key := ODE_solution_unique_of_mem_Icc (v := fun _ => v)
    (s := fun _ => Metric.closedBall 0 R) (K := C) (fun _ _ => hL) ht
    (hc x).continuousOn (fun s _ => hflow s x)
    (fun s hs => (hR s (Set.Ioo_subset_Icc_self hs)).1)
    (hc y).continuousOn (fun s _ => hflow s y)
    (fun s hs => (hR s (Set.Ioo_subset_Icc_self hs)).2) hxy
  have h3 := key (show (0:ℝ) ∈ Set.Icc (-T) T from ⟨by linarith, hT0.le⟩)
  simpa [h0] using h3

open MeasureTheory in
/-- **A field without divergence keeps volumes.** Under the same hypotheses,
if `div v = 0` everywhere, then `det DΦₜ(x) = 1`, and the image of every
measurable set under the flow has the same volume. -/
theorem flow_keeps_volume {v : (Fin n → ℝ) → Fin n → ℝ}
    {Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    (hΦ : ContDiff ℝ 2 fun q : ℝ × (Fin n → ℝ) => Φ q.1 q.2)
    (hv : ContDiff ℝ 1 v) (h0 : ∀ x, Φ 0 x = x)
    (hflow : ∀ t x, HasDerivAt (fun s => Φ s x) (v (Φ t x)) t)
    (hdiv : ∀ x, divergence v x = 0) (t : ℝ) :
    (∀ x, (fderiv ℝ (Φ t) x).det = 1) ∧
    ∀ S, MeasurableSet S → volume (Φ t '' S) = volume S := by
  have h1 : ∀ x, (fderiv ℝ (Φ t) x).det = 1 := fun x => by
    rw [flow_formula hΦ hv h0 hflow]
    simp [hdiv]
  refine ⟨h1, fun S hS => ?_⟩
  have hd : Differentiable ℝ (Φ t) := by
    have e : Φ t = (fun q : ℝ × (Fin n → ℝ) => Φ q.1 q.2) ∘
        fun x => (t, x) := rfl
    rw [e]
    exact (hΦ.differentiable two_ne_zero).comp (by fun_prop)
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS
    (fun x _ => (hd x).hasFDerivAt.hasFDerivWithinAt)
    (flow_injective hv h0 hflow t).injOn]
  simp [h1]

end Flow

section SourceFlow

open MeasureTheory

/-- **The source moves the plane and keeps every area.** The field
`v(x) = x/‖x‖²` carries `x ≠ 0` in the time `t` to `y = √(1 + 2t/‖x‖²) x`,
with `‖y‖² = ‖x‖² + 2t`. So for `t ≥ 0` the ring between the radii `r₁` and
`r₂` goes to the ring between `√(r₁² + 2t)` and `√(r₂² + 2t)`; both have the
area `π(r₂² - r₁²)`. -/
theorem source_flow :
    (∀ (x y : EuclideanSpace ℝ (Fin 2)) (t : ℝ), x ≠ 0 →
      0 < ‖x‖ ^ 2 + 2 * t → y = √(1 + 2 * t / ‖x‖ ^ 2) • x →
      HasDerivAt (fun s => √(1 + 2 * s / ‖x‖ ^ 2) • x)
        ((‖y‖ ^ 2)⁻¹ • y) t ∧ ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * t) ∧
    ∀ r₁ r₂ t : ℝ, 0 < r₁ → r₁ ≤ r₂ → 0 ≤ t →
      (fun x : EuclideanSpace ℝ (Fin 2) => √(1 + 2 * t / ‖x‖ ^ 2) • x) ''
        {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} =
        {x | √(r₁ ^ 2 + 2 * t) ≤ ‖x‖ ∧ ‖x‖ ≤ √(r₂ ^ 2 + 2 * t)} ∧
      volume.real {x : EuclideanSpace ℝ (Fin 2) | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} =
        Real.pi * (r₂ ^ 2 - r₁ ^ 2) ∧
      volume.real {x : EuclideanSpace ℝ (Fin 2) |
        √(r₁ ^ 2 + 2 * t) ≤ ‖x‖ ∧ ‖x‖ ≤ √(r₂ ^ 2 + 2 * t)} =
        Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
  have key : ∀ (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ), x ≠ 0 →
      0 < ‖x‖ ^ 2 + 2 * t → ‖√(1 + 2 * t / ‖x‖ ^ 2) • x‖ ^ 2 =
        ‖x‖ ^ 2 + 2 * t ∧ 0 < 1 + 2 * t / ‖x‖ ^ 2 := by
    intro x t hx ht
    have hn : 0 < ‖x‖ ^ 2 := by positivity
    have h1 : 1 + 2 * t / ‖x‖ ^ 2 = (‖x‖ ^ 2 + 2 * t) / ‖x‖ ^ 2 := by
      field_simp
    have h2 : 0 < 1 + 2 * t / ‖x‖ ^ 2 := by rw [h1]; positivity
    refine ⟨?_, h2⟩
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h2.le, h1]
    field_simp
  have area : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      volume.real {x : EuclideanSpace ℝ (Fin 2) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} =
        Real.pi * (b ^ 2 - a ^ 2) := by
    intro a b ha hab
    have e : {x : EuclideanSpace ℝ (Fin 2) | a ≤ ‖x‖ ∧ ‖x‖ ≤ b} =
        Metric.closedBall 0 b \ Metric.ball 0 a := by
      ext x
      simp [and_comm]
    rw [e, measureReal_sdiff (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall hab)) measurableSet_ball
      Metric.isBounded_closedBall.measure_lt_top.ne]
    simp only [Measure.real, EuclideanSpace.volume_closedBall_fin_two,
      EuclideanSpace.volume_ball_fin_two]
    simp [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (ha.trans hab),
      ENNReal.toReal_ofReal Real.pi_pos.le]
    ring
  refine ⟨?_, ?_⟩
  · rintro x _ t hx ht rfl
    obtain ⟨h1, h2⟩ := key x t hx ht
    refine ⟨?_, h1⟩
    have hn : 0 < ‖x‖ ^ 2 := by positivity
    have h3 : HasDerivAt (fun s : ℝ => 1 + 2 * s / ‖x‖ ^ 2)
        (2 / ‖x‖ ^ 2) t := by
      have := ((((hasDerivAt_id t).const_mul 2).div_const
        (‖x‖ ^ 2)).const_add 1)
      simpa using this
    refine ((h3.sqrt h2.ne').smul_const x).congr_deriv ?_
    rw [h1, smul_smul]
    congr 1
    have h4 : √(1 + 2 * t / ‖x‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 h2).ne'
    have h5 := Real.sq_sqrt h2.le
    have h6 : ‖x‖ ^ 2 + 2 * t = √(1 + 2 * t / ‖x‖ ^ 2) ^ 2 * ‖x‖ ^ 2 := by
      rw [h5]; field_simp
    rw [h6]
    field_simp
  · intro r₁ r₂ t h1 h2 ht
    refine ⟨?_, area _ _ h1.le h2, ?_⟩
    · ext y
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        have hx : x ≠ 0 := norm_pos_iff.1 (h1.trans_le hx1)
        have h3 := (key x t hx (by positivity)).1
        refine ⟨Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩,
          Real.le_sqrt_of_sq_le ?_⟩
        · change _ ≤ ‖√(1 + 2 * t / ‖x‖ ^ 2) • x‖ ^ 2
          rw [h3]; gcongr
        · change ‖√(1 + 2 * t / ‖x‖ ^ 2) • x‖ ^ 2 ≤ _
          rw [h3]; gcongr
      · rintro ⟨hy1, hy2⟩
        have a1 : r₁ ^ 2 + 2 * t ≤ ‖y‖ ^ 2 :=
          (Real.sqrt_le_left (norm_nonneg y)).1 hy1
        have a2 : ‖y‖ ^ 2 ≤ r₂ ^ 2 + 2 * t :=
          (Real.le_sqrt (norm_nonneg y) (by positivity)).1 hy2
        have hy : y ≠ 0 := by
          rintro rfl
          simp at a1
          nlinarith
        have hyn : 0 < ‖y‖ ^ 2 := by positivity
        have a3 : 0 < ‖y‖ ^ 2 + 2 * (-t) := by nlinarith
        obtain ⟨b1, b2⟩ := key y (-t) hy a3
        refine ⟨√(1 + 2 * (-t) / ‖y‖ ^ 2) • y, ⟨?_, ?_⟩, ?_⟩
        · refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [b1]; linarith
        · refine le_of_sq_le_sq ?_ (h1.le.trans h2)
          rw [b1]; linarith
        · simp only
          rw [smul_smul, b1, ← Real.sqrt_mul (by
            have : 0 < 1 + 2 * t / (‖y‖ ^ 2 + 2 * (-t)) := by positivity
            exact this.le)]
          have : (1 + 2 * t / (‖y‖ ^ 2 + 2 * -t)) * (1 + 2 * -t / ‖y‖ ^ 2) =
              1 := by
            have e1 : ‖y‖ ^ 2 + 2 * -t = ‖y‖ ^ 2 - 2 * t := by ring
            have e2 : ‖y‖ ^ 2 - 2 * t ≠ 0 := e1 ▸ a3.ne'
            rw [e1]
            field_simp
            ring
          rw [this, Real.sqrt_one, one_smul]
    · rw [area _ _ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by gcongr)),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      ring

end SourceFlow

/-! ## The second derivative in one direction -/

section SecondLine

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma second_comp {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {f : E → F} (L : E' ≃L[ℝ] E) {q : E'}
    (hf : ContDiffAt ℝ 2 f (L q)) (u v : E') :
    fderiv ℝ (fderiv ℝ (f ∘ L)) q u v =
      fderiv ℝ (fderiv ℝ f) (L q) (L u) (L v) := by
  have hg : ContDiffAt ℝ 2 (f ∘ L) q := hf.comp q L.contDiff.contDiffAt
  have h1 := (second_differential hg).clm_apply (hasFDerivAt_const v q)
  have h2 := ((second_differential hf).comp q L.hasFDerivAt).clm_apply
    (hasFDerivAt_const (L v) q)
  have h3 : (fun x => fderiv ℝ (f ∘ L) x v) =
      fun x => (fderiv ℝ f ∘ L) x (L v) := by
    funext x
    rw [L.comp_right_fderiv]
    rfl
  rw [h3] at h1
  have h4 := congrArg (fun T => T u) (h1.unique h2)
  simpa using h4

/-- **The second derivative in one direction**: for `g(t) = f(p + tu)` the
number `g''(0)` is `D²f(p)(u, u)`. -/
theorem second_in_direction {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p)
    (u : E) :
    HasDerivAt (fun t : ℝ => deriv (fun s : ℝ => f (p + s • u)) t)
      (fderiv ℝ (fderiv ℝ f) p u u) 0 := by
  have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p + s • u) u t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const u).const_add p
  have hc : Tendsto (fun t : ℝ => p + t • u) (𝓝 0) (𝓝 p) := by
    simpa using (hl 0).continuousAt.tendsto
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, deriv (fun s : ℝ => f (p + s • u)) t =
      fderiv ℝ f (p + t • u) u := by
    filter_upwards [hc.eventually (hf.eventually (by simp))] with t ht
    exact (along_curve (γ := fun s : ℝ => p + s • u)
      (ht.differentiableAt two_ne_zero).hasFDerivAt (hl t)).deriv
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p)
      (p + (0:ℝ) • u) := by
    rw [zero_smul, add_zero]
    exact second_differential hf
  have h3 : HasDerivAt (fun t : ℝ => fderiv ℝ f (p + t • u))
      (fderiv ℝ (fderiv ℝ f) p u) 0 :=
    HasFDerivAt.comp_hasDerivAt (0:ℝ) (f := fun t : ℝ => p + t • u) h2 (hl 0)
  have h4 : HasDerivAt (fun t : ℝ => fderiv ℝ f (p + t • u) u)
      (fderiv ℝ (fderiv ℝ f) p u u) 0 := by
    simpa using h3.clm_apply (hasDerivAt_const (0:ℝ) u)
  exact h4.congr_of_eventuallyEq h1

end SecondLine

/-! ## The Laplacian -/

section Laplacian

open MeasureTheory Metric InnerProductSpace Laplacian
open scoped RealInnerProductSpace Gradient Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- The passage from a linear form to its vector, as a linear map. -/
private noncomputable def riesz (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (E →L[ℝ] ℝ) ≃L[ℝ] E :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun φ => (toDual ℝ E).symm φ
      invFun := fun x => toDual ℝ E x
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c a => by simp
      left_inv := fun a => by simp
      right_inv := fun a => by simp }

private lemma riesz_inner (φ : E →L[ℝ] ℝ) (w : E) : ⟪riesz E φ, w⟫ = φ w :=
  toDual_symm_apply

private lemma gradient_eq (f : E → ℝ) : ∇ f = riesz E ∘ fderiv ℝ f := rfl

private lemma gradient_fderiv (f : E → ℝ) (p u w : E) :
    ⟪fderiv ℝ (∇ f) p u, w⟫ = fderiv ℝ (fderiv ℝ f) p u w := by
  rw [gradient_eq, (riesz E).comp_fderiv]
  exact riesz_inner _ _

/-- **The Laplacian is the divergence of the gradient**, the trace of the
second differential. Mathlib defines `Δ f` without coordinates, as the sum of
the second derivatives along an orthonormal basis. -/
theorem laplacian_is_divergence (f : E → ℝ) (p : E) :
    Δ f p = divergence (∇ f) p := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) p]
  unfold divergence
  rw [LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply, real_inner_comm]
  exact (gradient_fderiv f p _ _).symm

/-- In coordinates `Δf = ∑ ∂²f/∂xᵢ²`, the trace of the Hessian matrix. -/
theorem laplacian_coordinates {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f p) :
    Δ f p = (hessian (fun x => f (WithLp.toLp 2 x)) (WithLp.ofLp p)).trace ∧
    Δ f p = ∑ i, ∂[i] (∂[i] fun x => f (WithLp.toLp 2 x))
      (WithLp.ofLp p) := by
  suffices h : Δ f p =
      ∑ i, ∂[i] (∂[i] fun x => f (WithLp.toLp 2 x)) (WithLp.ofLp p) from
    ⟨h, h⟩
  set L := (EuclideanSpace.equiv (Fin n) ℝ).symm with hL
  have hf' : ContDiffAt ℝ 2 f (L (WithLp.ofLp p)) := hf
  have hg : ContDiffAt ℝ 2 (f ∘ L) (WithLp.ofLp p) :=
    hf'.comp _ L.contDiff.contDiffAt
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)) p]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (second_partial hg i i).symm
  rw [second_comp L hf', iteratedFDeriv_two_apply]
  simp only [cons_val_zero, cons_val_one, cons_val_fin_one,
    EuclideanSpace.basisFun_apply]
  rfl

/-- **At a maximum the Laplacian is `≤ 0`**, at a minimum it is `≥ 0`: along
every line through the point the second derivative has this sign. -/
theorem laplacian_at_extremum {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 2 f p) :
    (IsLocalMax f p → Δ f p ≤ 0) ∧ (IsLocalMin f p → 0 ≤ Δ f p) := by
  have key : ∀ g : E → ℝ, ContDiffAt ℝ 2 g p → IsLocalMax g p →
      Δ g p ≤ 0 := by
    intro g hg hmax
    rw [congrFun (laplacian_eq_iteratedFDeriv_stdOrthonormalBasis g) p]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [iteratedFDeriv_two_apply]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one]
    set u := stdOrthonormalBasis ℝ E i
    by_contra hpos
    push Not at hpos
    have h1 := second_in_direction hg u
    have hl : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p + s • u) u t := fun t => by
      simpa using ((hasDerivAt_id t).smul_const u).const_add p
    have hc : Tendsto (fun t : ℝ => p + t • u) (𝓝 0) (𝓝 p) := by
      simpa using (hl 0).continuousAt.tendsto
    have h2 : IsLocalMax (fun s : ℝ => g (p + s • u)) 0 := by
      have := hc.eventually hmax
      simpa [IsLocalMax, IsMaxFilter] using this
    have h3 := h2.deriv_eq_zero
    have h4 : ContinuousAt (fun s : ℝ => g (p + s • u)) 0 := by
      refine ContinuousAt.comp (g := g) ?_ (hl 0).continuousAt
      simpa using hg.continuousAt
    have h5 := isLocalMin_of_deriv_deriv_pos (by rw [h1.deriv]; exact hpos)
      h3 h4
    have h6 : ∀ᶠ s : ℝ in 𝓝 0, g (p + s • u) = g (p + (0:ℝ) • u) := by
      filter_upwards [h2, h5] with s a b using le_antisymm a b
    have h7 : (fun t : ℝ => deriv (fun s : ℝ => g (p + s • u)) t) =ᶠ[𝓝 0]
        fun _ => 0 := by
      have := h6.eventually_nhds
      filter_upwards [this] with t ht
      have e : (fun s : ℝ => g (p + s • u)) =ᶠ[𝓝 t]
          fun _ => g (p + (0:ℝ) • u) := ht
      rw [e.deriv_eq, deriv_const]
    have h8 := (h1.congr_of_eventuallyEq h7.symm).unique
      (hasDerivAt_const (0:ℝ) (0:ℝ))
    exact hpos.ne' h8
  refine ⟨key f hf, fun h => ?_⟩
  have h1 := key (-f) hf.neg h.neg
  rw [laplacian_neg] at h1
  simpa using h1

/-- **A function of the distance.** For `f(x) = g(‖x‖)` in a Euclidean space
of dimension `n`, outside the origin, `∇f = g'(r)/r x` and
`Δf = g''(r) + (n - 1) g'(r)/r`. -/
theorem laplacian_radial {g g' : ℝ → ℝ} {g'' : ℝ} {x : E} (hx : x ≠ 0)
    (hg : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt g (g' r) r)
    (hg' : HasDerivAt g' g'' ‖x‖) :
    ∇ (fun y : E => g ‖y‖) x = (g' ‖x‖ / ‖x‖) • x ∧
    Δ (fun y : E => g ‖y‖) x =
      g'' + (Module.finrank ℝ E - 1) * g' ‖x‖ / ‖x‖ := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have key : ∀ᶠ y in 𝓝 x, ∇ (fun y : E => g ‖y‖) y =
      (g' ‖y‖ / ‖y‖) • y := by
    have hc : Tendsto (fun y : E => ‖y‖) (𝓝 x) (𝓝 ‖x‖) :=
      continuous_norm.tendsto x
    filter_upwards [hc.eventually hg, isOpen_ne.mem_nhds hx] with y hy hy0
    refine ((gradient_definition _ _ _).1 fun w => ?_).symm
    have h1 := hy.comp_hasFDerivAt y (norm_differential hy0)
    have h2 : fderiv ℝ (fun y : E => g ‖y‖) y =
        g' ‖y‖ • ‖y‖⁻¹ • innerSL ℝ y := h1.fderiv
    rw [h2, real_inner_smul_left]
    simp
    ring
  refine ⟨key.self_of_nhds, ?_⟩
  rw [laplacian_is_divergence]
  have h3 : divergence (∇ fun y : E => g ‖y‖) x =
      divergence (fun y : E => (g' ‖y‖ / ‖y‖) • y) x := by
    unfold divergence
    rw [Filter.EventuallyEq.fderiv_eq key]
  have h4 : HasDerivAt (fun r => g' r / r)
      ((g'' * ‖x‖ - g' ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    hg'.div (hasDerivAt_id _) hn
  rw [h3, (divergence_radial hx).1 _ _ h4]
  field_simp
  ring

/-- **Two potentials.** Outside the origin `Δ ln r = 0` in the plane and
`Δ(1/r) = 0` in the space of dimension `3`; in the plane `Δ(1/r) = 1/r³`. The
gradients are `x/r²` and `-x/r³`. -/
theorem laplacian_potentials {x : E} (hx : x ≠ 0) :
    ∇ (fun y : E => Real.log ‖y‖) x = (‖x‖ ^ 2)⁻¹ • x ∧
    ∇ (fun y : E => ‖y‖⁻¹) x = -(‖x‖ ^ 3)⁻¹ • x ∧
    (Module.finrank ℝ E = 2 → Δ (fun y : E => Real.log ‖y‖) x = 0) ∧
    (Module.finrank ℝ E = 3 → Δ (fun y : E => ‖y‖⁻¹) x = 0) ∧
    (Module.finrank ℝ E = 2 → Δ (fun y : E => ‖y‖⁻¹) x = 1 / ‖x‖ ^ 3) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have a1 : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt Real.log r⁻¹ r := by
    filter_upwards [isOpen_ne.mem_nhds hn] with r hr
    exact Real.hasDerivAt_log hr
  have a2 : HasDerivAt (fun r : ℝ => r⁻¹) (-(‖x‖ ^ 2)⁻¹) ‖x‖ :=
    hasDerivAt_inv hn
  have b1 : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt (fun r : ℝ => r⁻¹) (-(r ^ 2)⁻¹) r := by
    filter_upwards [isOpen_ne.mem_nhds hn] with r hr
    exact hasDerivAt_inv hr
  have b2 : HasDerivAt (fun r : ℝ => -(r ^ 2)⁻¹) (2 / ‖x‖ ^ 3) ‖x‖ := by
    have := ((hasDerivAt_pow 2 ‖x‖).inv (pow_ne_zero 2 hn)).neg
    refine this.congr_deriv ?_
    field_simp
    push_cast
    ring
  obtain ⟨c1, c2⟩ := laplacian_radial hx a1 a2
  obtain ⟨d1, d2⟩ := laplacian_radial hx b1 b2
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [c1]; congr 1; field_simp
  · rw [d1]; congr 1; field_simp
  · rw [c2, h]; field_simp; norm_num
  · rw [d2, h]; field_simp; norm_num
  · rw [d2, h]; field_simp; norm_num

variable [MeasurableSpace E] [BorelSpace E]

/-- **The mean over all directions.** The mean over the unit sphere of the
second derivatives `D²f(p)(u, u)` is `Δf(p)/n`. -/
theorem laplacian_mean [Nontrivial E] (f : E → ℝ) (p : E) :
    ⨍ u : sphere (0:E) 1, fderiv ℝ (fderiv ℝ f) p (u:E) (u:E)
      ∂(volume : Measure E).toSphere = Δ f p / Module.finrank ℝ E := by
  rw [laplacian_is_divergence]
  have h := IntroMatrices.mean_stretch (fderiv ℝ (∇ f) p : E →ₗ[ℝ] E)
  refine Eq.trans ?_ h
  congr 1
  funext u
  exact (gradient_fderiv f p u u).symm

/-- The mirror `u ↦ -u` of the unit sphere keeps its areas. -/
private lemma sphere_neg (g : E → ℝ) :
    ∫ u : sphere (0:E) 1, g (-(u:E)) ∂(volume : Measure E).toSphere =
      ∫ u : sphere (0:E) 1, g u ∂(volume : Measure E).toSphere := by
  let φ : sphere (0:E) 1 ≃ₜ sphere (0:E) 1 := Homeomorph.neg _
  have hφ : MeasurePreserving φ (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
    refine ⟨φ.measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply φ.measurable hs, Measure.toSphere_apply' _ hs,
      Measure.toSphere_apply' _ (φ.measurable hs)]
    congr 1
    have h1 : Set.Ioo (0:ℝ) 1 • ((↑) '' (φ ⁻¹' s) : Set E) =
        -(Set.Ioo (0:ℝ) 1 • ((↑) '' s : Set E)) := by
      ext y
      constructor
      · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨r, hr, _, ⟨φ u, hu, rfl⟩, by simp [φ]⟩
      · rintro ⟨r, hr, _, ⟨u, hu, rfl⟩, h⟩
        refine ⟨r, hr, _, ⟨φ u, by simpa [φ] using hu, rfl⟩, ?_⟩
        simp only [φ, Homeomorph.coe_neg, coe_neg_sphere, smul_neg] at h ⊢
        rw [h, neg_neg]
    rw [h1, Measure.measure_neg]
  exact hφ.integral_comp φ.measurableEmbedding fun u => g u

/-- **The Laplacian compares a value with its neighbours.** The mean of `f`
over the sphere with the centre `p` and the radius `ρ` is
`f(p) + ρ²/(2n) Δf(p) + o(ρ²)`. -/
theorem laplacian_sphere_mean [Nontrivial E] {f : E → ℝ} {p : E}
    (hf : ContDiffAt ℝ 2 f p) :
    (fun ρ : ℝ => (⨍ u : sphere (0:E) 1, f (p + ρ • (u:E))
        ∂(volume : Measure E).toSphere) -
      (f p + ρ ^ 2 / (2 * Module.finrank ℝ E) * Δ f p)) =o[𝓝 0]
        fun ρ => ρ ^ 2 := by
  set σ := (volume : Measure E).toSphere with hσ
  have hne : NeZero σ := ⟨Measure.toSphere_ne_zero _⟩
  set ν := (σ Set.univ)⁻¹ • σ with hν
  have hν1 : IsProbabilityMeasure ν := inferInstance
  have hint : ∀ {g : sphere (0:E) 1 → ℝ}, Continuous g → Integrable g ν :=
    fun hg => hg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set A := fderiv ℝ f p with hA
  set B := fderiv ℝ (fderiv ℝ f) p with hB
  -- the linear term has the mean `0`
  have hlin : ∫ u : sphere (0:E) 1, A (u:E) ∂ν = 0 := by
    have h1 := sphere_neg (E := E) fun u => A u
    simp only [map_neg, integral_neg] at h1
    rw [hν, integral_smul_measure]
    have h2 : ∫ u : sphere (0:E) 1, A (u:E) ∂σ = 0 := by linarith
    rw [h2, smul_zero]
  -- the quadratic term has the mean `Δf(p)/n`
  have hquad : ∫ u : sphere (0:E) 1, B (u:E) (u:E) ∂ν =
      Δ f p / Module.finrank ℝ E := laplacian_mean f p
  rw [isLittleO_iff]
  intro ε hε
  have h1 := isLittleO_iff.1 (taylor_two hf) hε
  have h2 : ∀ᶠ h in 𝓝 (0:E), ContinuousAt f (p + h) := by
    have hc : Continuous fun h : E => p + h := by fun_prop
    have ht : Tendsto (fun h : E => p + h) (𝓝 0) (𝓝 p) := by
      simpa using hc.tendsto 0
    refine ht.eventually (p := fun y => ContinuousAt f y) ?_
    exact (hf.eventually (by simp)).mono fun y hy => hy.continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hδ] with ρ hρ
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at hρ
  have hu : ∀ u : sphere (0:E) 1, ‖ρ • (u:E)‖ = |ρ| := fun u => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs]
  have hmem : ∀ u : sphere (0:E) 1, ρ • (u:E) ∈ Metric.ball (0:E) δ :=
    fun u => by rw [mem_ball_zero_iff, hu]; exact hρ
  have c1 : Continuous fun u : sphere (0:E) 1 => f (p + ρ • (u:E)) := by
    refine continuous_iff_continuousAt.2 fun u => ?_
    refine ContinuousAt.comp (g := f) (hball _ (hmem u)).2 ?_
    fun_prop
  have c2 : Continuous fun u : sphere (0:E) 1 => A (u:E) := by fun_prop
  have c3 : Continuous fun u : sphere (0:E) 1 => B (u:E) (u:E) := by fun_prop
  have h3 : (∫ u : sphere (0:E) 1, f (p + ρ • (u:E)) ∂ν) -
      (f p + ρ ^ 2 / (2 * Module.finrank ℝ E) * Δ f p) =
      ∫ u : sphere (0:E) 1, (f (p + ρ • (u:E)) -
        (f p + ρ * A (u:E) + ρ ^ 2 / 2 * B (u:E) (u:E))) ∂ν := by
    rw [integral_sub (hint c1) (hint (by fun_prop)),
      integral_add (hint (by fun_prop)) (hint (by fun_prop)),
      integral_add (hint (by fun_prop)) (hint (by fun_prop)),
      integral_const_mul, integral_const_mul, hlin, hquad]
    simp
    ring
  have h4 : ∀ u : sphere (0:E) 1, ‖f (p + ρ • (u:E)) -
      (f p + ρ * A (u:E) + ρ ^ 2 / 2 * B (u:E) (u:E))‖ ≤ ε * ρ ^ 2 := by
    intro u
    have h5 := (hball _ (hmem u)).1
    rw [hu, norm_pow, norm_abs_eq_norm, Real.norm_eq_abs ρ, sq_abs] at h5
    refine le_trans (le_of_eq ?_) h5
    congr 1
    simp
    ring
  change ‖(∫ u : sphere (0:E) 1, f (p + ρ • (u:E)) ∂ν) - _‖ ≤ _
  rw [h3]
  have h6 := norm_integral_le_of_norm_le_const (μ := ν)
    (Eventually.of_forall h4)
  simpa using h6

end Laplacian

section LaplacianExample

open InnerProductSpace Laplacian
open scoped Real

/-- **The valley once more.** For `f = x³ - 3x + y²` the Laplacian is
`6x + 2`: `8` at the minimum `(1, 0)` and `-4` at the saddle `(-1, 0)`. The
mean of `f` over the circle with the centre `(1, 0)` and the radius `ρ` is
`-2 + 2ρ²`, for every `ρ`. -/
theorem laplacian_example {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ∀ q, f q = q 0 ^ 3 - 3 * q 0 + q 1 ^ 2) :
    (∀ q, Δ f q = 6 * q 0 + 2) ∧
    ∀ ρ : ℝ, (2 * π)⁻¹ * ∫ t in (0:ℝ)..2 * π,
      f !₂[1 + ρ * Real.cos t, ρ * Real.sin t] = -2 + 2 * ρ ^ 2 := by
  have hf' : f = fun q => q 0 ^ 3 - 3 * q 0 + q 1 ^ 2 := funext hf
  refine ⟨fun q => ?_, fun ρ => ?_⟩
  · have hc : ContDiffAt ℝ 2 f q := by rw [hf']; fun_prop
    rw [(laplacian_coordinates hc).1]
    have h := (valley_and_pass
      (f := fun x : Fin 2 → ℝ => f (WithLp.toLp 2 x))
      (fun q => by rw [hf])).1 (WithLp.ofLp q)
    rw [h.2.2]
    simp [Matrix.trace_fin_two]
  · have h1 : ∀ t : ℝ, f !₂[1 + ρ * Real.cos t, ρ * Real.sin t] =
        -2 + ρ ^ 2 + 2 * ρ ^ 2 * Real.cos t ^ 2 + ρ ^ 3 * Real.cos t ^ 3 := by
      intro t
      rw [hf]
      simp
      have := Real.sin_sq_add_cos_sq t
      linear_combination ρ ^ 2 * this
    simp_rw [h1]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos_sq,
      integral_cos_pow_three]
    · simp
      field_simp
      ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

end LaplacianExample

/-! ## The exercises -/

section Exercises

/-- **Exercise 1.** `f = x²y` at `(1, 2)`: the gradient is `(4, 1)`, the
derivative along `(3/5, 4/5)` is `16/5`; the largest derivative along a unit
vector is `√17 = 4.123…`, along `(4, 1)/√17` and along no other. -/
theorem ex_direction {f : (Fin 2 → ℝ) → ℝ} (hf : ∀ q, f q = q 0 ^ 2 * q 1) :
    ∂[0] f ![1, 2] = 4 ∧ ∂[1] f ![1, 2] = 1 ∧
    HasLineDerivAt ℝ f (16 / 5) ![1, 2] ![3 / 5, 4 / 5] ∧
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      HasLineDerivAt ℝ f (4 * a + b) ![1, 2] ![a, b] ∧
      4 * a + b ≤ √17 ∧
      (4 * a + b = √17 ↔ a = 4 / √17 ∧ b = 1 / √17)) ∧
    4.1231 < √17 ∧ √17 < 4.1232 := by
  have hf' : f = fun q => q 0 ^ 2 * q 1 := funext hf
  have hd : DifferentiableAt ℝ f ![1, 2] := by rw [hf']; fun_prop
  have h0 : ∂[0] f ![1, 2] = 4 := by
    rw [(partial_example hf _).1]; norm_num
  have h1 : ∂[1] f ![1, 2] = 1 := by
    rw [(partial_example hf _).2]; norm_num
  have h2 : ∀ a b : ℝ, HasLineDerivAt ℝ f (4 * a + b) ![1, 2] ![a, b] := by
    intro a b
    have h := hd.hasFDerivAt.hasLineDerivAt ![a, b]
    rw [differential_by_partials hd, Fin.sum_univ_two, h0, h1] at h
    simpa using h
  have hs : √17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √17 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨h0, h1, ?_, fun a b hab => ⟨h2 a b, ?_, ?_⟩, ?_, ?_⟩
  · convert h2 (3 / 5) (4 / 5) using 1
    norm_num
  · refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (a - 4 * b)]
  · constructor
    · intro h
      have h3 : (a - 4 * b) ^ 2 = 0 := by
        have : (4 * a + b) ^ 2 = 17 := by rw [h, hs]
        nlinarith
      have h4 : a = 4 * b := by
        have := pow_eq_zero_iff (two_ne_zero) |>.1 h3
        linarith
      have h5 : 17 * b = √17 := by rw [h4] at h; linarith
      have h6 : b = 1 / √17 := by
        rw [eq_div_iff hs0.ne']
        nlinarith
      exact ⟨by rw [h4, h6]; ring, h6⟩
    · rintro ⟨rfl, rfl⟩
      field_simp
      rw [hs]; norm_num
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

open scoped RealInnerProductSpace in
/-- **Exercise 2.** The inversion `x ↦ x/‖x‖²` in the unit sphere: near
`x ≠ 0` it is the mirror `h ↦ h - 2⟨x, h⟩x/‖x‖²` in the plane perpendicular
to `x`, followed by the scaling by `1/‖x‖²`; its determinant is
`-1/‖x‖²ⁿ`. -/
theorem ex_inversion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => (‖y‖ ^ 2)⁻¹ • y)
      ((‖x‖ ^ 2)⁻¹ • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)) x ∧
    (∀ h, (ℝ ∙ x)ᗮ.reflection h = h - (2 * ⟪x, h⟫ / ‖x‖ ^ 2) • x) ∧
    (fderiv ℝ (fun y : E => (‖y‖ ^ 2)⁻¹ • y) x).det =
      -((‖x‖ ^ 2)⁻¹ ^ Module.finrank ℝ E) := by
  have h1 : HasFDerivAt (fun y : E => (‖y‖ ^ 2)⁻¹ • y)
      ((‖x‖ ^ 2)⁻¹ • ((ℝ ∙ x)ᗮ.reflection : E →L[ℝ] E)) x := by
    have h := EuclideanGeometry.hasFDerivAt_inversion (c := (0:E)) (R := 1) hx
    have e : EuclideanGeometry.inversion (0:E) 1 =
        fun y : E => (‖y‖ ^ 2)⁻¹ • y := by
      funext y
      simp [EuclideanGeometry.inversion]
    rw [e] at h
    refine h.congr_fderiv ?_
    simp
  refine ⟨h1, fun h => ?_, ?_⟩
  · have h2 : (2:ℕ) • (⟪x, h⟫ / ‖x‖ ^ 2) • x =
        (2 * ⟪x, h⟫ / ‖x‖ ^ 2) • x := by
      rw [two_nsmul, ← add_smul]
      congr 1
      ring
    rw [Submodule.reflection_orthogonal_apply,
      Submodule.reflection_singleton_apply]
    simp only [RCLike.ofReal_real_eq_id, id]
    rw [neg_sub, h2]
  · rw [h1.fderiv]
    have h2 : LinearMap.det ((ℝ ∙ x)ᗮ.reflection.toLinearMap) = -1 := by
      rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton hx, pow_one]
    change LinearMap.det ((‖x‖ ^ 2)⁻¹ • (ℝ ∙ x)ᗮ.reflection.toLinearMap) = _
    rw [LinearMap.det_smul, h2]
    ring

/-- **Exercise 3.** The rotating frame: `t = t'`, `φ = φ' + ωt'`. Then
`∂/∂t' = ∂/∂t + ω ∂/∂φ` and `∂/∂φ' = ∂/∂φ`. The coordinate `t` did not change,
and yet the derivative by it did. -/
theorem ex_rotating {f : (Fin 2 → ℝ) → ℝ} {ω t φ : ℝ}
    (hf : DifferentiableAt ℝ f ![t, φ + ω * t]) :
    ∂[0] (fun q => f ![q 0, q 1 + ω * q 0]) ![t, φ] =
      ∂[0] f ![t, φ + ω * t] + ω * ∂[1] f ![t, φ + ω * t] ∧
    ∂[1] (fun q => f ![q 0, q 1 + ω * q 0]) ![t, φ] =
      ∂[1] f ![t, φ + ω * t] := by
  have hψ : HasJacobian (fun q : Fin 2 → ℝ => ![q 0, q 1 + ω * q 0])
      !![1, 0; ω, 1] ![t, φ] := by
    have h1 := (LinearMap.toContinuousLinearMap
      (!![1, 0; ω, 1] : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin).hasFDerivAt
        (x := ![t, φ])
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    change _ = !![1, 0; ω, 1] *ᵥ q
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, add_comm]
  have key := new_coordinates (f := f)
    (ψ := fun q : Fin 2 → ℝ => ![q 0, q 1 + ω * q 0]) (by simpa using hf) hψ
  have a := key 0
  have b := key 1
  simp only [Fin.sum_univ_two] at a b
  constructor
  · refine a.trans ?_
    simp
  · refine b.trans ?_
    simp

/-- **Exercise 4.** `f = x² + y²(1 + x)³` has one critical point, the origin,
and a strict local minimum there; still the origin is not the lowest point:
`f(0, 0) = 0` and `f(-2, 3) = -5`. -/
theorem ex_one_valley {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ q, f q = q 0 ^ 2 + q 1 ^ 2 * (1 + q 0) ^ 3) :
    (∀ q, ∂[0] f q = 0 ∧ ∂[1] f q = 0 ↔ q = 0) ∧
    hessian f 0 = !![2, 0; 0, 2] ∧ (∀ᶠ q in 𝓝[≠] 0, f 0 < f q) ∧
    f 0 = 0 ∧ f ![-2, 3] = -5 := by
  have hf' : f = fun q => q 0 ^ 2 + q 1 ^ 2 * (1 + q 0) ^ 3 := funext hf
  have h0 : ∂[0] f = fun q => 2 * q 0 + 3 * q 1 ^ 2 * (1 + q 0) ^ 2 := by
    funext q
    have h : HasDerivAt (fun t : ℝ => t ^ 2 + q 1 ^ 2 * (1 + t) ^ 3)
        (2 * q 0 + 3 * q 1 ^ 2 * (1 + q 0) ^ 2) (q 0) := by
      have h1 := (hasDerivAt_pow 2 (q 0)).add
        ((((hasDerivAt_id (q 0)).const_add 1).pow 3).const_mul (q 1 ^ 2))
      refine h1.congr_deriv ?_
      simp
      ring
    refine Eq.trans ?_ h.deriv
    simp [partialD, hf]
  have h1 : ∂[1] f = fun q => 2 * q 1 * (1 + q 0) ^ 3 := by
    funext q
    have h : HasDerivAt (fun t : ℝ => q 0 ^ 2 + t ^ 2 * (1 + q 0) ^ 3)
        (2 * q 1 * (1 + q 0) ^ 3) (q 1) := by
      simpa using ((hasDerivAt_pow 2 (q 1)).mul_const
        ((1 + q 0) ^ 3)).const_add (q 0 ^ 2)
    refine Eq.trans ?_ h.deriv
    simp [partialD, hf]
  have hH : hessian f 0 = !![2, 0; 0, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hessian, of_apply, Fin.zero_eta, Fin.mk_one, h0, h1,
        cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] <;>
      simp [partialD]
  have hc : ContDiffAt ℝ 2 f 0 := by rw [hf']; fun_prop
  refine ⟨fun q => ?_, hH, ?_, by simp [hf], by rw [hf]; norm_num⟩
  · rw [h0, h1]
    constructor
    · rintro ⟨a, b⟩
      simp only at a b
      have hb : q 1 = 0 := by
        rcases mul_eq_zero.1 b with h | h
        · linarith
        · have h2 : 1 + q 0 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h
          rw [h2] at a
          have : q 0 = -1 := by linarith
          rw [this] at a
          norm_num at a
      have ha : q 0 = 0 := by rw [hb] at a; linarith
      ext i
      fin_cases i
      exacts [ha, hb]
    · rintro rfl
      simp
  · refine (test_two (a := 2) (b := 0) (d := 2) hc ?_ ?_ hH).1 (by norm_num)
    · rw [h0]; simp
    · rw [h1]; simp

/-- **On a line one valley is the lowest point.** If a differentiable
function of one variable has only one critical point, and a strict local
minimum there, then its value there is the smallest one: a way down would
first have to pass over a peak. In the plane this is false (Exercise 4). -/
theorem one_valley_on_line {f : ℝ → ℝ} {a : ℝ} (hf : Differentiable ℝ f)
    (h1 : ∀ x, deriv f x = 0 → x = a) (h2 : ∀ᶠ x in 𝓝[≠] a, f a < f x)
    {x : ℝ} (hx : x ≠ a) : f a < f x := by
  by_contra h
  push Not at h
  obtain ⟨y, hy, hy1, hy2⟩ : ∃ y, f a < f y ∧ min a x < y ∧ y < max a x := by
    rcases lt_or_gt_of_ne hx with h3 | h3
    · have e1 : ∀ᶠ y in 𝓝[<] a, f a < f y :=
        h2.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
      obtain ⟨y, e2, e3⟩ := (e1.and (Ioo_mem_nhdsLT h3)).exists
      exact ⟨y, e2, by simpa [min_eq_right h3.le] using e3.1,
        by simpa [max_eq_left h3.le] using e3.2⟩
    · have e1 : ∀ᶠ y in 𝓝[>] a, f a < f y :=
        h2.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
      obtain ⟨y, e2, e3⟩ := (e1.and (Ioo_mem_nhdsGT h3)).exists
      exact ⟨y, e2, by simpa [min_eq_left h3.le] using e3.1,
        by simpa [max_eq_right h3.le] using e3.2⟩
  obtain ⟨c, hc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (min_le_max (a := a) (b := x)))
    hf.continuous.continuousOn
  have h3 : f a < f c := hy.trans_le (hmax ⟨hy1.le, hy2.le⟩)
  have h4 : c ≠ a := by rintro rfl; exact lt_irrefl _ h3
  have h5 : c ≠ x := by rintro rfl; exact absurd h3 (not_lt.2 h)
  have h6 : min a x < c ∧ c < max a x := by
    refine ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩
    · rcases min_choice a x with e | e <;> rw [e]
      exacts [h4.symm, h5.symm]
    · rcases max_choice a x with e | e <;> rw [e]
      exacts [h4, h5]
  exact h4 (h1 c (hmax.isLocalMax (Icc_mem_nhds h6.1 h6.2)).deriv_eq_zero)

/-- **Exercise 5.** The pendulum with friction, `x' = y`,
`y' = -sin x - cy`: the divergence is `-c` at every point, so in the time `t`
every area is multiplied by `exp(-ct)`. For `c = 0.2` and `t = 10` this is
`0.1353`. -/
theorem ex_pendulum (c : ℝ) :
    (∀ q, divergence (fun q : Fin 2 → ℝ =>
      ![q 1, -Real.sin (q 0) - c * q 1]) q = -c) ∧
    (∀ Φ : ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ,
      ContDiff ℝ 2 (fun q : ℝ × (Fin 2 → ℝ) => Φ q.1 q.2) →
      (∀ q, Φ 0 q = q) →
      (∀ t q, HasDerivAt (fun s => Φ s q)
        ![Φ t q 1, -Real.sin (Φ t q 0) - c * Φ t q 1] t) →
      ∀ t q, (fderiv ℝ (Φ t) q).det = Real.exp (-(c * t))) ∧
    |Real.exp (-(0.2 * 10)) - 0.1353| < 0.0001 := by
  have h1 : ∀ q, divergence (fun q : Fin 2 → ℝ =>
      ![q 1, -Real.sin (q 0) - c * q 1]) q = -c := by
    intro q
    have h : HasJacobian (fun q : Fin 2 → ℝ =>
        ![q 1, -Real.sin (q 0) - c * q 1])
        !![0, 1; -Real.cos (q 0), -c] q := by
      refine jacobian_of_partials ?_ fun i j => ?_
      · rw [differentiableAt_pi]
        intro i
        fin_cases i <;> simp <;> fun_prop
      · fin_cases i <;> fin_cases j <;> simp
        · exact hasDerivAt_const _ _
        · exact hasDerivAt_id _
        · simpa using
            ((Real.hasDerivAt_sin (q 0)).neg).sub_const (c * q 1)
        · simpa using
            ((hasDerivAt_id (q 1)).const_mul c).const_sub (-Real.sin (q 0))
    rw [(divergence_coordinates h).1]
    simp [Matrix.trace_fin_two]
  refine ⟨h1, fun Φ hΦ h0 hflow t q => ?_, ?_⟩
  · have hv : ContDiff ℝ 1 (fun q : Fin 2 → ℝ =>
        ![q 1, -Real.sin (q 0) - c * q 1]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i <;> simp <;> fun_prop
    rw [flow_formula hΦ hv h0 hflow]
    simp only [h1]
    simp
    ring
  · have h2 := Real.exp_one_gt_d9
    have h3 := Real.exp_one_lt_d9
    have h4 : Real.exp (-(0.2 * 10)) = (Real.exp 1 ^ 2)⁻¹ := by
      rw [← Real.exp_natCast_mul, ← Real.exp_neg]
      norm_num
    rw [h4, abs_lt]
    have h5 : 7.38 < Real.exp 1 ^ 2 := by nlinarith
    constructor
    · have : (0.1353 - 0.0001 : ℝ) < (Real.exp 1 ^ 2)⁻¹ := by
        rw [lt_inv_comm₀ (by norm_num) (by positivity)]
        nlinarith
      linarith
    · have : (Real.exp 1 ^ 2)⁻¹ < 0.1353 + 0.0001 := by
        rw [inv_lt_comm₀ (by positivity) (by norm_num)]
        nlinarith
      linarith

open InnerProductSpace Laplacian in
/-- **Exercise 6.** In a Euclidean space of dimension `n`, outside the
origin, `Δ(rᵏ) = k(k + n - 2) rᵏ⁻²` for every real `k`; this is `0` for
`k = 0` and for `k = 2 - n`, and for no other `k`. -/
theorem ex_power_laplacian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {x : E} (hx : x ≠ 0)
    (k : ℝ) :
    Δ (fun y : E => ‖y‖ ^ k) x =
      k * (k + Module.finrank ℝ E - 2) * ‖x‖ ^ (k - 2) ∧
    (Δ (fun y : E => ‖y‖ ^ k) x = 0 ↔
      k = 0 ∨ k = 2 - Module.finrank ℝ E) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h1 : ∀ᶠ r in 𝓝 ‖x‖, HasDerivAt (fun r : ℝ => r ^ k)
      (k * r ^ (k - 1)) r := by
    filter_upwards [isOpen_ne.mem_nhds hn.ne'] with r hr
    exact Real.hasDerivAt_rpow_const (Or.inl hr)
  have h2 : HasDerivAt (fun r : ℝ => k * r ^ (k - 1))
      (k * ((k - 1) * ‖x‖ ^ (k - 1 - 1))) ‖x‖ :=
    (Real.hasDerivAt_rpow_const (Or.inl hn.ne')).const_mul k
  have h3 := (laplacian_radial hx h1 h2).2
  have h4 : ‖x‖ ^ (k - 1) = ‖x‖ ^ (k - 2) * ‖x‖ := by
    rw [← Real.rpow_add_one hn.ne']
    congr 1
    ring
  have h5 : k - 1 - 1 = k - 2 := by ring
  have h6 : Δ (fun y : E => ‖y‖ ^ k) x =
      k * (k + Module.finrank ℝ E - 2) * ‖x‖ ^ (k - 2) := by
    rw [h3, h4, h5]
    field_simp
    ring
  refine ⟨h6, ?_⟩
  have h7 : ‖x‖ ^ (k - 2) ≠ 0 := (Real.rpow_pos_of_pos hn _).ne'
  rw [h6, mul_eq_zero, or_iff_left h7, mul_eq_zero]
  constructor
  · rintro (h | h)
    exacts [Or.inl h, Or.inr (by linarith)]
  · rintro (h | h)
    exacts [Or.inl h, Or.inr (by rw [h]; ring)]

end Exercises

end IntroDifferential
