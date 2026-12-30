import SpaceLean.IntroMatrices
import SpaceLean.Hamilton

/-!
# Flows: what the motion along the lines of a field keeps, and how two flows miss each other

Lessons `qm_math_toolbox` (RP `liouville-symplectic`), `hamiltonian_quantum_transition`,
`mirrors_transport_lie_riemann`, `linear_systems_matrix_exponential` and `lyapunov_stability`.

Mathlib has the existence and the uniqueness of the solutions of `x' = X(x)`, but not the derivative
of the solution in its starting point. Here a **flow** `Φ` of a field `X` of class `C¹` on an open
set `U` of a finite-dimensional space is a family of solutions, one for every point of an open set
`W`, for the times of an interval `[0, T]` (`IsSolution`, `IsFlow`).

* **The flow exists**, near every point for a short time (`exists_local_flow`), and near every
  solution for as long as that solution lasts (`exists_flow`). It is unique (`solution_unique`),
  one-to-one (`flow_injOn`) and continuous in the time and the point together (`flow_continuousOn`).
* **The derivative in the starting point** exists and solves the linearized equation `M' = DX(Φ) M`,
  `M(0) = 1` (`flow_derivative`, `flow_linearized`); a linear equation with continuous coefficients
  has a solution on the whole interval (`linear_solution`).
* **Liouville's formula** `det M(t) = exp (∫ div X)` (`det_speed`, `det_formula`, `flow_det`), the
  volume of a region carried by the flow (`flow_volume`), which stays the same when the divergence
  is zero (`flow_keeps_volume`), and the forms that a flow keeps (`flow_keeps_form`).
* **Hamilton's equations** for a function `H` of class `C²`: the field is the one that the form `ω`
  makes of `dH` (`hamiltonField_form`); every map of the flow is symplectic and keeps the volume
  (`hamilton_flow`); the rate of a quantity is its Poisson bracket with `H` (`rate_is_bracket`,
  `conserved_iff`, `energy_conserved`); Jacobi's identity (`jacobi`), Poisson's theorem
  (`poisson_theorem`), and `[X_F, X_G] = -X_{{F, G}}` (`field_of_bracket`).
* **Recurrence.** A map that keeps the volume and carries a region of finite volume into itself
  brings almost every point of any part of it back infinitely often (`recurrence`), so a flow that
  keeps the volume has no attractors (`no_attractor`).
* **The bracket of two fields** `[X, Y] = DY X - DX Y` is the speed at which the flow of `X` drags
  `Y` (`lie_derivative`). Fields that commute with `X` are dragged into themselves (`dragged`), and
  their flows commute with the flow of `X` (`flows_commute`). In general the way for the time `ε`
  along `X`, along `Y`, back along `X` and back along `Y` does not close: it ends `ε² [X, Y]` away
  from its beginning, up to an error smaller than `ε²` (`gap`).

In the phase space `l ⊕ l → ℝ` the first half of the coordinates is `q`, the second is `p`. The
matrix `J` of the lessons is the negative of Mathlib's `Matrix.J`; `Mᵀ J M = J` says the same for
both.
-/

open Set Metric MeasureTheory Filter Topology NNReal

namespace Flows

/-! ## Solutions and flows -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curve `γ` is a solution of `x' = X(x)` on the time interval `[0, T]`, inside the set `U`. -/
structure IsSolution (X : E → E) (U : Set E) (T : ℝ) (γ : ℝ → E) : Prop where
  inside : ∀ t ∈ Icc 0 T, γ t ∈ U
  moves : ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (X (γ t)) (Icc 0 T) t

/-- `Φ` is the flow of the field `X` in `U` for the points of `W` and the times of `[0, T]`: the
point `z` starts at `Φ 0 z = z` and moves with the velocity `X` of the place where it is. -/
structure IsFlow (X : E → E) (U W : Set E) (T : ℝ) (Φ : ℝ → E → E) : Prop where
  start : ∀ z ∈ W, Φ 0 z = z
  solves : ∀ z ∈ W, IsSolution X U T fun t => Φ t z

theorem IsSolution.continuousOn {X : E → E} {U : Set E} {T : ℝ} {γ : ℝ → E}
    (h : IsSolution X U T γ) : ContinuousOn γ (Icc 0 T) :=
  fun t ht => (h.moves t ht).continuousWithinAt

theorem right_deriv {γ : ℝ → E} {v : E} {T t : ℝ} (h : HasDerivWithinAt γ v (Icc 0 T) t)
    (ht : t ∈ Ico 0 T) : HasDerivWithinAt γ v (Ici t) t :=
  h.mono_of_mem_nhdsWithin (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2)
    (Icc_subset_Icc_left ht.1))

/-- **A field that is bounded and satisfies Lipschitz's condition, with constants that do not
depend on the time, has a solution on `[0, T]` through every point.** -/
theorem exists_solution [CompleteSpace E] {f : ℝ → E → E} {T : ℝ} (hT : 0 ≤ T) {K L : ℝ≥0}
    (hK : ∀ t ∈ Icc 0 T, LipschitzWith K (f t)) (hf : ∀ x, ContinuousOn (fun t => f t x) (Icc 0 T))
    (hL : ∀ t ∈ Icc 0 T, ∀ x, ‖f t x‖ ≤ L) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt γ (f t (γ t)) (Icc 0 T) t := by
  have h : IsPicardLindelof f (tmin := 0) (tmax := T) ⟨0, le_rfl, hT⟩ x₀ (L * T.toNNReal) 0 L K :=
    { lipschitzOnWith := fun t ht => (hK t ht).lipschitzOnWith
      continuousOn := fun x _ => hf x
      norm_le := fun t ht x _ => hL t ht x
      mul_max_le := by
        simp [Real.coe_toNNReal T hT, hT] }
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

variable [FiniteDimensional ℝ E]

/-- **Cutting off.** A field of class `C¹` on an open set `U` agrees near a compact part `C` of
`U` with a field `χ X` of class `C¹` on the whole space that vanishes outside a bounded set. -/
theorem cutoff {X : E → E} {U C : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ χ : E → ℝ, (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ContDiff ℝ 1 (fun x => χ x • X x) ∧
      HasCompactSupport (fun x => χ x • X x) ∧
      ∃ δ > 0, thickening δ C ⊆ U ∧ ∀ x ∈ thickening δ C, χ x = 1 := by
  obtain ⟨δ, hδ, hCδ⟩ := hC.exists_cthickening_subset_open hU hCU
  have hδ2 : δ / 2 < δ := half_lt_self hδ
  obtain ⟨χ, h1, h2, h3, h4⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    (isOpen_thickening (δ := δ) (E := C)) (isClosed_cthickening (δ := δ / 2) (E := C))
    (cthickening_subset_thickening' hδ hδ2 C)
  have hsupp : tsupport χ ⊆ cthickening δ C := by
    rw [tsupport, h3]
    exact closure_thickening_subset_cthickening δ C
  have hK : IsCompact (cthickening δ C) := hC.cthickening
  refine ⟨χ, fun x => h2 ⟨x, rfl⟩, ?_, ?_, δ / 2, half_pos hδ, ?_, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact h1.contDiffAt.smul (hX.contDiffAt (hU.mem_nhds hx))
    · have hx' : x ∉ tsupport χ := fun h => hx (hCδ (hsupp h))
      have h0 : (fun x => χ x • X x) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with y hy
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · refine HasCompactSupport.of_support_subset_isCompact hK fun x hx => ?_
    refine hsupp (subset_tsupport χ fun h => hx ?_)
    simp [h]
  · exact (thickening_subset_cthickening _ _).trans
      ((cthickening_mono hδ2.le C).trans hCδ)
  · exact (h4 x).1 (thickening_subset_cthickening _ _ hx)

omit [FiniteDimensional ℝ E] in
/-- A `C¹` field with a bounded support is bounded and satisfies Lipschitz's condition. -/
theorem lipschitz_bounded {Y : E → E} (h1 : ContDiff ℝ 1 Y) (h2 : HasCompactSupport Y) :
    ∃ K L : ℝ≥0, LipschitzWith K Y ∧ ∀ x, ‖Y x‖ ≤ L := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h2 h1 one_ne_zero
  obtain ⟨L, hL⟩ := h2.exists_bound_of_continuous h1.continuous
  exact ⟨K, ⟨max L 0, le_max_right _ _⟩, hK, fun x => (hL x).trans (le_max_left _ _)⟩

/-- **One solution through a point.** Two solutions in `U` that start together stay together. -/
theorem solution_unique {X : E → E} {U : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) {T : ℝ}
    {γ₁ γ₂ : ℝ → E} (h1 : IsSolution X U T γ₁) (h2 : IsSolution X U T γ₂) (h0 : γ₁ 0 = γ₂ 0) :
    EqOn γ₁ γ₂ (Icc 0 T) := by
  have hC : IsCompact (γ₁ '' Icc 0 T ∪ γ₂ '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn h1.continuousOn).union
      (isCompact_Icc.image_of_continuousOn h2.continuousOn)
  have hCU : γ₁ '' Icc 0 T ∪ γ₂ '' Icc 0 T ⊆ U := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    exacts [h1.inside t ht, h2.inside t ht]
  obtain ⟨χ, -, hY, hs, δ, hδ, -, hχ⟩ := cutoff hU hX hC hCU
  obtain ⟨K, L, hK, -⟩ := lipschitz_bounded hY hs
  have e1 : ∀ t ∈ Icc 0 T, χ (γ₁ t) • X (γ₁ t) = X (γ₁ t) := fun t ht => by
    rw [hχ _ (self_subset_thickening hδ _ (Or.inl ⟨t, ht, rfl⟩)), one_smul]
  have e2 : ∀ t ∈ Icc 0 T, χ (γ₂ t) • X (γ₂ t) = X (γ₂ t) := fun t ht => by
    rw [hχ _ (self_subset_thickening hδ _ (Or.inr ⟨t, ht, rfl⟩)), one_smul]
  refine ODE_solution_unique (v := fun _ x => χ x • X x) (fun _ => hK) h1.continuousOn
    (fun t ht => ?_) h2.continuousOn (fun t ht => ?_) h0
  · rw [e1 t (Ico_subset_Icc_self ht)]
    exact right_deriv (h1.moves t (Ico_subset_Icc_self ht)) ht
  · rw [e2 t (Ico_subset_Icc_self ht)]
    exact right_deriv (h2.moves t (Ico_subset_Icc_self ht)) ht

/-- **Neighbouring solutions.** Let `γ` be a solution on `[0, T]`. From every point `z` near `γ 0`
starts a solution on the same interval `[0, T]`, and at every time its distance from `γ` is at
most `C ‖z - γ 0‖`. Near `γ` both are solutions of one field `Y` on the whole space, of class `C¹`
and with a bounded support. -/
theorem flow_near {X : E → E} {U : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) {T : ℝ}
    (hT : 0 ≤ T) {γ : ℝ → E} (hγ : IsSolution X U T γ) :
    ∃ Y : E → E, ContDiff ℝ 1 Y ∧ HasCompactSupport Y ∧
      (∀ t ∈ Icc 0 T, Y =ᶠ[𝓝 (γ t)] X) ∧
      ∃ r > 0, ∃ C ≥ 0, ∀ z ∈ ball (γ 0) r, ∃ ψ : ℝ → E, ψ 0 = z ∧ IsSolution X U T ψ ∧
        IsSolution Y univ T ψ ∧ ∀ t ∈ Icc 0 T, ‖ψ t - γ t‖ ≤ C * ‖z - γ 0‖ := by
  have hC : IsCompact (γ '' Icc 0 T) := isCompact_Icc.image_of_continuousOn hγ.continuousOn
  have hCU : γ '' Icc 0 T ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    exact hγ.inside t ht
  obtain ⟨χ, -, hY, hs, δ, hδ, hδU, hχ⟩ := cutoff hU hX hC hCU
  obtain ⟨K, L, hK, hL⟩ := lipschitz_bounded hY hs
  have hXY : ∀ x ∈ thickening δ (γ '' Icc 0 T), χ x • X x = X x := fun x hx => by
    rw [hχ x hx, one_smul]
  have hmem : ∀ t ∈ Icc 0 T, ball (γ t) δ ⊆ thickening δ (γ '' Icc 0 T) := fun t ht x hx =>
    mem_thickening_iff.2 ⟨γ t, ⟨t, ht, rfl⟩, hx⟩
  refine ⟨fun x => χ x • X x, hY, hs, fun t ht => ?_, δ * Real.exp (-(K * T)), by positivity,
    Real.exp (K * T), (Real.exp_pos _).le, fun z hz => ?_⟩
  · filter_upwards [ball_mem_nhds (γ t) hδ] with x hx using hXY x (hmem t ht hx)
  obtain ⟨ψ, h0, h1⟩ := exists_solution hT (f := fun _ x => χ x • X x) (fun _ _ => hK)
    (fun _ => continuousOn_const) (fun _ _ => hL) z
  have hψ : ContinuousOn ψ (Icc 0 T) := fun t ht => (h1 t ht).continuousWithinAt
  have hd : ∀ t ∈ Icc 0 T, dist (ψ t) (γ t) ≤ dist z (γ 0) * Real.exp (K * (t - 0)) := by
    refine dist_le_of_trajectories_ODE (v := fun _ x => χ x • X x) (fun _ => hK) hψ
      (fun t ht => right_deriv (h1 t (Ico_subset_Icc_self ht)) ht) hγ.continuousOn
      (fun t ht => ?_) (by rw [h0])
    rw [hXY _ (hmem t (Ico_subset_Icc_self ht) (mem_ball_self hδ))]
    exact right_deriv (hγ.moves t (Ico_subset_Icc_self ht)) ht
  have hd2 : ∀ t ∈ Icc 0 T, dist (ψ t) (γ t) ≤ Real.exp (K * T) * dist z (γ 0) := fun t ht => by
    refine (hd t ht).trans ?_
    rw [mul_comm, sub_zero]
    have : (K : ℝ) * t ≤ K * T := mul_le_mul_of_nonneg_left ht.2 K.2
    gcongr
  have hin : ∀ t ∈ Icc 0 T, ψ t ∈ thickening δ (γ '' Icc 0 T) := fun t ht => by
    refine hmem t ht ?_
    rw [mem_ball]
    refine (hd2 t ht).trans_lt ?_
    rw [mem_ball] at hz
    calc Real.exp (K * T) * dist z (γ 0) < Real.exp (K * T) * (δ * Real.exp (-(K * T))) := by
          gcongr
      _ = δ := by rw [Real.exp_neg]; field_simp
  refine ⟨ψ, h0, ⟨fun t ht => hδU (hin t ht), fun t ht => ?_⟩, ⟨fun _ _ => mem_univ _, h1⟩,
    fun t ht => ?_⟩
  · rw [← hXY _ (hin t ht)]
    exact h1 t ht
  · simpa [dist_eq_norm] using hd2 t ht

/-- **A linear equation has a solution on the whole interval**, also when its coefficients depend on
the time. -/
theorem linear_solution {A : ℝ → E →L[ℝ] E} {T : ℝ} (hT : 0 ≤ T) (hA : ContinuousOn A (Icc 0 T))
    (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt x (A t (x t)) (Icc 0 T) t := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T, ‖A t‖ ≤ K := by
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
    exact ⟨K.toNNReal, fun t ht => (hK t ht).trans (Real.le_coe_toNNReal K)⟩
  have hK0 : (0 : ℝ) ≤ K := K.2
  -- the identity cut off outside a large ball
  obtain ⟨χ, h01, hY, hs, δ, hδ, -, hχ⟩ := cutoff (X := fun x : E => x) isOpen_univ
    contDiffOn_id (isCompact_closedBall (0 : E) (‖x₀‖ * Real.exp (K * T))) (subset_univ _)
  obtain ⟨M, L, hM, hL⟩ := lipschitz_bounded hY hs
  obtain ⟨x, h0, h1⟩ := exists_solution hT (f := fun t x => A t (χ x • x)) (K := K * M)
    (L := K * L)
    (fun t ht => ((A t).lipschitzWith_of_opNorm_le (hK t ht)).comp hM)
    (fun x => hA.clm_apply continuousOn_const)
    (fun t ht x => (A t).le_of_opNorm_le_of_le (hK t ht) (hL x)) x₀
  refine ⟨x, h0, fun t ht => ?_⟩
  -- the solution does not leave the ball
  have hb : ‖x t‖ ≤ gronwallBound ‖x₀‖ K 0 (t - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le (f := x)
      (fun t ht => (h1 t ht).continuousWithinAt)
      (fun t ht => right_deriv (h1 t (Ico_subset_Icc_self ht)) ht) (by rw [h0])
      (fun t ht => ?_) t ht
    rw [add_zero]
    refine ((A t).le_of_opNorm_le (hK t (Ico_subset_Icc_self ht)) _).trans ?_
    gcongr
    rw [norm_smul, Real.norm_of_nonneg (h01 _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (h01 _).2
  have hin : x t ∈ closedBall (0 : E) (‖x₀‖ * Real.exp (K * T)) := by
    rw [mem_closedBall_zero_iff]
    refine hb.trans ?_
    rw [gronwallBound_ε0, sub_zero]
    have : K * t ≤ K * T := mul_le_mul_of_nonneg_left ht.2 hK0
    gcongr
  have h2 := h1 t ht
  rwa [hχ _ (self_subset_thickening hδ _ hin), one_smul] at h2

omit [FiniteDimensional ℝ E] in
/-- A `C¹` field with a bounded support is differentiable uniformly in the point. -/
theorem uniform_diff {Y : E → E} (h1 : ContDiff ℝ 1 Y) (h2 : HasCompactSupport Y) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y, ‖y - x‖ < δ → ‖Y y - Y x - fderiv ℝ Y x (y - x)‖ ≤ ε * ‖y - x‖ := by
  have hu : UniformContinuous (fderiv ℝ Y) :=
    (h2.fderiv ℝ).uniformContinuous_of_continuous (h1.continuous_fderiv one_ne_zero)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 hu ε hε
  refine ⟨δ, hδ, fun x y hxy => ?_⟩
  refine (convex_ball x δ).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fderiv ℝ Y)
    (fun z _ => (h1.differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz => ?_) (mem_ball_self hδ) (by rwa [mem_ball, dist_eq_norm])
  have := h (a := z) (b := x) hz
  rw [dist_eq_norm] at this
  exact this.le

/-- The bound of Grönwall's lemma for a function that starts at zero is linear in the error. -/
theorem gronwallBound_linear (K ε x : ℝ) :
    gronwallBound 0 K ε x = ε * gronwallBound 0 K 1 x := by
  unfold gronwallBound
  split_ifs
  · ring
  · ring

/-- **The flow has a derivative in the starting point, and the derivative solves the linearized
equation.** Let `X` be a field of class `C¹` on the open set `U` and `Φ` its flow for the points
of the open set `W` and the times of `[0, T]`. For every `z` in `W` there is a curve of linear
maps `M`, the solution of `M' = DX(Φ t z) M` with `M 0 = 1`, such that `M t` is the derivative of
`Φ t` at `z`. -/
theorem flow_derivative {X : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hW : IsOpen W) {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E} (hΦ : IsFlow X U W T Φ) {z : E}
    (hz : z ∈ W) :
    ∃ M : ℝ → E →L[ℝ] E, M 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt M ((fderiv ℝ X (Φ t z)).comp (M t)) (Icc 0 T) t) ∧
      ∀ t ∈ Icc 0 T, HasFDerivAt (Φ t) (M t) z := by
  have hγ := hΦ.solves z hz
  obtain ⟨Y, hY, hs, hYX, r, hr, C, hC, hnear⟩ := flow_near hU hX hT hγ
  -- the coefficients of the linearized equation
  have hA : ContinuousOn (fun t => fderiv ℝ Y (Φ t z)) (Icc 0 T) :=
    (hY.continuous_fderiv one_ne_zero).comp_continuousOn hγ.continuousOn
  have hAX : ∀ t ∈ Icc 0 T, fderiv ℝ Y (Φ t z) = fderiv ℝ X (Φ t z) := fun t ht =>
    (hYX t ht).fderiv_eq
  obtain ⟨M, hM0, hM⟩ := linear_solution (E := E →L[ℝ] E) hT
    (A := fun t => ContinuousLinearMap.compL ℝ E E E (fderiv ℝ Y (Φ t z)))
    ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hA)
    (ContinuousLinearMap.id ℝ E)
  refine ⟨M, hM0, fun t ht => ?_, ?_⟩
  · have := hM t ht
    rwa [ContinuousLinearMap.compL_apply, hAX t ht] at this
  -- the two constants of Grönwall's lemma
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hT⟩)
  set G := gronwallBound 0 K 1 T with hG
  have hG0 : 0 ≤ G := by
    have := gronwallBound_mono (le_refl (0:ℝ)) zero_le_one hK0 hT
    rwa [gronwallBound_x0] at this
  intro t ht
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hdiff⟩ := uniform_diff hY hs (ε := c / (C * G + 1)) (by positivity)
  have hrad : 0 < min r (δ / (C + 1)) := by positivity
  filter_upwards [hW.mem_nhds hz, ball_mem_nhds z hrad] with y hyW hy
  rw [mem_ball, dist_eq_norm, lt_min_iff] at hy
  -- the neighbouring solution is the flow
  have hstart : Φ 0 z = z := hΦ.start z hz
  rw [hstart] at hnear
  obtain ⟨ψ, h0, h1, h2, h3⟩ := hnear y (by rw [mem_ball, dist_eq_norm]; exact hy.1)
  have hψ : EqOn (fun s => Φ s y) ψ (Icc 0 T) :=
    solution_unique hU hX (hΦ.solves y hyW) h1 (by rw [h0]; exact hΦ.start y hyW)
  have hψt : Φ t y = ψ t := hψ ht
  rw [hψt]
  -- the error and its derivative
  have hγY : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => Φ s z) (Y (Φ s z)) (Icc 0 T) s :=
    fun s hs => by
      rw [(hYX s hs).self_of_nhds]
      exact hγ.moves s hs
  have he : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => ψ s - Φ s z - M s (y - z))
      (Y (ψ s) - Y (Φ s z) - fderiv ℝ Y (Φ s z) (M s (y - z))) (Icc 0 T) s := fun s hs => by
    refine ((h2.moves s hs).sub (hγY s hs)).sub ?_
    have := (hM s hs).clm_apply (hasDerivWithinAt_const s (Icc 0 T) (y - z))
    simpa using this
  have hbound : ∀ s ∈ Icc 0 T, ‖ψ s - Φ s z - M s (y - z)‖ ≤
      gronwallBound 0 K (c / (C * G + 1) * (C * ‖y - z‖)) (s - 0) := by
    refine norm_le_gronwallBound_of_norm_deriv_right_le
      (fun s hs => (he s hs).continuousWithinAt)
      (fun s hs => right_deriv (he s (Ico_subset_Icc_self hs)) hs) (by simp [h0, hstart, hM0])
      (fun s hs => ?_)
    have hs' := Ico_subset_Icc_self hs
    have a1 : ‖ψ s - Φ s z‖ < δ := by
      refine (h3 s hs').trans_lt ?_
      calc C * ‖y - z‖ ≤ (C + 1) * ‖y - z‖ := by gcongr; linarith
        _ < (C + 1) * (δ / (C + 1)) := by gcongr; exact hy.2
        _ = δ := by field_simp
    have a2 := hdiff (Φ s z) (ψ s) a1
    have a3 : Y (ψ s) - Y (Φ s z) - fderiv ℝ Y (Φ s z) (M s (y - z)) =
        fderiv ℝ Y (Φ s z) (ψ s - Φ s z - M s (y - z)) +
          (Y (ψ s) - Y (Φ s z) - fderiv ℝ Y (Φ s z) (ψ s - Φ s z)) := by
      rw [map_sub (fderiv ℝ Y (Φ s z)) (ψ s - Φ s z)]
      abel
    rw [a3]
    refine (norm_add_le _ _).trans (add_le_add ?_ (a2.trans ?_))
    · exact (fderiv ℝ Y (Φ s z)).le_of_opNorm_le (hK s hs') _
    · have := h3 s hs'
      gcongr
  have h4 := hbound t ht
  rw [gronwallBound_linear, sub_zero] at h4
  have h5 : gronwallBound 0 K 1 t ≤ G := gronwallBound_mono le_rfl zero_le_one hK0 ht.2
  refine h4.trans ?_
  calc c / (C * G + 1) * (C * ‖y - z‖) * gronwallBound 0 K 1 t
      ≤ c / (C * G + 1) * (C * ‖y - z‖) * G := by gcongr
    _ = c * (C * G / (C * G + 1)) * ‖y - z‖ := by ring
    _ ≤ c * 1 * ‖y - z‖ := by
        gcongr
        rw [div_le_one (by positivity)]
        linarith
    _ = c * ‖y - z‖ := by ring

/-- **The linearized equation**, for the derivative of the flow itself. -/
theorem flow_linearized {X : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hW : IsOpen W) {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E} (hΦ : IsFlow X U W T Φ) {z : E}
    (hz : z ∈ W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    DifferentiableAt ℝ (Φ t) z ∧ fderiv ℝ (Φ 0) z = ContinuousLinearMap.id ℝ E ∧
      HasDerivWithinAt (fun s => fderiv ℝ (Φ s) z)
        ((fderiv ℝ X (Φ t z)).comp (fderiv ℝ (Φ t) z)) (Icc 0 T) t := by
  obtain ⟨M, h0, h1, h2⟩ := flow_derivative hU hX hW hT hΦ hz
  refine ⟨(h2 t ht).differentiableAt, ?_, ?_⟩
  · rw [(h2 0 ⟨le_rfl, hT⟩).fderiv, h0]
  · rw [(h2 t ht).fderiv]
    exact (h1 t ht).congr (fun s hs => (h2 s hs).fderiv) (h2 t ht).fderiv

/-- **The flow exists near every solution, for the same time.** Let `γ` be a solution in `U` on
the interval `[0, T]`. Then on a ball around `γ 0` there is a flow for the times of `[0, T]`, and
`γ` is one of its curves. -/
theorem exists_flow {X : E → E} {U : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) {T : ℝ}
    (hT : 0 ≤ T) {γ : ℝ → E} (hγ : IsSolution X U T γ) :
    ∃ r > 0, ∃ Φ : ℝ → E → E, IsFlow X U (ball (γ 0) r) T Φ ∧ ∀ t ∈ Icc 0 T, Φ t (γ 0) = γ t := by
  classical
  obtain ⟨_, _, _, _, r, hr, _, _, hnear⟩ := flow_near hU hX hT hγ
  choose ψ h0 h1 _ _ using hnear
  refine ⟨r, hr, fun t z => if hz : z ∈ ball (γ 0) r then ψ z hz t else z, ⟨fun z hz => ?_,
    fun z hz => ?_⟩, fun t ht => ?_⟩
  · simp only [hz, dite_true]
    exact h0 z hz
  · simp only [hz, dite_true]
    exact h1 z hz
  · have hz : γ 0 ∈ ball (γ 0) r := mem_ball_self hr
    simp only [hz, dite_true]
    exact solution_unique hU hX (h1 _ hz) hγ (h0 _ hz) ht

/-- **The flow has an inverse.** Points that meet at the time `t` were always together: `Φ t` is
one-to-one. -/
theorem flow_injOn {X : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) {T : ℝ}
    {Φ : ℝ → E → E} (hΦ : IsFlow X U W T Φ) {t : ℝ} (ht : t ∈ Icc 0 T) : InjOn (Φ t) W := by
  intro x hx y hy hxy
  -- the two motions run backwards solve the equation of the field `-X`
  have back : ∀ z ∈ W, IsSolution (fun x => -X x) U t fun s => Φ (t - s) z := by
    intro z hz
    have h1 := hΦ.solves z hz
    have hm : MapsTo (fun s : ℝ => t - s) (Icc 0 t) (Icc 0 T) := fun s hs =>
      ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩
    refine ⟨fun s hs => h1.inside _ (hm hs), fun s hs => ?_⟩
    have h2 : HasDerivWithinAt (fun s : ℝ => t - s) (-1) (Icc 0 t) s := by
      simpa using (hasDerivWithinAt_id s (Icc 0 t)).const_sub t
    have h3 : HasDerivWithinAt (fun s => Φ (t - s) z) ((-1 : ℝ) • X (Φ (t - s) z)) (Icc 0 t) s :=
      HasDerivWithinAt.scomp s (h1.moves _ (hm hs)) h2 hm
    rwa [neg_one_smul] at h3
  have h := solution_unique hU hX.neg (back x hx) (back y hy) (by simpa using hxy)
    (show t ∈ Icc 0 t from ⟨ht.1, le_rfl⟩)
  simpa [hΦ.start x hx, hΦ.start y hy] using h

/-- Jacobi's formula along a curve of matrices: the determinant changes by the sum over the
columns. -/
theorem det_columns {n : ℕ} {Y : ℝ → Matrix (Fin n) (Fin n) ℝ} {Y' : Matrix (Fin n) (Fin n) ℝ}
    {s : Set ℝ} {t : ℝ} (h : ∀ i j, HasDerivWithinAt (fun u => Y u i j) (Y' i j) s t) :
    HasDerivWithinAt (fun u => (Y u).det)
      (∑ k, ((Y t).updateCol k fun i => Y' i k).det) s t := by
  have h2 : HasDerivWithinAt
      (fun u => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Y u (σ i) i)
      (∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ k, (∏ j ∈ Finset.univ.erase k, Y t (σ j) j) • Y' (σ k) k) s t :=
    HasDerivWithinAt.fun_sum fun σ _ =>
      (HasDerivWithinAt.fun_finsetProd fun i _ => h (σ i) i).const_mul _
  refine (h2.congr_deriv ?_).congr (fun u _ => Matrix.det_apply' _) (Matrix.det_apply' _)
  simp only [Matrix.det_apply']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), Matrix.updateCol_self,
    smul_eq_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)]

/-- **The trace is the speed of the determinant**: if `M' = A M`, then `(det M)' = tr A · det M`. -/
theorem det_speed {A : E →L[ℝ] E} {M : ℝ → E →L[ℝ] E} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt M (A.comp (M t)) s t) :
    HasDerivWithinAt (fun u => (M u).det) (LinearMap.trace ℝ E A * (M t).det) s t := by
  classical
  set b := Module.finBasis ℝ E
  set Y : ℝ → Matrix _ _ ℝ := fun u => LinearMap.toMatrix b b (M u : E →ₗ[ℝ] E) with hY
  set B : Matrix _ _ ℝ := LinearMap.toMatrix b b (A : E →ₗ[ℝ] E) with hB
  have h1 : ∀ i j, HasDerivWithinAt (fun u => Y u i j) ((B * Y t) i j) s t := by
    intro i j
    have e1 : HasDerivWithinAt (fun u => M u (b j)) (A (M t (b j))) s t := by
      simpa using h.clm_apply (hasDerivWithinAt_const t s (b j))
    have e2 := (LinearMap.toContinuousLinearMap (b.coord i)).hasFDerivAt.comp_hasDerivWithinAt t e1
    have e3 : (B * Y t) i j = b.coord i (A (M t (b j))) := by
      rw [hB, hY, ← LinearMap.toMatrix_comp b b b]
      simp [LinearMap.toMatrix_apply]
    rw [e3]
    refine HasDerivWithinAt.congr e2 (fun u _ => ?_) ?_ <;>
      simp [hY, LinearMap.toMatrix_apply]
  have h2 := det_columns h1
  have h3 := IntroMatrices.trace_by_columns B (fun k i => Y t i k)
  have h4 : ∀ k, ((Y t).updateCol k fun i => (B * Y t) i k) =
      Matrix.of fun i l => Function.update (fun k i => Y t i k) k
        (B.mulVec fun i => Y t i k) l i := by
    intro k
    ext i l
    by_cases hl : l = k
    · subst hl
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · simp [hl]
  simp_rw [h4] at h2
  rw [h3] at h2
  have h5 : ∀ u, (M u).det = (Y u).det := fun u => (LinearMap.det_toMatrix b _).symm
  have h6 : LinearMap.trace ℝ E A = B.trace := LinearMap.trace_eq_matrix_trace ℝ b _
  simp_rw [h5, h6]
  exact h2

/-- **Liouville's formula.** Along a solution of `M' = A(t) M` with `M 0 = 1` the determinant is
`exp ∫₀ᵗ tr A(s) ds`. -/
theorem det_formula {A M : ℝ → E →L[ℝ] E} {T : ℝ} (hA : ContinuousOn A (Icc 0 T))
    (h0 : M 0 = ContinuousLinearMap.id ℝ E)
    (h : ∀ t ∈ Icc 0 T, HasDerivWithinAt M ((A t).comp (M t)) (Icc 0 T) t) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    (M t).det = Real.exp (∫ s in (0:ℝ)..t, LinearMap.trace ℝ E (A s)) := by
  set τ : ℝ → ℝ := fun s => LinearMap.trace ℝ E (A s) with hτ
  have hτc : ContinuousOn τ (Icc 0 T) := by
    have e : Continuous fun L : E →L[ℝ] E => LinearMap.trace ℝ E (L : E →ₗ[ℝ] E) :=
      ((LinearMap.trace ℝ E) ∘ₗ ContinuousLinearMap.coeLM ℝ).continuous_of_finiteDimensional
    exact e.comp_continuousOn hA
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h1 : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => ∫ u in (0:ℝ)..s, τ u) (τ s) (Icc 0 T) s :=
    fun s hs => by
      have : Fact (s ∈ Icc 0 T) := ⟨hs⟩
      refine intervalIntegral.integral_hasDerivWithinAt_right
        ((hτc.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc hs.1)
        (hτc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hτc s hs)
  have h2 : ∀ s ∈ Icc 0 T, HasDerivWithinAt
      (fun s => (M s).det * Real.exp (-∫ u in (0:ℝ)..s, τ u)) 0 (Icc 0 T) s := fun s hs => by
    refine ((det_speed (h s hs)).mul (h1 s hs).neg.exp).congr_deriv ?_
    simp only [hτ]
    ring
  have h3 := constant_of_has_deriv_right_zero (fun s hs => (h2 s hs).continuousWithinAt)
    (fun s hs => right_deriv (h2 s (Ico_subset_Icc_self hs)) hs) t ht
  have h4 : (ContinuousLinearMap.id ℝ E).det = 1 := by simp [ContinuousLinearMap.det]
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one, h0, h4,
    Real.exp_neg] at h3
  field_simp at h3
  exact h3

section Volume

variable {X : E → E} {U W : Set E} {T : ℝ} {Φ : ℝ → E → E}

/-- **The determinant of the flow.** The factor by which the flow multiplies small volumes at `z` is
`exp ∫₀ᵗ div X(Φ s z) ds`; the divergence is the trace of the derivative of the field. -/
theorem flow_det (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hW : IsOpen W)
    (hΦ : IsFlow X U W T Φ) {z : E} (hz : z ∈ W) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (fderiv ℝ (Φ t) z).det =
      Real.exp (∫ s in (0:ℝ)..t, LinearMap.trace ℝ E (fderiv ℝ X (Φ s z))) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hγ := hΦ.solves z hz
  refine det_formula (A := fun s => fderiv ℝ X (Φ s z)) (M := fun s => fderiv ℝ (Φ s) z)
    ((hX.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγ.continuousOn hγ.inside)
    (flow_linearized hU hX hW hT hΦ hz ⟨le_rfl, hT⟩).2.1
    (fun s hs => (flow_linearized hU hX hW hT hΦ hz hs).2.2) ht

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **The volume of a moved set** is the integral of the factor of volume over the set. -/
theorem flow_volume (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hW : IsOpen W)
    (hΦ : IsFlow X U W T Φ) {t : ℝ} (ht : t ∈ Icc 0 T) {S : Set E} (hS : MeasurableSet S)
    (hSW : S ⊆ W) :
    μ (Φ t '' S) = ∫⁻ z in S, ENNReal.ofReal
      (Real.exp (∫ s in (0:ℝ)..t, LinearMap.trace ℝ E (fderiv ℝ X (Φ s z)))) ∂μ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image μ hS
    (fun z hz => (flow_linearized hU hX hW hT hΦ (hSW hz) ht).1.hasFDerivAt.hasFDerivWithinAt)
    ((flow_injOn hU hX hΦ ht).mono hSW)]
  refine setLIntegral_congr_fun hS fun z hz => ?_
  simp only [flow_det hU hX hW hΦ (hSW hz) ht, abs_of_pos (Real.exp_pos _)]

/-- **A field without divergence keeps every volume.** -/
theorem flow_keeps_volume (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) (hW : IsOpen W)
    (hΦ : IsFlow X U W T Φ) (hdiv : ∀ x ∈ U, LinearMap.trace ℝ E (fderiv ℝ X x) = 0) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    (∀ z ∈ W, (fderiv ℝ (Φ t) z).det = 1) ∧
      ∀ S ⊆ W, MeasurableSet S → μ (Φ t '' S) = μ S := by
  have h0 : ∀ z ∈ W, ∫ s in (0:ℝ)..t, LinearMap.trace ℝ E (fderiv ℝ X (Φ s z)) = 0 :=
    fun z hz => by
      rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hdiv _ ((hΦ.solves z hz).inside s ⟨hs.1, hs.2.trans ht.2⟩)
  refine ⟨fun z hz => ?_, fun S hSW hS => ?_⟩
  · rw [flow_det hU hX hW hΦ hz ht, h0 z hz, Real.exp_zero]
  · rw [flow_volume μ hU hX hW hΦ ht hS hSW, setLIntegral_congr_fun hS (g := fun _ => 1)]
    · simp
    · intro z hz
      simp only [h0 z (hSW hz), Real.exp_zero, ENNReal.ofReal_one]

end Volume

/-- **An invariant form.** Let `B` be a bilinear form with `B(DX(x) a, b) + B(a, DX(x) b) = 0` at
every point `x` of `U`. Then the derivative of the flow keeps `B`. For a scalar product these are
the fields of rotations, for an antisymmetric form the Hamiltonian fields. -/
theorem flow_keeps_form {X : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hW : IsOpen W) {T : ℝ} {Φ : ℝ → E → E} (hΦ : IsFlow X U W T Φ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ x ∈ U, ∀ a b, B (fderiv ℝ X x a) b + B a (fderiv ℝ X x b) = 0) {z : E} (hz : z ∈ W)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a b : E) :
    B (fderiv ℝ (Φ t) z a) (fderiv ℝ (Φ t) z b) = B a b := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have h1 : ∀ s ∈ Icc 0 T, HasDerivWithinAt
      (fun s => B (fderiv ℝ (Φ s) z a) (fderiv ℝ (Φ s) z b)) 0 (Icc 0 T) s := fun s hs => by
    have hM := (flow_linearized hU hX hW hT hΦ hz hs).2.2
    have ha := hM.clm_apply (hasDerivWithinAt_const s (Icc 0 T) a)
    have hb := hM.clm_apply (hasDerivWithinAt_const s (Icc 0 T) b)
    have hc := (B.hasFDerivAt.comp_hasDerivWithinAt s ha).clm_apply hb
    refine hc.congr_deriv ?_
    simpa using hB _ ((hΦ.solves z hz).inside s hs) (fderiv ℝ (Φ s) z a) (fderiv ℝ (Φ s) z b)
  have h2 := constant_of_has_deriv_right_zero (fun s hs => (h1 s hs).continuousWithinAt)
    (fun s hs => right_deriv (h1 s (Ico_subset_Icc_self hs)) hs) t ht
  rw [h2, (flow_linearized hU hX hW hT hΦ hz ⟨le_rfl, hT⟩).2.1]
  simp

/-! ## Hamilton's equations -/

section Hamilton

variable {l : Type*} [Fintype l] [DecidableEq l]

/-- The symplectic form of the phase space, `ω(u, w) = ∑ (u_q w_p - u_p w_q)`. A state is a function
on `l ⊕ l`: the coordinates `inl j` are the places `q`, the coordinates `inr j` the momenta `p`. -/
noncomputable def ω : (l ⊕ l → ℝ) →L[ℝ] (l ⊕ l → ℝ) →L[ℝ] ℝ :=
  ∑ j, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : l ⊕ l => ℝ) (Sum.inl j)).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : l ⊕ l => ℝ) (Sum.inr j)) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : l ⊕ l => ℝ) (Sum.inr j)).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : l ⊕ l => ℝ) (Sum.inl j)))

omit [DecidableEq l] in
theorem ω_apply (u w : l ⊕ l → ℝ) :
    ω u w = ∑ j, (u (Sum.inl j) * w (Sum.inr j) - u (Sum.inr j) * w (Sum.inl j)) := by
  simp [ω, sum_apply]

omit [DecidableEq l] in
/-- The form is antisymmetric. -/
theorem ω_skew (u w : l ⊕ l → ℝ) : ω u w = -ω w u := by
  rw [ω_apply, ω_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The form is nondegenerate: a vector is known from its products with all vectors. -/
theorem ω_ext {u v : l ⊕ l → ℝ} (h : ∀ w, ω u w = ω v w) : u = v := by
  funext k
  rcases k with j | j
  · have := h (Pi.single (Sum.inr j) 1)
    simpa [ω_apply, Pi.single_apply] using this
  · have := h (Pi.single (Sum.inl j) 1)
    simpa [ω_apply, Pi.single_apply] using this

/-- In matrices, `ω(u, w) = uᵀ J w` for the matrix `J = (0 1; -1 0)` of the page, the negative of
Mathlib's `Matrix.J`. -/
theorem ω_matrix (u w : l ⊕ l → ℝ) : ω u w = -(u ⬝ᵥ (Matrix.J l ℝ).mulVec w) := by
  rw [ω_apply, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.J, Matrix.mulVec, dotProduct, Matrix.one_apply, Fintype.sum_sum_type]
  ring

/-- **Hamilton's field** of the energy `H`: the velocities are `q' = ∂H/∂p` and `p' = -∂H/∂q`. -/
noncomputable def hamiltonField (H : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) : l ⊕ l → ℝ :=
  Sum.elim (fun j => fderiv ℝ H z (Pi.single (Sum.inr j) 1))
    (fun j => -fderiv ℝ H z (Pi.single (Sum.inl j) 1))

/-- In matrices the field is `J ∇H`, with the matrix `J` of the page. -/
theorem hamiltonField_matrix (H : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) :
    hamiltonField H z = -(Matrix.J l ℝ).mulVec fun k => fderiv ℝ H z (Pi.single k 1) := by
  funext k
  rcases k with j | j <;>
    simp [hamiltonField, Matrix.J, Matrix.mulVec, dotProduct, Matrix.one_apply,
      Fintype.sum_sum_type]

/-- **The field and the form**: `X_H` is the only field with `ω(X_H, w) = dH(w)` for all `w`. -/
theorem hamiltonField_form (H : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) :
    (∀ w, ω (hamiltonField H z) w = fderiv ℝ H z w) ∧
      ∀ x, (∀ w, ω x w = fderiv ℝ H z w) → x = hamiltonField H z := by
  have h1 : ∀ w, ω (hamiltonField H z) w = fderiv ℝ H z w := by
    intro w
    have h2 : fderiv ℝ H z w = ∑ k, w k * fderiv ℝ H z (Pi.single k 1) := by
      conv_lhs => rw [← Finset.univ_sum_single w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_eq_mul, ← map_smul]
      congr 1
      funext i
      by_cases hi : i = k
      · subst hi; simp
      · simp [hi]
    rw [h2, ω_apply, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hamiltonField, Sum.elim_inl, Sum.elim_inr]
    ring
  exact ⟨h1, fun x hx => ω_ext fun w => (hx w).trans (h1 w).symm⟩

theorem hamiltonField_contDiffOn {H : (l ⊕ l → ℝ) → ℝ} {U : Set (l ⊕ l → ℝ)} (hU : IsOpen U)
    (hH : ContDiffOn ℝ 2 H U) : ContDiffOn ℝ 1 (hamiltonField H) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ H) U :=
    hH.fderiv_of_isOpen hU (by norm_num)
  rw [contDiffOn_pi]
  rintro (j | j)
  · exact h1.clm_apply contDiffOn_const
  · exact (h1.clm_apply contDiffOn_const).neg

/-- The derivative of Hamilton's field against the form is the second derivative of the energy. -/
theorem hamiltonField_deriv {H : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hH : ContDiffAt ℝ 2 H z)
    (a b : l ⊕ l → ℝ) :
    DifferentiableAt ℝ (hamiltonField H) z ∧
      ω (fderiv ℝ (hamiltonField H) z a) b = fderiv ℝ (fderiv ℝ H) z a b := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ H) z :=
    (hH.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (hamiltonField H) z := by
    rw [differentiableAt_pi]
    rintro (j | j)
    · exact h1.clm_apply (differentiableAt_const _)
    · exact (h1.clm_apply (differentiableAt_const _)).neg
  refine ⟨h2, ?_⟩
  have h3 : HasFDerivAt (fun y => ω (hamiltonField H y))
      (ω.comp (fderiv ℝ (hamiltonField H) z)) z :=
    ω.hasFDerivAt.comp z h2.hasFDerivAt
  have h4 : (fun y => ω (hamiltonField H y)) = fderiv ℝ H :=
    funext fun y => ContinuousLinearMap.ext (hamiltonField_form H y).1
  rw [h4] at h3
  rw [h3.fderiv]
  rfl

/-- Hamilton's field is an infinitesimal motion of the form `ω`, because the second derivative of
the energy is symmetric. -/
theorem hamiltonField_keeps {H : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hH : ContDiffAt ℝ 2 H z)
    (a b : l ⊕ l → ℝ) :
    ω (fderiv ℝ (hamiltonField H) z a) b + ω a (fderiv ℝ (hamiltonField H) z b) = 0 := by
  rw [ω_skew a, (hamiltonField_deriv hH a b).2, (hamiltonField_deriv hH b a).2,
    hH.isSymmSndFDerivAt (by simp) a b]
  ring

/-- A linear map keeps `ω` exactly when its matrix is symplectic. -/
theorem symplectic_iff (M : (l ⊕ l → ℝ) →L[ℝ] (l ⊕ l → ℝ)) :
    (∀ a b, ω (M a) (M b) = ω a b) ↔
      (LinearMap.toMatrix' M.toLinearMap).transpose * Matrix.J l ℝ *
        LinearMap.toMatrix' M.toLinearMap = Matrix.J l ℝ := by
  set N := LinearMap.toMatrix' M.toLinearMap with hN
  have h1 : ∀ a, M a = N.mulVec a := fun a => by
    rw [hN, LinearMap.toMatrix'_mulVec]
    rfl
  have h2 : ∀ a b, ω (M a) (M b) = -(a ⬝ᵥ (N.transpose * Matrix.J l ℝ * N).mulVec b) := by
    intro a b
    rw [ω_matrix, h1, h1, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  constructor
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    rw [h2, ω_matrix, neg_inj] at this
    simpa using this
  · intro h a b
    rw [h2, h, ω_matrix]

/-- **Liouville's theorem for a Hamiltonian system.** Let `H` be twice continuously differentiable
on the open set `U` and `Φ` the flow of Hamilton's equations for the points of `W` and the times
of `[0, T]`. Then every `Φ t` has a derivative `M` at every point of `W`, `Mᵀ J M = J`, `det M =
1`, and the volume of every measurable part of `W` stays the same. -/
theorem hamilton_flow {H : (l ⊕ l → ℝ) → ℝ} {U W : Set (l ⊕ l → ℝ)} (hU : IsOpen U)
    (hH : ContDiffOn ℝ 2 H U) (hW : IsOpen W) {T : ℝ} {Φ : ℝ → (l ⊕ l → ℝ) → l ⊕ l → ℝ}
    (hΦ : IsFlow (hamiltonField H) U W T Φ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ z ∈ W, ∃ M : Matrix (l ⊕ l) (l ⊕ l) ℝ,
      HasFDerivAt (Φ t) (LinearMap.toContinuousLinearMap M.mulVecLin) z ∧
        M.transpose * Matrix.J l ℝ * M = Matrix.J l ℝ ∧ M.det = 1) ∧
      ∀ S ⊆ W, MeasurableSet S → volume (Φ t '' S) = volume S := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hX := hamiltonField_contDiffOn hU hH
  have h1 : ∀ z ∈ W, ∃ M : Matrix (l ⊕ l) (l ⊕ l) ℝ,
      HasFDerivAt (Φ t) (LinearMap.toContinuousLinearMap M.mulVecLin) z ∧
        M.transpose * Matrix.J l ℝ * M = Matrix.J l ℝ ∧ M.det = 1 := by
    intro z hz
    have hd := (flow_linearized hU hX hW hT hΦ hz ht).1.hasFDerivAt
    have hs := (symplectic_iff (fderiv ℝ (Φ t) z)).1 fun a b =>
      flow_keeps_form hU hX hW hΦ ω
        (fun x hx a b => hamiltonField_keeps (hH.contDiffAt (hU.mem_nhds hx)) a b) hz ht a b
    refine ⟨_, ?_, hs, SymplecticGroup.det_eq_one (SymplecticGroup.mem_iff'.mpr hs)⟩
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp
  refine ⟨h1, fun S hSW hS => ?_⟩
  choose! M hM _ hdet using h1
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS
    (fun z hz => (hM z (hSW hz)).hasFDerivWithinAt) ((flow_injOn hU hX hΦ ht).mono hSW)]
  rw [setLIntegral_congr_fun hS (g := fun _ => 1)]
  · simp
  · intro z hz
    have : (LinearMap.toContinuousLinearMap (M z).mulVecLin).det = 1 := by
      rw [ContinuousLinearMap.det, LinearMap.coe_toContinuousLinearMap, Matrix.det_mulVecLin,
        hdet z (hSW hz)]
    simp [this]

/-! ### Energy, Poisson brackets -/

/-- **The Poisson bracket** `{F, G} = ∑ (∂F/∂q ∂G/∂p - ∂F/∂p ∂G/∂q)`. -/
noncomputable def bracket (F G : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) : ℝ :=
  ∑ j, (fderiv ℝ F z (Pi.single (Sum.inl j) 1) * fderiv ℝ G z (Pi.single (Sum.inr j) 1) -
    fderiv ℝ F z (Pi.single (Sum.inr j) 1) * fderiv ℝ G z (Pi.single (Sum.inl j) 1))

/-- The bracket is `ω(X_F, X_G)`, and it is the derivative of `F` along the field of `G`. -/
theorem bracket_eq (F G : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) :
    bracket F G z = ω (hamiltonField F z) (hamiltonField G z) ∧
      bracket F G z = fderiv ℝ F z (hamiltonField G z) := by
  have h : bracket F G z = ω (hamiltonField F z) (hamiltonField G z) := by
    rw [ω_apply, bracket]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hamiltonField, Sum.elim_inl, Sum.elim_inr]
    ring
  exact ⟨h, h.trans ((hamiltonField_form F z).1 _)⟩

theorem bracket_antisymm (F G : (l ⊕ l → ℝ) → ℝ) (z : l ⊕ l → ℝ) :
    bracket F G z = -bracket G F z := by
  rw [(bracket_eq F G z).1, (bracket_eq G F z).1, ω_skew]

/-- **The law of motion**: along the flow of `H` a function `F` changes with the speed `{F, H}`. -/
theorem rate_is_bracket {F H : (l ⊕ l → ℝ) → ℝ} {U W : Set (l ⊕ l → ℝ)} {T : ℝ}
    {Φ : ℝ → (l ⊕ l → ℝ) → l ⊕ l → ℝ} (hΦ : IsFlow (hamiltonField H) U W T Φ)
    (hF : ∀ x ∈ U, DifferentiableAt ℝ F x) {z : l ⊕ l → ℝ} (hz : z ∈ W) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => F (Φ s z)) (bracket F H (Φ t z)) (Icc 0 T) t := by
  rw [(bracket_eq F H _).2]
  exact (hF _ ((hΦ.solves z hz).inside t ht)).hasFDerivAt.comp_hasDerivWithinAt t
    ((hΦ.solves z hz).moves t ht)

/-- **A quantity `F` is conserved by the motion of `H` exactly when `{F, H} = 0`** along the
motion. -/
theorem conserved_iff {F H : (l ⊕ l → ℝ) → ℝ} {U W : Set (l ⊕ l → ℝ)} {T : ℝ} (hT : 0 < T)
    {Φ : ℝ → (l ⊕ l → ℝ) → l ⊕ l → ℝ} (hΦ : IsFlow (hamiltonField H) U W T Φ)
    (hF : ∀ x ∈ U, DifferentiableAt ℝ F x) {z : l ⊕ l → ℝ} (hz : z ∈ W) :
    (∀ t ∈ Icc 0 T, F (Φ t z) = F z) ↔ ∀ t ∈ Icc 0 T, bracket F H (Φ t z) = 0 := by
  constructor
  · intro h t ht
    have h1 : HasDerivWithinAt (fun s => F (Φ s z)) 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc 0 T) (F z)).congr h (h t ht)
    exact (uniqueDiffOn_Icc hT t ht).eq_deriv _ (rate_is_bracket hΦ hF hz ht) h1
  · intro h t ht
    have h1 : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => F (Φ s z)) 0 (Icc 0 T) s := fun s hs => by
      have := rate_is_bracket hΦ hF hz hs
      rwa [h s hs] at this
    have h2 := constant_of_has_deriv_right_zero (fun s hs => (h1 s hs).continuousWithinAt)
      (fun s hs => right_deriv (h1 s (Ico_subset_Icc_self hs)) hs) t ht
    rw [h2, hΦ.start z hz]

/-- **The energy is conserved**, because `{H, H} = 0`. -/
theorem energy_conserved {H : (l ⊕ l → ℝ) → ℝ} {U W : Set (l ⊕ l → ℝ)} {T : ℝ}
    {Φ : ℝ → (l ⊕ l → ℝ) → l ⊕ l → ℝ} (hΦ : IsFlow (hamiltonField H) U W T Φ)
    (hH : ∀ x ∈ U, DifferentiableAt ℝ H x) {z : l ⊕ l → ℝ} (hz : z ∈ W) {t : ℝ}
    (ht : t ∈ Icc 0 T) : H (Φ t z) = H z := by
  rcases (ht.1.trans ht.2).eq_or_lt with hT | hT
  · have : t = 0 := le_antisymm (ht.2.trans hT.symm.le) ht.1
    rw [this, hΦ.start z hz]
  · refine (conserved_iff hT hΦ hH hz).2 (fun s _ => ?_) t ht
    have := bracket_antisymm H H (Φ s z)
    linarith

/-- The derivative of a bracket. -/
theorem fderiv_bracket {F G : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hF : ContDiffAt ℝ 2 F z)
    (hG : ContDiffAt ℝ 2 G z) (w : l ⊕ l → ℝ) :
    DifferentiableAt ℝ (bracket F G) z ∧ fderiv ℝ (bracket F G) z w =
      fderiv ℝ (fderiv ℝ F) z w (hamiltonField G z) -
        fderiv ℝ (fderiv ℝ G) z w (hamiltonField F z) := by
  have h1 : bracket F G = fun y => fderiv ℝ F y (hamiltonField G y) :=
    funext fun y => (bracket_eq F G y).2
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) z :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 := h2.clm_apply (hamiltonField_deriv hG 0 0).1.hasFDerivAt
  rw [h1]
  refine ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv]
  have h4 : fderiv ℝ F z (fderiv ℝ (hamiltonField G) z w) =
      -fderiv ℝ (fderiv ℝ G) z w (hamiltonField F z) := by
    rw [← (hamiltonField_form F z).1, ω_skew, (hamiltonField_deriv hG w _).2]
  simp [h4]
  ring

/-- **Jacobi's identity** for all functions of class `C²` on the phase space. -/
theorem jacobi {F G K : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hF : ContDiffAt ℝ 2 F z)
    (hG : ContDiffAt ℝ 2 G z) (hK : ContDiffAt ℝ 2 K z) :
    bracket F (bracket G K) z + bracket G (bracket K F) z + bracket K (bracket F G) z = 0 := by
  have h : ∀ {A B C : (l ⊕ l → ℝ) → ℝ}, ContDiffAt ℝ 2 B z → ContDiffAt ℝ 2 C z →
      bracket A (bracket B C) z =
        -(fderiv ℝ (fderiv ℝ B) z (hamiltonField A z) (hamiltonField C z) -
          fderiv ℝ (fderiv ℝ C) z (hamiltonField A z) (hamiltonField B z)) := by
    intro A B C hB hC
    rw [bracket_antisymm, (bracket_eq _ _ z).2, (fderiv_bracket hB hC _).2]
  rw [h hG hK, h hK hF, h hF hG, hF.isSymmSndFDerivAt (by simp) (hamiltonField G z),
    hG.isSymmSndFDerivAt (by simp) (hamiltonField F z),
    hK.isSymmSndFDerivAt (by simp) (hamiltonField F z)]
  ring

/-- **Poisson's theorem.** If `F` and `G` are conserved by the motion of `H`, that is
`{F, H} = {G, H} = 0` near `z`, then `{F, G}` is conserved too. -/
theorem poisson_theorem {F G H : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hF : ContDiffAt ℝ 2 F z)
    (hG : ContDiffAt ℝ 2 G z) (hH : ContDiffAt ℝ 2 H z)
    (h1 : ∀ᶠ y in 𝓝 z, bracket F H y = 0) (h2 : ∀ᶠ y in 𝓝 z, bracket G H y = 0) :
    bracket (bracket F G) H z = 0 := by
  have h3 : bracket F (bracket G H) z = 0 := by
    have : fderiv ℝ (bracket G H) z = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := bracket G H) (f := fun _ => 0) h2]
      simp
    simp [bracket, this]
  have h4 : bracket G (bracket H F) z = 0 := by
    have : fderiv ℝ (bracket H F) z = 0 := by
      have h5 : bracket H F =ᶠ[𝓝 z] fun _ => 0 := h1.mono fun y hy => by
        rw [bracket_antisymm, hy, neg_zero]
      rw [h5.fderiv_eq]
      simp
    simp [bracket, this]
  have h5 := jacobi hF hG hH
  rw [h3, h4, zero_add, zero_add] at h5
  rw [bracket_antisymm, h5, neg_zero]

/-- **From functions to fields.** The bracket of the fields of `F` and `G` is the field of `{F, G}`,
up to the sign: `[X_F, X_G] = -X_{F, G}`. -/
theorem field_of_bracket {F G : (l ⊕ l → ℝ) → ℝ} {z : l ⊕ l → ℝ} (hF : ContDiffAt ℝ 2 F z)
    (hG : ContDiffAt ℝ 2 G z) :
    VectorField.lieBracket ℝ (hamiltonField F) (hamiltonField G) z =
      -hamiltonField (bracket F G) z := by
  refine ω_ext fun w => ?_
  rw [VectorField.lieBracket, map_sub, map_neg, sub_apply, neg_apply,
    (hamiltonField_deriv hG _ w).2, (hamiltonField_deriv hF _ w).2, (hamiltonField_form _ z).1,
    (fderiv_bracket hF hG w).2, hF.isSymmSndFDerivAt (by simp) w,
    hG.isSymmSndFDerivAt (by simp) w]
  ring

end Hamilton

/-! ## Two consequences: recurrence, and no attractors -/

section Consequences

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}

/-- **Poincaré's recurrence theorem.** Let `f` carry a measurable set `D` of finite volume into
itself, continuously, and let it keep the volume of every measurable part of `D`. Then almost every
point of `D` returns as near to its start as one likes, infinitely often. -/
theorem recurrence {D : Set E} {f : E → E} (hD : MeasurableSet D) (hfin : μ D ≠ ⊤)
    (hf : ContinuousOn f D) (hmap : MapsTo f D D)
    (hvol : ∀ S ⊆ D, MeasurableSet S → μ (f '' S) = μ S) :
    ∀ᵐ z ∂μ.restrict D, ∀ s ∈ 𝓝 z, ∃ᶠ n in atTop, f^[n] z ∈ s := by
  classical
  -- the map continued by the identity outside `D`
  set g : E → E := D.piecewise f id with hg
  have hgm : Measurable g := hf.measurable_piecewise continuousOn_id hD
  have hgD : ∀ z ∈ D, g z = f z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have : IsFiniteMeasure (μ.restrict D) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have h1 : ∀ A, MeasurableSet A → μ (g ⁻¹' A ∩ D) ≤ μ (A ∩ D) := fun A hA => by
    rw [← hvol _ inter_subset_right ((hgm hA).inter hD)]
    refine measure_mono ?_
    rintro _ ⟨z, ⟨hz, hzD⟩, rfl⟩
    rw [mem_preimage, hgD z hzD] at hz
    exact ⟨hz, hmap hzD⟩
  have h2 : ∀ A, MeasurableSet A → μ (g ⁻¹' A ∩ D) = μ (A ∩ D) := fun A hA => by
    refine le_antisymm (h1 A hA) ?_
    have e1 : μ (D ∩ A) + μ (D \ A) = μ D := measure_inter_add_sdiff D hA
    have e2 : μ (D ∩ g ⁻¹' A) + μ (D \ g ⁻¹' A) = μ D := measure_inter_add_sdiff D (hgm hA)
    have e3 : μ (D \ g ⁻¹' A) ≤ μ (D \ A) := by
      have := h1 Aᶜ hA.compl
      rwa [preimage_compl, inter_comm, inter_comm Aᶜ, ← sdiff_eq, ← sdiff_eq] at this
    have e4 : μ (D \ A) ≠ ⊤ := ne_top_of_le_ne_top hfin (measure_mono sdiff_subset)
    rw [inter_comm A D, inter_comm (g ⁻¹' A) D]
    refine (ENNReal.add_le_add_iff_right e4).1 ?_
    rw [e1, ← e2]
    gcongr
  have h3 : MeasurePreserving g (μ.restrict D) (μ.restrict D) := ⟨hgm, by
    ext A hA
    rw [Measure.map_apply hgm hA, Measure.restrict_apply (hgm hA), Measure.restrict_apply hA,
      h2 A hA]⟩
  filter_upwards [h3.conservative.ae_frequently_mem_of_mem_nhds, ae_restrict_mem hD] with z hz hzD
  have h4 : ∀ n, g^[n] z = f^[n] z ∧ f^[n] z ∈ D := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hzD⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1]
      exact ⟨hgD _ ih.2, hmap ih.2⟩
  intro s hs
  simpa only [(h4 _).1] using hz s hs

/-- **No attractors.** Maps that keep volumes cannot carry all the points of a ball to one point: a
smaller ball around that point would have room for less. -/
theorem no_attractor [Nontrivial E] [μ.IsAddHaarMeasure] {z₀ : E} {r : ℝ} (hr : 0 < r)
    {f : ℕ → E → E} (hf : ∀ n, ContinuousOn (f n) (ball z₀ r))
    (hvol : ∀ n, ∀ S ⊆ ball z₀ r, MeasurableSet S → μ (f n '' S) = μ S) :
    ¬ ∀ z ∈ ball z₀ r, Tendsto (fun n => f n z) atTop (𝓝 z₀) := by
  intro h
  set b := ball z₀ (r / 2) with hb
  set A : ℕ → Set E := fun n => ball z₀ r ∩ f n ⁻¹' b with hA
  have hAo : ∀ n, IsOpen (A n) := fun n => (hf n).isOpen_inter_preimage isOpen_ball isOpen_ball
  have h1 : ∀ n, μ (A n) ≤ μ b := fun n => by
    rw [← hvol n _ inter_subset_left (hAo n).measurableSet]
    refine measure_mono ?_
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2
  set C : ℕ → Set E := fun N => ⋂ n ≥ N, A n with hC
  have h2 : Monotone C := fun M N hMN z hz =>
    mem_iInter₂.2 fun n hn => mem_iInter₂.1 hz n (le_trans hMN hn)
  have h3 : ball z₀ r ⊆ ⋃ N, C N := fun z hz => by
    have h4 : ∀ᶠ n in atTop, f n z ∈ b := h z hz (ball_mem_nhds z₀ (half_pos hr))
    obtain ⟨N, hN⟩ := eventually_atTop.1 h4
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 fun n hn => ⟨hz, hN n hn⟩⟩
  have h4 : μ (ball z₀ r) ≤ μ b := by
    refine (measure_mono h3).trans ?_
    rw [h2.measure_iUnion]
    exact iSup_le fun N => (measure_mono fun z hz => mem_iInter₂.1 hz N le_rfl).trans (h1 N)
  have h5 : μ b = ENNReal.ofReal ((1 / 2) ^ Module.finrank ℝ E) * μ (ball z₀ r) := by
    have := Measure.addHaar_ball_mul_of_pos μ z₀ (r := 1 / 2) (by norm_num) r
    rw [hb, show r / 2 = 1 / 2 * r by ring, this, Measure.addHaar_ball_center μ z₀ r]
  have h6 : ENNReal.ofReal ((1 / 2) ^ Module.finrank ℝ E) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact pow_lt_one₀ (by norm_num) (by norm_num) Module.finrank_pos.ne'
  have h7 : μ b < μ (ball z₀ r) := by
    rw [h5]
    calc ENNReal.ofReal ((1 / 2) ^ Module.finrank ℝ E) * μ (ball z₀ r) < 1 * μ (ball z₀ r) :=
          ENNReal.mul_lt_mul_left (measure_ball_pos μ z₀ hr).ne' measure_ball_lt_top.ne h6
      _ = μ (ball z₀ r) := one_mul _
  exact absurd h4 (not_le.2 h7)

end Consequences

/-! ## The bracket of two fields, seen by their flows -/

/-- Near a point the flow is a Lipschitz map, with one constant for all times of `[0, T]`. -/
theorem flow_lipschitz_near {X : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E} (hΦ : IsFlow X U W T Φ) {z : E} (hz : z ∈ W) :
    ∃ r > 0, ∃ C ≥ 0, ∀ w ∈ W, ‖w - z‖ < r → ∀ t ∈ Icc 0 T, ‖Φ t w - Φ t z‖ ≤ C * ‖w - z‖ := by
  obtain ⟨_, _, _, _, r, hr, C, hC, h⟩ := flow_near hU hX hT (hΦ.solves z hz)
  rw [hΦ.start z hz] at h
  refine ⟨r, hr, C, hC, fun w hw hwz t ht => ?_⟩
  obtain ⟨ψ, h0, h1, _, h3⟩ := h w (by rwa [mem_ball, dist_eq_norm])
  have : Φ t w = ψ t :=
    solution_unique hU hX (hΦ.solves w hw) h1 (by rw [h0]; exact hΦ.start w hw) ht
  rw [this]
  exact h3 t ht

/-- **A flow is continuous in the time and the starting point together.** -/
theorem flow_continuousOn {X : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E} (hΦ : IsFlow X U W T Φ) :
    ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Icc 0 T ×ˢ W) := by
  rintro ⟨t, z⟩ ⟨ht, hz⟩
  obtain ⟨r, hr, C, hC, h⟩ := flow_lipschitz_near hU hX hT hΦ hz
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun p : ℝ × E => C * ‖p.2 - z‖ + ‖Φ p.1 z - Φ t z‖)
      (𝓝[Icc 0 T ×ˢ W] (t, z)) (𝓝 0) := by
    have e1 : Tendsto (fun p : ℝ × E => C * ‖p.2 - z‖) (𝓝[Icc 0 T ×ˢ W] (t, z)) (𝓝 0) := by
      have : Continuous fun p : ℝ × E => C * ‖p.2 - z‖ := by fun_prop
      simpa using (this.tendsto (t, z)).mono_left nhdsWithin_le_nhds
    have e2 : Tendsto (fun p : ℝ × E => ‖Φ p.1 z - Φ t z‖) (𝓝[Icc 0 T ×ˢ W] (t, z)) (𝓝 0) := by
      have a1 : Tendsto (fun s => ‖Φ s z - Φ t z‖) (𝓝[Icc 0 T] t) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.1 ((hΦ.solves z hz).continuousOn t ht)
      refine a1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (continuous_fst.tendsto (t, z)).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun p hp => hp.1
    simpa using e1.add e2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  have h2 : ∀ᶠ p : ℝ × E in 𝓝[Icc 0 T ×ˢ W] (t, z), ‖p.2 - z‖ < r := by
    have : Continuous fun p : ℝ × E => ‖p.2 - z‖ := by fun_prop
    exact ((this.tendsto (t, z)).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simpa)
  filter_upwards [h2, eventually_mem_nhdsWithin] with p hp hpm
  calc ‖Φ p.1 p.2 - Φ t z‖ ≤ ‖Φ p.1 p.2 - Φ p.1 z‖ + ‖Φ p.1 z - Φ t z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by gcongr; exact h p.2 hpm.2 hp p.1 hpm.1

/-- **The bracket is the speed of dragging.** Let `N s` be the vector at `z` that the flow of `X`
carries to the vector `Y(Φ s z)` of the field `Y` at the moved point. Then `N` has at the time `0`
the derivative `[X, Y](z)`: this is Lie's derivative of `Y` along `X`. -/
theorem lie_derivative {X Y : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hW : IsOpen W) {T : ℝ} (hT : 0 ≤ T) {Φ : ℝ → E → E} (hΦ : IsFlow X U W T Φ) {z : E}
    (hz : z ∈ W) (hY : DifferentiableAt ℝ Y z) {N : ℝ → E}
    (hN : ∀ s ∈ Icc 0 T, fderiv ℝ (Φ s) z (N s) = Y (Φ s z)) :
    HasDerivWithinAt N (VectorField.lieBracket ℝ X Y z) (Icc 0 T) 0 := by
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hs : Φ 0 z = z := hΦ.start z hz
  obtain ⟨-, h1, h2⟩ := flow_linearized hU hX hW hT hΦ hz h0T
  rw [h1, hs, ContinuousLinearMap.comp_id] at h2
  replace h1 : fderiv ℝ (Φ 0) z = 1 := h1
  -- the inverse of the derivative of the flow
  have h3 : HasFDerivAt (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
      (-ContinuousLinearMap.mulLeftRight ℝ (E →L[ℝ] E) 1 1) (fderiv ℝ (Φ 0) z) := by
    have := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (E →L[ℝ] E)ˣ)
    rw [h1]
    simpa using this
  have h4 := h3.comp_hasDerivWithinAt (0 : ℝ) h2
  have h5 : HasDerivWithinAt (fun s => Y (Φ s z)) (fderiv ℝ Y z (X z)) (Icc 0 T) 0 := by
    have e1 : HasDerivWithinAt (fun s => Φ s z) (X (Φ 0 z)) (Icc 0 T) 0 :=
      (hΦ.solves z hz).moves 0 h0T
    have e2 : HasFDerivAt Y (fderiv ℝ Y z) (Φ 0 z) := by rw [hs]; exact hY.hasFDerivAt
    have e3 := e2.comp_hasDerivWithinAt (0 : ℝ) e1
    rwa [hs] at e3
  have h6 := h4.clm_apply h5
  have h7 : ∀ᶠ s in 𝓝[Icc 0 T] 0, N s = Ring.inverse (fderiv ℝ (Φ s) z) (Y (Φ s z)) := by
    have e1 : ∀ᶠ s in 𝓝[Icc 0 T] 0, IsUnit (fderiv ℝ (Φ s) z) := by
      refine h2.continuousWithinAt.eventually ?_
      change ∀ᶠ y in 𝓝 (fderiv ℝ (Φ 0) z), IsUnit y
      rw [h1]
      exact Units.isOpen.mem_nhds (isUnit_one (M := E →L[ℝ] E))
    filter_upwards [e1, eventually_mem_nhdsWithin] with s hs1 hs2
    have e2 := Ring.inverse_mul_cancel _ hs1
    rw [← hN s hs2]
    change N s = (Ring.inverse (fderiv ℝ (Φ s) z) * fderiv ℝ (Φ s) z) (N s)
    rw [e2]
    rfl
  refine (h6.congr_of_eventuallyEq h7 (h7.self_of_nhdsWithin h0T)).congr_deriv ?_
  simp [VectorField.lieBracket, h1, hs]
  abel

/-- **A field that commutes with `X` is dragged into itself.** If `[X, Y] = 0` on `U`, then the
flow of `X` carries the vector `Y(z)` to the vector `Y(Φ t z)`. -/
theorem dragged {X Y : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hW : IsOpen W) {T : ℝ} {Φ : ℝ → E → E} (hΦ : IsFlow X U W T Φ)
    (hY : ∀ x ∈ U, DifferentiableAt ℝ Y x) (h : ∀ x ∈ U, VectorField.lieBracket ℝ X Y x = 0) {z : E}
    (hz : z ∈ W) {t : ℝ} (ht : t ∈ Icc 0 T) : fderiv ℝ (Φ t) z (Y z) = Y (Φ t z) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hγ := hΦ.solves z hz
  have hA : ContinuousOn (fun s => fderiv ℝ X (Φ s z)) (Icc 0 T) :=
    (hX.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγ.continuousOn hγ.inside
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hA
  have h1 : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => fderiv ℝ (Φ s) z (Y z) - Y (Φ s z))
      (fderiv ℝ X (Φ s z) (fderiv ℝ (Φ s) z (Y z) - Y (Φ s z))) (Icc 0 T) s := fun s hs => by
    have e1 := (flow_linearized hU hX hW hT hΦ hz hs).2.2.clm_apply
      (hasDerivWithinAt_const s (Icc 0 T) (Y z))
    have e2 := (hY _ (hγ.inside s hs)).hasFDerivAt.comp_hasDerivWithinAt s (hγ.moves s hs)
    refine (e1.sub e2).congr_deriv ?_
    have e3 := h _ (hγ.inside s hs)
    rw [VectorField.lieBracket, sub_eq_zero] at e3
    rw [e3, map_sub]
    simp
  have h2 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := K)
    (fun s hs => (h1 s hs).continuousWithinAt)
    (fun s hs => right_deriv (h1 s (Ico_subset_Icc_self hs)) hs)
    (by simp [(flow_linearized hU hX hW hT hΦ hz ⟨le_rfl, hT⟩).2.1, hΦ.start z hz])
    (fun s hs => (fderiv ℝ X (Φ s z)).le_of_opNorm_le (hK s (Ico_subset_Icc_self hs)) _) t ht
  exact sub_eq_zero.1 h2

/-- **Flows of commuting fields commute.** If `[X, Y] = 0` on `U`, it does not matter whether a point
goes first along `Y` for the time `s` and then along `X` for the time `t`, or the other way round, as
long as both ways stay where the flows are defined. -/
theorem flows_commute {X Y : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hY : ContDiffOn ℝ 1 Y U) (hW : IsOpen W) {T S : ℝ} {Φ Ψ : ℝ → E → E}
    (hΦ : IsFlow X U W T Φ) (hΨ : IsFlow Y U W S Ψ)
    (h : ∀ x ∈ U, VectorField.lieBracket ℝ X Y x = 0) {z : E} (hz : z ∈ W) {t s : ℝ}
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 S) (hzs : ∀ r ∈ Icc 0 s, Ψ r z ∈ W) (hzt : Φ t z ∈ W) :
    Φ t (Ψ s z) = Ψ s (Φ t z) := by
  have hYd : ∀ x ∈ U, DifferentiableAt ℝ Y x := fun x hx =>
    (hY.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hsub : Icc 0 s ⊆ Icc 0 S := Icc_subset_Icc_right hs.2
  have h1 : IsSolution Y U s fun r => Φ t (Ψ r z) := by
    refine ⟨fun r hr => (hΦ.solves _ (hzs r hr)).inside t ht, fun r hr => ?_⟩
    have a1 := (flow_linearized hU hX hW (ht.1.trans ht.2) hΦ (hzs r hr) ht).1.hasFDerivAt
    have a2 := ((hΨ.solves z hz).moves r (hsub hr)).mono hsub
    have a3 := a1.comp_hasDerivWithinAt r a2
    rw [dragged hU hX hW hΦ hYd h (hzs r hr) ht] at a3
    exact a3
  have h2 : IsSolution Y U s fun r => Ψ r (Φ t z) :=
    ⟨fun r hr => (hΨ.solves _ hzt).inside r (hsub hr),
      fun r hr => ((hΨ.solves _ hzt).moves r (hsub hr)).mono hsub⟩
  refine solution_unique hU hY h1 h2 ?_ ⟨hs.1, le_rfl⟩
  rw [hΨ.start z hz, hΨ.start _ hzt]

/-- **A flow exists near every point, for a short time.** -/
theorem exists_local_flow {X : E → E} {U : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U) {z : E}
    (hz : z ∈ U) : ∃ T > 0, ∃ r > 0, ∃ Φ : ℝ → E → E, IsFlow X U (ball z r) T Φ := by
  have hXz := hX.contDiffAt (hU.mem_nhds hz)
  obtain ⟨γ, h0, τ, hτ, h1⟩ :=
    hXz.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  have h2 : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ U := by
    have : ContinuousAt γ 0 := (h1 0 ⟨by linarith, by linarith⟩).continuousAt
    exact this.eventually_mem (by rw [h0]; exact hU.mem_nhds hz)
  obtain ⟨σ, hσ, h3⟩ := Metric.eventually_nhds_iff.1 h2
  set T := min τ σ / 2 with hT
  have hT0 : 0 < T := by positivity
  have hτ' : min τ σ ≤ τ := min_le_left _ _
  have hσ' : min τ σ ≤ σ := min_le_right _ _
  have h4 : IsSolution X U T γ := by
    refine ⟨fun t ht => h3 ?_, fun t ht => (h1 t ⟨?_, ?_⟩).hasDerivWithinAt⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    · linarith [ht.1]
    · linarith [ht.2]
  obtain ⟨r, hr, Φ, hΦ, -⟩ := exists_flow hU hX hT0.le h4
  rw [h0] at hΦ
  exact ⟨T, hT0, r, hr, Φ, hΦ⟩

/-- One side of a small parallelogram of flows. The point `p ε = z + ε a + o(ε)` is carried by the
flow of `F` in the time `ε` to `p ε + ε F(z) + ε² (DF(z) a + DF(z) F(z) / 2) + o(ε²)`. -/
theorem flow_step {F : E → E} {U W : Set E} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    (hW : IsOpen W) {T : ℝ} (hT : 0 < T) {Ξ : ℝ → E → E} (hΞ : IsFlow F U W T Ξ) {z : E}
    (hz : z ∈ W) {p : ℝ → E} {a : E}
    (hp : (fun ε => p ε - z - ε • a) =o[𝓝[>] 0] fun ε : ℝ => ε) :
    (fun ε => Ξ ε (p ε) - p ε - ε • F z -
      ε ^ 2 • (fderiv ℝ F z a + (1 / 2 : ℝ) • fderiv ℝ F z (F z))) =o[𝓝[>] 0]
        fun ε : ℝ => ε ^ 2 := by
  have hs0 : Ξ 0 z = z := hΞ.start z hz
  have hzU : z ∈ U := by
    have := (hΞ.solves z hz).inside 0 ⟨le_rfl, hT.le⟩
    rwa [hs0] at this
  set A := fderiv ℝ F z with hA
  set v := F z with hv
  have hd : HasFDerivAt F A z :=
    ((hF.contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero).hasFDerivAt
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  -- the size of all the errors
  set B := ‖v‖ + ‖a‖ + 2 + 2 * ‖A‖ with hB
  have hB0 : 0 < B := by positivity
  set κ := min 1 (c / B) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := min_le_left _ _
  have hκB : κ * B ≤ c := by
    calc κ * B ≤ c / B * B := by gcongr; exact min_le_right _ _
      _ = c := by field_simp
  have e1 : ∀ᶠ q in 𝓝 z, ‖F q - v - A (q - z)‖ ≤ κ * ‖q - z‖ :=
    (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO.1 hd)) hκ0
  have e2 : ∀ᶠ q in 𝓝 z, ‖F q - v‖ ≤ κ := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hd.continuousAt.tendsto).eventually_le_const hκ0
    simpa [hv] using this
  -- the flow stays near `z`
  have hcont := flow_continuousOn hU hF hT.le hΞ (0, z) ⟨⟨le_rfl, hT.le⟩, hz⟩
  have e3 : ∀ᶠ x : ℝ × E in 𝓝[Icc 0 T ×ˢ W] (0, z), ‖F (Ξ x.1 x.2) - v - A (Ξ x.1 x.2 - z)‖ ≤
      κ * ‖Ξ x.1 x.2 - z‖ ∧ ‖F (Ξ x.1 x.2) - v‖ ≤ κ := by
    have a1 : Tendsto (fun x : ℝ × E => Ξ x.1 x.2) (𝓝[Icc 0 T ×ˢ W] (0, z)) (𝓝 z) := by
      have a2 : Tendsto (fun x : ℝ × E => Ξ x.1 x.2) (𝓝[Icc 0 T ×ˢ W] (0, z)) (𝓝 (Ξ 0 z)) := hcont
      rwa [hs0] at a2
    exact a1.eventually (e1.and e2)
  obtain ⟨τ, hτ, h3⟩ := Metric.mem_nhdsWithin_iff.1 e3
  -- the points `p ε`
  have e4 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ‖p ε - z - ε • a‖ ≤ κ * ‖ε‖ := (Asymptotics.isLittleO_iff.1 hp) hκ0
  have e5 : Tendsto p (𝓝[>] 0) (𝓝 z) := by
    have a1 : Tendsto (fun ε : ℝ => (p ε - z - ε • a) + ε • a + z) (𝓝[>] 0)
        (𝓝 (0 + (0:ℝ) • a + z)) := by
      refine ((hp.trans_tendsto ?_).add ?_).add_const z
      · exact tendsto_id.mono_left nhdsWithin_le_nhds
      · exact (tendsto_id.mono_left nhdsWithin_le_nhds).smul_const a
    simpa using a1
  have e6 : ∀ᶠ ε in 𝓝[>] (0:ℝ), p ε ∈ W ∩ ball z τ :=
    e5.eventually_mem (inter_mem (hW.mem_nhds hz) (ball_mem_nhds z hτ))
  have e7 : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε < min T τ :=
    (eventually_lt_nhds (by positivity : (0:ℝ) < min T τ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [e4, e6, e7, self_mem_nhdsWithin] with ε h4 h6 h7 h0
  have hε : 0 < ε := h0
  rw [Real.norm_of_nonneg hε.le] at h4
  have hεT : ε < T := h7.trans_le (min_le_left _ _)
  have hsol := hΞ.solves (p ε) h6.1
  have hmem : ∀ s ∈ Icc 0 ε, s ∈ Icc 0 T := fun s hs => ⟨hs.1, hs.2.trans hεT.le⟩
  have hin : ∀ s ∈ Icc 0 ε, ‖F (Ξ s (p ε)) - v - A (Ξ s (p ε) - z)‖ ≤ κ * ‖Ξ s (p ε) - z‖ ∧
      ‖F (Ξ s (p ε)) - v‖ ≤ κ := fun s hs => by
    have a1 : ((s, p ε) : ℝ × E) ∈ ball ((0:ℝ), z) τ := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, h6.2⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (h7.trans_le (min_le_right _ _))
    exact h3 ⟨a1, hmem s hs, h6.1⟩
  have hder : ∀ s ∈ Icc 0 ε, HasDerivWithinAt (fun s => Ξ s (p ε)) (F (Ξ s (p ε))) (Icc 0 ε) s :=
    fun s hs => (hsol.moves s (hmem s hs)).mono (Icc_subset_Icc_right hεT.le)
  have hstart : Ξ 0 (p ε) = p ε := hΞ.start _ h6.1
  -- the first order
  have h8 : ∀ s ∈ Icc 0 ε, ‖Ξ s (p ε) - p ε - s • v‖ ≤ κ * s := by
    have a1 : ∀ s ∈ Icc 0 ε, HasDerivWithinAt (fun s => Ξ s (p ε) - s • v) (F (Ξ s (p ε)) - v)
        (Icc 0 ε) s := fun s hs => by
      simpa using (hder s hs).fun_sub ((hasDerivWithinAt_id s (Icc 0 ε)).smul_const v)
    intro s hs
    have := norm_image_sub_le_of_norm_deriv_right_le_segment
      (fun s hs => (a1 s hs).continuousWithinAt)
      (fun s hs => right_deriv (a1 s (Ico_subset_Icc_self hs)) hs)
      (fun s hs => (hin s (Ico_subset_Icc_self hs)).2) s hs
    rw [zero_smul, sub_zero, sub_zero, hstart] at this
    rwa [sub_right_comm]
  -- the second order
  have h9 : ∀ s ∈ Icc 0 ε, ‖F (Ξ s (p ε)) - v - ε • A a - s • A v‖ ≤ c * ε := by
    intro s hs
    have a1 := (hin s hs).1
    have a2 := h8 s hs
    have a3 : Ξ s (p ε) - z - s • v - ε • a =
        (Ξ s (p ε) - p ε - s • v) + (p ε - z - ε • a) := by abel
    have a4 : ‖Ξ s (p ε) - z - s • v - ε • a‖ ≤ 2 * κ * ε := by
      rw [a3]
      refine (norm_add_le _ _).trans ?_
      have : κ * s ≤ κ * ε := by gcongr; exact hs.2
      linarith
    have a5 : ‖Ξ s (p ε) - z‖ ≤ ε * (‖v‖ + ‖a‖ + 2) := by
      have b1 : Ξ s (p ε) - z = (Ξ s (p ε) - z - s • v - ε • a) + s • v + ε • a := by abel
      rw [b1]
      refine (norm_add₃_le).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs.1, Real.norm_of_nonneg hε.le]
      have b2 : s * ‖v‖ ≤ ε * ‖v‖ := by gcongr; exact hs.2
      have b3 : 2 * κ * ε ≤ 2 * 1 * ε := by gcongr
      linarith
    have a6 : F (Ξ s (p ε)) - v - ε • A a - s • A v =
        (F (Ξ s (p ε)) - v - A (Ξ s (p ε) - z)) + A (Ξ s (p ε) - z - s • v - ε • a) := by
      simp only [map_sub, map_smul]
      abel
    rw [a6]
    calc _ ≤ κ * ‖Ξ s (p ε) - z‖ + ‖A‖ * (2 * κ * ε) :=
          (norm_add_le _ _).trans (add_le_add a1 (A.le_opNorm_of_le a4))
      _ ≤ κ * (ε * (‖v‖ + ‖a‖ + 2)) + ‖A‖ * (2 * κ * ε) := by gcongr
      _ = κ * B * ε := by rw [hB]; ring
      _ ≤ c * ε := by gcongr
  have h10 : ∀ s ∈ Icc 0 ε, HasDerivWithinAt
      (fun s => Ξ s (p ε) - s • v - (s * ε) • A a - (s ^ 2 / 2) • A v)
      (F (Ξ s (p ε)) - v - ε • A a - s • A v) (Icc 0 ε) s := fun s hs => by
    have b1 := (hasDerivWithinAt_id s (Icc 0 ε)).smul_const v
    have b2 := ((hasDerivWithinAt_id s (Icc 0 ε)).mul_const ε).smul_const (A a)
    have b3 : HasDerivWithinAt (fun s : ℝ => s ^ 2 / 2) s (Icc 0 ε) s := by
      have := ((hasDerivAt_pow 2 s).div_const 2).hasDerivWithinAt (s := Icc 0 ε)
      refine this.congr_deriv ?_
      simp
    simpa using (((hder s hs).fun_sub b1).fun_sub b2).fun_sub (b3.smul_const (A v))
  have h11 := norm_image_sub_le_of_norm_deriv_right_le_segment
    (fun s hs => (h10 s hs).continuousWithinAt)
    (fun s hs => right_deriv (h10 s (Ico_subset_Icc_self hs)) hs)
    (fun s hs => h9 s (Ico_subset_Icc_self hs)) ε ⟨hε.le, le_rfl⟩
  have h12 : Ξ ε (p ε) - p ε - ε • v - ε ^ 2 • (A a + (1 / 2 : ℝ) • A v) =
      Ξ ε (p ε) - ε • v - (ε * ε) • A a - (ε ^ 2 / 2) • A v -
        (Ξ 0 (p ε) - (0:ℝ) • v - (0 * ε) • A a - ((0:ℝ) ^ 2 / 2) • A v) := by
    rw [hstart]
    module
  rw [h12, Real.norm_of_nonneg (by positivity)]
  refine h11.trans (le_of_eq ?_)
  ring

/-- **The gap of four short flows.** Go from `z` for the time `ε` along `X`, then along `Y`, then
back along `X`, then back along `Y`. The way does not close: the last point is `z + ε² [X, Y](z) +
o(ε²)`. -/
theorem gap {X Y : E → E} {U W : Set E} (hU : IsOpen U) (hX : ContDiffOn ℝ 1 X U)
    (hY : ContDiffOn ℝ 1 Y U) (hW : IsOpen W) {T : ℝ} (hT : 0 < T) {Φ Ψ Φ' Ψ' : ℝ → E → E}
    (hΦ : IsFlow X U W T Φ) (hΨ : IsFlow Y U W T Ψ) (hΦ' : IsFlow (fun x => -X x) U W T Φ')
    (hΨ' : IsFlow (fun x => -Y x) U W T Ψ') {z : E} (hz : z ∈ W) :
    (fun ε => Ψ' ε (Φ' ε (Ψ ε (Φ ε z))) - z - ε ^ 2 • VectorField.lieBracket ℝ X Y z) =o[𝓝[>] 0]
      fun ε : ℝ => ε ^ 2 := by
  have hsq : (fun ε : ℝ => ε ^ 2) =o[𝓝[>] 0] fun ε : ℝ => ε := by
    have : (fun ε : ℝ => ε ^ 2) =o[𝓝 0] fun ε : ℝ => ε ^ 1 :=
      Asymptotics.isLittleO_pow_pow (by norm_num)
    simpa using this.mono nhdsWithin_le_nhds
  -- from the second order to the first
  have first : ∀ {q p : ℝ → E} {a v b : E}, ((fun ε => p ε - z - ε • a) =o[𝓝[>] 0] fun ε : ℝ => ε) →
      ((fun ε => q ε - p ε - ε • v - ε ^ 2 • b) =o[𝓝[>] 0] fun ε : ℝ => ε ^ 2) →
      (fun ε => q ε - z - ε • (a + v)) =o[𝓝[>] 0] fun ε : ℝ => ε := by
    intro q p a v b h1 h2
    have h3 : (fun ε : ℝ => ε ^ 2 • b) =o[𝓝[>] 0] fun ε : ℝ => ε :=
      (Asymptotics.isBigO_of_le' (c := ‖b‖) _ fun ε => by
        rw [norm_smul, mul_comm]).trans_isLittleO hsq
    refine ((h1.add (h2.trans hsq)).add h3).congr_left fun ε => ?_
    module
  have hz0 : (fun ε : ℝ => z - z - ε • (0 : E)) =o[𝓝[>] 0] fun ε : ℝ => ε := by
    simp
  have r1 := flow_step hU hX hW hT hΦ hz hz0
  have p1 := first hz0 r1
  have r2 := flow_step hU hY hW hT hΨ hz p1
  have p2 := first p1 r2
  have r3 := flow_step hU hX.neg hW hT hΦ' hz p2
  have p3 := first p2 r3
  have r4 := flow_step hU hY.neg hW hT hΨ' hz p3
  refine (((r1.add r2).add r3).add r4).congr_left fun ε => ?_
  simp only [VectorField.lieBracket, fderiv_fun_neg, map_add, map_neg, neg_apply, map_zero]
  module

end Flows
