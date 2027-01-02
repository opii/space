/-
Implicit functions and Lagrange's multipliers
(lesson `implicit_function_lagrange_multipliers`).

* The inverse function: a linear map is invertible when its determinant is
  not zero (`invertible_iff_det`); the theorem for maps of class `Cᵏ`
  (`inverse_function`); the contraction behind it, in every Banach space
  (`inverse_contraction`); Newton's method, whose error is squared at each
  step (`newton`); what goes wrong without a hypothesis
  (`determinant_needed`, `continuity_needed`) and far from the point
  (`exp_map_not_global`).
* The implicit function: the theorem in Banach spaces (`implicit_function`)
  and for one equation with two unknowns (`implicit_two`), a simple
  eigenvalue as a smooth function of the matrix (`simple_eigenvalue`), and
  the folium of Descartes with its tangents and its crossing
  (`folium_slope`, `folium_vertical`, `folium_branches`).
* Level sets: near a regular point a level set is a graph
  (`level_set_is_graph`), and the velocities of the curves in it are the
  kernel of the differential (`tangent_is_kernel`). Spheres, the torus, the
  tip of a cone, the matrices of determinant one (`det_one_tangent`) and the
  rotations (`rotations_tangent`).
* Level sets as leaves and fibres: every point lies on exactly one level set
  (`fibres_partition`); near a regular point the level sets are parallel
  slices (`leaves_are_parallel`); the flow of `∇f/‖∇f‖²` carries each of
  them onto the next ones (`gradient_flow_moves_levels`,
  `flow_carries_fibres`); the spheres around a point
  (`punctured_space_is_product`); and the landscape `x³ - 3x + y²`, whose
  level set crosses itself at the pass (`pass_level_crosses`), has two
  pieces below the value of the pass and one piece above it
  (`fibre_below_pass`, `fibre_above_pass`).
* Lagrange's multipliers: the theorem in the two steps of its proof
  (`zero_on_tangent`, `forms_zero_on_kernel`, `lagrange`), the multiplier as
  a rate (`multiplier_rate`), the points of an ellipse nearest to its centre
  and farthest from it, the eigenvector of a symmetric matrix
  (`symmetric_eigenvector`), the largest product at a given sum
  (`largest_product`), and Gibbs's weights (`gibbs_from_lagrange`,
  `gibbs_largest`, `mean_fixes_beta`).
* The answers of the six exercises (`ex_…`).

`HasFDerivAt f L p` says that the linear map `L` is the differential of `f`
at `p`; `fderiv ℝ f p` is this map and `∇ f p` the gradient.
`ContDiffOn ℝ k f D` says that `f` is of class `Cᵏ` on `D`. For a map `G` of
pairs, `fderiv ℝ G (a, b) ∘L .inr ℝ E₁ E₂` is the differential in the second
variable alone. `velocities M p` is the set of the velocities at `p` of the
curves that stay in `M`. Decimals are enclosed between two bounds.
-/
import Mathlib

namespace IntroImplicit

open Filter Topology Set Metric
open scoped RealInnerProductSpace Gradient ContDiff

/-! ## The inverse function -/

section Inverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In finite dimension a linear map of a space into itself has an inverse
exactly when its determinant is not zero. -/
theorem invertible_iff_det [FiniteDimensional ℝ E] (L : E →L[ℝ] E) :
    L.IsInvertible ↔ L.det ≠ 0 := by
  constructor
  · rintro ⟨e, rfl⟩
    have h : (e.toLinearEquiv.symm : E →ₗ[ℝ] E) ∘ₗ
        (e.toLinearEquiv : E →ₗ[ℝ] E) = LinearMap.id := by
      ext x; simp
    have h1 := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_id] at h1
    exact right_ne_zero_of_mul_eq_one h1
  · intro h
    exact ⟨L.toContinuousLinearEquivOfDetNeZero h,
      L.coe_toContinuousLinearEquivOfDetNeZero h⟩

/-- **The inverse function theorem.** Let `f` be of class `Cᵏ`, `k ≥ 1`, on an
open set `D` of a space of finite dimension, with values in the same space,
and let `det Df(a) ≠ 0`. Then there are open sets `U ⊆ D` around `a` and `V`
around `f a` such that `f` is a one-to-one map of `U` onto `V`, its inverse
`g` is of class `Cᵏ` on `V`, and `Dg(f x) = Df(x)⁻¹` for every `x` in `U`. -/
theorem inverse_function [FiniteDimensional ℝ E] {k : ℕ∞ω} (hk : k ≠ 0)
    {f : E → E} {D : Set E} (hD : IsOpen D) (hf : ContDiffOn ℝ k f D) {a : E}
    (ha : a ∈ D) (hdet : (fderiv ℝ f a).det ≠ 0) :
    ∃ U V : Set E, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ f a ∈ V ∧ U ⊆ D ∧
      BijOn f U V ∧ ∃ g : E → E, (∀ x ∈ U, g (f x) = x) ∧
        ContDiffOn ℝ k g V ∧ ∀ x ∈ U, (fderiv ℝ f x).det ≠ 0 ∧
          HasFDerivAt g (fderiv ℝ f x).inverse (f x) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hfa : ContDiffAt ℝ k f a := hf.contDiffAt (hD.mem_nhds ha)
  have hfx : ∀ x ∈ D, HasFDerivAt f (fderiv ℝ f x) x := fun x hx =>
    ((hf.contDiffAt (hD.mem_nhds hx)).differentiableAt hk).hasFDerivAt
  obtain ⟨A, hA⟩ := (invertible_iff_det _).2 hdet
  have hAa : HasFDerivAt f (A : E →L[ℝ] E) a := by
    rw [hA]; exact hfx a ha
  set e := hfa.toOpenPartialHomeomorph f hAa hk with he
  have hcont : ContinuousOn (fun x => (fderiv ℝ f x).det) D :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hD
        (ENat.one_le_iff_ne_zero_withTop.2 hk))
  have hW : IsOpen (D ∩ (fun x => (fderiv ℝ f x).det) ⁻¹' {0}ᶜ) :=
    hcont.isOpen_inter_preimage hD isOpen_compl_singleton
  set W := D ∩ (fun x => (fderiv ℝ f x).det) ⁻¹' {0}ᶜ with hWdef
  set e' := e.restrOpen W hW with he'
  have hcoe : ∀ x, e' x = f x := fun x => rfl
  have hsrc : e'.source = e.source ∩ W := rfl
  have haU : a ∈ e'.source :=
    ⟨hfa.mem_toOpenPartialHomeomorph_source hAa hk, ha, hdet⟩
  have hder : ∀ x ∈ e'.source, (fderiv ℝ f x).det ≠ 0 ∧
      HasFDerivAt e'.symm (fderiv ℝ f x).inverse (f x) := by
    intro x hx
    have hxW : x ∈ W := hx.2
    refine ⟨hxW.2, ?_⟩
    obtain ⟨B, hB⟩ := (invertible_iff_det _).2 hxW.2
    rw [← hB, ContinuousLinearMap.inverse_equiv]
    refine e'.hasFDerivAt_symm (e'.map_source hx) ?_
    rw [show e'.symm (f x) = x from e'.left_inv hx, hB]
    exact hfx x hxW.1
  refine ⟨e'.source, e'.target, e'.open_source, e'.open_target, haU,
    e'.map_source haU, fun x hx => hx.2.1, e'.bijOn, e'.symm,
    fun x hx => e'.left_inv hx, ?_, hder⟩
  intro y hy
  have hx := e'.map_target hy
  obtain ⟨B, hB⟩ := (invertible_iff_det _).2 (hder _ hx).1
  refine (e'.contDiffAt_symm hy (f₀' := B) ?_ ?_).contDiffWithinAt
  · rw [hB]; exact hfx _ hx.2.1
  · exact hf.contDiffAt (hD.mem_nhds hx.2.1)

/-- **The proof is an iteration.** Let `f` be of class `C¹` near `a`, with the
invertible differential `A = Df(a)`, and let `T x = x + A⁻¹(y - f x)`. The
fixed points of `T` are the solutions of `f x = y`. There are `r > 0` and
`δ > 0` such that for every `y` with `|y - f a| < δ` the map `T` carries the
closed ball of the radius `r` around `a` into itself and halves distances
there; so the equation `f x = y` has exactly one solution in this ball, and
the iterates of `T` from `a` tend to it. -/
theorem inverse_contraction [CompleteSpace E] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {A : E ≃L[ℝ] F}
    {a : E} (hf : ContDiffAt ℝ 1 f a)
    (hA : HasFDerivAt f (A : E →L[ℝ] F) a) :
    ∃ r > 0, ∃ δ > 0, ∀ y ∈ ball (f a) δ,
      let T : E → E := fun x => x + A.symm (y - f x)
      (∀ x, T x = x ↔ f x = y) ∧
      (∀ x ∈ closedBall a r, T x ∈ closedBall a r) ∧
      (∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r,
        dist (T x) (T z) ≤ 1 / 2 * dist x z) ∧
      ∃ x ∈ closedBall a r, f x = y ∧
        (∀ z ∈ closedBall a r, f z = y → z = x) ∧
        Tendsto (fun n => T^[n] a) atTop (𝓝 x) := by
  have hs : HasStrictFDerivAt f (A : E →L[ℝ] F) a :=
    hf.hasStrictFDerivAt hA one_ne_zero
  set N : ℝ := ‖(A.symm : F →L[ℝ] E)‖ + 1 with hN
  have hN0 : 0 < N := by positivity
  have hAN : ∀ w : F, ‖A.symm w‖ ≤ N * ‖w‖ := fun w =>
    ((A.symm : F →L[ℝ] E).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w))
  have hc : 0 < (1 / (2 * N)).toNNReal := Real.toNNReal_pos.2 (by positivity)
  obtain ⟨s, hsa, hap⟩ := hs.approximates_deriv_on_nhds (Or.inr hc)
  obtain ⟨r, hr0, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hsa
  refine ⟨r, hr0, r / (2 * N), by positivity, fun y hy => ?_⟩
  intro T
  have hfix : ∀ x, T x = x ↔ f x = y := by
    intro x
    simp only [T, add_eq_left, map_eq_zero_iff _ A.symm.injective]
    rw [sub_eq_zero, eq_comm]
  have hT : ∀ x ∈ closedBall a r, ∀ z ∈ closedBall a r,
      dist (T x) (T z) ≤ 1 / 2 * dist x z := by
    intro x hx z hz
    have h1 : T x - T z = -A.symm (f x - f z - A (x - z)) := by
      simp only [T, map_sub, ContinuousLinearEquiv.symm_apply_apply]
      abel
    have h2 : ‖f x - f z - A (x - z)‖ ≤ 1 / (2 * N) * ‖x - z‖ := by
      have := hap x (hrs hx) z (hrs hz)
      rwa [Real.coe_toNNReal _ (by positivity)] at this
    rw [dist_eq_norm, dist_eq_norm, h1, norm_neg]
    calc ‖A.symm (f x - f z - A (x - z))‖
        ≤ N * ‖f x - f z - A (x - z)‖ := hAN _
      _ ≤ N * (1 / (2 * N) * ‖x - z‖) :=
          mul_le_mul_of_nonneg_left h2 hN0.le
      _ = 1 / 2 * ‖x - z‖ := by field_simp
  have ha : a ∈ closedBall a r := mem_closedBall_self hr0.le
  have hTa : dist (T a) a ≤ r / 2 := by
    rw [dist_eq_norm]
    simp only [T, add_sub_cancel_left]
    refine (hAN _).trans ?_
    have : ‖y - f a‖ ≤ r / (2 * N) := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hy).le
    calc N * ‖y - f a‖ ≤ N * (r / (2 * N)) :=
          mul_le_mul_of_nonneg_left this hN0.le
      _ = r / 2 := by field_simp
  have hmap : ∀ x ∈ closedBall a r, T x ∈ closedBall a r := by
    intro x hx
    have h1 := hT x hx a ha
    have h2 := dist_triangle (T x) (T a) a
    have h3 := mem_closedBall.1 hx
    rw [mem_closedBall]
    linarith
  refine ⟨hfix, hmap, hT, ?_⟩
  have hcon : ContractingWith (1 / 2)
      (MapsTo.restrict T (closedBall a r) (closedBall a r) hmap) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    change dist (T x) (T z) ≤ ((1 / 2 : NNReal) : ℝ) * dist (x : E) z
    simpa using hT x x.2 z z.2
  obtain ⟨x, hx, hxT, hlim, -⟩ := hcon.exists_fixedPoint'
    (isClosed_closedBall.isComplete) hmap ha (edist_ne_top _ _)
  refine ⟨x, hx, (hfix x).1 hxT, fun z hz hfz => ?_, hlim⟩
  have h1 := hT z hz x hx
  rw [(hfix z).2 hfz, show T x = x from hxT] at h1
  have h2 : dist z x = 0 := by linarith [dist_nonneg (x := z) (y := x)]
  exact dist_eq_zero.1 h2

/-- **Newton's method.** Let `f` be of class `C²` near `p`, with an invertible
differential `Df(p)`, and `y = f p`. The step is
`N x = x - Df(x)⁻¹ (f x - y)`. There are `ε > 0` and `C` such that from every
start at a distance below `ε` from `p` the iterates tend to `p`, and the error
of each step is at most `C` times the square of the error before. -/
theorem newton [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p)
    (hp : (fderiv ℝ f p).IsInvertible) :
    let N : E → E := fun x => x - (fderiv ℝ f x).inverse (f x - f p)
    ∃ ε > 0, ∃ C, ∀ x ∈ ball p ε, N x ∈ ball p ε ∧
      ‖N x - p‖ ≤ C * ‖x - p‖ ^ 2 ∧
      Tendsto (fun n => N^[n] x) atTop (𝓝 p) := by
  intro N
  -- the differential is Lipschitz near `p`
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
    hf.fderiv_right (by norm_num)
  obtain ⟨K, s, hs, hK⟩ := hd.exists_lipschitzOnWith
  -- the inverse of the differential is continuous at `p`
  have hinv : ContinuousAt (fun x => (fderiv ℝ f x).inverse) p :=
    ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (hp.contDiffAt_map_inverse (n := 0)).continuousAt hd.continuousAt
  set M : ℝ := ‖(fderiv ℝ f p).inverse‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have h1 : ∀ᶠ x in 𝓝 p, ‖(fderiv ℝ f x).inverse‖ < M :=
    hinv.norm.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ x in 𝓝 p, (fderiv ℝ f x).IsInvertible :=
    hd.continuousAt.eventually hp.eventually_nhds
  have h3 : ∀ᶠ x in 𝓝 p, HasFDerivAt f (fderiv ℝ f x) x := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact (hx.differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨r, hr0, hr⟩ := Metric.eventually_nhds_iff_ball.1
    ((h1.and h2).and (h3.and hs))
  set C : ℝ := M * K with hC
  have hC0 : 0 ≤ C := by positivity
  have key : ∀ x ∈ ball p r, ‖N x - p‖ ≤ C * ‖x - p‖ ^ 2 := by
    intro x hx
    obtain ⟨⟨hx1, hx2⟩, -, -⟩ := hr x hx
    have e : N x - p =
        (fderiv ℝ f x).inverse (f p - f x - fderiv ℝ f x (p - x)) := by
      simp only [N, map_sub, hx2.inverse_apply_self]
      abel
    have hseg : segment ℝ x p ⊆ ball p r :=
      (convex_ball p r).segment_subset hx (mem_ball_self hr0)
    have h4 : ‖f p - f x - fderiv ℝ f x (p - x)‖ ≤
        K * ‖x - p‖ * ‖p - x‖ := by
      have hc := convex_segment (𝕜 := ℝ) x p
      refine hc.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f' := fderiv ℝ f) (fun z hz => ?_) (fun z hz => ?_)
        (left_mem_segment ℝ x p) (right_mem_segment ℝ x p)
      · exact (hr z (hseg hz)).2.1.hasFDerivWithinAt
      · have h5 := hK.norm_sub_le (hr z (hseg hz)).2.2 (hr x hx).2.2
        refine h5.trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
        have h6 := norm_sub_le_of_mem_segment hz
        rwa [norm_sub_rev p x] at h6
    rw [e]
    calc ‖(fderiv ℝ f x).inverse (f p - f x - fderiv ℝ f x (p - x))‖
        ≤ M * ‖f p - f x - fderiv ℝ f x (p - x)‖ :=
          ((fderiv ℝ f x).inverse.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hx1.le (norm_nonneg _))
      _ ≤ M * (K * ‖x - p‖ * ‖p - x‖) :=
          mul_le_mul_of_nonneg_left h4 hM0.le
      _ = C * ‖x - p‖ ^ 2 := by rw [norm_sub_rev p x, hC]; ring
  set ε : ℝ := min r (1 / (2 * (C + 1))) with hε
  have hε0 : 0 < ε := lt_min hr0 (by positivity)
  have hhalf : ∀ x ∈ ball p ε, ‖N x - p‖ ≤ 1 / 2 * ‖x - p‖ := by
    intro x hx
    have hx' : ‖x - p‖ < ε := by rwa [← dist_eq_norm]
    have h7 : C * ‖x - p‖ ≤ 1 / 2 := by
      have h8 : ‖x - p‖ ≤ 1 / (2 * (C + 1)) :=
        hx'.le.trans (min_le_right _ _)
      calc C * ‖x - p‖ ≤ (C + 1) * (1 / (2 * (C + 1))) :=
            mul_le_mul (by linarith) h8 (norm_nonneg _) (by linarith)
        _ = 1 / 2 := by field_simp
    refine (key x (ball_subset_ball (min_le_left _ _) hx)).trans ?_
    nlinarith [norm_nonneg (x - p)]
  have hmap : ∀ x ∈ ball p ε, N x ∈ ball p ε := by
    intro x hx
    have h9 := hhalf x hx
    have hx' : ‖x - p‖ < ε := by rwa [← dist_eq_norm]
    rw [mem_ball, dist_eq_norm]
    linarith [norm_nonneg (x - p)]
  refine ⟨ε, hε0, C, fun x hx => ⟨hmap x hx,
    key x (ball_subset_ball (min_le_left _ _) hx), ?_⟩⟩
  have hit : ∀ n, N^[n] x ∈ ball p ε ∧
      ‖N^[n] x - p‖ ≤ (1 / 2) ^ n * ‖x - p‖ := by
    intro n
    induction n with
    | zero => exact ⟨hx, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hmap _ ih.1, (hhalf _ ih.1).trans ?_⟩
      rw [pow_succ']
      linarith [ih.2]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hit n).2) ?_
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).mul_const ‖x - p‖
  simpa using this

/-- For one equation `x² = c` Newton's step is Heron's: `x ↦ (x + c/x)/2`. -/
theorem newton_heron {x : ℝ} (hx : x ≠ 0) (c : ℝ) :
    x - (fderiv ℝ (fun t : ℝ => t ^ 2) x).inverse (x ^ 2 - c) =
      (x + c / x) / 2 := by
  have hd : HasFDerivAt (fun t : ℝ => t ^ 2)
      ((2 * x) • ContinuousLinearMap.id ℝ ℝ) x := by
    refine (hasDerivAt_pow 2 x).hasFDerivAt.congr_fderiv ?_
    ext
    simp
  rw [hd.fderiv, ContinuousLinearMap.inverse_eq
    (g := (2 * x)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (by ext; simp; field_simp)
    (by ext; simp; field_simp)]
  change x - (2 * x)⁻¹ * (x ^ 2 - c) = _
  field_simp
  ring

/-- **The determinant must not vanish.** If `f` has near `a` an inverse `g`,
and both have a differential (at `a` and at `f a`), then `det Df(a) ≠ 0`: the
chain rule says `Dg · Df = I`. -/
theorem determinant_needed [FiniteDimensional ℝ E] {f g : E → E} {a : E}
    (hf : DifferentiableAt ℝ f a) (hg : DifferentiableAt ℝ g (f a))
    (h : ∀ᶠ x in 𝓝 a, g (f x) = x) : (fderiv ℝ f a).det ≠ 0 := by
  have h1 := hg.hasFDerivAt.comp a hf.hasFDerivAt
  have h2 : HasFDerivAt (fun x : E => x)
      (fderiv ℝ g (f a) ∘L fderiv ℝ f a) a :=
    h1.congr_of_eventuallyEq (h.mono fun x hx => hx.symm)
  have h3 := h2.unique (hasFDerivAt_id a)
  have h4 : LinearMap.det ((fderiv ℝ g (f a) : E →ₗ[ℝ] E) ∘ₗ
      (fderiv ℝ f a : E →ₗ[ℝ] E)) = LinearMap.det (LinearMap.id) :=
    congrArg (fun L : E →L[ℝ] E => LinearMap.det (L : E →ₗ[ℝ] E)) h3
  rw [LinearMap.det_comp, LinearMap.det_id] at h4
  exact right_ne_zero_of_mul_eq_one h4

/-- **An inverse without a derivative.** The cube is one-to-one on the whole
line, but its derivative at `0` is `0`, and no inverse of it, that is, no
function `g` with `g(x³) = x`, has a derivative at `0`. -/
theorem cube_root : Function.Injective (fun x : ℝ => x ^ 3) ∧
    HasDerivAt (fun x : ℝ => x ^ 3) 0 0 ∧
    ∀ g : ℝ → ℝ, (∀ x, g (x ^ 3) = x) → ¬ DifferentiableAt ℝ g 0 := by
  have hc : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  refine ⟨(Odd.strictMono_pow (by decide)).injective, hc, fun g hg hd => ?_⟩
  have h0 : HasDerivAt g (deriv g 0) ((0 : ℝ) ^ 3) := by
    simpa using hd.hasDerivAt
  have h1 : HasDerivAt (fun x : ℝ => g (x ^ 3)) (deriv g 0 * 0) 0 :=
    HasDerivAt.comp (0 : ℝ) h0 hc
  have h2 : HasDerivAt (fun x : ℝ => x) (deriv g 0 * 0) 0 :=
    h1.congr_of_eventuallyEq (.of_forall fun x => (hg x).symm)
  have h3 := h2.unique (hasDerivAt_id (0 : ℝ))
  simp at h3

/-- **In one variable local is global.** If `f' ≠ 0` at every point of an
interval, then `f` is one-to-one on the whole interval, by Rolle's theorem. -/
theorem one_variable_global {f f' : ℝ → ℝ} {s : Set ℝ} (hs : s.OrdConnected)
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x) (h0 : ∀ x ∈ s, f' x ≠ 0) :
    InjOn f s := by
  have key : ∀ x ∈ s, ∀ y ∈ s, x < y → f x ≠ f y := by
    intro x hx y hy hxy he
    have hsub : Icc x y ⊆ s := hs.out hx hy
    obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hxy
      (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt) he
      (fun t ht => hf t (hsub (Ioo_subset_Icc_self ht)))
    exact h0 c (hsub (Ioo_subset_Icc_self hc)) hc0
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact absurd he (key x hx y hy h)
  · exact h
  · exact absurd he.symm (key y hy x hx h)

/-- **The derivative must be continuous.** `f(x) = x + 2x² sin(1/x)`,
`f(0) = 0`, has the derivative `1` at `0`, but the derivative `-1` at the
points `1/(2πj)`, and it is not one-to-one in any interval around `0`. -/
theorem continuity_needed :
    let f : ℝ → ℝ := fun x => x + 2 * x ^ 2 * Real.sin (1 / x)
    HasDerivAt f 1 0 ∧
      (∀ x : ℝ, x ≠ 0 → HasDerivAt f
        (1 + 4 * x * Real.sin (1 / x) - 2 * Real.cos (1 / x)) x) ∧
      (∀ j : ℕ, 0 < j → HasDerivAt f (-1) (1 / (2 * Real.pi * j))) ∧
      ∀ ε > 0, ¬ InjOn f (Ioo (-ε) ε) := by
  intro f
  have h0 : HasDerivAt f 1 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have e : (fun h : ℝ => f (0 + h) - f 0 - h • (1 : ℝ)) =
        fun h => h * (2 * h * Real.sin (1 / h)) := by
      funext h; simp [f]; ring
    rw [e]
    have h1 : Tendsto (fun h : ℝ => 2 * h * Real.sin (1 / h)) (𝓝 0)
        (𝓝 0) := by
      refine squeeze_zero_norm (a := fun h : ℝ => 2 * |h|) (fun h => ?_) ?_
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_two]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      · have : Continuous fun h : ℝ => 2 * |h| := by fun_prop
        simpa using this.tendsto 0
    simpa using (Asymptotics.isBigO_refl (fun h : ℝ => h) (𝓝 0)).mul_isLittleO
      ((Asymptotics.isLittleO_one_iff ℝ).2 h1)
  have h1 : ∀ x : ℝ, x ≠ 0 → HasDerivAt f
      (1 + 4 * x * Real.sin (1 / x) - 2 * Real.cos (1 / x)) x := by
    intro x hx
    have h2 : HasDerivAt (fun x : ℝ => 1 / x) (-(x ^ 2)⁻¹) x := by
      simpa using hasDerivAt_inv hx
    have h3 := (hasDerivAt_id' x).add
      (((hasDerivAt_pow 2 x).const_mul 2).mul h2.sin)
    refine h3.congr_deriv ?_
    field_simp
    ring
  have h2 : ∀ j : ℕ, 0 < j →
      HasDerivAt f (-1) (1 / (2 * Real.pi * j)) := by
    intro j hj
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj
    have hpi := Real.pi_pos
    refine (h1 _ (by positivity)).congr_deriv ?_
    rw [one_div_one_div, show 2 * Real.pi * (j : ℝ) = j * (2 * Real.pi) by
      ring, Real.cos_nat_mul_two_pi, show (j : ℝ) * (2 * Real.pi) =
        ((2 * j : ℕ) : ℝ) * Real.pi by push_cast; ring, Real.sin_nat_mul_pi]
    norm_num
  refine ⟨h0, h1, h2, fun ε hε hinj => ?_⟩
  have hd : ∀ x ∈ Ioo (-ε) ε, ∃ m, HasDerivAt f m x := by
    intro x _
    by_cases hx : x = 0
    · exact ⟨1, hx ▸ h0⟩
    · exact ⟨_, h1 x hx⟩
  have hc : ContinuousOn f (Ioo (-ε) ε) := fun x hx =>
    (hd x hx).choose_spec.continuousAt.continuousWithinAt
  -- a point near `0` where the derivative is `-1`
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  set k : ℝ := 2 * Real.pi * (n + 1 : ℕ) with hk
  have hpi := Real.pi_gt_three
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hk1 : 1 / ε < k := by
    rw [hk]; push_cast; nlinarith
  have hk0 : 0 < k := lt_trans (by positivity) hk1
  have hxm : 1 / k ∈ Ioo (-ε) ε :=
    ⟨lt_trans (neg_lt_zero.2 hε) (by positivity),
      (one_div_lt hk0 hε).2 hk1⟩
  have h3 : HasDerivAt f (-1) (1 / k) := h2 (n + 1) n.succ_pos
  have h0m : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.2 hε, hε⟩
  have hacc : ∀ x ∈ Ioo (-ε) ε, AccPt x (𝓟 (Ioo (-ε) ε)) := fun x hx =>
    isOpen_Ioo.preperfect x hx
  rcases hc.strictMonoOn_of_injOn_Ioo (by linarith) hinj with h | h
  · have := h3.hasDerivWithinAt.nonneg_of_monotoneOn (hacc _ hxm)
      h.monotoneOn
    linarith
  · have := h0.hasDerivWithinAt.nonpos_of_antitoneOn (hacc _ h0m)
      h.antitoneOn
    linarith

/-- The map `(x, y) ↦ (eˣ cos y, eˣ sin y)` of the plane. -/
noncomputable def expMap (p : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (p 0) * Real.cos (p 1), Real.exp (p 0) * Real.sin (p 1)]

/-- **Local, everywhere.** The Jacobian matrix of `(eˣ cos y, eˣ sin y)` has
the determinant `e²ˣ`, which is never `0`. -/
theorem exp_map_jacobian (p : Fin 2 → ℝ) :
    let J := !![Real.exp (p 0) * Real.cos (p 1),
        -(Real.exp (p 0) * Real.sin (p 1));
      Real.exp (p 0) * Real.sin (p 1), Real.exp (p 0) * Real.cos (p 1)]
    HasFDerivAt expMap (Matrix.toLin' J).toContinuousLinearMap p ∧
      J.det = Real.exp (2 * p 0) ∧ J.det ≠ 0 := by
  intro J
  have hdet : J.det = Real.exp (2 * p 0) := by
    have := Real.sin_sq_add_cos_sq (p 1)
    simp only [J, Matrix.det_fin_two_of, two_mul, Real.exp_add]
    linear_combination (Real.exp (p 0) * Real.exp (p 0)) * this
  refine ⟨?_, hdet, by rw [hdet]; exact (Real.exp_pos _).ne'⟩
  have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0)
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 0 p
  have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1)
      (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ) p :=
    hasFDerivAt_apply 1 p
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (h0.exp.mul h1.cos).congr_fderiv ?_
    ext v
    simp [J, dotProduct]
    ring
  · refine (h0.exp.mul h1.sin).congr_fderiv ?_
    ext v
    simp [J, dotProduct]
    ring

/-- **Not global.** `(eˣ cos y, eˣ sin y)` does not change when `y` grows by
`2π`, so it is not one-to-one; its values are all the points of the plane
except `0`. -/
theorem exp_map_not_global :
    (∀ x y : ℝ, expMap ![x, y + 2 * Real.pi] = expMap ![x, y]) ∧
      ¬ Function.Injective expMap ∧ range expMap = {0}ᶜ := by
  have h : ∀ x y : ℝ, expMap ![x, y + 2 * Real.pi] = expMap ![x, y] := by
    intro x y
    simp [expMap]
  refine ⟨h, fun hi => ?_, ?_⟩
  · have h1 := congrFun (hi (h 0 0)) 1
    simp [Real.pi_ne_zero] at h1
  · ext q
    simp only [mem_range, mem_compl_iff, mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩ h0
      have h1 := congrFun h0 0
      have h2 := congrFun h0 1
      simp only [expMap, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, mul_eq_zero, (Real.exp_pos _).ne', false_or] at h1 h2
      have := Real.sin_sq_add_cos_sq (p 1)
      rw [h1, h2] at this
      norm_num at this
    · intro hq
      set z : ℂ := ⟨q 0, q 1⟩ with hz
      have hz0 : z ≠ 0 := by
        intro h0
        apply hq
        ext i
        fin_cases i
        · simpa using congrArg Complex.re h0
        · simpa using congrArg Complex.im h0
      refine ⟨![Real.log ‖z‖, z.arg], ?_⟩
      have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      ext i
      fin_cases i
      · simp only [expMap, Fin.zero_eta, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.exp_log hn]
        exact Complex.norm_mul_cos_arg z
      · simp only [expMap, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Real.exp_log hn]
        exact Complex.norm_mul_sin_arg z

end Inverse

/-- The left sides of the system `x² + y = c₁`, `x + y² = c₂`. -/
def system (p : Fin 2 → ℝ) : Fin 2 → ℝ := ![p 0 ^ 2 + p 1, p 0 + p 1 ^ 2]

/-- The Jacobian matrix of the system, with the rows `(2x, 1)`, `(1, 2y)`. -/
def systemJ (p : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * p 0, 1; 1, 2 * p 1]

/-- **The worked example.** The system `x² + y = 3`, `x + y² = 5` has the
solution `(1, 2)`, where its Jacobian matrix has the determinant `7`. For the
right side `(3.1, 5)` the linear approximation moves the solution by
`(2/35, -1/70)`, to `(1.0571…, 1.9857…)`. -/
theorem system_example :
    (∀ p, HasFDerivAt system
      (Matrix.toLin' (systemJ p)).toContinuousLinearMap p) ∧
    system ![1, 2] = ![3, 5] ∧ systemJ ![1, 2] = !![2, 1; 1, 4] ∧
    (systemJ ![1, 2]).det = 7 ∧
    (systemJ ![1, 2])⁻¹.mulVec (![3.1, 5] - ![3, 5]) = ![2 / 35, -1 / 70] ∧
    |(1 + 2 / 35 : ℝ) - 1.0571| < 0.00005 ∧
    |(2 - 1 / 70 : ℝ) - 1.9857| < 0.00005 := by
  have hJ : systemJ ![1, 2] = !![2, 1; 1, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [systemJ]
  refine ⟨fun p => ?_, ?_, hJ, ?_, ?_, ?_, ?_⟩
  · have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0)
        (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) p :=
      hasFDerivAt_apply 0 p
    have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1)
        (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ) p :=
      hasFDerivAt_apply 1 p
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine ((h0.pow 2).add h1).congr_fderiv ?_
      ext v
      simp [systemJ, dotProduct]
    · refine (h0.add (h1.pow 2)).congr_fderiv ?_
      ext v
      simp [systemJ, dotProduct]
  · ext i; fin_cases i <;> norm_num [system]
  · rw [hJ, Matrix.det_fin_two_of]; norm_num
  · rw [hJ, Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of]
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct]
  · rw [abs_lt]; constructor <;> norm_num
  · rw [abs_lt]; constructor <;> norm_num

/-- **The sanity check.** Near `(1, 2)`, at a distance of at most `0.1` in
each coordinate, the system `x² + y = 3.1`, `x + y² = 5` has exactly one
solution; it is `(1.055415…, 1.986097…)`. Newton's second step, from
`(37/35, 139/70)`, meets it with an error below `2 · 10⁻⁶` in each
coordinate. -/
theorem system_solution : ∃ x y : ℝ, (x ^ 2 + y = 3.1 ∧ x + y ^ 2 = 5) ∧
    (1.055415 < x ∧ x < 1.055416) ∧ (1.986097 < y ∧ y < 1.986098) ∧
    (∀ x' y' : ℝ, x' ^ 2 + y' = 3.1 → x' + y' ^ 2 = 5 →
      |x' - 1| ≤ 0.1 → |y' - 2| ≤ 0.1 → x' = x ∧ y' = y) ∧
    let q : Fin 2 → ℝ := ![37 / 35, 139 / 70]
    let q' := q - (systemJ q)⁻¹.mulVec (system q - ![3.1, 5])
    |q' 0 - x| < 0.000002 ∧ |q' 1 - y| < 0.000002 := by
  have hc : Continuous fun x : ℝ => x + (3.1 - x ^ 2) ^ 2 := by fun_prop
  obtain ⟨x, hx, hxe⟩ := intermediate_value_Icc'
    (f := fun x : ℝ => x + (3.1 - x ^ 2) ^ 2)
    (show (1.0554156 : ℝ) ≤ 1.0554157 by norm_num) hc.continuousOn
    (show (5 : ℝ) ∈ Icc _ _ by constructor <;> norm_num)
  simp only at hxe
  have hx1 := hx.1
  have hx2 := hx.2
  have hs1 : (1.0554156 : ℝ) ^ 2 ≤ x ^ 2 := by gcongr
  have hs2 : x ^ 2 ≤ (1.0554157 : ℝ) ^ 2 := by gcongr
  have hy1 : (1.9860976 : ℝ) < 3.1 - x ^ 2 := by
    have : (1.0554157 : ℝ) ^ 2 < 3.1 - 1.9860976 := by norm_num
    linarith
  have hy2 : 3.1 - x ^ 2 < (1.986098 : ℝ) := by
    have : 3.1 - (1.986098 : ℝ) < 1.0554156 ^ 2 := by norm_num
    linarith
  refine ⟨x, 3.1 - x ^ 2, ⟨by ring, hxe⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro x' y' h1 h2 h3 h4
    rw [abs_le] at h3 h4
    have e : (x' - x) * (1 - (x' + x) * (y' + (3.1 - x ^ 2))) = 0 := by
      have e1 : y' = 3.1 - x' ^ 2 := by linarith
      subst e1
      linear_combination h2 - hxe
    have hneg : 1 - (x' + x) * (y' + (3.1 - x ^ 2)) < 0 := by
      nlinarith [h3.1, h4.1]
    rcases mul_eq_zero.1 e with h | h
    · have : x' = x := by linarith
      subst this
      exact ⟨rfl, by linarith⟩
    · linarith
  · intro q q'
    have hq' : q' = ![37 / 35 - (139 / 35 * (4 / 1225) - 1 / 4900) /
        (9061 / 1225), 139 / 70 - (74 / 35 * (1 / 4900) - 4 / 1225) /
        (9061 / 1225)] := by
      simp only [q', q, systemJ, system, Matrix.inv_def,
        Matrix.det_fin_two_of, Matrix.adjugate_fin_two_of]
      ext i
      fin_cases i <;> norm_num [Matrix.mulVec, dotProduct]
    rw [hq']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rw [abs_lt]; constructor <;> norm_num <;> linarith
    · rw [abs_lt]; constructor <;> norm_num <;> linarith

/-! ## The implicit function -/

section Implicit

variable {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [CompleteSpace E₂] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- **The implicit function theorem.** Let `G(x, y)` be of class `Cᵏ`,
`k ≥ 1`, on an open set `D`, let `(a, b)` lie in `D`, and let the
partial differential `G_y(a, b)`, a linear map from the space of the unknowns
`y` to the space of the values, be invertible. Then there are open sets `U`
around `a` and `V` around `b` such that for every `x` in `U` the equation
`G(x, y) = G(a, b)` has exactly one solution `y = g x` in `V`; the function
`g` is of class `Cᵏ`, and `Dg(x) = -G_y⁻¹ G_x`, taken at `(x, g x)`. -/
theorem implicit_function {k : ℕ∞ω} (hk : k ≠ 0) {G : E₁ × E₂ → F}
    {D : Set (E₁ × E₂)} (hD : IsOpen D) (hG : ContDiffOn ℝ k G D) {a : E₁}
    {b : E₂} (hab : (a, b) ∈ D)
    (hy : (fderiv ℝ G (a, b) ∘L .inr ℝ E₁ E₂).IsInvertible) :
    ∃ U : Set E₁, ∃ V : Set E₂, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ b ∈ V ∧
      U ×ˢ V ⊆ D ∧ ∃ g : E₁ → E₂, g a = b ∧
        (∀ x ∈ U, g x ∈ V ∧ ∀ y ∈ V, G (x, y) = G (a, b) ↔ y = g x) ∧
        ContDiffOn ℝ k g U ∧ ∀ x ∈ U,
          (fderiv ℝ G (x, g x) ∘L .inr ℝ E₁ E₂).IsInvertible ∧
          HasFDerivAt g (-(fderiv ℝ G (x, g x) ∘L .inr ℝ E₁ E₂).inverse ∘L
            (fderiv ℝ G (x, g x) ∘L .inl ℝ E₁ E₂)) x := by
  have h1k : 1 ≤ k := ENat.one_le_iff_ne_zero_withTop.2 hk
  have hGa : ContDiffAt ℝ k G (a, b) := hG.contDiffAt (hD.mem_nhds hab)
  set g := hGa.implicitFunction hk hy with hg
  have hga : g a = b := hGa.implicitFunction_apply_self hk hy
  have hev := hGa.eventually_apply_eq_iff_implicitFunction hk hy
  have hinv : ∀ᶠ v in 𝓝 (a, b),
      (fderiv ℝ G v ∘L .inr ℝ E₁ E₂).IsInvertible := by
    have hc : ContinuousAt (fun v => fderiv ℝ G v ∘L .inr ℝ E₁ E₂)
        (a, b) :=
      (hGa.continuousAt_fderiv hk).clm_comp continuousAt_const
    exact hc.eventually hy.eventually_nhds
  obtain ⟨U₀, V₀, hU₀, haU₀, hV₀, hbV₀, hsub⟩ := mem_nhds_prod_iff'.1
    (hev.and (hinv.and (hD.mem_nhds hab)))
  have hgC : ContDiffAt ℝ k g a := hGa.contDiffAt_implicitFunction hk hy
  have hnear : ∀ᶠ x in 𝓝 a, x ∈ U₀ ∧ g x ∈ V₀ ∧ ContinuousAt g x := by
    have h1 : ∀ᶠ x in 𝓝 a, ContinuousAt g x := by
      filter_upwards [(hgC.of_le h1k).eventually (by simp)] with x hx
      exact hx.continuousAt
    have h2 : ∀ᶠ x in 𝓝 a, x ∈ U₀ := hU₀.mem_nhds haU₀
    have h3 : ∀ᶠ x in 𝓝 a, g x ∈ V₀ := by
      refine hgC.continuousAt.eventually ?_
      rw [hga]
      exact hV₀.mem_nhds hbV₀
    exact h2.and (h3.and h1)
  obtain ⟨U, hUsub, hU, haU⟩ := _root_.eventually_nhds_iff.1 hnear
  have hloc : ∀ x₁ ∈ U, ContDiffAt ℝ k g x₁ ∧
      (fderiv ℝ G (x₁, g x₁) ∘L .inr ℝ E₁ E₂).IsInvertible ∧
      HasFDerivAt g (-(fderiv ℝ G (x₁, g x₁) ∘L .inr ℝ E₁ E₂).inverse ∘L
        (fderiv ℝ G (x₁, g x₁) ∘L .inl ℝ E₁ E₂)) x₁ := by
    intro x₁ hx₁
    obtain ⟨hx₁U, hx₁V, hx₁c⟩ := hUsub x₁ hx₁
    have hp := hsub (mk_mem_prod hx₁U hx₁V)
    have hGp : ContDiffAt ℝ k G (x₁, g x₁) :=
      hG.contDiffAt (hD.mem_nhds hp.2.2)
    have hyp := hp.2.1
    have hval : ∀ x ∈ U, G (x, g x) = G (a, b) := fun x hx =>
      (hsub (mk_mem_prod (hUsub x hx).1 (hUsub x hx).2.1)).1.2 rfl
    have hev₁ := hGp.eventually_apply_eq_iff_implicitFunction hk hyp
    have hgr : Tendsto (fun x => (x, g x)) (𝓝 x₁) (𝓝 (x₁, g x₁)) :=
      (continuousAt_id.prodMk hx₁c)
    have heq : g =ᶠ[𝓝 x₁] hGp.implicitFunction hk hyp := by
      filter_upwards [hgr.eventually hev₁, hU.mem_nhds hx₁] with x hx hxU
      exact (hx.1 ((hval x hxU).trans (hval x₁ hx₁).symm)).symm
    refine ⟨(hGp.contDiffAt_implicitFunction hk hyp).congr_of_eventuallyEq
      heq, hyp, ?_⟩
    exact (hGp.hasStrictFDerivAt_implicitFunction hk
      hyp).hasFDerivAt.congr_of_eventuallyEq heq
  refine ⟨U, V₀, hU, hV₀, haU, hbV₀, fun v hv => ?_, g, hga, fun x hx => ?_,
    fun x hx => (hloc x hx).1.contDiffWithinAt, fun x hx => (hloc x hx).2⟩
  · exact (hsub (mk_mem_prod (hUsub _ hv.1).1 hv.2)).2.2
  · refine ⟨(hUsub x hx).2.1, fun y hyV => ?_⟩
    rw [(hsub (mk_mem_prod (hUsub x hx).1 hyV)).1]
    exact eq_comm

/-- The two partial derivatives are the values of the differential on the
unit vectors of the axes. -/
theorem partial_derivatives {G : ℝ × ℝ → ℝ} {a b : ℝ}
    (hG : DifferentiableAt ℝ G (a, b)) :
    HasDerivAt (fun x => G (x, b)) (fderiv ℝ G (a, b) (1, 0)) a ∧
      HasDerivAt (fun y => G (a, y)) (fderiv ℝ G (a, b) (0, 1)) b := by
  constructor
  · exact hG.hasFDerivAt.comp_hasDerivAt (f := fun x : ℝ => (x, b)) a
      ((hasDerivAt_id a).prodMk (hasDerivAt_const a b))
  · exact hG.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => (a, y)) b
      ((hasDerivAt_const b a).prodMk (hasDerivAt_id b))

/-- **One equation in the plane.** Let `F` be of class `Cᵏ`, `k ≥ 1`, on an
open set that contains `(a, b)`, let `F(a, b) = 0` and `F_y(a, b) ≠ 0`. Then
there is a rectangle around `(a, b)` in which the equation `F(x, y) = 0`
describes the graph of a function `g` of class `Cᵏ`, and
`g'(x) = -F_x/F_y`, taken at `(x, g x)`. -/
theorem implicit_two {k : ℕ∞ω} (hk : k ≠ 0) {F : ℝ × ℝ → ℝ}
    {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hF : ContDiffOn ℝ k F D) {a b : ℝ}
    (hab : (a, b) ∈ D) (h0 : F (a, b) = 0)
    (hy : fderiv ℝ F (a, b) (0, 1) ≠ 0) :
    ∃ ε > 0, ∃ δ > 0, ∃ g : ℝ → ℝ, g a = b ∧
      ContDiffOn ℝ k g (Ioo (a - ε) (a + ε)) ∧
      ∀ x ∈ Ioo (a - ε) (a + ε), g x ∈ Ioo (b - δ) (b + δ) ∧
        (∀ y ∈ Ioo (b - δ) (b + δ), F (x, y) = 0 ↔ y = g x) ∧
        fderiv ℝ F (x, g x) (0, 1) ≠ 0 ∧
        HasDerivAt g (-(fderiv ℝ F (x, g x) (1, 0) /
          fderiv ℝ F (x, g x) (0, 1))) x := by
  have hlin : ∀ (L : ℝ × ℝ →L[ℝ] ℝ), L (0, 1) ≠ 0 →
      (L ∘L .inr ℝ ℝ ℝ).IsInvertible ∧
      (L ∘L .inr ℝ ℝ ℝ).inverse = (L (0, 1))⁻¹ • .id ℝ ℝ := by
    intro L hL
    have e1 : (L ∘L .inr ℝ ℝ ℝ) ∘L ((L (0, 1))⁻¹ • .id ℝ ℝ) = .id ℝ ℝ := by
      ext; simp [hL]
    have e2 : ((L (0, 1))⁻¹ • .id ℝ ℝ) ∘L (L ∘L .inr ℝ ℝ ℝ) = .id ℝ ℝ := by
      ext; simp [hL]
    exact ⟨.of_inverse e1 e2, ContinuousLinearMap.inverse_eq e1 e2⟩
  obtain ⟨U, V, hU, hV, haU, hbV, hUV, g, hga, hg, hgC, hgd⟩ :=
    implicit_function hk hD hF hab (hlin _ hy).1
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV b hbV
  have hga' : ContinuousAt g a :=
    (hgC.contDiffAt (hU.mem_nhds haU)).continuousAt
  have hnear : ∀ᶠ x in 𝓝 a, x ∈ U ∧ g x ∈ ball b δ := by
    have h2 : ∀ᶠ x in 𝓝 a, x ∈ U := hU.mem_nhds haU
    refine h2.and (hga'.eventually ?_)
    rw [hga]
    exact ball_mem_nhds b hδ
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  rw [Real.ball_eq_Ioo] at hεU hδV
  refine ⟨ε, hε, δ, hδ, g, hga, hgC.mono fun x hx => (hεU x hx).1,
    fun x hx => ?_⟩
  obtain ⟨hxU, hxV⟩ := hεU x hx
  have hne : fderiv ℝ F (x, g x) (0, 1) ≠ 0 := by
    intro h
    have h1 := (hgd x hxU).1.injective
    have h2 : (fderiv ℝ F (x, g x) ∘L .inr ℝ ℝ ℝ) 1 =
        (fderiv ℝ F (x, g x) ∘L .inr ℝ ℝ ℝ) 0 := by
      rw [map_zero]; exact h
    exact one_ne_zero (h1 h2)
  refine ⟨by rwa [Real.ball_eq_Ioo] at hxV, fun y hyV => ?_, hne, ?_⟩
  · rw [← h0]; exact (hg x hxU).2 y (hδV hyV)
  · have h3 := (hgd x hxU).2.hasDerivAt
    refine h3.congr_deriv ?_
    rw [(hlin _ hne).2]
    simp
    ring

end Implicit

section SimpleRoot

/-- **A simple eigenvalue moves smoothly.** Let `t₀` be a simple root of the
characteristic polynomial of `A`. Then the derivative of `det(A - tI)` by `t`
is not `0` at `t₀`. So there are open sets `U` around `A`, in the space of the
entries, and `V` around `t₀` such that every matrix in `U` has exactly one
eigenvalue in `V`, and this eigenvalue is a function of the entries with
derivatives of every order. -/
theorem simple_eigenvalue {n : ℕ} {A : Fin n → Fin n → ℝ} {t₀ : ℝ}
    (h : (Matrix.of A).charpoly.rootMultiplicity t₀ = 1) :
    deriv (fun t : ℝ => (Matrix.of A - t • 1).det) t₀ ≠ 0 ∧
    ∃ U : Set (Fin n → Fin n → ℝ), ∃ V : Set ℝ, IsOpen U ∧ IsOpen V ∧
      A ∈ U ∧ t₀ ∈ V ∧ ∃ g : (Fin n → Fin n → ℝ) → ℝ, g A = t₀ ∧
        ContDiffOn ℝ ∞ g U ∧ ∀ B ∈ U, g B ∈ V ∧
          ∀ t ∈ V, (Matrix.of B - t • 1).det = 0 ↔ t = g B := by
  set P : Polynomial ℝ := (Matrix.of A).charpoly with hP
  have hP0 : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hdet : ∀ t : ℝ, (Matrix.of A - t • 1).det = (-1) ^ n * P.eval t := by
    intro t
    rw [hP, Matrix.eval_charpoly, ← neg_sub, Matrix.det_neg, Fintype.card_fin,
      Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  have hroot : P.eval t₀ = 0 := (Polynomial.rootMultiplicity_pos hP0).1 (by
    rw [h]; exact one_pos)
  have h0 : (Matrix.of A - t₀ • 1).det = 0 := by rw [hdet, hroot, mul_zero]
  have h1 : deriv (fun t : ℝ => (Matrix.of A - t • 1).det) t₀ ≠ 0 := by
    have h2 : (fun t : ℝ => (Matrix.of A - t • 1).det) =
        fun t => (-1) ^ n * P.eval t := funext hdet
    rw [h2, ((P.hasDerivAt t₀).const_mul _).deriv]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) fun h3 => ?_
    have h4 := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP0).2
      ⟨hroot, h3⟩
    omega
  refine ⟨h1, ?_⟩
  set G : (Fin n → Fin n → ℝ) × ℝ → ℝ :=
    fun p => (Matrix.of p.1 - p.2 • 1).det with hG
  have hGC : ContDiff ℝ ∞ G := by
    have h : G = fun p : (Fin n → Fin n → ℝ) × ℝ =>
        ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℝ) * ∏ i,
          (p.1 (σ i) i - p.2 * (1 : Matrix (Fin n) (Fin n) ℝ) (σ i) i) := by
      funext p
      simp only [hG, Matrix.det_apply', Matrix.sub_apply, Matrix.of_apply,
        Matrix.smul_apply, smul_eq_mul]
    rw [h]
    fun_prop
  have hd : HasDerivAt (fun t : ℝ => G (A, t))
      (fderiv ℝ G (A, t₀) (0, 1)) t₀ :=
    (hGC.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => (A, t)) t₀
      ((hasDerivAt_const t₀ A).prodMk (hasDerivAt_id t₀))
  have hne : fderiv ℝ G (A, t₀) (0, 1) ≠ 0 := by
    rw [← hd.deriv]; exact h1
  have hinv : (fderiv ℝ G (A, t₀) ∘L
      .inr ℝ (Fin n → Fin n → ℝ) ℝ).IsInvertible := by
    refine .of_inverse (g := (fderiv ℝ G (A, t₀) (0, 1))⁻¹ • .id ℝ ℝ) ?_ ?_
    · ext; simp [hne]
    · ext; simp [hne]
  obtain ⟨U, V, hU, hV, hAU, htV, -, g, hgA, hg, hgC, -⟩ :=
    implicit_function (k := ∞) (by simp) isOpen_univ hGC.contDiffOn
      (mem_univ (A, t₀)) hinv
  refine ⟨U, V, hU, hV, hAU, htV, g, hgA, hgC, fun B hB =>
    ⟨(hg B hB).1, fun t ht => ?_⟩⟩
  have h2 := (hg B hB).2 t ht
  rw [show G (A, t₀) = 0 from h0] at h2
  exact h2

end SimpleRoot

/-! ## The folium of Descartes -/

section Folium

/-- The folium of Descartes is the curve `x³ + y³ - 3xy = 0`. -/
def folium (p : ℝ × ℝ) : ℝ := p.1 ^ 3 + p.2 ^ 3 - 3 * p.1 * p.2

/-- The partial derivatives of `x³ + y³ - 3xy` are `3(x² - y)` and
`3(y² - x)`; the function has derivatives of every order. -/
theorem folium_partials (x y : ℝ) : ContDiff ℝ ∞ folium ∧
    fderiv ℝ folium (x, y) (1, 0) = 3 * (x ^ 2 - y) ∧
    fderiv ℝ folium (x, y) (0, 1) = 3 * (y ^ 2 - x) := by
  have hC : ContDiff ℝ ∞ folium := by unfold folium; fun_prop
  have hd : DifferentiableAt ℝ folium (x, y) :=
    hC.contDiffAt.differentiableAt (by simp)
  have h1 : HasDerivAt (fun t => folium (t, y))
      (fderiv ℝ folium (x, y) (1, 0)) x :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, y)) x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have h2 : HasDerivAt (fun t => folium (x, t))
      (fderiv ℝ folium (x, y) (0, 1)) y :=
    hd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (x, t)) y
      ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  refine ⟨hC, h1.unique ?_, h2.unique ?_⟩
  · refine ((((hasDerivAt_pow 3 x).add_const (y ^ 3)).sub
      (((hasDerivAt_id' x).const_mul 3).mul_const y))).congr_deriv ?_
    norm_num; ring
  · refine ((((hasDerivAt_pow 3 y).const_add (x ^ 3)).sub
      ((hasDerivAt_id' y).const_mul (3 * x)))).congr_deriv ?_
    norm_num; ring

/-- **The slope of the folium** is `-(x² - y)/(y² - x)` wherever
`y² ≠ x`: it is `-1` at `(3/2, 3/2)` and `4/5` at `(2/3, 4/3)`. -/
theorem folium_slope :
    (∀ a b : ℝ, folium (a, b) = 0 → b ^ 2 ≠ a →
      ∃ ε > 0, ∃ δ > 0, ∃ g : ℝ → ℝ, g a = b ∧
        (∀ x ∈ Ioo (a - ε) (a + ε), g x ∈ Ioo (b - δ) (b + δ) ∧
          ∀ y ∈ Ioo (b - δ) (b + δ), folium (x, y) = 0 ↔ y = g x) ∧
        HasDerivAt g (-((a ^ 2 - b) / (b ^ 2 - a))) a) ∧
    (folium (3 / 2, 3 / 2) = 0 ∧
      -(((3 / 2 : ℝ) ^ 2 - 3 / 2) / ((3 / 2) ^ 2 - 3 / 2)) = -1) ∧
    (folium (2 / 3, 4 / 3) = 0 ∧
      -(((2 / 3 : ℝ) ^ 2 - 4 / 3) / ((4 / 3) ^ 2 - 2 / 3)) = 4 / 5) := by
  refine ⟨fun a b h0 hb => ?_, ?_, ?_⟩
  · have hy : fderiv ℝ folium (a, b) (0, 1) ≠ 0 := by
      rw [(folium_partials a b).2.2]
      exact mul_ne_zero three_ne_zero (sub_ne_zero.2 hb)
    obtain ⟨ε, hε, δ, hδ, g, hga, -, hg⟩ := implicit_two (k := ∞)
      (by simp) isOpen_univ (folium_partials a b).1.contDiffOn
      (mem_univ _) h0 hy
    refine ⟨ε, hε, δ, hδ, g, hga, fun x hx => ⟨(hg x hx).1, (hg x hx).2.1⟩,
      ?_⟩
    have h := (hg a ⟨by linarith, by linarith⟩).2.2.2
    rw [hga, (folium_partials a b).2.1, (folium_partials a b).2.2,
      mul_div_mul_left _ _ three_ne_zero] at h
    exact h
  · norm_num [folium]
  · norm_num [folium]

/-- The sanity check: at `x = 0.67` the tangent at `(2/3, 4/3)` predicts
`y = 1.336`, and the curve has there a point with `1.33599 < y < 1.336`. -/
theorem folium_check : (4 / 3 + 4 / 5 * (0.67 - 2 / 3) : ℝ) = 1.336 ∧
    ∃ y : ℝ, folium (0.67, y) = 0 ∧ 1.33599 < y ∧ y < 1.336 := by
  refine ⟨by norm_num, ?_⟩
  have hc : Continuous fun y : ℝ => folium (0.67, y) := by
    unfold folium; fun_prop
  obtain ⟨y, hy, h⟩ := intermediate_value_Ioo
    (show (1.33599 : ℝ) ≤ 1.336 by norm_num) hc.continuousOn
    (show (0 : ℝ) ∈ Ioo _ _ by constructor <;> norm_num [folium])
  exact ⟨y, h, hy.1, hy.2⟩

/-- **The vertical tangent.** On the folium `F_y = 0` happens at two points
only, the origin and `(u, v) = (∛4, ∛2) = (1.5874…, 1.2599…)`. At the second
one `F_x ≠ 0`. So near this point `x` is a function of `y`, and its derivative
at `v` is `0`. -/
theorem folium_vertical :
    let u : ℝ := 4 ^ (1 / 3 : ℝ)
    let v : ℝ := 2 ^ (1 / 3 : ℝ)
    (∀ x y : ℝ, (folium (x, y) = 0 ∧ fderiv ℝ folium (x, y) (0, 1) = 0) ↔
      (x, y) = (0, 0) ∨ (x, y) = (u, v)) ∧
    fderiv ℝ folium (u, v) (1, 0) ≠ 0 ∧
    (∃ ε > 0, ∃ δ > 0, ∃ g : ℝ → ℝ, g v = u ∧
      (∀ y ∈ Ioo (v - ε) (v + ε), g y ∈ Ioo (u - δ) (u + δ) ∧
        ∀ x ∈ Ioo (u - δ) (u + δ), folium (x, y) = 0 ↔ x = g y) ∧
      HasDerivAt g 0 v) ∧
    (1.5874 < u ∧ u < 1.58741) ∧ 1.2599 < v ∧ v < 1.25993 := by
  intro u v
  have hv : v = 2 ^ (1 / 3 : ℝ) := rfl
  have hv0 : 0 < v := by positivity
  have hv3 : v ^ 3 = 2 := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hu : u = v ^ 2 := by
    rw [show u = (4 : ℝ) ^ (1 / 3 : ℝ) from rfl, hv, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  clear_value u v
  subst hu
  have h1 : 1.2599 < v := by
    by_contra h
    have : v ^ 3 ≤ 1.2599 ^ 3 := pow_le_pow_left₀ hv0.le (not_lt.1 h) 3
    rw [hv3] at this
    norm_num at this
  have h2 : v < 1.25993 := by
    by_contra h
    have : (1.25993 : ℝ) ^ 3 ≤ v ^ 3 :=
      pow_le_pow_left₀ (by norm_num) (not_lt.1 h) 3
    rw [hv3] at this
    norm_num at this
  refine ⟨fun x y => ?_, ?_, ?_, ⟨by nlinarith, by nlinarith⟩, h1, h2⟩
  · rw [(folium_partials x y).2.2]
    constructor
    · rintro ⟨h, h'⟩
      have hx : x = y ^ 2 := by linarith
      subst hx
      have h3 : y ^ 3 * (y ^ 3 - 2) = 0 := by
        simp only [folium] at h
        linear_combination h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · left
        have : y = 0 := pow_eq_zero_iff three_ne_zero |>.1 h4
        simp [this]
      · right
        have hyv : y = v := by
          have h5 : y ^ 3 = v ^ 3 := by rw [hv3]; linarith
          exact (Odd.strictMono_pow (by decide)).injective h5
        rw [hyv]
    · rintro (h | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        norm_num [folium]
      · obtain ⟨hx, hy⟩ := Prod.mk.inj h
        rw [hx, hy]
        refine ⟨?_, by ring⟩
        simp only [folium]
        linear_combination (v ^ 3) * hv3
  · rw [(folium_partials _ _).2.1]
    have : 3 * ((v ^ 2) ^ 2 - v) = 3 * v := by linear_combination 3 * v * hv3
    rw [this]
    positivity
  · -- the mirror in the line `y = x` exchanges the two letters
    have hs : ∀ x y : ℝ, folium (x, y) = folium (y, x) := fun x y => by
      simp only [folium]; ring
    obtain ⟨ε, hε, δ, hδ, g, hg, hloc, hd⟩ := folium_slope.1 v (v ^ 2)
      (by simp only [folium]; linear_combination (v ^ 3) * hv3) (by
        have : (v ^ 2) ^ 2 - v = v := by linear_combination v * hv3
        intro h
        linarith)
    refine ⟨ε, hε, δ, hδ, g, hg, fun y hy => ⟨(hloc y hy).1, fun x hx => ?_⟩,
      by simpa using hd⟩
    rw [hs]
    exact (hloc y hy).2 x hx

/-- **The whole curve in one letter.** A line `y = tx` through the crossing
meets the folium in at most one more point, `x = 3t/(1 + t³)`, and for
`t = -1` in none. This gives every point of the curve: `x = 3t/(1 + t³)`,
`y = 3t²/(1 + t³)`, with `t ≠ -1`. -/
theorem folium_parametrization :
    (∀ t x : ℝ, x ≠ 0 → (folium (x, t * x) = 0 ↔
      t ≠ -1 ∧ x = 3 * t / (1 + t ^ 3))) ∧
    {p : ℝ × ℝ | folium p = 0} = {p | ∃ t : ℝ, t ≠ -1 ∧
      p = (3 * t / (1 + t ^ 3), 3 * t ^ 2 / (1 + t ^ 3))} := by
  have key : ∀ t : ℝ, t ≠ -1 → 1 + t ^ 3 ≠ 0 := by
    intro t ht h
    apply ht
    have h1 : t ^ 3 = (-1) ^ 3 := by linarith
    exact (Odd.strictMono_pow (by decide)).injective h1
  refine ⟨fun t x hx => ?_, ?_⟩
  · have h1 : folium (x, t * x) = x ^ 2 * (x * (1 + t ^ 3) - 3 * t) := by
      simp only [folium]; ring
    rw [h1, mul_eq_zero, or_iff_right (pow_ne_zero 2 hx), sub_eq_zero]
    constructor
    · intro h
      have ht : t ≠ -1 := by rintro rfl; norm_num at h
      exact ⟨ht, (eq_div_iff (key t ht)).2 h⟩
    · rintro ⟨ht, h⟩
      exact (eq_div_iff (key t ht)).1 h
  ext ⟨x, y⟩
  simp only [mem_ofPred_eq, folium, Prod.mk.injEq]
  constructor
  · intro h
    by_cases hx : x = 0
    · subst hx
      have hy : y = 0 := by
        have : y ^ 3 = 0 := by linarith
        exact pow_eq_zero_iff three_ne_zero |>.1 this
      exact ⟨0, by norm_num, by simp, by simp [hy]⟩
    · have h1 : x * (1 + (y / x) ^ 3) = 3 * (y / x) := by
        field_simp
        linear_combination h
      have ht : y / x ≠ -1 := by
        intro ht
        rw [ht] at h1
        norm_num at h1
      have h2 := key _ ht
      have h3 : x = 3 * (y / x) / (1 + (y / x) ^ 3) := by
        rw [eq_div_iff h2]; exact h1
      refine ⟨y / x, ht, h3, ?_⟩
      have h4 : y = x * (y / x) := by field_simp
      calc y = x * (y / x) := h4
        _ = 3 * (y / x) / (1 + (y / x) ^ 3) * (y / x) := by rw [← h3]
        _ = 3 * (y / x) ^ 2 / (1 + (y / x) ^ 3) := by ring
  · rintro ⟨t, ht, rfl, rfl⟩
    have h2 := key t ht
    field_simp
    ring

/-- **At the origin the theorem is silent.** In no neighbourhood of `0` is
the folium the graph of a function of `x`, nor of a function of `y`: for
small `x > 0` there is one point with `0 < y < x` and one with
`x < y < √(3x)`. -/
theorem folium_no_graph :
    (∀ x : ℝ, 0 < x → x < 3 / 2 →
      (∃ y ∈ Ioo 0 x, folium (x, y) = 0) ∧
        ∃ y ∈ Ioo x √(3 * x), folium (x, y) = 0) ∧
    ∀ ε > 0, ∀ δ > 0,
      (¬ ∃ g : ℝ → ℝ, ∀ x y : ℝ, |x| < ε → |y| < δ →
        (folium (x, y) = 0 ↔ y = g x)) ∧
      ¬ ∃ h : ℝ → ℝ, ∀ x y : ℝ, |x| < ε → |y| < δ →
        (folium (x, y) = 0 ↔ x = h y) := by
  have key : ∀ x : ℝ, 0 < x → x < 3 / 2 →
      (∃ y ∈ Ioo 0 x, folium (x, y) = 0) ∧
        ∃ y ∈ Ioo x √(3 * x), folium (x, y) = 0 := by
    intro x hx hx2
    have hc : Continuous fun y : ℝ => folium (x, y) := by
      unfold folium; fun_prop
    have hs : √(3 * x) ^ 2 = 3 * x := Real.sq_sqrt (by positivity)
    have hxs : x < √(3 * x) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith
    have h1 : folium (x, x) < 0 := by
      have : folium (x, x) = x ^ 2 * (2 * x - 3) := by
        simp only [folium]; ring
      rw [this]
      exact mul_neg_of_pos_of_neg (by positivity) (by linarith)
    have h2 : 0 < folium (x, 0) := by
      simp only [folium]; norm_num; positivity
    have h3 : 0 < folium (x, √(3 * x)) := by
      have : folium (x, √(3 * x)) = x ^ 3 := by
        simp only [folium]
        linear_combination √(3 * x) * hs
      rw [this]; positivity
    obtain ⟨y, hy, h⟩ := intermediate_value_Ioo' hx.le hc.continuousOn
      (show (0 : ℝ) ∈ Ioo _ _ from ⟨h1, h2⟩)
    obtain ⟨z, hz, h'⟩ := intermediate_value_Ioo hxs.le hc.continuousOn
      (show (0 : ℝ) ∈ Ioo _ _ from ⟨h1, h3⟩)
    exact ⟨⟨y, hy, h⟩, z, hz, h'⟩
  have hsymm : ∀ x y : ℝ, folium (x, y) = folium (y, x) := by
    intro x y; simp only [folium]; ring
  have main : ∀ ε > 0, ∀ δ > 0,
      ¬ ∃ g : ℝ → ℝ, ∀ x y : ℝ, |x| < ε → |y| < δ →
        (folium (x, y) = 0 ↔ y = g x) := by
    rintro ε hε δ hδ ⟨g, hg⟩
    set x : ℝ := min (min (ε / 2) 1) (δ ^ 2 / 6) with hxd
    have hx : 0 < x := by positivity
    have hx1 : x ≤ ε / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have hx2 : x ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hx3 : x ≤ δ ^ 2 / 6 := min_le_right _ _
    obtain ⟨⟨y, hy, h⟩, z, hz, h'⟩ := key x hx (by linarith)
    have hs : √(3 * x) < δ := by
      rw [Real.sqrt_lt' hδ]
      nlinarith [pow_pos hδ 2]
    have hxe : |x| < ε := by rw [abs_of_pos hx]; linarith
    have hyδ : |y| < δ := by
      rw [abs_of_pos hy.1]; linarith [hy.2, hz.1, hz.2]
    have hzδ : |z| < δ := by
      rw [abs_of_pos (hx.trans hz.1)]; linarith [hz.2]
    have e1 := (hg x y hxe hyδ).1 h
    have e2 := (hg x z hxe hzδ).1 h'
    linarith [hy.2, hz.1]
  refine ⟨key, fun ε hε δ hδ => ⟨main ε hε δ hδ, ?_⟩⟩
  rintro ⟨h, hh⟩
  exact main δ hδ ε hε ⟨h, fun x y hx hy => by
    rw [hsymm]; exact hh y x hy hx⟩

/-- **Two branches cross at the origin**, one along each axis: the velocities
at `0` of the curves that stay on the folium are exactly the vectors on the
two axes, `v₁ v₂ = 0`. -/
theorem folium_branches :
    {v : ℝ × ℝ | ∃ γ : ℝ → ℝ × ℝ, γ 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, folium (γ t) = 0) ∧ HasDerivAt γ v 0} =
      {v | v.1 * v.2 = 0} := by
  ext ⟨a, b⟩
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨γ, h0, hγ, hd⟩
    have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
    simp only [zero_add, h0, sub_zero] at hs
    have h1 : Tendsto (fun t : ℝ => t⁻¹ * (γ t).1) (𝓝[≠] 0) (𝓝 a) :=
      (continuous_fst.tendsto _).comp hs
    have h2 : Tendsto (fun t : ℝ => t⁻¹ * (γ t).2) (𝓝[≠] 0) (𝓝 b) :=
      (continuous_snd.tendsto _).comp hs
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h3 := ((ht.mul ((h1.pow 3).add (h2.pow 3))).sub
      ((h1.mul h2).const_mul 3))
    have h4 : (fun t : ℝ => t * ((t⁻¹ * (γ t).1) ^ 3 + (t⁻¹ * (γ t).2) ^ 3) -
        3 * (t⁻¹ * (γ t).1 * (t⁻¹ * (γ t).2))) =ᶠ[𝓝[≠] 0] fun _ => 0 := by
      filter_upwards [hγ.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with t hft ht0
      have ht0' : t ≠ 0 := ht0
      simp only [folium] at hft
      field_simp
      linear_combination hft
    have h5 := tendsto_nhds_unique (h3.congr' h4) tendsto_const_nhds
    linarith
  · intro h
    have key : ∀ c : ℝ, HasDerivAt (fun t : ℝ =>
        3 * (c / 3 * t) / (1 + (c / 3 * t) ^ 3)) c 0 ∧
        HasDerivAt (fun t : ℝ =>
        3 * (c / 3 * t) ^ 2 / (1 + (c / 3 * t) ^ 3)) 0 0 := by
      intro c
      have hl : HasDerivAt (fun t : ℝ => c / 3 * t) (c / 3) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (c / 3)
      have hden := (hl.fun_pow 3).const_add 1
      constructor
      · refine ((hl.const_mul 3).div hden (by norm_num)).congr_deriv ?_
        norm_num
        ring
      · refine (((hl.fun_pow 2).const_mul 3).div hden
          (by norm_num)).congr_deriv ?_
        norm_num
    have hcurve : ∀ c : ℝ, ∀ᶠ t : ℝ in 𝓝 0, folium
        (3 * (c / 3 * t) / (1 + (c / 3 * t) ^ 3),
          3 * (c / 3 * t) ^ 2 / (1 + (c / 3 * t) ^ 3)) = 0 := by
      intro c
      have hc : ContinuousAt (fun t : ℝ => c / 3 * t) 0 := by fun_prop
      have hne : ∀ᶠ t : ℝ in 𝓝 0, c / 3 * t ≠ -1 :=
        hc.eventually_ne (by norm_num)
      filter_upwards [hne] with t ht
      have : (3 * (c / 3 * t) / (1 + (c / 3 * t) ^ 3),
          3 * (c / 3 * t) ^ 2 / (1 + (c / 3 * t) ^ 3)) ∈
          {p : ℝ × ℝ | folium p = 0} := by
        rw [folium_parametrization.2]
        exact ⟨_, ht, rfl⟩
      exact this
    rcases mul_eq_zero.1 h with h | h
    · subst h
      refine ⟨fun t => (3 * (b / 3 * t) ^ 2 / (1 + (b / 3 * t) ^ 3),
        3 * (b / 3 * t) / (1 + (b / 3 * t) ^ 3)), by simp, ?_,
        (key b).2.prodMk (key b).1⟩
      filter_upwards [hcurve b] with t ht
      simp only [folium] at ht ⊢
      linear_combination ht
    · subst h
      exact ⟨fun t => (3 * (a / 3 * t) / (1 + (a / 3 * t) ^ 3),
        3 * (a / 3 * t) ^ 2 / (1 + (a / 3 * t) ^ 3)), by simp, hcurve a,
        (key a).1.prodMk (key a).2⟩

end Folium

/-! ## Level sets and their tangent spaces -/

section LevelSets

/-- The velocities at `p` of the curves that stay in the set `M`: the tangent
vectors of `M` at `p`. -/
def velocities {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] (M : Set E) (p : E) : Set E :=
  {v | ∃ γ : ℝ → E, γ 0 = p ∧ (∀ᶠ t in 𝓝 0, γ t ∈ M) ∧ HasDerivAt γ v 0}

/-- A point is regular when the gradients of the equations are linearly
independent there: this is the same as saying that the differential is onto.
Here `L i` is the differential of the `i`-th equation. -/
theorem regular_iff_rows {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (L : Fin m → E →L[ℝ] ℝ) :
    Function.Surjective (ContinuousLinearMap.pi L) ↔
      LinearIndependent ℝ L := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    obtain ⟨x, hx⟩ := h (Pi.single i 1)
    have h1 : ∑ j, c j * L j x = 0 := by
      simpa using congrArg (fun M : E →L[ℝ] ℝ => M x) hc
    have h2 : ∀ j, L j x = (Pi.single i 1 : Fin m → ℝ) j := fun j =>
      congrFun hx j
    simpa [h2, Pi.single_apply] using h1
  · intro h
    have hr : LinearMap.range
        (ContinuousLinearMap.pi L : E →ₗ[ℝ] (Fin m → ℝ)) = ⊤ := by
      by_contra hne
      obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _
        (lt_top_iff_ne_top.2 hne)
      apply hf0
      have hrep : ∀ y : Fin m → ℝ, f y = ∑ j, f (Pi.single j 1) * y j := by
        intro y
        conv_lhs => rw [← Finset.univ_sum_single y]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (Pi.single j (y j) : Fin m → ℝ) =
            y j • Pi.single j (1 : ℝ) := by
          rw [← Pi.single_smul]; simp
        rw [this, map_smul, smul_eq_mul, mul_comm]
      have h0 := Fintype.linearIndependent_iff.1 h
        (fun j => f (Pi.single j 1)) (by
          ext x
          have h1 : f (fun j => L j x) = 0 :=
            hf ⟨x, rfl⟩
          rw [hrep] at h1
          simpa using h1)
      ext j
      simpa using h0 j
    exact LinearMap.range_eq_top.1 hr

/-- For one equation `F = c` a point is regular exactly when the gradient of
`F` is not zero there. -/
theorem regular_iff_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (F : E → ℝ) (p : E) :
    Function.Surjective (fderiv ℝ F p) ↔ ∇ F p ≠ 0 := by
  have h : ∀ v, ⟪∇ F p, v⟫ = fderiv ℝ F p v := fun v => by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  constructor
  · intro hs h0
    obtain ⟨v, hv⟩ := hs 1
    rw [← h, h0, inner_zero_left] at hv
    exact zero_ne_one hv
  · intro h0 c
    have hn : ‖∇ F p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
    refine ⟨(c / ‖∇ F p‖ ^ 2) • ∇ F p, ?_⟩
    rw [map_smul, ← h, real_inner_self_eq_norm_sq, smul_eq_mul,
      div_mul_cancel₀ _ hn]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The tangent space is the kernel.** Let `f` be of class `C¹` near `p`,
with a differential at `p` that is onto. Then the velocities at `p` of the
curves that stay in the level set `f = f p` are exactly the vectors `v` with
`Df(p) v = 0`. -/
theorem tangent_is_kernel [CompleteSpace E] {f : E → F} {p : E}
    (hf : ContDiffAt ℝ 1 f p) (hp : Function.Surjective (fderiv ℝ f p)) :
    velocities {x | f x = f p} p = {v | fderiv ℝ f p v = 0} := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hs : HasStrictFDerivAt f (fderiv ℝ f p) p :=
    hf.hasStrictFDerivAt_fderiv one_ne_zero
  have hr : (fderiv ℝ f p).range = ⊤ := LinearMap.range_eq_top.2 hp
  ext v
  constructor
  · rintro ⟨γ, h0, hγ, hd⟩
    have h1 : HasDerivAt (fun t => f (γ t)) (fderiv ℝ f p v) 0 := by
      have h2 := hs.hasFDerivAt
      rw [← h0] at h2
      have h3 := h2.comp_hasDerivAt (0 : ℝ) hd
      rwa [h0] at h3
    have h4 : HasDerivAt (fun t => f (γ t)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (f p)).congr_of_eventuallyEq hγ
    exact h1.unique h4
  · intro hv
    set v' : (fderiv ℝ f p).ker := ⟨v, hv⟩ with hv'
    set g := hs.implicitFunction f (fderiv ℝ f p) hr (f p) with hg
    have hline : HasDerivAt (fun t : ℝ => t • v') v' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v'
    refine ⟨fun t => g (t • v'), ?_, ?_, ?_⟩
    · simp only [zero_smul, hg]
      exact hs.implicitFunction_apply_image hr
    · have h1 := hs.map_implicitFunction_eq hr
      have h2 : Tendsto (fun t : ℝ => (f p, t • v')) (𝓝 0)
          (𝓝 (f p, 0)) := by
        have : Continuous fun t : ℝ => (f p, t • v') := by fun_prop
        simpa using this.tendsto 0
      exact h2.eventually h1
    · have h1 := (hs.to_implicitFunction hr).hasFDerivAt
      rw [← zero_smul ℝ v'] at h1
      exact h1.comp_hasDerivAt (0 : ℝ) hline

omit [FiniteDimensional ℝ F] in
/-- **The dimension of a level set**: `n` coordinates and `m` independent
equations leave a tangent space of the dimension `n - m`. -/
theorem tangent_dimension [FiniteDimensional ℝ E] {f : E → F} {p : E}
    (hp : Function.Surjective (fderiv ℝ f p)) :
    Module.finrank ℝ (LinearMap.ker (fderiv ℝ f p : E →ₗ[ℝ] F)) =
      Module.finrank ℝ E - Module.finrank ℝ F := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ f p : E →ₗ[ℝ] F)
  rw [LinearMap.range_eq_top.2 hp, finrank_top] at h
  omega

end LevelSets

section Graph

/-- **A level set is a graph.** Let `F` be of class `Cᵏ`, `k ≥ 1`, on an open
set of `ℝⁿ`, with values in `ℝᵐ`, and let the differential at `p` be onto.
Then some `m` of the coordinates (those with the index in `s`) are functions
of class `Cᵏ` of the other `n - m` on the part of the level set `F = F p`
near `p`. -/
theorem level_set_is_graph {n m : ℕ} {k : ℕ∞ω} (hk : k ≠ 0)
    {F : (Fin n → ℝ) → (Fin m → ℝ)} {D : Set (Fin n → ℝ)} (hD : IsOpen D)
    (hF : ContDiffOn ℝ k F D) {p : Fin n → ℝ} (hpD : p ∈ D)
    (hp : Function.Surjective (fderiv ℝ F p)) :
    ∃ s : Finset (Fin n), s.card = m ∧
      ∃ U : Set ({i // i ∉ s} → ℝ), ∃ V : Set ({i // i ∈ s} → ℝ),
        IsOpen U ∧ IsOpen V ∧ (fun i : {i // i ∉ s} => p i) ∈ U ∧
        (fun i : {i // i ∈ s} => p i) ∈ V ∧
        ∃ g : ({i // i ∉ s} → ℝ) → ({i // i ∈ s} → ℝ),
          ContDiffOn ℝ k g U ∧ MapsTo g U V ∧
          ∀ x : Fin n → ℝ, (fun i : {i // i ∉ s} => x i) ∈ U →
            (fun i : {i // i ∈ s} => x i) ∈ V →
            (F x = F p ↔
              (fun i : {i // i ∈ s} => x i) = g fun i => x i) := by
  classical
  set L := fderiv ℝ F p with hL
  set v : Fin n → (Fin m → ℝ) := fun i => L (Pi.single i 1) with hv
  have hspan : Submodule.span ℝ (range v) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := hp y
    have : L x = ∑ i, x i • v i := by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hv, ← map_smul, ← Pi.single_smul]
      simp
    rw [this]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨κ, c, hc, hsp, hli⟩ := exists_linearIndependent' ℝ v
  have : Finite κ := Finite.of_injective c hc
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = m := by
    have hb := Module.finrank_eq_card_basis
      (Module.Basis.mk hli (by rw [hsp, hspan]))
    rw [← hb, Module.finrank_fin_fun]
  set s : Finset (Fin n) := Finset.univ.image c with hs
  have hscard : s.card = m := by
    rw [hs, Finset.card_image_of_injective _ hc, Finset.card_univ, hcard]
  set glue : (({i // i ∉ s} → ℝ) × ({i // i ∈ s} → ℝ)) →L[ℝ]
      (Fin n → ℝ) := ContinuousLinearMap.pi fun i =>
    if h : i ∈ s then
      (ContinuousLinearMap.proj (⟨i, h⟩ : {i // i ∈ s})) ∘L .snd ℝ _ _
    else (ContinuousLinearMap.proj (⟨i, h⟩ : {i // i ∉ s})) ∘L .fst ℝ _ _
    with hglue
  have hgl : ∀ x : Fin n → ℝ, glue (fun i => x i, fun i => x i) = x := by
    intro x
    ext i
    by_cases h : i ∈ s <;> simp [hglue, h]
  set a : {i // i ∉ s} → ℝ := fun i => p i with ha
  set b : {i // i ∈ s} → ℝ := fun i => p i with hb
  have hab : glue (a, b) = p := hgl p
  have hy : (fderiv ℝ (F ∘ glue) (a, b) ∘L
      .inr ℝ ({i // i ∉ s} → ℝ) ({i // i ∈ s} → ℝ)).IsInvertible := by
    have hd : HasFDerivAt (F ∘ glue) (L ∘L glue) (a, b) := by
      refine HasFDerivAt.comp (a, b) ?_ glue.hasFDerivAt
      rw [hab, hL]
      exact ((hF.contDiffAt (hD.mem_nhds hpD)).differentiableAt
        hk).hasFDerivAt
    rw [hd.fderiv]
    set T : ({i // i ∈ s} → ℝ) →L[ℝ] (Fin m → ℝ) :=
      (L ∘L glue) ∘L .inr ℝ ({i // i ∉ s} → ℝ) ({i // i ∈ s} → ℝ) with hT
    have hTv : ∀ j : κ, v (c j) ∈ LinearMap.range
        (T : ({i // i ∈ s} → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
      intro j
      have hj : c j ∈ s := by simp [hs]
      refine ⟨Pi.single ⟨c j, hj⟩ 1, ?_⟩
      have h1 : glue ((0 : {i // i ∉ s} → ℝ), Pi.single ⟨c j, hj⟩ 1) =
          Pi.single (c j) 1 := by
        ext i
        by_cases h : i ∈ s
        · by_cases hij : i = c j
          · subst hij; simp [hglue, h]
          · simp [hglue, h, hij]
        · have hij : i ≠ c j := fun e => h (e ▸ hj)
          simp [hglue, h, hij]
      change L (glue ((0 : {i // i ∉ s} → ℝ), Pi.single ⟨c j, hj⟩ 1)) = _
      rw [h1]
    have hsurj : Function.Surjective
        (T : ({i // i ∈ s} → ℝ) →ₗ[ℝ] (Fin m → ℝ)) := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hspan, ← hsp,
        Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hTv j
    have hfr : Module.finrank ℝ ({i // i ∈ s} → ℝ) =
        Module.finrank ℝ (Fin m → ℝ) := by
      rw [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
        Fintype.card_coe, hscard]
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hfr).2 hsurj
    exact ⟨(LinearEquiv.ofBijective _
      ⟨hinj, hsurj⟩).toContinuousLinearEquiv, by ext; rfl⟩
  have hG : ContDiffOn ℝ k (F ∘ glue) (glue ⁻¹' D) :=
    hF.comp glue.contDiff.contDiffOn fun x hx => hx
  obtain ⟨U, V, hU, hV, haU, hbV, -, g, -, hg, hgC, -⟩ :=
    implicit_function hk (hD.preimage glue.continuous) hG
      (show (a, b) ∈ glue ⁻¹' D by rw [mem_preimage, hab]; exact hpD) hy
  refine ⟨s, hscard, U, V, hU, hV, haU, hbV, g, hgC, fun x hx => (hg x hx).1,
    fun x hxU hxV => ?_⟩
  have h := (hg _ hxU).2 _ hxV
  simp only [Function.comp_apply, hgl, hab] at h
  exact h

end Graph

section Examples

/-- **The equation counts, not the set.** `(y - x)² = 0` describes the line
`y = x`, and at every point of this line the differential of `(y - x)²` is
zero; the equation `y - x = 0` describes the same line, and its differential
is never zero. -/
theorem equation_not_set :
    {p : ℝ × ℝ | (p.2 - p.1) ^ 2 = 0} = {p | p.2 - p.1 = 0} ∧
    (∀ p : ℝ × ℝ, p.2 - p.1 = 0 →
      HasFDerivAt (fun q : ℝ × ℝ => (q.2 - q.1) ^ 2)
        (0 : ℝ × ℝ →L[ℝ] ℝ) p) ∧
    ∀ p : ℝ × ℝ, fderiv ℝ (fun q : ℝ × ℝ => q.2 - q.1) p (0, 1) = 1 := by
  have h : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => q.2 - q.1)
      (.snd ℝ ℝ ℝ - .fst ℝ ℝ ℝ) p := fun p =>
    hasFDerivAt_snd.sub hasFDerivAt_fst
  refine ⟨?_, fun p hp => ?_, fun p => ?_⟩
  · ext p
    simp only [mem_ofPred_eq]
    exact pow_eq_zero_iff two_ne_zero
  · refine ((h p).pow 2).congr_fderiv ?_
    simp [hp]
  · rw [(h p).fderiv]
    simp

/-- **The sphere** of the radius `R > 0` around `0`, in a space of any
dimension: the gradient of `|x|²` is `2x`, and the tangent space at `p` is
the set of the vectors perpendicular to the radius `p`. -/
theorem sphere_tangent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {R : ℝ} (hR : 0 < R) {p : E}
    (hp : ‖p‖ ^ 2 = R ^ 2) :
    ∇ (fun x : E => ‖x‖ ^ 2) p = (2 : ℝ) • p ∧ (2 : ℝ) • p ≠ 0 ∧
      velocities {x : E | ‖x‖ ^ 2 = R ^ 2} p = {v | ⟪p, v⟫ = 0} := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hp
    have := pow_pos hR 2
    norm_num at hp
    linarith
  have hd : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ p) p :=
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt
  have hg : ∇ (fun x : E => ‖x‖ ^ 2) p = (2 : ℝ) • p := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hd.congr_fderiv ?_
    ext v
    simp
  have h2 : (2 : ℝ) • p ≠ 0 := smul_ne_zero two_ne_zero hp0
  refine ⟨hg, h2, ?_⟩
  have h := tangent_is_kernel (f := fun x : E => ‖x‖ ^ 2) (p := p)
    (contDiff_norm_sq ℝ).contDiffAt
    ((regular_iff_gradient _ _).2 (by rw [hg]; exact h2))
  rw [hp] at h
  rw [h, hd.fderiv]
  ext v
  simp

/-- The left side of the equation of a torus: the square of the distance of a
point from the circle of the radius `R` in the horizontal plane. -/
noncomputable def torusEq (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (√(x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2

/-- **The torus** `(√(x² + y²) - R)² + z² = r²` with `0 < r < R`: at each of
its points the gradient has the length `2r`, so every point is regular. -/
theorem torus_regular {R r : ℝ} (hr : 0 < r) (hR : r < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : torusEq R x = r ^ 2) :
    ‖∇ (torusEq R) x‖ = 2 * r ∧ ∇ (torusEq R) x ≠ 0 := by
  set ρ : ℝ := √(x 0 ^ 2 + x 1 ^ 2) with hρ
  have hx' : (ρ - R) ^ 2 + x 2 ^ 2 = r ^ 2 := hx
  have hs0 : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
    intro h
    have h0 : ρ = 0 := by rw [hρ, h, Real.sqrt_zero]
    rw [h0] at hx'
    nlinarith [sq_nonneg (x 2)]
  have hρ0 : ρ ≠ 0 := by
    rw [hρ]
    exact Real.sqrt_ne_zero'.2 (lt_of_le_of_ne (by positivity) hs0.symm)
  have hρ2 : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hc : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) =>
      y i) (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    fun i => (EuclideanSpace.proj i :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hd := ((((hc 0).pow 2).add ((hc 1).pow 2)).sqrt hs0).sub_const R
  have hd2 := (hd.pow 2).add ((hc 2).pow 2)
  set g : EuclideanSpace ℝ (Fin 3) :=
    !₂[2 * (ρ - R) * x 0 / ρ, 2 * (ρ - R) * x 1 / ρ, 2 * x 2] with hg
  have hgrad : ∇ (torusEq R) x = g := by
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hd2.congr_fderiv ?_
    ext v
    simp only [hg, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply,
      Fin.sum_univ_three]
    simp [← hρ]
    field_simp
  have hn : ‖g‖ = 2 * r := by
    have h1 : ‖g‖ ^ 2 = (2 * r) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [hg, Real.norm_eq_abs, sq_abs]
      simp
      field_simp
      linear_combination ρ ^ 2 * hx' - (ρ - R) ^ 2 * hρ2
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h1
  rw [hgrad]
  exact ⟨hn, norm_ne_zero_iff.1 (by rw [hn]; positivity)⟩

/-- **The tip of a cone.** The velocities at `0` of the curves that stay on
the cone `x² + y² = z²` fill the cone itself, and the cone is not a vector
space: it contains `(1, 0, 1)` and `(1, 0, -1)`, but not their sum. The
differential of `x² + y² - z²` is zero at `0`. -/
theorem cone_tip :
    let C : Set (ℝ × ℝ × ℝ) := {x | x.1 ^ 2 + x.2.1 ^ 2 = x.2.2 ^ 2}
    velocities C 0 = C ∧ (1, 0, 1) ∈ C ∧ (1, 0, -1) ∈ C ∧
      ((1, 0, 1) + (1, 0, -1) : ℝ × ℝ × ℝ) ∉ C ∧
      HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1 ^ 2 + x.2.1 ^ 2 - x.2.2 ^ 2)
        (0 : ℝ × ℝ × ℝ →L[ℝ] ℝ) 0 := by
  intro C
  refine ⟨?_, by simp [C], by simp [C], by norm_num [C], ?_⟩
  · ext v
    constructor
    · rintro ⟨γ, h0, hγ, hd⟩
      have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
      simp only [zero_add, h0, sub_zero] at hs
      have hclosed : IsClosed C :=
        isClosed_eq (by fun_prop) (by fun_prop)
      refine hclosed.mem_of_tendsto hs ?_
      filter_upwards [hγ.filter_mono nhdsWithin_le_nhds] with t ht
      have ht' : (γ t).1 ^ 2 + (γ t).2.1 ^ 2 = (γ t).2.2 ^ 2 := ht
      change (t⁻¹ * (γ t).1) ^ 2 + (t⁻¹ * (γ t).2.1) ^ 2 =
        (t⁻¹ * (γ t).2.2) ^ 2
      linear_combination (t⁻¹) ^ 2 * ht'
    · intro hv
      have hv' : v.1 ^ 2 + v.2.1 ^ 2 = v.2.2 ^ 2 := hv
      refine ⟨fun t => t • v, by simp, Eventually.of_forall fun t => ?_, ?_⟩
      · change (t * v.1) ^ 2 + (t * v.2.1) ^ 2 = (t * v.2.2) ^ 2
        linear_combination t ^ 2 * hv'
      · simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  · have h1 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1) (.fst ℝ ℝ (ℝ × ℝ)) 0 :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.1)
        ((.fst ℝ ℝ ℝ) ∘L (.snd ℝ ℝ (ℝ × ℝ))) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ ℝ) ∘L
        (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    have h3 : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.2.2)
        ((.snd ℝ ℝ ℝ) ∘L (.snd ℝ ℝ (ℝ × ℝ))) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ) ∘L
        (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
    refine (((h1.pow 2).add (h2.pow 2)).sub (h3.pow 2)).congr_fderiv ?_
    simp

end Examples

/-! ## Level sets as leaves and fibres -/

section Fibres

/-- **The level sets fill the domain**: every point lies on exactly one of
them, the one over its own value. -/
theorem fibres_partition {X Y : Type*} (f : X → Y) (p : X) :
    ∃! c, p ∈ f ⁻¹' {c} :=
  ⟨f p, rfl, fun _ h => h.symm⟩

/-- **Leaves are parallel.** Let `f` be of class `C¹` near `p`, with values
in a space of finite dimension and with a differential at `p` that is onto.
Then there are coordinates near `p` in which `f` is the first coordinate: a
homeomorphism `Φ` of an open set around `p` onto an open set of
`F × ker Df(p)`, with `(Φ x).1 = f x`. In these coordinates the level sets
of `f` are the parallel slices `c = const`: near a regular point they form a
foliation, of the codimension `dim F`. -/
theorem leaves_are_parallel {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {f : E → F} {p : E}
    (hf : ContDiffAt ℝ 1 f p) (hp : Function.Surjective (fderiv ℝ f p)) :
    ∃ Φ : OpenPartialHomeomorph E (F × (fderiv ℝ f p).ker),
      p ∈ Φ.source ∧ Φ p = (f p, 0) ∧ ∀ x, (Φ x).1 = f x := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hs : HasStrictFDerivAt f (fderiv ℝ f p) p :=
    hf.hasStrictFDerivAt_fderiv one_ne_zero
  have hr : (fderiv ℝ f p).range = ⊤ := LinearMap.range_eq_top.2 hp
  exact ⟨hs.implicitToOpenPartialHomeomorph f _ hr,
    hs.mem_implicitToOpenPartialHomeomorph_source hr,
    hs.implicitToOpenPartialHomeomorph_self hr,
    fun x => hs.implicitToOpenPartialHomeomorph_fst hr x⟩

/-- **Across the leaves at the speed one.** Let a path `γ` have the velocity
`∇f/‖∇f‖²` on `[a, b]`, where the gradient is not zero. Then `f` grows along
it at the speed one: at the time `t` the path is on the level set over
`f(γ a) + (t - a)`. So this flow carries each level set into the next
ones. -/
theorem gradient_flow_moves_levels {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {γ : ℝ → H}
    {a b : ℝ} (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f (γ t))
    (h0 : ∀ t ∈ Icc a b, ∇ f (γ t) ≠ 0)
    (hγ : ∀ t ∈ Icc a b,
      HasDerivAt γ ((‖∇ f (γ t)‖ ^ 2)⁻¹ • ∇ f (γ t)) t) :
    ∀ t ∈ Icc a b, f (γ t) = f (γ a) + (t - a) := by
  have hd : ∀ t ∈ Icc a b, HasDerivAt (fun s => f (γ s) - s) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun s => f (γ s))
        (fderiv ℝ f (γ t) ((‖∇ f (γ t)‖ ^ 2)⁻¹ • ∇ f (γ t))) t :=
      (hf t ht).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
    have h2 : fderiv ℝ f (γ t) ((‖∇ f (γ t)‖ ^ 2)⁻¹ • ∇ f (γ t)) = 1 := by
      have hn : ‖∇ f (γ t)‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 t ht))
      have h : ∀ v, ⟪∇ f (γ t), v⟫ = fderiv ℝ f (γ t) v := fun v => by
        rw [gradient, InnerProductSpace.toDual_symm_apply]
      rw [map_smul, ← h, real_inner_self_eq_norm_sq, smul_eq_mul,
        inv_mul_cancel₀ hn]
    rw [h2] at h1
    have h3 := h1.fun_sub (hasDerivAt_id' t)
    rwa [sub_self] at h3
  have hc : ∀ t ∈ Icc a b, f (γ t) - t = f (γ a) - a :=
    constant_of_has_deriv_right_zero
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
  intro t ht
  linarith [hc t ht]

/-- **The flow carries fibres onto fibres.** Let `f` have no critical point,
and let `φ` be a flow of the field `∇f/‖∇f‖²` that runs for all times:
`φ 0` is the identity, `φ (s + t) = φ s ∘ φ t`, and every path `s ↦ φ s x`
has the velocity of the field. Then `f (φ t x) = f x + t`, and `φ t` maps
the level set over `c` one-to-one onto the level set over `c + t`. So all
level sets of `f` are copies of one of them. -/
theorem flow_carries_fibres {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {φ : ℝ → H → H}
    (hf : ∀ x, DifferentiableAt ℝ f x) (h0 : ∀ x, ∇ f x ≠ 0)
    (hφ0 : ∀ x, φ 0 x = x) (hφs : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hφ : ∀ x t, HasDerivAt (fun s => φ s x)
      ((‖∇ f (φ t x)‖ ^ 2)⁻¹ • ∇ f (φ t x)) t) (c t : ℝ) :
    (∀ x s, f (φ s x) = f x + s) ∧
      BijOn (φ t) (f ⁻¹' {c}) (f ⁻¹' {c + t}) := by
  have key : ∀ x s, f (φ s x) = f x + s := by
    intro x s
    rcases le_total 0 s with hs | hs
    · have h := gradient_flow_moves_levels (f := f) (γ := fun r => φ r x)
        (a := 0) (b := s) (fun r _ => hf _) (fun r _ => h0 _)
        (fun r _ => hφ x r) s (right_mem_Icc.2 hs)
      simp only [hφ0, sub_zero] at h
      exact h
    · have h := gradient_flow_moves_levels (f := f) (γ := fun r => φ r x)
        (a := s) (b := 0) (fun r _ => hf _) (fun r _ => h0 _)
        (fun r _ => hφ x r) 0 (right_mem_Icc.2 hs)
      simp only [hφ0] at h
      linarith
  refine ⟨key, fun x hx => ?_, fun x _ y _ hxy => ?_, fun y hy => ?_⟩
  · have hx' : f x = c := hx
    change f (φ t x) = c + t
    rw [key, hx']
  · have h1 := congrArg (φ (-t)) hxy
    rwa [← hφs, ← hφs, neg_add_cancel, hφ0, hφ0] at h1
  · have hy' : f y = c + t := hy
    refine ⟨φ (-t) y, ?_, ?_⟩
    · change f (φ (-t) y) = c
      rw [key, hy']
      ring
    · rw [← hφs, add_neg_cancel, hφ0]

/-- **The model: spheres around a point.** The space without the origin is
the product of the unit sphere and a half-line, and the second coordinate is
the distance from the origin. So the level sets of the distance are copies of
one sphere: the distance is a bundle with the sphere as its fibre. -/
theorem punctured_space_is_product (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∃ Φ : ({0}ᶜ : Set E) ≃ₜ sphere (0 : E) 1 × Ioi (0 : ℝ),
      (∀ x, ((Φ x).2 : ℝ) = ‖(x : E)‖) ∧
      ∀ u r, ((Φ.symm (u, r) : ({0}ᶜ : Set E)) : E) = (r : ℝ) • (u : E) :=
  ⟨homeomorphUnitSphereProd E, fun x => by simp, fun u r => by simp⟩

/-- The landscape `x³ - 3x + y²` of the lesson on the differential: a valley
at `(1, 0)` with the value `-2` and a pass at `(-1, 0)` with the value `2`. -/
def landscape (p : ℝ × ℝ) : ℝ := p.1 ^ 3 - 3 * p.1 + p.2 ^ 2

/-- **The level set through the pass** is `y² = (x + 1)²(2 - x)`. -/
theorem pass_level (p : ℝ × ℝ) :
    landscape p = 2 ↔ p.2 ^ 2 = (p.1 + 1) ^ 2 * (2 - p.1) := by
  unfold landscape
  constructor <;> intro h <;> linear_combination h

/-- One branch of the level set through the pass, with the sign `e = ±1`:
the curve `t ↦ (-1 + ta, e·ta·√(3 - ta))` stays in the set and leaves the
pass with the velocity `(a, e·a·√3)`. -/
theorem pass_branch (a e : ℝ) (he : e ^ 2 = 1) :
    (a, e * a * √3) ∈ velocities {p : ℝ × ℝ | landscape p = 2} (-1, 0) := by
  refine ⟨fun t => (-1 + t * a, e * (t * a) * √(3 - t * a)), by simp, ?_, ?_⟩
  · have h3 : ∀ᶠ t : ℝ in 𝓝 0, 0 < 3 - t * a := by
      have hc : Continuous fun t : ℝ => 3 - t * a := by fun_prop
      have := hc.tendsto 0
      simp only [zero_mul, sub_zero] at this
      exact this.eventually (lt_mem_nhds (by norm_num : (0 : ℝ) < 3))
    filter_upwards [h3] with t ht
    rw [pass_level]
    simp only
    rw [mul_pow, Real.sq_sqrt ht.le, mul_pow, he]
    ring
  · have h1 : HasDerivAt (fun t : ℝ => -1 + t * a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add (-1)
    have h2 : HasDerivAt (fun t : ℝ => e * (t * a)) (e * a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_mul e
    have h3 : HasDerivAt (fun t : ℝ => 3 - t * a) (-a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_sub 3
    have h4 : HasDerivAt (fun t : ℝ => √(3 - t * a))
        (-a / (2 * √(3 - 0 * a))) 0 := h3.sqrt (by norm_num)
    have h5 := h2.mul h4
    simp only [zero_mul, sub_zero, mul_zero, add_zero] at h5
    exact h1.prodMk h5

/-- **A singular fibre.** At the pass `(-1, 0)` the differential of the
landscape is zero, and the velocities of the curves that stay in the level
set through the pass are the two lines `y = ±√3·x`: the set crosses itself
there. It holds `(1, √3)` and `(1, -√3)`, but not their sum. -/
theorem pass_level_crosses :
    let M : Set (ℝ × ℝ) := {p | landscape p = 2}
    velocities M (-1, 0) = {v | v.2 ^ 2 = 3 * v.1 ^ 2} ∧
      (1, √3) ∈ velocities M (-1, 0) ∧ (1, -√3) ∈ velocities M (-1, 0) ∧
      ((1, √3) + (1, -√3) : ℝ × ℝ) ∉ velocities M (-1, 0) ∧
      HasFDerivAt landscape (0 : ℝ × ℝ →L[ℝ] ℝ) (-1, 0) := by
  intro M
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hset : velocities M (-1, 0) = {v | v.2 ^ 2 = 3 * v.1 ^ 2} := by
    ext v
    constructor
    · rintro ⟨γ, h0, hγ, hd⟩
      have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
      simp only [zero_add, h0] at hs
      have hx : Tendsto (fun t : ℝ => t⁻¹ * ((γ t).1 + 1)) (𝓝[≠] 0)
          (𝓝 v.1) := by
        have := (continuous_fst.tendsto v).comp hs
        refine this.congr fun t => ?_
        simp only [Function.comp_apply, Prod.smul_fst, Prod.fst_sub,
          smul_eq_mul]
        ring
      have hy : Tendsto (fun t : ℝ => t⁻¹ * (γ t).2) (𝓝[≠] 0) (𝓝 v.2) := by
        have := (continuous_snd.tendsto v).comp hs
        refine this.congr fun t => ?_
        simp
      have hc : Tendsto (fun t : ℝ => 2 - (γ t).1) (𝓝[≠] 0) (𝓝 3) := by
        have h1 : Tendsto γ (𝓝[≠] 0) (𝓝 (γ 0)) :=
          hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hq : Continuous fun q : ℝ × ℝ => 2 - q.1 := by fun_prop
        have h2 : Tendsto (fun t : ℝ => 2 - (γ t).1) (𝓝[≠] 0)
            (𝓝 (2 - (γ 0).1)) := (hq.tendsto (γ 0)).comp h1
        rw [h0] at h2
        norm_num at h2
        exact h2
      have hl : Tendsto (fun t : ℝ => (t⁻¹ * (γ t).2) ^ 2) (𝓝[≠] 0)
          (𝓝 (v.2 ^ 2)) := hy.pow 2
      have hr : Tendsto
          (fun t : ℝ => (t⁻¹ * ((γ t).1 + 1)) ^ 2 * (2 - (γ t).1))
          (𝓝[≠] 0) (𝓝 (v.1 ^ 2 * 3)) := (hx.pow 2).mul hc
      have heq : (fun t : ℝ => (t⁻¹ * (γ t).2) ^ 2) =ᶠ[𝓝[≠] 0]
          fun t : ℝ => (t⁻¹ * ((γ t).1 + 1)) ^ 2 * (2 - (γ t).1) := by
        filter_upwards [hγ.filter_mono nhdsWithin_le_nhds] with t ht
        have ht' := (pass_level (γ t)).1 ht
        rw [mul_pow, mul_pow, ht']
        ring
      have := tendsto_nhds_unique (hl.congr' heq) hr
      change v.2 ^ 2 = 3 * v.1 ^ 2
      linarith
    · intro hv
      have hv' : v.2 ^ 2 = 3 * v.1 ^ 2 := hv
      have hsq : v.2 ^ 2 = (v.1 * √3) ^ 2 := by rw [mul_pow, h3, hv']; ring
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
      · have := pass_branch v.1 1 (by norm_num)
        rwa [show (1 : ℝ) * v.1 * √3 = v.2 by rw [h]; ring] at this
      · have := pass_branch v.1 (-1) (by norm_num)
        rwa [show (-1 : ℝ) * v.1 * √3 = v.2 by rw [h]; ring] at this
  refine ⟨hset, ?_, ?_, ?_, ?_⟩
  · rw [hset]
    change (√3 : ℝ) ^ 2 = 3 * (1 : ℝ) ^ 2
    rw [h3]; norm_num
  · rw [hset]
    change (-√3 : ℝ) ^ 2 = 3 * (1 : ℝ) ^ 2
    rw [neg_sq, h3]; norm_num
  · rw [hset]
    change ¬ ((√3 + -√3 : ℝ) ^ 2 = 3 * ((1 : ℝ) + 1) ^ 2)
    norm_num
  · have h1 : HasFDerivAt (fun x : ℝ × ℝ => x.1) (.fst ℝ ℝ ℝ) (-1, 0) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun x : ℝ × ℝ => x.2) (.snd ℝ ℝ ℝ) (-1, 0) :=
      hasFDerivAt_snd
    have h := ((h1.pow 3).sub (h1.const_mul 3)).add (h2.pow 2)
    refine h.congr_fderiv ?_
    ext <;> norm_num

/-- Left of `-1` the cubic `x³ - 3x` grows. -/
theorem cubic_grows_left {x y : ℝ} (hxy : x < y) (hy : y ≤ -1) :
    x ^ 3 - 3 * x < y ^ 3 - 3 * y := by
  have h1 : 0 < (y - x) * (x ^ 2 + x * y + y ^ 2 - 3) :=
    mul_pos (sub_pos.2 hxy) (by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -1 - x)
          (by linarith : (0 : ℝ) ≤ -1 - y),
        mul_pos (by linarith : (0 : ℝ) < -1 - x)
          (by linarith : (0 : ℝ) < 2 - x),
        mul_nonneg (by linarith : (0 : ℝ) ≤ -1 - y)
          (by linarith : (0 : ℝ) ≤ 2 - y)])
  nlinarith [h1]

/-- Between `-1` and `1` the cubic `x³ - 3x` falls. -/
theorem cubic_falls_between {x y : ℝ} (hx : -1 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) : y ^ 3 - 3 * y < x ^ 3 - 3 * x := by
  have h1 : (y - x) * (x ^ 2 + x * y + y ^ 2 - 3) < 0 :=
    mul_neg_of_pos_of_neg (sub_pos.2 hxy) (by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + x)
          (by linarith : (0 : ℝ) ≤ 1 - y),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + x)
          (by linarith : (0 : ℝ) ≤ 1 - x),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + y)
          (by linarith : (0 : ℝ) ≤ 1 - y)])
  nlinarith [h1]

/-- Right of `1` the cubic `x³ - 3x` grows. -/
theorem cubic_grows_right {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    x ^ 3 - 3 * x < y ^ 3 - 3 * y := by
  have h1 : 0 < (y - x) * (x ^ 2 + x * y + y ^ 2 - 3) :=
    mul_pos (sub_pos.2 hxy) (by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1)
          (by linarith : (0 : ℝ) ≤ y - 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1)
          (by linarith : (0 : ℝ) ≤ x + 2),
        mul_pos (by linarith : (0 : ℝ) < y - 1)
          (by linarith : (0 : ℝ) < y + 2)])
  nlinarith [h1]

/-- **A piece of a level set is connected.** Let `I` be an interval of the
`x`-axis on which `x³ - 3x ≤ c`, with equality at a point `a` of `I`. Then
the part of the level set `landscape = c` over `I` is connected: it is made
of the two graphs `y = ±√(c - x³ + 3x)`, which meet at `(a, 0)`. -/
theorem landscape_piece_connected {c a : ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (ha : a ∈ I) (hga : a ^ 3 - 3 * a = c)
    (hle : ∀ x ∈ I, x ^ 3 - 3 * x ≤ c) :
    IsConnected {p : ℝ × ℝ | p.1 ∈ I ∧ landscape p = c} := by
  have hup : Continuous fun x : ℝ => (x, √(c - (x ^ 3 - 3 * x))) := by
    fun_prop
  have hdn : Continuous fun x : ℝ => (x, -√(c - (x ^ 3 - 3 * x))) := by
    fun_prop
  have hM : {p : ℝ × ℝ | p.1 ∈ I ∧ landscape p = c} =
      (fun x : ℝ => (x, √(c - (x ^ 3 - 3 * x)))) '' I ∪
      (fun x : ℝ => (x, -√(c - (x ^ 3 - 3 * x)))) '' I := by
    ext p
    constructor
    · rintro ⟨hx, hp⟩
      have hp' : p.1 ^ 3 - 3 * p.1 + p.2 ^ 2 = c := hp
      have hy : p.2 ^ 2 = c - (p.1 ^ 3 - 3 * p.1) := by linarith
      rcases le_or_gt 0 p.2 with h | h
      · refine Or.inl ⟨p.1, hx, ?_⟩
        change (p.1, √(c - (p.1 ^ 3 - 3 * p.1))) = p
        rw [← hy, Real.sqrt_sq h]
      · refine Or.inr ⟨p.1, hx, ?_⟩
        change (p.1, -√(c - (p.1 ^ 3 - 3 * p.1))) = p
        rw [← hy, ← neg_sq, Real.sqrt_sq (by linarith), neg_neg]
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · refine ⟨hx, ?_⟩
        change x ^ 3 - 3 * x + (√(c - (x ^ 3 - 3 * x))) ^ 2 = c
        rw [Real.sq_sqrt (by linarith [hle x hx])]
        ring
      · refine ⟨hx, ?_⟩
        change x ^ 3 - 3 * x + (-√(c - (x ^ 3 - 3 * x))) ^ 2 = c
        rw [neg_sq, Real.sq_sqrt (by linarith [hle x hx])]
        ring
  have h0 : √(c - (a ^ 3 - 3 * a)) = 0 := by
    rw [hga, sub_self, Real.sqrt_zero]
  have hA : ((a, 0) : ℝ × ℝ) ∈
      (fun x : ℝ => (x, √(c - (x ^ 3 - 3 * x)))) '' I :=
    ⟨a, ha, by simp only [h0]⟩
  have hB : ((a, 0) : ℝ × ℝ) ∈
      (fun x : ℝ => (x, -√(c - (x ^ 3 - 3 * x)))) '' I :=
    ⟨a, ha, by simp only [h0, neg_zero]⟩
  rw [hM]
  exact ⟨⟨(a, 0), Or.inl hA⟩,
    IsPreconnected.union (a, 0) hA hB
      (hI.image _ hup.continuousOn) (hI.image _ hdn.continuousOn)⟩

/-- The level set through the pass is one piece, which crosses itself. -/
theorem pass_level_connected :
    IsConnected {p : ℝ × ℝ | landscape p = 2} := by
  have h : {p : ℝ × ℝ | landscape p = 2} =
      {p : ℝ × ℝ | p.1 ∈ Iic (2 : ℝ) ∧ landscape p = 2} := by
    ext p
    refine ⟨fun hp => ⟨?_, hp⟩, fun hp => hp.2⟩
    have h1 := (pass_level p).1 hp
    by_contra hx
    have hx' : 2 < p.1 := not_le.1 hx
    nlinarith [sq_nonneg p.2, mul_pos (by nlinarith : (0 : ℝ) < (p.1 + 1) ^ 2)
      (sub_pos.2 hx')]
  rw [h]
  refine landscape_piece_connected isPreconnected_Iic (a := 2)
    (mem_Iic.2 le_rfl) (by norm_num) fun x hx => ?_
  nlinarith [mul_nonneg (sq_nonneg (x + 1)) (sub_nonneg.2 (mem_Iic.1 hx))]

/-- **Below the pass the fibre has two pieces.** For `-2 < c < 2` the level
set `landscape = c` is the union of two connected sets: a branch `A` on the
left of the line `x = -1` and an oval `B` around the valley, which is
bounded. The line `x = -1` separates them, so the level set is not
connected. -/
theorem fibre_below_pass {c : ℝ} (h1 : -2 < c) (h2 : c < 2) :
    ∃ A B : Set (ℝ × ℝ), {p : ℝ × ℝ | landscape p = c} = A ∪ B ∧
      IsConnected A ∧ IsConnected B ∧ (∀ p ∈ A, p.1 < -1) ∧
      (∀ p ∈ B, -1 < p.1 ∧ p.1 < 2 ∧ |p.2| < 2) ∧
      ¬ IsPreconnected {p : ℝ × ℝ | landscape p = c} := by
  have hg : Continuous fun x : ℝ => x ^ 3 - 3 * x := by fun_prop
  obtain ⟨x₁, hx₁, hg₁⟩ : ∃ x ∈ Ioo (-2 : ℝ) (-1), x ^ 3 - 3 * x = c :=
    intermediate_value_Ioo (by norm_num) hg.continuousOn
      ⟨by norm_num; exact h1, by norm_num; exact h2⟩
  obtain ⟨x₂, hx₂, hg₂⟩ : ∃ x ∈ Ioo (-1 : ℝ) 1, x ^ 3 - 3 * x = c :=
    intermediate_value_Ioo' (by norm_num) hg.continuousOn
      ⟨by norm_num; exact h1, by norm_num; exact h2⟩
  obtain ⟨x₃, hx₃, hg₃⟩ : ∃ x ∈ Ioo (1 : ℝ) 2, x ^ 3 - 3 * x = c :=
    intermediate_value_Ioo (by norm_num) hg.continuousOn
      ⟨by norm_num; exact h1, by norm_num; exact h2⟩
  have hM : {p : ℝ × ℝ | landscape p = c} =
      {p : ℝ × ℝ | p.1 ∈ Iic x₁ ∧ landscape p = c} ∪
      {p : ℝ × ℝ | p.1 ∈ Icc x₂ x₃ ∧ landscape p = c} := by
    ext p
    constructor
    · intro hp
      have hp' : p.1 ^ 3 - 3 * p.1 + p.2 ^ 2 = c := hp
      have hle : p.1 ^ 3 - 3 * p.1 ≤ c := by nlinarith [sq_nonneg p.2]
      rcases le_or_gt p.1 x₁ with h | h
      · exact Or.inl ⟨h, hp⟩
      · refine Or.inr ⟨⟨?_, ?_⟩, hp⟩
        · by_contra hlt
          rw [not_le] at hlt
          rcases le_or_gt p.1 (-1) with h' | h'
          · linarith [cubic_grows_left h h']
          · linarith [cubic_falls_between h'.le hlt hx₂.2.le]
        · by_contra hlt
          rw [not_le] at hlt
          linarith [cubic_grows_right hx₃.1.le hlt]
    · rintro (⟨-, hp⟩ | ⟨-, hp⟩) <;> exact hp
  have hA : IsConnected {p : ℝ × ℝ | p.1 ∈ Iic x₁ ∧ landscape p = c} := by
    refine landscape_piece_connected isPreconnected_Iic (mem_Iic.2 le_rfl)
      hg₁ fun x hx => ?_
    rcases (mem_Iic.1 hx).eq_or_lt with h | h
    · rw [h, hg₁]
    · linarith [cubic_grows_left h hx₁.2.le]
  have h23 : x₂ ≤ x₃ := by linarith [hx₂.2, hx₃.1]
  have hB : IsConnected
      {p : ℝ × ℝ | p.1 ∈ Icc x₂ x₃ ∧ landscape p = c} := by
    refine landscape_piece_connected isPreconnected_Icc
      (left_mem_Icc.2 h23) hg₂ fun x hx => ?_
    rcases le_or_gt x 1 with h | h
    · rcases hx.1.eq_or_lt with h' | h'
      · rw [← h', hg₂]
      · linarith [cubic_falls_between hx₂.1.le h' h]
    · rcases hx.2.eq_or_lt with h' | h'
      · rw [h', hg₃]
      · linarith [cubic_grows_right h.le h']
  have hleft : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Iic x₁ ∧ landscape p = c},
      p.1 < -1 := fun p hp => lt_of_le_of_lt hp.1 hx₁.2
  have hright : ∀ p ∈ {p : ℝ × ℝ | p.1 ∈ Icc x₂ x₃ ∧ landscape p = c},
      -1 < p.1 ∧ p.1 < 2 ∧ |p.2| < 2 := by
    rintro p ⟨hx, hp⟩
    have hp' : p.1 ^ 3 - 3 * p.1 + p.2 ^ 2 = c := hp
    have hx1 : -1 < p.1 := lt_of_lt_of_le hx₂.1 hx.1
    refine ⟨hx1, lt_of_le_of_lt hx.2 hx₃.2, ?_⟩
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    nlinarith [mul_nonneg (sq_nonneg (p.1 - 1))
      (by linarith : (0 : ℝ) ≤ p.1 + 2)]
  refine ⟨_, _, hM, hA, hB, hleft, hright, fun hpre => ?_⟩
  have hu : IsOpen {p : ℝ × ℝ | p.1 < -1} :=
    isOpen_lt continuous_fst continuous_const
  have hv : IsOpen {p : ℝ × ℝ | -1 < p.1} :=
    isOpen_lt continuous_const continuous_fst
  have hsub : {p : ℝ × ℝ | landscape p = c} ⊆
      {p : ℝ × ℝ | p.1 < -1} ∪ {p : ℝ × ℝ | -1 < p.1} := by
    rw [hM]
    rintro p (hp | hp)
    · exact Or.inl (hleft p hp)
    · exact Or.inr (hright p hp).1
  have hp₁ : ((x₁, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | landscape p = c} := by
    change x₁ ^ 3 - 3 * x₁ + (0 : ℝ) ^ 2 = c
    rw [hg₁.symm]; ring
  have hp₂ : ((x₂, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | landscape p = c} := by
    change x₂ ^ 3 - 3 * x₂ + (0 : ℝ) ^ 2 = c
    rw [hg₂.symm]; ring
  obtain ⟨z, -, hz1, hz2⟩ := hpre _ _ hu hv hsub
    ⟨(x₁, 0), hp₁, hx₁.2⟩ ⟨(x₂, 0), hp₂, hx₂.1⟩
  exact lt_asymm (show z.1 < -1 from hz1) (show -1 < z.1 from hz2)

/-- **Above the pass the fibre is one piece.** For `c > 2` the level set
`landscape = c` is connected. So when the value passes `2`, the value of the
pass, the two pieces of `fibre_below_pass` become one. -/
theorem fibre_above_pass {c : ℝ} (hc : 2 < c) :
    IsConnected {p : ℝ × ℝ | landscape p = c} := by
  have hg : Continuous fun x : ℝ => x ^ 3 - 3 * x := by fun_prop
  obtain ⟨x₀, hx₀, hg₀⟩ : ∃ x ∈ Ioo 2 c, x ^ 3 - 3 * x = c :=
    intermediate_value_Ioo hc.le hg.continuousOn
      ⟨by norm_num; exact hc, by
        nlinarith [mul_pos (by linarith : (0 : ℝ) < c)
          (by nlinarith : (0 : ℝ) < c ^ 2 - 4)]⟩
  have hM : {p : ℝ × ℝ | landscape p = c} =
      {p : ℝ × ℝ | p.1 ∈ Iic x₀ ∧ landscape p = c} := by
    ext p
    refine ⟨fun hp => ⟨?_, hp⟩, fun hp => hp.2⟩
    have hp' : p.1 ^ 3 - 3 * p.1 + p.2 ^ 2 = c := hp
    by_contra hx
    have hx' : x₀ < p.1 := not_le.1 hx
    nlinarith [cubic_grows_right (by linarith [hx₀.1] : (1 : ℝ) ≤ x₀) hx',
      sq_nonneg p.2]
  rw [hM]
  refine landscape_piece_connected isPreconnected_Iic (mem_Iic.2 le_rfl)
    hg₀ fun x hx => ?_
  rcases le_or_gt x 2 with h | h
  · nlinarith [mul_nonneg (sq_nonneg (x + 1)) (sub_nonneg.2 h)]
  · rcases (mem_Iic.1 hx).eq_or_lt with h' | h'
    · rw [h', hg₀]
    · linarith [cubic_grows_right (by linarith : (1 : ℝ) ≤ x) h']

/-- **At the valley the oval is a point.** The level set over `-2`, the value
of the valley, is the point `(1, 0)` together with a branch on the left of
the line `x = -2`. -/
theorem valley_level (p : ℝ × ℝ) :
    landscape p = -2 ↔
      p = (1, 0) ∨ (p.1 ≤ -2 ∧ p.2 ^ 2 = (p.1 - 1) ^ 2 * (-2 - p.1)) := by
  unfold landscape
  constructor
  · intro h
    have h' : p.2 ^ 2 = (p.1 - 1) ^ 2 * (-2 - p.1) := by
      linear_combination h
    rcases le_or_gt p.1 (-2) with hx | hx
    · exact Or.inr ⟨hx, h'⟩
    · left
      have h1 : 0 ≤ (p.1 - 1) ^ 2 * (p.1 + 2) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      have h2 : p.2 ^ 2 = 0 := by nlinarith [sq_nonneg p.2]
      have h3 : (p.1 - 1) ^ 2 * (p.1 + 2) = 0 := by nlinarith
      have h4 : p.1 = 1 := by
        rcases mul_eq_zero.1 h3 with h | h
        · have := (pow_eq_zero_iff two_ne_zero).1 h
          linarith
        · linarith
      exact Prod.ext h4 ((pow_eq_zero_iff two_ne_zero).1 h2)
  · rintro (rfl | ⟨-, h⟩)
    · norm_num
    · linear_combination h

/-- **Below the valley the fibre is one piece again.** For `c < -2` the level
set `landscape = c` is connected and lies on the left of the line
`x = -2`: the oval is gone. -/
theorem fibre_below_valley {c : ℝ} (hc : c < -2) :
    IsConnected {p : ℝ × ℝ | landscape p = c} ∧
      ∀ p : ℝ × ℝ, landscape p = c → p.1 < -2 := by
  have hg : Continuous fun x : ℝ => x ^ 3 - 3 * x := by fun_prop
  obtain ⟨x₁, hx₁, hg₁⟩ : ∃ x ∈ Ioo c (-2), x ^ 3 - 3 * x = c :=
    intermediate_value_Ioo hc.le hg.continuousOn
      ⟨by
        nlinarith [mul_pos (by linarith : (0 : ℝ) < -c)
          (by nlinarith : (0 : ℝ) < c ^ 2 - 4)], by norm_num; exact hc⟩
  have hx : ∀ p : ℝ × ℝ, landscape p = c → p.1 ≤ x₁ := by
    intro p hp
    have hp' : p.1 ^ 3 - 3 * p.1 + p.2 ^ 2 = c := hp
    by_contra hlt
    rw [not_le] at hlt
    rcases le_or_gt p.1 (-1) with h | h
    · nlinarith [cubic_grows_left hlt h, sq_nonneg p.2]
    · nlinarith [mul_nonneg (sq_nonneg (p.1 - 1))
        (by linarith : (0 : ℝ) ≤ p.1 + 2), sq_nonneg p.2]
  have hM : {p : ℝ × ℝ | landscape p = c} =
      {p : ℝ × ℝ | p.1 ∈ Iic x₁ ∧ landscape p = c} := by
    ext p
    exact ⟨fun hp => ⟨hx p hp, hp⟩, fun hp => hp.2⟩
  refine ⟨?_, fun p hp => lt_of_le_of_lt (hx p hp) hx₁.2⟩
  rw [hM]
  refine landscape_piece_connected isPreconnected_Iic (mem_Iic.2 le_rfl)
    hg₁ fun x hx' => ?_
  rcases (mem_Iic.1 hx').eq_or_lt with h | h
  · rw [h, hg₁]
  · linarith [cubic_grows_left h (by linarith [hx₁.2] : x₁ ≤ -1)]

end Fibres

/-! ## Matrices of determinant one, and rotations -/

section Matrices

open Matrix

variable {n : ℕ}

/-- **The differential of the determinant** at `A` is `H ↦ tr(adj A · H)`,
with the adjugate matrix of `A` (Jacobi's formula). -/
theorem det_differential (A : Matrix (Fin n) (Fin n) ℝ) :
    HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ => M.det)
      (LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℝ ℝ ∘ₗ
        LinearMap.mulLeft ℝ A.adjugate)) A := by
  let f : ContinuousMultilinearMap ℝ (fun _ : Fin n => Fin n → ℝ) ℝ :=
    ⟨Matrix.detRowAlternating.toMultilinearMap,
      (continuous_id (X := Matrix (Fin n) (Fin n) ℝ)).matrix_det⟩
  have h := f.hasFDerivAt A
  have e : f.linearDeriv A = LinearMap.toContinuousLinearMap
      (Matrix.traceLinearMap (Fin n) ℝ ℝ ∘ₗ
        LinearMap.mulLeft ℝ A.adjugate) := by
    refine ContinuousLinearMap.ext fun (H : Matrix (Fin n) (Fin n) ℝ) => ?_
    refine (f.linearDeriv_apply A H).trans ?_
    change ∑ i, (A.updateRow i (H i)).det = (A.adjugate * H).trace
    have h1 : ∀ i, (A.updateRow i (H i)).det =
        ∑ j, A.adjugate j i * H i j := by
      intro i
      rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
        ← Matrix.adjugate_transpose]
      rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    rfl
  rw [e] at h
  exact h

/-- **Determinant one.** Every matrix with `det A = 1` is a regular point of
this equation: the differential of the determinant at `A`, in the direction
`A` itself, is `n`. The tangent space at `A` consists of the `H` with
`tr(A⁻¹H) = 0`, and at the identity of the matrices of trace `0`. -/
theorem det_one_tangent [NeZero n] :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, A.det = 1 →
      (A.adjugate * A).trace = n ∧
      velocities {M : Matrix (Fin n) (Fin n) ℝ | M.det = 1} A =
        {H | (A⁻¹ * H).trace = 0}) ∧
    velocities {M : Matrix (Fin n) (Fin n) ℝ | M.det = 1} 1 =
      {H | H.trace = 0} := by
  have key : ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det = 1 →
      (A.adjugate * A).trace = n ∧
      velocities {M : Matrix (Fin n) (Fin n) ℝ | M.det = 1} A =
        {H | (A⁻¹ * H).trace = 0} := by
    intro A hA
    have hn : (A.adjugate * A).trace = n := by
      rw [Matrix.adjugate_mul, hA, one_smul, Matrix.trace_one,
        Fintype.card_fin]
    refine ⟨hn, ?_⟩
    let _ := Matrix.normedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
    let _ := Matrix.normedSpace (m := Fin n) (n := Fin n) (R := ℝ) (α := ℝ)
    have hd := det_differential A
    have hC : ContDiffAt ℝ 1 (fun M : Matrix (Fin n) (Fin n) ℝ => M.det)
        A := by
      have : ContDiff ℝ 1 (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) := by
        simp_rw [Matrix.det_apply]
        fun_prop
      exact this.contDiffAt
    have hs : Function.Surjective
        (fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) A) := by
      intro c
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
      refine ⟨(c / n) • A, ?_⟩
      rw [hd.fderiv]
      change (A.adjugate * ((c / n) • A)).trace = c
      rw [Matrix.mul_smul, Matrix.trace_smul, hn, smul_eq_mul,
        div_mul_cancel₀ _ hn0]
    have hH : ∀ H, fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) A
        H = (A⁻¹ * H).trace := by
      intro H
      rw [hd.fderiv, Matrix.inv_def, hA, Ring.inverse_one, one_smul]
      rfl
    have h := tangent_is_kernel hC hs
    simp only [hA] at h
    refine h.trans ?_
    ext H
    change fderiv ℝ (fun M : Matrix (Fin n) (Fin n) ℝ => M.det) A H = 0 ↔ _
    rw [hH]
    rfl
  refine ⟨key, ?_⟩
  rw [(key 1 Matrix.det_one).2]
  simp

/-- The tangent space at a matrix `A` with `det A = 1`, the matrices `H` with
`tr(A⁻¹H) = 0`, has the dimension `n² - 1`. For `A = I` these are the matrices
of trace `0`, and for `n = 2` the dimension is `3`. -/
theorem trace_zero_dimension [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det = 1) :
    Module.finrank ℝ (LinearMap.ker (Matrix.traceLinearMap (Fin n) ℝ ℝ ∘ₗ
      LinearMap.mulLeft ℝ A⁻¹)) = n ^ 2 - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (Matrix.traceLinearMap (Fin n) ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ A⁻¹)
  have hs : LinearMap.range (Matrix.traceLinearMap (Fin n) ℝ ℝ ∘ₗ
      LinearMap.mulLeft ℝ A⁻¹) = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    refine ⟨A * Matrix.single 0 0 c, ?_⟩
    have h1 : A⁻¹ * (A * Matrix.single 0 0 c) = Matrix.single 0 0 c := by
      rw [← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (by rw [hA]; exact isUnit_one),
        Matrix.one_mul]
    simp [h1]
  rw [hs, finrank_top, Module.finrank_self, Module.finrank_matrix,
    Module.finrank_self, Fintype.card_fin, mul_one] at h
  rw [sq]
  omega

/-- **Three generators.** A `2 × 2` matrix has trace `0` exactly when it is a
combination of the generators of a squeeze, a rotation and a shear, and then
in one way only: `(a, b; c, -a)` has the coefficients `a`, `c` and `b + c`.
The generators are the velocities at `t = 0` of the rotation by the angle `t`,
of the shear `(1, t; 0, 1)` and of the squeeze `diag(eᵗ, e⁻ᵗ)`. -/
theorem three_generators :
    (∀ a b c : ℝ, !![a, b; c, -a] = a • !![(1 : ℝ), 0; 0, -1] +
      c • !![(0 : ℝ), -1; 1, 0] + (b + c) • !![(0 : ℝ), 1; 0, 0]) ∧
    (∀ H : Matrix (Fin 2) (Fin 2) ℝ, H.trace = 0 ↔
      ∃! u : ℝ × ℝ × ℝ, H = u.1 • !![(1 : ℝ), 0; 0, -1] +
        u.2.1 • !![(0 : ℝ), -1; 1, 0] + u.2.2 • !![(0 : ℝ), 1; 0, 0]) ∧
    HasDerivAt (fun t : ℝ => !![Real.cos t, -Real.sin t;
      Real.sin t, Real.cos t]) !![0, -1; 1, 0] 0 ∧
    HasDerivAt (fun t : ℝ => !![1, t; 0, 1]) !![0, 1; 0, 0] 0 ∧
    HasDerivAt (fun t : ℝ => !![Real.exp t, 0; 0, Real.exp (-t)])
      !![1, 0; 0, -1] 0 := by
  have h1 : ∀ a b c : ℝ, !![a, b; c, -a] = a • !![(1 : ℝ), 0; 0, -1] +
      c • !![(0 : ℝ), -1; 1, 0] + (b + c) • !![(0 : ℝ), 1; 0, 0] := by
    intro a b c
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  -- a path of matrices is differentiated entry by entry
  have hm : ∀ {a b c d : ℝ → ℝ} {a' b' c' d' : ℝ}, HasDerivAt a a' 0 →
      HasDerivAt b b' 0 → HasDerivAt c c' 0 → HasDerivAt d d' 0 →
      HasDerivAt (fun t => !![a t, b t; c t, d t]) !![a', b'; c', d'] 0 := by
    intro a b c d a' b' c' d' ha hb hc hd
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  have hcos : HasDerivAt Real.cos 0 0 := by
    simpa using Real.hasDerivAt_cos 0
  have hsin : HasDerivAt Real.sin 1 0 := by
    simpa using Real.hasDerivAt_sin 0
  have hexp : HasDerivAt Real.exp 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  have hexn : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
  refine ⟨h1, fun H => ⟨fun h => ?_, ?_⟩, hm hcos hsin.neg hsin hcos,
    hm (hasDerivAt_const _ _) (hasDerivAt_id _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _),
    hm hexp (hasDerivAt_const _ _) (hasDerivAt_const _ _) hexn⟩
  · rw [Matrix.trace_fin_two] at h
    refine ⟨(H 0 0, H 1 0, H 0 1 + H 1 0), ?_, ?_⟩
    · have h2 : H = !![H 0 0, H 0 1; H 1 0, -H 0 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
        linarith
      exact h2.trans (h1 _ _ _)
    · rintro ⟨u, v, w⟩ hu
      have e0 := congrFun (congrFun hu 0) 0
      have e1 := congrFun (congrFun hu 1) 0
      have e2 := congrFun (congrFun hu 0) 1
      simp at e0 e1 e2
      ext <;> simp [e0, e1, e2]
  · rintro ⟨u, hu, -⟩
    rw [hu]
    simp [Matrix.trace_fin_two]

/-- The sanity check: for `H = (1, 2; 3, -1)`, of trace `0`, the determinant
of `I + hH` is `1 - 7h²`, without a term of the first order; for `H = I`, of
trace `2`, it is `1 + 2h + h²`. -/
theorem det_near_one (h : ℝ) :
    (1 + h • !![(1 : ℝ), 2; 3, -1]).det = 1 - 7 * h ^ 2 ∧
      (1 + h • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 1 + 2 * h + h ^ 2 := by
  constructor <;> simp [Matrix.det_fin_two] <;> ring

/-- **Rotations.** The map `A ↦ AᵀA` has at `A` the differential
`H ↦ HᵀA + AᵀH`. If `A` is orthogonal, this differential maps onto the
symmetric matrices, so `A` is a regular point. The tangent space at the
identity consists of the skew matrices, `Hᵀ = -H`. -/
theorem rotations_tangent :
    (∀ A : Matrix (Fin n) (Fin n) ℝ, ∃ L : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
      Matrix (Fin n) (Fin n) ℝ, (∀ H, L H = Hᵀ * A + Aᵀ * H) ∧
        HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ => Mᵀ * M) L A) ∧
    (∀ A : Matrix (Fin n) (Fin n) ℝ, Aᵀ * A = 1 →
      ∀ S : Matrix (Fin n) (Fin n) ℝ, Sᵀ = S →
        ∃ H : Matrix (Fin n) (Fin n) ℝ, Hᵀ * A + Aᵀ * H = S) ∧
    velocities {A : Matrix (Fin n) (Fin n) ℝ | Aᵀ * A = 1} 1 =
      {H | Hᵀ = -H} := by
  refine ⟨fun A => ?_, fun A hA S hS => ⟨(1 / 2 : ℝ) • (A * S), ?_⟩, ?_⟩
  · let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun := fun H => Hᵀ * A + Aᵀ * H
        map_add' := fun H K => by
          rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
        map_smul' := fun c H => by
          rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
            ← smul_add, RingHom.id_apply] }
    refine ⟨LinearMap.toContinuousLinearMap L, fun H => rfl, ?_⟩
    let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
    let _ := Matrix.linftyOpNormedAlgebra (n := Fin n) (R := ℝ) (α := ℝ)
    have ht : HasFDerivAt (fun M : Matrix (Fin n) (Fin n) ℝ => Mᵀ)
        (LinearMap.toContinuousLinearMap
          (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap) A :=
      (LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv
        (Fin n) (Fin n) ℝ ℝ).toLinearMap).hasFDerivAt
    refine (ht.mul' (hasFDerivAt_id A)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun H => ?_
    exact add_comm (Aᵀ * H) (Hᵀ * A)
  · rw [Matrix.transpose_smul, Matrix.transpose_mul, hS, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_assoc, hA, Matrix.mul_one,
      ← Matrix.mul_assoc, hA, Matrix.one_mul, ← add_smul]
    norm_num
  · ext H
    constructor
    · rintro ⟨γ, h0, hγ, hd⟩
      have hent : ∀ i j, HasDerivAt (fun t => γ t i j) (H i j) 0 := by
        intro i j
        exact hasDerivAt_pi.1 (hasDerivAt_pi.1 hd i) j
      ext i j
      have h1 : HasDerivAt (fun t => ((γ t)ᵀ * γ t) i j)
          (∑ k, (H k i * γ 0 k j + γ 0 k i * H k j)) 0 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact HasDerivAt.fun_sum fun k _ => (hent k i).mul (hent k j)
      have h2 : HasDerivAt (fun t => ((γ t)ᵀ * γ t) i j) 0 0 := by
        refine (hasDerivAt_const (0 : ℝ)
          ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).congr_of_eventuallyEq ?_
        filter_upwards [hγ] with t ht
        rw [show (γ t)ᵀ * γ t = 1 from ht]
      have h3 := h1.unique h2
      rw [h0] at h3
      simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
        one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at h3
      rw [Matrix.transpose_apply, Matrix.neg_apply]
      linarith
    · intro hH
      have hH' : Hᵀ = -H := hH
      let _ := Matrix.linftyOpNormedRing (n := Fin n) (α := ℝ)
      let _ := Matrix.linftyOpNormedAlgebra (n := Fin n) (R := ℝ) (α := ℝ)
      refine ⟨fun t => NormedSpace.exp (t • H), by simp,
        Eventually.of_forall fun t => ?_, ?_⟩
      · change (NormedSpace.exp (t • H))ᵀ * NormedSpace.exp (t • H) = 1
        rw [← Matrix.exp_transpose, Matrix.transpose_smul, hH', smul_neg,
          Matrix.exp_neg]
        exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1
          (Matrix.isUnit_exp _))
      · have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) H (0 : ℝ)
        refine h.congr_deriv ?_
        simp

end Matrices

section Skew

open Matrix

/-- The **skew matrices**, `Hᵀ = -H`: the tangent space of the orthogonal
matrices at the identity. -/
def skewMatrices (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {H | Hᵀ = -H}
  add_mem' := fun {A B} (hA : Aᵀ = -A) (hB : Bᵀ = -B) => by
    change (A + B)ᵀ = -(A + B)
    rw [Matrix.transpose_add, hA, hB, neg_add]
  zero_mem' := by simp
  smul_mem' := fun c A (hA : Aᵀ = -A) => by
    change (c • A)ᵀ = -(c • A)
    rw [Matrix.transpose_smul, hA, smul_neg]

private theorem skew_entry {n : ℕ} (H : skewMatrices n) (i j : Fin n) :
    H.1 j i = -H.1 i j :=
  congrFun (congrFun (show H.1ᵀ = -H.1 from H.2) i) j

private noncomputable def skewEquiv (n : ℕ) : skewMatrices n ≃ₗ[ℝ]
    ({p : Fin n × Fin n // p.1 < p.2} → ℝ) where
  toFun H p := H.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else
    if h : j < i then -f ⟨(j, i), h⟩ else 0, by
      change _ᵀ = -_
      ext i j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.not_gt]
      · subst h; simp
      · simp [h, h.not_gt]⟩
  left_inv H := by
    ext i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h]
    · subst h
      have := skew_entry H i i
      simp; linarith
    · simp [h, h.not_gt, skew_entry H j i]
  right_inv f := by
    ext ⟨⟨i, j⟩, h⟩
    have h' : i < j := h
    simp [h']

/-- **The dimension of the rotations**: a skew matrix of order `n` is given
by its `n(n - 1)/2` entries above the diagonal; `1` in the plane, `3` in
space. -/
theorem skew_dimension (n : ℕ) :
    Module.finrank ℝ (skewMatrices n) = n * (n - 1) / 2 := by
  rw [(skewEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_subtype]
  have h1 : (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2).card =
      ∑ j : Fin n, (j : ℕ) := by
    rw [← Finset.univ_product_univ, Finset.card_filter,
      Finset.sum_product_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.card_filter, show (Finset.univ.filter fun i : Fin n =>
      i < j) = Finset.Iio j by ext; simp, Fin.card_Iio]
  rw [h1, Fin.sum_univ_eq_sum_range (fun j => j) n, Finset.sum_range_id]

/-- In space a skew matrix is the cross product with one vector `w`, the
**angular velocity**: `Hx = w × x`, the velocity of the point `x` of a
rotating body. -/
theorem skew_is_cross {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : Hᵀ = -H) :
    ∃! w : Fin 3 → ℝ, ∀ x, H *ᵥ x = crossProduct w x := by
  have hs : ∀ i j, H j i = -H i j := fun i j =>
    congrFun (congrFun hH i) j
  have hd : ∀ i, H i i = 0 := fun i => by linarith [hs i i]
  refine ⟨![H 2 1, H 0 2, H 1 0], fun x => ?_, fun w hw => ?_⟩
  · ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, crossProduct, hd,
        hs 1 2, hs 0 2, hs 0 1] <;> ring
  · have e0 := congrFun (hw (Pi.single 0 1)) 1
    have e1 := congrFun (hw (Pi.single 1 1)) 2
    have e2 := congrFun (hw (Pi.single 2 1)) 0
    simp [crossProduct] at e0 e1 e2
    ext i
    fin_cases i
    · exact e1.symm
    · exact e2.symm
    · exact e0.symm

end Skew

/-! ## Lagrange's multipliers -/

section Lagrange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The first step: no change along the level set.** Let `p` be a regular
point of the level set of `G`, and let `f` have at `p` its largest or smallest
value among the points of this set near `p`. Then the differential of `f` is
zero on every tangent vector. Proof: Fermat's theorem for `f` along a curve
in the set. -/
theorem zero_on_tangent [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {G : E → F} {f : E → ℝ} {p : E}
    (hG : ContDiffAt ℝ 1 G p) (hp : Function.Surjective (fderiv ℝ G p))
    (hf : DifferentiableAt ℝ f p)
    (hext : IsLocalExtrOn f {x | G x = G p} p) :
    ∀ v, fderiv ℝ G p v = 0 → fderiv ℝ f p v = 0 := by
  intro v hv
  have hv' : v ∈ velocities {x | G x = G p} p := by
    rw [tangent_is_kernel hG hp]; exact hv
  obtain ⟨γ, h0, hγ, hd⟩ := hv'
  have hlim : Tendsto γ (𝓝 0) (𝓝[{x | G x = G p}] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hγ⟩
    rw [← h0]
    exact hd.continuousAt
  rw [← h0] at hext hf
  have h1 : IsLocalExtr (f ∘ γ) 0 := by
    rw [h0] at hext
    have : IsExtrFilter f (𝓝[{x | G x = G p}] p) (γ 0) := by
      rw [h0]; exact hext
    exact this.comp_of_tendsto hlim
  have h2 := h1.hasDerivAt_eq_zero (hf.hasFDerivAt.comp_hasDerivAt 0 hd)
  rwa [h0] at h2

/-- **The second step is linear algebra.** A linear form that is zero
wherever `m` given linear forms are all zero is a combination of them. -/
theorem forms_zero_on_kernel {m : ℕ} (L : Fin m → E →L[ℝ] ℝ)
    (K : E →L[ℝ] ℝ) (h : ∀ v, (∀ i, L i v = 0) → K v = 0) :
    ∃ l : Fin m → ℝ, K = ∑ i, l i • L i := by
  have h1 := mem_span_of_iInf_ker_le_ker (𝕜 := ℝ)
    (L := fun i => (L i : E →ₗ[ℝ] ℝ)) (K := (K : E →ₗ[ℝ] ℝ)) (by
      intro v hv
      rw [Submodule.mem_iInf] at hv
      exact h v fun i => hv i)
  obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  refine ⟨l, ?_⟩
  ext v
  have := congrArg (fun M : E →ₗ[ℝ] ℝ => M v) hl
  simpa using this.symm

/-- **Lagrange's multipliers**, for the differentials: let `F 1, …, F m` be of
class `C¹` near `p`, with linearly independent differentials at `p`, and let
`f` have at `p` its largest or smallest value among the points near `p` with
the same values of `F 1, …, F m`. Then `Df(p) = ∑ λᵢ DFᵢ(p)` with exactly one
choice of the numbers `λᵢ`. -/
theorem lagrange_differentials [CompleteSpace E] {m : ℕ} {F : Fin m → E → ℝ}
    {f : E → ℝ} {p : E} (hF : ∀ i, ContDiffAt ℝ 1 (F i) p)
    (hind : LinearIndependent ℝ fun i => fderiv ℝ (F i) p)
    (hf : DifferentiableAt ℝ f p)
    (hext : IsLocalExtrOn f {x | ∀ i, F i x = F i p} p) :
    ∃! l : Fin m → ℝ, fderiv ℝ f p = ∑ i, l i • fderiv ℝ (F i) p := by
  set G : E → Fin m → ℝ := fun x i => F i x with hGdef
  have hG : ContDiffAt ℝ 1 G p := contDiffAt_pi.2 hF
  have hGd : fderiv ℝ G p =
      ContinuousLinearMap.pi fun i => fderiv ℝ (F i) p :=
    fderiv_pi fun i => (hF i).differentiableAt one_ne_zero
  have hp : Function.Surjective (fderiv ℝ G p) := by
    rw [hGd]; exact (regular_iff_rows _).2 hind
  have hset : {x | ∀ i, F i x = F i p} = {x | G x = G p} := by
    ext x; exact funext_iff.symm
  rw [hset] at hext
  obtain ⟨l, hl⟩ := forms_zero_on_kernel (fun i => fderiv ℝ (F i) p)
    (fderiv ℝ f p) fun v hv => zero_on_tangent hG hp hf hext v (by
      rw [hGd]; ext i; exact hv i)
  refine ⟨l, hl, fun l' hl' => ?_⟩
  have h1 : ∑ i, (l' i - l i) • fderiv ℝ (F i) p = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← hl, ← hl', sub_self]
  funext i
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind _ h1 i)

/-- The same for one condition `F = c`, whose differential at `p` is not
zero. -/
theorem lagrange_one [CompleteSpace E] {F f : E → ℝ} {p : E}
    (hF : ContDiffAt ℝ 1 F p) (h0 : fderiv ℝ F p ≠ 0)
    (hf : DifferentiableAt ℝ f p)
    (hext : IsLocalExtrOn f {x | F x = F p} p) :
    ∃! l : ℝ, fderiv ℝ f p = l • fderiv ℝ F p := by
  obtain ⟨l, hl, hu⟩ := lagrange_differentials (F := fun _ : Fin 1 => F)
    (fun _ => hF) (by
      rw [linearIndependent_unique_iff]; exact h0) hf (by simpa using hext)
  refine ⟨l 0, by simpa using hl, fun l' hl' => ?_⟩
  exact congrFun (hu (fun _ => l') (by simpa using hl')) 0

/-- **Lagrange's multipliers** for gradients, in a space with a scalar
product: `∇f(p) = ∑ λᵢ ∇Fᵢ(p)`. -/
theorem lagrange {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {m : ℕ} {F : Fin m → H → ℝ} {f : H → ℝ} {p : H}
    (hF : ∀ i, ContDiffAt ℝ 1 (F i) p)
    (hind : LinearIndependent ℝ fun i => ∇ (F i) p)
    (hf : DifferentiableAt ℝ f p)
    (hext : IsLocalExtrOn f {x | ∀ i, F i x = F i p} p) :
    ∃! l : Fin m → ℝ, ∇ f p = ∑ i, l i • ∇ (F i) p := by
  set e := (InnerProductSpace.toDual ℝ H).symm with he
  have hg : ∀ h : H → ℝ, ∇ h p = e (fderiv ℝ h p) := fun h => rfl
  have key : ∀ l : Fin m → ℝ, ∇ f p = ∑ i, l i • ∇ (F i) p ↔
      fderiv ℝ f p = ∑ i, l i • fderiv ℝ (F i) p := by
    intro l
    have h1 : ∑ i, l i • ∇ (F i) p =
        e (∑ i, l i • fderiv ℝ (F i) p) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hg]; simp [he]
    rw [h1, hg, e.injective.eq_iff]
  have hind' : LinearIndependent ℝ fun i => fderiv ℝ (F i) p := by
    rw [Fintype.linearIndependent_iff] at hind ⊢
    intro c hc
    apply hind c
    have h2 : ∑ i, c i • ∇ (F i) p =
        e (∑ i, c i • fderiv ℝ (F i) p) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [hg]; simp [he]
    rw [h2, hc, map_zero]
  obtain ⟨l, hl, hu⟩ := lagrange_differentials hF hind' hf hext
  exact ⟨l, (key l).2 hl, fun l' hl' => hu l' ((key l').1 hl')⟩

/-- **Touching level sets.** If `Df(p) = λ DF(p)` and `Df(p) ≠ 0`, then the
level sets of `f` and of `F` through `p` have the same tangent vectors. -/
theorem level_sets_touch {f F : E → ℝ} {p : E} {l : ℝ}
    (h : fderiv ℝ f p = l • fderiv ℝ F p) (h0 : fderiv ℝ f p ≠ 0) (v : E) :
    fderiv ℝ f p v = 0 ↔ fderiv ℝ F p v = 0 := by
  have hl : l ≠ 0 := by
    rintro rfl
    exact h0 (by rw [h, zero_smul])
  rw [h]
  simp [hl]

/-- **The regular point is needed.** On the curve `y² = x³` the function `x`
is smallest at `0`. The differential of `y² - x³` is zero there, that of `x`
is not, so there is no multiplier. -/
theorem regular_needed :
    let F : ℝ × ℝ → ℝ := fun p => p.2 ^ 2 - p.1 ^ 3
    IsMinOn (fun p : ℝ × ℝ => p.1) {p | F p = 0} 0 ∧
      fderiv ℝ F 0 = 0 ∧
      ¬ ∃ l : ℝ, fderiv ℝ (fun p : ℝ × ℝ => p.1) 0 = l • fderiv ℝ F 0 := by
  intro F
  have hF : fderiv ℝ F 0 = 0 := by
    have h := ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := (0 : ℝ × ℝ))).pow 2).sub ((hasFDerivAt_fst (𝕜 := ℝ)
        (E := ℝ) (F := ℝ) (p := (0 : ℝ × ℝ))).pow 3)
    refine h.fderiv.trans ?_
    simp
  refine ⟨fun p hp => ?_, hF, ?_⟩
  · have h : p.2 ^ 2 - p.1 ^ 3 = 0 := hp
    change (0 : ℝ) ≤ p.1
    by_contra hneg
    have h1 : p.1 ^ 3 < 0 := Odd.pow_neg (by decide) (not_le.1 hneg)
    nlinarith [sq_nonneg p.2]
  · rintro ⟨l, hl⟩
    rw [hF, smul_zero, fderiv_fst] at hl
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hl
    simp at this

/-- **A candidate is not yet an extremum.** On the curve `y - x³ = 0` the
function `y` has the multiplier `1` at `0`, and no extremum there. -/
theorem candidate_only :
    let F : ℝ × ℝ → ℝ := fun p => p.2 - p.1 ^ 3
    fderiv ℝ (fun p : ℝ × ℝ => p.2) 0 = (1 : ℝ) • fderiv ℝ F 0 ∧
      fderiv ℝ F 0 ≠ 0 ∧
      ¬ IsLocalExtrOn (fun p : ℝ × ℝ => p.2) {p | F p = 0} 0 := by
  intro F
  have hF : fderiv ℝ F 0 = .snd ℝ ℝ ℝ := by
    have h := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
      (p := (0 : ℝ × ℝ))).sub ((hasFDerivAt_fst (𝕜 := ℝ)
        (E := ℝ) (F := ℝ) (p := (0 : ℝ × ℝ))).pow 3)
    refine h.fderiv.trans ?_
    simp
  have hlim : Tendsto (fun t : ℝ => (t, t ^ 3)) (𝓝 0)
      (𝓝[{p | F p = 0}] (0 : ℝ × ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => ?_⟩
    · have : Continuous fun t : ℝ => (t, t ^ 3) := by fun_prop
      simpa [← Prod.mk_zero_zero] using this.tendsto 0
    · change t ^ 3 - t ^ 3 = 0
      ring
  refine ⟨by rw [hF, one_smul, fderiv_snd], ?_, ?_⟩
  · rw [hF]
    intro h
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) h
    simp at this
  · rintro (h | h)
    · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually h)
      have h1 := hb (y := -(ε / 2)) (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_neg,
          abs_of_pos (by positivity)]
        linarith)
      have h2 : (0 : ℝ) ≤ (-(ε / 2)) ^ 3 := h1
      have h3 : (-(ε / 2)) ^ 3 < 0 :=
        Odd.pow_neg (by decide) (by linarith)
      linarith
    · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually h)
      have h1 := hb (y := ε / 2) (by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
        linarith)
      have h2 : (ε / 2) ^ 3 ≤ (0 : ℝ) := h1
      have h3 : 0 < (ε / 2) ^ 3 := by positivity
      linarith

/-- **The multiplier is a rate.** Let `x c` be a point with the values
`F i (x c) = c i` of the conditions, depending on `c` with a differential, and
let `Df = ∑ λᵢ DFᵢ` at `x c`. Then the partial derivative of the value
`f (x c)` by `cᵢ` is `λᵢ`. -/
theorem multiplier_rate {m : ℕ} {f : E → ℝ} {F : Fin m → E → ℝ}
    {x : (Fin m → ℝ) → E} {c l : Fin m → ℝ} (hx : DifferentiableAt ℝ x c)
    (hF : ∀ i, DifferentiableAt ℝ (F i) (x c))
    (hf : DifferentiableAt ℝ f (x c))
    (hcond : ∀ᶠ c' in 𝓝 c, ∀ i, F i (x c') = c' i)
    (hl : fderiv ℝ f (x c) = ∑ i, l i • fderiv ℝ (F i) (x c)) (i : Fin m) :
    fderiv ℝ (fun c => f (x c)) c (Pi.single i 1) = l i := by
  have h1 : ∀ j, fderiv ℝ (F j) (x c) ∘L fderiv ℝ x c =
      ContinuousLinearMap.proj j := by
    intro j
    have h2 := (hF j).hasFDerivAt.comp c hx.hasFDerivAt
    have h3 : HasFDerivAt (fun c' : Fin m → ℝ => c' j)
        (fderiv ℝ (F j) (x c) ∘L fderiv ℝ x c) c :=
      h2.congr_of_eventuallyEq (hcond.mono fun c' h => (h j).symm)
    exact h3.unique (hasFDerivAt_apply j c)
  have h4 := (hf.hasFDerivAt.comp c hx.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ x) c (Pi.single i 1) = l i
  rw [h4, hl]
  have h5 : ∀ j, fderiv ℝ (F j) (x c) (fderiv ℝ x c (Pi.single i 1)) =
      (Pi.single i 1 : Fin m → ℝ) j := fun j =>
    congrArg (fun L : (Fin m → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) (h1 j)
  simp [h5, Pi.single_apply]

/-- For one condition `F(x(c)) = c`: `d/dc f(x(c)) = λ`. -/
theorem multiplier_rate_one {f F : E → ℝ} {x : ℝ → E} {x' : E} {c l : ℝ}
    (hx : HasDerivAt x x' c) (hF : DifferentiableAt ℝ F (x c))
    (hf : DifferentiableAt ℝ f (x c)) (hcond : ∀ᶠ t in 𝓝 c, F (x t) = t)
    (hl : fderiv ℝ f (x c) = l • fderiv ℝ F (x c)) :
    HasDerivAt (fun t => f (x t)) l c := by
  have h1 : HasDerivAt (fun t => t) (fderiv ℝ F (x c) x') c :=
    (hF.hasFDerivAt.comp_hasDerivAt c hx).congr_of_eventuallyEq
      (hcond.mono fun t h => h.symm)
  have h2 := h1.unique (hasDerivAt_id' c)
  refine (hf.hasFDerivAt.comp_hasDerivAt c hx).congr_deriv ?_
  rw [hl]
  simp [h2]

end Lagrange

section Extremes

open Matrix

/-- **The candidates on the ellipse** `2x² + 2xy + 2y² = 3`. Lagrange's
equations for `x² + y²` have the solutions `λ = 1/3` with `x = y`, `x² = 1/2`,
and `λ = 1` with `x = -y`, `x² = 3/2`; and always `x² + y² = 3λ`. -/
theorem ellipse_candidates (x y l : ℝ) :
    (2 * x ^ 2 + 2 * x * y + 2 * y ^ 2 = 3 ∧
      2 * x = l * (4 * x + 2 * y) ∧ 2 * y = l * (2 * x + 4 * y)) ↔
    x ^ 2 + y ^ 2 = 3 * l ∧ ((l = 1 / 3 ∧ x = y ∧ x ^ 2 = 1 / 2) ∨
      (l = 1 ∧ x = -y ∧ x ^ 2 = 3 / 2)) := by
  constructor
  · rintro ⟨h, h1, h2⟩
    have h3 : x ^ 2 + y ^ 2 = 3 * l := by
      linear_combination (x / 2) * h1 + (y / 2) * h2 + l * h
    refine ⟨h3, ?_⟩
    have h4 : (x - y) * (1 - l) = 0 := by linear_combination (h1 - h2) / 2
    have h5 : (x + y) * (1 - 3 * l) = 0 := by
      linear_combination (h1 + h2) / 2
    rcases mul_eq_zero.1 h4 with h6 | h6
    · have hxy : x = y := by linarith
      subst hxy
      have hx : x ^ 2 = 1 / 2 := by linarith
      left
      exact ⟨by linarith, rfl, hx⟩
    · have hl : l = 1 := by linarith
      subst hl
      have hxy : x = -y := by linarith
      right
      refine ⟨rfl, hxy, ?_⟩
      subst hxy
      linarith
  · rintro ⟨-, ⟨rfl, rfl, hx⟩ | ⟨rfl, rfl, hx⟩⟩
    · exact ⟨by linarith, by ring, by ring⟩
    · exact ⟨by linarith, by ring, by ring⟩

/-- **The extreme distances** from `0` on the ellipse are `1` and `√3`. The
proof is that of the lesson: the ellipse is closed and bounded, so there are
a largest and a smallest value; by Lagrange's theorem they are taken at
candidates; and at the candidates `x² + y²` is `1` or `3`. -/
theorem ellipse_extremes :
    IsLeast {d | ∃ x y : ℝ, 2 * x ^ 2 + 2 * x * y + 2 * y ^ 2 = 3 ∧
      d = √(x ^ 2 + y ^ 2)} 1 ∧
    IsGreatest {d | ∃ x y : ℝ, 2 * x ^ 2 + 2 * x * y + 2 * y ^ 2 = 3 ∧
      d = √(x ^ 2 + y ^ 2)} √3 := by
  set F : ℝ × ℝ → ℝ := fun p => 2 * p.1 ^ 2 + 2 * p.1 * p.2 + 2 * p.2 ^ 2
    with hF
  set f : ℝ × ℝ → ℝ := fun p => p.1 ^ 2 + p.2 ^ 2 with hf
  have hFC : ContDiff ℝ 1 F := by rw [hF]; fun_prop
  have hfC : ContDiff ℝ 1 f := by rw [hf]; fun_prop
  have hFd : ∀ p, HasFDerivAt F
      ((4 * p.1 + 2 * p.2) • .fst ℝ ℝ ℝ + (2 * p.1 + 4 * p.2) • .snd ℝ ℝ ℝ)
      p := by
    intro p
    have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
    have h2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
    refine ((((h1.pow 2).const_mul 2).add ((h1.const_mul 2).mul h2)).add
      ((h2.pow 2).const_mul 2)).congr_fderiv ?_
    ext <;> simp <;> ring
  have hfd : ∀ p, HasFDerivAt f
      ((2 * p.1) • .fst ℝ ℝ ℝ + (2 * p.2) • .snd ℝ ℝ ℝ) p := by
    intro p
    have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
    have h2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
    refine ((h1.pow 2).add (h2.pow 2)).congr_fderiv ?_
    ext <;> simp
  -- at a local extremum on the ellipse the value of `f` is `1` or `3`
  have key : ∀ p, F p = 3 → IsLocalExtrOn f {q | F q = F p} p →
      f p = 1 ∨ f p = 3 := by
    intro p hp hext
    have h0 : fderiv ℝ F p ≠ 0 := by
      rw [(hFd p).fderiv]
      intro h
      have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (p.1, p.2)) h
      simp at e1
      simp only [hF] at hp
      nlinarith
    obtain ⟨l, hl, -⟩ := lagrange_one hFC.contDiffAt h0
      (hfC.differentiable one_ne_zero p) hext
    rw [(hFd p).fderiv, (hfd p).fderiv] at hl
    have e1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0)) hl
    have e2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1)) hl
    simp at e1 e2
    obtain ⟨h3, ⟨h4, -⟩ | ⟨h4, -⟩⟩ :=
      (ellipse_candidates p.1 p.2 l).1 ⟨hp, e1, e2⟩
    · left; simp only [hf]; rw [h3, h4]; norm_num
    · right; simp only [hf]; rw [h3, h4]; norm_num
  have hcomp : IsCompact {q | F q = 3} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq hFC.continuous continuous_const) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨2, fun q hq => ?_⟩
    have hq' : 2 * q.1 ^ 2 + 2 * q.1 * q.2 + 2 * q.2 ^ 2 = 3 := hq
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ?_ ?_ <;> rw [Real.norm_eq_abs] <;>
      refine abs_le_of_sq_le_sq ?_ (by norm_num) <;>
      nlinarith [sq_nonneg (q.1 + q.2)]
  have hne : ({q | F q = 3} : Set (ℝ × ℝ)).Nonempty :=
    ⟨(√(1 / 2), √(1 / 2)), by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      simp only [mem_ofPred_eq, hF]
      linear_combination 6 * this⟩
  obtain ⟨p, hp, hmin⟩ := hcomp.exists_isMinOn hne hfC.continuous.continuousOn
  obtain ⟨q, hq, hmax⟩ := hcomp.exists_isMaxOn hne hfC.continuous.continuousOn
  have hp' : F p = 3 := hp
  have hq' : F q = 3 := hq
  have hlow : ∀ x y : ℝ, 2 * x ^ 2 + 2 * x * y + 2 * y ^ 2 = 3 →
      1 ≤ x ^ 2 + y ^ 2 := by
    intro x y h
    have h1 : f p ≤ f (x, y) := hmin (show F (x, y) = 3 from h)
    have h2 : IsLocalExtrOn f {q | F q = F p} p :=
      Or.inl (by rw [hp']; exact hmin.isLocalMinOn)
    have h3 : f (x, y) = x ^ 2 + y ^ 2 := rfl
    rcases key p hp' h2 with h4 | h4 <;> linarith
  have hupp : ∀ x y : ℝ, 2 * x ^ 2 + 2 * x * y + 2 * y ^ 2 = 3 →
      x ^ 2 + y ^ 2 ≤ 3 := by
    intro x y h
    have h1 : f (x, y) ≤ f q := hmax (show F (x, y) = 3 from h)
    have h2 : IsLocalExtrOn f {r | F r = F q} q :=
      Or.inr (by rw [hq']; exact hmax.isLocalMaxOn)
    have h3 : f (x, y) = x ^ 2 + y ^ 2 := rfl
    rcases key q hq' h2 with h4 | h4 <;> linarith
  refine ⟨⟨⟨√(1 / 2), √(1 / 2), ?_, ?_⟩, ?_⟩,
    ⟨√(3 / 2), -√(3 / 2), ?_, ?_⟩, ?_⟩
  · have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    linear_combination 6 * this
  · rw [Real.sq_sqrt (by norm_num)]; norm_num
  · rintro d ⟨x, y, h, rfl⟩
    exact Real.one_le_sqrt.2 (hlow x y h)
  · have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)
    linear_combination 2 * this
  · rw [neg_sq, Real.sq_sqrt (by norm_num)]; norm_num
  · rintro d ⟨x, y, h, rfl⟩
    exact Real.sqrt_le_sqrt (hupp x y h)

end Extremes

/-! ## A symmetric matrix, and the largest product -/

section Forms

open Matrix

variable {n : ℕ}

private theorem form_deriv (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (p : Fin n → ℝ) : HasFDerivAt (fun x : Fin n → ℝ => x ⬝ᵥ A *ᵥ x)
      (∑ i, (2 * (A *ᵥ p) i) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) p := by
  have h1 : ∀ i, HasFDerivAt (fun x : Fin n → ℝ => x i)
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) p :=
    fun i => hasFDerivAt_apply i p
  have h2 : ∀ i, HasFDerivAt (fun x : Fin n → ℝ => (A *ᵥ x) i)
      (∑ j, A i j • (ContinuousLinearMap.proj j :
        (Fin n → ℝ) →L[ℝ] ℝ)) p := by
    intro i
    simp only [mulVec, dotProduct]
    exact HasFDerivAt.fun_sum fun j _ => (h1 j).const_mul (A i j)
  have h3 : HasFDerivAt (fun x : Fin n → ℝ => ∑ i, x i * (A *ᵥ x) i)
      (∑ i, (p i • (∑ j, A i j • (ContinuousLinearMap.proj j :
        (Fin n → ℝ) →L[ℝ] ℝ)) + (A *ᵥ p) i •
          (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))) p :=
    HasFDerivAt.fun_sum fun i _ => (h1 i).mul (h2 i)
  refine h3.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  have h4 : ∑ i, p i * ∑ j, A i j * v j = ∑ i, (A *ᵥ p) i * v i := by
    have e1 : ∑ i, p i * ∑ j, A i j * v j = p ⬝ᵥ A *ᵥ v := rfl
    have e2 : ∑ i, (A *ᵥ p) i * v i = (A *ᵥ p) ⬝ᵥ v := rfl
    rw [e1, e2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]
  simp [Finset.sum_add_distrib, h4]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Every symmetric matrix has a real eigenvector.** The form `⟨x, Ax⟩` has
a largest value on the unit sphere, which is closed and bounded. At the place
where it is taken Lagrange's equation says `Ax = λx`: the multiplier is an
eigenvalue, and it is the largest value itself. -/
theorem symmetric_eigenvector [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) : ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧
      ∃ l : ℝ, A *ᵥ v = l • v ∧ v ⬝ᵥ A *ᵥ v = l ∧
        ∀ w : Fin n → ℝ, w ⬝ᵥ w = 1 → w ⬝ᵥ A *ᵥ w ≤ l := by
  set f : (Fin n → ℝ) → ℝ := fun x => x ⬝ᵥ A *ᵥ x with hf
  set F : (Fin n → ℝ) → ℝ := fun x => x ⬝ᵥ x with hF
  have hfC : ContDiff ℝ 1 f := by
    rw [hf]; simp only [dotProduct, mulVec]; fun_prop
  have hFC : ContDiff ℝ 1 F := by
    rw [hF]; simp only [dotProduct]; fun_prop
  have hFd : ∀ p, HasFDerivAt F (∑ i, (2 * p i) •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) p := by
    intro p
    simpa using form_deriv 1 (by simp [Matrix.IsSymm]) p
  have hcomp : IsCompact {x | F x = 1} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq hFC.continuous continuous_const) ?_
    refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have h1 : x i * x i ≤ ∑ j, x j * x j :=
      Finset.single_le_sum (f := fun j => x j * x j)
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    have h2 : ∑ j, x j * x j = 1 := hx
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one
  have hne : ({x | F x = 1} : Set (Fin n → ℝ)).Nonempty :=
    ⟨Pi.single 0 1, by simp [hF]⟩
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne hfC.continuous.continuousOn
  have hp' : F p = 1 := hp
  have hsum : ∀ (c : Fin n → ℝ) (j : Fin n), (∑ i, (2 * c i) •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) (Pi.single j 1) =
        2 * c j := by
    intro c j
    simp [Pi.single_apply]
  have h0 : fderiv ℝ F p ≠ 0 := by
    rw [(hFd p).fderiv]
    intro h
    have hz : p = 0 := by
      ext j
      have := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) h
      simp only [hsum] at this
      simpa using this
    rw [hz] at hp'
    simp [hF] at hp'
  obtain ⟨l, hl, -⟩ := lagrange_one hFC.contDiffAt h0
    (hfC.differentiable one_ne_zero p)
    (Or.inr (by rw [hp']; exact hmax.isLocalMaxOn))
  rw [(hFd p).fderiv, (form_deriv A hA p).fderiv] at hl
  have heig : A *ᵥ p = l • p := by
    ext j
    have h1 := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hl
    simp only [_root_.smul_apply, hsum, smul_eq_mul] at h1
    rw [Pi.smul_apply, smul_eq_mul]
    linarith
  have hval : p ⬝ᵥ A *ᵥ p = l := by
    rw [heig, dotProduct_smul, show p ⬝ᵥ p = 1 from hp', smul_eq_mul,
      mul_one]
  refine ⟨p, hp', l, heig, hval, fun w hw => ?_⟩
  rw [← hval]
  exact hmax (show F w = 1 from hw)

private theorem prod_deriv (p : Fin n → ℝ) :
    HasFDerivAt (fun x : Fin n → ℝ => ∏ i, x i)
      (∑ i, (∏ j ∈ Finset.univ.erase i, p j) •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) p :=
  HasFDerivAt.finsetProd fun i _ => hasFDerivAt_apply i p

/-- **Lagrange's equations for the product.** Let `x₁, …, xₙ` be positive with
the sum `s`. The partial derivatives of the product, the products of all
factors but one, are all equal to one number `λ` exactly when all `xᵢ` are
equal to `s/n`; and then `λ = (s/n)ⁿ⁻¹`. -/
theorem product_candidates [NeZero n] {x : Fin n → ℝ} {s : ℝ}
    (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = s) (l : ℝ) :
    (∀ i, ∏ j ∈ Finset.univ.erase i, x j = l) ↔
      (∀ i, x i = s / n) ∧ l = (s / n) ^ (n - 1) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  constructor
  · intro h
    have h1 : ∀ i, x i * l = ∏ j, x j := fun i => by
      rw [← h i, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hP : 0 < ∏ j, x j := Finset.prod_pos fun i _ => hx i
    have hl : l ≠ 0 := by
      intro h0
      have := h1 0
      rw [h0, mul_zero] at this
      exact hP.ne this
    have h2 : ∀ i, x i = x 0 := fun i =>
      mul_right_cancel₀ hl ((h1 i).trans (h1 0).symm)
    have h3 : ∀ i, x i = s / n := by
      have h4 : (n : ℝ) * x 0 = s := by
        rw [← hs, Finset.sum_congr rfl fun i _ => h2 i]
        simp
      intro i
      rw [h2 i, eq_div_iff hn, mul_comm]
      exact h4
    refine ⟨h3, ?_⟩
    rw [← h 0, Finset.prod_congr rfl fun j _ => h3 j, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  · rintro ⟨h, rfl⟩ i
    rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]

/-- **The largest product at a given sum**, proved with a multiplier: among
the numbers `xᵢ ≥ 0` with the sum `s > 0` the product is largest, `(s/n)ⁿ`,
exactly when all of them are equal to `s/n`. This is the inequality of the
arithmetic and the geometric mean. -/
theorem largest_product [NeZero n] {s : ℝ} (hs : 0 < s) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i = s) :
    ∏ i, x i ≤ (s / n) ^ n ∧
      (∏ i, x i = (s / n) ^ n ↔ ∀ i, x i = s / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  set f : (Fin n → ℝ) → ℝ := fun x => ∏ i, x i with hf
  set F : (Fin n → ℝ) → ℝ := fun x => ∑ i, x i with hF
  have hfC : ContDiff ℝ 1 f := by rw [hf]; fun_prop
  have hFC : ContDiff ℝ 1 F := by rw [hF]; fun_prop
  set S : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ F x = s} with hS
  have hcomp : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun i =>
          isClosed_le continuous_const (continuous_apply i)
      exact h1.inter (isClosed_eq hFC.continuous continuous_const)
    · refine (Metric.isBounded_iff_subset_closedBall 0).2
        ⟨s, fun y hy => ?_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hs.le]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hy.1 i), ← hy.2]
      exact Finset.single_le_sum (f := fun j => y j) (fun j _ => hy.1 j)
        (Finset.mem_univ i)
  have hmid : (fun _ => s / n : Fin n → ℝ) ∈ S := by
    refine ⟨fun i => by positivity, ?_⟩
    simp only [hF, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hfmid : f (fun _ => s / n) = (s / n) ^ n := by
    simp [hf, div_pow]
  -- the largest value is taken only where all numbers are equal
  have key : ∀ p ∈ S, IsMaxOn f S p → ∀ i, p i = s / n := by
    intro p hp hmax
    have hpos : 0 < f p := by
      have h1 : f (fun _ => s / n) ≤ f p := hmax hmid
      rw [hfmid] at h1
      exact lt_of_lt_of_le (by positivity) h1
    have hpi : ∀ i, 0 < p i := by
      intro i
      refine lt_of_le_of_ne (hp.1 i) fun h => ?_
      have : f p = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
      linarith
    have hnear : ∀ᶠ y in 𝓝 p, ∀ i, 0 ≤ y i := by
      refine eventually_all.2 fun i => ?_
      filter_upwards [(continuous_apply i).continuousAt.eventually
        (lt_mem_nhds (hpi i))] with y hy
      exact le_of_lt hy
    have hext : IsLocalExtrOn f {y | F y = F p} p := by
      refine Or.inr ?_
      filter_upwards [hnear.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with y hy hyF
      exact hmax ⟨hy, (show F y = F p from hyF).trans hp.2⟩
    have hFd : HasFDerivAt F (∑ i, (ContinuousLinearMap.proj i :
        (Fin n → ℝ) →L[ℝ] ℝ)) p :=
      HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i p
    have hFs : ∀ j, (∑ i, (ContinuousLinearMap.proj i :
        (Fin n → ℝ) →L[ℝ] ℝ)) (Pi.single j 1) = 1 := by
      intro j; simp [Pi.single_apply]
    have h0 : fderiv ℝ F p ≠ 0 := by
      rw [hFd.fderiv]
      intro h
      have := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single 0 1)) h
      simp only [hFs] at this
      simp at this
    obtain ⟨l, hl, -⟩ := lagrange_one hFC.contDiffAt h0
      (hfC.differentiable one_ne_zero p) hext
    rw [hFd.fderiv, (prod_deriv p).fderiv] at hl
    refine ((product_candidates hpi hp.2 l).1 fun i => ?_).1
    have h1 := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) hl
    simp only [_root_.smul_apply, hFs] at h1
    simpa [Pi.single_apply] using h1
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn ⟨_, hmid⟩
    hfC.continuous.continuousOn
  have hpmid : p = fun _ => s / n := funext (key p hp hmax)
  have hle : ∀ y ∈ S, f y ≤ (s / n) ^ n := by
    intro y hy
    rw [← hfmid, ← hpmid]
    exact hmax hy
  refine ⟨hle x ⟨hx, hsum⟩, fun h => ?_, fun h => ?_⟩
  · refine key x ⟨hx, hsum⟩ fun y hy => ?_
    change f y ≤ f x
    rw [show f x = (s / n) ^ n from h]
    exact hle y hy
  · rw [Finset.prod_congr rfl fun i _ => h i]
    simp [div_pow]

/-- **The multiplier in numbers.** A rectangle with `x + y = s` has the area
at most `s²/4`, with equality for `x = y = s/2` only. The multiplier `s/2` is
the derivative of `s²/4`: for `s = 10` the area is `25` and the multiplier
`5`, for `s = 11` the area is `30.25`. -/
theorem rectangle (s : ℝ) :
    (∀ x y : ℝ, x + y = s → x * y ≤ s ^ 2 / 4 ∧
      (x * y = s ^ 2 / 4 ↔ x = s / 2 ∧ y = s / 2)) ∧
    HasDerivAt (fun s : ℝ => s ^ 2 / 4) (s / 2) s ∧
    ((10 : ℝ) ^ 2 / 4 = 25 ∧ (10 : ℝ) / 2 = 5 ∧
      (11 : ℝ) ^ 2 / 4 = 30.25) := by
  refine ⟨fun x y h => ⟨?_, fun he => ?_, ?_⟩, ?_, by norm_num⟩
  · subst h; nlinarith [sq_nonneg (x - y)]
  · have h1 : (x - y) ^ 2 = 0 := by
      subst h; linear_combination (-4 : ℝ) * he
    have h2 : x - y = 0 := (pow_eq_zero_iff two_ne_zero).1 h1
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩; ring
  · refine ((hasDerivAt_pow 2 s).div_const 4).congr_deriv ?_
    norm_num; ring

end Forms

/-! ## Gibbs's weights -/

section Gibbs

variable {n : ℕ}

/-- The **entropy** `S(p) = −∑ pᵢ ln pᵢ` of the weights `p₁, …, pₙ`. (In Lean
`log 0 = 0`, so a weight that is zero contributes zero.) -/
noncomputable def entropy (p : Fin n → ℝ) : ℝ := -∑ i, p i * Real.log (p i)

/-- The sum `Z(β) = ∑ e^(−βEᵢ)` that makes the total weight one. -/
noncomputable def partition (E : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ i, Real.exp (-(β * E i))

/-- **Gibbs's weights** `pᵢ = e^(−βEᵢ)/Z(β)`. -/
noncomputable def gibbs (E : Fin n → ℝ) (β : ℝ) (i : Fin n) : ℝ :=
  Real.exp (-(β * E i)) / partition E β

private theorem partition_pos [NeZero n] (E : Fin n → ℝ) (β : ℝ) :
    0 < partition E β :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem gibbs_pos [NeZero n] (E : Fin n → ℝ) (β : ℝ) (i : Fin n) :
    0 < gibbs E β i := div_pos (Real.exp_pos _) (partition_pos E β)

private theorem gibbs_sum [NeZero n] (E : Fin n → ℝ) (β : ℝ) :
    ∑ i, gibbs E β i = 1 := by
  simp only [gibbs, ← Finset.sum_div]
  exact div_self (partition_pos E β).ne'

private theorem log_gibbs [NeZero n] (E : Fin n → ℝ) (β : ℝ) (i : Fin n) :
    Real.log (gibbs E β i) = -(β * E i) - Real.log (partition E β) := by
  rw [gibbs, Real.log_div (Real.exp_pos _).ne' (partition_pos E β).ne',
    Real.log_exp]

private theorem sum_proj (c : Fin n → ℝ) (j : Fin n) :
    (∑ i, c i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      (Pi.single j 1) = c j := by
  simp [Pi.single_apply]

private theorem coord_deriv (p : Fin n → ℝ) (i : Fin n) :
    HasFDerivAt (fun x : Fin n → ℝ => x i)
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) p :=
  hasFDerivAt_apply i p

private theorem entropy_deriv {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) :
    HasFDerivAt (entropy (n := n)) (∑ i, (-Real.log (p i) - 1) •
      (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) p := by
  have h1 : ∀ i, HasFDerivAt (fun q : Fin n → ℝ => q i * Real.log (q i))
      ((Real.log (p i) + 1) • (ContinuousLinearMap.proj i :
        (Fin n → ℝ) →L[ℝ] ℝ)) p := by
    intro i
    have h := Real.hasDerivAt_mul_log (hp i).ne'
    exact h.comp_hasFDerivAt (f := fun x : Fin n → ℝ => x i) p
      (coord_deriv p i)
  have h2 := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => h1 i).neg
  refine h2.congr_fderiv ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ContinuousLinearMap.ext fun v => ?_
  simp
  ring

/-- **Gibbs's weights from Lagrange's theorem.** Let the weights `pᵢ > 0` have
the sum one, let the numbers `Eᵢ` be not all equal, and let the entropy have a
local extremum at `p` among the weights with the same sum and the same mean of
`E`. Then with two multipliers `−ln pᵢ − 1 = α + βEᵢ` for every `i`, hence `p`
is Gibbs's weight `e^(−βEᵢ)/Z(β)`, and `α = ln Z(β) − 1`. -/
theorem gibbs_from_lagrange [NeZero n] {E p : Fin n → ℝ}
    (hE : ∃ i j, E i ≠ E j) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hext : IsLocalExtrOn entropy
      {q | ∑ i, q i = ∑ i, p i ∧ ∑ i, q i * E i = ∑ i, p i * E i} p) :
    ∃ α β : ℝ, (∀ i, -Real.log (p i) - 1 = α + β * E i) ∧
      p = gibbs E β ∧ α = Real.log (partition E β) - 1 := by
  set F : Fin 2 → (Fin n → ℝ) → ℝ :=
    ![fun q => ∑ i, q i, fun q => ∑ i, q i * E i] with hF
  have hd0 : HasFDerivAt (F 0) (∑ i, (1 : ℝ) • (ContinuousLinearMap.proj i :
      (Fin n → ℝ) →L[ℝ] ℝ)) p := by
    refine (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      coord_deriv p i).congr_fderiv ?_
    simp
  have hd1 : HasFDerivAt (F 1) (∑ i, E i • (ContinuousLinearMap.proj i :
      (Fin n → ℝ) →L[ℝ] ℝ)) p :=
    HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
      (coord_deriv p i).mul_const (E i)
  have hC : ∀ k, ContDiffAt ℝ 1 (F k) p := by
    intro k
    fin_cases k
    · change ContDiffAt ℝ 1 (fun q : Fin n → ℝ => ∑ i, q i) p
      fun_prop
    · change ContDiffAt ℝ 1 (fun q : Fin n → ℝ => ∑ i, q i * E i) p
      fun_prop
  have hind : LinearIndependent ℝ fun k => fderiv ℝ (F k) p := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_two, hd0.fderiv, hd1.fderiv] at hg
    have h2 : ∀ j, g 0 + g 1 * E j = 0 := by
      intro j
      have := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hg
      simp only [_root_.add_apply, _root_.smul_apply, sum_proj,
        smul_eq_mul, mul_one, _root_.zero_apply] at this
      exact this
    obtain ⟨i, j, hij⟩ := hE
    have h3 : g 1 * (E i - E j) = 0 := by linear_combination h2 i - h2 j
    have h4 : g 1 = 0 := (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hij)
    have h5 : g 0 = 0 := by simpa [h4] using h2 i
    intro k
    fin_cases k
    · exact h5
    · exact h4
  have hext' : IsLocalExtrOn entropy {q | ∀ k, F k q = F k p} p := by
    have hset : {q | ∀ k, F k q = F k p} =
        {q | ∑ i, q i = ∑ i, p i ∧ ∑ i, q i * E i = ∑ i, p i * E i} := by
      ext q
      simp [hF, Fin.forall_fin_two]
    rw [hset]
    exact hext
  obtain ⟨l, hl, -⟩ := lagrange_differentials hC hind
    (entropy_deriv hp).differentiableAt hext'
  rw [Fin.sum_univ_two, hd0.fderiv, hd1.fderiv, (entropy_deriv hp).fderiv]
    at hl
  have hm : ∀ i, -Real.log (p i) - 1 = l 0 + l 1 * E i := by
    intro j
    have := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single j 1)) hl
    simp only [_root_.add_apply, _root_.smul_apply, sum_proj,
      smul_eq_mul, mul_one] at this
    exact this
  have hpe : ∀ i, p i = Real.exp (-(l 0 + 1)) * Real.exp (-(l 1 * E i)) := by
    intro i
    rw [← Real.exp_add, ← Real.exp_log (hp i)]
    congr 1
    linear_combination -(hm i)
  have hZ : Real.exp (-(l 0 + 1)) * partition E (l 1) = 1 := by
    rw [partition, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => (hpe i).symm).trans h1
  have hZ' : partition E (l 1) = Real.exp (l 0 + 1) := by
    have := congrArg (Real.exp (l 0 + 1) * ·) hZ
    simp only [mul_one] at this
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_mul] at this
  refine ⟨l 0, l 1, hm, ?_, ?_⟩
  · ext i
    rw [gibbs, hZ', hpe i, Real.exp_neg (l 0 + 1)]
    field_simp
  · rw [hZ', Real.log_exp]
    ring

/-- The **entropy of Gibbs's weights** is `S = βU + ln Z(β)`, where
`U = ∑ pᵢEᵢ` is the mean. -/
theorem gibbs_entropy [NeZero n] (E : Fin n → ℝ) (β : ℝ) :
    entropy (gibbs E β) =
      β * ∑ i, gibbs E β i * E i + Real.log (partition E β) := by
  have h1 : ∀ i, gibbs E β i * Real.log (gibbs E β i) =
      -(β * (gibbs E β i * E i)) -
        gibbs E β i * Real.log (partition E β) := by
    intro i; rw [log_gibbs]; ring
  rw [entropy, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, gibbs_sum]
  ring

/-- **Gibbs's weights have the largest entropy**, and they are the only ones
that have it: if the weights `qᵢ ≥ 0` have the sum one and the same mean of
`E`, then `S(q) ≤ S(p)`, with equality for `q = p` only. The whole proof is
the inequality `ln x ≤ x − 1`. -/
theorem gibbs_largest [NeZero n] (E : Fin n → ℝ) (β : ℝ) {q : Fin n → ℝ}
    (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1)
    (hU : ∑ i, q i * E i = ∑ i, gibbs E β i * E i) :
    entropy q ≤ entropy (gibbs E β) ∧
      (entropy q = entropy (gibbs E β) ↔ q = gibbs E β) := by
  set p := gibbs E β with hpdef
  have hp : ∀ i, 0 < p i := gibbs_pos E β
  have hp1 : ∑ i, p i = 1 := gibbs_sum E β
  -- each term `pᵢ − qᵢ + qᵢ ln qᵢ − qᵢ ln pᵢ` is at least zero
  set t : Fin n → ℝ := fun i =>
    p i - q i + q i * Real.log (q i) - q i * Real.log (p i) with ht
  have ht0 : ∀ i, 0 ≤ t i := by
    intro i
    rcases (hq i).eq_or_lt with h | h
    · simp only [ht, ← h]; simpa using (hp i).le
    · have h2 := Real.log_le_sub_one_of_pos (div_pos (hp i) h)
      rw [Real.log_div (hp i).ne' h.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 h.le
      have h4 : q i * (p i / q i - 1) = p i - q i := by field_simp
      rw [h4] at h3
      simp only [ht]; linarith
  have ht1 : ∀ i, t i = 0 → q i = p i := by
    intro i hi
    rcases (hq i).eq_or_lt with h | h
    · simp only [ht, ← h] at hi
      have := hp i
      simp at hi
      linarith
    · by_contra hne
      have hx : p i / q i ≠ 1 := fun h2 => hne ((div_eq_one_iff_eq h.ne').1 h2
        ).symm
      have h2 := Real.log_lt_sub_one_of_pos (div_pos (hp i) h) hx
      rw [Real.log_div (hp i).ne' h.ne'] at h2
      have h3 := mul_lt_mul_of_pos_left h2 h
      have h4 : q i * (p i / q i - 1) = p i - q i := by field_simp
      rw [h4] at h3
      simp only [ht] at hi; linarith
  have hsum : ∑ i, t i = entropy p - entropy q := by
    have h2 : ∑ i, q i * Real.log (p i) =
        -(β * ∑ i, p i * E i) - Real.log (partition E β) := by
      have h3 : ∀ i, q i * Real.log (p i) = -(β * (q i * E i)) -
          q i * Real.log (partition E β) := by
        intro i; rw [hpdef, log_gibbs]; ring
      rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1, hU,
        one_mul]
    have h4 : entropy p = β * ∑ i, p i * E i + Real.log (partition E β) :=
      gibbs_entropy E β
    simp only [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h2, h1, hp1, h4, entropy]
    ring
  have hnn : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => ht0 i
  refine ⟨by linarith, fun h => ?_, fun h => by rw [h]⟩
  have h0 : ∑ i, t i = 0 := by rw [hsum, h]; ring
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ht0 i).1 h0
  exact funext fun i => ht1 i (h2 i (Finset.mem_univ i))

end Gibbs

section Temperature

variable {n : ℕ}

/-- The mean `U(β) = ∑ pᵢEᵢ` for Gibbs's weights. -/
noncomputable def meanEnergy (E : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ i, gibbs E β i * E i

private theorem partition_deriv (E : Fin n → ℝ) (β : ℝ) :
    HasDerivAt (partition E) (-∑ i, E i * Real.exp (-(β * E i))) β := by
  have h1 : ∀ i ∈ Finset.univ, HasDerivAt (fun b => Real.exp (-(b * E i)))
      (-(E i * Real.exp (-(β * E i)))) β := by
    intro i _
    have h2 : HasDerivAt (fun b : ℝ => -(b * E i)) (-(1 * E i)) β :=
      ((hasDerivAt_id β).mul_const (E i)).neg
    refine h2.exp.congr_deriv ?_
    ring
  refine (HasDerivAt.fun_sum h1).congr_deriv ?_
  rw [Finset.sum_neg_distrib]

private theorem moment_deriv (E : Fin n → ℝ) (β : ℝ) :
    HasDerivAt (fun b => ∑ i, E i * Real.exp (-(b * E i)))
      (-∑ i, E i ^ 2 * Real.exp (-(β * E i))) β := by
  have h1 : ∀ i ∈ Finset.univ,
      HasDerivAt (fun b => E i * Real.exp (-(b * E i)))
        (-(E i ^ 2 * Real.exp (-(β * E i)))) β := by
    intro i _
    have h2 : HasDerivAt (fun b : ℝ => -(b * E i)) (-(1 * E i)) β :=
      ((hasDerivAt_id β).mul_const (E i)).neg
    refine (h2.exp.const_mul (E i)).congr_deriv ?_
    ring
  refine (HasDerivAt.fun_sum h1).congr_deriv ?_
  rw [Finset.sum_neg_distrib]

private theorem mean_eq (E : Fin n → ℝ) (β : ℝ) :
    meanEnergy E β =
      (∑ i, E i * Real.exp (-(β * E i))) / partition E β := by
  rw [meanEnergy, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gibbs]; ring

private theorem mean_deriv [NeZero n] (E : Fin n → ℝ) (β : ℝ) :
    HasDerivAt (meanEnergy E)
      (-∑ i, gibbs E β i * (E i - meanEnergy E β) ^ 2) β := by
  have hZ := (partition_pos E β).ne'
  have h1 := (moment_deriv E β).div (partition_deriv E β) hZ
  have h2 : (meanEnergy E) =
      (fun b => ∑ i, E i * Real.exp (-(b * E i))) / partition E := by
    ext b; exact mean_eq E b
  rw [h2]
  refine h1.congr_deriv ?_
  have h3 : ∑ i, gibbs E β i * (E i - meanEnergy E β) ^ 2 =
      (∑ i, E i ^ 2 * Real.exp (-(β * E i))) / partition E β -
        meanEnergy E β ^ 2 := by
    have h4 : ∀ i, gibbs E β i * (E i - meanEnergy E β) ^ 2 =
        E i ^ 2 * Real.exp (-(β * E i)) / partition E β -
          2 * meanEnergy E β * (gibbs E β i * E i) +
            meanEnergy E β ^ 2 * gibbs E β i := by
      intro i; rw [gibbs]; ring
    rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, gibbs_sum,
      ← Finset.sum_div]
    change _ - 2 * meanEnergy E β * meanEnergy E β + _ = _
    ring
  rw [← h2, h3, mean_eq]
  generalize ∑ i, E i ^ 2 * Real.exp (-(β * E i)) = a
  generalize ∑ i, E i * Real.exp (-(β * E i)) = b
  field_simp
  ring

/-- **The multiplier `β` is a rate.** When `β` grows, the mean `U` falls at
the rate of the variance of `E`, and the entropy of Gibbs's weights changes
`β` times as fast as the mean: `dS = β dU`. -/
theorem inverse_temperature [NeZero n] (E : Fin n → ℝ) (β : ℝ) :
    ∃ v : ℝ, v = ∑ i, gibbs E β i * (E i - meanEnergy E β) ^ 2 ∧
      HasDerivAt (meanEnergy E) (-v) β ∧
      HasDerivAt (fun b => entropy (gibbs E b)) (β * -v) β := by
  refine ⟨_, rfl, mean_deriv E β, ?_⟩
  have h1 : (fun b => entropy (gibbs E b)) =
      fun b => b * meanEnergy E b + Real.log (partition E b) := by
    ext b; exact gibbs_entropy E b
  rw [h1]
  have hZ := (partition_pos E β).ne'
  refine (((hasDerivAt_id β).mul (mean_deriv E β)).add
    ((partition_deriv E β).log hZ)).congr_deriv ?_
  rw [neg_div, ← mean_eq]
  simp only [id]
  ring

private theorem variance_pos [NeZero n] {E : Fin n → ℝ}
    (hE : ∃ i j, E i ≠ E j) (β : ℝ) :
    0 < ∑ i, gibbs E β i * (E i - meanEnergy E β) ^ 2 := by
  refine Finset.sum_pos' (fun i _ =>
    mul_nonneg (gibbs_pos E β i).le (sq_nonneg _)) ?_
  by_contra! h
  obtain ⟨i, j, hij⟩ := hE
  have h1 : ∀ i, E i = meanEnergy E β := by
    intro i
    have h2 := h i (Finset.mem_univ i)
    have h3 : (E i - meanEnergy E β) ^ 2 ≤ 0 := by
      by_contra! h4
      exact absurd (mul_pos (gibbs_pos E β i) h4) (not_lt.2 h2)
    have h4 : E i - meanEnergy E β = 0 :=
      (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h3 (sq_nonneg _))
    linarith
  exact hij ((h1 i).trans (h1 j).symm)

/-- **The mean fixes `β`.** If `Eᵢ < U < Eⱼ` for some `i` and `j`, there is
exactly one `β` for which Gibbs's weights have the mean `U`. (The sum
`∑ e^(−β(Eᵢ − U))` grows without bound on both sides, so it has a smallest
value; there its derivative is zero, and that says that the mean is `U`.) -/
theorem mean_fixes_beta [NeZero n] {E : Fin n → ℝ} {U : ℝ}
    (hl : ∃ i, E i < U) (hr : ∃ j, U < E j) :
    ∃! β : ℝ, meanEnergy E β = U := by
  obtain ⟨i, hi⟩ := hl
  obtain ⟨j, hj⟩ := hr
  have hE : ∃ i j, E i ≠ E j := ⟨i, j, (hi.trans hj).ne⟩
  have hanti : StrictAnti (meanEnergy E) := by
    refine strictAnti_of_deriv_neg fun β => ?_
    rw [(mean_deriv E β).deriv]
    linarith [variance_pos hE β]
  refine existsUnique_of_exists_of_unique ?_ fun a b ha hb =>
    hanti.injective (ha.trans hb.symm)
  set G : Fin n → ℝ := fun k => E k - U with hG
  have hd : ∀ β, HasDerivAt (partition G)
      (-∑ k, G k * Real.exp (-(β * G k))) β := partition_deriv G
  have hcont : Continuous (partition G) :=
    continuous_iff_continuousAt.2 fun β => (hd β).continuousAt
  have hge : ∀ k β, Real.exp (-(β * G k)) ≤ partition G β := fun k β =>
    Finset.single_le_sum (f := fun k => Real.exp (-(β * G k)))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ k)
  have hlim : Tendsto (partition G) (cocompact ℝ) atTop := by
    rw [cocompact_eq_atBot_atTop, tendsto_sup]
    constructor
    · refine tendsto_atTop_mono (hge j) (Real.tendsto_exp_atTop.comp ?_)
      have hGj : 0 < G j := sub_pos.2 hj
      have h1 : Tendsto (fun β : ℝ => β * G j) atBot atBot :=
        tendsto_id.atBot_mul_const hGj
      exact tendsto_neg_atBot_atTop.comp h1
    · refine tendsto_atTop_mono (hge i) (Real.tendsto_exp_atTop.comp ?_)
      have hGi : 0 < -G i := neg_pos.2 (sub_neg.2 hi)
      have h1 : Tendsto (fun β : ℝ => β * -G i) atTop atTop :=
        tendsto_id.atTop_mul_const hGi
      refine h1.congr fun β => ?_
      ring
  obtain ⟨β, hβ⟩ := hcont.exists_forall_le hlim
  refine ⟨β, ?_⟩
  have h0 := (isMinOn_univ_iff.2 hβ).isLocalMin univ_mem |>.hasDerivAt_eq_zero
    (hd β)
  have hZ := (partition_pos E β).ne'
  have h1 : ∀ k, G k * Real.exp (-(β * G k)) =
      Real.exp (β * U) * (E k * Real.exp (-(β * E k)) -
        U * Real.exp (-(β * E k))) := by
    intro k
    have h2 : Real.exp (-(β * G k)) =
        Real.exp (β * U) * Real.exp (-(β * E k)) := by
      rw [← Real.exp_add]; congr 1; simp only [hG]; ring
    rw [h2]; simp only [hG]; ring
  rw [Finset.sum_congr rfl fun k _ => h1 k, ← Finset.mul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, neg_eq_zero, mul_eq_zero] at h0
  have h3 := h0.resolve_left (Real.exp_pos _).ne'
  rw [mean_eq, div_eq_iff hZ]
  exact sub_eq_zero.1 h3

/-- The mean **decreases** when `β` grows, if the numbers `Eᵢ` are not all
equal; so different values of `β` give different weights. -/
theorem mean_decreases [NeZero n] {E : Fin n → ℝ} (hE : ∃ i j, E i ≠ E j) :
    StrictAnti (meanEnergy E) := by
  refine strictAnti_of_deriv_neg fun β => ?_
  rw [(mean_deriv E β).deriv]
  linarith [variance_pos hE β]

/-- **The largest entropy as a function of the mean** has the derivative `β`:
if `b(u)` is the value of the multiplier that belongs to the mean `u`, and it
is continuous at `U`, then `dS/dU = b(U)`. -/
theorem entropy_rate [NeZero n] {E : Fin n → ℝ} (hE : ∃ i j, E i ≠ E j)
    {b : ℝ → ℝ} {U : ℝ} (hb : ContinuousAt b U)
    (hU : ∀ᶠ u in 𝓝 U, meanEnergy E (b u) = u) :
    HasDerivAt (fun u => entropy (gibbs E (b u))) (b U) U := by
  obtain ⟨v, hv, h1, h2⟩ := inverse_temperature E (b U)
  have hv0 : -v ≠ 0 := by
    rw [hv]; exact neg_ne_zero.2 (variance_pos hE (b U)).ne'
  have h3 : HasDerivAt b (-v)⁻¹ U := HasDerivAt.of_local_left_inverse hb h1
    hv0 hU
  refine (h2.comp U h3).congr_deriv ?_
  rw [mul_assoc, mul_inv_cancel₀ hv0, mul_one]

end Temperature

section Levels

private theorem log_seven :
    1.94591 < Real.log 7 ∧ Real.log 7 < 1.945911 := by
  have h1 : Real.log 2401 = 4 * Real.log 7 := by
    rw [show (2401 : ℝ) = 7 ^ 4 by norm_num, Real.log_pow]; norm_num
  have h2 : Real.log 2400 =
      5 * Real.log 2 + Real.log 3 + 2 * Real.log 5 := by
    rw [show (2400 : ℝ) = 2 ^ 5 * 3 * 5 ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
  have h3 : Real.log 2401 - Real.log 2400 ≤ 1 / 2400 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have := Real.log_le_sub_one_of_pos (x := (2401 / 2400 : ℝ)) (by norm_num)
    linarith
  have h4 : 1 / 2401 ≤ Real.log 2401 - Real.log 2400 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have := Real.one_sub_inv_le_log_of_pos (x := (2401 / 2400 : ℝ))
      (by norm_num)
    norm_num at this ⊢
    linarith
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9,
    Real.log_five_lt_d9]

/-- **Three levels** `0, 1, 2` with the mean `4/7`. Gibbs's weights are
`4/7, 2/7, 1/7`, each half of the one before, so `β = ln 2` and `Z = 7/4`;
the entropy is `ln 7 − (10/7) ln 2 = 0.9557`. -/
theorem three_levels :
    partition ![0, 1, 2] (Real.log 2) = 7 / 4 ∧
    gibbs ![0, 1, 2] (Real.log 2) = ![4 / 7, 2 / 7, 1 / 7] ∧
    meanEnergy ![0, 1, 2] (Real.log 2) = 4 / 7 ∧
    entropy ![4 / 7, 2 / 7, 1 / 7] =
      Real.log 7 - 10 / 7 * Real.log 2 ∧
    0.955699 < entropy ![4 / 7, 2 / 7, 1 / 7] ∧
    entropy ![4 / 7, 2 / 7, 1 / 7] < 0.955701 := by
  have e0 : Real.exp (-(Real.log 2 * 0)) = 1 := by simp
  have e1 : Real.exp (-(Real.log 2 * 1)) = 1 / 2 := by
    rw [mul_one, Real.exp_neg, Real.exp_log two_pos, one_div]
  have e2 : Real.exp (-(Real.log 2 * 2)) = 1 / 4 := by
    rw [show -(Real.log 2 * 2) = -Real.log 2 + -Real.log 2 by ring,
      Real.exp_add, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  have hZ : partition ![0, 1, 2] (Real.log 2) = 7 / 4 := by
    simp only [partition, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [e0, e1, e2]; norm_num
  have hg : gibbs ![0, 1, 2] (Real.log 2) = ![4 / 7, 2 / 7, 1 / 7] := by
    ext i
    fin_cases i
    · change Real.exp (-(Real.log 2 * 0)) / _ = 4 / 7
      rw [hZ, e0]; norm_num
    · change Real.exp (-(Real.log 2 * 1)) / _ = 2 / 7
      rw [hZ, e1]; norm_num
    · change Real.exp (-(Real.log 2 * 2)) / _ = 1 / 7
      rw [hZ, e2]; norm_num
  have hS : entropy ![4 / 7, 2 / 7, 1 / 7] =
      Real.log 7 - 10 / 7 * Real.log 2 := by
    simp only [entropy, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; ring
  refine ⟨hZ, hg, ?_, hS, ?_, ?_⟩
  · rw [meanEnergy, hg]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · rw [hS]; linarith [log_seven.1, Real.log_two_lt_d9]
  · rw [hS]; linarith [log_seven.2, Real.log_two_gt_d9]

/-- **The competitors.** The weights of the levels `0, 1, 2` with the mean
`4/7` form a segment: `(3/7 + t, 4/7 − 2t, t)` with `0 ≤ t ≤ 2/7`. Gibbs's
weights are the point `t = 1/7`; the ends `(3/7, 4/7, 0)` and `(5/7, 0, 2/7)`
have the smaller entropies `0.68291` and `0.59827`. -/
theorem level_segment :
    (∀ p : Fin 3 → ℝ, ((∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
        ∑ i, p i * ![0, 1, 2] i = 4 / 7) ↔
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 / 7 ∧ p = ![3 / 7 + t, 4 / 7 - 2 * t, t]) ∧
    (|entropy ![3 / 7, 4 / 7, 0] - 0.68291| < 0.00001 ∧
      |entropy ![5 / 7, 0, 2 / 7] - 0.59827| < 0.00001) := by
  refine ⟨fun p => ?_, ?_, ?_⟩
  · simp only [Fin.sum_univ_three, Fin.forall_fin_succ, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    constructor
    · rintro ⟨⟨h0, h1, h2, -⟩, hs, hU⟩
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h1 h2
      refine ⟨p 2, h2, by linarith, ?_⟩
      ext i
      fin_cases i
      · change p 0 = 3 / 7 + p 2; linarith
      · change p 1 = 4 / 7 - 2 * p 2; linarith
      · rfl
    · rintro ⟨t, h0, h1, rfl⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      refine ⟨⟨by linarith, by linarith, h0, fun i => i.elim0⟩, by ring,
        by ring⟩
  · have h : entropy ![3 / 7, 4 / 7, 0] =
        Real.log 7 - 3 / 7 * Real.log 3 - 8 / 7 * Real.log 2 := by
      simp only [entropy, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast; ring
    rw [h, abs_lt]
    constructor <;> linarith [log_seven.1, log_seven.2, Real.log_two_gt_d9,
      Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_three_lt_d9]
  · have h : entropy ![5 / 7, 0, 2 / 7] =
        Real.log 7 - 5 / 7 * Real.log 5 - 2 / 7 * Real.log 2 := by
      simp only [entropy, Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num)]
      ring
    rw [h, abs_lt]
    constructor <;> linarith [log_seven.1, log_seven.2, Real.log_two_gt_d9,
      Real.log_two_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

end Levels

/-! ## The exercises -/

section Exercises

open Matrix

/-- **Exercise: Kepler's equation** `E - e sin E = M` with `0 ≤ e < 1`. For
every `M` it has exactly one solution `E = g M`; the function `g` has
derivatives of every order, and `g' = 1/(1 - e cos E)`. This is largest for
`E = 0`, where it is `1/(1 - e)`: this is `31.25` for `e = 0.968`, the
eccentricity of the orbit of Halley's comet. -/
theorem ex_kepler {e : ℝ} (h0 : 0 ≤ e) (h1 : e < 1) :
    (∃ g : ℝ → ℝ, (∀ M E : ℝ, E - e * Real.sin E = M ↔ E = g M) ∧
      ContDiff ℝ ∞ g ∧ g 0 = 0 ∧
      ∀ M, HasDerivAt g (1 / (1 - e * Real.cos (g M))) M ∧
        1 / (1 - e * Real.cos (g M)) ≤ 1 / (1 - e)) ∧
    1 / (1 - 0.968 : ℝ) = 31.25 := by
  refine ⟨?_, by norm_num⟩
  have hpos : ∀ E, 0 < 1 - e * Real.cos E := fun E => by
    nlinarith [Real.cos_le_one E]
  have hd : ∀ E, HasDerivAt (fun E : ℝ => E - e * Real.sin E)
      (1 - e * Real.cos E) E := fun E =>
    (hasDerivAt_id E).sub ((Real.hasDerivAt_sin E).const_mul e)
  have hmono : StrictMono fun E : ℝ => E - e * Real.sin E :=
    strictMono_of_deriv_pos fun E => by rw [(hd E).deriv]; exact hpos E
  have hsol : ∀ M : ℝ, ∃ E : ℝ, E - e * Real.sin E = M := by
    intro M
    have hc : ContinuousOn (fun E : ℝ => E - e * Real.sin E)
        (Icc (M - 1) (M + 1)) := by fun_prop
    have h2 := intermediate_value_Icc (by linarith : M - 1 ≤ M + 1) hc
    have ha : (M - 1) - e * Real.sin (M - 1) ≤ M := by
      nlinarith [Real.neg_one_le_sin (M - 1)]
    have hb : M ≤ (M + 1) - e * Real.sin (M + 1) := by
      nlinarith [Real.sin_le_one (M + 1)]
    obtain ⟨E, -, hE⟩ := h2 ⟨ha, hb⟩
    exact ⟨E, hE⟩
  choose g hg using hsol
  have huniq : ∀ M E : ℝ, E - e * Real.sin E = M ↔ E = g M := fun M E =>
    ⟨fun h => hmono.injective (h.trans (hg M).symm), fun h => by rw [h, hg]⟩
  set F : ℝ × ℝ → ℝ := fun p => p.2 - e * Real.sin p.2 - p.1 with hF
  have hFC : ContDiff ℝ ∞ F := by rw [hF]; fun_prop
  have hFd : ∀ M, fderiv ℝ F (M, g M) (1, 0) = -1 ∧
      fderiv ℝ F (M, g M) (0, 1) = 1 - e * Real.cos (g M) := by
    intro M
    obtain ⟨hx, hy⟩ := partial_derivatives (G := F) (a := M) (b := g M)
      (hFC.differentiable (by simp) _)
    refine ⟨hx.unique ?_, hy.unique ((hd (g M)).sub_const M)⟩
    simpa using (hasDerivAt_id M).const_sub (g M - e * Real.sin (g M))
  have key : ∀ M, ContDiffAt ℝ ∞ g M ∧
      HasDerivAt g (1 / (1 - e * Real.cos (g M))) M := by
    intro M
    obtain ⟨ε, hε, δ, -, k, -, hk, h⟩ := implicit_two (k := ∞) (by simp)
      isOpen_univ hFC.contDiffOn (mem_univ (M, g M))
      (by simp only [hF, hg, sub_self])
      (by rw [(hFd M).2]; exact (hpos _).ne')
    have hmem : ∀ᶠ x in 𝓝 M, x ∈ Ioo (M - ε) (M + ε) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    have hkg : ∀ x ∈ Ioo (M - ε) (M + ε), k x = g x := fun x hx => by
      have h3 := ((h x hx).2.1 _ (h x hx).1).2 rfl
      simp only [hF] at h3
      exact (huniq x (k x)).1 (by linarith)
    have hev : g =ᶠ[𝓝 M] k := hmem.mono fun x hx => (hkg x hx).symm
    refine ⟨(hk.contDiffAt hmem).congr_of_eventuallyEq hev, ?_⟩
    have h4 := (h M (mem_of_mem_nhds hmem)).2.2.2
    rw [hkg M (mem_of_mem_nhds hmem), (hFd M).1, (hFd M).2] at h4
    refine (h4.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [neg_div, neg_neg]
  refine ⟨g, huniq, contDiff_iff_contDiffAt.2 fun M => (key M).1,
    ((huniq 0 0).1 (by simp)).symm, fun M => ⟨(key M).2, ?_⟩⟩
  exact one_div_le_one_div_of_le (by linarith)
    (by nlinarith [Real.cos_le_one (g M)])

/-- **Exercise: the roots and the coefficients.** The map `(x, y) ↦ (x + y,
xy)`, from the roots to the sum and the product, has the Jacobian determinant
`x - y`; for `x ≠ y` the inverse matrix has the rows `(x, -1)/(x - y)` and
`(-y, 1)/(x - y)`. Near a pair of equal numbers the map is not one-to-one,
because it does not notice an exchange of `x` and `y`. The roots of
`t² - 2t + 1 - h²` are `1 + h` and `1 - h`. -/
theorem ex_roots (x y : ℝ) :
    let f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun p => ![p 0 + p 1, p 0 * p 1]
    let J := !![1, 1; y, x]
    HasFDerivAt f (Matrix.toLin' J).toContinuousLinearMap ![x, y] ∧
    J.det = x - y ∧
    (x ≠ y → J⁻¹ = !![x / (x - y), -1 / (x - y);
      -y / (x - y), 1 / (x - y)]) ∧
    f ![x, y] = f ![y, x] ∧
    ∀ h t : ℝ, t ^ 2 - 2 * t + (1 - h ^ 2) = 0 ↔ t = 1 + h ∨ t = 1 - h := by
  intro f J
  refine ⟨?_, by simp [J, Matrix.det_fin_two_of], fun hxy => ?_, ?_,
    fun h t => ?_⟩
  · have h0 : HasFDerivAt (fun q : Fin 2 → ℝ => q 0)
        (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) ![x, y] :=
      hasFDerivAt_apply 0 _
    have h1 : HasFDerivAt (fun q : Fin 2 → ℝ => q 1)
        (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ) ![x, y] :=
      hasFDerivAt_apply 1 _
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · refine (h0.add h1).congr_fderiv ?_
      ext v
      simp [J, dotProduct]
    · refine (h0.mul h1).congr_fderiv ?_
      ext v
      simp [J, dotProduct]
      ring
  · have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · ext i
    fin_cases i <;> simp [f] <;> ring
  · constructor
    · intro ht
      have h2 : (t - (1 + h)) * (t - (1 - h)) = 0 := by linear_combination ht
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (rfl | rfl) <;> ring

/-- **Exercise: a minimum above a maximum.** For `x + y` on the hyperbola
`xy = 1` Lagrange's equations have two solutions, `(1, 1)` and `(-1, -1)`.
The first is a local minimum, with the value `2`; the second is a local
maximum, with the smaller value `-2`. The function has neither a largest nor
a smallest value on the hyperbola, which is not bounded. -/
theorem ex_hyperbola :
    (∀ x y l : ℝ, (1 = l * y ∧ 1 = l * x ∧ x * y = 1) ↔
      (x = 1 ∧ y = 1 ∧ l = 1) ∨ (x = -1 ∧ y = -1 ∧ l = -1)) ∧
    (∀ x y : ℝ, x * y = 1 → (0 < x → 2 ≤ x + y) ∧ (x < 0 → x + y ≤ -2)) ∧
    ∀ M : ℝ, ∃ x y : ℝ, x * y = 1 ∧ M < x + y ∧ -x + -y < -M ∧
      -x * -y = 1 := by
  refine ⟨fun x y l => ⟨?_, ?_⟩, fun x y h => ⟨fun hx => ?_, fun hx => ?_⟩,
    fun M => ?_⟩
  · rintro ⟨h1, h2, h3⟩
    have hl : l ^ 2 = 1 := by
      linear_combination (-1 : ℝ) * h1 + (-l * y) * h2 + (-l ^ 2) * h3
    have hxl : x = l := by linear_combination (-l) * h2 - x * hl
    have hyl : y = l := by linear_combination (-l) * h1 - y * hl
    have h0 : (l - 1) * (l + 1) = 0 := by linear_combination hl
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl ⟨by linarith, by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith, by linarith⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> norm_num
  · have hy : 0 < y := by
      by_contra! hy
      nlinarith [mul_nonneg hx.le (neg_nonneg.2 hy)]
    nlinarith [sq_nonneg (x - y)]
  · have hy : y < 0 := by
      by_contra! hy
      nlinarith [mul_nonneg (neg_nonneg.2 hx.le) hy]
    nlinarith [sq_nonneg (x - y)]
  · have hpos : 0 < |M| + 1 := by positivity
    have h1 : 0 < (|M| + 1)⁻¹ := inv_pos.2 hpos
    have h2 := le_abs_self M
    exact ⟨|M| + 1, (|M| + 1)⁻¹, mul_inv_cancel₀ hpos.ne', by linarith,
      by linarith, by rw [neg_mul_neg]; exact mul_inv_cancel₀ hpos.ne'⟩

/-- **Exercise: light and a mirror.** Light goes from `(0, 1)` to the point
`(x, 0)` of the mirror `y = 0` and then to `(3, 2)`. Lagrange's equation, the
equality of the two angles with the normal, holds for `x = 1` only. The way
over `(1, 0)` has the length `3√2`, and every other way is longer. -/
theorem ex_light (x : ℝ) :
    (x / √(x ^ 2 + 1) = (3 - x) / √((3 - x) ^ 2 + 4) ↔ x = 1) ∧
    3 * √2 ≤ √(x ^ 2 + 1) + √((3 - x) ^ 2 + 4) ∧
    (√(x ^ 2 + 1) + √((3 - x) ^ 2 + 4) = 3 * √2 ↔ x = 1) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha : 0 < √(x ^ 2 + 1) := by positivity
  have hb : 0 < √((3 - x) ^ 2 + 4) := by positivity
  have ha2 : √(x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hb2 : √((3 - x) ^ 2 + 4) ^ 2 = (3 - x) ^ 2 + 4 :=
    Real.sq_sqrt (by positivity)
  have e1 : √((1 : ℝ) ^ 2 + 1) = √2 := by norm_num
  have e2 : √((3 - 1 : ℝ) ^ 2 + 4) = 2 * √2 := by
    rw [show ((3 - 1 : ℝ) ^ 2 + 4) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h3 : (x + 1) / √2 ≤ √(x ^ 2 + 1) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, hsq]
    nlinarith [sq_nonneg (x - 1)]
  have h4 : (5 - x) / √2 ≤ √((3 - x) ^ 2 + 4) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, hsq]
    nlinarith [sq_nonneg (x - 1)]
  have h5 : (x + 1) / √2 + (5 - x) / √2 = 3 * √2 := by
    field_simp
    rw [hsq]; ring
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, by linarith, fun h => ?_, fun h => ?_⟩
  · rw [div_eq_div_iff ha.ne' hb.ne'] at h
    have h6 : x ^ 2 * ((3 - x) ^ 2 + 4) = (3 - x) ^ 2 * (x ^ 2 + 1) := by
      rw [← ha2, ← hb2, ← mul_pow, ← mul_pow, h]
    have h7 : (x - 1) * (x + 3) = 0 := by linear_combination h6 / 3
    rcases mul_eq_zero.1 h7 with h8 | h8
    · linarith
    · exfalso
      have h9 : x = -3 := by linarith
      rw [h9] at h ha hb
      nlinarith
  · subst h
    rw [e1, e2]
    field_simp
    norm_num
  · have h6 : (x + 1) / √2 = √(x ^ 2 + 1) := by linarith
    have h7 : ((x + 1) / √2) ^ 2 = x ^ 2 + 1 := by rw [h6, ha2]
    rw [div_pow, hsq] at h7
    have h8 : (x - 1) ^ 2 = 0 := by linear_combination -2 * h7
    linarith [(pow_eq_zero_iff two_ne_zero).1 h8]
  · subst h
    rw [e1, e2]; ring

/-- **Exercise: a negative multiplier.** Two levels `0` and `1` with the mean
`4/5`: the two conditions leave the weights `1/5, 4/5` only, and they are
Gibbs's weights for `β = -ln 4` and for no other `β`. The mean of two levels
is `1/(e^β + 1)`; it is above one half exactly when `β < 0`. -/
theorem ex_two_levels :
    (∀ p : Fin 2 → ℝ, (∑ i, p i = 1 ∧ ∑ i, p i * ![0, 1] i = 4 / 5) ↔
      p = ![1 / 5, 4 / 5]) ∧
    (∀ β, meanEnergy ![0, 1] β = 1 / (Real.exp β + 1)) ∧
    (∀ β, 1 / 2 < meanEnergy ![0, 1] β ↔ β < 0) ∧
    gibbs ![0, 1] (-Real.log 4) = ![1 / 5, 4 / 5] ∧
    ∀ β, meanEnergy ![0, 1] β = 4 / 5 ↔ β = -Real.log 4 := by
  have hZ : ∀ β, partition ![0, 1] β = 1 + Real.exp (-β) := by
    intro β
    simp [partition, Fin.sum_univ_two]
  have hU : ∀ β, meanEnergy ![0, 1] β = 1 / (Real.exp β + 1) := by
    intro β
    have h1 : 0 < Real.exp β := Real.exp_pos β
    have h2 : meanEnergy ![0, 1] β =
        Real.exp (-β) / (1 + Real.exp (-β)) := by
      simp [meanEnergy, gibbs, hZ, Fin.sum_univ_two]
    rw [h2, Real.exp_neg]
    field_simp
  refine ⟨fun p => ?_, hU, fun β => ?_, ?_, fun β => ?_⟩
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨h1, h2⟩
      ext i
      fin_cases i
      · change p 0 = 1 / 5; linarith
      · change p 1 = 4 / 5; linarith
    · rintro rfl
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
  · rw [hU, ← Real.exp_lt_one_iff]
    have h1 : 0 < Real.exp β := Real.exp_pos β
    rw [lt_div_iff₀ (by positivity)]
    constructor <;> intro h <;> linarith
  · have h4 : Real.exp (-(-Real.log 4)) = 4 := by
      rw [neg_neg, Real.exp_log (by norm_num)]
    ext i
    fin_cases i
    · change Real.exp (-(-Real.log 4 * 0)) / _ = 1 / 5
      rw [hZ, h4]; norm_num
    · change Real.exp (-(-Real.log 4 * 1)) / _ = 4 / 5
      rw [hZ, mul_one, h4]; norm_num
  · have h1 : 0 < Real.exp β := Real.exp_pos β
    have h4 : β = -Real.log 4 ↔ Real.exp β = 4⁻¹ := by
      rw [← Real.exp_injective.eq_iff (a := β), Real.exp_neg,
        Real.exp_log (by norm_num)]
    rw [hU, div_eq_div_iff (by positivity) (by norm_num), h4]
    constructor <;> intro h
    · linarith
    · rw [h]; norm_num

/-- **Exercise: the boosts.** For the matrices that keep the form `x² - t²`,
`AᵀηA = η` with `η = diag(1, -1)`, the velocities at the identity are the
matrices `(0, b; b, 0)`: one number. The curve `(ch t, sh t; sh t, ch t)`
stays among these matrices and starts with the velocity `(0, 1; 1, 0)`. -/
theorem ex_boosts :
    let e : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    velocities {A : Matrix (Fin 2) (Fin 2) ℝ | Aᵀ * e * A = e} 1 =
      {H | ∃ b : ℝ, H = !![0, b; b, 0]} ∧
    (∀ t : ℝ, !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t]ᵀ * e *
      !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t] = e) ∧
    HasDerivAt (fun t : ℝ => !![Real.cosh t, Real.sinh t;
      Real.sinh t, Real.cosh t]) !![0, 1; 1, 0] 0 := by
  intro e
  have hiff : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, Aᵀ * e * A = e ↔
      A 0 0 ^ 2 - A 1 0 ^ 2 = 1 ∧ A 0 0 * A 0 1 - A 1 0 * A 1 1 = 0 ∧
        A 0 1 ^ 2 - A 1 1 ^ 2 = -1 := by
    intro A
    rw [← Matrix.ext_iff]
    simp only [Fin.forall_fin_two, e, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨⟨h1, h2⟩, -, h3⟩
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hcurve : ∀ t : ℝ,
      !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t]ᵀ * e *
        !![Real.cosh t, Real.sinh t; Real.sinh t, Real.cosh t] = e := by
    intro t
    have h := Real.cosh_sq_sub_sinh_sq t
    rw [hiff]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one]
    exact ⟨h, by ring, by linarith⟩
  have hder : ∀ b : ℝ, HasDerivAt (fun t : ℝ =>
      !![Real.cosh (b * t), Real.sinh (b * t);
        Real.sinh (b * t), Real.cosh (b * t)]) !![0, b; b, 0] 0 := by
    intro b
    have hl : HasDerivAt (fun t : ℝ => b * t) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
    have hc : HasDerivAt (fun t : ℝ => Real.cosh (b * t)) 0 0 := by
      simpa using hl.cosh
    have hs : HasDerivAt (fun t : ℝ => Real.sinh (b * t)) b 0 := by
      simpa using hl.sinh
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => ?_
    fin_cases i <;> fin_cases j
    · exact hc
    · exact hs
    · exact hs
    · exact hc
  refine ⟨?_, hcurve, by simpa using hder 1⟩
  ext H
  constructor
  · rintro ⟨γ, h0, hγ, hd⟩
    have hent : ∀ i j, HasDerivAt (fun t => γ t i j) (H i j) 0 := fun i j =>
      hasDerivAt_pi.1 (hasDerivAt_pi.1 hd i) j
    have h00 : γ 0 0 0 = 1 := by rw [h0]; rfl
    have h01 : γ 0 0 1 = 0 := by rw [h0]; rfl
    have h10 : γ 0 1 0 = 0 := by rw [h0]; rfl
    have h11 : γ 0 1 1 = 1 := by rw [h0]; rfl
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t 0 0 ^ 2 - γ t 1 0 ^ 2 = 1 ∧
        γ t 0 0 * γ t 0 1 - γ t 1 0 * γ t 1 1 = 0 ∧
          γ t 0 1 ^ 2 - γ t 1 1 ^ 2 = -1 := by
      filter_upwards [hγ] with t ht using (hiff _).1 ht
    have k1 := (((hent 0 0).pow 2).sub ((hent 1 0).pow 2)).unique
      ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (hev.mono fun t ht => ht.1))
    have k2 := (((hent 0 0).mul (hent 0 1)).sub
      ((hent 1 0).mul (hent 1 1))).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (hev.mono fun t ht => ht.2.1))
    have k3 := (((hent 0 1).pow 2).sub ((hent 1 1).pow 2)).unique
      ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).congr_of_eventuallyEq
        (hev.mono fun t ht => ht.2.2))
    rw [h00, h10] at k1
    rw [h00, h01, h10, h11] at k2
    rw [h01, h11] at k3
    norm_num at k1 k2 k3
    refine ⟨H 0 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact k1
    · rfl
    · change H 1 0 = H 0 1; linarith
    · exact k3
  · rintro ⟨b, rfl⟩
    refine ⟨fun t => !![Real.cosh (b * t), Real.sinh (b * t);
      Real.sinh (b * t), Real.cosh (b * t)], ?_,
      Eventually.of_forall fun t => hcurve (b * t), hder b⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end Exercises

end IntroImplicit
