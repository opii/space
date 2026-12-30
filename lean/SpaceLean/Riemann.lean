import Mathlib
import SpaceLean.Flows

/-!
# Riemann: the curvature of a metric in a chart, in every dimension and signature

Lessons `dg_covariant_riemann`, `ehg_exponential_map_curvatures` (RP `jacobi-models`,
`gauss-equation-sign`), `perelman_poincare` (RP `ricci-einstein`), `tensor_calculus_examples` and
`schwarzschild_kerr_relativity`.

Mathlib has no curvature tensor, no Christoffel symbols and no Ricci tensor of a metric. All
statements below are local, so one chart is enough: a **metric** on an open set `U` of a
finite-dimensional space `E` is a symmetric nondegenerate form `g x` for every `x` of `U`, of any
signature, twice continuously differentiable (`IsMetric`). That nothing depends on the chart is a
theorem of the file (`R_natural`).

* **The connection.** `Γ g` is given by Koszul's formula (`koszul_formula`). It has no torsion and
  keeps the metric (`torsion_free`, `compatible`), and it is the only covariant derivative that does
  both (`levi_civita_unique`, `christoffel_unique`): the fundamental theorem of Riemannian geometry.
* **The curvature** `R g` is the commutator of two covariant derivatives (`commutator`), so it is a
  tensor. Its symmetries: `R_skew`, `R_metric_skew`, the identity of Bianchi (`bianchi`), the pair
  symmetry (`R_pair`); hence the Ricci tensor `Ric g` is symmetric (`Ric_symm`).
* **Scale.** A constant factor changes neither `Γ` nor `R` nor `Ric` (`Γ_smul`, `R_smul`,
  `Ric_smul`), and it divides the scalar and the sectional curvature (`scal_smul`, `sec_smul`). So
  the Ricci flow only rescales an Einstein metric (`einstein_flow`), and the metrics that do not
  move are the Ricci-flat ones (`flow_fixed_iff`).
* **Gauss's equation** for a map that carries one metric into another, in any codimension and
  signature (`gauss_equation`). A change of coordinates has no second fundamental form, so it
  carries the Riemann tensor, the Ricci tensor and the curvatures (`R_natural`, `Ric_natural`,
  `sec_natural`, `scal_natural`).
* **Constant curvature** can be read from the planes (`hasConstCurv_iff`); then `Ric = (n - 1) K g`
  (`HasConstCurv.ric`). The quadric `B(x, x) = c` of a flat space has the constant curvature `1/c`
  (`quadric_curvature`), and its geodesics are known (`quadric_geodesic`, `sphere_geodesic`,
  `shell_geodesic`).
* **Curves.** Parallel transport exists on the whole curve, is unique and keeps the products
  (`parallel_exists`, `parallel_product`). A Jacobi field is determined by its value and its
  derivative at one time and exists for all of them (`jacobi_unique`, `jacobi_exists`); the
  variation of a family of geodesics is one (`jacobi_of_family`). In constant curvature it is `s_K`
  times a parallel field (`jacobi_models`), and a geodesic circle has the length `2π |s_K(r)|`
  (`circle_length`).

The sign is that of the lesson: `R(X, Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`, and `Ric(Y, Z)` is
the trace of `X ↦ R(X, Y)Z`.
-/

open Set Filter Topology

set_option maxSynthPendingDepth 3

namespace Riemann

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Product

variable {E₁ E₂ G : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem hasFDerivAt_apply₁ {L : F → E₁ →L[ℝ] G} {u : F → E₁} {x : F}
    (hL : DifferentiableAt ℝ L x) (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y => L y (u y)) x ∧ ∀ v,
      fderiv ℝ (fun y => L y (u y)) x v = fderiv ℝ L x v (u x) + L x (fderiv ℝ u x v) := by
  have h := hL.hasFDerivAt.clm_apply hu.hasFDerivAt
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [h.fderiv]
  simp [add_comm]

private theorem hasFDerivAt_apply₂ {L : F → E₁ →L[ℝ] E₂ →L[ℝ] G} {u : F → E₁} {w : F → E₂} {x : F}
    (hL : DifferentiableAt ℝ L x) (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun y => L y (u y) (w y)) x ∧ ∀ v,
      fderiv ℝ (fun y => L y (u y) (w y)) x v =
        fderiv ℝ L x v (u x) (w x) + L x (fderiv ℝ u x v) (w x) + L x (u x) (fderiv ℝ w x v) := by
  have h1 := hasFDerivAt_apply₁ hL hu
  have h2 := hasFDerivAt_apply₁ h1.1 hw
  refine ⟨h2.1, fun v => ?_⟩
  rw [h2.2, h1.2]
  simp

end Product

/-- The covariant derivative of the field `Y` in the direction of the field `X`. -/
noncomputable def nabla (Γ : E → E →L[ℝ] E →L[ℝ] E) (X Y : E → E) (x : E) : E :=
  fderiv ℝ Y x (X x) + Γ x (X x) (Y x)

/-- The covariant derivative of a field `V` along a map `f`, at the point `y`, in the
direction `v`. -/
noncomputable def along (Γ : E → E →L[ℝ] E →L[ℝ] E) (f V : F → E) (y v : F) : E :=
  fderiv ℝ V y v + Γ (f y) (fderiv ℝ f y v) (V y)

/-- The curvature. -/
noncomputable def curv (Γ : E → E →L[ℝ] E →L[ℝ] E) (x : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ Γ x - (fderiv ℝ Γ x).flip +
    ((ContinuousLinearMap.compL ℝ E E E).bilinearComp (Γ x) (Γ x) -
      ((ContinuousLinearMap.compL ℝ E E E).bilinearComp (Γ x) (Γ x)).flip)

theorem curv_apply (Γ : E → E →L[ℝ] E →L[ℝ] E) (x X Y Z : E) :
    curv Γ x X Y Z = fderiv ℝ Γ x X Y Z - fderiv ℝ Γ x Y X Z +
      Γ x X (Γ x Y Z) - Γ x Y (Γ x X Z) := by
  simp [curv]
  abel

private theorem along_diff {Γ : E → E →L[ℝ] E →L[ℝ] E} {f V : F → E} {y : F}
    (hΓ : DifferentiableAt ℝ Γ (f y)) (hf : ContDiffAt ℝ 2 f y) (hV : ContDiffAt ℝ 2 V y)
    {Y : F → F} (hY : DifferentiableAt ℝ Y y) :
    DifferentiableAt ℝ (fun z => along Γ f V z (Y z)) y ∧ ∀ v,
      along Γ f (fun z => along Γ f V z (Y z)) y v =
      fderiv ℝ (fderiv ℝ V) y v (Y y) + (fderiv ℝ Γ (f y) (fderiv ℝ f y v)
        (fderiv ℝ f y (Y y)) (V y)
        + Γ (f y) (fderiv ℝ (fderiv ℝ f) y v (Y y)) (V y)
        + Γ (f y) (fderiv ℝ f y (Y y)) (fderiv ℝ V y v))
        + Γ (f y) (fderiv ℝ f y v) (fderiv ℝ V y (Y y) + Γ (f y) (fderiv ℝ f y (Y y)) (V y))
        + along Γ f V y (fderiv ℝ Y y v) := by
  have hf1 := hf.differentiableAt (by norm_num)
  have hV1 := hV.differentiableAt (by norm_num)
  have hf2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hV2 := (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 := hasFDerivAt_apply₁ hV2 hY
  have h2 := hasFDerivAt_apply₁ hf2 hY
  have h3 := hasFDerivAt_apply₂ (hΓ.comp y hf1) h2.1 hV1
  refine ⟨h1.1.add h3.1, fun v => ?_⟩
  have h4 : fderiv ℝ (fun z => along Γ f V z (Y z)) y v = _ :=
    congrArg (fun L => L v) (fderiv_fun_add h1.1 h3.1)
  rw [along, h4, add_apply, h1.2, h3.2, h2.2, fderiv_comp y hΓ hf1]
  simp only [along, Function.comp_apply, ContinuousLinearMap.comp_apply, map_add, add_apply]
  abel

/-- **Two covariant derivatives along a map do not commute.** -/
theorem along_commutator {Γ : E → E →L[ℝ] E →L[ℝ] E} {f V : F → E} {y : F}
    (hΓ : DifferentiableAt ℝ Γ (f y)) (hf : ContDiffAt ℝ 2 f y) (hV : ContDiffAt ℝ 2 V y)
    {X Y : F → F} (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y y) :
    along Γ f (fun z => along Γ f V z (Y z)) y (X y)
      - along Γ f (fun z => along Γ f V z (X z)) y (Y y)
      - along Γ f V y (VectorField.lieBracket ℝ X Y y) =
      curv Γ (f y) (fderiv ℝ f y (X y)) (fderiv ℝ f y (Y y)) (V y) := by
  have s1 := (hf.isSymmSndFDerivAt (by simp)).eq (X y) (Y y)
  have s2 := (hV.isSymmSndFDerivAt (by simp)).eq (X y) (Y y)
  rw [(along_diff hΓ hf hV hY).2, (along_diff hΓ hf hV hX).2, curv_apply, s1, s2,
    VectorField.lieBracket]
  simp only [along, map_add, map_sub, sub_apply]
  abel

/-- **The curvature is the commutator of covariant derivatives.** -/
theorem commutator {Γ : E → E →L[ℝ] E →L[ℝ] E} {x : E} (hΓ : DifferentiableAt ℝ Γ x)
    {X Y Z : E → E} (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x)
    (hZ : ContDiffAt ℝ 2 Z x) :
    nabla Γ X (nabla Γ Y Z) x - nabla Γ Y (nabla Γ X Z) x
      - nabla Γ (VectorField.lieBracket ℝ X Y) Z x = curv Γ x (X x) (Y x) (Z x) := by
  have h : ∀ V W : E → E, nabla Γ W V = fun z => along Γ (fun y => y) V z (W z) := fun V W => by
    funext z
    simp [nabla, along]
  have := along_commutator (f := fun y : E => y) hΓ contDiffAt_id hZ hX hY
  simp only [fderiv_fun_id, ContinuousLinearMap.id_apply] at this
  simp only [← this, h]


/-! ## A metric and its connection -/

/-- **A metric in a chart.** -/
structure IsMetric (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : Prop where
  isOpen : IsOpen U
  symm : ∀ x ∈ U, ∀ X Y, g x X Y = g x Y X
  nondeg : ∀ x ∈ U, ∀ X, (∀ Y, g x X Y = 0) → X = 0
  smooth : ContDiffOn ℝ 2 g U

/-- The Christoffel symbols of the first kind. -/
noncomputable def koszul (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (fderiv ℝ g x + (fderiv ℝ g x).flip -
    ((ContinuousLinearMap.flipₗᵢ ℝ E E ℝ : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)).comp
      (fderiv ℝ g x).flip)

theorem koszul_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x X Y Z : E) :
    koszul g x X Y Z =
      (fderiv ℝ g x X Y Z + fderiv ℝ g x Y X Z - fderiv ℝ g x Z X Y) / 2 := by
  simp [koszul]
  ring

/-- Raising an index. -/
noncomputable def raise (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : (E →L[ℝ] ℝ) →L[ℝ] E :=
  ContinuousLinearMap.inverse (g x)

/-- **The Levi-Civita connection.** -/
noncomputable def Γ (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (raise g x)).comp (koszul g x)

theorem Γ_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x X Y : E) :
    Γ g x X Y = raise g x (koszul g x X Y) := by
  simp [Γ]

/-- **The Riemann tensor of a metric.** -/
noncomputable def R (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  curv (Γ g) x

section Metric

variable [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {x : E}

namespace IsMetric

theorem isInvertible (hg : IsMetric g U) (hx : x ∈ U) : (g x).IsInvertible := by
  have hinj : Function.Injective (g x : E →ₗ[ℝ] E →L[ℝ] ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hX
    exact hg.nondeg x hx X fun Y => by
      have := congrArg (fun L : E →L[ℝ] ℝ => L Y) hX
      simpa using this
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq
      (g x : E →ₗ[ℝ] E →L[ℝ] ℝ) hinj hdim).toContinuousLinearEquiv,
    by ext; rfl⟩

theorem apply_raise (hg : IsMetric g U) (hx : x ∈ U) (φ : E →L[ℝ] ℝ) : g x (raise g x φ) = φ :=
  (hg.isInvertible hx).self_apply_inverse φ

theorem raise_apply (hg : IsMetric g U) (hx : x ∈ U) (X : E) : raise g x (g x X) = X :=
  (hg.isInvertible hx).inverse_apply_self X

omit [FiniteDimensional ℝ E] in
/-- Two vectors with the same products are equal. -/
theorem ext (hg : IsMetric g U) (hx : x ∈ U) {X Y : E} (h : ∀ Z, g x X Z = g x Y Z) : X = Y := by
  refine sub_eq_zero.1 (hg.nondeg x hx _ fun Z => ?_)
  simp [h Z]

omit [FiniteDimensional ℝ E] in
theorem contDiffAt (hg : IsMetric g U) (hx : x ∈ U) : ContDiffAt ℝ 2 g x :=
  hg.smooth.contDiffAt (hg.isOpen.mem_nhds hx)

omit [FiniteDimensional ℝ E] in
theorem differentiableAt (hg : IsMetric g U) (hx : x ∈ U) : DifferentiableAt ℝ g x :=
  (hg.contDiffAt hx).differentiableAt (by norm_num)

theorem contDiffAt_raise (hg : IsMetric g U) (hx : x ∈ U) : ContDiffAt ℝ 2 (raise g) x :=
  (hg.isInvertible hx).contDiffAt_map_inverse.comp x (hg.contDiffAt hx)

omit [FiniteDimensional ℝ E] in
theorem contDiffAt_koszul (hg : IsMetric g U) (hx : x ∈ U) : ContDiffAt ℝ 1 (koszul g) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ g) x := (hg.contDiffAt hx).fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun y => (fderiv ℝ g y).flip) x :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] ℝ)).contDiff.contDiffAt.comp x h1
  exact ((h1.add h2).sub (contDiffAt_const.clm_comp h2)).const_smul (1 / 2 : ℝ)

theorem contDiffAt_Γ (hg : IsMetric g U) (hx : x ∈ U) : ContDiffAt ℝ 1 (Γ g) x := by
  have h1 : ContDiffAt ℝ 1 (fun y => ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E (raise g y)) x :=
    (ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) E).contDiff.contDiffAt.comp x
      ((hg.contDiffAt_raise hx).of_le (by norm_num))
  exact h1.clm_comp (hg.contDiffAt_koszul hx)

theorem differentiableAt_Γ (hg : IsMetric g U) (hx : x ∈ U) : DifferentiableAt ℝ (Γ g) x :=
  (hg.contDiffAt_Γ hx).differentiableAt (by norm_num)

end IsMetric

/-- **Koszul's formula.** -/
theorem koszul_formula (hg : IsMetric g U) (hx : x ∈ U) (X Y Z : E) :
    2 * g x (Γ g x X Y) Z =
      fderiv ℝ g x X Y Z + fderiv ℝ g x Y X Z - fderiv ℝ g x Z X Y := by
  rw [Γ_apply, hg.apply_raise hx, koszul_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- The derivative of a metric is symmetric, as the metric. -/
theorem fderiv_symm (hg : IsMetric g U) (hx : x ∈ U) (X Y Z : E) :
    fderiv ℝ g x X Y Z = fderiv ℝ g x X Z Y := by
  have h : ∀ Y Z : E, fderiv ℝ (fun y => g y Y Z) x X = fderiv ℝ g x X Y Z := fun Y Z => by
    have := (hasFDerivAt_apply₂ (hg.differentiableAt hx) (differentiableAt_const Y)
      (differentiableAt_const Z)).2 X
    simpa using this
  rw [← h, ← h]
  have : (fun y => g y Y Z) =ᶠ[𝓝 x] fun y => g y Z Y := by
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy using hg.symm y hy Y Z
  rw [this.fderiv_eq]

/-- The connection has no torsion. -/
theorem Γ_symm (hg : IsMetric g U) (hx : x ∈ U) (X Y : E) : Γ g x X Y = Γ g x Y X := by
  refine hg.ext hx fun Z => ?_
  have h1 := koszul_formula hg hx X Y Z
  have h2 := koszul_formula hg hx Y X Z
  have h3 := fderiv_symm hg hx Z X Y
  linarith

/-- The derivative of the metric. -/
theorem fderiv_metric (hg : IsMetric g U) (hx : x ∈ U) (X Y Z : E) :
    fderiv ℝ g x X Y Z = g x (Γ g x X Y) Z + g x Y (Γ g x X Z) := by
  have h1 := koszul_formula hg hx X Y Z
  have h2 := koszul_formula hg hx X Z Y
  rw [hg.symm x hx Y]
  linarith [fderiv_symm hg hx X Y Z, fderiv_symm hg hx Y X Z, fderiv_symm hg hx Z X Y]


/-- **Products are differentiated like products**, along a map. -/
theorem compatible_along (hg : IsMetric g U) {f V W : F → E} {y : F} (hy : f y ∈ U)
    (hf : DifferentiableAt ℝ f y) (hV : DifferentiableAt ℝ V y) (hW : DifferentiableAt ℝ W y)
    (v : F) :
    fderiv ℝ (fun z => g (f z) (V z) (W z)) y v =
      g (f y) (along (Γ g) f V y v) (W y) + g (f y) (V y) (along (Γ g) f W y v) := by
  have h := (hasFDerivAt_apply₂ ((hg.differentiableAt hy).comp y hf) hV hW).2 v
  have h2 : fderiv ℝ (fun z => g (f z) (V z) (W z)) y v = _ := h
  rw [h2, fderiv_comp y (hg.differentiableAt hy) hf]
  simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, along, map_add, add_apply,
    fderiv_metric hg hy]
  ring

/-- **No torsion.** -/
theorem torsion_free (hg : IsMetric g U) (hx : x ∈ U) (X Y : E → E) :
    nabla (Γ g) X Y x - nabla (Γ g) Y X x = VectorField.lieBracket ℝ X Y x := by
  rw [nabla, nabla, Γ_symm hg hx (X x), VectorField.lieBracket]
  abel

/-- **The connection keeps the metric.** -/
theorem compatible (hg : IsMetric g U) (hx : x ∈ U) (X : E → E) {Y Z : E → E}
    (hY : DifferentiableAt ℝ Y x) (hZ : DifferentiableAt ℝ Z x) :
    fderiv ℝ (fun y => g y (Y y) (Z y)) x (X x) =
      g x (nabla (Γ g) X Y x) (Z x) + g x (Y x) (nabla (Γ g) X Z x) := by
  simpa [along, nabla] using
    compatible_along (f := fun y : E => y) hg hx differentiableAt_id hY hZ (X x)

/-- **The fundamental theorem.** -/
theorem levi_civita_unique (hg : IsMetric g U) (hx : x ∈ U) {D : (E → E) → (E → E) → E → E}
    (htor : ∀ X Y : E → E, DifferentiableAt ℝ X x → DifferentiableAt ℝ Y x →
      D X Y x - D Y X x = VectorField.lieBracket ℝ X Y x)
    (hmet : ∀ X Y Z : E → E, DifferentiableAt ℝ X x → DifferentiableAt ℝ Y x →
      DifferentiableAt ℝ Z x → fderiv ℝ (fun y => g y (Y y) (Z y)) x (X x) =
        g x (D X Y x) (Z x) + g x (Y x) (D X Z x))
    {X Y : E → E} (hX : DifferentiableAt ℝ X x) (hY : DifferentiableAt ℝ Y x) :
    D X Y x = nabla (Γ g) X Y x := by
  refine hg.ext hx fun Z₀ => ?_
  have hZ : DifferentiableAt ℝ (fun _ : E => Z₀) x := differentiableAt_const Z₀
  -- the defect `a(X, Y; Z)`
  have t : ∀ V W T : E → E, DifferentiableAt ℝ V x → DifferentiableAt ℝ W x →
      g x (D V W x) (T x) - g x (nabla (Γ g) V W x) (T x) =
        g x (D W V x) (T x) - g x (nabla (Γ g) W V x) (T x) := fun V W T hV hW => by
    have h1 := congrArg (fun A => g x A (T x))
      ((htor V W hV hW).trans (torsion_free hg hx V W).symm)
    simp only [map_sub, sub_apply] at h1
    linarith
  have m : ∀ V W T : E → E, DifferentiableAt ℝ V x → DifferentiableAt ℝ W x →
      DifferentiableAt ℝ T x → g x (D V W x) (T x) - g x (nabla (Γ g) V W x) (T x) =
        -(g x (D V T x) (W x) - g x (nabla (Γ g) V T x) (W x)) := fun V W T hV hW hT => by
    have h1 := (hmet V W T hV hW hT).symm.trans (compatible hg hx V hW hT)
    rw [hg.symm x hx (W x), hg.symm x hx (W x)] at h1
    linarith
  have e1 := m X Y (fun _ => Z₀) hX hY hZ
  have e2 := t X (fun _ => Z₀) Y hX hZ
  have e3 := m (fun _ => Z₀) X Y hZ hX hY
  have e4 := t (fun _ => Z₀) Y X hZ hY
  have e5 := m Y (fun _ => Z₀) X hY hZ hX
  have e6 := t Y X (fun _ => Z₀) hY hX
  linarith

/-- the same for the Christoffel symbols. -/
theorem christoffel_unique (hg : IsMetric g U) (hx : x ∈ U) {G : E →L[ℝ] E →L[ℝ] E}
    (hs : ∀ X Y, G X Y = G Y X)
    (hm : ∀ X Y Z, fderiv ℝ g x X Y Z = g x (G X Y) Z + g x Y (G X Z)) : G = Γ g x := by
  ext X Y
  refine hg.ext hx fun Z => ?_
  have h1 := hm X Y Z
  have h2 := hm Y X Z
  have h3 := hm Z X Y
  rw [hg.symm x hx Y] at h1
  rw [hg.symm x hx X, hs Y X] at h2
  rw [hg.symm x hx X, hs Z X, hs Z Y] at h3
  linarith [koszul_formula hg hx X Y Z]

/-! ## The symmetries of the curvature -/

omit [FiniteDimensional ℝ E] in
theorem R_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x X Y Z : E) :
    R g x X Y Z = fderiv ℝ (Γ g) x X Y Z - fderiv ℝ (Γ g) x Y X Z +
      Γ g x X (Γ g x Y Z) - Γ g x Y (Γ g x X Z) := curv_apply _ x X Y Z

omit [FiniteDimensional ℝ E] in
theorem R_skew (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x X Y Z : E) : R g x X Y Z = -R g x Y X Z := by
  rw [R_apply, R_apply]
  abel

private theorem fderiv_Γ_symm (hg : IsMetric g U) (hx : x ∈ U) (V X Y : E) :
    fderiv ℝ (Γ g) x V X Y = fderiv ℝ (Γ g) x V Y X := by
  have h : ∀ X Y : E, fderiv ℝ (fun y => Γ g y X Y) x V = fderiv ℝ (Γ g) x V X Y := fun X Y => by
    have := (hasFDerivAt_apply₂ (hg.differentiableAt_Γ hx) (differentiableAt_const X)
      (differentiableAt_const Y)).2 V
    simpa using this
  rw [← h, ← h]
  have : (fun y => Γ g y X Y) =ᶠ[𝓝 x] fun y => Γ g y Y X := by
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy using Γ_symm hg hy X Y
  rw [this.fderiv_eq]

/-- **Bianchi's first identity.** -/
theorem bianchi (hg : IsMetric g U) (hx : x ∈ U) (X Y Z : E) :
    R g x X Y Z + R g x Y Z X + R g x Z X Y = 0 := by
  simp only [R_apply]
  rw [fderiv_Γ_symm hg hx X Z Y, fderiv_Γ_symm hg hx Y X Z, fderiv_Γ_symm hg hx Z Y X,
    Γ_symm hg hx Z Y, Γ_symm hg hx X Z, Γ_symm hg hx Y X]
  abel

private theorem second (hg : IsMetric g U) (hx : x ∈ U) (V X Y Z : E) :
    fderiv ℝ (fderiv ℝ g) x V X Y Z =
      g x (fderiv ℝ (Γ g) x V X Y + Γ g x V (Γ g x X Y)) Z + g x (Γ g x X Y) (Γ g x V Z) +
      (g x (Γ g x V Y) (Γ g x X Z) + g x Y (fderiv ℝ (Γ g) x V X Z + Γ g x V (Γ g x X Z))) := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.contDiffAt hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun y => fderiv ℝ g y X Y Z) x V = fderiv ℝ (fderiv ℝ g) x V X Y Z := by
    have e1 := hasFDerivAt_apply₁ hd2 (differentiableAt_const X)
    have e2 := (hasFDerivAt_apply₂ e1.1 (differentiableAt_const Y) (differentiableAt_const Z)).2 V
    rw [e1.2] at e2
    simpa using e2
  have hG : ∀ X Y : E, DifferentiableAt ℝ (fun y => Γ g y X Y) x ∧ nabla (Γ g) (fun _ => V)
      (fun y => Γ g y X Y) x = fderiv ℝ (Γ g) x V X Y + Γ g x V (Γ g x X Y) := fun X Y => by
    have e := hasFDerivAt_apply₂ (hg.differentiableAt_Γ hx) (differentiableAt_const X)
      (differentiableAt_const Y)
    refine ⟨e.1, ?_⟩
    rw [nabla, e.2]
    simp
  have h2 : (fun y => fderiv ℝ g y X Y Z) =ᶠ[𝓝 x]
      fun y => g y (Γ g y X Y) Z + g y Y (Γ g y X Z) := by
    filter_upwards [hg.isOpen.mem_nhds hx] with y hy using fderiv_metric hg hy X Y Z
  have d1 := (hasFDerivAt_apply₂ (hg.differentiableAt hx) (hG X Y).1 (differentiableAt_const Z)).1
  have d2 := (hasFDerivAt_apply₂ (hg.differentiableAt hx) (differentiableAt_const Y) (hG X Z).1).1
  have h3 := compatible hg hx (fun _ => V) (hG X Y).1 (differentiableAt_const Z)
  have h4 := compatible hg hx (fun _ => V) (differentiableAt_const Y) (hG X Z).1
  rw [(hG X Y).2] at h3
  rw [(hG X Z).2] at h4
  rw [← h1, h2.fderiv_eq, fderiv_fun_add d1 d2, add_apply, h3, h4]
  simp [nabla]

/-- The curvature is skew for the metric. -/
theorem R_metric_skew (hg : IsMetric g U) (hx : x ∈ U) (X Y Z W : E) :
    g x (R g x X Y Z) W = -g x (R g x X Y W) Z := by
  have h := second hg hx X Y Z W
  rw [((hg.contDiffAt hx).isSymmSndFDerivAt (by simp)).eq X Y, second hg hx Y X Z W] at h
  rw [hg.symm x hx (R g x X Y W)]
  simp only [R_apply, map_add, map_sub, add_apply, sub_apply] at h ⊢
  linarith

/-- The pair symmetry. -/
theorem R_pair (hg : IsMetric g U) (hx : x ∈ U) (X Y Z W : E) :
    g x (R g x X Y Z) W = g x (R g x Z W X) Y := by
  have b : ∀ A B C D : E, g x (R g x A B C) D + g x (R g x B C A) D + g x (R g x C A B) D = 0 :=
    fun A B C D => by
      have := congrArg (fun V => g x V D) (bianchi hg hx A B C)
      simpa using this
  have s : ∀ A B C D : E, g x (R g x A B C) D = -g x (R g x B A C) D := fun A B C D => by
    rw [R_skew g x A B C]
    simp
  have k := fun A B C D : E => R_metric_skew hg hx A B C D
  linarith [b X Y Z W, b Y Z W X, b Z W X Y, b W X Y Z, k X Y Z W, k Y Z W X, k Z W X Y,
    k W X Y Z, k Z X Y W, k W Y Z X, k X Z W Y, k Y W X Z, s Z X Y W, s W Y Z X, s X Z W Y,
    s Y W X Z, s X Y Z W, s Y Z W X, s Z W X Y, s W X Y Z]


/-! ## Ricci -/

/-- The trace of a linear map of `E` into itself, as a continuous function of the map. -/
noncomputable def traceL : (E →L[ℝ] E) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ))

theorem traceL_apply (A : E →L[ℝ] E) : traceL A = LinearMap.trace ℝ E (A : E →ₗ[ℝ] E) := rfl

/-- Trace in a basis. -/
theorem traceL_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (A : E →L[ℝ] E) :
    traceL A = ∑ i, b.repr (A (b i)) i := by
  rw [traceL_apply, LinearMap.trace_eq_matrix_trace ℝ b]
  simp [Matrix.trace, LinearMap.toMatrix_apply]

/-- **The Ricci tensor.** -/
noncomputable def Ric (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) ℝ traceL).comp
    ((ContinuousLinearMap.flipₗᵢ ℝ E E E : (E →L[ℝ] E →L[ℝ] E) →L[ℝ] E →L[ℝ] E →L[ℝ] E).comp
      (R g x).flip)

theorem Ric_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x Y Z : E) :
    Ric g x Y Z = traceL (((R g x).flip Y).flip Z) := by
  simp [Ric]

/-- In a basis. -/
theorem Ric_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x Y Z : E) :
    Ric g x Y Z = ∑ i, b.repr (R g x (b i) Y Z) i := by
  rw [Ric_apply, traceL_basis b]
  simp

/-- The scalar curvature -/
noncomputable def scal (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : ℝ :=
  traceL ((raise g x).comp (Ric g x))

/-- **The sectional curvature** -/
noncomputable def sec (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x X Y : E) : ℝ :=
  g x (R g x X Y Y) X / (g x X X * g x Y Y - g x X Y ^ 2)

/-- A map that is skew for a nondegenerate form has the trace zero. -/
theorem trace_skew (hg : IsMetric g U) (hx : x ∈ U) {A : E →L[ℝ] E}
    (h : ∀ X Y, g x (A X) Y = -g x (A Y) X) : traceL A = 0 := by
  obtain ⟨e₀, he₀⟩ := hg.isInvertible hx
  let e : E ≃ₗ[ℝ] Module.Dual ℝ E :=
    e₀.toLinearEquiv.trans (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).symm
  have he : ∀ X Y : E, e X Y = g x X Y := fun X Y => by
    rw [← he₀]
    rfl
  have h1 : e.conj (A : E →ₗ[ℝ] E) = -Module.Dual.transpose (R := ℝ) (A : E →ₗ[ℝ] E) := by
    ext φ Y
    obtain ⟨X, rfl⟩ := e.surjective φ
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply, LinearMap.neg_apply, Module.Dual.transpose_apply,
      ContinuousLinearMap.coe_coe, he]
    rw [h, hg.symm x hx]
  have h2 := LinearMap.trace_conj' (A : E →ₗ[ℝ] E) e
  rw [h1, map_neg, LinearMap.trace_transpose'] at h2
  rw [traceL_apply]
  linarith

/-- **The Ricci tensor is symmetric.** -/
theorem Ric_symm (hg : IsMetric g U) (hx : x ∈ U) (Y Z : E) : Ric g x Y Z = Ric g x Z Y := by
  have h : ((R g x).flip Y).flip Z - ((R g x).flip Z).flip Y = -R g x Y Z := by
    ext X
    have := bianchi hg hx X Y Z
    simp only [sub_apply, ContinuousLinearMap.flip_apply, neg_apply]
    rw [R_skew g x X Z Y, sub_neg_eq_add, eq_neg_iff_add_eq_zero, ← this]
    abel
  have h2 := congrArg traceL h
  rw [map_sub, map_neg, ← Ric_apply, ← Ric_apply,
    trace_skew hg hx fun X W => R_metric_skew hg hx Y Z X W] at h2
  linarith

/-! ## Scale -/

omit [FiniteDimensional ℝ E] in
/-- A constant multiple of a metric is a metric. -/
theorem IsMetric.smul (hg : IsMetric g U) {c : ℝ} (hc : c ≠ 0) : IsMetric (c • g) U where
  isOpen := hg.isOpen
  symm x hx X Y := by simp [hg.symm x hx X Y]
  nondeg x hx X h := hg.nondeg x hx X fun Y => by simpa [hc] using h Y
  smooth := contDiffOn_const.smul hg.smooth

omit [FiniteDimensional ℝ E] in
private theorem inverse_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {c : ℝ}
    (hc : c ≠ 0) (L : E →L[ℝ] G) :
    ContinuousLinearMap.inverse (c • L) = c⁻¹ • ContinuousLinearMap.inverse L := by
  by_cases h : L.IsInvertible
  · refine ContinuousLinearMap.inverse_eq ?_ ?_
    · ext y
      simp [smul_smul, hc, h.self_apply_inverse]
    · ext y
      simp [smul_smul, hc, h.inverse_apply_self]
  · have h' : ¬(c • L).IsInvertible := fun ⟨e, he⟩ => h (by
      refine ContinuousLinearMap.IsInvertible.of_inverse
        (g := c • (e.symm : G →L[ℝ] E)) ?_ ?_
      · ext y
        have := congrArg (fun M : E →L[ℝ] G => M (e.symm y)) he
        simpa using this.symm
      · ext y
        have := congrArg (fun M : E →L[ℝ] G => e.symm (M y)) he
        simpa using this.symm)
    rw [ContinuousLinearMap.inverse_of_not_isInvertible h,
      ContinuousLinearMap.inverse_of_not_isInvertible h', smul_zero]

omit [FiniteDimensional ℝ E] in
/-- **A constant factor of the metric does not change its connection.** -/
theorem Γ_smul (g : E → E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) : Γ (c • g) = Γ g := by
  ext x X Y
  have h1 : koszul (c • g) x X Y = c • koszul g x X Y := by
    ext Z
    simp only [koszul_apply, fderiv_const_smul_field, Pi.smul_apply, smul_apply, smul_eq_mul]
    ring
  rw [Γ_apply, Γ_apply, h1, raise, Pi.smul_apply, inverse_smul hc]
  simp [smul_smul, hc, raise]

omit [FiniteDimensional ℝ E] in
/-- nor its Riemann tensor -/
theorem R_smul (g : E → E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) : R (c • g) = R g := by
  funext x
  rw [R, R, Γ_smul g hc]

/-- nor its Ricci tensor -/
theorem Ric_smul (g : E → E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) : Ric (c • g) = Ric g := by
  funext x
  rw [Ric, Ric, R_smul g hc]

theorem scal_smul (g : E → E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) (x : E) :
    scal (c • g) x = c⁻¹ * scal g x := by
  have : (raise (c • g) x).comp (Ric (c • g) x) = c⁻¹ • (raise g x).comp (Ric g x) := by
    rw [Ric_smul g hc, raise, Pi.smul_apply, inverse_smul hc]
    rfl
  rw [scal, this, map_smul]
  rfl

omit [FiniteDimensional ℝ E] in
theorem sec_smul (g : E → E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : c ≠ 0) (x X Y : E) :
    sec (c • g) x X Y = c⁻¹ * sec g x X Y := by
  rw [sec, sec, R_smul g hc]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]
  have : c * g x X X * (c * g x Y Y) - (c * g x X Y) ^ 2 =
    c * (c * (g x X X * g x Y Y - g x X Y ^ 2)) := by ring
  rw [this, mul_div_mul_left _ _ hc, inv_mul_eq_div, div_div, mul_comm c]

/-- **The Ricci flow** -/
structure IsRicciFlow (g : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (I : Set ℝ) : Prop where
  metric : ∀ t ∈ I, IsMetric (g t) U
  flow : ∀ t ∈ I, ∀ x ∈ U, HasDerivAt (fun s => g s x) (-(2 : ℝ) • Ric (g t) x) t

/-- **The flow only rescales an Einstein metric.** -/
theorem einstein_flow (hg : IsMetric g U) {lam : ℝ} (h : ∀ x ∈ U, Ric g x = lam • g x) :
    IsRicciFlow (fun t => (1 - 2 * lam * t) • g) U {t | 1 - 2 * lam * t ≠ 0} where
  metric t ht := hg.smul ht
  flow t ht x hx := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - 2 * lam * s) (-2 * lam) t :=
      (((hasDerivAt_id t).const_mul (2 * lam)).const_sub 1).congr_deriv (by ring)
    rw [Ric_smul g ht, h x hx, smul_smul]
    exact h1.smul_const (g x)

/-- **The metrics that do not move are the Ricci-flat ones.** -/
theorem flow_fixed_iff (hg : IsMetric g U) :
    IsRicciFlow (fun _ => g) U univ ↔ ∀ x ∈ U, Ric g x = 0 := by
  constructor
  · intro h x hx
    have := (h.flow 0 (mem_univ _) x hx).unique (hasDerivAt_const 0 (g x))
    simpa using this
  · intro h
    refine ⟨fun _ _ => hg, fun t _ x hx => ?_⟩
    rw [h x hx, smul_zero]
    exact hasDerivAt_const t (g x)

omit [FiniteDimensional ℝ E] in
/-- the family stands still only for `λ = 0`. -/
theorem einstein_still_iff [Nontrivial E] (hg : IsMetric g U) (hU : U.Nonempty) (lam : ℝ) :
    (∀ t : ℝ, ∀ x ∈ U, (1 - 2 * lam * t) • g x = g x) ↔ lam = 0 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hU
    obtain ⟨X, hX⟩ := exists_ne (0 : E)
    obtain ⟨Y, hY⟩ : ∃ Y, g x X Y ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hX (hg.nondeg x hx X hne)
    have h1 := congrArg (fun B : E →L[ℝ] E →L[ℝ] ℝ => B X Y) (h 1 x hx)
    simp only [smul_apply, smul_eq_mul] at h1
    have h2 : lam * g x X Y = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right hY
  · rintro rfl t x _
    simp

end Metric


/-! ## Gauss's equation -/

/-- `f` carries the metric `g'` of `U'` into the metric `g` of `U`. -/
structure IsIsometric (g' : F → F →L[ℝ] F →L[ℝ] ℝ) (U' : Set F) (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (U : Set E) (f : F → E) : Prop where
  smooth : ContDiffOn ℝ 3 f U'
  maps : MapsTo f U' U
  metric : ∀ y ∈ U', ∀ X Y, g' y X Y = g (f y) (fderiv ℝ f y X) (fderiv ℝ f y Y)

/-- **The second fundamental form** -/
noncomputable def II (g' : F → F →L[ℝ] F →L[ℝ] ℝ) (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : F → E)
    (y X Y : F) : E :=
  fderiv ℝ (fderiv ℝ f) y X Y + Γ g (f y) (fderiv ℝ f y X) (fderiv ℝ f y Y) -
    fderiv ℝ f y (Γ g' y X Y)

section Gauss

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
  {g' : F → F →L[ℝ] F →L[ℝ] ℝ} {U' : Set F} {f : F → E} {y : F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Gauss's formula. -/
theorem gauss_formula (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f) (hy : y ∈ U')
    {Y : F → F} (hY : DifferentiableAt ℝ Y y) (v : F) :
    along (Γ g) f (fun z => fderiv ℝ f z (Y z)) y v =
      fderiv ℝ f y (nabla (Γ g') (fun _ => v) Y y) + II g' g f y v (Y y) := by
  have hfc := hf.smooth.contDiffAt (hg'.isOpen.mem_nhds hy)
  have hf2 := (hfc.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  rw [along, (hasFDerivAt_apply₁ hf2 hY).2, II, nabla, map_add]
  abel

theorem II_symm (hg : IsMetric g U) (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (hy : y ∈ U') (X Y : F) : II g' g f y X Y = II g' g f y Y X := by
  have hfc := hf.smooth.contDiffAt (hg'.isOpen.mem_nhds hy)
  rw [II, II, ((hfc.of_le (by norm_num)).isSymmSndFDerivAt (n := 2) (by simp)).eq X Y,
    Γ_symm hg (hf.maps hy), Γ_symm hg' hy]

/-- **The second fundamental form is normal to the image.** -/
theorem II_normal (hg : IsMetric g U) (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (hy : y ∈ U') (X Y Z : F) : g (f y) (II g' g f y X Y) (fderiv ℝ f y Z) = 0 := by
  have hfc := hf.smooth.contDiffAt (hg'.isOpen.mem_nhds hy)
  have hf2 := (hfc.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hfd := hfc.differentiableAt (by norm_num)
  have a : ∀ X Y Z : F, g (f y) (II g' g f y X Y) (fderiv ℝ f y Z) +
      g (f y) (II g' g f y X Z) (fderiv ℝ f y Y) = 0 := fun X Y Z => by
    have hd : ∀ Y : F, DifferentiableAt ℝ (fun z => fderiv ℝ f z Y) y := fun Y =>
      (hasFDerivAt_apply₁ hf2 (differentiableAt_const Y)).1
    have h1 := compatible_along hg (hf.maps hy) hfd (hd Y) (hd Z) X
    have h2 : (fun z => g (f z) (fderiv ℝ f z Y) (fderiv ℝ f z Z)) =ᶠ[𝓝 y]
        fun z => g' z Y Z := by
      filter_upwards [hg'.isOpen.mem_nhds hy] with z hz using (hf.metric z hz Y Z).symm
    have h3 := compatible hg' hy (fun _ => X) (differentiableAt_const Y) (differentiableAt_const Z)
    rw [h2.fderiv_eq, h3, gauss_formula hg' hf hy (differentiableAt_const Y),
      gauss_formula hg' hf hy (differentiableAt_const Z), hf.metric y hy, hf.metric y hy] at h1
    simp only [map_add, add_apply] at h1
    rw [hg.symm _ (hf.maps hy) (II g' g f y X Z)]
    linarith
  have s := II_symm hg hg' hf hy
  have e1 := a X Y Z
  have e2 := a Z X Y
  have e3 := a Y Z X
  rw [s X Z] at e1
  rw [s Z Y] at e2
  rw [s Y X] at e3
  linarith

private theorem II_diff (hg : IsMetric g U) (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (hy : y ∈ U') (X Y : F) : DifferentiableAt ℝ (fun z => II g' g f z X Y) y := by
  have hfc := hf.smooth.contDiffAt (hg'.isOpen.mem_nhds hy)
  have hf1 := (hfc.fderiv_right (m := 2) (by norm_num))
  have hf2 := (hf1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hf3 := hf1.differentiableAt (by norm_num)
  have cX := differentiableAt_const (𝕜 := ℝ) (x := y) X
  have cY := differentiableAt_const (𝕜 := ℝ) (x := y) Y
  have h1 := (hasFDerivAt_apply₂ hf2 cX cY).1
  have h2 := (hasFDerivAt_apply₂ ((hg.differentiableAt_Γ (hf.maps hy)).comp y
    (hfc.differentiableAt (by norm_num))) (hasFDerivAt_apply₁ hf3 cX).1
    (hasFDerivAt_apply₁ hf3 cY).1).1
  have h3 := (hasFDerivAt_apply₁ hf3 (hasFDerivAt_apply₂ (hg'.differentiableAt_Γ hy) cX cY).1).1
  exact (h1.add h2).sub h3

/-- **Gauss's equation**, for a map that carries one metric into another. -/
theorem gauss_equation (hg : IsMetric g U) (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (hy : y ∈ U') (W X Y Z : F) :
    g (f y) (R g (f y) (fderiv ℝ f y W) (fderiv ℝ f y X) (fderiv ℝ f y Y)) (fderiv ℝ f y Z) =
      g' y (R g' y W X Y) Z + g (f y) (II g' g f y W Y) (II g' g f y X Z) -
        g (f y) (II g' g f y X Y) (II g' g f y W Z) := by
  have hfc := hf.smooth.contDiffAt (hg'.isOpen.mem_nhds hy)
  have hf1 := (hfc.fderiv_right (m := 2) (by norm_num))
  have hf2 := hf1.differentiableAt (by norm_num)
  have hfd := hfc.differentiableAt (by norm_num)
  have hfy := hf.maps hy
  -- the field `f_* Y`, differentiated along `X` and then along `W`
  have key : ∀ W X : F, g (f y) (along (Γ g) f (fun z => along (Γ g) f
      (fun z => fderiv ℝ f z Y) z X) y W) (fderiv ℝ f y Z) =
      g' y (fderiv ℝ (Γ g') y W X Y + Γ g' y W (Γ g' y X Y)) Z -
        g (f y) (II g' g f y X Y) (II g' g f y W Z) := fun W X => by
    have hG := hasFDerivAt_apply₂ (hg'.differentiableAt_Γ hy) (differentiableAt_const X)
      (differentiableAt_const Y)
    have h1 : (fun z => along (Γ g) f (fun z => fderiv ℝ f z Y) z X) =ᶠ[𝓝 y]
        fun z => fderiv ℝ f z (Γ g' z X Y) + II g' g f z X Y := by
      filter_upwards [hg'.isOpen.mem_nhds hy] with z hz
      rw [gauss_formula hg' hf hz (differentiableAt_const Y)]
      simp [nabla]
    have d1 := (hasFDerivAt_apply₁ hf2 hG.1).1
    have d2 := II_diff hg hg' hf hy X Y
    have dZ := (hasFDerivAt_apply₁ hf2 (differentiableAt_const Z)).1
    have h2 : along (Γ g) f (fun z => along (Γ g) f (fun z => fderiv ℝ f z Y) z X) y W =
        along (Γ g) f (fun z => fderiv ℝ f z (Γ g' z X Y)) y W +
          along (Γ g) f (fun z => II g' g f z X Y) y W := by
      rw [along, h1.fderiv_eq, h1.eq_of_nhds, fderiv_fun_add d1 d2, along, along, add_apply,
        map_add]
      abel
    -- the normal part is differentiated by moving the derivative to the other factor
    have h3 := compatible_along hg hfy hfd d2 dZ W
    have h4 : (fun z => g (f z) (II g' g f z X Y) (fderiv ℝ f z Z)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hg'.isOpen.mem_nhds hy] with z hz using II_normal hg hg' hf hz X Y Z
    rw [h4.fderiv_eq, gauss_formula hg' hf hy (differentiableAt_const Z)] at h3
    simp only [fderiv_fun_const, zero_apply, map_add, II_normal hg hg' hf hy, zero_add] at h3
    rw [h2, gauss_formula hg' hf hy hG.1, map_add, map_add, add_apply, add_apply,
      II_normal hg hg' hf hy, ← hf.metric y hy, nabla, hG.2]
    simp only [map_add, add_apply, fderiv_fun_const, zero_apply, map_zero, add_zero]
    linarith
  have hc := along_commutator (f := f) (V := fun z => fderiv ℝ f z Y) (y := y)
    (hg.differentiableAt_Γ hfy) (hfc.of_le (by norm_num)) (hf1.clm_apply contDiffAt_const)
    (differentiableAt_const W) (differentiableAt_const X)
  have hb : along (Γ g) f (fun z => fderiv ℝ f z Y) y
      (VectorField.lieBracket ℝ (fun _ => W) (fun _ => X) y) = 0 := by
    simp [along, VectorField.lieBracket]
  rw [hb, sub_zero] at hc
  have h := congrArg (fun A => g (f y) A (fderiv ℝ f y Z)) hc
  simp only [map_sub, sub_apply] at h
  rw [key W X, key X W] at h
  rw [R, ← h, R_apply]
  simp only [map_add, map_sub, add_apply, sub_apply]
  ring


omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The derivative of an isometric map is one-to-one. -/
theorem IsIsometric.injective (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f) (hy : y ∈ U') :
    Function.Injective (fderiv ℝ f y) := by
  refine (injective_iff_map_eq_zero _).2 fun X hX => hg'.nondeg y hy X fun Y => ?_
  rw [hf.metric y hy, hX]
  simp

/-- A change of coordinates has no second fundamental form. -/
theorem II_eq_zero (hg : IsMetric g U) (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (hy : y ∈ U') (hs : Function.Surjective (fderiv ℝ f y)) (X Y : F) : II g' g f y X Y = 0 :=
  hg.nondeg _ (hf.maps hy) _ fun Z => by
    obtain ⟨Z, rfl⟩ := hs Z
    exact II_normal hg hg' hf hy X Y Z

/-- **The Riemann tensor is a tensor.** -/
theorem R_natural (hg : IsMetric g U) (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (hy : y ∈ U') (hs : Function.Surjective (fderiv ℝ f y)) (X Y Z : F) :
    fderiv ℝ f y (R g' y X Y Z) =
      R g (f y) (fderiv ℝ f y X) (fderiv ℝ f y Y) (fderiv ℝ f y Z) := by
  refine hg.ext (hf.maps hy) fun W => ?_
  obtain ⟨W, rfl⟩ := hs W
  rw [gauss_equation hg hg' hf hy, ← hf.metric y hy]
  simp [II_eq_zero hg hg' hf hy hs]

/-- the sectional curvature -/
theorem sec_natural (hg : IsMetric g U) (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (hy : y ∈ U') (hs : Function.Surjective (fderiv ℝ f y)) (X Y : F) :
    sec g' y X Y = sec g (f y) (fderiv ℝ f y X) (fderiv ℝ f y Y) := by
  simp only [sec, hf.metric y hy, R_natural hg hg' hf hy hs]

private theorem traceL_conj {A : F →L[ℝ] F} {B : E →L[ℝ] E} {T : F →L[ℝ] E}
    (hT : Function.Bijective T) (h : ∀ X, T (A X) = B (T X)) : traceL A = traceL B := by
  let e : F ≃ₗ[ℝ] E := LinearEquiv.ofBijective (T : F →ₗ[ℝ] E) hT
  have h1 : e.conj (A : F →ₗ[ℝ] F) = (B : E →ₗ[ℝ] E) := by
    ext v
    obtain ⟨X, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.symm_apply_apply]
    exact h X
  rw [traceL_apply, traceL_apply, ← h1, LinearMap.trace_conj']

/-- the Ricci tensor -/
theorem Ric_natural (hg : IsMetric g U) (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (hy : y ∈ U') (hs : Function.Surjective (fderiv ℝ f y)) (Y Z : F) :
    Ric g' y Y Z = Ric g (f y) (fderiv ℝ f y Y) (fderiv ℝ f y Z) := by
  rw [Ric_apply, Ric_apply]
  refine traceL_conj ⟨hf.injective hg' hy, hs⟩ fun X => ?_
  exact R_natural hg hg' hf hy hs X Y Z

/-- the scalar curvature -/
theorem scal_natural (hg : IsMetric g U) (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (hy : y ∈ U') (hs : Function.Surjective (fderiv ℝ f y)) : scal g' y = scal g (f y) := by
  refine traceL_conj ⟨hf.injective hg' hy, hs⟩ fun X => ?_
  refine hg.ext (hf.maps hy) fun W => ?_
  obtain ⟨W, rfl⟩ := hs W
  simp only [ContinuousLinearMap.comp_apply]
  rw [← hf.metric y hy, hg'.apply_raise hy, hg.apply_raise (hf.maps hy),
    Ric_natural hg hg' hf hy hs]

end Gauss

/-! ## Constant curvature -/

/-- **Constant curvature `K`** -/
def HasConstCurv (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (K : ℝ) : Prop :=
  ∀ x ∈ U, ∀ X Y Z, R g x X Y Z = K • (g x Y Z • X - g x X Z • Y)

section ConstCurv

variable [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {x : E} {K : ℝ}

omit [FiniteDimensional ℝ E] in
theorem HasConstCurv.sec_eq (hg : IsMetric g U) (hK : HasConstCurv g U K) (hx : x ∈ U) {X Y : E}
    (h : g x X X * g x Y Y - g x X Y ^ 2 ≠ 0) : sec g x X Y = K := by
  rw [sec, hK x hx, div_eq_iff h]
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, hg.symm x hx Y X]
  ring

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- polarization: a tensor with the symmetries of the curvature is known from its values on
planes. -/
private theorem polarize {S : E → E → E → E → ℝ}
    (a1 : ∀ X X' Y Z W, S (X + X') Y Z W = S X Y Z W + S X' Y Z W)
    (a2 : ∀ X Y Y' Z W, S X (Y + Y') Z W = S X Y Z W + S X Y' Z W)
    (a3 : ∀ X Y Z Z' W, S X Y (Z + Z') W = S X Y Z W + S X Y Z' W)
    (a4 : ∀ X Y Z W W', S X Y Z (W + W') = S X Y Z W + S X Y Z W')
    (s1 : ∀ X Y Z W, S X Y Z W = -S Y X Z W) (s2 : ∀ X Y Z W, S X Y Z W = -S X Y W Z)
    (s3 : ∀ X Y Z W, S X Y Z W = S Z W X Y)
    (b : ∀ X Y Z W, S X Y Z W + S Y Z X W + S Z X Y W = 0) (d : ∀ X Y, S X Y Y X = 0)
    (X Y Z W : E) : S X Y Z W = 0 := by
  have e1 : ∀ X Y Z, S X Y Z X = 0 := fun X Y Z => by
    have h := d X (Y + Z)
    rw [a2, a3, a3, d, d] at h
    linarith [s3 X Z Y X, s1 Y X X Z, s2 X Y X Z]
  have e2 : ∀ X Y Z W, S X Y Z W = S Z X Y W := fun X Y Z W => by
    have h := e1 (X + W) Y Z
    rw [a1, a4, a4, e1, e1] at h
    linarith [s3 W Y Z X, s1 Z X W Y, s2 X Z W Y, s1 X Z Y W]
  linarith [b X Y Z W, e2 X Y Z W, e2 Z X Y W]

/-- **Constant curvature is read from the planes.** -/
theorem hasConstCurv_iff (hg : IsMetric g U) :
    HasConstCurv g U K ↔ ∀ x ∈ U, ∀ X Y, g x X X * g x Y Y - g x X Y ^ 2 ≠ 0 → sec g x X Y = K := by
  refine ⟨fun hK x hx X Y h => hK.sec_eq hg hx h, fun h x hx => ?_⟩
  let S : E → E → E → E → ℝ := fun X Y Z W =>
    g x (R g x X Y Z) W - K * (g x Y Z * g x X W - g x X Z * g x Y W)
  have hS : ∀ X Y Z W, S X Y Z W =
      g x (R g x X Y Z) W - K * (g x Y Z * g x X W - g x X Z * g x Y W) := fun _ _ _ _ => rfl
  have s1 : ∀ X Y Z W, S X Y Z W = -S Y X Z W := fun X Y Z W => by
    rw [hS, hS, R_skew g x X Y Z, map_neg, neg_apply]
    ring
  -- a plane where the metric is not degenerate
  have d0 : ∀ X Y, g x X X * g x Y Y - g x X Y ^ 2 ≠ 0 → S X Y Y X = 0 := fun X Y hQ => by
    have := h x hx X Y hQ
    rw [sec, div_eq_iff hQ] at this
    rw [hS, this, hg.symm x hx Y X]
    ring
  -- every plane is a limit of such planes
  have d1 : ∀ X Y Z, 2 * (g x X X * g x Y Z - g x X Y * g x X Z) ≠ 0 ∨
      g x X X * g x Z Z - g x X Z ^ 2 ≠ 0 → S X Y Y X = 0 := fun X Y Z hZ => by
    by_cases hQ : g x X X * g x Y Y - g x X Y ^ 2 ≠ 0
    · exact d0 X Y hQ
    push Not at hQ
    set q1 := 2 * (g x X X * g x Y Z - g x X Y * g x X Z) with hq1
    set q2 := g x X X * g x Z Z - g x X Z ^ 2 with hq2
    have hq : ∀ t : ℝ, g x X X * g x (Y + t • Z) (Y + t • Z) - g x X (Y + t • Z) ^ 2 =
        t * (q1 + q2 * t) := fun t => by
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg.symm x hx Z Y]
      rw [hq1, hq2]
      linear_combination hQ
    have hne : ∀ᶠ t : ℝ in 𝓝[≠] 0, t * (q1 + q2 * t) ≠ 0 := by
      by_cases h1 : q1 = 0
      · have h2 : q2 ≠ 0 := hZ.resolve_left (by simpa using h1)
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [h1, zero_add]
        exact mul_ne_zero ht (mul_ne_zero h2 ht)
      · have hc : ContinuousAt (fun t : ℝ => q1 + q2 * t) 0 := by fun_prop
        have := hc.eventually_ne (y := 0) (by simpa using h1)
        filter_upwards [self_mem_nhdsWithin, this.filter_mono nhdsWithin_le_nhds] with t ht ht'
        exact mul_ne_zero ht ht'
    have hz : ∀ᶠ t : ℝ in 𝓝[≠] 0, S X (Y + t • Z) (Y + t • Z) X = 0 := by
      filter_upwards [hne] with t ht using d0 X _ (by rwa [hq])
    have hcont : Continuous fun t : ℝ => S X (Y + t • Z) (Y + t • Z) X := by
      simp only [hS]
      fun_prop
    have hl : Tendsto (fun t : ℝ => S X (Y + t • Z) (Y + t • Z) X) (𝓝[≠] 0) (𝓝 (S X Y Y X)) := by
      have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using this
    exact tendsto_nhds_unique hl ((tendsto_congr' hz).2 tendsto_const_nhds)
  have d : ∀ X Y, S X Y Y X = 0 := fun X Y => by
    by_cases hV : g x X X • Y - g x X Y • X = 0
    · by_cases hX : g x X X = 0
      · rw [hX, zero_smul, zero_sub, neg_eq_zero, smul_eq_zero] at hV
        by_cases hX0 : X = 0
        · rw [hS, hX0]
          simp
        · obtain ⟨Z, hZ⟩ : ∃ Z, g x X Z ≠ 0 := by
            by_contra hne
            push Not at hne
            exact hX0 (hg.nondeg x hx X hne)
          refine d1 X Y Z (Or.inr ?_)
          rw [hX, zero_mul, zero_sub]
          exact neg_ne_zero.2 (pow_ne_zero 2 hZ)
      · have hY : Y = (g x X Y / g x X X) • X := by
          rw [sub_eq_zero] at hV
          rw [div_eq_inv_mul, mul_smul, ← hV, smul_smul, inv_mul_cancel₀ hX, one_smul]
        have h0 : R g x X X = 0 := by
          ext Z
          have := R_skew g x X X Z
          rw [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at this
          simpa using this
        rw [hS, hY]
        simp only [map_smul, smul_apply, h0, zero_apply, smul_zero, map_zero, smul_eq_mul]
        ring
    · obtain ⟨Z, hZ⟩ : ∃ Z, g x (g x X X • Y - g x X Y • X) Z ≠ 0 := by
        by_contra hne
        push Not at hne
        exact hV (hg.nondeg x hx _ hne)
      refine d1 X Y Z (Or.inl ?_)
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at hZ
      exact mul_ne_zero two_ne_zero hZ
  intro X Y Z
  refine hg.ext hx fun W => ?_
  have := polarize (S := S) (fun X X' Y Z W => by simp only [hS, map_add, add_apply]; ring)
    (fun X Y Y' Z W => by simp only [hS, map_add, add_apply]; ring)
    (fun X Y Z Z' W => by simp only [hS, map_add, add_apply]; ring)
    (fun X Y Z W W' => by simp only [hS, map_add]; ring) s1
    (fun X Y Z W => by rw [hS, hS, R_metric_skew hg hx]; ring)
    (fun X Y Z W => by
      rw [hS, hS, R_pair hg hx, hg.symm x hx Y Z, hg.symm x hx X W, hg.symm x hx X Z,
        hg.symm x hx Y W]
      ring)
    (fun X Y Z W => by
      have := congrArg (fun V => g x V W) (bianchi hg hx X Y Z)
      simp only [map_add, add_apply, map_zero, zero_apply] at this
      rw [hS, hS, hS, hg.symm x hx X Z, hg.symm x hx Y X, hg.symm x hx Y Z]
      linear_combination this) d X Y Z W
  rw [hS] at this
  simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  linarith

/-- **The Ricci tensor of a space of constant curvature** -/
theorem HasConstCurv.ric (hK : HasConstCurv g U K) (hx : x ∈ U) :
    Ric g x = ((Module.finrank ℝ E - 1) * K) • g x := by
  ext Y Z
  have h : ((R g x).flip Y).flip Z =
      K • (g x Y Z • ContinuousLinearMap.id ℝ E - ((g x).flip Z).smulRight Y) := by
    ext X
    simp [hK x hx X Y Z]
  have h1 : traceL (ContinuousLinearMap.id ℝ E) = Module.finrank ℝ E := by
    rw [traceL_apply]
    exact LinearMap.trace_id ℝ E
  have h2 : traceL (((g x).flip Z).smulRight Y) = g x Y Z := by
    rw [traceL_apply]
    exact LinearMap.trace_smulRight (((g x).flip Z : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) Y
  rw [Ric_apply, h, map_smul, map_sub, map_smul, h1, h2]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- the scalar curvature -/
theorem HasConstCurv.scal_eq (hg : IsMetric g U) (hK : HasConstCurv g U K) (hx : x ∈ U) :
    scal g x = Module.finrank ℝ E * (Module.finrank ℝ E - 1) * K := by
  have h : (raise g x).comp (Ric g x) =
      ((Module.finrank ℝ E - 1) * K) • ContinuousLinearMap.id ℝ E := by
    ext X
    simp [hK.ric hx, hg.raise_apply hx]
  have h1 : traceL (ContinuousLinearMap.id ℝ E) = Module.finrank ℝ E := by
    rw [traceL_apply]
    exact LinearMap.trace_id ℝ E
  rw [scal, h, map_smul, h1, smul_eq_mul]
  ring

end ConstCurv

/-! ## A flat space and its quadrics -/

section Flat

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {g' : F → F →L[ℝ] F →L[ℝ] ℝ} {U' : Set F} {f : F → E} {y : F}

omit [FiniteDimensional ℝ E] in
/-- The same form at every point is a metric. -/
theorem isMetric_const (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0) :
    IsMetric (fun _ : E => B) univ :=
  ⟨isOpen_univ, fun _ _ => hs, fun _ _ => hn, contDiffOn_const⟩

omit [FiniteDimensional ℝ E] in
theorem Γ_const (B : E →L[ℝ] E →L[ℝ] ℝ) : Γ (fun _ : E => B) = fun _ => 0 := by
  funext x
  ext X Y
  have : koszul (fun _ : E => B) x X Y = 0 := by
    ext Z
    simp [koszul_apply]
  simp [Γ_apply, this]

omit [FiniteDimensional ℝ E] in
/-- A flat space is flat. -/
theorem R_const (B : E →L[ℝ] E →L[ℝ] ℝ) : R (fun _ : E => B) = fun _ => 0 := by
  funext x
  ext X Y Z
  simp [R_apply, Γ_const]

/-- **Gauss's equation in a flat space.** -/
theorem gauss_equation_flat (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0)
    (hg' : IsMetric g' U') (hf : IsIsometric g' U' (fun _ => B) univ f) (hy : y ∈ U')
    (X Y Z W : F) :
    g' y (R g' y X Y Z) W = B (II g' (fun _ => B) f y Y Z) (II g' (fun _ => B) f y X W) -
      B (II g' (fun _ => B) f y X Z) (II g' (fun _ => B) f y Y W) := by
  have h := gauss_equation (isMetric_const hs hn) hg' hf hy X Y Z W
  simp only [R_const, zero_apply, map_zero] at h
  linarith

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The position of a point of the quadric is normal to the quadric, and `B(f, II) = -g'`. -/
private theorem quadric_position (hs : ∀ X Y, B X Y = B Y X) {c : ℝ}
    (hg' : IsMetric g' U') (hf : IsIsometric g' U' (fun _ => B) univ f)
    (hq : ∀ z ∈ U', B (f z) (f z) = c) (hy : y ∈ U') :
    (∀ X, B (f y) (fderiv ℝ f y X) = 0) ∧
      ∀ X Y, B (f y) (II g' (fun _ => B) f y X Y) = -g' y X Y := by
  have hfc : ∀ z ∈ U', ContDiffAt ℝ 3 f z := fun z hz =>
    hf.smooth.contDiffAt (hg'.isOpen.mem_nhds hz)
  have h1 : ∀ z ∈ U', ∀ X, B (f z) (fderiv ℝ f z X) = 0 := fun z hz X => by
    have hd := (hfc z hz).differentiableAt (by norm_num)
    have e := (hasFDerivAt_apply₂ (differentiableAt_const B) hd hd).2 X
    have h : (fun w => B (f w) (f w)) =ᶠ[𝓝 z] fun _ => c := by
      filter_upwards [hg'.isOpen.mem_nhds hz] with w hw using hq w hw
    rw [h.fderiv_eq] at e
    simp only [fderiv_fun_const, zero_apply] at e
    linarith [hs (f z) (fderiv ℝ f z X)]
  refine ⟨h1 y hy, fun X Y => ?_⟩
  have hd := (hfc y hy).differentiableAt (by norm_num)
  have hf2 := ((hfc y hy).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hY := hasFDerivAt_apply₁ hf2 (differentiableAt_const Y)
  have e := (hasFDerivAt_apply₂ (differentiableAt_const B) hd hY.1).2 X
  have h : (fun w => B (f w) (fderiv ℝ f w Y)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hg'.isOpen.mem_nhds hy] with w hw using h1 w hw Y
  rw [h.fderiv_eq, hY.2] at e
  simp only [fderiv_fun_const, zero_apply, map_zero, add_zero, zero_add] at e
  rw [hf.metric y hy, II, map_sub, h1 y hy, Γ_const]
  simp only [zero_apply, add_zero, sub_zero]
  linarith

/-- **The quadric `B(x, x) = c`** in a space of one dimension more: its second fundamental form is a
multiple of the position. -/
theorem quadric_II (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0) {c : ℝ}
    (hc : c ≠ 0) (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) univ f) (hq : ∀ z ∈ U', B (f z) (f z) = c)
    (hy : y ∈ U') (X Y : F) :
    II g' (fun _ => B) f y X Y = -(g' y X Y / c) • f y := by
  obtain ⟨h1, h2⟩ := quadric_position hs hg' hf hq hy
  -- the image of `Df` and the position span the space
  let L : F × ℝ →ₗ[ℝ] E := (fderiv ℝ f y : F →ₗ[ℝ] E).coprod (LinearMap.toSpanSingleton ℝ E (f y))
  have hL : ∀ Z t, L (Z, t) = fderiv ℝ f y Z + t • f y := fun Z t => by simp [L]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨Z, t⟩ h
    rw [hL] at h
    have ht := congrArg (fun v => B (f y) v) h
    simp only [map_add, map_smul, h1, hq y hy, zero_add, smul_eq_mul, map_zero, mul_eq_zero, hc,
      or_false] at ht
    rw [ht, zero_smul, add_zero] at h
    rw [ht, (injective_iff_map_eq_zero _).1 (hf.injective hg' hy) Z h]
    rfl
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).1 hinj
  rw [neg_smul, ← add_eq_zero_iff_eq_neg]
  refine hn _ fun T => ?_
  obtain ⟨⟨Z, t⟩, rfl⟩ := hsur T
  have h3 := II_normal (isMetric_const hs hn) hg' hf hy X Y Z
  simp only [hL, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h3, hq y hy,
    hs _ (f y), h2]
  field_simp
  ring

/-- **The quadric has constant curvature `1/c`.** -/
theorem quadric_curvature (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0) {c : ℝ}
    (hc : c ≠ 0) (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) univ f) (hq : ∀ z ∈ U', B (f z) (f z) = c) :
    HasConstCurv g' U' c⁻¹ := by
  intro y hy X Y Z
  refine hg'.ext hy fun W => ?_
  rw [gauss_equation_flat hs hn hg' hf hy]
  simp only [quadric_II hs hn hc hdim hg' hf hq hy, map_smul, smul_apply, map_sub, sub_apply,
    smul_eq_mul, hq y hy]
  field_simp

end Flat


/-! ## Curves -/

/-- **The covariant derivative of a field `J` along a curve `γ`.** -/
noncomputable def Dt (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ J : ℝ → E) (t : ℝ) : E :=
  deriv J t + Γ (γ t) (deriv γ t) (J t)

theorem Dt_eq_along (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ J : ℝ → E) (t : ℝ) :
    Dt Γ γ J t = along Γ γ J t 1 := rfl

/-- `P` is **parallel** along `γ` for the times of `I`. -/
def IsParallel (g : E → E →L[ℝ] E →L[ℝ] ℝ) (γ P : ℝ → E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, DifferentiableAt ℝ P t ∧ Dt (Γ g) γ P t = 0

/-- A **geodesic**: a curve that transports its own velocity. -/
structure IsGeodesic (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (γ : ℝ → E) (I : Set ℝ) : Prop where
  inside : ∀ t ∈ I, γ t ∈ U
  diff : ∀ t ∈ I, DifferentiableAt ℝ γ t
  straight : IsParallel g γ (deriv γ) I

/-- A **Jacobi field**. -/
structure IsJacobi (g : E → E →L[ℝ] E →L[ℝ] ℝ) (γ J : ℝ → E) (I : Set ℝ) : Prop where
  diff : ∀ t ∈ I, DifferentiableAt ℝ J t
  diff₂ : ∀ t ∈ I, DifferentiableAt ℝ (Dt (Γ g) γ J) t
  eq : ∀ t ∈ I, Dt (Γ g) γ (Dt (Γ g) γ J) t + R g (γ t) (J t) (deriv γ t) (deriv γ t) = 0

theorem Dt_smul (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ : ℝ → E) {J : ℝ → E} {a : ℝ → ℝ} {t : ℝ}
    (ha : DifferentiableAt ℝ a t) (hJ : DifferentiableAt ℝ J t) :
    Dt Γ γ (fun s => a s • J s) t = deriv a t • J t + a t • Dt Γ γ J t := by
  have h : deriv (fun s => a s • J s) t = a t • deriv J t + deriv a t • J t := deriv_smul ha hJ
  rw [Dt, h, Dt, map_smul, smul_add]
  abel

/-! ### Linear equations -/

section Linear

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **One solution.** -/
theorem linear_unique {A : ℝ → G →L[ℝ] G} {a b t₀ : ℝ} (hA : ContinuousOn A (Ioo a b))
    (h0 : t₀ ∈ Ioo a b) {x y : ℝ → G} (hx : ∀ t ∈ Ioo a b, HasDerivAt x (A t (x t)) t)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (A t (y t)) t) (h : x t₀ = y t₀) : EqOn x y (Ioo a b) := by
  intro t ht
  have hc : a < min t t₀ := lt_min ht.1 h0.1
  have hd : max t t₀ < b := max_lt ht.2 h0.2
  obtain ⟨c, hc1, hc2⟩ := exists_between hc
  obtain ⟨d, hd1, hd2⟩ := exists_between hd
  have hsub : Icc c d ⊆ Ioo a b := fun s hs => ⟨hc1.trans_le hs.1, hs.2.trans_lt hd2⟩
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hA.mono hsub)
  have hsub' : Ioo c d ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub
  refine ODE_solution_unique_of_mem_Ioo (v := fun t x => A t x) (s := fun _ => univ)
    (K := K.toNNReal) (t₀ := t₀) (a := c) (b := d) (fun s hs => ?_)
    ⟨hc2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hd1⟩
    (fun s hs => ⟨hx s (hsub' hs), mem_univ _⟩) (fun s hs => ⟨hy s (hsub' hs), mem_univ _⟩) h
    ⟨hc2.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hd1⟩
  exact ((A s).lipschitzWith_of_opNorm_le
    ((hK s (Ioo_subset_Icc_self hs)).trans (Real.le_coe_toNNReal K))).lipschitzOnWith

private theorem linear_half [FiniteDimensional ℝ G] {A : ℝ → G →L[ℝ] G} {t₀ d : ℝ}
    (hA : ContinuousOn A (Icc t₀ d)) (h0 : t₀ < d) (x₀ : G) :
    ∃ x : ℝ → G, x t₀ = x₀ ∧ ∀ t ∈ Ico t₀ d, HasDerivWithinAt x (A t (x t)) (Ici t₀) t := by
  obtain ⟨u, hu0, hu⟩ := Flows.linear_solution (A := fun s => A (t₀ + s)) (T := d - t₀)
    (by linarith) (hA.comp (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) x₀
  refine ⟨fun t => u (t - t₀), by simp [hu0], fun t ht => ?_⟩
  have h1 := hu (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : HasDerivWithinAt (fun t => t - t₀) 1 (Icc t₀ d) t :=
    ((hasDerivAt_id t).sub_const t₀).hasDerivWithinAt
  have h3 : HasDerivWithinAt (fun t => u (t - t₀)) ((1 : ℝ) • A (t₀ + (t - t₀)) (u (t - t₀)))
      (Icc t₀ d) t :=
    HasDerivWithinAt.scomp t h1 h2 fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [one_smul, add_sub_cancel] at h3
  exact h3.mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Iio d, isOpen_Iio, ht.2, fun s hs => ⟨hs.2, (mem_Iio.1 hs.1).le⟩⟩)

private theorem linear_exists_aux [FiniteDimensional ℝ G] {A : ℝ → G →L[ℝ] G} {c d t₀ : ℝ}
    (hA : ContinuousOn A (Icc c d)) (h0 : t₀ ∈ Ioo c d) (x₀ : G) :
    ∃ x : ℝ → G, x t₀ = x₀ ∧ ∀ t ∈ Ioo c d, HasDerivAt x (A t (x t)) t := by
  -- forwards from `t₀`, and backwards
  obtain ⟨u, hu0, hu⟩ := linear_half (hA.mono (Icc_subset_Icc_left h0.1.le)) h0.2 x₀
  obtain ⟨w, hw0, hw⟩ := linear_half (A := fun s => -A (-s)) (t₀ := -t₀) (d := -c)
    ((hA.comp (by fun_prop) fun s hs => ⟨by linarith [hs.2], by linarith [hs.1, h0.2]⟩).neg)
    (by linarith [h0.1]) x₀
  have hw' : ∀ t ∈ Ioc c t₀, HasDerivWithinAt (fun t => w (-t)) (A t (w (-t))) (Iic t₀) t :=
    fun t ht => by
      have h1 := hw (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h2 : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Iic t₀) t :=
        (hasDerivAt_neg t).hasDerivWithinAt
      have h3 : HasDerivWithinAt (fun t => w (-t)) ((-1 : ℝ) • -A (-(-t)) (w (-t))) (Iic t₀) t :=
        HasDerivWithinAt.scomp t h1 h2 fun s hs => mem_Ici.2 (neg_le_neg hs)
      rwa [neg_neg, smul_neg, neg_smul, one_smul, neg_neg] at h3
  refine ⟨fun t => if t₀ ≤ t then u t else w (-t), by simp [hu0], fun t ht => ?_⟩
  rcases lt_trichotomy t t₀ with h | h | h
  · beta_reduce
    rw [ite_eq_right h.not_ge]
    refine ((hw' t ⟨ht.1, h.le⟩).hasDerivAt (Iic_mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with s hs using ite_eq_right (not_le.2 hs)
  · subst h
    beta_reduce
    rw [ite_eq_left le_rfl]
    have e1 := (hu t ⟨le_rfl, h0.2⟩).congr
      (f₁ := fun s => if t ≤ s then u s else w (-s)) (fun s hs => ite_eq_left hs)
      (ite_eq_left le_rfl)
    have e2 := (hw' t ⟨h0.1, le_rfl⟩).congr
      (f₁ := fun s => if t ≤ s then u s else w (-s)) (fun s hs => by
        rcases (mem_Iic.1 hs).lt_or_eq with h | h
        · exact ite_eq_right h.not_ge
        · rw [h, ite_eq_left le_rfl, hu0, hw0]) (by rw [ite_eq_left le_rfl, hu0, hw0])
    rw [hw0, ← hu0] at e2
    exact (e2.union e1).hasDerivAt (by simp)
  · beta_reduce
    rw [ite_eq_left h.le]
    refine ((hu t ⟨h.le, ht.2⟩).hasDerivAt (Ici_mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with s hs using ite_eq_left (le_of_lt hs)

/-- **A solution on the whole interval.** -/
theorem linear_exists [FiniteDimensional ℝ G] {A : ℝ → G →L[ℝ] G} {a b t₀ : ℝ}
    (hA : ContinuousOn A (Ioo a b)) (h0 : t₀ ∈ Ioo a b) (x₀ : G) :
    ∃ x : ℝ → G, x t₀ = x₀ ∧ ∀ t ∈ Ioo a b, HasDerivAt x (A t (x t)) t := by
  have hI : ∀ t ∈ Ioo a b, ∃ c d, a < c ∧ d < b ∧ t ∈ Ioo c d ∧ t₀ ∈ Ioo c d := fun t ht => by
    obtain ⟨c, hc1, hc2⟩ := exists_between (lt_min ht.1 h0.1)
    obtain ⟨d, hd1, hd2⟩ := exists_between (max_lt ht.2 h0.2)
    exact ⟨c, d, hc1, hd2, ⟨hc2.trans_le (min_le_left _ _), (le_max_left _ _).trans_lt hd1⟩,
      hc2.trans_le (min_le_right _ _), (le_max_right _ _).trans_lt hd1⟩
  choose! c d hc hd ht ht₀ using hI
  have hsub : ∀ t ∈ Ioo a b, Icc (c t) (d t) ⊆ Ioo a b := fun t h s hs =>
    ⟨(hc t h).trans_le hs.1, hs.2.trans_lt (hd t h)⟩
  have hx : ∀ t ∈ Ioo a b, ∃ x : ℝ → G, x t₀ = x₀ ∧
      ∀ s ∈ Ioo (c t) (d t), HasDerivAt x (A s (x s)) s := fun t h =>
    linear_exists_aux (hA.mono (hsub t h)) (ht₀ t h) x₀
  choose! x hx0 hx using hx
  refine ⟨fun t => x t t, hx0 t₀ h0, fun t h => ?_⟩
  refine (hx t h t (ht t h)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (ht t h).1 (ht t h).2] with s hs
  have hs' : s ∈ Ioo a b := hsub t h (Ioo_subset_Icc_self hs)
  refine linear_unique (a := max (c s) (c t)) (b := min (d s) (d t)) (t₀ := t₀)
    (hA.mono fun r hr => hsub t h ⟨(le_max_right _ _).trans hr.1.le,
      hr.2.le.trans (min_le_right _ _)⟩)
    ⟨max_lt (ht₀ s hs').1 (ht₀ t h).1, lt_min (ht₀ s hs').2 (ht₀ t h).2⟩
    (fun r hr => hx s hs' r ⟨(le_max_left _ _).trans_lt hr.1, hr.2.trans_le (min_le_left _ _)⟩)
    (fun r hr => hx t h r ⟨(le_max_right _ _).trans_lt hr.1, hr.2.trans_le (min_le_right _ _)⟩)
    (by rw [hx0 s hs', hx0 t h]) ⟨max_lt (ht s hs').1 hs.1, lt_min (ht s hs').2 hs.2⟩

end Linear

section Curves

variable [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {γ : ℝ → E} {a b : ℝ}

/-- Products along a curve are differentiated like products. -/
theorem hasDerivAt_metric (hg : IsMetric g U) {V W : ℝ → E} {t : ℝ} (ht : γ t ∈ U)
    (hγ : DifferentiableAt ℝ γ t) (hV : DifferentiableAt ℝ V t) (hW : DifferentiableAt ℝ W t) :
    HasDerivAt (fun s => g (γ s) (V s) (W s))
      (g (γ t) (Dt (Γ g) γ V t) (W t) + g (γ t) (V t) (Dt (Γ g) γ W t)) t := by
  have h := compatible_along hg ht hγ hV hW 1
  have hd := (hasFDerivAt_apply₂ ((hg.differentiableAt ht).comp t hγ) hV hW).1
  have hd2 : DifferentiableAt ℝ (fun s => g (γ s) (V s) (W s)) t := hd
  rw [Dt_eq_along, Dt_eq_along, ← h]
  exact hd2.hasDerivAt

/-- **Parallel transport keeps lengths and angles.** -/
theorem parallel_product (hg : IsMetric g U) (hγ : ∀ t ∈ Ioo a b, γ t ∈ U)
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t) {P Q : ℝ → E} (hP : IsParallel g γ P (Ioo a b))
    (hQ : IsParallel g γ Q (Ioo a b)) {s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    g (γ s) (P s) (Q s) = g (γ t) (P t) (Q t) := by
  have h : ∀ t ∈ Ioo a b, HasDerivAt (fun s => g (γ s) (P s) (Q s)) 0 t := fun t ht => by
    have := hasDerivAt_metric hg (hγ t ht) (hd t ht) (hP t ht).1 (hQ t ht).1
    rw [(hP t ht).2, (hQ t ht).2] at this
    simpa using this
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (h t ht).deriv) hs ht

/-- The speed of a geodesic is constant. -/
theorem geodesic_speed (hg : IsMetric g U) (hγ : IsGeodesic g U γ (Ioo a b)) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    g (γ s) (deriv γ s) (deriv γ s) = g (γ t) (deriv γ t) (deriv γ t) :=
  parallel_product hg hγ.inside hγ.diff hγ.straight hγ.straight hs ht

theorem IsMetric.continuousAt_R (hg : IsMetric g U) {x : E} (hx : x ∈ U) :
    ContinuousAt (R g) x := by
  have h1 := hg.contDiffAt_Γ hx
  have h2 : ContinuousAt (fderiv ℝ (Γ g)) x :=
    (h1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have h3 := h1.continuousAt
  have h4 : ContinuousAt (fun y => (fderiv ℝ (Γ g) y).flip) x :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] E)).continuous.continuousAt.comp h2
  have h5 : ContinuousAt (fun y =>
      (ContinuousLinearMap.compL ℝ E E E).bilinearComp (Γ g y) (Γ g y)) x := by
    have : (fun y => (ContinuousLinearMap.compL ℝ E E E).bilinearComp (Γ g y) (Γ g y)) =
        fun y => (((ContinuousLinearMap.compL ℝ E E E).comp (Γ g y)).flip.comp (Γ g y)).flip := by
      funext y
      ext X Y Z
      simp
    rw [this]
    have h6 : ContinuousAt (fun y => ((ContinuousLinearMap.compL ℝ E E E).comp (Γ g y)).flip) x :=
      (ContinuousLinearMap.flipₗᵢ ℝ E (E →L[ℝ] E) (E →L[ℝ] E)).continuous.continuousAt.comp
        (continuousAt_const.clm_comp h3)
    exact (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] E)).continuous.continuousAt.comp
      (h6.clm_comp h3)
  have h7 : ContinuousAt (fun y =>
      ((ContinuousLinearMap.compL ℝ E E E).bilinearComp (Γ g y) (Γ g y)).flip) x :=
    (ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] E)).continuous.continuousAt.comp h5
  exact (h2.sub h4).add (h5.sub h7)

/-- The Jacobi equation as a linear system for `J` and `DJ/dt`. -/
private noncomputable def jacobiSystem (g : E → E →L[ℝ] E →L[ℝ] ℝ) (γ : ℝ → E) (t : ℝ) :
    E × E →L[ℝ] E × E :=
  (ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.snd ℝ E E -
      (Γ g (γ t) (deriv γ t)).comp (ContinuousLinearMap.fst ℝ E E)) +
    (ContinuousLinearMap.inr ℝ E E).comp
      (-(((R g (γ t)).flip (deriv γ t)).flip (deriv γ t)).comp (ContinuousLinearMap.fst ℝ E E) -
        (Γ g (γ t) (deriv γ t)).comp (ContinuousLinearMap.snd ℝ E E))

omit [FiniteDimensional ℝ E] in
private theorem jacobiSystem_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (γ : ℝ → E) (t : ℝ) (u v : E) :
    jacobiSystem g γ t (u, v) = (v - Γ g (γ t) (deriv γ t) u,
      -R g (γ t) u (deriv γ t) (deriv γ t) - Γ g (γ t) (deriv γ t) v) := by
  simp [jacobiSystem]

private theorem continuousOn_jacobiSystem (hg : IsMetric g U) (hγ : ∀ t ∈ Ioo a b, γ t ∈ U)
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t) (hd' : ContinuousOn (deriv γ) (Ioo a b)) :
    ContinuousOn (jacobiSystem g γ) (Ioo a b) := by
  have h1 : ContinuousOn (fun t => Γ g (γ t) (deriv γ t)) (Ioo a b) := fun t ht =>
    (((hg.contDiffAt_Γ (hγ t ht)).continuousAt.comp (hd t ht).continuousAt).continuousWithinAt
      ).clm_apply (hd' t ht)
  have h2 : ContinuousOn (fun t => ((R g (γ t)).flip (deriv γ t)).flip (deriv γ t)) (Ioo a b) := by
    intro t ht
    have e1 : ContinuousWithinAt (fun t => (R g (γ t)).flip) (Ioo a b) t :=
      ((ContinuousLinearMap.flipₗᵢ ℝ E E (E →L[ℝ] E)).continuous.continuousAt.comp
        ((hg.continuousAt_R (hγ t ht)).comp (hd t ht).continuousAt)).continuousWithinAt
    have e2 : ContinuousWithinAt (fun t => ((R g (γ t)).flip (deriv γ t)).flip) (Ioo a b) t :=
      (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.continuousAt.comp_continuousWithinAt
        (e1.clm_apply (hd' t ht))
    exact e2.clm_apply (hd' t ht)
  exact (continuousOn_const.clm_comp (continuousOn_const.sub (h1.clm_comp continuousOn_const))).add
    (continuousOn_const.clm_comp
      ((h2.neg.clm_comp continuousOn_const).sub (h1.clm_comp continuousOn_const)))

omit [FiniteDimensional ℝ E] in
private theorem jacobi_system {J : ℝ → E} (hJ : IsJacobi g γ J (Ioo a b)) :
    ∀ t ∈ Ioo a b, HasDerivAt (fun s => (J s, Dt (Γ g) γ J s))
      (jacobiSystem g γ t (J t, Dt (Γ g) γ J t)) t := fun t ht => by
  have h := (hJ.diff t ht).hasDerivAt.prodMk (hJ.diff₂ t ht).hasDerivAt
  refine h.congr_deriv ?_
  rw [jacobiSystem_apply]
  have e := hJ.eq t ht
  rw [Dt, add_right_comm, ← eq_neg_iff_add_eq_zero] at e
  ext1
  · simp [Dt]
  · rw [← eq_sub_iff_add_eq] at e
    simp only [e]
    abel

/-- **A Jacobi field is known from its value and its covariant derivative at one time.** -/
theorem jacobi_unique (hg : IsMetric g U) (hγ : IsGeodesic g U γ (Ioo a b)) {J₁ J₂ : ℝ → E}
    (h1 : IsJacobi g γ J₁ (Ioo a b)) (h2 : IsJacobi g γ J₂ (Ioo a b)) {t₀ : ℝ} (h0 : t₀ ∈ Ioo a b)
    (hJ : J₁ t₀ = J₂ t₀) (hD : Dt (Γ g) γ J₁ t₀ = Dt (Γ g) γ J₂ t₀) : EqOn J₁ J₂ (Ioo a b) := by
  have h := linear_unique (continuousOn_jacobiSystem hg hγ.inside hγ.diff
    fun t ht => (hγ.straight t ht).1.continuousAt.continuousWithinAt) h0 (jacobi_system h1)
    (jacobi_system h2) (by simp [hJ, hD])
  exact fun t ht => congrArg Prod.fst (h ht)


omit [FiniteDimensional ℝ E] in
private theorem Dt_congr (Γ : E → E →L[ℝ] E →L[ℝ] E) (γ : ℝ → E) {J₁ J₂ : ℝ → E} {t : ℝ}
    (h : J₁ =ᶠ[𝓝 t] J₂) : Dt Γ γ J₁ t = Dt Γ γ J₂ t := by
  rw [Dt, Dt, h.deriv_eq, h.eq_of_nhds]

/-- **Parallel transport**: every vector at a point of the curve has one parallel continuation. -/
theorem parallel_exists (hg : IsMetric g U) (hγ : ∀ t ∈ Ioo a b, γ t ∈ U)
    (hd : ∀ t ∈ Ioo a b, DifferentiableAt ℝ γ t) (hd' : ContinuousOn (deriv γ) (Ioo a b)) {t₀ : ℝ}
    (h0 : t₀ ∈ Ioo a b) (v : E) :
    ∃ P : ℝ → E, P t₀ = v ∧ IsParallel g γ P (Ioo a b) ∧
      ∀ Q : ℝ → E, Q t₀ = v → IsParallel g γ Q (Ioo a b) → EqOn Q P (Ioo a b) := by
  have hA : ContinuousOn (fun t => -Γ g (γ t) (deriv γ t)) (Ioo a b) := fun t ht =>
    ((((hg.contDiffAt_Γ (hγ t ht)).continuousAt.comp (hd t ht).continuousAt).continuousWithinAt
      ).clm_apply (hd' t ht)).neg
  obtain ⟨P, hP0, hP⟩ := linear_exists hA h0 v
  refine ⟨P, hP0, fun t ht => ⟨(hP t ht).differentiableAt, ?_⟩, fun Q hQ0 hQ => ?_⟩
  · rw [Dt, (hP t ht).deriv]
    simp
  · refine linear_unique hA h0 (fun t ht => ?_) hP (hQ0.trans hP0.symm)
    refine (hQ t ht).1.hasDerivAt.congr_deriv ?_
    rw [neg_apply, eq_neg_iff_add_eq_zero]
    exact (hQ t ht).2

/-- Jacobi fields exist. -/
theorem jacobi_exists (hg : IsMetric g U) (hγ : IsGeodesic g U γ (Ioo a b)) {t₀ : ℝ}
    (h0 : t₀ ∈ Ioo a b) (u v : E) :
    ∃ J : ℝ → E, J t₀ = u ∧ Dt (Γ g) γ J t₀ = v ∧ IsJacobi g γ J (Ioo a b) := by
  obtain ⟨x, hx0, hx⟩ := linear_exists (continuousOn_jacobiSystem hg hγ.inside hγ.diff
    fun t ht => (hγ.straight t ht).1.continuousAt.continuousWithinAt) h0 (u, v)
  have h1 : ∀ t ∈ Ioo a b, HasDerivAt (fun s => (x s).1)
      ((x t).2 - Γ g (γ t) (deriv γ t) (x t).1) t := fun t ht => by
    have h := (hx t ht).fst
    rw [← Prod.mk.eta (p := x t), jacobiSystem_apply] at h
    exact h
  have h2 : ∀ t ∈ Ioo a b, HasDerivAt (fun s => (x s).2)
      (-R g (γ t) (x t).1 (deriv γ t) (deriv γ t) - Γ g (γ t) (deriv γ t) (x t).2) t :=
    fun t ht => by
      have h := (hx t ht).snd
      rw [← Prod.mk.eta (p := x t), jacobiSystem_apply] at h
      exact h
  have h3 : ∀ t ∈ Ioo a b, Dt (Γ g) γ (fun s => (x s).1) t = (x t).2 := fun t ht => by
    rw [Dt, (h1 t ht).deriv]
    abel
  have h4 : ∀ t ∈ Ioo a b, Dt (Γ g) γ (fun s => (x s).1) =ᶠ[𝓝 t] fun s => (x s).2 :=
    fun t ht => by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h3 s hs
  refine ⟨fun s => (x s).1, by simp [hx0], by rw [h3 t₀ h0, hx0],
    fun t ht => (h1 t ht).differentiableAt,
    fun t ht => (h2 t ht).differentiableAt.congr_of_eventuallyEq (h4 t ht), fun t ht => ?_⟩
  rw [Dt_congr _ _ (h4 t ht), Dt, (h2 t ht).deriv]
  abel

/-! ### The three models -/

open Real in
/-- **The model function** `s_K`. -/
noncomputable def sK (K r : ℝ) : ℝ :=
  if 0 < K then sin (√K * r) / √K else if K < 0 then sinh (√(-K) * r) / √(-K) else r

open Real in
/-- Its derivative `c_K`. -/
noncomputable def cK (K r : ℝ) : ℝ :=
  if 0 < K then cos (√K * r) else if K < 0 then cosh (√(-K) * r) else 1

theorem sK_deriv (K r : ℝ) : HasDerivAt (sK K) (cK K r) r := by
  unfold sK cK
  split_ifs with h1 h2
  · have h := Real.sqrt_pos.2 h1
    have h3 := (((hasDerivAt_id r).const_mul √K).sin).div_const √K
    refine h3.congr_deriv ?_
    field_simp
    simp
  · have h := Real.sqrt_pos.2 (neg_pos.2 h2)
    have h3 := (((hasDerivAt_id r).const_mul √(-K)).sinh).div_const √(-K)
    refine h3.congr_deriv ?_
    field_simp
    simp
  · exact hasDerivAt_id r

theorem cK_deriv (K r : ℝ) : HasDerivAt (cK K) (-(K * sK K r)) r := by
  unfold sK cK
  split_ifs with h1 h2
  · have h := Real.sqrt_pos.2 h1
    have h3 := ((hasDerivAt_id r).const_mul √K).cos
    refine h3.congr_deriv ?_
    have := Real.mul_self_sqrt h1.le
    simp only [id_eq, mul_one]
    field_simp
    linear_combination (-Real.sin (√K * r)) * this
  · have h := Real.sqrt_pos.2 (neg_pos.2 h2)
    have h3 := ((hasDerivAt_id r).const_mul √(-K)).cosh
    refine h3.congr_deriv ?_
    have := Real.mul_self_sqrt (neg_pos.2 h2).le
    simp only [id_eq, mul_one]
    field_simp
    linear_combination (Real.sinh (√(-K) * r)) * this
  · have : K = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    simp [this, hasDerivAt_const]

@[simp] theorem sK_zero (K : ℝ) : sK K 0 = 0 := by simp [sK]

@[simp] theorem cK_zero (K : ℝ) : cK K 0 = 1 := by simp [cK]

/-- A parallel field times `s_K` is a Jacobi field. -/
theorem jacobi_constCurv (hg : IsMetric g U) {K e : ℝ} (hK : HasConstCurv g U K)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hγ : IsGeodesic g U γ (Ioo a b))
    (h1 : g (γ 0) (deriv γ 0) (deriv γ 0) = e) {P : ℝ → E} (hP : IsParallel g γ P (Ioo a b))
    (hn : g (γ 0) (P 0) (deriv γ 0) = 0) :
    IsJacobi g γ (fun t => sK (K * e) t • P t) (Ioo a b) ∧
      Dt (Γ g) γ (fun t => sK (K * e) t • P t) 0 = P 0 ∧
      ∀ J, IsJacobi g γ J (Ioo a b) → J 0 = 0 → Dt (Γ g) γ J 0 = P 0 →
        ∀ t ∈ Ioo a b, J t = sK (K * e) t • P t := by
  have h2 : ∀ t ∈ Ioo a b, Dt (Γ g) γ (fun s => sK (K * e) s • P s) t = cK (K * e) t • P t :=
    fun t ht => by
      rw [Dt_smul _ _ (sK_deriv _ t).differentiableAt (hP t ht).1, (hP t ht).2,
        (sK_deriv _ t).deriv, smul_zero, add_zero]
  have h3 : ∀ t ∈ Ioo a b, Dt (Γ g) γ (fun s => sK (K * e) s • P s) =ᶠ[𝓝 t]
      fun s => cK (K * e) s • P s := fun t ht => by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h2 s hs
  have hJ : IsJacobi g γ (fun t => sK (K * e) t • P t) (Ioo a b) := by
    refine ⟨fun t ht => (sK_deriv _ t).differentiableAt.smul (hP t ht).1, fun t ht =>
      ((cK_deriv _ t).differentiableAt.smul (hP t ht).1).congr_of_eventuallyEq (h3 t ht),
      fun t ht => ?_⟩
    have e1 : g (γ t) (deriv γ t) (deriv γ t) = e := (geodesic_speed hg hγ ht h0).trans h1
    have e2 : g (γ t) (P t) (deriv γ t) = 0 :=
      (parallel_product hg hγ.inside hγ.diff hP hγ.straight ht h0).trans hn
    rw [Dt_congr _ _ (h3 t ht), Dt_smul _ _ (cK_deriv _ t).differentiableAt (hP t ht).1,
      (hP t ht).2, (cK_deriv _ t).deriv, smul_zero, add_zero, hK _ (hγ.inside t ht), e1]
    simp only [map_smul, smul_apply, e2, smul_zero, zero_smul, sub_zero, smul_smul]
    rw [← add_smul]
    convert zero_smul ℝ (P t) using 2
    ring
  have hD : Dt (Γ g) γ (fun t => sK (K * e) t • P t) 0 = P 0 := by
    rw [h2 0 h0, cK_zero, one_smul]
  exact ⟨hJ, hD, fun J hJ' hJ0 hJD => jacobi_unique hg hγ hJ' hJ h0 (by simp [hJ0])
    (hJD.trans hD.symm)⟩

/-- **Reference point `jacobi-models`.** -/
theorem jacobi_models (hg : IsMetric g U) {K : ℝ} (hK : HasConstCurv g U K)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hγ : IsGeodesic g U γ (Ioo a b))
    (h1 : g (γ 0) (deriv γ 0) (deriv γ 0) = 1) {P : ℝ → E} (hP : IsParallel g γ P (Ioo a b))
    (hn : g (γ 0) (P 0) (deriv γ 0) = 0) :
    IsJacobi g γ (fun t => sK K t • P t) (Ioo a b) ∧
      Dt (Γ g) γ (fun t => sK K t • P t) 0 = P 0 ∧
      ∀ J, IsJacobi g γ J (Ioo a b) → J 0 = 0 → Dt (Γ g) γ J 0 = P 0 →
        ∀ t ∈ Ioo a b, J t = sK K t • P t := by
  simpa using jacobi_constCurv hg hK h0 hγ h1 hP hn

omit [FiniteDimensional ℝ E] in
private theorem Dt_slice (Γ : E → E →L[ℝ] E →L[ℝ] E) {f V : ℝ × ℝ → E} {s t : ℝ}
    (hf : DifferentiableAt ℝ f (s, t)) (hV : DifferentiableAt ℝ V (s, t)) :
    Dt Γ (fun r => f (s, r)) (fun r => V (s, r)) t = along Γ f V (s, t) (0, 1) := by
  have h1 : HasDerivAt (fun r : ℝ => (s, r)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have e1 : deriv (fun r => f (s, r)) t = fderiv ℝ f (s, t) (0, 1) :=
    (hf.hasFDerivAt.comp_hasDerivAt t h1).deriv
  have e2 : deriv (fun r => V (s, r)) t = fderiv ℝ V (s, t) (0, 1) :=
    (hV.hasFDerivAt.comp_hasDerivAt t h1).deriv
  rw [Dt, along, e1, e2]

/-- **Neighbouring geodesics.** -/
theorem jacobi_of_family (hg : IsMetric g U) {f : ℝ × ℝ → E} {S : Set ℝ} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 3 f (S ×ˢ Ioo a b))
    (hgeo : ∀ s ∈ S, IsGeodesic g U (fun t => f (s, t)) (Ioo a b)) {s₀ : ℝ} (hs₀ : s₀ ∈ S) :
    IsJacobi g (fun t => f (s₀, t)) (fun t => deriv (fun s => f (s, t)) s₀) (Ioo a b) := by
  have hO : IsOpen (S ×ˢ Ioo a b) := hS.prod isOpen_Ioo
  have hc : ∀ p ∈ S ×ˢ Ioo a b, ContDiffAt ℝ 3 f p := fun p hp => hf.contDiffAt (hO.mem_nhds hp)
  have hd : ∀ p ∈ S ×ˢ Ioo a b, DifferentiableAt ℝ f p := fun p hp =>
    (hc p hp).differentiableAt (by norm_num)
  -- the two partial derivatives, as fields along `f`
  have hW : ∀ v : ℝ × ℝ, ∀ p ∈ S ×ˢ Ioo a b, ContDiffAt ℝ 2 (fun z => fderiv ℝ f z v) p :=
    fun v p hp => ((hc p hp).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hWd : ∀ v : ℝ × ℝ, ∀ p ∈ S ×ˢ Ioo a b, DifferentiableAt ℝ (fun z => fderiv ℝ f z v) p :=
    fun v p hp => (hW v p hp).differentiableAt (by norm_num)
  have hs : ∀ p ∈ S ×ˢ Ioo a b, deriv (fun s => f (s, p.2)) p.1 = fderiv ℝ f p (1, 0) :=
    fun p hp => ((hd p hp).hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have ht : ∀ p ∈ S ×ˢ Ioo a b, deriv (fun r => f (p.1, r)) p.2 = fderiv ℝ f p (0, 1) :=
    fun p hp => ((hd p hp).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  have hU : ∀ p ∈ S ×ˢ Ioo a b, f p ∈ U := fun p hp => (hgeo p.1 hp.1).inside p.2 hp.2
  -- the velocity is parallel along every curve of the family
  have h1 : ∀ p ∈ S ×ˢ Ioo a b, along (Γ g) f (fun z => fderiv ℝ f z (0, 1)) p (0, 1) = 0 := by
    rintro ⟨s, t⟩ hp
    rw [← Dt_slice _ (hd _ hp) (hWd _ _ hp), ← ((hgeo s hp.1).straight t hp.2).2]
    refine Dt_congr _ _ ?_
    filter_upwards [isOpen_Ioo.mem_nhds hp.2] with r hr using (ht (s, r) ⟨hp.1, hr⟩).symm
  -- the derivatives in the two directions may be exchanged once
  have h2 : ∀ p ∈ S ×ˢ Ioo a b, along (Γ g) f (fun z => fderiv ℝ f z (0, 1)) p (1, 0) =
      along (Γ g) f (fun z => fderiv ℝ f z (1, 0)) p (0, 1) := fun p hp => by
    have hf2 := ((hc p hp).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
    rw [along, along, (hasFDerivAt_apply₁ hf2 (differentiableAt_const _)).2,
      (hasFDerivAt_apply₁ hf2 (differentiableAt_const _)).2,
      (((hc p hp).of_le (by norm_num)).isSymmSndFDerivAt (n := 2) (by simp)).eq (1, 0) (0, 1),
      Γ_symm hg (hU p hp)]
    simp
  have h3 : ∀ p ∈ S ×ˢ Ioo a b,
      DifferentiableAt ℝ (fun z => along (Γ g) f (fun z => fderiv ℝ f z (1, 0)) z (0, 1)) p :=
    fun p hp => (along_diff (hg.differentiableAt_Γ (hU p hp)) ((hc p hp).of_le (by norm_num))
      (hW (1, 0) p hp) (differentiableAt_const ((0 : ℝ), (1 : ℝ)))).1
  have e1 : ∀ t ∈ Ioo a b, (fun t => deriv (fun s => f (s, t)) s₀) =ᶠ[𝓝 t]
      fun t => fderiv ℝ f (s₀, t) (1, 0) := fun t ht => by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using hs (s₀, r) ⟨hs₀, hr⟩
  have e2 : ∀ t ∈ Ioo a b, Dt (Γ g) (fun t => f (s₀, t)) (fun t => deriv (fun s => f (s, t)) s₀) t =
      along (Γ g) f (fun z => fderiv ℝ f z (1, 0)) (s₀, t) (0, 1) := fun t ht => by
    rw [Dt_congr _ _ (e1 t ht), ← Dt_slice _ (hd _ ⟨hs₀, ht⟩) (hWd _ _ ⟨hs₀, ht⟩)]
  have e3 : ∀ t ∈ Ioo a b, Dt (Γ g) (fun t => f (s₀, t)) (fun t => deriv (fun s => f (s, t)) s₀)
      =ᶠ[𝓝 t] fun t => along (Γ g) f (fun z => fderiv ℝ f z (1, 0)) (s₀, t) (0, 1) :=
    fun t ht => by filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using e2 r hr
  have hl : ∀ t : ℝ, DifferentiableAt ℝ (fun r : ℝ => (s₀, r)) t := fun t =>
    (differentiableAt_const s₀).prodMk differentiableAt_id
  refine ⟨fun t ht =>
      ((hWd (1, 0) (s₀, t) ⟨hs₀, ht⟩).comp t (hl t)).congr_of_eventuallyEq (e1 t ht),
    fun t ht => ((h3 (s₀, t) ⟨hs₀, ht⟩).comp t (hl t)).congr_of_eventuallyEq (e3 t ht),
    fun t ht' => ?_⟩
  have hp : (s₀, t) ∈ S ×ˢ Ioo a b := ⟨hs₀, ht'⟩
  have hcm := along_commutator (hg.differentiableAt_Γ (hU _ hp)) ((hc _ hp).of_le (by norm_num))
    (hW (0, 1) _ hp) (differentiableAt_const ((1 : ℝ), (0 : ℝ)))
    (differentiableAt_const ((0 : ℝ), (1 : ℝ)))
  have z1 : (fun z => along (Γ g) f (fun z => fderiv ℝ f z (0, 1)) z (0, 1)) =ᶠ[𝓝 (s₀, t)]
      fun _ => 0 := by
    filter_upwards [hO.mem_nhds hp] with p hp using h1 p hp
  have z2 : (fun z => along (Γ g) f (fun z => fderiv ℝ f z (0, 1)) z (1, 0)) =ᶠ[𝓝 (s₀, t)]
      fun z => along (Γ g) f (fun z => fderiv ℝ f z (1, 0)) z (0, 1) := by
    filter_upwards [hO.mem_nhds hp] with p hp using h2 p hp
  have z3 : along (Γ g) f (fun z => along (Γ g) f (fun z => fderiv ℝ f z (0, 1)) z (0, 1))
      (s₀, t) (1, 0) = 0 := by
    rw [along, z1.fderiv_eq, z1.eq_of_nhds]
    simp
  have z4 : along (Γ g) f (fun z => along (Γ g) f (fun z => fderiv ℝ f z (0, 1)) z (1, 0))
      (s₀, t) (0, 1) = along (Γ g) f
        (fun z => along (Γ g) f (fun z => fderiv ℝ f z (1, 0)) z (0, 1)) (s₀, t) (0, 1) := by
    rw [along, z2.fderiv_eq, z2.eq_of_nhds]
    rfl
  have z5 : along (Γ g) f (fun z => fderiv ℝ f z (0, 1)) (s₀, t)
      (VectorField.lieBracket ℝ (fun _ => ((1 : ℝ), (0 : ℝ))) (fun _ => ((0 : ℝ), (1 : ℝ)))
        (s₀, t)) = 0 := by
    simp [along, VectorField.lieBracket]
  rw [z3, z4, z5, zero_sub, sub_zero, neg_eq_iff_eq_neg, eq_neg_iff_add_eq_zero] at hcm
  rw [Dt_congr _ _ (e3 t ht'), Dt_slice _ (hd _ hp) (h3 _ hp), (e1 t ht').eq_of_nhds,
    ht (s₀, t) hp]
  exact hcm

/-! ### Curves in the image of an isometric map -/

section Image

variable [FiniteDimensional ℝ F] {g' : F → F →L[ℝ] F →L[ℝ] ℝ} {U' : Set F} {f : F → E} {c : ℝ → F}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **Gauss's formula along a curve.** -/
theorem Dt_image (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f) {t : ℝ} (ht : c t ∈ U')
    (hc : DifferentiableAt ℝ c t) {V : ℝ → F} (hV : DifferentiableAt ℝ V t) :
    Dt (Γ g) (fun s => f (c s)) (fun s => fderiv ℝ f (c s) (V s)) t =
      fderiv ℝ f (c t) (Dt (Γ g') c V t) + II g' g f (c t) (deriv c t) (V t) := by
  have hfc := hf.smooth.contDiffAt (hg'.isOpen.mem_nhds ht)
  have hf1 := hfc.differentiableAt (by norm_num)
  have hf2 := (hfc.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have e1 : deriv (fun s => f (c s)) t = fderiv ℝ f (c t) (deriv c t) :=
    (hf1.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).deriv
  have e2 : deriv (fun s => fderiv ℝ f (c s) (V s)) t =
      fderiv ℝ (fderiv ℝ f) (c t) (deriv c t) (V t) + fderiv ℝ f (c t) (deriv V t) :=
    ((HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) t hf2.hasFDerivAt hc.hasDerivAt).clm_apply
      hV.hasDerivAt).deriv
  rw [Dt, Dt, II, e1, e2, map_add]
  abel

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The acceleration of the image of a curve. -/
theorem Dt_velocity_image (hg' : IsMetric g' U') (hf : IsIsometric g' U' g U f)
    (ht : ∀ t ∈ Ioo a b, c t ∈ U')
    (hc : ∀ t ∈ Ioo a b, DifferentiableAt ℝ c t) {t : ℝ} (h : t ∈ Ioo a b)
    (hc' : DifferentiableAt ℝ (deriv c) t) :
    Dt (Γ g) (fun s => f (c s)) (deriv fun s => f (c s)) t =
      fderiv ℝ f (c t) (Dt (Γ g') c (deriv c) t) + II g' g f (c t) (deriv c t) (deriv c t) := by
  rw [← Dt_image hg' hf (ht t h) (hc t h) hc']
  refine Dt_congr _ _ ?_
  filter_upwards [isOpen_Ioo.mem_nhds h] with s hs
  exact (((hf.smooth.contDiffAt (hg'.isOpen.mem_nhds (ht s hs))).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hc s hs).hasDerivAt).deriv

/-- **A curve is a geodesic of the surface when its acceleration is normal.** -/
theorem geodesic_iff_normal (hg : IsMetric g U) (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' g U f)
    (ht : ∀ t ∈ Ioo a b, c t ∈ U') (hc : ∀ t ∈ Ioo a b, DifferentiableAt ℝ c t)
    (hc' : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (deriv c) t) :
    IsGeodesic g' U' c (Ioo a b) ↔ ∀ t ∈ Ioo a b, ∀ Z, g (f (c t))
      (Dt (Γ g) (fun s => f (c s)) (deriv fun s => f (c s)) t) (fderiv ℝ f (c t) Z) = 0 := by
  have key : ∀ t ∈ Ioo a b, ∀ Z, g (f (c t))
      (Dt (Γ g) (fun s => f (c s)) (deriv fun s => f (c s)) t) (fderiv ℝ f (c t) Z) =
        g' (c t) (Dt (Γ g') c (deriv c) t) Z := fun t h Z => by
    rw [Dt_velocity_image hg' hf ht hc h (hc' t h), map_add, add_apply,
      II_normal hg hg' hf (ht t h), add_zero, hf.metric _ (ht t h)]
  constructor
  · intro h t h' Z
    rw [key t h' Z, (h.straight t h').2]
    simp
  · intro h
    refine ⟨ht, hc, fun t h' => ⟨hc' t h', hg'.nondeg _ (ht t h') _ fun Z => ?_⟩⟩
    rw [← key t h' Z, h t h' Z]

end Image


/-! ### The geodesics of a quadric -/

omit [FiniteDimensional ℝ E] in
/-- The equation of the oscillator with a vector for the unknown. -/
theorem oscillator {K : ℝ} (h0 : (0 : ℝ) ∈ Ioo a b) {x v : ℝ → E}
    (hx : ∀ t ∈ Ioo a b, HasDerivAt x (v t) t) (hv : ∀ t ∈ Ioo a b, HasDerivAt v (-K • x t) t) :
    ∀ t ∈ Ioo a b, x t = cK K t • x 0 + sK K t • v 0 := by
  let A : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.snd ℝ E E).prod (-K • ContinuousLinearMap.fst ℝ E E)
  have h := linear_unique (A := fun _ => A) continuousOn_const h0 (x := fun t => (x t, v t))
    (y := fun t => (cK K t • x 0 + sK K t • v 0, -(K * sK K t) • x 0 + cK K t • v 0))
    (fun t ht => ((hx t ht).prodMk (hv t ht)).congr_deriv (by simp [A]))
    (fun t _ => ((((cK_deriv K t).smul_const (x 0)).add ((sK_deriv K t).smul_const (v 0))).prodMk
      ((((sK_deriv K t).const_mul K).neg.smul_const (x 0)).add
        ((cK_deriv K t).smul_const (v 0)))).congr_deriv (by
          ext1
          · simp [A]
          · simp only [A, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
              smul_add, smul_smul, neg_mul]))
    (by simp)
  exact fun t ht => congrArg Prod.fst (h ht)

section Quadric

variable [FiniteDimensional ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ} {g' : F → F →L[ℝ] F →L[ℝ] ℝ}
  {U' : Set F} {f : F → E} {c : ℝ → F}

/-- **The geodesics of the quadric `B(x, x) = k`.** -/
theorem quadric_geodesic (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0) {k : ℝ}
    (hk : k ≠ 0) (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) univ f) (hq : ∀ z ∈ U', B (f z) (f z) = k)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hc : IsGeodesic g' U' c (Ioo a b)) :
    ∀ t ∈ Ioo a b, f (c t) = cK (g' (c 0) (deriv c 0) (deriv c 0) / k) t • f (c 0) +
      sK (g' (c 0) (deriv c 0) (deriv c 0) / k) t • deriv (fun s => f (c s)) 0 := by
  have hfd : ∀ t ∈ Ioo a b, HasDerivAt (fun s => f (c s)) (fderiv ℝ f (c t) (deriv c t)) t :=
    fun t ht => ((hf.smooth.contDiffAt (hg'.isOpen.mem_nhds (hc.inside t ht))).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hc.diff t ht).hasDerivAt
  refine oscillator h0 (fun t ht => (hfd t ht).differentiableAt.hasDerivAt) fun t ht => ?_
  -- the velocity of the image is differentiable
  have hfc := hf.smooth.contDiffAt (hg'.isOpen.mem_nhds (hc.inside t ht))
  have hf2 := (hfc.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hv : DifferentiableAt ℝ (deriv fun s => f (c s)) t := by
    have h1 : DifferentiableAt ℝ (fun s => fderiv ℝ f (c s) (deriv c s)) t :=
      ((HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) t hf2.hasFDerivAt
        (hc.diff t ht).hasDerivAt).clm_apply (hc.straight t ht).1.hasDerivAt).differentiableAt
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hfd s hs).deriv
  refine hv.hasDerivAt.congr_deriv ?_
  have h := Dt_velocity_image hg' hf hc.inside hc.diff ht (hc.straight t ht).1
  rw [(hc.straight t ht).2, map_zero, zero_add, Dt, Γ_const,
    quadric_II hs hn hk hdim hg' hf hq (hc.inside t ht), geodesic_speed hg' hc ht h0] at h
  simpa using h

/-- Conversely such a curve is a geodesic. -/
theorem quadric_geodesic_of_eq (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0)
    {k K : ℝ} (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) univ f) (hq : ∀ z ∈ U', B (f z) (f z) = k)
    (hcU : ∀ t ∈ Ioo a b, c t ∈ U') (hc : ∀ t ∈ Ioo a b, DifferentiableAt ℝ c t)
    (hc' : ∀ t ∈ Ioo a b, DifferentiableAt ℝ (deriv c) t) {p v : E}
    (h : ∀ t ∈ Ioo a b, f (c t) = cK K t • p + sK K t • v) : IsGeodesic g' U' c (Ioo a b) := by
  rw [geodesic_iff_normal (isMetric_const hs hn) hg' hf hcU hc hc']
  intro t ht Z
  have e1 : (fun s => f (c s)) =ᶠ[𝓝 t] fun s => cK K s • p + sK K s • v := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using h s hs
  have e2 : deriv (fun s => f (c s)) =ᶠ[𝓝 t] fun s => -(K * sK K s) • p + cK K s • v := by
    filter_upwards [eventually_eventuallyEq_nhds.2 e1] with s hs
    rw [hs.deriv_eq]
    exact (((cK_deriv K s).smul_const p).add ((sK_deriv K s).smul_const v)).deriv
  have e3 : deriv (deriv fun s => f (c s)) t = -K • f (c t) := by
    have e4 : HasDerivAt (fun s => -(K * sK K s) • p + cK K s • v)
        (-(K * cK K t) • p + -(K * sK K t) • v) t :=
      (((sK_deriv K t).const_mul K).neg.smul_const p).add ((cK_deriv K t).smul_const v)
    rw [e2.deriv_eq, h t ht, e4.deriv]
    simp only [smul_add, smul_smul, neg_mul]
  rw [Dt, Γ_const, e3]
  simp [(quadric_position hs hg' hf hq (hcU t ht)).1 Z]

end Quadric

end Curves


/-! ## The quadric has charts -/

section Chart

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}

/-- The metric that a map induces. -/
noncomputable def pullback (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : F → E) (y : F) : F →L[ℝ] F →L[ℝ] ℝ :=
  (g (f y)).bilinearComp (fderiv ℝ f y) (fderiv ℝ f y)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem pullback_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : F → E) (y X Y : F) :
    pullback g f y X Y = g (f y) (fderiv ℝ f y X) (fderiv ℝ f y Y) := rfl

/-- **An immersed piece of the quadric** carries a nondegenerate metric. -/
theorem quadric_metric (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0) {k : ℝ}
    (hk : k ≠ 0) (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) {U' : Set F}
    (hU' : IsOpen U') {f : F → E} (hf : ContDiffOn ℝ 3 f U') (hq : ∀ z ∈ U', B (f z) (f z) = k)
    (hi : ∀ z ∈ U', Function.Injective (fderiv ℝ f z)) :
    IsMetric (pullback (fun _ => B) f) U' ∧
      IsIsometric (pullback (fun _ => B) f) U' (fun _ => B) univ f := by
  refine ⟨⟨hU', fun y _ X Y => hs _ _, fun y hy X hX => ?_, ?_⟩, hf, fun _ _ => mem_univ _,
    fun _ _ _ _ => rfl⟩
  · -- the image of `Df` and the position span the space
    have h1 : ∀ Z, B (f y) (fderiv ℝ f y Z) = 0 := fun Z => by
      have hd := (hf.contDiffAt (hU'.mem_nhds hy)).differentiableAt (by norm_num)
      have e := (hasFDerivAt_apply₂ (differentiableAt_const B) hd hd).2 Z
      have h : (fun w => B (f w) (f w)) =ᶠ[𝓝 y] fun _ => k := by
        filter_upwards [hU'.mem_nhds hy] with w hw using hq w hw
      rw [h.fderiv_eq] at e
      simp only [fderiv_fun_const, zero_apply] at e
      linarith [hs (f y) (fderiv ℝ f y Z)]
    let L : F × ℝ →ₗ[ℝ] E := (fderiv ℝ f y : F →ₗ[ℝ] E).coprod (LinearMap.toSpanSingleton ℝ E (f y))
    have hL : ∀ Z t, L (Z, t) = fderiv ℝ f y Z + t • f y := fun Z t => by simp [L]
    have hinj : Function.Injective L := by
      refine (injective_iff_map_eq_zero _).2 ?_
      rintro ⟨Z, t⟩ h
      rw [hL] at h
      have ht := congrArg (fun v => B (f y) v) h
      simp only [map_add, map_smul, h1, hq y hy, zero_add, smul_eq_mul, map_zero, mul_eq_zero, hk,
        or_false] at ht
      rw [ht, zero_smul, add_zero] at h
      rw [ht, (injective_iff_map_eq_zero _).1 (hi y hy) Z h]
      rfl
    have hsur : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).1 hinj
    refine (injective_iff_map_eq_zero _).1 (hi y hy) X (hn _ fun T => ?_)
    obtain ⟨⟨Z, t⟩, rfl⟩ := hsur T
    have h2 : B (fderiv ℝ f y X) (fderiv ℝ f y Z) = 0 := hX Z
    rw [hL, map_add, map_smul, h2, hs _ (f y), h1, smul_zero, add_zero]
  · have h1 : ContDiffOn ℝ 2 (fderiv ℝ f) U' := hf.fderiv_of_isOpen hU' (by norm_num)
    have h2 : ContDiffOn ℝ 2
        (fun y => ((B.comp (fderiv ℝ f y)).flip.comp (fderiv ℝ f y)).flip) U' :=
      (ContinuousLinearMap.flipₗᵢ ℝ F F ℝ).contDiff.comp_contDiffOn
        (((ContinuousLinearMap.flipₗᵢ ℝ F E ℝ).contDiff.comp_contDiffOn
          (contDiffOn_const.clm_comp h1)).clm_comp h1)
    refine h2.congr fun y _ => ?_
    ext X Y
    simp [pullback]

end Chart


/-! ## Circles and the two kinds of quadrics -/

open Real

section Circle

variable [FiniteDimensional ℝ E] {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {a b : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The two partial derivatives of a map of the plane may be exchanged. -/
private theorem partials_swap {f : ℝ × ℝ → E} {s t : ℝ} (hf : ContDiffAt ℝ 3 f (s, t)) :
    deriv (fun r => deriv (fun q => f (q, r)) s) t =
      deriv (fun q => deriv (fun r => f (q, r)) t) s := by
  have hev : ∀ᶠ z in 𝓝 (s, t), DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) (s, t) :=
    (hf.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have c1 : Tendsto (fun r : ℝ => (s, r)) (𝓝 t) (𝓝 (s, t)) :=
    (Continuous.prodMk_right s).tendsto t
  have c2 : Tendsto (fun q : ℝ => (q, t)) (𝓝 s) (𝓝 (s, t)) :=
    (Continuous.prodMk_left t).tendsto s
  have e1 : (fun r => deriv (fun q => f (q, r)) s) =ᶠ[𝓝 t] fun r => fderiv ℝ f (s, r) (1, 0) := by
    filter_upwards [c1.eventually hev] with r hr
    exact (hr.hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s r))).deriv
  have e2 : (fun q => deriv (fun r => f (q, r)) t) =ᶠ[𝓝 s] fun q => fderiv ℝ f (q, t) (0, 1) := by
    filter_upwards [c2.eventually hev] with q hq
    exact (hq.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t q).prodMk (hasDerivAt_id t))).deriv
  have d1 : HasDerivAt (fun r => fderiv ℝ f (s, r)) (fderiv ℝ (fderiv ℝ f) (s, t) (0, 1)) t :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) t h2.hasFDerivAt
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have d2 : HasDerivAt (fun q => fderiv ℝ f (q, t)) (fderiv ℝ (fderiv ℝ f) (s, t) (1, 0)) s :=
    HasFDerivAt.comp_hasDerivAt (l := fderiv ℝ f) s h2.hasFDerivAt
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  rw [e1.deriv_eq, e2.deriv_eq, (d1.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))).deriv,
    (d2.clm_apply (hasDerivAt_const s ((0 : ℝ), (1 : ℝ)))).deriv]
  simpa using ((hf.of_le (by norm_num)).isSymmSndFDerivAt (n := 2) (by simp)).eq (0, 1) (1, 0)

/-- **The rim of a geodesic disc.** All geodesics of unit speed leave the point `p` in the
directions `cos θ · u + sin θ · v`, where `u` and `v` are orthogonal unit vectors. In a space of
constant curvature `K` the end points at the distance `r` move with `θ` at the speed `|s_K(r)|`. -/
theorem circle_speed (hg : IsMetric g U) {K : ℝ} (hK : HasConstCurv g U K)
    (h0 : (0 : ℝ) ∈ Ioo a b) {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ 3 f (univ ×ˢ Ioo a b))
    (hgeo : ∀ θ, IsGeodesic g U (fun r => f (θ, r)) (Ioo a b)) {p u v : E}
    (hp : ∀ θ, f (θ, 0) = p)
    (hv : ∀ θ, deriv (fun r => f (θ, r)) 0 = cos θ • u + sin θ • v)
    (huu : g p u u = 1) (hvv : g p v v = 1) (huv : g p u v = 0) {r : ℝ} (hr : r ∈ Ioo a b)
    (θ : ℝ) :
    g (f (θ, r)) (deriv (fun q => f (q, r)) θ) (deriv (fun q => f (q, r)) θ) = sK K r ^ 2 := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ Ioo a b) := isOpen_univ.prod isOpen_Ioo
  have hpU : p ∈ U := hp θ ▸ (hgeo θ).inside 0 h0
  have hvu : g p v u = 0 := by rw [hg.symm p hpU, huv]
  have hJ := jacobi_of_family hg isOpen_univ hf (fun s _ => hgeo s) (mem_univ θ)
  set J : ℝ → E := fun t => deriv (fun s => f (s, t)) θ with hJdef
  have hJ0 : J 0 = 0 := by simp [hJdef, hp]
  have hw : HasDerivAt (fun q => cos q • u + sin q • v) (-sin θ • u + cos θ • v) θ :=
    ((hasDerivAt_cos θ).smul_const u).add ((hasDerivAt_sin θ).smul_const v)
  have hD : Dt (Γ g) (fun r => f (θ, r)) J 0 = -sin θ • u + cos θ • v := by
    have h : deriv J 0 = deriv (fun q => deriv (fun r => f (q, r)) 0) θ :=
      partials_swap (hf.contDiffAt (hO.mem_nhds ⟨mem_univ θ, h0⟩))
    rw [Dt, hJ0, map_zero, add_zero, h]
    simp only [hv]
    exact hw.deriv
  have hcont : ContinuousOn (deriv fun r => f (θ, r)) (Ioo a b) := fun t ht =>
    ((hgeo θ).straight t ht).1.continuousAt.continuousWithinAt
  obtain ⟨P, hP0, hP, -⟩ := parallel_exists hg (hgeo θ).inside (hgeo θ).diff hcont h0
    (-sin θ • u + cos θ • v)
  have h1 : g (f (θ, 0)) (deriv (fun r => f (θ, r)) 0) (deriv (fun r => f (θ, r)) 0) = 1 := by
    rw [hv, hp]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, huu, hvv, huv, hvu]
    linear_combination cos_sq_add_sin_sq θ
  have hn : g (f (θ, 0)) (P 0) (deriv (fun r => f (θ, r)) 0) = 0 := by
    rw [hv, hp, hP0]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, huu, hvv, huv, hvu]
    ring
  have hPP : g (f (θ, r)) (P r) (P r) = 1 := by
    rw [parallel_product hg (hgeo θ).inside (hgeo θ).diff hP hP hr h0, hP0]
    simp only [hp, map_add, map_smul, add_apply,
      smul_apply, smul_eq_mul, huu, hvv, huv, hvu]
    linear_combination cos_sq_add_sin_sq θ
  have key := (jacobi_models hg hK h0 (hgeo θ) h1 hP hn).2.2 J hJ hJ0 (hD.trans hP0.symm) r hr
  change g (f (θ, r)) (J r) (J r) = _
  rw [key]
  simp only [map_smul, smul_apply, smul_eq_mul, hPP]
  ring

/-- **The length of a geodesic circle** of the radius `r` in a space of constant curvature `K` is
`2π |s_K(r)|`. -/
theorem circle_length (hg : IsMetric g U) {K : ℝ} (hK : HasConstCurv g U K)
    (h0 : (0 : ℝ) ∈ Ioo a b) {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ 3 f (univ ×ˢ Ioo a b))
    (hgeo : ∀ θ, IsGeodesic g U (fun r => f (θ, r)) (Ioo a b)) {p u v : E}
    (hp : ∀ θ, f (θ, 0) = p)
    (hv : ∀ θ, deriv (fun r => f (θ, r)) 0 = cos θ • u + sin θ • v)
    (huu : g p u u = 1) (hvv : g p v v = 1) (huv : g p u v = 0) {r : ℝ} (hr : r ∈ Ioo a b) :
    ∫ θ in (0 : ℝ)..(2 * π), √(g (f (θ, r)) (deriv (fun q => f (q, r)) θ)
      (deriv (fun q => f (q, r)) θ)) = 2 * π * |sK K r| := by
  simp only [circle_speed hg hK h0 hf hgeo hp hv huu hvv huv hr, sqrt_sq_eq_abs,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

end Circle

/-! ### The model functions for a radius -/

/-- `s_K` and `c_K` for `K = 1/R²`: a sine and a cosine of the angle `s/R`. -/
theorem sK_sphere {R : ℝ} (hR : 0 < R) (s : ℝ) :
    sK (1 / R ^ 2) s = R * sin (s / R) ∧ cK (1 / R ^ 2) s = cos (s / R) := by
  have h : 0 < 1 / R ^ 2 := by positivity
  have hq : √(1 / R ^ 2) = 1 / R := by
    rw [sqrt_div zero_le_one, sqrt_one, sqrt_sq hR.le]
  rw [sK, cK, ite_eq_left h, ite_eq_left h, hq]
  constructor
  · rw [one_div_mul_eq_div]; field_simp
  · rw [one_div_mul_eq_div]

/-- `s_K` and `c_K` for `K = -1/R²`: a hyperbolic sine and cosine of `s/R`. -/
theorem sK_hyperbolic {R : ℝ} (hR : 0 < R) (s : ℝ) :
    sK (-1 / R ^ 2) s = R * sinh (s / R) ∧ cK (-1 / R ^ 2) s = cosh (s / R) := by
  have h : -1 / R ^ 2 < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hq : √(-(-1 / R ^ 2)) = 1 / R := by
    rw [neg_div, neg_neg, sqrt_div zero_le_one, sqrt_one, sqrt_sq hR.le]
  rw [sK, cK, ite_eq_right h.not_gt, ite_eq_right h.not_gt, ite_eq_left h, ite_eq_left h, hq]
  constructor
  · rw [one_div_mul_eq_div]; field_simp
  · rw [one_div_mul_eq_div]

/-- `s_K` for `K = 1, 0, -1`. -/
theorem sK_three (r : ℝ) : sK 1 r = sin r ∧ sK 0 r = r ∧ sK (-1) r = sinh r := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [sK]

section Quadric

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
  {g' : F → F →L[ℝ] F →L[ℝ] ℝ} {U' : Set F} {f : F → E} {c : ℝ → F} {a b : ℝ}

/-- **The great circles** are the geodesics of the sphere `B(x, x) = R²`. -/
theorem sphere_geodesic (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0) {R : ℝ}
    (hR : 0 < R) (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) univ f) (hq : ∀ z ∈ U', B (f z) (f z) = R ^ 2)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hc : IsGeodesic g' U' c (Ioo a b))
    (h1 : g' (c 0) (deriv c 0) (deriv c 0) = 1) : ∀ s ∈ Ioo a b,
    f (c s) = cos (s / R) • f (c 0) + (R * sin (s / R)) • deriv (fun s => f (c s)) 0 := by
  intro s h
  have := quadric_geodesic hs hn (by positivity) hdim hg' hf hq h0 hc s h
  rwa [h1, (sK_sphere hR s).1, (sK_sphere hR s).2] at this

/-- **The geodesics of the shell** `B(x, x) = -R²`. -/
theorem shell_geodesic (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0) {R : ℝ}
    (hR : 0 < R) (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 1) (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) univ f) (hq : ∀ z ∈ U', B (f z) (f z) = -R ^ 2)
    (h0 : (0 : ℝ) ∈ Ioo a b) (hc : IsGeodesic g' U' c (Ioo a b))
    (h1 : g' (c 0) (deriv c 0) (deriv c 0) = 1) : ∀ s ∈ Ioo a b,
    f (c s) = cosh (s / R) • f (c 0) + (R * sinh (s / R)) • deriv (fun s => f (c s)) 0 := by
  intro s h
  have := quadric_geodesic hs hn (by simpa using hR.ne') hdim hg' hf hq h0 hc s h
  rwa [h1, div_neg, ← neg_div, (sK_hyperbolic hR s).1, (sK_hyperbolic hR s).2] at this

end Quadric

end Riemann
