import Mathlib

/-!
# Stokes' theorem on a manifold with boundary

The manifolds are those of Mathlib: `M` has charts in the half-space `0 ≤ x₀` of `ℝⁿ⁺¹` (or in the
whole space, if it has no boundary), with smooth changes of charts. Mathlib has the exterior
derivative of a form on a normed space, the divergence theorem on a box and the change of variables
in an integral, but not forms on a manifold, their integrals or the theorem. Here they are built, in
the order of the lesson.

* **Forms** (`Form`): an alternating form on every tangent space; `loc α c` is the expression of `α`
  in the chart at `c`. Two expressions differ by the pullback along the change of charts
  (`loc_change`), and so the exterior derivative (`d`) is the usual one in every chart (`loc_d`),
  and `d (d α) = 0` (`d_d`).
* **Orientation** (`Orients`): the sign of a form of the top degree without zeros. A continuous form
  without zeros is one (`Orients.of_continuous`), and so is an atlas whose changes of charts have
  positive Jacobian determinants (`Orients.of_atlas`).
* **The integral** (`Pieces.integral`): finitely many charts and a smooth partition of unity on a
  compact set (`Pieces`), which always exist (`pieces_exist`). A form supported in two charts has
  the same integral in both (`chartInt_change`), and the whole integral does not depend on the
  choice (`integral_unique`).
* **Stokes' theorem** (`stokes`): `∫_M dα = ∫_∂M α` for every form of the class `C¹` with a compact
  support, where `∂M` has the orientation "outward direction first" (`outward`, `Pieces.boundary`).
  Without a boundary the integral is zero (`stokes_closed`), and over `∂M` the integral of a
  derivative is zero (`boundary_twice`). In a chart it is the divergence theorem on a large box
  (`box`, `region`).
-/

open Set Function MeasureTheory Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Stokes

/-! ## Forms on a manifold and the exterior derivative -/

section Forms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {k : ℕ}

/-- A differential form of degree `k` on the manifold `M`: at every point an alternating form on the
tangent space. -/
abbrev Form (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    (k : ℕ) := ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ

variable [IsManifold I 1 M]

/-- The form `α` at the point `x`, on vectors written in the coordinates of the chart at `c`. -/
def inChart (α : Form I M k) (c x : M) : E [⋀^Fin k]→L[ℝ] ℝ :=
  (show E [⋀^Fin k]→L[ℝ] ℝ from α x).compContinuousLinearMap (tangentCoordChange I c x x)

/-- The form `α` in the chart at `c`: a form on the piece `(extChartAt I c).target` of the space of
the coordinates. -/
def loc (α : Form I M k) (c : M) (y : E) : E [⋀^Fin k]→L[ℝ] ℝ :=
  inChart α c ((extChartAt I c).symm y)

/-- A form is of the class `C^r` if its expression in every chart is. -/
def Smooth (r : WithTop ℕ∞) (α : Form I M k) : Prop :=
  ∀ c : M, ContDiffOn ℝ r (loc α c) (extChartAt I c).target

/-- The exterior derivative of a form on a manifold, computed at `x` in the chart at `x`. -/
def d (α : Form I M k) : Form I M (k + 1) := fun x =>
  show E [⋀^Fin (k + 1)]→L[ℝ] ℝ from extDerivWithin (loc α x) (range I) (extChartAt I x x)

/-- **A form in two charts**: the expressions differ by the pullback along the change of charts. -/
theorem loc_change (α : Form I M k) {c c' : M} {y : E} (hy : y ∈ (extChartAt I c).target)
    (hy' : (extChartAt I c).symm y ∈ (extChartAt I c').source) :
    loc α c y = (loc α c' (extChartAt I c' ((extChartAt I c).symm y))).compContinuousLinearMap
      (fderivWithin ℝ (extChartAt I c' ∘ (extChartAt I c).symm) (range I) y) := by
  have hzc : (extChartAt I c).symm y ∈ (extChartAt I c).source := (extChartAt I c).map_target hy
  have e1 : extChartAt I c ((extChartAt I c).symm y) = y := (extChartAt I c).right_inv hy
  have e2 : (extChartAt I c').symm (extChartAt I c' ((extChartAt I c).symm y))
      = (extChartAt I c).symm y := (extChartAt I c').left_inv hy'
  have e3 : fderivWithin ℝ (extChartAt I c' ∘ (extChartAt I c).symm) (range I) y
      = tangentCoordChange I c c' ((extChartAt I c).symm y) := by
    rw [tangentCoordChange_def, e1]
  rw [e3]
  unfold loc
  rw [e2]
  ext v
  exact (congrArg (show E [⋀^Fin k]→L[ℝ] ℝ from α ((extChartAt I c).symm y)) (funext fun i =>
    tangentCoordChange_comp ⟨⟨hzc, hy'⟩, mem_extChartAt_source (I := I) _⟩)).symm

omit [IsManifold I 1 M] in
theorem target_mem {c : M} {y : E} (hy : y ∈ (extChartAt I c).target) :
    (extChartAt I c).target ∈ 𝓝[range I] y := extChartAt_target_mem_nhdsWithin_of_mem hy

omit [IsManifold I 1 M] in
theorem mem_range {c : M} {y : E} (hy : y ∈ (extChartAt I c).target) : y ∈ range I :=
  extChartAt_target_subset_range c hy

/-- **The exterior derivative does not depend on the chart**: in every chart it is Mathlib's
exterior derivative of the expression of the form in this chart. -/
theorem loc_d [IsManifold I 2 M] {α : Form I M k} (hα : Smooth 1 α) {c : M} {y : E}
    (hy : y ∈ (extChartAt I c).target) :
    loc (d α) c y = extDerivWithin (loc α c) (range I) y := by
  have hzc : (extChartAt I c).symm y ∈ (extChartAt I c).source := (extChartAt I c).map_target hy
  have e1 : extChartAt I c ((extChartAt I c).symm y) = y := (extChartAt I c).right_inv hy
  generalize hz : (extChartAt I c).symm y = z at *
  have hzz : z ∈ (extChartAt I z).source := mem_extChartAt_source z
  have hyz : y ∈ ((extChartAt I c).symm ≫ extChartAt I z).source := by
    refine ⟨hy, ?_⟩
    show (extChartAt I c).symm y ∈ (extChartAt I z).source
    rw [hz]; exact hzz
  have hτ : ContDiffWithinAt ℝ 2 (extChartAt I z ∘ (extChartAt I c).symm) (range I) y :=
    contDiffWithinAt_ext_coord_change z c hyz
  have hev : loc α c =ᶠ[𝓝[range I] y] fun y' =>
      (loc α z ((extChartAt I z ∘ (extChartAt I c).symm) y')).compContinuousLinearMap
        (fderivWithin ℝ (extChartAt I z ∘ (extChartAt I c).symm) (range I) y') := by
    have hcont : ContinuousWithinAt (extChartAt I c).symm (range I) y :=
      (continuousOn_extChartAt_symm c y hy).mono_of_mem_nhdsWithin (target_mem hy)
    have h2 : (extChartAt I c).symm ⁻¹' (extChartAt I z).source ∈ 𝓝[range I] y :=
      hcont (by rw [hz]; exact (isOpen_extChartAt_source z).mem_nhds hzz)
    filter_upwards [target_mem hy, h2] with y' h1 h2
    exact loc_change α h1 h2
  have hzt : extChartAt I z z ∈ (extChartAt I z).target := mem_extChartAt_target z
  have hdiff : DifferentiableWithinAt ℝ (loc α z) (range I)
      ((extChartAt I z ∘ (extChartAt I c).symm) y) := by
    rw [comp_apply, hz]
    exact ((hα z _ hzt).differentiableWithinAt one_ne_zero).mono_of_mem_nhdsWithin (target_mem hzt)
  rw [hev.extDerivWithin_eq (loc_change α hy (by rw [hz]; exact hzz)),
    extDerivWithin_pullback (r := 2) hdiff hτ (by simp) I.uniqueDiffOn
      (I.range_subset_closure_interior (mem_range hy)) (mem_range hy)
      (fun y' _ => mem_range_self _)]
  have e3 : fderivWithin ℝ (extChartAt I z ∘ (extChartAt I c).symm) (range I) y
      = tangentCoordChange I c z z := by
    rw [tangentCoordChange_def, e1]
  rw [e3, comp_apply, hz]
  unfold loc
  rw [hz]
  rfl

end Forms

/-! ## Stokes' formula on a box and in a half-space -/

/-- The space of the coordinates. -/
abbrev Coords (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The coordinate vectors. -/
def e {n : ℕ} (i : Fin n) : Coords n := EuclideanSpace.single i 1

/-- The point with the given coordinates. -/
def pt {n : ℕ} : (Fin n → ℝ) →L[ℝ] Coords n :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] Coords n)

theorem pt_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : pt x i = x i := rfl

theorem pt_single {n : ℕ} (i : Fin n) : pt (Pi.single i 1) = e i := rfl

theorem pt_preserving (n : ℕ) : MeasurePreserving (pt : (Fin n → ℝ) → Coords n) :=
  PiLp.volume_preserving_toLp (Fin n)

theorem pt_embedding (n : ℕ) : MeasurableEmbedding (pt : (Fin n → ℝ) → Coords n) :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.measurableEmbedding

theorem continuous_eval {n k : ℕ} (v : Fin k → Coords n) :
    Continuous fun η : Coords n [⋀^Fin k]→L[ℝ] ℝ => η v :=
  (ContinuousAlternatingMap.apply ℝ (Coords n) ℝ v).continuous

/-- **Stokes' formula on a box**, from Mathlib's divergence theorem. The two faces across the
coordinate `i` count with the sign `(-1)^i`. -/
theorem box {n : ℕ} {η : Coords (n + 1) → Coords (n + 1) [⋀^Fin n]→L[ℝ] ℝ}
    {R : Set (Coords (n + 1))} (hRu : UniqueDiffOn ℝ R) (hη : ContDiffOn ℝ 1 η R)
    {a b : Fin (n + 1) → ℝ} (hab : a ≤ b) (hbox : MapsTo pt (Icc a b) R)
    (hint : ∀ x ∈ pi univ (fun i => Ioo (a i) (b i)), R ∈ 𝓝 (pt x)) :
    ∫ x in Icc a b, extDerivWithin η R (pt x) e
      = ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) *
          ((∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              η (pt (i.insertNth (b i) y)) (i.removeNth e))
            - ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
              η (pt (i.insertNth (a i) y)) (i.removeNth e)) := by
  have key : ∀ x : Fin (n + 1) → ℝ, ∑ i : Fin (n + 1), ((-1 : ℝ) ^ (i : ℕ) •
      ((ContinuousAlternatingMap.apply ℝ (Coords (n + 1)) ℝ (i.removeNth e)) ∘L
        (fderivWithin ℝ η R (pt x)) ∘L pt)) (Pi.single i 1)
      = extDerivWithin η R (pt x) e := by
    intro x
    rw [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pt_single, zsmul_eq_mul]
  have hcont : ContinuousOn (fun x => extDerivWithin η R (pt x) e) (Icc a b) := by
    simp only [← key]
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h1 : ContinuousOn (fun x : Fin (n + 1) → ℝ => fderivWithin ℝ η R (pt x)) (Icc a b) :=
      (hη.continuousOn_fderivWithin hRu le_rfl).comp pt.continuous.continuousOn hbox
    have h2 : ContinuousOn (fun x : Fin (n + 1) → ℝ => fderivWithin ℝ η R (pt x)
        (pt (Pi.single i 1))) (Icc a b) := h1.clm_apply continuousOn_const
    exact ((continuous_eval (i.removeNth e)).comp_continuousOn h2).const_smul ((-1 : ℝ) ^ (i : ℕ))
  have main := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i x => (-1 : ℝ) ^ (i : ℕ) * η (pt x) (i.removeNth e))
    (fun i x => (-1 : ℝ) ^ (i : ℕ) •
      ((ContinuousAlternatingMap.apply ℝ (Coords (n + 1)) ℝ (i.removeNth e)) ∘L
        (fderivWithin ℝ η R (pt x)) ∘L pt)) ∅ countable_empty
    (fun i => by
      have h1 : ContinuousOn (fun x : Fin (n + 1) → ℝ => η (pt x)) (Icc a b) :=
        hη.continuousOn.comp pt.continuous.continuousOn hbox
      exact continuousOn_const.mul ((continuous_eval (i.removeNth e)).comp_continuousOn h1))
    (fun x hx i => by
      have hR := hint x hx.1
      have h1 : HasFDerivAt η (fderivWithin ℝ η R (pt x)) (pt x) :=
        ((hη.differentiableOn one_ne_zero _ (mem_of_mem_nhds hR)).hasFDerivWithinAt).hasFDerivAt hR
      have h2 := ((ContinuousAlternatingMap.apply ℝ (Coords (n + 1)) ℝ
        (i.removeNth e)).hasFDerivAt.comp x (h1.comp x pt.hasFDerivAt))
      exact h2.const_smul ((-1 : ℝ) ^ (i : ℕ)))
    (by simp only [key]; exact hcont.integrableOn_compact isCompact_Icc)
  simp only [key] at main
  rw [main]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sub, integral_const_mul, integral_const_mul]

/-- Outside a closed set where a form lives its derivative vanishes. -/
theorem extDerivWithin_off {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {η : E → E [⋀^Fin k]→L[ℝ] ℝ} {R L : Set E} (hL : IsClosed L) (h0 : ∀ x ∉ L, η x = 0) {x : E}
    (hx : x ∉ L) : extDerivWithin η R x = 0 := by
  have h1 : η =ᶠ[𝓝[R] x] fun _ => 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hL.isOpen_compl.mem_nhds hx)] with y hy
    exact h0 y hy
  have h2 : fderivWithin ℝ η R x = 0 := by
    rw [h1.fderivWithin_eq (h0 x hx)]
    simp
  rw [extDerivWithin, h2]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)

/-- The box lemma for a form that vanishes outside a ball of radius `r`, in a region `R` which
inside this ball is given by `lo ≤ x 0`: only the face `x 0 = lo` contributes, with the sign minus.
-/
theorem region {n : ℕ} {η : Coords (n + 1) → Coords (n + 1) [⋀^Fin n]→L[ℝ] ℝ}
    {R : Set (Coords (n + 1))} (hRu : UniqueDiffOn ℝ R) (hRm : MeasurableSet R)
    (hη : ContDiffOn ℝ 1 η R) {L : Set (Coords (n + 1))} (hL : IsClosed L)
    (h0 : ∀ x ∉ L, η x = 0) {r lo : ℝ} (hr : ∀ x ∈ L, ∀ i, |x i| < r) (hlo : -r ≤ lo)
    (hlo' : lo ≤ r)
    (hR : ∀ x : Coords (n + 1), (∀ i, |x i| ≤ r) → (x ∈ R ↔ lo ≤ x 0)) :
    ∫ x in R, extDerivWithin η R x e
      = - ∫ y : Fin n → ℝ, η (pt (Fin.cons lo y)) (fun i => e i.succ) := by
  have hd : ∀ x ∉ L, extDerivWithin η R x = 0 := fun x hx => extDerivWithin_off hL h0 hx
  have hbig : ∀ x : Coords (n + 1), ∀ i, r ≤ |x i| → x ∉ L := fun x i h hx =>
    absurd (hr x hx i) (not_lt.2 h)
  set a : Fin (n + 1) → ℝ := Fin.cons lo fun _ => -r with ha
  set b : Fin (n + 1) → ℝ := fun _ => r with hb
  have hab : a ≤ b := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ha, hb] using hlo'
    · simp only [ha, hb, Fin.cons_succ]; linarith
  have habs : ∀ x ∈ Icc a b, ∀ i, |x i| ≤ r := by
    intro x hx i
    refine abs_le.2 ⟨?_, hx.2 i⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · have := hx.1 0
      simp only [ha, Fin.cons_zero] at this; linarith
    · have := hx.1 j.succ
      simpa only [ha, Fin.cons_succ] using this
  have hbox : MapsTo pt (Icc a b) R := by
    intro x hx
    refine (hR (pt x) (habs x hx)).2 ?_
    have h1 : a 0 ≤ x 0 := hx.1 0
    rw [ha, Fin.cons_zero] at h1
    exact h1
  have hint : ∀ x ∈ pi univ (fun i => Ioo (a i) (b i)), R ∈ 𝓝 (pt x) := by
    intro x hx
    have h1 : ∀ i, |x i| < r := by
      intro i
      refine abs_lt.2 ⟨?_, (hx i (mem_univ i)).2⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · have := (hx 0 (mem_univ _)).1
        simp only [ha, Fin.cons_zero] at this; linarith
      · have := (hx j.succ (mem_univ _)).1
        simpa only [ha, Fin.cons_succ] using this
    have h2 : lo < x 0 := by
      have := (hx 0 (mem_univ _)).1
      simpa only [ha, Fin.cons_zero] using this
    have h3 : ∀ᶠ z : Coords (n + 1) in 𝓝 (pt x), (∀ i, |z i| < r) ∧ lo < z 0 := by
      refine (eventually_all.2 fun i => ?_).and ?_
      · have hc : Continuous fun z : Coords (n + 1) => |z i| := by fun_prop
        exact hc.continuousAt.eventually_lt continuousAt_const (h1 i)
      · have hc : Continuous fun z : Coords (n + 1) => z 0 := by fun_prop
        exact continuousAt_const.eventually_lt hc.continuousAt h2
    filter_upwards [h3] with z hz
    exact (hR z fun i => (hz.1 i).le).2 hz.2.le
  -- the integral over the region is the integral over the box
  have e1 : ∫ x in R, extDerivWithin η R x e = ∫ x in Icc a b, extDerivWithin η R (pt x) e := by
    rw [← (pt_preserving (n + 1)).setIntegral_preimage_emb (pt_embedding (n + 1))
      (fun x => extDerivWithin η R x e) R]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      ((pt_embedding (n + 1)).measurable hRm) hbox ?_)
    rintro x ⟨hxR, hxb⟩
    have hx : ∃ i, r ≤ |pt x i| := by
      by_contra hcon
      push Not at hcon
      refine hxb ⟨fun i => ?_, fun i => (le_abs_self _).trans (hcon i).le⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · have h1 : lo ≤ x 0 := (hR (pt x) fun i => (hcon i).le).1 hxR
        rw [ha, Fin.cons_zero]
        exact h1
      · have h1 : -r ≤ x j.succ := (abs_lt.1 (hcon j.succ)).1.le
        rw [ha, Fin.cons_succ]
        exact h1
    obtain ⟨i, hi⟩ := hx
    simp only [hd _ (hbig _ i hi)]
    rfl
  -- only the back face of the first coordinate is left
  have hz : ∀ x : Fin (n + 1) → ℝ, ∀ i, r ≤ |x i| → η (pt x) = 0 := fun x i h =>
    h0 _ (hbig _ i h)
  rw [e1, box hRu hη hab hbox hint, Fin.sum_univ_succ]
  have e2 : ∀ j : Fin n, (-1 : ℝ) ^ ((j.succ : Fin (n + 1)) : ℕ) *
      ((∫ y in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
          η (pt (j.succ.insertNth (b j.succ) y)) (j.succ.removeNth e))
        - ∫ y in Icc (a ∘ j.succ.succAbove) (b ∘ j.succ.succAbove),
          η (pt (j.succ.insertNth (a j.succ) y)) (j.succ.removeNth e)) = 0 := by
    intro j
    have h1 : ∀ y : Fin n → ℝ, η (pt (j.succ.insertNth (b j.succ) y)) = 0 := fun y =>
      hz _ j.succ (by simp [hb, le_abs_self])
    have h2 : ∀ y : Fin n → ℝ, η (pt (j.succ.insertNth (a j.succ) y)) = 0 := fun y =>
      hz _ j.succ (by simp [ha, le_abs_self])
    simp [h1, h2]
  rw [Finset.sum_eq_zero fun j _ => e2 j, add_zero]
  have h1 : ∀ y : Fin n → ℝ, η (pt ((0 : Fin (n + 1)).insertNth (b 0) y)) = 0 := fun y =>
    hz _ 0 (by simp [hb, le_abs_self])
  have h2 : ∫ y in Icc (a ∘ (0 : Fin (n + 1)).succAbove) (b ∘ (0 : Fin (n + 1)).succAbove),
      η (pt ((0 : Fin (n + 1)).insertNth (a 0) y)) ((0 : Fin (n + 1)).removeNth e)
      = ∫ y : Fin n → ℝ, η (pt (Fin.cons lo y)) (fun i => e i.succ) := by
    have h3 : ∀ y : Fin n → ℝ, η (pt ((0 : Fin (n + 1)).insertNth (a 0) y))
        ((0 : Fin (n + 1)).removeNth e) = η (pt (Fin.cons lo y)) (fun i => e i.succ) := by
      intro y
      rw [Fin.insertNth_zero']
      simp only [ha, Fin.cons_zero]
      rfl
    simp only [h3]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have h4 : ∃ j, r ≤ |y j| := by
      by_contra hcon
      push Not at hcon
      refine hy ⟨fun j => ?_, fun j => ?_⟩
      · simpa [ha, Fin.succAbove_zero] using (abs_lt.1 (hcon j)).1.le
      · simpa [hb] using (abs_lt.1 (hcon j)).2.le
    obtain ⟨j, hj⟩ := h4
    rw [hz _ j.succ (by simpa using hj)]
    rfl
  have h3 : ∫ y in Icc (a ∘ (0 : Fin (n + 1)).succAbove) (b ∘ (0 : Fin (n + 1)).succAbove),
      η (pt ((0 : Fin (n + 1)).insertNth (b 0) y)) ((0 : Fin (n + 1)).removeNth e) = 0 := by
    simp only [h1]
    exact integral_zero _ _
  rw [h2, h3]
  simp

/-! ## Orientation, and the integral in one chart -/

/-- A form of the top degree is multiplied by the determinant of the map along which it is pulled
back. -/
theorem top_comp {n : ℕ} (η : Coords n [⋀^Fin n]→L[ℝ] ℝ) (A : Coords n →L[ℝ] Coords n) :
    η.compContinuousLinearMap A e = A.det * η e := by
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  have hbe : (⇑b : Fin n → Coords n) = e := by
    funext i
    simp [hb, e]
  have h1 : ∀ v : Fin n → Coords n, η v = η e * b.det v := by
    intro v
    have h2 := congrArg (fun g : (Coords n) [⋀^Fin n]→ₗ[ℝ] ℝ => g v)
      (AlternatingMap.eq_smul_basis_det b η.toAlternatingMap)
    simpa [hbe] using h2
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, h1]
  have h3 : b.det (fun i => (A : Coords n →ₗ[ℝ] Coords n) (b i))
      = LinearMap.det (A : Coords n →ₗ[ℝ] Coords n) := by
    have := b.det_comp (A : Coords n →ₗ[ℝ] Coords n) b
    rw [b.det_self, mul_one] at this
    exact this
  rw [hbe] at h3
  have h4 : b.det (⇑A ∘ e) = A.det := h3
  rw [h4, mul_comm]

section Integral

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {I : ModelWithCorners ℝ (Coords (n + 1)) H} [IsManifold I 1 M]

/-- An orientation of `M`, given by a form `Ω` of the top degree without zeros. Only the sign of `Ω`
on the coordinate vectors of a chart counts, and it is locally constant. -/
structure Orients (Ω : Form I M (n + 1)) : Prop where
  ne_zero : ∀ x, Ω x ≠ 0
  locally_const : ∀ c : M,
    ContinuousOn (fun y => SignType.sign (loc Ω c y e)) (extChartAt I c).target

/-- The sign of the orientation `Ω` on the coordinate vectors of the chart at `c`. -/
def sgn (Ω : Form I M (n + 1)) (c : M) (y : Coords (n + 1)) : ℝ := (SignType.sign (loc Ω c y e) : ℝ)

/-- The integral of `f α` over the chart at `c`. -/
def chartInt (Ω : Form I M (n + 1)) (f : M → ℝ) (α : Form I M (n + 1)) (c : M) : ℝ :=
  ∫ y in (extChartAt I c).target, f ((extChartAt I c).symm y) * (sgn Ω c y * loc α c y e)

omit [IsManifold I 1 M] in
theorem measurable_target (c : M) : MeasurableSet (extChartAt I c).target := by
  rw [extChartAt_target]
  exact (((chartAt H c).open_target.preimage I.continuous_symm).measurableSet).inter
    I.isClosed_range.measurableSet

omit [IsManifold I 1 M] in
theorem measurable_overlap (c c' : M) :
    MeasurableSet ((extChartAt I c).symm ≫ extChartAt I c').source := by
  have h : ((extChartAt I c).symm ≫ extChartAt I c').source
      = I '' ((chartAt H c).symm ≫ₕ chartAt H c').source := I.extendCoordChange_source
  rw [h, I.image_eq]
  have h1 := ((chartAt H c).symm ≫ₕ chartAt H c').open_source.preimage I.continuous_symm
  exact h1.measurableSet.inter I.isClosed_range.measurableSet

theorem loc_zero {k : ℕ} {α : Form I M k} {c : M} {y : Coords (n + 1)}
    (h : α ((extChartAt I c).symm y) = 0) : loc α c y = 0 := by
  unfold loc inChart
  rw [h]
  rfl

/-- **The integral does not depend on the chart**: if `f α` vanishes outside the common part of two
charts, both give the same number. The form brings the determinant of the change of charts, the
integral its absolute value, and the sign of the orientation makes up the difference. -/
theorem chartInt_change (Ω : Form I M (n + 1)) {f : M → ℝ} {α : Form I M (n + 1)} {c c' : M}
    (h0 : ∀ x, x ∉ (extChartAt I c).source ∩ (extChartAt I c').source → f x = 0 ∨ α x = 0) :
    chartInt Ω f α c = chartInt Ω f α c' := by
  set A := ((extChartAt I c).symm ≫ extChartAt I c').source with hA
  set τ := extChartAt I c' ∘ (extChartAt I c).symm with hτ
  have hAt : A ⊆ (extChartAt I c).target := fun y hy => hy.1
  have hAs : ∀ y ∈ A, (extChartAt I c).symm y ∈ (extChartAt I c').source := fun y hy => hy.2
  have hzero : ∀ (c₀ : M) (y : Coords (n + 1)),
      (f ((extChartAt I c₀).symm y) = 0 ∨ α ((extChartAt I c₀).symm y) = 0) →
      f ((extChartAt I c₀).symm y) * (sgn Ω c₀ y * loc α c₀ y e) = 0 := by
    rintro c₀ y (h | h)
    · rw [h, zero_mul]
    · rw [loc_zero h]; simp
  have e1 : chartInt Ω f α c
      = ∫ y in A, f ((extChartAt I c).symm y) * (sgn Ω c y * loc α c y e) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurable_target c) hAt ?_
    rintro y ⟨hy, hyA⟩
    refine hzero c y (h0 _ fun h => hyA ⟨hy, h.2⟩)
  have e2 : chartInt Ω f α c'
      = ∫ y in τ '' A, f ((extChartAt I c').symm y) * (sgn Ω c' y * loc α c' y e) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurable_target c') ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact (extChartAt I c').map_source (hAs y hy)
    · rintro y ⟨hy, hyA⟩
      refine hzero c' y (h0 _ fun h =>
        hyA ⟨extChartAt I c ((extChartAt I c').symm y), ⟨?_, ?_⟩, ?_⟩)
      · exact (extChartAt I c).map_source h.1
      · show (extChartAt I c).symm (extChartAt I c ((extChartAt I c').symm y))
          ∈ (extChartAt I c').source
        rw [(extChartAt I c).left_inv h.1]; exact h.2
      · show extChartAt I c' ((extChartAt I c).symm (extChartAt I c ((extChartAt I c').symm y))) = y
        rw [(extChartAt I c).left_inv h.1, (extChartAt I c').right_inv hy]
  have hder : ∀ y ∈ A, HasFDerivWithinAt τ (fderivWithin ℝ τ (range I) y) A y := by
    intro y hy
    have h1 := hasFDerivWithinAt_tangentCoordChange (I := I) (x := c) (y := c')
      (z := (extChartAt I c).symm y) ⟨(extChartAt I c).map_target hy.1, hy.2⟩
    rw [(extChartAt I c).right_inv hy.1] at h1
    have h2 : HasFDerivWithinAt τ (fderivWithin ℝ τ (range I) y) (range I) y :=
      h1.differentiableWithinAt.hasFDerivWithinAt
    exact h2.mono fun y' hy' => mem_range hy'.1
  have hinj : InjOn τ A := ((extChartAt I c).symm ≫ extChartAt I c').injOn
  rw [e1, e2, integral_image_eq_integral_abs_det_fderiv_smul volume (measurable_overlap c c') hder
    hinj]
  refine setIntegral_congr_fun (measurable_overlap c c') fun y hy => ?_
  have h1 : (extChartAt I c').symm (τ y) = (extChartAt I c).symm y :=
    (extChartAt I c').left_inv hy.2
  have h2 : ∀ β : Form I M (n + 1), loc β c y e
      = (fderivWithin ℝ τ (range I) y).det * loc β c' (τ y) e := by
    intro β
    rw [loc_change β hy.1 hy.2, top_comp]
    rfl
  simp only [h1, h2, sgn, smul_eq_mul, sign_mul, SignType.coe_mul]
  rw [← sign_mul_self ((fderivWithin ℝ τ (range I) y).det)]
  ring

end Integral

/-! ## Products with functions, sums and supports -/

section Algebra

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {k : ℕ} [IsManifold I 1 M]

/-- The product of a function and a form. -/
def times (f : M → ℝ) (α : Form I M k) : Form I M k := fun x => f x • α x

theorem loc_times (f : M → ℝ) (α : Form I M k) (c : M) (y : E) :
    loc (times f α) c y = f ((extChartAt I c).symm y) • loc α c y := by
  ext v
  rfl

theorem loc_sum {ι : Type*} (s : Finset ι) (α : ι → Form I M k) (c : M) (y : E) :
    loc (fun x => ∑ i ∈ s, α i x) c y = ∑ i ∈ s, loc (α i) c y := by
  classical
  induction s using Finset.induction_on with
  | empty => ext v; simp [loc, inChart]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, ← ih]
    ext v
    simp only [loc, inChart, Finset.sum_insert hi]
    rfl

omit [IsManifold I 1 M] in
/-- A smooth function in a chart. -/
theorem smooth_in_chart [IsManifold I ∞ M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (c : M) :
    ContDiffOn ℝ ∞ (fun y => f ((extChartAt I c).symm y)) (extChartAt I c).target := by
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f ∘ (extChartAt I c).symm) (extChartAt I c).target :=
    hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm c)
  exact contMDiffOn_iff_contDiffOn.1 h1

theorem smooth_times [IsManifold I ∞ M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {α : Form I M k} (hα : Smooth 1 α) : Smooth 1 (times f α) := by
  intro c
  have h1 : loc (times f α) c = fun y => f ((extChartAt I c).symm y) • loc α c y :=
    funext fun y => loc_times f α c y
  rw [h1]
  exact ((smooth_in_chart hf c).of_le (by exact_mod_cast le_top)).smul (hα c)

omit [IsManifold I 1 M] in
theorem uniqueDiffOn_target (c : M) : UniqueDiffOn ℝ (extChartAt I c).target :=
  uniqueDiffOn_extChartAt_target c

/-- The derivative of a form of the class `C¹` is continuous in every chart. -/
theorem continuousOn_d [IsManifold I 2 M] {α : Form I M k} (hα : Smooth 1 α) (c : M) :
    ContinuousOn (loc (d α) c) (extChartAt I c).target := by
  have h1 : ContinuousOn (fun y => fderivWithin ℝ (loc α c) (range I) y)
      (extChartAt I c).target := by
    have h2 := (hα c).continuousOn_fderivWithin (uniqueDiffOn_target c) le_rfl
    refine h2.congr fun y hy => ?_
    exact fderivWithin_of_mem_nhdsWithin (target_mem hy) (I.uniqueDiffOn y (mem_range hy))
      (((hα c) y hy).differentiableWithinAt one_ne_zero)
  have h3 : ContinuousOn (fun y => extDerivWithin (loc α c) (range I) y) (extChartAt I c).target :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).continuous.comp_continuousOn h1
  exact h3.congr fun y hy => loc_d hα hy

theorem d_sum [IsManifold I 2 M] {ι : Type*} (s : Finset ι) {α : ι → Form I M k}
    (hα : ∀ i, Smooth 1 (α i)) (x : M) :
    d (fun x => ∑ i ∈ s, α i x) x = ∑ i ∈ s, d (α i) x := by
  have hx : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have h1 : loc (fun x => ∑ i ∈ s, α i x) x = fun y => ∑ i ∈ s, loc (α i) x y :=
    funext fun y => loc_sum s α x y
  have h2 : fderivWithin ℝ (fun y => ∑ i ∈ s, loc (α i) x y) (range I) (extChartAt I x x)
      = ∑ i ∈ s, fderivWithin ℝ (loc (α i) x) (range I) (extChartAt I x x) :=
    fderivWithin_fun_sum (I.uniqueDiffOn _ (mem_range hx)) fun i _ =>
      ((hα i x _ hx).differentiableWithinAt one_ne_zero).mono_of_mem_nhdsWithin (target_mem hx)
  show extDerivWithin (loc (fun x => ∑ i ∈ s, α i x) x) (range I) (extChartAt I x x) = _
  rw [h1, extDerivWithin, h2]
  exact map_sum (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ) _ _

/-- Outside a closed set where the form lives, its derivative is zero too. -/
theorem d_zero [IsManifold I 2 M] {α : Form I M k} {K : Set M} (hK : IsClosed K)
    (h0 : ∀ x ∉ K, α x = 0) {x : M} (hx : x ∉ K) : d α x = 0 := by
  have hxt : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have h1 : loc α x =ᶠ[𝓝[range I] (extChartAt I x x)] fun _ => 0 := by
    have hcont : ContinuousWithinAt (extChartAt I x).symm (range I) (extChartAt I x x) :=
      (continuousOn_extChartAt_symm x _ hxt).mono_of_mem_nhdsWithin (target_mem hxt)
    have h2 : (extChartAt I x).symm ⁻¹' Kᶜ ∈ 𝓝[range I] (extChartAt I x x) :=
      hcont (by rw [extChartAt_to_inv]; exact hK.isOpen_compl.mem_nhds hx)
    filter_upwards [h2] with y hy
    show inChart α x ((extChartAt I x).symm y) = 0
    unfold inChart
    rw [h0 _ hy]
    rfl
  have h3 : loc α x (extChartAt I x x) = 0 := by
    show inChart α x ((extChartAt I x).symm (extChartAt I x x)) = 0
    unfold inChart
    rw [extChartAt_to_inv, h0 x hx]
    rfl
  have h4 : fderivWithin ℝ (loc α x) (range I) (extChartAt I x x) = 0 := by
    rw [h1.fderivWithin_eq h3]
    simp
  show extDerivWithin (loc α x) (range I) (extChartAt I x x) = 0
  rw [extDerivWithin, h4]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ)

end Algebra

/-! ## Stokes' theorem in one chart -/

section Boundary

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {I : ModelWithCorners ℝ (Coords (n + 1)) H}

/-- The point `(0, y₁, …, yₙ)` of the wall `x₀ = 0`. -/
def wall {n : ℕ} (y : Fin n → ℝ) : Coords (n + 1) := pt (Fin.cons 0 y)

/-- The outward direction `-e₀`, followed by the coordinate vectors of the wall. -/
def outward {n : ℕ} : Fin (n + 1) → Coords (n + 1) := Fin.cons (-e 0) fun i => e i.succ

/-- The sign of `Ω` on the outward direction followed by the coordinate vectors of the wall: the
induced orientation of the boundary, in the chart at `c`. -/
def sgnBdry [IsManifold I 1 M] (Ω : Form I M (n + 1)) (c : M) (y : Fin n → ℝ) : ℝ :=
  (SignType.sign (loc Ω c (wall y) outward) : ℝ)

/-- The integral of `f α` over the part of the boundary in the chart at `c`. -/
def bdryInt [IsManifold I 1 M] (Ω : Form I M (n + 1)) (f : M → ℝ) (α : Form I M n) (c : M) : ℝ :=
  ∫ y in {y : Fin n → ℝ | wall y ∈ (extChartAt I c).target},
    f ((extChartAt I c).symm (wall y)) * (sgnBdry Ω c y * loc α c (wall y) fun i => e i.succ)

theorem sgnBdry_eq [IsManifold I 1 M] (Ω : Form I M (n + 1)) (c : M) (y : Fin n → ℝ) :
    sgnBdry Ω c y = -sgn Ω c (wall y) := by
  have h1 : (outward : Fin (n + 1) → Coords (n + 1)) = Function.update e 0 (-e 0) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [outward]
    · simp [outward]
  have h2 : loc Ω c (wall y) outward = -loc Ω c (wall y) e := by
    have h3 := (loc Ω c (wall y)).toAlternatingMap.map_update_neg e 0 (e 0)
    rw [Function.update_eq_self] at h3
    rw [h1]
    exact h3
  unfold sgnBdry sgn
  rw [h2, Left.sign_neg]
  simp

/-- The form in the chart at `c`, times the sign of the orientation, continued by zero. -/
def signed [IsManifold I 1 M] {k : ℕ} (Ω : Form I M (n + 1)) (α : Form I M k) (c : M)
    (y : Coords (n + 1)) : Coords (n + 1) [⋀^Fin k]→L[ℝ] ℝ :=
  open Classical in if y ∈ (extChartAt I c).target then sgn Ω c y • loc α c y else 0

variable [IsManifold I 1 M]

theorem signed_near {k : ℕ} {Ω : Form I M (n + 1)} (hΩ : Orients Ω) (α : Form I M k) {c : M}
    {y : Coords (n + 1)} (hy : y ∈ (extChartAt I c).target) :
    signed Ω α c =ᶠ[𝓝[range I] y] fun y' => sgn Ω c y • loc α c y' := by
  have h1 : ContinuousWithinAt (fun y => SignType.sign (loc Ω c y e)) (range I) y :=
    (hΩ.locally_const c y hy).mono_of_mem_nhdsWithin (target_mem hy)
  have h2 := h1 ((isOpen_discrete {SignType.sign (loc Ω c y e)}).mem_nhds rfl)
  filter_upwards [target_mem hy, h2] with y' h3 h4
  have h5 : SignType.sign (loc Ω c y' e) = SignType.sign (loc Ω c y e) := h4
  simp only [signed, ite_eq_left h3, sgn, h5]

theorem signed_off {k : ℕ} (Ω : Form I M (n + 1)) {α : Form I M k} {c : M} {K : Set M}
    (h0 : ∀ x ∉ K, α x = 0) {y : Coords (n + 1)} (hy : y ∉ extChartAt I c '' K) :
    signed Ω α c y = 0 := by
  unfold signed
  split_ifs with h
  · rw [loc_zero (h0 _ fun hK => hy ⟨_, hK, (extChartAt I c).right_inv h⟩), smul_zero]
  · rfl

omit [IsManifold I 1 M] in
theorem image_compact {c : M} {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt I c).source) :
    IsCompact (extChartAt I c '' K) :=
  hK.image_of_continuousOn ((continuousOn_extChartAt c).mono hKc)

theorem signed_smooth {k : ℕ} {Ω : Form I M (n + 1)} (hΩ : Orients Ω) {α : Form I M k}
    (hα : Smooth 1 α) {c : M} {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt I c).source)
    (h0 : ∀ x ∉ K, α x = 0) : ContDiffOn ℝ 1 (signed Ω α c) (range I) := by
  intro y hy
  by_cases h : y ∈ (extChartAt I c).target
  · have h1 : ContDiffWithinAt ℝ 1 (fun y' => sgn Ω c y • loc α c y') (range I) y :=
      ((hα c y h).mono_of_mem_nhdsWithin (target_mem h)).const_smul _
    refine h1.congr_of_eventuallyEq (signed_near hΩ α h) ?_
    simp only [signed, ite_eq_left h]
  · have h1 : y ∉ extChartAt I c '' K := by
      rintro ⟨x, hx, rfl⟩
      exact h ((extChartAt I c).map_source (hKc hx))
    have h2 : signed Ω α c =ᶠ[𝓝[range I] y] fun _ => 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((image_compact hK hKc).isClosed.isOpen_compl.mem_nhds h1)] with y' hy'
      exact signed_off Ω h0 hy'
    exact contDiffWithinAt_const.congr_of_eventuallyEq h2 (signed_off Ω h0 h1)

theorem signed_d [IsManifold I 2 M] {Ω : Form I M (n + 1)} (hΩ : Orients Ω) {k : ℕ} {α : Form I M k}
    (hα : Smooth 1 α) {c : M} {y : Coords (n + 1)} (hy : y ∈ (extChartAt I c).target) :
    extDerivWithin (signed Ω α c) (range I) y = sgn Ω c y • loc (d α) c y := by
  rw [(signed_near hΩ α hy).extDerivWithin_eq (by simp only [signed, ite_eq_left hy]), loc_d hα hy]
  exact extDerivWithin_fun_smul _ _ (I.uniqueDiffOn y (mem_range hy))

/-- The integral of `dα` over a chart, as an integral over the whole range of the coordinates. -/
theorem chartInt_d [IsManifold I 2 M] {Ω : Form I M (n + 1)} (hΩ : Orients Ω)
    {α : Form I M n} (hα : Smooth 1 α) {c : M} {K : Set M} (hK : IsCompact K)
    (hKc : K ⊆ (extChartAt I c).source) (h0 : ∀ x ∉ K, α x = 0) :
    chartInt Ω (fun _ => 1) (d α) c
      = ∫ y in range I, extDerivWithin (signed Ω α c) (range I) y e := by
  have hL := image_compact (I := I) hK hKc
  have hoff : ∀ x ∉ extChartAt I c '' K, signed Ω α c x = 0 := fun x hx => signed_off Ω h0 hx
  have h1 : ∫ y in range I, extDerivWithin (signed Ω α c) (range I) y e
      = ∫ y in (extChartAt I c).target, extDerivWithin (signed Ω α c) (range I) y e := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero I.isClosed_range.measurableSet
      (extChartAt_target_subset_range c) ?_
    rintro y ⟨-, hy⟩
    have h2 : y ∉ extChartAt I c '' K := by
      rintro ⟨x, hx, rfl⟩
      exact hy ((extChartAt I c).map_source (hKc hx))
    rw [extDerivWithin_off hL.isClosed hoff h2]
    rfl
  rw [h1]
  refine setIntegral_congr_fun (measurable_target c) fun y hy => ?_
  show (1 : ℝ) * (sgn Ω c y * loc (d α) c y e) = extDerivWithin (signed Ω α c) (range I) y e
  rw [signed_d hΩ hα hy, one_mul]
  rfl

/-- **Stokes' theorem in one chart** of a manifold with boundary. -/
theorem chart_stokes [IsManifold I 2 M] (hR : range I = {x | 0 ≤ x 0}) {Ω : Form I M (n + 1)}
    (hΩ : Orients Ω) {α : Form I M n} (hα : Smooth 1 α) {c : M} {K : Set M} (hK : IsCompact K)
    (hKc : K ⊆ (extChartAt I c).source) (h0 : ∀ x ∉ K, α x = 0) :
    chartInt Ω (fun _ => 1) (d α) c = bdryInt Ω (fun _ => 1) α c := by
  have hL := image_compact (I := I) hK hKc
  obtain ⟨r, hr0, hr⟩ := hL.isBounded.exists_pos_norm_lt
  have hη := signed_smooth hΩ hα hK hKc h0
  have hoff : ∀ x ∉ extChartAt I c '' K, signed Ω α c x = 0 := fun x hx => signed_off Ω h0 hx
  have main := region (R := range I) I.uniqueDiffOn I.isClosed_range.measurableSet hη hL.isClosed
    hoff (r := r) (lo := 0) (fun x hx i =>
      (by simpa using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans_lt (hr x hx))
    (by linarith) hr0.le (fun x _ => by rw [hR]; rfl)
  -- the right side: the integral over the wall
  have e2 : bdryInt Ω (fun _ => 1) α c
      = - ∫ y : Fin n → ℝ, signed Ω α c (pt (Fin.cons 0 y)) (fun i => e i.succ) := by
    have h1 : ∫ y : Fin n → ℝ, signed Ω α c (pt (Fin.cons 0 y)) (fun i => e i.succ)
        = ∫ y in {y : Fin n → ℝ | wall y ∈ (extChartAt I c).target},
          signed Ω α c (pt (Fin.cons 0 y)) (fun i => e i.succ) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
      have h2 : signed Ω α c (pt (Fin.cons 0 y)) = 0 := by
        unfold signed
        exact ite_eq_right hy
      rw [h2]
      rfl
    rw [h1, ← integral_neg]
    refine setIntegral_congr_fun ?_ fun y hy => ?_
    · exact (measurable_target c).preimage
        (pt.continuous.measurable.comp (by fun_prop : Measurable fun y : Fin n → ℝ =>
          (Fin.cons 0 y : Fin (n + 1) → ℝ)))
    · have h2 : signed Ω α c (pt (Fin.cons 0 y)) = sgn Ω c (wall y) • loc α c (wall y) := by
        unfold signed
        exact ite_eq_left hy
      show (1 : ℝ) * (sgnBdry Ω c y * loc α c (wall y) fun i => e i.succ) = _
      rw [h2, sgnBdry_eq, one_mul]
      show _ = -(sgn Ω c (wall y) * loc α c (wall y) fun i => e i.succ)
      ring
  rw [chartInt_d hΩ hα hK hKc h0, e2, main]

end Boundary

/-! ## The integral over the manifold, and Stokes' theorem -/

/-- **Stokes' theorem in one chart** of a manifold without boundary. -/
theorem chart_closed {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ}
    {I : ModelWithCorners ℝ (Coords (n + 1)) H} [IsManifold I 1 M] [IsManifold I 2 M]
    (hR : range I = univ) {Ω : Form I M (n + 1)} (hΩ : Orients Ω) {α : Form I M n} (hα : Smooth 1 α)
    {c : M} {K : Set M} (hK : IsCompact K) (hKc : K ⊆ (extChartAt I c).source)
    (h0 : ∀ x ∉ K, α x = 0) : chartInt Ω (fun _ => 1) (d α) c = 0 := by
  have hL := image_compact (I := I) hK hKc
  obtain ⟨r, hr0, hr⟩ := hL.isBounded.exists_pos_norm_lt
  have hlt : ∀ x ∈ extChartAt I c '' K, ∀ i, |x i| < r := fun x hx i =>
    (by simpa using PiLp.norm_apply_le x i : |x i| ≤ ‖x‖).trans_lt (hr x hx)
  have hoff : ∀ x ∉ extChartAt I c '' K, signed Ω α c x = 0 := fun x hx => signed_off Ω h0 hx
  have main := region (R := range I) I.uniqueDiffOn I.isClosed_range.measurableSet
    (signed_smooth hΩ hα hK hKc h0) hL.isClosed hoff (r := r) (lo := -r) hlt le_rfl
    (by linarith) (fun x hx => by
      rw [hR]
      exact ⟨fun _ => (abs_le.1 (hx 0)).1, fun _ => mem_univ _⟩)
  rw [chartInt_d hΩ hα hK hKc h0, main]
  have h1 : ∀ y : Fin n → ℝ, signed Ω α c (pt (Fin.cons (-r) y)) = 0 := fun y =>
    hoff _ fun h => by
      have h2 := hlt _ h 0
      rw [pt_apply, Fin.cons_zero, abs_neg, abs_of_pos hr0] at h2
      exact lt_irrefl _ h2
  simp only [h1]
  simp

section Global

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- Finitely many charts and a smooth partition of unity on `K`, each function supported in its
chart: what one needs to integrate a form that vanishes outside `K`. -/
structure Pieces (I : ModelWithCorners ℝ (Coords (n + 1)) H) (K : Set M) where
  /-- the number of the charts -/
  m : ℕ
  /-- the points at which the charts are taken -/
  c : Fin m → M
  /-- the partition of unity -/
  ρ : SmoothPartitionOfUnity (Fin m) I M K
  sub : ∀ i, tsupport (ρ i) ⊆ (extChartAt I (c i)).source

variable {I : ModelWithCorners ℝ (Coords (n + 1)) H}

/-- Such charts and functions exist for every compact set. -/
theorem pieces_exist [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {K : Set M}
    (hK : IsCompact K) : Nonempty (Pieces I K) := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : M => (extChartAt I x).source)
    (fun x => isOpen_extChartAt_source x) (fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩)
  let c : Fin t.card → M := fun i => (t.equivFin.symm i : M)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK.isClosed
    (fun i => (extChartAt I (c i)).source) (fun i => isOpen_extChartAt_source (c i)) (by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
      refine mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, ?_⟩
      simpa [c] using hxy)
  exact ⟨⟨t.card, c, ρ, hρ⟩⟩

variable {K : Set M}

theorem Pieces.sum_one (P : Pieces I K) {x : M} (hx : x ∈ K) : ∑ i, P.ρ i x = 1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact P.ρ.sum_eq_one hx

theorem Pieces.off (P : Pieces I K) {i : Fin P.m} {x : M} (hx : x ∉ (extChartAt I (P.c i)).source) :
    P.ρ i x = 0 := by
  by_contra h
  exact hx (P.sub i (subset_tsupport _ h))

theorem Pieces.continuous (P : Pieces I K) (i : Fin P.m) : Continuous (P.ρ i) :=
  (P.ρ i).contMDiff.continuous

variable [IsManifold I 1 M]

/-- **The integral of a form of the top degree** over `M`, oriented by `Ω`: the form is cut by a
partition of unity, and every piece is integrated in its chart. -/
def Pieces.integral (P : Pieces I K) (Ω α : Form I M (n + 1)) : ℝ :=
  ∑ i, chartInt Ω (P.ρ i) α (P.c i)

/-- **The integral over the boundary**, with the induced orientation. -/
def Pieces.boundary (P : Pieces I K) (Ω : Form I M (n + 1)) (α : Form I M n) : ℝ :=
  ∑ i, bdryInt Ω (P.ρ i) α (P.c i)

theorem chart_integrable {Ω : Form I M (n + 1)} (hΩ : Orients Ω) {f : M → ℝ} (hf : Continuous f)
    {α : Form I M (n + 1)} {c : M} (hα : ContinuousOn (loc α c) (extChartAt I c).target)
    {L : Set M} (hL : IsCompact L) (hLc : L ⊆ (extChartAt I c).source)
    (h0 : ∀ x ∉ L, f x = 0 ∨ α x = 0) :
    IntegrableOn (fun y => f ((extChartAt I c).symm y) * (sgn Ω c y * loc α c y e))
      (extChartAt I c).target := by
  have h1 : extChartAt I c '' L ⊆ (extChartAt I c).target := by
    rintro _ ⟨x, hx, rfl⟩
    exact (extChartAt I c).map_source (hLc hx)
  have h2 : ContinuousOn (fun y => f ((extChartAt I c).symm y) * (sgn Ω c y * loc α c y e))
      (extChartAt I c).target := by
    have h3 : ContinuousOn (fun y => sgn Ω c y) (extChartAt I c).target :=
      (continuous_of_discreteTopology (f := fun s : SignType => (s : ℝ))).comp_continuousOn
        (hΩ.locally_const c)
    have h4 : ContinuousOn (fun y => loc α c y e) (extChartAt I c).target :=
      (continuous_eval e).comp_continuousOn hα
    exact (hf.comp_continuousOn (continuousOn_extChartAt_symm c)).mul (h3.mul h4)
  refine ((h2.mono h1).integrableOn_compact (image_compact hL hLc)).of_forall_sdiff_eq_zero
    (measurable_target c) ?_
  rintro y ⟨hy, hyL⟩
  have h5 : (extChartAt I c).symm y ∉ L := fun h => hyL ⟨_, h, (extChartAt I c).right_inv hy⟩
  rcases h0 _ h5 with h | h
  · simp only [h, zero_mul]
  · have : loc α c y e = 0 := by rw [loc_zero h]; rfl
    simp only [this, mul_zero]

/-- A form supported in one chart is integrated in this chart. -/
theorem Pieces.integral_in_chart (P : Pieces I K) {Ω : Form I M (n + 1)} (hΩ : Orients Ω)
    {α : Form I M (n + 1)} (hα : ∀ c, ContinuousOn (loc α c) (extChartAt I c).target) {c : M}
    {L : Set M} (hL : IsCompact L) (hLc : L ⊆ (extChartAt I c).source) (hLK : L ⊆ K)
    (h0 : ∀ x ∉ L, α x = 0) : P.integral Ω α = chartInt Ω (fun _ => 1) α c := by
  have h1 : ∀ i, chartInt Ω (P.ρ i) α (P.c i) = chartInt Ω (P.ρ i) α c := by
    intro i
    refine chartInt_change Ω fun x hx => ?_
    by_cases h : x ∈ (extChartAt I (P.c i)).source
    · exact Or.inr (h0 x fun hxL => hx ⟨h, hLc hxL⟩)
    · exact Or.inl (P.off h)
  unfold Pieces.integral
  rw [Finset.sum_congr rfl fun i _ => h1 i]
  unfold chartInt
  rw [← integral_finsetSum _ fun i _ =>
    (chart_integrable hΩ (P.continuous i) (hα c) hL hLc fun x hx => Or.inr (h0 x hx))]
  refine setIntegral_congr_fun (measurable_target c) fun y hy => ?_
  simp only
  rw [← Finset.sum_mul]
  by_cases h : (extChartAt I c).symm y ∈ L
  · rw [P.sum_one (hLK h)]
  · have : loc α c y e = 0 := by rw [loc_zero (h0 _ h)]; rfl
    rw [this]; simp

/-- The integral of a sum of forms, each supported in one chart. -/
theorem Pieces.integral_sum (P : Pieces I K) (hK : IsCompact K) {Ω : Form I M (n + 1)}
    (hΩ : Orients Ω) {m : ℕ} {β : Fin m → Form I M (n + 1)} {c : Fin m → M} {L : Fin m → Set M}
    (hβ : ∀ i c, ContinuousOn (loc (β i) c) (extChartAt I c).target) (hL : ∀ i, IsCompact (L i))
    (hLc : ∀ i, L i ⊆ (extChartAt I (c i)).source) (hLK : ∀ i, L i ⊆ K)
    (h0 : ∀ i, ∀ x ∉ L i, β i x = 0) :
    P.integral Ω (fun x => ∑ i, β i x) = ∑ i, chartInt Ω (fun _ => 1) (β i) (c i) := by
  have h1 : ∀ j, chartInt Ω (P.ρ j) (fun x => ∑ i, β i x) (P.c j)
      = ∑ i, chartInt Ω (P.ρ j) (β i) (P.c j) := by
    intro j
    unfold chartInt
    rw [← integral_finsetSum _ fun i _ =>
      (chart_integrable hΩ (P.continuous j) (hβ i (P.c j)) (L := K ∩ tsupport (P.ρ j))
        (hK.inter_right (isClosed_tsupport _)) (fun x hx => P.sub j hx.2) fun x hx => ?_)]
    · refine setIntegral_congr_fun (measurable_target _) fun y hy => ?_
      simp only [loc_sum]
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      congr 2
      simp
    · by_cases h : x ∈ K
      · exact Or.inl (by
          by_contra h2
          exact hx ⟨h, subset_tsupport _ h2⟩)
      · exact Or.inr (h0 i x fun h2 => h (hLK i h2))
  unfold Pieces.integral
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    P.integral_in_chart hΩ (hβ i) (hL i) (hLc i) (hLK i) (h0 i)

variable [IsManifold I ∞ M]

variable [T2Space M]

omit [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M] in
theorem supp_compact {P : Pieces I K} (hK : IsCompact K) (i : Fin P.m) :
    IsCompact (K ∩ tsupport (P.ρ i)) := hK.inter_right (isClosed_tsupport _)

omit [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M] in
theorem Pieces.times_off (P : Pieces I K) {k : ℕ} {α : Form I M k} (h0 : ∀ x ∉ K, α x = 0)
    (i : Fin P.m) : ∀ x ∉ K ∩ tsupport (P.ρ i), times (P.ρ i) α x = 0 := by
  intro x hx
  unfold times
  by_cases h : x ∈ K
  · have h1 : P.ρ i x = 0 := by
      by_contra h2
      exact hx ⟨h, subset_tsupport _ h2⟩
    rw [h1, zero_smul]
  · rw [h0 x h, smul_zero]

omit [IsManifold I 1 M] [IsManifold I ∞ M] [T2Space M] in
theorem Pieces.sum_times (P : Pieces I K) {k : ℕ} {α : Form I M k} (h0 : ∀ x ∉ K, α x = 0) :
    α = fun x => ∑ i, times (P.ρ i) α x := by
  funext x
  unfold times
  rw [← Finset.sum_smul]
  by_cases h : x ∈ K
  · rw [P.sum_one h, one_smul]
  · rw [h0 x h, smul_zero]

omit [IsManifold I ∞ M] [T2Space M] in
/-- **The integral does not depend on the charts and on the partition of unity.** -/
theorem integral_unique {Ω : Form I M (n + 1)} (hΩ : Orients Ω) (hK : IsCompact K)
    {α : Form I M (n + 1)} (hα : ∀ c, ContinuousOn (loc α c) (extChartAt I c).target)
    (h0 : ∀ x ∉ K, α x = 0) (P P' : Pieces I K) : P.integral Ω α = P'.integral Ω α := by
  have h1 : ∀ i c, ContinuousOn (loc (times (P'.ρ i) α) c) (extChartAt I c).target := by
    intro i c
    have h2 : loc (times (P'.ρ i) α) c = fun y => P'.ρ i ((extChartAt I c).symm y) • loc α c y :=
      funext fun y => loc_times _ α c y
    rw [h2]
    exact ((P'.continuous i).comp_continuousOn (continuousOn_extChartAt_symm c)).smul (hα c)
  conv_lhs => rw [P'.sum_times h0]
  rw [P.integral_sum hK hΩ (c := P'.c) h1 (supp_compact hK) (fun i x hx => P'.sub i hx.2)
    (fun i x hx => hx.1) (P'.times_off h0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold chartInt
  refine setIntegral_congr_fun (measurable_target _) fun y _ => ?_
  simp only [loc_times, smul_apply, smul_eq_mul]
  ring

/-- The integral of a derivative, cut by a partition of unity: every piece is a derivative of a form
supported in one chart. -/
theorem integral_d {Ω : Form I M (n + 1)} (hΩ : Orients Ω) (hK : IsCompact K) {α : Form I M n}
    (hα : Smooth 1 α) (h0 : ∀ x ∉ K, α x = 0) (P P' : Pieces I K) :
    P.integral Ω (d α) = ∑ i, chartInt Ω (fun _ => 1) (d (times (P'.ρ i) α)) (P'.c i) := by
  have h1 : ∀ i, Smooth 1 (times (P'.ρ i) α) := fun i => smooth_times (P'.ρ i).contMDiff hα
  have h2 : d α = fun x => ∑ i, d (times (P'.ρ i) α) x := by
    funext x
    conv_lhs => rw [P'.sum_times h0]
    exact d_sum _ h1 x
  rw [h2]
  exact P.integral_sum hK hΩ (c := P'.c) (fun i c => continuousOn_d (h1 i) c) (supp_compact hK)
    (fun i x hx => P'.sub i hx.2) (fun i x hx => hx.1)
    fun i x hx => d_zero (supp_compact hK i).isClosed (P'.times_off h0 i) hx

/-- **Stokes' theorem** on a manifold with boundary. `M` is a smooth manifold of the dimension `n +
1` whose charts lie in the half-space `0 ≤ x₀`, oriented by `Ω`; `α` is a form of the degree `n` and
of the class `C¹` that vanishes outside a compact set `K`. The integral of `dα` over `M` is the
integral of `α` over the boundary with the induced orientation, whatever charts and partitions of
unity are used. -/
theorem stokes (hR : range I = {x | 0 ≤ x 0}) {Ω : Form I M (n + 1)} (hΩ : Orients Ω)
    (hK : IsCompact K) {α : Form I M n} (hα : Smooth 1 α) (h0 : ∀ x ∉ K, α x = 0)
    (P P' : Pieces I K) : P.integral Ω (d α) = P'.boundary Ω α := by
  rw [integral_d hΩ hK hα h0 P P']
  unfold Pieces.boundary
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chart_stokes hR hΩ (smooth_times (P'.ρ i).contMDiff hα) (supp_compact hK i)
    (fun x hx => P'.sub i hx.2) (P'.times_off h0 i)]
  unfold bdryInt
  congr 1
  funext y
  simp only [loc_times, smul_apply, smul_eq_mul]
  ring

/-- **Stokes' theorem on a manifold without boundary**: the integral of a derivative is zero. -/
theorem stokes_closed (hR : range I = univ) {Ω : Form I M (n + 1)} (hΩ : Orients Ω)
    (hK : IsCompact K) {α : Form I M n} (hα : Smooth 1 α) (h0 : ∀ x ∉ K, α x = 0)
    (P : Pieces I K) : P.integral Ω (d α) = 0 := by
  rw [integral_d hΩ hK hα h0 P P]
  refine Finset.sum_eq_zero fun i _ => ?_
  exact chart_closed hR hΩ (smooth_times (P.ρ i).contMDiff hα) (supp_compact hK i)
    (fun x hx => P.sub i hx.2) (P.times_off h0 i)

/-- The integral over the boundary does not depend on the charts either. -/
theorem boundary_unique [SigmaCompactSpace M] (hR : range I = {x | 0 ≤ x 0}) {Ω : Form I M (n + 1)}
    (hΩ : Orients Ω) (hK : IsCompact K) {α : Form I M n} (hα : Smooth 1 α) (h0 : ∀ x ∉ K, α x = 0)
    (P P' : Pieces I K) : P.boundary Ω α = P'.boundary Ω α := by
  rw [← stokes hR hΩ hK hα h0 P P, ← stokes hR hΩ hK hα h0 P P']

end Global

/-! ## The derivative of a derivative -/

section Closed

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} {k : ℕ} [IsManifold I 1 M]
  [IsManifold I 2 M]

set_option maxSynthPendingDepth 3 in
theorem smooth_d {α : Form I M k} (hα : Smooth 2 α) : Smooth 1 (d α) := by
  intro c
  have h1 : ContDiffOn ℝ 1 (fun y => fderivWithin ℝ (loc α c) (range I) y)
      (extChartAt I c).target := by
    have h2 : ContDiffOn ℝ 1 (fderivWithin ℝ (loc α c) (extChartAt I c).target)
        (extChartAt I c).target := (hα c).fderivWithin (uniqueDiffOn_target c) (by norm_num)
    refine h2.congr fun y hy => ?_
    exact fderivWithin_of_mem_nhdsWithin (target_mem hy) (I.uniqueDiffOn y (mem_range hy))
      (((hα c) y hy).differentiableWithinAt two_ne_zero)
  have hL : ContDiff ℝ 1 fun f : E →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ =>
      ContinuousAlternatingMap.alternatizeUncurryFin f :=
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E ℝ).contDiff
  have h3 : ContDiffOn ℝ 1 (fun y => extDerivWithin (loc α c) (range I) y)
      (extChartAt I c).target :=
    hL.comp_contDiffOn h1
  exact h3.congr fun y hy => loc_d (fun c => (hα c).of_le (by norm_num)) hy

/-- **`d ∘ d = 0`** on a manifold. -/
theorem d_d {α : Form I M k} (hα : Smooth 2 α) (x : M) : d (d α) x = 0 := by
  have hx : extChartAt I x x ∈ (extChartAt I x).target := mem_extChartAt_target x
  have h1 : loc (d α) x =ᶠ[𝓝[range I] (extChartAt I x x)] extDerivWithin (loc α x) (range I) := by
    filter_upwards [target_mem hx] with y hy
    exact loc_d (fun c => (hα c).of_le (by norm_num)) hy
  show extDerivWithin (loc (d α) x) (range I) (extChartAt I x x) = 0
  rw [h1.extDerivWithin_eq (h1.self_of_nhdsWithin (mem_range hx))]
  exact extDerivWithin_extDerivWithin_apply (r := 2)
    ((hα x _ hx).mono_of_mem_nhdsWithin (target_mem hx)) (by simp) I.uniqueDiffOn
    (I.range_subset_closure_interior (mem_range hx)) (mem_range hx)

end Closed

/-! ## What gives an orientation -/

section Orientation

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {I : ModelWithCorners ℝ (Coords (n + 1)) H} [IsManifold I 1 M]

/-- The value of a form in a chart differs from its value at the point by a nonzero determinant. -/
theorem loc_top (Ω : Form I M (n + 1)) {c : M} {y : Coords (n + 1)}
    (hy : y ∈ (extChartAt I c).target) :
    loc Ω c y e = (tangentCoordChange I c ((extChartAt I c).symm y) ((extChartAt I c).symm y)).det
        * (show Coords (n + 1) [⋀^Fin (n + 1)]→L[ℝ] ℝ from Ω ((extChartAt I c).symm y)) e ∧
      (tangentCoordChange I c ((extChartAt I c).symm y) ((extChartAt I c).symm y)).det ≠ 0 := by
  refine ⟨top_comp _ _, ?_⟩
  set z := (extChartAt I c).symm y with hz
  have hzc : z ∈ (extChartAt I c).source := (extChartAt I c).map_target hy
  have hzz : z ∈ (extChartAt I z).source := mem_extChartAt_source z
  have h1 : (tangentCoordChange I z c z).comp (tangentCoordChange I c z z)
      = ContinuousLinearMap.id ℝ (Coords (n + 1)) := by
    ext1 v
    rw [ContinuousLinearMap.comp_apply, tangentCoordChange_comp ⟨⟨hzc, hzz⟩, hzc⟩,
      tangentCoordChange_self hzc]
    rfl
  have h2 := congrArg ContinuousLinearMap.det h1
  intro h3
  have h4 : ((tangentCoordChange I z c z).comp (tangentCoordChange I c z z)).det
      = (tangentCoordChange I z c z).det * (tangentCoordChange I c z z).det :=
    LinearMap.det_comp _ _
  rw [h4, h3, mul_zero] at h2
  have h5 : (ContinuousLinearMap.id ℝ (Coords (n + 1))).det = 1 := LinearMap.det_id
  rw [h5] at h2
  exact zero_ne_one h2

/-- A form of the top degree that is not zero is not zero on the coordinate vectors. -/
theorem top_ne {η : Coords n [⋀^Fin n]→L[ℝ] ℝ} (h : η ≠ 0) : η e ≠ 0 := by
  intro h0
  refine h ?_
  ext v
  set b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis with hb
  have hbe : (⇑b : Fin n → Coords n) = e := by
    funext i
    simp [hb, e]
  have h2 := congrArg (fun g : (Coords n) [⋀^Fin n]→ₗ[ℝ] ℝ => g v)
    (AlternatingMap.eq_smul_basis_det b η.toAlternatingMap)
  have h3 : η v = η e * b.det v := by simpa [hbe] using h2
  rw [h3, h0, zero_mul]
  rfl

/-- **A continuous form of the top degree without zeros is an orientation.** -/
theorem Orients.of_continuous {Ω : Form I M (n + 1)} (h0 : ∀ x, Ω x ≠ 0)
    (hΩ : ∀ c : M, ContinuousOn (loc Ω c) (extChartAt I c).target) : Orients Ω := by
  refine ⟨h0, fun c y hy => ?_⟩
  have h1 : loc Ω c y e ≠ 0 := by
    rw [(loc_top Ω hy).1]
    exact mul_ne_zero (loc_top Ω hy).2 (top_ne (h0 _))
  have h2 : ContinuousWithinAt (fun y => loc Ω c y e) (extChartAt I c).target y :=
    (continuous_eval e).continuousAt.comp_continuousWithinAt (hΩ c y hy)
  exact ContinuousAt.comp_continuousWithinAt (g := SignType.sign) (f := fun y => loc Ω c y e)
    (continuousAt_sign_of_ne_zero h1) h2

theorem det_continuous (n : ℕ) :
    Continuous fun v : Fin n → Coords n => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v := by
  simp only [Basis.det_apply]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]
  fun_prop

/-- The determinant of the coordinates, as a form on `ℝⁿ`. -/
def detForm (n : ℕ) : Coords n [⋀^Fin n]→L[ℝ] ℝ :=
  { toContinuousMultilinearMap :=
      ⟨((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det).toMultilinearMap,
        det_continuous n⟩
    map_eq_zero_of_eq' := fun v _ _ h hij =>
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det).map_eq_zero_of_eq v h hij }

theorem detForm_e (n : ℕ) : detForm n e = 1 := by
  have h1 : (⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis : Fin n → Coords n) = e := by
    funext i
    simp [e]
  have h2 := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det_self
  rw [h1] at h2
  exact h2

/-- **An oriented atlas is an orientation**: if every change of charts has a positive Jacobian
determinant, the determinant of the coordinates orients `M`, and its sign is `1` in every chart. -/
theorem Orients.of_atlas (h : ∀ c c' z : M, z ∈ (extChartAt I c).source →
      z ∈ (extChartAt I c').source → 0 < (tangentCoordChange I c c' z).det) :
    Orients (I := I) (M := M) (fun _ => detForm (n + 1)) ∧
      ∀ (c : M), ∀ y ∈ (extChartAt I c).target,
        sgn (I := I) (M := M) (fun _ => detForm (n + 1)) c y = 1 := by
  have h1 : ∀ (c : M), ∀ y ∈ (extChartAt I c).target,
      0 < loc (I := I) (M := M) (fun _ => detForm (n + 1)) c y e := by
    intro c y hy
    refine lt_of_lt_of_eq ?_ (loc_top (I := I) (M := M) (fun _ => detForm (n + 1)) hy).1.symm
    show 0 < _ * detForm (n + 1) e
    rw [detForm_e, mul_one]
    exact h c _ _ ((extChartAt I c).map_target hy) (mem_extChartAt_source _)
  refine ⟨⟨fun x h0 => ?_, fun c => ?_⟩, fun c y hy => ?_⟩
  · have h2 : detForm (n + 1) = 0 := h0
    have h3 := detForm_e (n + 1)
    rw [h2] at h3
    exact zero_ne_one h3
  · exact (continuousOn_const (c := (1 : SignType))).congr fun y hy => sign_pos (h1 c y hy)
  · unfold sgn
    rw [sign_pos (h1 c y hy)]
    rfl

end Orientation

/-! ## Mathlib's manifolds, with and without boundary -/

section Models

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] {K : Set M}

/-- **Stokes' theorem for Mathlib's manifolds with boundary**, whose charts are open sets of the
half-space `EuclideanHalfSpace (n + 1)`. -/
theorem stokes_boundary [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M] {Ω : Form (𝓡∂ (n + 1)) M (n + 1)} (hΩ : Orients Ω)
    (hK : IsCompact K) {α : Form (𝓡∂ (n + 1)) M n} (hα : Smooth 1 α) (h0 : ∀ x ∉ K, α x = 0)
    (P P' : Pieces (𝓡∂ (n + 1)) K) : P.integral Ω (d α) = P'.boundary Ω α :=
  stokes (range_modelWithCornersEuclideanHalfSpace (n + 1)) hΩ hK hα h0 P P'

/-- **Stokes' theorem for Mathlib's manifolds without boundary**, whose charts are open sets of the
space `ℝⁿ⁺¹`. -/
theorem stokes_no_boundary [ChartedSpace (Coords (n + 1)) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    {Ω : Form (𝓡 (n + 1)) M (n + 1)} (hΩ : Orients Ω) (hK : IsCompact K) {α : Form (𝓡 (n + 1)) M n}
    (hα : Smooth 1 α) (h0 : ∀ x ∉ K, α x = 0) (P : Pieces (𝓡 (n + 1)) K) :
    P.integral Ω (d α) = 0 :=
  stokes_closed (by simp) hΩ hK hα h0 P

/-- **The boundary of a boundary is empty**: over `∂M` the integral of a derivative is zero. -/
theorem boundary_twice [ChartedSpace (EuclideanHalfSpace (n + 1 + 1)) M]
    [IsManifold (𝓡∂ (n + 1 + 1)) ∞ M] {Ω : Form (𝓡∂ (n + 1 + 1)) M (n + 1 + 1)} (hΩ : Orients Ω)
    (hK : IsCompact K) {β : Form (𝓡∂ (n + 1 + 1)) M n} (hβ : Smooth 2 β) (h0 : ∀ x ∉ K, β x = 0)
    (P : Pieces (𝓡∂ (n + 1 + 1)) K) : P.boundary Ω (d β) = 0 := by
  rw [← stokes_boundary hΩ hK (smooth_d hβ) (fun x hx => d_zero hK.isClosed h0 hx) P P]
  have h1 : d (d β) = fun _ => 0 := funext fun x => d_d hβ x
  rw [h1]
  unfold Pieces.integral chartInt
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : ∀ y, loc (I := 𝓡∂ (n + 1 + 1)) (M := M) (k := n + 1 + 1) (fun _ => 0) (P.c i) y = 0 :=
    fun y => loc_zero rfl
  simp [h2]

end Models

end Stokes
