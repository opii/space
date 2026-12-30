import Mathlib

/-!
# Curves: length, curvature and Fenchel's theorem

The first two chapters of Pinkall and Gross, *Differential Geometry: From Elastic Curves to Willmore
Surfaces*, for curves in any space with a scalar product: the plane, space, or a Hilbert space.

* **Any parametrization** (`tangent`, `bend`, `length`, `bending`): the curvature vector `dT/ds` is
  perpendicular to `T` (`bend_perp`), its length is given by one formula in the first two
  derivatives (`curvature_formula`), and neither length nor bending energy depends on the
  parametrization (`length_reparam`, `bending_reparam`) or on a rigid motion (`motion`); a curve
  blown up by `c` has the energy divided by `c` (`scaling`).
* **On the unit sphere** the angle between the ends of a curve is at most its length
  (`angle_le_length`), by the triangle inequality for angles.
* **Fenchel's theorem** (`fenchel`): the total curvature of a closed curve is at least `2π`. With
  the inequality of Cauchy and Schwarz `L · B ≥ 2π²` (`length_mul_bending`), and the round circle
  reaches it (`circle`).
* **Examples**: the helix (`helix_curvature`), a crossing and a cusp (`crossing_and_cusp`).
-/

open MeasureTheory Set Filter Topology InnerProductGeometry
open scoped Real RealInnerProductSpace

namespace Curves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## 1. Length, tangent and curvature in any parametrization -/

/-- The unit tangent `T = γ'/|γ'|`. -/
noncomputable def tangent (γ : ℝ → E) (x : ℝ) : E := ‖deriv γ x‖⁻¹ • deriv γ x

/-- The curvature vector `dT/ds`, where `d/ds = (1/|γ'|) d/dx`. -/
noncomputable def bend (γ : ℝ → E) (x : ℝ) : E := ‖deriv γ x‖⁻¹ • deriv (tangent γ) x

/-- The length `∫ |γ'| dx`. -/
noncomputable def length (γ : ℝ → E) (a b : ℝ) : ℝ := ∫ x in a..b, ‖deriv γ x‖

/-- The bending energy `½ ∫ κ² ds` with `κ = |dT/ds|` and `ds = |γ'| dx`. -/
noncomputable def bending (γ : ℝ → E) (a b : ℝ) : ℝ :=
  1 / 2 * ∫ x in a..b, ‖bend γ x‖ ^ 2 * ‖deriv γ x‖

/-- A regular curve of the class `C²`. -/
structure Regular (γ : ℝ → E) : Prop where
  smooth : ContDiff ℝ 2 γ
  ne : ∀ x, deriv γ x ≠ 0

theorem Regular.speed_pos {γ : ℝ → E} (h : Regular γ) (x : ℝ) : 0 < ‖deriv γ x‖ :=
  norm_pos_iff.mpr (h.ne x)

theorem Regular.diff {γ : ℝ → E} (h : Regular γ) (x : ℝ) :
    HasDerivAt (deriv γ) (deriv (deriv γ) x) x :=
  (((contDiff_succ_iff_deriv (n := 1)).mp h.smooth).2.2.differentiable (by norm_num) x).hasDerivAt

theorem Regular.cont {γ : ℝ → E} (h : Regular γ) : Continuous (deriv γ) :=
  h.smooth.continuous_deriv (by norm_num)

theorem Regular.cont₂ {γ : ℝ → E} (h : Regular γ) : Continuous (deriv (deriv γ)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp h.smooth).2.2.continuous_deriv le_rfl

/-- The unit tangent has length one. -/
theorem norm_tangent {γ : ℝ → E} (h : Regular γ) (x : ℝ) : ‖tangent γ x‖ = 1 := by
  rw [tangent, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (h.speed_pos x).ne']

/-- **§1.D, the derivative of the unit tangent**: only the part of the acceleration that is
perpendicular to the velocity counts, `T' = (γ'' - ⟨γ'', T⟩ T)/|γ'|`. -/
theorem hasDerivAt_tangent {γ : ℝ → E} (h : Regular γ) (x : ℝ) :
    HasDerivAt (tangent γ) (‖deriv γ x‖⁻¹ •
      (deriv (deriv γ) x - ⟪deriv (deriv γ) x, tangent γ x⟫ • tangent γ x)) x := by
  have hv := h.diff x
  have hpos := h.speed_pos x
  have hn : HasDerivAt (fun y => ‖deriv γ y‖)
      (⟪deriv γ x, deriv (deriv γ) x⟫ / ‖deriv γ x‖) x := by
    have h2 := (hv.norm_sq).sqrt (pow_pos hpos 2).ne'
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    convert h2 using 1
    field_simp
  refine ((hn.inv hpos.ne').smul hv).congr_deriv ?_
  simp only [tangent, inner_smul_right, real_inner_comm (deriv γ x), Pi.inv_apply]
  match_scalars <;> field_simp

/-- **§1.D: the tangent can only turn.** `dT/ds` is perpendicular to `T`. -/
theorem bend_perp {γ : ℝ → E} (h : Regular γ) (x : ℝ) : ⟪bend γ x, tangent γ x⟫ = 0 := by
  have hT := norm_tangent h x
  rw [bend, (hasDerivAt_tangent h x).deriv]
  simp only [inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hT]
  simp

/-- **§1.D, the curvature in any parametrization**:
`κ = |dT/ds| = √(|γ'|²|γ''|² - ⟨γ', γ''⟩²)/|γ'|³`. -/
theorem curvature_formula {γ : ℝ → E} (h : Regular γ) (x : ℝ) :
    ‖bend γ x‖ = √(‖deriv γ x‖ ^ 2 * ‖deriv (deriv γ) x‖ ^ 2 -
      ⟪deriv γ x, deriv (deriv γ) x⟫ ^ 2) / ‖deriv γ x‖ ^ 3 := by
  have hpos := h.speed_pos x
  have hT := norm_tangent h x
  set v := deriv γ x with hv
  set A := deriv (deriv γ) x with hA
  have key : ‖A - ⟪A, tangent γ x⟫ • tangent γ x‖ ^ 2 =
      (‖v‖ ^ 2 * ‖A‖ ^ 2 - ⟪v, A⟫ ^ 2) / ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hT, mul_one, Real.norm_eq_abs, sq_abs, inner_smul_right]
    have : ⟪A, tangent γ x⟫ = ⟪v, A⟫ / ‖v‖ := by
      rw [tangent, ← hv, inner_smul_right, real_inner_comm]
      field_simp
    rw [this]
    field_simp
    ring
  rw [bend, (hasDerivAt_tangent h x).deriv, ← hv, ← hA, norm_smul, norm_smul, norm_inv, norm_norm,
    ← Real.sqrt_sq (norm_nonneg (A - _)), key, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq hpos.le]
  field_simp

theorem continuous_tangent {γ : ℝ → E} (h : Regular γ) : Continuous (tangent γ) :=
  (h.cont.norm.inv₀ fun x => (h.speed_pos x).ne').smul h.cont

theorem continuous_deriv_tangent {γ : ℝ → E} (h : Regular γ) : Continuous (deriv (tangent γ)) := by
  have : deriv (tangent γ) = fun x => ‖deriv γ x‖⁻¹ •
      (deriv (deriv γ) x - ⟪deriv (deriv γ) x, tangent γ x⟫ • tangent γ x) :=
    funext fun x => (hasDerivAt_tangent h x).deriv
  rw [this]
  exact (h.cont.norm.inv₀ fun x => (h.speed_pos x).ne').smul
    (h.cont₂.sub ((h.cont₂.inner (continuous_tangent h)).smul (continuous_tangent h)))

theorem continuous_bend {γ : ℝ → E} (h : Regular γ) : Continuous (bend γ) :=
  (h.cont.norm.inv₀ fun x => (h.speed_pos x).ne').smul (continuous_deriv_tangent h)

/-- **§1.C, length does not depend on the parametrization** (P&G Thm. 1.9). -/
theorem length_reparam {γ : ℝ → E} (h : Regular γ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hpos : ∀ x, 0 < deriv φ x) (a b : ℝ) :
    length (γ ∘ φ) a b = length γ (φ a) (φ b) := by
  have hd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ.differentiable one_ne_zero x).hasDerivAt
  have hγ : ∀ x, HasDerivAt γ (deriv γ x) x := fun x =>
    (h.smooth.differentiable (by norm_num) x).hasDerivAt
  have hc : ∀ x, deriv (γ ∘ φ) x = deriv φ x • deriv γ (φ x) := fun x =>
    ((hγ (φ x)).scomp x (hd x)).deriv
  rw [length, length, ← intervalIntegral.integral_comp_mul_deriv (fun x _ => hd x)
    (hφ.continuous_deriv le_rfl).continuousOn h.cont.norm]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos x), Function.comp]
  ring

/-- **§1.D: neither does the curvature.** At corresponding points the curvature vectors agree. -/
theorem bend_reparam {γ : ℝ → E} (h : Regular γ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hpos : ∀ x, 0 < deriv φ x) (x : ℝ) : bend (γ ∘ φ) x = bend γ (φ x) := by
  have hd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ.differentiable one_ne_zero x).hasDerivAt
  have hγ : ∀ x, HasDerivAt γ (deriv γ x) x := fun x =>
    (h.smooth.differentiable (by norm_num) x).hasDerivAt
  have hc : ∀ x, deriv (γ ∘ φ) x = deriv φ x • deriv γ (φ x) := fun x =>
    ((hγ (φ x)).scomp x (hd x)).deriv
  have hT : tangent (γ ∘ φ) = tangent γ ∘ φ := by
    funext y
    have := (h.speed_pos (φ y)).ne'
    have := (hpos y).ne'
    simp only [tangent, hc, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos y), Function.comp,
      smul_smul]
    congr 1
    field_simp
  have := (h.speed_pos (φ x)).ne'
  have := (hpos x).ne'
  rw [bend, bend, hT, ((hasDerivAt_tangent h (φ x)).scomp x (hd x)).deriv,
    (hasDerivAt_tangent h (φ x)).deriv, hc, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos x),
    smul_smul]
  congr 1
  field_simp

/-- **§1.E: the bending energy does not depend on the parametrization.** -/
theorem bending_reparam {γ : ℝ → E} (h : Regular γ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hpos : ∀ x, 0 < deriv φ x) (a b : ℝ) :
    bending (γ ∘ φ) a b = bending γ (φ a) (φ b) := by
  have hd : ∀ x, HasDerivAt φ (deriv φ x) x := fun x =>
    (hφ.differentiable one_ne_zero x).hasDerivAt
  have hγ : ∀ x, HasDerivAt γ (deriv γ x) x := fun x =>
    (h.smooth.differentiable (by norm_num) x).hasDerivAt
  have hc : ∀ x, deriv (γ ∘ φ) x = deriv φ x • deriv γ (φ x) := fun x =>
    ((hγ (φ x)).scomp x (hd x)).deriv
  have hcont : Continuous fun y => ‖bend γ y‖ ^ 2 * ‖deriv γ y‖ := (continuous_bend h).norm.pow 2
    |>.mul h.cont.norm
  rw [bending, bending, ← intervalIntegral.integral_comp_mul_deriv (fun x _ => hd x)
    (hφ.continuous_deriv le_rfl).continuousOn hcont]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [bend_reparam h hφ hpos, hc, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos x),
    Function.comp]
  ring

/-- **§1.C, §1.E: rigid motions change neither length nor bending energy** (P&G Thm. 1.12):
`y ↦ A y + b` with `A` orthogonal. -/
theorem motion {γ : ℝ → E} (h : Regular γ) (A : E ≃ₗᵢ[ℝ] E) (b : E) (s t : ℝ) :
    length (fun x => A (γ x) + b) s t = length γ s t ∧
      bending (fun x => A (γ x) + b) s t = bending γ s t := by
  have hγ : ∀ x, HasDerivAt γ (deriv γ x) x := fun x =>
    (h.smooth.differentiable (by norm_num) x).hasDerivAt
  have hc : deriv (fun x => A (γ x) + b) = fun x => A (deriv γ x) := by
    funext x
    exact ((A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hγ x)).add_const b).deriv
  have hT : tangent (fun x => A (γ x) + b) = fun x => A (tangent γ x) := by
    funext x
    simp [tangent, hc]
  have hB : ∀ x, bend (fun x => A (γ x) + b) x = A (bend γ x) := by
    intro x
    have := A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_tangent h x)
    have h2 : deriv (tangent fun x => A (γ x) + b) x = A (deriv (tangent γ) x) := by
      rw [hT, (hasDerivAt_tangent h x).deriv]
      exact this.deriv
    rw [bend, bend, h2, hc]
    simp
  constructor
  · simp [length, hc]
  · simp [bending, hc, hB]

/-- **§1.E, scaling**: blowing a curve up by `c > 0` multiplies the length by `c` and divides the
bending energy by `c`. -/
theorem scaling {γ : ℝ → E} (h : Regular γ) {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    length (fun x => c • γ x) a b = c * length γ a b ∧
      bending (fun x => c • γ x) a b = bending γ a b / c := by
  have hγ : ∀ x, HasDerivAt γ (deriv γ x) x := fun x =>
    (h.smooth.differentiable (by norm_num) x).hasDerivAt
  have hd : deriv (fun x => c • γ x) = fun x => c • deriv γ x := by
    funext x; exact ((hγ x).const_smul c).deriv
  have hT : tangent (fun x => c • γ x) = tangent γ := by
    funext x
    have := (h.speed_pos x).ne'
    simp only [tangent, hd, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    congr 1
    field_simp
  have hB : ∀ x, bend (fun x => c • γ x) x = c⁻¹ • bend γ x := by
    intro x
    simp only [bend, hT, hd, norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
    congr 1
    rw [mul_inv]
  constructor
  · simp only [length, hd, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    exact intervalIntegral.integral_const_mul _ _
  · simp only [bending, hd, hB, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc]
    rw [mul_div_assoc, ← intervalIntegral.integral_div]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    field_simp

/-! ## 2. The length of a curve on the unit sphere, and Fenchel's theorem -/

/-- The angle between two unit vectors is their chord, up to the third order. -/
theorem angle_le_chord {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y ≤ ‖x - y‖ + ‖x - y‖ ^ 3 := by
  set θ := angle x y with hθ
  set c := ‖x - y‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  have h0 : 0 ≤ θ := angle_nonneg _ _
  have hπ : θ ≤ π := angle_le_pi _ _
  have hs0 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos : Real.cos θ = 1 - c ^ 2 / 2 := by
    rw [hθ, cos_angle, hx, hy, hc, norm_sub_sq_real, hx, hy]
    ring
  have hsin : c = 2 * Real.sin (θ / 2) := by
    have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      rw [this, Real.cos_sq']
      ring
    nlinarith [sq_nonneg (c - 2 * Real.sin (θ / 2)), sq_nonneg (c + 2 * Real.sin (θ / 2))]
  have hJ : 2 / π * (θ / 2) ≤ Real.sin (θ / 2) := Real.mul_le_sin (by linarith) (by linarith)
  have hθc : θ ≤ 8 / 5 * c := by
    have : θ / π ≤ c / 2 := by
      calc θ / π = 2 / π * (θ / 2) := by ring
        _ ≤ Real.sin (θ / 2) := hJ
        _ = c / 2 := by rw [hsin]; ring
    rw [div_le_iff₀ Real.pi_pos] at this
    nlinarith [Real.pi_lt_d2]
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have hcube := Real.sin_gt_sub_cube (x := θ / 2) (by linarith)
  have : θ ^ 3 ≤ (8 / 5 * c) ^ 3 := pow_le_pow_left₀ h0.le hθc 3
  nlinarith [pow_nonneg hc0 3]

/-- **Great circles are the shortest curves on a sphere**, in the form that Fenchel's theorem
needs: the angle between the ends of a curve of unit vectors is at most the length of the curve. -/
theorem angle_le_length {T T' : ℝ → E} (h1 : ∀ s, ‖T s‖ = 1) (hT : ∀ s, HasDerivAt T (T' s) s)
    (hc : Continuous T') {a b : ℝ} (hab : a ≤ b) : angle (T a) (T b) ≤ ∫ s in a..b, ‖T' s‖ := by
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun s => (hT s).continuousAt
  have hf : Continuous fun s => angle (T a) (T s) := by
    simp only [angle, h1]
    exact Real.continuous_arccos.comp (by fun_prop)
  refine image_le_of_liminf_slope_right_le_deriv_boundary (a := a) (b := b)
    (f := fun s => angle (T a) (T s)) (B := fun s => ∫ u in a..s, ‖T' u‖) (B' := fun s => ‖T' s‖)
    hf.continuousOn ?_ ?_ ?_ ?_ (right_mem_Icc.mpr hab)
  · simp [angle_self (norm_ne_zero_iff.mp (by rw [h1 a]; norm_num) : T a ≠ 0)]
  · exact (intervalIntegral.continuous_primitive (fun _ _ => hc.norm.intervalIntegrable _ _)
      a).continuousOn
  · exact fun s _ => (intervalIntegral.integral_hasDerivAt_right (hc.norm.intervalIntegrable _ _)
      (hc.norm.stronglyMeasurableAtFilter _ _) hc.norm.continuousAt).hasDerivWithinAt
  · intro s _ r hr
    obtain ⟨r₁, hr₁, hr₁r⟩ := exists_between hr
    have hr₁0 : 0 < r₁ := (norm_nonneg _).trans_lt hr₁
    refine Eventually.frequently ?_
    have e1 : ∀ᶠ z in 𝓝[>] s, ‖z - s‖⁻¹ * ‖T z - T s‖ < r₁ :=
      (hT s).hasDerivWithinAt.limsup_norm_slope_le hr₁
    have e3 : ∀ᶠ z in 𝓝[>] s, r₁ * (1 + ‖T s - T z‖ ^ 2) < r := by
      have h : Continuous fun z => r₁ * (1 + ‖T s - T z‖ ^ 2) := by fun_prop
      have := (h.tendsto s).mono_left (nhdsWithin_le_nhds (s := Ioi s))
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, mul_one] at this
      exact this.eventually (gt_mem_nhds hr₁r)
    filter_upwards [e1, e3, self_mem_nhdsWithin] with z h1z h3z hz
    have hz0 : 0 < z - s := sub_pos.mpr hz
    have htri := angle_le_angle_add_angle (T a) (T s) (T z)
    have hch := angle_le_chord (h1 s) (h1 z)
    rw [Real.norm_eq_abs, abs_of_pos hz0, norm_sub_rev, inv_mul_lt_iff₀ hz0] at h1z
    rw [slope_def_field, div_lt_iff₀ hz0]
    set c := ‖T s - T z‖
    have hc0 : 0 ≤ c := norm_nonneg _
    calc angle (T a) (T z) - angle (T a) (T s) ≤ c + c ^ 3 := by linarith
      _ = c * (1 + c ^ 2) := by ring
      _ ≤ (z - s) * r₁ * (1 + c ^ 2) := by gcongr
      _ < r * (z - s) := by nlinarith

/-- **Fenchel's theorem on the sphere.** A closed curve of unit vectors with a positive weighted
mean equal to zero has at least the length `2π`: a shorter one lies in an open hemisphere. -/
theorem fenchel_sphere [CompleteSpace E] {T T' : ℝ → E} (h1 : ∀ s, ‖T s‖ = 1)
    (hT : ∀ s, HasDerivAt T (T' s) s) (hc : Continuous T') {a b : ℝ} (hab : a < b)
    (hclosed : T b = T a) {w : ℝ → ℝ} (hw : Continuous w) (hw0 : ∀ s, 0 < w s)
    (hmean : ∫ s in a..b, w s • T s = 0) :
    2 * π ≤ ∫ s in a..b, ‖T' s‖ := by
  by_contra! hlt
  have hTc : Continuous T := continuous_iff_continuousAt.mpr fun s => (hT s).continuousAt
  set F : ℝ → ℝ := fun s => ∫ u in a..s, ‖T' u‖ with hF
  have hFc : Continuous F := intervalIntegral.continuous_primitive
    (fun _ _ => hc.norm.intervalIntegrable _ _) a
  have hsub : ∀ s t, ∫ u in s..t, ‖T' u‖ = F t - F s := fun s t =>
    (intervalIntegral.integral_interval_sub_left (hc.norm.intervalIntegrable _ _)
      (hc.norm.intervalIntegrable _ _)).symm
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hFb : 0 ≤ F b := intervalIntegral.integral_nonneg hab.le fun _ _ => norm_nonneg _
  -- the point that halves the curve
  obtain ⟨c, hcab, hcF⟩ : ∃ c ∈ Icc a b, F c = F b / 2 := by
    have := intermediate_value_Icc hab.le hFc.continuousOn
    rw [hFa] at this
    exact this ⟨by linarith, by linarith⟩
  have hpq : angle (T a) (T c) < π := by
    have := angle_le_length h1 hT hc hcab.1
    rw [hsub, hFa, hcF] at this
    linarith
  set m := T a + T c with hm
  have hpm : 0 < ⟪T a, m⟫ := by
    have h2 : -1 < ⟪T a, T c⟫ := by
      by_contra! hle
      have : angle (T a) (T c) = π := by
        rw [angle, h1, h1, one_mul, div_one]
        exact Real.arccos_eq_pi.mpr hle
      linarith
    rw [hm, inner_add_right, real_inner_self_eq_norm_sq, h1]
    linarith
  -- a point perpendicular to `m` would be too far
  have hne : ∀ s ∈ Icc a b, ⟪T s, m⟫ ≠ 0 := by
    intro s hs h0
    have hopp : angle (T s) (T c) = π - angle (T s) (T a) := by
      have : ⟪T s, T c⟫ = -⟪T s, T a⟫ := by
        rw [hm, inner_add_right] at h0; linarith
      rw [angle, angle, this, h1, h1, h1, one_mul, div_one, div_one, Real.arccos_neg]
    rcases le_total s c with hsc | hsc
    · have e1 := angle_le_length h1 hT hc hs.1
      have e2 := angle_le_length h1 hT hc hsc
      rw [hsub] at e1 e2
      rw [angle_comm] at e1
      linarith
    · have e1 := angle_le_length h1 hT hc hsc
      have e2 := angle_le_length h1 hT hc hs.2
      rw [hsub] at e1 e2
      rw [angle_comm] at e1
      rw [hclosed] at e2
      linarith
  -- so the whole curve is in the open hemisphere around `m`
  have hpos : ∀ s ∈ Icc a b, 0 < ⟪T s, m⟫ := by
    intro s hs
    by_contra! hle
    have hcont : ContinuousOn (fun u => ⟪T u, m⟫) (Icc a s) := by fun_prop
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hs.1 hcont ⟨hle, hpm.le⟩
    exact hne u ⟨hu.1, hu.2.trans hs.2⟩ hu0
  have hint : ∫ s in a..b, w s * ⟪T s, m⟫ = 0 := by
    have h := (innerSL ℝ m).intervalIntegral_comp_comm (f := fun s => w s • T s)
      ((hw.smul hTc).intervalIntegrable (μ := volume) a b)
    rw [hmean, map_zero] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [innerSL_apply_apply, inner_smul_right, real_inner_comm m]
  have : 0 < ∫ s in a..b, w s * ⟪T s, m⟫ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hw.mul (hTc.inner continuous_const)).intervalIntegrable _ _) (fun s hs => ?_) hab
    exact mul_pos (hw0 s) (hpos s (Ioo_subset_Icc_self hs))
  linarith

/-! ## 3. Closed curves: total curvature and bending energy -/

/-- The total curvature `∫ κ ds` is the length of the curve that the unit tangent draws on the
sphere. -/
theorem total_curvature {γ : ℝ → E} (h : Regular γ) (a b : ℝ) :
    ∫ x in a..b, ‖bend γ x‖ * ‖deriv γ x‖ = ∫ x in a..b, ‖deriv (tangent γ) x‖ := by
  refine intervalIntegral.integral_congr fun x _ => ?_
  have := (h.speed_pos x).ne'
  simp only [bend, norm_smul, norm_inv, norm_norm]
  field_simp

/-- **Fenchel's theorem** (1929). The total curvature of a closed curve in the plane, in space or in
any dimension is at least `2π`: the curve returns to its beginning with the same tangent. -/
theorem fenchel [CompleteSpace E] {γ : ℝ → E} (h : Regular γ) {a b : ℝ} (hab : a < b)
    (hγ : γ b = γ a) (hT : tangent γ b = tangent γ a) :
    2 * π ≤ ∫ x in a..b, ‖bend γ x‖ * ‖deriv γ x‖ := by
  rw [total_curvature h]
  refine fenchel_sphere (norm_tangent h)
    (fun s => (hasDerivAt_tangent h s).differentiableAt.hasDerivAt) (continuous_deriv_tangent h)
    hab hT h.cont.norm h.speed_pos ?_
  have hv : ∀ x, ‖deriv γ x‖ • tangent γ x = deriv γ x := fun x => by
    rw [tangent, smul_smul, mul_inv_cancel₀ (h.speed_pos x).ne', one_smul]
  simp only [hv]
  rw [intervalIntegral.integral_deriv_eq_sub' _ rfl
    (fun x _ => h.smooth.differentiable (by norm_num) x) h.cont.continuousOn, hγ, sub_self]

/-- **Cauchy and Schwarz**: the square of the total curvature is at most `2 L B`. -/
theorem total_curvature_sq_le {γ : ℝ → E} (h : Regular γ) {a b : ℝ} (hab : a < b) :
    (∫ x in a..b, ‖bend γ x‖ * ‖deriv γ x‖) ^ 2 ≤ 2 * length γ a b * bending γ a b := by
  have hk := (continuous_bend h).norm
  have hv := h.cont.norm
  set K := ∫ x in a..b, ‖bend γ x‖ * ‖deriv γ x‖ with hK
  set S := ∫ x in a..b, ‖bend γ x‖ ^ 2 * ‖deriv γ x‖ with hS
  have hL : 0 < length γ a b := intervalIntegral.intervalIntegral_pos_of_pos_on
    (hv.intervalIntegrable _ _) (fun x _ => h.speed_pos x) hab
  set L := length γ a b with hLd
  have key : 0 ≤ S - 2 * (K / L) * K + (K / L) ^ 2 * L := by
    have e : S - 2 * (K / L) * K + (K / L) ^ 2 * L =
        ∫ x in a..b, (‖bend γ x‖ - K / L) ^ 2 * ‖deriv γ x‖ := by
      have e1 : ∀ x, (‖bend γ x‖ - K / L) ^ 2 * ‖deriv γ x‖ = ‖bend γ x‖ ^ 2 * ‖deriv γ x‖ -
          2 * (K / L) * (‖bend γ x‖ * ‖deriv γ x‖) + (K / L) ^ 2 * ‖deriv γ x‖ := fun x => by ring
      simp only [e1]
      rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] <;>
      first
        | rfl
        | exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [e]
    exact intervalIntegral.integral_nonneg hab.le fun x _ => by positivity
  have h3 : S - 2 * (K / L) * K + (K / L) ^ 2 * L = S - K ^ 2 / L := by
    field_simp; ring
  rw [h3, sub_nonneg, div_le_iff₀ hL] at key
  rw [bending, ← hS]
  linarith

/-- **§1.E, among the closed curves of one length the circle is the least bent**: `L · B ≥ 2π²` for
every closed curve, in every dimension. -/
theorem length_mul_bending [CompleteSpace E] {γ : ℝ → E} (h : Regular γ) {a b : ℝ}
    (hab : a < b) (hγ : γ b = γ a) (hT : tangent γ b = tangent γ a) :
    2 * π ^ 2 ≤ length γ a b * bending γ a b := by
  have h1 := fenchel h hab hγ hT
  have h2 := total_curvature_sq_le h hab
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  nlinarith

/-! ## 4. Circle, helix, a crossing and a cusp -/

private theorem deriv2 {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => (!₂[x t, y t] : EuclideanSpace ℝ (Fin 2))) !₂[x', y'] t := by
  have h : HasDerivAt (fun t => ![x t, y t]) ![x', y'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h

private theorem deriv3 {x y z : ℝ → ℝ} {x' y' z' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun t => (!₂[x t, y t, z t] : EuclideanSpace ℝ (Fin 3))) !₂[x', y', z'] t := by
  have h : HasDerivAt (fun t => ![x t, y t, z t]) ![x', y', z'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h

private theorem smooth3 {f g h : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hh : ContDiff ℝ 2 h) :
    ContDiff ℝ 2 fun p => (!₂[f p, g p, h p] : EuclideanSpace ℝ (Fin 3)) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

/-- The helix of radius `r` that climbs by `h` per radian; `h = 0` is the circle. -/
noncomputable def helix (r h x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[r * Real.cos x, r * Real.sin x, h * x]

/-- **§1.C and §1.D, the helix.** Its speed is `√(r² + h²)`, so one turn has the length
`2π√(r² + h²)`, the hypotenuse of the unrolled cylinder, and its curvature is `r/(r² + h²)`. -/
theorem helix_curvature {r : ℝ} (hr : 0 < r) (h : ℝ) :
    Regular (helix r h) ∧ length (helix r h) 0 (2 * π) = 2 * π * √(r ^ 2 + h ^ 2) ∧
      ∀ x, ‖bend (helix r h) x‖ = r / (r ^ 2 + h ^ 2) := by
  have h1 : ∀ x, HasDerivAt (helix r h) !₂[-(r * Real.sin x), r * Real.cos x, h] x := fun x =>
    deriv3 (((Real.hasDerivAt_cos x).const_mul r).congr_deriv (by ring))
      ((Real.hasDerivAt_sin x).const_mul r) (((hasDerivAt_id' x).const_mul h).congr_deriv (by ring))
  have hd : deriv (helix r h) = fun x => !₂[-(r * Real.sin x), r * Real.cos x, h] :=
    funext fun x => (h1 x).deriv
  have h2 : ∀ x, deriv (deriv (helix r h)) x = !₂[-(r * Real.cos x), -(r * Real.sin x), 0] := by
    intro x
    rw [hd]
    exact (deriv3 ((Real.hasDerivAt_sin x).const_mul r).neg
      (((Real.hasDerivAt_cos x).const_mul r).congr_deriv (by ring)) (hasDerivAt_const x h)).deriv
  have hq : 0 < r ^ 2 + h ^ 2 := by positivity
  have hn : ∀ x, ‖deriv (helix r h) x‖ = √(r ^ 2 + h ^ 2) := fun x => by
    rw [hd, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_three]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq x
  have hn2 : ∀ x, ‖deriv (deriv (helix r h)) x‖ ^ 2 = r ^ 2 := fun x => by
    rw [h2, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq x
  have hin : ∀ x, ⟪deriv (helix r h) x, deriv (deriv (helix r h)) x⟫ = 0 := fun x => by
    rw [h2, hd]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hreg : Regular (helix r h) := by
    refine ⟨smooth3 (contDiff_const.mul Real.contDiff_cos) (contDiff_const.mul Real.contDiff_sin)
      (contDiff_const.mul contDiff_id), fun x h0 => ?_⟩
    have := hn x
    rw [h0, norm_zero] at this
    exact (Real.sqrt_pos.mpr hq).ne this
  refine ⟨hreg, ?_, fun x => ?_⟩
  · simp only [length, hn, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [curvature_formula hreg, hin, hn2, hn, Real.sq_sqrt hq.le]
    have e : (r ^ 2 + h ^ 2) * r ^ 2 - 0 ^ 2 = (√(r ^ 2 + h ^ 2) * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hq.le]; ring
    rw [e, Real.sqrt_sq (by positivity)]
    have := Real.sqrt_pos.mpr hq
    field_simp
    rw [Real.sq_sqrt hq.le]

/-- **§1.E, the round circle** of radius `r`: `L = 2πr`, `B = π/r`, and `L · B = 2π²`, the least
value that a closed curve can have. -/
theorem circle {r : ℝ} (hr : 0 < r) :
    length (helix r 0) 0 (2 * π) = 2 * π * r ∧ bending (helix r 0) 0 (2 * π) = π / r ∧
      length (helix r 0) 0 (2 * π) * bending (helix r 0) 0 (2 * π) = 2 * π ^ 2 := by
  obtain ⟨hreg, hL, hk⟩ := helix_curvature hr 0
  have e : √(r ^ 2 + 0 ^ 2) = r := by rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]
  rw [e] at hL
  have hB : bending (helix r 0) 0 (2 * π) = π / r := by
    simp only [bending, hk]
    rw [intervalIntegral.integral_const_mul]
    change 1 / 2 * ((r / (r ^ 2 + 0 ^ 2)) ^ 2 * length (helix r 0) 0 (2 * π)) = _
    rw [hL]
    field_simp
    ring
  refine ⟨hL, hB, ?_⟩
  rw [hL, hB]
  field_simp

/-- **§1.A, a crossing is allowed, a cusp is not.** The leaf `(x³ - 4x, x² - 4)` never stops and
passes twice through the origin; Neil's parabola `(x³, x²)` stops at `x = 0`. -/
theorem crossing_and_cusp :
    let leaf : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x ^ 3 - 4 * x, x ^ 2 - 4]
    let neil : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x ^ 3, x ^ 2]
    (∀ x, deriv leaf x ≠ 0) ∧ leaf (-2) = 0 ∧ leaf 2 = 0 ∧ deriv neil 0 = 0 := by
  intro leaf neil
  have h1 : ∀ x, HasDerivAt leaf !₂[3 * x ^ 2 - 4, 2 * x] x := fun x =>
    deriv2 (((hasDerivAt_pow 3 x).sub ((hasDerivAt_id' x).const_mul 4)).congr_deriv (by norm_num))
      (((hasDerivAt_pow 2 x).sub_const 4).congr_deriv (by norm_num))
  have h2 : HasDerivAt neil !₂[0, 0] 0 :=
    deriv2 ((hasDerivAt_pow 3 (0 : ℝ)).congr_deriv (by norm_num))
      ((hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num))
  refine ⟨fun x h0 => ?_, ?_, ?_, ?_⟩
  · rw [(h1 x).deriv] at h0
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h0
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h0
    simp at e0 e1
    rw [e1] at e0
    norm_num at e0
  · ext i; fin_cases i <;> simp [leaf] <;> norm_num
  · ext i; fin_cases i <;> simp [leaf] <;> norm_num
  · rw [h2.deriv]
    ext i; fin_cases i <;> simp

end Curves
