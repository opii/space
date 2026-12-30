/-
Line and surface integrals: Green, Gauss, Stokes
(lesson `line_surface_integrals_green_stokes`).

* Line integrals of the first kind (`lineFirst`) and of the second kind
  (`lineSecond`), a change of the parameter (`first_kind_change`,
  `second_kind_change`), a reversal (`reversal`, `change_backwards`).
* Potentials: `gradient_work`, the three equivalent statements
  (`potential_iff`), the test and Poincaré's lemma on convex sets
  (`test_in_plane`, `test_in_space`, `potential_by_rays`), and the hole that
  spoils it (`hole_circle`, `hole_no_potential`).
* Green's formula: for a rectangle (`green_rectangle`), for one patch
  (`patch_and_rim`), the inner sides that cancel (`inner_sides_cancel`), for a
  region cut into patches (`green`, `green_outflow`), a triangle
  (`green_triangle`), a ring (`green_ring`), the area from the rim
  (`area_by_rim`) and from the corners (`polygon_area`).
* Surfaces: `E`, `F`, `G`, the element of area (`area_element`), integrals of
  the first kind (`surfaceFirst`) and of the second kind (`flux`), the sphere,
  the torus, graphs, and Schwarz's lantern (`lantern_limits`).
* The formula of Gauss and Ostrogradsky: on the cube (`gauss_cube`), for one
  block (`block_and_faces`), for a body cut into blocks (`gauss`), for a ball
  (`gauss_ball`); the outflow of a small box (`outflow_small_box`); the flux
  `4π` of a point charge through every closed surface around it
  (`point_charge`).
* Stokes's formula: for one patch (`stokes_patch`), for patches glued along
  their sides (`stokes`), without a rim (`stokes_closed`), for a cap of the
  sphere (`stokes_cap`), the check on the half-sphere (`half_sphere`), and a
  field with an axis that every surface over the circle meets
  (`axis_is_met`).
* The operators: `curl_gradient`, `divergence_curl`, `mirror_curl`,
  `laplace_polar`, `harmonic_powers`.
* The answers of the six exercises (`ex_…`).

One method runs through the file: pull the integral back to the square or to
the cube, use Newton's and Leibniz's formula there, and let the inner sides
cancel.
-/
import Mathlib
import SpaceLean.IntroVectors
import SpaceLean.IntroIntegral
import SpaceLean.IntroDifferential

namespace IntroStokes

open MeasureTheory Set Filter Topology Real
open scoped RealInnerProductSpace Interval
open IntroVectors (E2 E3 cross)

/-! ## Two line integrals -/

section curves

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- **The line integral of the first kind**, `∫ f ds` along the curve `γ`,
`a ≤ t ≤ b`: the values of `f` times the lengths of the steps. -/
noncomputable def lineFirst (f : V → ℝ) (γ : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ t in a..b, f (γ t) * ‖deriv γ t‖

/-- **The line integral of the second kind**, `∫ F · dr` along the curve
`γ`, `a ≤ t ≤ b`: the field against the steps, the work of `F`. -/
noncomputable def lineSecond (F : V → V) (γ : ℝ → V) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ⟪F (γ t), deriv γ t⟫

private theorem within_eq {γ : ℝ → V} {a b t : ℝ} (ht : t ∈ Ioo a b) :
    derivWithin γ (Icc a b) t = deriv γ t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)

/-- With `f = 1` the integral of the first kind is the length of the curve:
the least upper bound of the lengths of the inscribed polygons. -/
theorem first_kind_length [CompleteSpace V] {γ : ℝ → V} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Icc a b)) :
    IsLUB {L | ∃ (n : ℕ) (x : ℕ → ℝ), x 0 = a ∧ x n = b ∧
      (∀ k < n, x k ≤ x (k + 1)) ∧
      L = ∑ k ∈ Finset.range n, ‖γ (x (k + 1)) - γ (x k)‖}
      (lineFirst (fun _ => 1) γ a b) := by
  have hc : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) := by
    rcases hab.eq_or_lt with rfl | h
    · rw [Icc_self]
      exact continuousOn_singleton _ _
    · exact hγ.continuousOn_derivWithin (uniqueDiffOn_Icc h) (by norm_num)
  have h := IntroIntegral.curve_length hab hγ.continuousOn
    (fun t ht => ((hγ.differentiableOn (by norm_num) t
      (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)) hc
  have e : lineFirst (fun _ => 1) γ a b =
      ∫ t in a..b, ‖derivWithin γ (Icc a b) t‖ := by
    refine intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => ?_
    simp [within_eq ht]
  rw [e]
  exact h

/-- The integral of the second kind is the integral of the first kind of the
component of the field along the unit tangent `γ' / ‖γ'‖`. -/
theorem second_by_first (F : V → V) (γ : ℝ → V) (a b : ℝ) :
    lineSecond F γ a b =
      ∫ t in a..b, ⟪F (γ t), ‖deriv γ t‖⁻¹ • deriv γ t⟫ * ‖deriv γ t‖ := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  by_cases h : deriv γ t = 0
  · simp [h]
  · have : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.2 h
    simp only [inner_smul_right]
    field_simp

/-- The number that Mathlib calls `curveIntegral` is the integral of the
second kind, for the 1-form `v ↦ ⟪F x, v⟫`. -/
theorem second_is_curveIntegral (F : V → V) {A B : V} (γ : Path A B) :
    lineSecond F γ.extend 0 1 =
      curveIntegral (fun x => innerSL ℝ (F x)) γ := by
  rw [curveIntegral_eq_intervalIntegral_deriv]
  rfl

/-- The derivative of a reparametrized curve, also where `φ` touches the
ends of `[a, b]`. -/
private theorem reparam_deriv {γ : ℝ → V} {φ : ℝ → ℝ} {a b c d t : ℝ}
    (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hφ : ContDiffOn ℝ 1 φ (Icc c d))
    (hm : MapsTo φ (Icc c d) (Icc a b)) (ht : t ∈ Ioo c d) :
    deriv (γ ∘ φ) t =
      deriv φ t • derivWithin γ (Icc a b) (φ t) := by
  have hn : Icc c d ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have htc : t ∈ Icc c d := Ioo_subset_Icc_self ht
  have h1 : HasDerivWithinAt φ (deriv φ t) (Icc c d) t := by
    have := (hφ.differentiableOn (by norm_num) t htc).hasDerivWithinAt
    rwa [within_eq ht] at this
  have h2 := (hγ.differentiableOn (by norm_num) (φ t)
    (hm htc)).hasDerivWithinAt
  exact ((h2.scomp t h1 hm).hasDerivAt hn).deriv

/-- **A change of parameter, second kind.** Let `φ` be a `C¹` map of
`[c, d]` into `[a, b]`. The integral of the second kind along `γ ∘ φ` depends
only on the ends of `φ`: a step back and forth cancels, and an exchange of
the ends changes the sign. -/
theorem second_kind_change {F : V → V} {γ : ℝ → V} {φ : ℝ → ℝ}
    {a b c d : ℝ} (hcd : c ≤ d) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hF : ContinuousOn F (γ '' Icc a b)) (hφ : ContDiffOn ℝ 1 φ (Icc c d))
    (hm : MapsTo φ (Icc c d) (Icc a b)) :
    lineSecond F (γ ∘ φ) c d = lineSecond F γ (φ c) (φ d) := by
  rcases hcd.eq_or_lt with rfl | hcd'
  · simp [lineSecond]
  have hφc : φ c ∈ Icc a b := hm (left_mem_Icc.2 hcd)
  have hφd : φ d ∈ Icc a b := hm (right_mem_Icc.2 hcd)
  rcases (hφc.1.trans hφc.2).eq_or_lt with rfl | hab
  · have h1 : φ c = a := le_antisymm hφc.2 hφc.1
    have h2 : φ d = a := le_antisymm hφd.2 hφd.1
    rw [h1, h2]
    have h0 : ∀ t ∈ Ioo c d, deriv (γ ∘ φ) t = 0 := by
      intro t ht
      have : (γ ∘ φ) =ᶠ[𝓝 t] fun _ => γ a := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        have := hm hs
        simp only [Icc_self, mem_singleton_iff] at this
        simp [this]
      rw [this.deriv_eq, deriv_const]
    unfold lineSecond
    rw [intervalIntegral.integral_congr_Ioo_of_le hcd
      (g := fun _ => 0) (fun t ht => by simp [h0 t ht])]
    simp
  have hud := uniqueDiffOn_Icc hab
  have hγ' : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) :=
    hγ.continuousOn_derivWithin hud (by norm_num)
  have hg : ContinuousOn
      (fun s => ⟪F (γ s), derivWithin γ (Icc a b) s⟫) (Icc a b) :=
    (hF.comp hγ.continuousOn (mapsTo_image _ _)).inner hγ'
  have hsub := intervalIntegral.integral_comp_mul_deriv''
    (f := φ) (f' := derivWithin φ (Icc c d)) (a := c) (b := d)
    (g := fun s => ⟪F (γ s), derivWithin γ (Icc a b) s⟫)
    (by rw [uIcc_of_le hcd]; exact hφ.continuousOn)
    (by
      intro x hx
      rw [min_eq_left hcd, max_eq_right hcd] at hx
      have h := (hφ.differentiableOn (by norm_num) x
        (Ioo_subset_Icc_self hx)).hasDerivWithinAt
      exact (h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (by
      rw [uIcc_of_le hcd]
      exact hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hcd')
        (by norm_num))
    (by
      rw [uIcc_of_le hcd]
      exact hg.mono (image_subset_iff.2 hm))
  have hL : lineSecond F (γ ∘ φ) c d = ∫ x in c..d,
      ((fun s => ⟪F (γ s), derivWithin γ (Icc a b) s⟫) ∘ φ) x
        * derivWithin φ (Icc c d) x := by
    refine intervalIntegral.integral_congr_Ioo_of_le hcd fun t ht => ?_
    simp only [Function.comp_apply]
    rw [reparam_deriv hγ hφ hm ht, inner_smul_right, within_eq ht]
    ring
  rw [hL, hsub]
  refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
  have ht' : t ∈ Ioo a b := by
    rw [uIoo_eq_union, mem_union] at ht
    rcases ht with h | h
    · exact ⟨hφc.1.trans_lt h.1, h.2.trans_le hφd.2⟩
    · exact ⟨hφd.1.trans_lt h.1, h.2.trans_le hφc.2⟩
  simp only [within_eq ht']

/-- **A change of parameter, first kind.** If `φ` maps `[c, d]` into
`[a, b]`, is `C¹` and never turns back, then the integral of the first kind
is the same. -/
theorem first_kind_change {f : V → ℝ} {γ : ℝ → V} {φ : ℝ → ℝ}
    {a b c d : ℝ} (hcd : c ≤ d) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hf : ContinuousOn f (γ '' Icc a b)) (hφ : ContDiffOn ℝ 1 φ (Icc c d))
    (hm : MapsTo φ (Icc c d) (Icc a b)) (hup : MonotoneOn φ (Icc c d)) :
    lineFirst f (γ ∘ φ) c d = lineFirst f γ (φ c) (φ d) := by
  rcases hcd.eq_or_lt with rfl | hcd'
  · simp [lineFirst]
  have hφc : φ c ∈ Icc a b := hm (left_mem_Icc.2 hcd)
  have hφd : φ d ∈ Icc a b := hm (right_mem_Icc.2 hcd)
  rcases (hφc.1.trans hφc.2).eq_or_lt with rfl | hab
  · have h1 : φ c = a := le_antisymm hφc.2 hφc.1
    have h2 : φ d = a := le_antisymm hφd.2 hφd.1
    rw [h1, h2]
    have h0 : ∀ t ∈ Ioo c d, deriv (γ ∘ φ) t = 0 := by
      intro t ht
      have : (γ ∘ φ) =ᶠ[𝓝 t] fun _ => γ a := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        have := hm hs
        simp only [Icc_self, mem_singleton_iff] at this
        simp [this]
      rw [this.deriv_eq, deriv_const]
    unfold lineFirst
    rw [intervalIntegral.integral_congr_Ioo_of_le hcd
      (g := fun _ => 0) (fun t ht => by simp [h0 t ht])]
    simp
  have hud := uniqueDiffOn_Icc hab
  have hγ' : ContinuousOn (derivWithin γ (Icc a b)) (Icc a b) :=
    hγ.continuousOn_derivWithin hud (by norm_num)
  have hg : ContinuousOn
      (fun s => f (γ s) * ‖derivWithin γ (Icc a b) s‖) (Icc a b) :=
    (hf.comp hγ.continuousOn (mapsTo_image _ _)).mul hγ'.norm
  have hsub := intervalIntegral.integral_comp_mul_deriv''
    (f := φ) (f' := derivWithin φ (Icc c d)) (a := c) (b := d)
    (g := fun s => f (γ s) * ‖derivWithin γ (Icc a b) s‖)
    (by rw [uIcc_of_le hcd]; exact hφ.continuousOn)
    (by
      intro x hx
      rw [min_eq_left hcd, max_eq_right hcd] at hx
      have h := (hφ.differentiableOn (by norm_num) x
        (Ioo_subset_Icc_self hx)).hasDerivWithinAt
      exact (h.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).hasDerivWithinAt)
    (by
      rw [uIcc_of_le hcd]
      exact hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hcd')
        (by norm_num))
    (by
      rw [uIcc_of_le hcd]
      exact hg.mono (image_subset_iff.2 hm))
  have hL : lineFirst f (γ ∘ φ) c d = ∫ x in c..d,
      ((fun s => f (γ s) * ‖derivWithin γ (Icc a b) s‖) ∘ φ) x
        * derivWithin φ (Icc c d) x := by
    refine intervalIntegral.integral_congr_Ioo_of_le hcd fun t ht => ?_
    simp only [Function.comp_apply]
    have h0 : 0 ≤ deriv φ t := by
      rw [← within_eq ht]
      exact hup.derivWithin_nonneg
    rw [reparam_deriv hγ hφ hm ht, norm_smul, within_eq ht,
      Real.norm_of_nonneg h0]
    ring
  rw [hL, hsub]
  refine intervalIntegral.integral_congr_uIoo fun t ht => ?_
  have ht' : t ∈ Ioo a b := by
    rw [uIoo_eq_union, mem_union] at ht
    rcases ht with h | h
    · exact ⟨hφc.1.trans_lt h.1, h.2.trans_le hφd.2⟩
    · exact ⟨hφd.1.trans_lt h.1, h.2.trans_le hφc.2⟩
  simp only [within_eq ht']

/-- **Reversal.** The curve run backwards, `t ↦ γ (a + b - t)`, has the same
integral of the first kind and the opposite integral of the second kind. -/
theorem reversal (f : V → ℝ) (F : V → V) (γ : ℝ → V) (a b : ℝ) :
    lineFirst f (fun t => γ (a + b - t)) a b = lineFirst f γ a b ∧
    lineSecond F (fun t => γ (a + b - t)) a b = -lineSecond F γ a b := by
  have hd : ∀ t, deriv (fun t => γ (a + b - t)) t = -deriv γ (a + b - t) :=
    fun t => deriv_comp_const_sub ..
  constructor
  · unfold lineFirst
    simp only [hd, norm_neg]
    rw [intervalIntegral.integral_comp_sub_left
      (fun t => f (γ t) * ‖deriv γ t‖) (a + b)]
    simp
  · unfold lineSecond
    simp only [hd, inner_neg_right, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_sub_left
      (fun t => ⟪F (γ t), deriv γ t⟫) (a + b)]
    simp

/-- A decreasing change of parameter keeps the integral of the first kind and
changes the sign of the integral of the second kind. -/
theorem change_backwards {f : V → ℝ} {F : V → V} {γ : ℝ → V} {φ : ℝ → ℝ}
    {a b c d : ℝ} (hcd : c ≤ d) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hf : ContinuousOn f (γ '' Icc a b))
    (hF : ContinuousOn F (γ '' Icc a b)) (hφ : ContDiffOn ℝ 1 φ (Icc c d))
    (hm : MapsTo φ (Icc c d) (Icc a b)) (hdown : AntitoneOn φ (Icc c d))
    (hc : φ c = b) (hd : φ d = a) :
    lineFirst f (γ ∘ φ) c d = lineFirst f γ a b ∧
    lineSecond F (γ ∘ φ) c d = -lineSecond F γ a b := by
  constructor
  · have hr : MapsTo (fun s => c + d - s) (Icc c d) (Icc c d) :=
      fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h := first_kind_change (φ := fun s => φ (c + d - s)) hcd hγ hf
      (hφ.comp (contDiffOn_const.sub contDiffOn_id) hr) (hm.comp hr)
      (fun s hs t ht hst => hdown (hr ht) (hr hs) (by linarith))
    simp only [add_sub_cancel_left, add_sub_cancel_right, hc, hd] at h
    rw [← h, ← (reversal f F (γ ∘ φ) c d).1]
    rfl
  · rw [second_kind_change hcd hγ hF hφ hm, hc, hd]
    exact intervalIntegral.integral_symm _ _

end curves

private theorem deriv2 {x y : ℝ → ℝ} {x' y' t : ℝ} (hx : HasDerivAt x x' t)
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun t => (!₂[x t, y t] : E2)) !₂[x', y'] t := by
  have h : HasDerivAt (fun t => ![x t, y t]) ![x', y'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h

private theorem deriv3 {x y z : ℝ → ℝ} {x' y' z' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hz : HasDerivAt z z' t) :
    HasDerivAt (fun t => (!₂[x t, y t, z t] : E3)) !₂[x', y', z'] t := by
  have h : HasDerivAt (fun t => ![x t, y t, z t]) ![x', y', z'] t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
    |>.hasFDerivAt.comp_hasDerivAt t h

private theorem smooth2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) :
    ContDiff ℝ n fun p => (!₂[f p, g p] : E2) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hf
  · exact hg

private theorem smooth3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f g h : E → ℝ} (hf : ContDiff ℝ n f)
    (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n fun p => (!₂[f p, g p, h p] : E3) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

private theorem inner2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem inner3 (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private theorem norm2 (x y : ℝ) : ‖(!₂[x, y] : E2)‖ = √(x ^ 2 + y ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

private theorem norm3 (x y z : ℝ) :
    ‖(!₂[x, y, z] : E3)‖ = √(x ^ 2 + y ^ 2 + z ^ 2) := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

/-- In the plane the integral of the second kind is `∫ P dx + Q dy`. -/
theorem second_in_plane (F : E2 → E2) {x y x' y' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t) :
    lineSecond F (fun t => !₂[x t, y t]) a b =
      ∫ t in a..b, F !₂[x t, y t] 0 * x' t + F !₂[x t, y t] 1 * y' t := by
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => ?_
  simp only [(deriv2 (hx t ht) (hy t ht)).deriv, inner2]
  simp

/-- In space the integral of the second kind is `∫ F₁ dx + F₂ dy + F₃ dz`. -/
theorem second_in_space (F : E3 → E3) {x y z x' y' z' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ∀ t ∈ Ioo a b, HasDerivAt x (x' t) t)
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hz : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t) :
    lineSecond F (fun t => !₂[x t, y t, z t]) a b =
      ∫ t in a..b, F !₂[x t, y t, z t] 0 * x' t
        + F !₂[x t, y t, z t] 1 * y' t + F !₂[x t, y t, z t] 2 * z' t := by
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => ?_
  simp only [(deriv3 (hx t ht) (hy t ht) (hz t ht)).deriv, inner3]
  simp

/-- The same in the plane, for a curve given on the whole line. -/
private theorem plane_form (F : E2 → E2) {x y x' y' : ℝ → ℝ} (a b : ℝ)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t) :
    lineSecond F (fun t => !₂[x t, y t]) a b =
      ∫ t in a..b, F !₂[x t, y t] 0 * x' t + F !₂[x t, y t] 1 * y' t := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [(deriv2 (hx t) (hy t)).deriv, inner2]
  simp

/-- The same in space, for a curve given on the whole line. -/
private theorem space_form (F : E3 → E3) {x y z x' y' z' : ℝ → ℝ} (a b : ℝ)
    (hx : ∀ t, HasDerivAt x (x' t) t) (hy : ∀ t, HasDerivAt y (y' t) t)
    (hz : ∀ t, HasDerivAt z (z' t) t) :
    lineSecond F (fun t => !₂[x t, y t, z t]) a b =
      ∫ t in a..b, F !₂[x t, y t, z t] 0 * x' t
        + F !₂[x t, y t, z t] 1 * y' t + F !₂[x t, y t, z t] 2 * z' t := by
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [(deriv3 (hx t) (hy t) (hz t)).deriv, inner3]
  simp

/-- The circle of radius `R` about `0`, run anticlockwise. -/
noncomputable def circle (R t : ℝ) : E2 := !₂[R * cos t, R * sin t]

private theorem circle_smooth (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (circle R) :=
  smooth2 (contDiff_const.mul contDiff_cos) (contDiff_const.mul contDiff_sin)

private theorem circle_deriv (R t : ℝ) :
    HasDerivAt (circle R) !₂[-(R * sin t), R * cos t] t := by
  have h1 : HasDerivAt (fun t => R * cos t) (-(R * sin t)) t := by
    convert (hasDerivAt_cos t).const_mul R using 1
    ring
  exact deriv2 h1 ((hasDerivAt_sin t).const_mul R)

private theorem circle_speed {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    ‖deriv (circle R) t‖ = R := by
  rw [(circle_deriv R t).deriv, norm2]
  rw [show (-(R * sin t)) ^ 2 + (R * cos t) ^ 2 = R ^ 2 by
    linear_combination R ^ 2 * sin_sq_add_cos_sq t]
  exact sqrt_sq hR

/-- **A wire bent into a half circle** of radius `R`: its length is `π R`,
the integral of the height is `∫ y ds = 2 R²`, and the mean height, the
height of the centre of mass of a homogeneous wire, is `2 R / π`. -/
theorem half_circle_wire {R : ℝ} (hR : 0 < R) :
    lineFirst (fun _ => 1) (circle R) 0 π = π * R ∧
    lineFirst (fun p => p 1) (circle R) 0 π = 2 * R ^ 2 ∧
    lineFirst (fun p => p 1) (circle R) 0 π /
      lineFirst (fun _ => 1) (circle R) 0 π = 2 * R / π := by
  have h1 : lineFirst (fun _ => 1) (circle R) 0 π = π * R := by
    simp [lineFirst, circle_speed hR.le]
  have h2 : lineFirst (fun p => p 1) (circle R) 0 π = 2 * R ^ 2 := by
    simp only [lineFirst, circle_speed hR.le]
    simp only [circle, PiLp.toLp_apply, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show (fun t => R * sin t * R) = fun t => R ^ 2 * sin t by
      funext t; ring, intervalIntegral.integral_const_mul, integral_sin]
    simp
    ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  field_simp

/-- The field `(-y, x)`, the velocities of a rotation of the plane. -/
noncomputable def turning (p : E2) : E2 := !₂[-p 1, p 0]

/-- The work of `(-y, x)` from `(1, 0)` to `(0, 1)` depends on the way: it is
`π / 2` along the quarter of the circle and `1` along the segment. -/
theorem two_works :
    lineSecond turning (circle 1) 0 (π / 2) = π / 2 ∧
    lineSecond turning (fun t => !₂[1 - t, t]) 0 1 = 1 ∧
    circle 1 0 = !₂[1, 0] ∧ circle 1 (π / 2) = !₂[0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lineSecond
    simp only [(circle_deriv 1 _).deriv, inner2]
    simp only [turning, circle, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul]
    rw [show (fun t => -sin t * -sin t + cos t * cos t) = fun _ => 1 by
      funext t; linear_combination sin_sq_add_cos_sq t]
    simp
  · rw [plane_form turning (x := fun t => 1 - t) (y := fun t => t)
      (x' := fun _ => -1) (y' := fun _ => 1) 0 1
      (fun t => by simpa using (hasDerivAt_id t).const_sub 1)
      (fun t => hasDerivAt_id t)]
    simp [turning]
  · simp [circle]
  · simp [circle]

/-- **What the field `(-y, x)` measures.** For a curve with the polar
coordinates `r` and `φ` its work is `∫ r² φ' dt`, twice the area that the
segment from `0` to the moving point sweeps out. -/
theorem work_sweeps {r φ r' φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hr : ∀ t ∈ Ioo a b, HasDerivAt r (r' t) t)
    (hφ : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t) :
    lineSecond turning (fun t => !₂[r t * cos (φ t), r t * sin (φ t)]) a b
      = ∫ t in a..b, r t ^ 2 * φ' t := by
  rw [second_in_plane turning (x := fun t => r t * cos (φ t))
    (y := fun t => r t * sin (φ t)) hab
    (fun t ht => (hr t ht).mul ((hφ t ht).cos))
    (fun t ht => (hr t ht).mul ((hφ t ht).sin))]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [turning, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination r t ^ 2 * φ' t * sin_sq_add_cos_sq (φ t)

/-! ## Potentials -/

section potentials

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The inner product as a linear map into the linear forms. -/
private noncomputable def dot : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ

private theorem dot_apply (u v : V) : dot u v = ⟪u, v⟫ := rfl

/-- The works of the field `F` along the curves in `U` that lead from `A` to
`B` and consist of finitely many `C¹` pieces. -/
inductive Work (U : Set V) (F : V → V) : V → V → ℝ → Prop
  | piece (γ : ℝ → V) (a b : ℝ) (hab : a ≤ b)
      (hγ : ContDiffOn ℝ 1 γ (Icc a b)) (hU : MapsTo γ (Icc a b) U) :
      Work U F (γ a) (γ b) (lineSecond F γ a b)
  | join {A B C : V} {w w' : ℝ} (h : Work U F A B w)
      (h' : Work U F B C w') : Work U F A C (w + w')

private theorem Work.start_mem {U : Set V} {F : V → V} {A B : V} {w : ℝ}
    (h : Work U F A B w) : A ∈ U := by
  induction h with
  | piece γ a b hab hγ hU => exact hU (left_mem_Icc.2 hab)
  | join _ _ h _ => exact h

private theorem Work.rest {U : Set V} {F : V → V} {A : V} (hA : A ∈ U) :
    Work U F A A 0 := by
  have h := Work.piece (U := U) (F := F) (fun _ => A) 0 1 zero_le_one
    contDiffOn_const (fun _ _ => hA)
  simpa [lineSecond] using h

/-- The way back has the opposite work. -/
theorem Work.back {U : Set V} {F : V → V} {A B : V} {w : ℝ}
    (h : Work U F A B w) : Work U F B A (-w) := by
  induction h with
  | piece γ a b hab hγ hU =>
    have hr : MapsTo (fun t => a + b - t) (Icc a b) (Icc a b) :=
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := Work.piece (U := U) (F := F) (fun t => γ (a + b - t)) a b hab
      (hγ.comp (contDiffOn_const.sub contDiffOn_id) hr) (hU.comp hr)
    rw [(reversal (fun _ => 0) F γ a b).2] at h
    simpa using h
  | join _ _ h h' =>
    have := h'.join h
    rwa [← neg_add_rev] at this

variable [CompleteSpace V]

/-- The function `f` is a potential of the field `F` on the set `U`: the
field is the gradient of `f`. -/
def IsPotential (U : Set V) (F : V → V) (f : V → ℝ) : Prop :=
  ∀ x ∈ U, HasGradientAt f (F x) x

/-- **Newton and Leibniz along a curve.** The work of a gradient is the
difference of the values of the potential at the ends. -/
theorem gradient_work {U : Set V} {F : V → V} {f : V → ℝ}
    (hf : IsPotential U F f) (hF : ContinuousOn F U) {γ : ℝ → V} {a b : ℝ}
    (hab : a ≤ b) (hγ : ContDiffOn ℝ 1 γ (Icc a b))
    (hU : MapsTo γ (Icc a b) U) :
    lineSecond F γ a b = f (γ b) - f (γ a) := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp [lineSecond]
  have hud := uniqueDiffOn_Icc hab'
  have hc : ContinuousOn
      (fun t => ⟪F (γ t), derivWithin γ (Icc a b) t⟫) (Icc a b) :=
    (hF.comp hγ.continuousOn hU).inner
      (hγ.continuousOn_derivWithin hud (by norm_num))
  have hi : IntervalIntegrable (fun t => ⟪F (γ t), deriv γ t⟫) volume
      a b := by
    refine (hc.intervalIntegrable_of_Icc hab).congr_uIoo ?_
    intro t ht
    rw [uIoo_of_le hab] at ht
    simp only [within_eq ht]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := fun t => f (γ t)) ?_ ?_ hi
  · intro t ht
    exact ((hf (γ t) (hU ht)).differentiableAt.continuousAt
      |>.comp_continuousWithinAt (hγ.continuousOn t ht))
  · intro t ht
    have h1 : HasDerivAt γ (deriv γ t) t :=
      ((hγ.differentiableOn (by norm_num) t
        (Ioo_subset_Icc_self ht)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
    have h2 := (hf (γ t) (hU (Ioo_subset_Icc_self ht))).hasFDerivAt
    have h3 := h2.comp_hasDerivAt t h1
    rwa [InnerProductSpace.toDual_apply_apply] at h3

/-- The work of a gradient along a curve of finitely many pieces. -/
theorem gradient_pieces {U : Set V} {F : V → V} {f : V → ℝ}
    (hf : IsPotential U F f) (hF : ContinuousOn F U) {A B : V} {w : ℝ}
    (h : Work U F A B w) : w = f B - f A := by
  induction h with
  | piece γ a b hab hγ hU => exact gradient_work hf hF hab hγ hU
  | join _ _ h h' => rw [h, h']; ring

omit [CompleteSpace V] in
/-- The work along the segment from `x` to `y`. -/
private theorem work_segment {U : Set V} (F : V → V) {x y : V}
    (h : segment ℝ x y ⊆ U) :
    Work U F x y (curveIntegral (fun z => innerSL ℝ (F z))
      (Path.segment x y)) := by
  have h1 := Work.piece (U := U) (F := F) (AffineMap.lineMap x y) 0 1
    zero_le_one (ContDiff.contDiffOn (by fun_prop)) (by
      intro t ht
      apply h
      rw [segment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩)
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h1
  convert h1 using 1
  rw [curveIntegral_segment]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp [AffineMap.hasDerivAt_lineMap.deriv]

/-- **When a field has a potential.** Let `F` be continuous on the open set
`U`. Three statements are equivalent: `F` has a potential on `U`; the work
between two points does not depend on the way in `U`; the work along every
closed curve in `U` is zero. -/
theorem potential_iff {U : Set V} (hU : IsOpen U) {F : V → V}
    (hF : ContinuousOn F U) :
    List.TFAE [∃ f, IsPotential U F f,
      ∀ A B w w', Work U F A B w → Work U F A B w' → w = w',
      ∀ A w, Work U F A A w → w = 0] := by
  tfae_have 1 → 2 := by
    rintro ⟨f, hf⟩ A B w w' h h'
    rw [gradient_pieces hf hF h, gradient_pieces hf hF h']
  tfae_have 2 → 3 := fun h A w hw => h A A w 0 hw (Work.rest hw.start_mem)
  tfae_have 3 → 2 := by
    intro h A B w w' hw hw'
    have := h A _ (hw.join hw'.back)
    linarith
  tfae_have 2 → 1 := by
    intro h
    -- the points that can be joined with `x`, and one of them, chosen once
    let P : V → V → Prop := fun x z => ∃ w, Work U F z x w
    let o : V → V := fun x => Classical.epsilon (P x)
    let f : V → ℝ := fun x => Classical.epsilon (Work U F (o x) x)
    have ho : ∀ x ∈ U, Work U F (o x) x (f x) := fun x hx =>
      Classical.epsilon_spec
        (Classical.epsilon_spec (p := P x) ⟨x, 0, Work.rest hx⟩)
    have hsame : ∀ x y w, Work U F x y w → o x = o y := by
      intro x y w hw
      have : P x = P y := by
        funext z
        exact propext ⟨fun ⟨v, hv⟩ => ⟨_, hv.join hw⟩,
          fun ⟨v, hv⟩ => ⟨_, hv.join hw.back⟩⟩
      simp only [o, this]
    refine ⟨f, fun x hx => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    have hloc : f =ᶠ[𝓝 x] fun y => f x +
        curveIntegral (fun z => innerSL ℝ (F z)) (Path.segment x y) := by
      filter_upwards [Metric.ball_mem_nhds x hε] with y hy
      have hs : Work U F x y _ := work_segment F
        (((convex_ball x ε).segment_subset (Metric.mem_ball_self hε)
          hy).trans hball)
      have h1 := (ho x hx).join hs
      have h2 := ho y (hball hy)
      rw [← hsame x y _ hs] at h2
      exact h _ _ _ _ h2 h1
    have hd : HasFDerivAt (fun y => f x +
        curveIntegral (fun z => innerSL ℝ (F z)) (Path.segment x y))
        (innerSL ℝ (F x)) x := by
      refine HasFDerivAt.const_add _
        (HasFDerivAt.curveIntegral_segment_source' ?_)
      filter_upwards [hU.mem_nhds hx] with z hz
      exact (innerSL ℝ).continuous.continuousAt.comp
        (hF.continuousAt (hU.mem_nhds hz))
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hd.congr_of_eventuallyEq hloc
  tfae_finish

/-- **The test, necessary.** If a field with a potential is differentiable at
a point of the open set `U`, then its derivative there is symmetric. -/
theorem test_necessary {U : Set V} (hU : IsOpen U) {F : V → V} {f : V → ℝ}
    (hf : IsPotential U F f) {x : V} (hx : x ∈ U)
    (hd : DifferentiableAt ℝ F x) (u v : V) :
    ⟪fderiv ℝ F x u, v⟫ = ⟪fderiv ℝ F x v, u⟫ := by
  have h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt f (innerSL ℝ (F y)) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hf y hy).hasFDerivAt
  have h2 : HasFDerivAt (fun y => innerSL ℝ (F y))
      (dot.comp (fderiv ℝ F x)) x :=
    dot.hasFDerivAt.comp x hd.hasFDerivAt
  exact second_derivative_symmetric_of_eventually h1 h2 u v

/-- **The test, sufficient on a convex set** (the lemma of Poincaré). If `F`
is differentiable on an open convex set and its derivative is symmetric at
every point, then `F` has a potential there. -/
theorem test_sufficient {U : Set V} (hU : IsOpen U) (hc : Convex ℝ U)
    {F : V → V} (hd : DifferentiableOn ℝ F U)
    (h : ∀ x ∈ U, ∀ u v, ⟪fderiv ℝ F x u, v⟫ = ⟪fderiv ℝ F x v, u⟫) :
    ∃ f, IsPotential U F f := by
  have h2 : ∀ x ∈ U, HasFDerivAt (fun y => innerSL ℝ (F y))
      (dot.comp (fderiv ℝ F x)) x :=
    fun x hx => dot.hasFDerivAt.comp x
      (hd.differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  obtain ⟨f, hf⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (ω := fun y => innerSL ℝ (F y))
    (fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt)
    (fun x hx u v => by
      rw [(h2 x hx).fderiv]
      exact h x hx u v)
  exact ⟨f, fun x hx => (hasGradientAt_iff_hasFDerivAt).2 (hf x hx)⟩

end potentials

/-! ## Partial derivatives, the curl and the test in coordinates -/

/-- The partial derivative `∂F_i/∂x_j` of a field at the point `p`. -/
noncomputable def partialD {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (i j : Fin n)
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ F p (EuclideanSpace.single j 1) i

/-- The partial derivative is an ordinary derivative along the axis `j`. -/
theorem partialD_line {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F p)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => F (p + t • EuclideanSpace.single j 1) i)
      (partialD F i j p) 0 := by
  have h1 : HasDerivAt
      (fun t : ℝ => p + t • (EuclideanSpace.single j 1 :
        EuclideanSpace ℝ (Fin n))) (EuclideanSpace.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (EuclideanSpace.single j (1 : ℝ))).const_add p
  have h2 : HasFDerivAt F (fderiv ℝ F p)
      (p + (0 : ℝ) • EuclideanSpace.single j 1) := by
    simpa using hF.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    |>.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3

private theorem partialD_of {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F p)
    {i j : Fin n} {d : ℝ}
    (h : HasDerivAt (fun t : ℝ => F (p + t • EuclideanSpace.single j 1) i)
      d 0) : partialD F i j p = d :=
  (partialD_line hF i j).unique h

/-- The curl of a plane field `(P, Q)`: the number `∂Q/∂x - ∂P/∂y`. -/
noncomputable def curl2 (F : E2 → E2) (p : E2) : ℝ :=
  partialD F 1 0 p - partialD F 0 1 p

/-- The curl of a field in space. -/
noncomputable def curl (F : E3 → E3) (p : E3) : E3 :=
  !₂[partialD F 2 1 p - partialD F 1 2 p,
    partialD F 0 2 p - partialD F 2 0 p,
    partialD F 1 0 p - partialD F 0 1 p]

private theorem fderiv_coord {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    fderiv ℝ F p u i = ∑ j, u j * partialD F i j p := by
  have h : u = ∑ j, u j • (EuclideanSpace.single j 1 :
      EuclideanSpace ℝ (Fin n)) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp [map_sum, partialD, Finset.sum_apply]

/-- **What the curl measures, in the plane.** For all vectors `u`, `v` the
difference `⟨DF u, v⟩ - ⟨DF v, u⟩` is the curl times `det (u, v)`. -/
theorem curl2_meaning (F : E2 → E2) (p u v : E2) :
    ⟪fderiv ℝ F p u, v⟫ - ⟪fderiv ℝ F p v, u⟫ =
      curl2 F p * (u 0 * v 1 - u 1 * v 0) := by
  simp only [inner2, fderiv_coord, Fin.sum_univ_two, curl2]
  ring

/-- **What the curl measures, in space.** For all vectors `u`, `v` the
difference `⟨DF u, v⟩ - ⟨DF v, u⟩` is `⟨∇ × F, u × v⟩`. -/
theorem curl_meaning (F : E3 → E3) (p u v : E3) :
    ⟪fderiv ℝ F p u, v⟫ - ⟪fderiv ℝ F p v, u⟫ = ⟪curl F p, cross u v⟫ := by
  simp only [inner3, fderiv_coord, Fin.sum_univ_three, curl, cross]
  simp
  ring

/-- The derivative of a plane field is symmetric exactly when
`∂Q/∂x = ∂P/∂y`; that of a field in space exactly when its curl is zero. -/
theorem symmetric_iff_curl (F : E2 → E2) (p : E2) (G : E3 → E3) (q : E3) :
    ((∀ u v, ⟪fderiv ℝ F p u, v⟫ = ⟪fderiv ℝ F p v, u⟫) ↔
      partialD F 1 0 p = partialD F 0 1 p) ∧
    ((∀ u v, ⟪fderiv ℝ G q u, v⟫ = ⟪fderiv ℝ G q v, u⟫) ↔
      curl G q = 0) := by
  constructor
  · constructor
    · intro h
      have h1 := curl2_meaning F p !₂[1, 0] !₂[0, 1]
      rw [h, sub_self] at h1
      simp [curl2] at h1
      linarith
    · intro h u v
      have h1 := curl2_meaning F p u v
      rw [curl2, h, sub_self, zero_mul] at h1
      linarith
  · constructor
    · intro h
      ext i
      have h0 : ∀ u v : E3, ⟪curl G q, cross u v⟫ = 0 := by
        intro u v
        rw [← curl_meaning, h, sub_self]
      fin_cases i
      · simpa [inner3, cross] using h0 !₂[0, 1, 0] !₂[0, 0, 1]
      · simpa [inner3, cross] using h0 !₂[0, 0, 1] !₂[1, 0, 0]
      · simpa [inner3, cross] using h0 !₂[1, 0, 0] !₂[0, 1, 0]
    · intro h u v
      have h1 := curl_meaning G q u v
      rw [h, inner_zero_left] at h1
      linarith

/-- **The test in the plane.** On an open convex set a differentiable field
`(P, Q)` has a potential exactly when `∂Q/∂x = ∂P/∂y` at every point. -/
theorem test_in_plane {U : Set E2} (hU : IsOpen U) (hc : Convex ℝ U)
    {F : E2 → E2} (hd : DifferentiableOn ℝ F U) :
    (∃ f, IsPotential U F f) ↔
      ∀ p ∈ U, partialD F 1 0 p = partialD F 0 1 p := by
  constructor
  · rintro ⟨f, hf⟩ p hp
    exact (symmetric_iff_curl F p (fun x => x) 0).1.1 fun u v =>
      test_necessary hU hf hp (hd.differentiableAt (hU.mem_nhds hp)) u v
  · intro h
    exact test_sufficient hU hc hd fun p hp =>
      (symmetric_iff_curl F p (fun x => x) 0).1.2 (h p hp)

/-- **The test in space.** On an open convex set a differentiable field has a
potential exactly when its curl is zero at every point. -/
theorem test_in_space {U : Set E3} (hU : IsOpen U) (hc : Convex ℝ U)
    {F : E3 → E3} (hd : DifferentiableOn ℝ F U) :
    (∃ f, IsPotential U F f) ↔ ∀ p ∈ U, curl F p = 0 := by
  constructor
  · rintro ⟨f, hf⟩ p hp
    exact (symmetric_iff_curl (fun x => x) 0 F p).2.1 fun u v =>
      test_necessary hU hf hp (hd.differentiableAt (hU.mem_nhds hp)) u v
  · intro h
    exact test_sufficient hU hc hd fun p hp =>
      (symmetric_iff_curl (fun x => x) 0 F p).2.2 (h p hp)

/-- A potential on a convex set, by a formula: the work along the segments
that start at a fixed point `o`. -/
theorem potential_by_rays {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hc : Convex ℝ U)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hd : DifferentiableOn ℝ F U)
    (h : ∀ x ∈ U, ∀ u v, ⟪fderiv ℝ F x u, v⟫ = ⟪fderiv ℝ F x v, u⟫)
    {o : EuclideanSpace ℝ (Fin n)} (ho : o ∈ U) :
    IsPotential U F fun x =>
      ∫ t in (0 : ℝ)..1, ⟪F (o + t • (x - o)), x - o⟫ := by
  obtain ⟨g, hg⟩ := test_sufficient hU hc hd h
  have hw : ∀ x ∈ U,
      ∫ t in (0 : ℝ)..1, ⟪F (o + t • (x - o)), x - o⟫ = g x - g o := by
    intro x hx
    have hγ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => o + t • (x - o))
        (x - o) t := by
      intro t
      simpa using ((hasDerivAt_id t).smul_const (x - o)).const_add o
    have h1 := gradient_work hg hd.continuousOn
      (γ := fun t : ℝ => o + t • (x - o)) zero_le_one
      (ContDiff.contDiffOn (by fun_prop)) (by
        intro t ht
        refine hc.segment_subset ho hx ?_
        rw [segment_eq_image']
        exact ⟨t, ht, rfl⟩)
    simp only [lineSecond, (hγ _).deriv] at h1
    simpa using h1
  intro x hx
  refine ((hg x hx).hasFDerivAt.sub_const (g o)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hx] with y hy using hw y hy

private theorem grad2 {f : E2 → ℝ} {p : E2} {a b : ℝ}
    (h : HasFDerivAt f (a • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)
      + b • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)) p) :
    HasGradientAt f !₂[a, b] p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  ext v
  simp [inner2]

private theorem coord {n : ℕ} (i : Fin n) (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) => q i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) p :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt

/-- The field `(2xy, x² + 3y²)` of the worked example. -/
noncomputable def exampleField (p : E2) : E2 :=
  !₂[2 * p 0 * p 1, p 0 ^ 2 + 3 * p 1 ^ 2]

/-- **The worked example.** The field `(2xy, x² + 3y²)` has the potential
`x²y + y³`; its work from `(0, 0)` to `(1, 2)` along every curve is `10`; the
formula with the segments from `0` gives the same potential. -/
theorem potential_example :
    IsPotential univ exampleField (fun p => p 0 ^ 2 * p 1 + p 1 ^ 3) ∧
    (∀ w, Work univ exampleField !₂[0, 0] !₂[1, 2] w → w = 10) ∧
    ∀ p : E2, ∫ t in (0 : ℝ)..1, ⟪exampleField (t • p), p⟫ =
      p 0 ^ 2 * p 1 + p 1 ^ 3 := by
  have h1 : IsPotential univ exampleField
      (fun p => p 0 ^ 2 * p 1 + p 1 ^ 3) := by
    intro p _
    refine grad2 ?_
    have h : HasFDerivAt (fun p : E2 => p 0 ^ 2 * p 1 + p 1 ^ 3) _ p :=
      (((coord 0 p).pow 2).mul (coord 1 p)).add ((coord 1 p).pow 3)
    refine h.congr_fderiv ?_
    ext v
    simp
    ring
  refine ⟨h1, fun w hw => ?_, fun p => ?_⟩
  · have hc : Continuous exampleField :=
      (smooth2 (n := 0) (by fun_prop) (by fun_prop)).continuous
    rw [gradient_pieces h1 hc.continuousOn hw]
    simp
    norm_num
  · have h : ∀ t : ℝ, ⟪exampleField (t • p), p⟫ =
        t ^ 2 * (3 * (p 0 ^ 2 * p 1 + p 1 ^ 3)) := by
      intro t
      simp only [exampleField, inner2]
      simp
      ring
    simp only [h, intervalIntegral.integral_mul_const, integral_pow]
    norm_num
    ring

/-- The field `(-y, x) / (x² + y²)` with a hole at the origin. -/
noncomputable def hole (p : E2) : E2 :=
  !₂[-p 1 / (p 0 ^ 2 + p 1 ^ 2), p 0 / (p 0 ^ 2 + p 1 ^ 2)]

private theorem sq_pos {p : E2} (hp : p ≠ 0) : 0 < p 0 ^ 2 + p 1 ^ 2 := by
  by_contra h
  apply hp
  have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

private theorem hole_differentiable {p : E2} (hp : p ≠ 0) :
    DifferentiableAt ℝ hole p := by
  have h := (sq_pos hp).ne'
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i
  · change DifferentiableAt ℝ
      (fun q : E2 => -q 1 / (q 0 ^ 2 + q 1 ^ 2)) p
    fun_prop (disch := exact h)
  · change DifferentiableAt ℝ
      (fun q : E2 => q 0 / (q 0 ^ 2 + q 1 ^ 2)) p
    fun_prop (disch := exact h)

/-- **The hole, the test.** Away from the origin the field
`(-y, x) / (x² + y²)` satisfies `∂Q/∂x = ∂P/∂y`; both sides are
`(y² - x²) / (x² + y²)²`. -/
theorem hole_test {p : E2} (hp : p ≠ 0) :
    partialD hole 1 0 p = (p 1 ^ 2 - p 0 ^ 2) / (p 0 ^ 2 + p 1 ^ 2) ^ 2 ∧
    partialD hole 0 1 p = (p 1 ^ 2 - p 0 ^ 2) / (p 0 ^ 2 + p 1 ^ 2) ^ 2 := by
  have h := (sq_pos hp).ne'
  constructor
  · refine partialD_of (hole_differentiable hp) ?_
    have h1 : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    have h2 := h1.div ((h1.pow 2).add_const (p 1 ^ 2)) (by simpa using h)
    convert h2 using 1
    · funext t
      simp [hole]
    · simp
      ring
  · refine partialD_of (hole_differentiable hp) ?_
    have h1 : HasDerivAt (fun t : ℝ => p 1 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 1)
    have h2 := h1.neg.div ((h1.pow 2).const_add (p 0 ^ 2)) (by simpa using h)
    convert h2 using 1
    · funext t
      simp [hole]
    · simp
      ring

/-- **The hole counts turns.** Along a curve with the polar coordinates
`r > 0` and `φ` the integral of `(-y, x) / (x² + y²)` is the growth of the
angle, `φ(b) - φ(a)`. -/
theorem hole_angle {r φ r' φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hr : ∀ t ∈ Ioo a b, HasDerivAt r (r' t) t)
    (hφ : ∀ t ∈ Ioo a b, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ (Icc a b)) (hφ' : ContinuousOn φ' (Icc a b))
    (hpos : ∀ t ∈ Ioo a b, 0 < r t) :
    lineSecond hole (fun t => !₂[r t * cos (φ t), r t * sin (φ t)]) a b
      = φ b - φ a := by
  rw [second_in_plane hole (x := fun t => r t * cos (φ t))
    (y := fun t => r t * sin (φ t)) hab
    (fun t ht => (hr t ht).mul ((hφ t ht).cos))
    (fun t ht => (hr t ht).mul ((hφ t ht).sin))]
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hφ
    (hφ'.intervalIntegrable_of_Icc hab)]
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun t ht => ?_
  have hs := sin_sq_add_cos_sq (φ t)
  have h0 := (hpos t ht).ne'
  have h1 : (r t * cos (φ t)) ^ 2 + (r t * sin (φ t)) ^ 2 = r t ^ 2 := by
    linear_combination r t ^ 2 * hs
  simp only [hole, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h1]
  field_simp
  linear_combination r t * φ' t * hs

/-- Once around any circle about the origin the integral of the field
`(-y, x) / (x² + y²)` is `2π`. -/
theorem hole_circle {R : ℝ} (hR : 0 < R) :
    lineSecond hole (circle R) 0 (2 * π) = 2 * π := by
  have h : lineSecond hole (circle R) 0 (2 * π) = 2 * π - 0 :=
    hole_angle (r := fun _ => R) (φ := fun t => t) (r' := fun _ => 0)
      (φ' := fun _ => 1) (by positivity) (fun t _ => hasDerivAt_const t R)
      (fun t _ => hasDerivAt_id t) continuousOn_id continuousOn_const
      (fun _ _ => hR)
  rwa [sub_zero] at h

/-- **The hole spoils the test.** On the plane without the origin the field
`(-y, x) / (x² + y²)` satisfies the test at every point and has no
potential. -/
theorem hole_no_potential :
    (∀ p ∈ ({0}ᶜ : Set E2), partialD hole 1 0 p = partialD hole 0 1 p) ∧
    ¬ ∃ f, IsPotential ({0}ᶜ : Set E2) hole f := by
  refine ⟨fun p hp => (hole_test hp).1.trans (hole_test hp).2.symm, ?_⟩
  intro h
  have hc : ContinuousOn hole ({0}ᶜ : Set E2) := fun p hp =>
    (hole_differentiable hp).continuousAt.continuousWithinAt
  have h3 := ((potential_iff isOpen_compl_singleton hc).out 1 3).1 h
  have hw := Work.piece (U := ({0}ᶜ : Set E2)) (F := hole) (circle 1) 0
    (2 * π) (by positivity) (circle_smooth 1).contDiffOn (by
      intro t _ h0
      have h1 := congrArg (fun p : E2 => p 0 ^ 2 + p 1 ^ 2) h0
      simp [circle] at h1)
  rw [hole_circle one_pos] at hw
  have he : circle 1 (2 * π) = circle 1 0 := by simp [circle]
  rw [he] at hw
  have := h3 _ _ hw
  have := pi_pos
  linarith

/-- On the half plane `x > 0`, which is convex and does not contain the hole,
the same field has a potential: the polar angle `arctan (y / x)`. -/
theorem hole_half_plane :
    IsPotential {p : E2 | 0 < p 0} hole (fun p => arctan (p 1 / p 0)) := by
  intro p hp
  have hx : p 0 ≠ 0 := (show 0 < p 0 from hp).ne'
  have hs : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by positivity
  refine grad2 ?_
  have h1 : HasFDerivAt (fun q : E2 => q 1 * (q 0)⁻¹) _ p :=
    (coord 1 p).mul ((hasDerivAt_inv hx).comp_hasFDerivAt p (coord 0 p))
  refine h1.arctan.congr_fderiv ?_
  ext v
  simp
  field_simp

/-! ## A patch and its rim: the formula behind Green and Stokes -/

section patches

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The partial derivative `r_u` of a patch `r (u, v)`. -/
noncomputable def ru (r : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ r p (1, 0)

/-- The partial derivative `r_v` of a patch `r (u, v)`. -/
noncomputable def rv (r : ℝ × ℝ → V) (p : ℝ × ℝ) : V := fderiv ℝ r p (0, 1)

/-- The vectors `r_u` and `r_v` are the velocities along the two families of
coordinate lines. -/
theorem patch_velocities {r : ℝ × ℝ → V} {u v : ℝ}
    (h : DifferentiableAt ℝ r (u, v)) :
    HasDerivAt (fun s => r (s, v)) (ru r (u, v)) u ∧
    HasDerivAt (fun s => r (u, s)) (rv r (u, v)) v := by
  constructor
  · exact h.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u v))
  · exact h.hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v u).prodMk (hasDerivAt_id v))

private theorem smooth_ru {r : ℝ × ℝ → V} {p : ℝ × ℝ}
    (h : ContDiffAt ℝ 2 r p) : ContDiffAt ℝ 1 (ru r) p :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private theorem smooth_rv {r : ℝ × ℝ → V} {p : ℝ × ℝ}
    (h : ContDiffAt ℝ 2 r p) : ContDiffAt ℝ 1 (rv r) p :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- The second derivative is symmetric: the mixed derivatives in the
directions `v` and `w` agree. -/
private theorem mixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → V} {p : E} (h : ContDiffAt ℝ 2 r p) (v w : E) :
    fderiv ℝ (fun q => fderiv ℝ r q v) p w =
      fderiv ℝ (fun q => fderiv ℝ r q w) p v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ r) p :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h1 : ∀ w z : E, fderiv ℝ (fun q => fderiv ℝ r q w) p z =
      fderiv ℝ (fderiv ℝ r) p z w := by
    intro w z
    rw [fderiv_clm_apply hd (differentiableAt_const w)]
    simp
  rw [h1, h1]
  exact (h.isSymmSndFDerivAt (by simp)).eq _ _

/-- The mixed derivatives of a patch of class `C²` agree: `r_uv = r_vu`. -/
theorem mixed_patch {r : ℝ × ℝ → V} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 r p) :
    rv (ru r) p = ru (rv r) p :=
  mixed h (1, 0) (0, 1)

end patches

section rims

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The work of `F` once around the rim of the patch `r` over the rectangle
`[a, b] × [c, d]`, anticlockwise in the plane of `(u, v)`. -/
noncomputable def rim (F : V → V) (r : ℝ × ℝ → V) (a b c d : ℝ) : ℝ :=
  lineSecond F (fun u => r (u, c)) a b + lineSecond F (fun v => r (b, v)) c d
    - lineSecond F (fun u => r (u, d)) a b
    - lineSecond F (fun v => r (a, v)) c d

/-- **The formula behind Green and Stokes.** For a patch `r` of class `C²`
over a closed rectangle and a field `F` of class `C¹` near its image, the
integral of `⟨DF r_u, r_v⟩ - ⟨DF r_v, r_u⟩` over the rectangle is the work of
`F` around the rim. The proof is Green's formula in the plane of the
parameters, for `P = ⟨F, r_u⟩` and `Q = ⟨F, r_v⟩`. -/
theorem patch_and_rim {F : V → V} {U : Set V} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {r : ℝ × ℝ → V} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hr : ∀ p ∈ Icc a b ×ˢ Icc c d, ContDiffAt ℝ 2 r p)
    (hm : ∀ p ∈ Icc a b ×ˢ Icc c d, r p ∈ U) :
    ∫ u in a..b, ∫ v in c..d,
      (⟪fderiv ℝ F (r (u, v)) (ru r (u, v)), rv r (u, v)⟫
        - ⟪fderiv ℝ F (r (u, v)) (rv r (u, v)), ru r (u, v)⟫)
      = rim F r a b c d := by
  set R : Set (ℝ × ℝ) := Icc a b ×ˢ Icc c d with hR
  have hFat : ∀ p ∈ R, ContDiffAt ℝ 1 F (r p) := fun p hp =>
    hF.contDiffAt (hU.mem_nhds (hm p hp))
  have hFr : ∀ p ∈ R, ContDiffAt ℝ 1 (fun q => F (r q)) p := fun p hp =>
    (hFat p hp).comp p ((hr p hp).of_le one_le_two)
  have hQ : ∀ p ∈ R, ContDiffAt ℝ 1 (fun q => ⟪F (r q), rv r q⟫) p :=
    fun p hp => (hFr p hp).inner ℝ (smooth_rv (hr p hp))
  have hP : ∀ p ∈ R, ContDiffAt ℝ 1 (fun q => ⟪F (r q), ru r q⟫) p :=
    fun p hp => (hFr p hp).inner ℝ (smooth_ru (hr p hp))
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hdF : ∀ p ∈ R, ∀ w, fderiv ℝ (fun q => F (r q)) p w =
      fderiv ℝ F (r p) (fderiv ℝ r p w) := by
    intro p hp w
    have := ((hFat p hp).differentiableAt hone).hasFDerivAt.comp p
      ((hr p hp).differentiableAt (by norm_num)).hasFDerivAt
    rw [show (fun q => F (r q)) = F ∘ r from rfl, this.fderiv]
    rfl
  have hdQ : ∀ p ∈ R, fderiv ℝ (fun q => ⟪F (r q), rv r q⟫) p (1, 0) =
      ⟪F (r p), ru (rv r) p⟫ + ⟪fderiv ℝ F (r p) (ru r p), rv r p⟫ := by
    intro p hp
    rw [fderiv_inner_apply ℝ ((hFr p hp).differentiableAt hone)
      ((smooth_rv (hr p hp)).differentiableAt hone), hdF p hp]
    rfl
  have hdP : ∀ p ∈ R, fderiv ℝ (fun q => ⟪F (r q), ru r q⟫) p (0, 1) =
      ⟪F (r p), rv (ru r) p⟫ + ⟪fderiv ℝ F (r p) (rv r p), ru r p⟫ := by
    intro p hp
    rw [fderiv_inner_apply ℝ ((hFr p hp).differentiableAt hone)
      ((smooth_ru (hr p hp)).differentiableAt hone), hdF p hp]
    rfl
  have hu : [[a, b]] = Icc a b := uIcc_of_le hab
  have hv : [[c, d]] = Icc c d := uIcc_of_le hcd
  have hin : ∀ x ∈ Ioo (min a b) (max a b) ×ˢ Ioo (min c d) (max c d),
      x ∈ R := by
    rw [min_eq_left hab, max_eq_right hab, min_eq_left hcd,
      max_eq_right hcd]
    exact fun x hx => ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩
  have hg := integral2_divergence_prod_of_hasFDerivAt
    (fun q => ⟪F (r q), rv r q⟫) (fun q => -⟪F (r q), ru r q⟫)
    (fun p => fderiv ℝ (fun q => ⟪F (r q), rv r q⟫) p)
    (fun p => -fderiv ℝ (fun q => ⟪F (r q), ru r q⟫) p) a c b d
    (by
      rw [hu, hv]
      exact fun p hp => (hQ p hp).continuousAt.continuousWithinAt)
    (by
      rw [hu, hv]
      exact fun p hp => (hP p hp).continuousAt.neg.continuousWithinAt)
    (fun p hp => ((hQ p (hin p hp)).differentiableAt hone).hasFDerivAt)
    (fun p hp => ((hP p (hin p hp)).differentiableAt hone).hasFDerivAt.neg)
    (by
      rw [hu, hv]
      refine ContinuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) ?_
      intro p hp
      have h1 := ((hQ p hp).fderiv_right (m := 0) (by norm_num)).continuousAt
      have h2 := ((hP p hp).fderiv_right (m := 0) (by norm_num)).continuousAt
      exact ((h1.clm_apply continuousAt_const).add
        (h2.neg.clm_apply continuousAt_const)).continuousWithinAt)
  have hL : ∫ u in a..b, ∫ v in c..d,
      (⟪fderiv ℝ F (r (u, v)) (ru r (u, v)), rv r (u, v)⟫
        - ⟪fderiv ℝ F (r (u, v)) (rv r (u, v)), ru r (u, v)⟫) =
      ∫ u in a..b, ∫ v in c..d,
        (fderiv ℝ (fun q => ⟪F (r q), rv r q⟫) (u, v) (1, 0)
          + (-fderiv ℝ (fun q => ⟪F (r q), ru r q⟫) (u, v)) (0, 1)) := by
    refine intervalIntegral.integral_congr fun u hu' => ?_
    refine intervalIntegral.integral_congr fun v hv' => ?_
    rw [hu] at hu'
    rw [hv] at hv'
    have hp : (u, v) ∈ R := ⟨hu', hv'⟩
    simp only [neg_apply, hdQ _ hp, hdP _ hp, mixed_patch (hr _ hp)]
    ring
  have hbu : ∀ s ∈ Icc c d, lineSecond F (fun u => r (u, s)) a b =
      ∫ u in a..b, ⟪F (r (u, s)), ru r (u, s)⟫ := by
    intro s hs
    refine intervalIntegral.integral_congr fun u hu' => ?_
    rw [hu] at hu'
    have hd := (hr (u, s) ⟨hu', hs⟩).differentiableAt (by norm_num)
    simp only [(patch_velocities hd).1.deriv]
  have hbv : ∀ s ∈ Icc a b, lineSecond F (fun v => r (s, v)) c d =
      ∫ v in c..d, ⟪F (r (s, v)), rv r (s, v)⟫ := by
    intro s hs
    refine intervalIntegral.integral_congr fun v hv' => ?_
    rw [hv] at hv'
    have hd := (hr (s, v) ⟨hs, hv'⟩).differentiableAt (by norm_num)
    simp only [(patch_velocities hd).2.deriv]
  rw [hL, hg, rim, hbu c (left_mem_Icc.2 hcd), hbu d (right_mem_Icc.2 hcd),
    hbv b (right_mem_Icc.2 hab), hbv a (left_mem_Icc.2 hab)]
  simp only [intervalIntegral.integral_neg]
  ring

end rims

/-! ## Patches glued along their sides -/

section gluing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The closed square `[0, 1]²`, over which the patches of a region or of a
surface are given. -/
def square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The four sides of the square, each run for `0 ≤ t ≤ 1`, one after the
other and anticlockwise. -/
def side : Fin 4 → ℝ → ℝ × ℝ
  | 0, t => (t, 0)
  | 1, t => (1, t)
  | 2, t => (1 - t, 1)
  | 3, t => (0, 1 - t)

/-- The curve that the patch `r` makes of the side `k` of the square. -/
def edge {ι X : Type*} (r : ι → ℝ × ℝ → X) (e : ι × Fin 4) (t : ℝ) : X :=
  r e.1 (side e.2 t)

/-- **A gluing** of finitely many patches `r i`. Their sides are the pairs
`(i, k)`. The inner sides are paired: the mate of an inner side is an inner
side, and it is the same curve run in the opposite direction. -/
structure Gluing {ι X : Type*} (r : ι → ℝ × ℝ → X) where
  inner : Finset (ι × Fin 4)
  mate : ι × Fin 4 → ι × Fin 4
  mate_inner : ∀ e ∈ inner, mate e ∈ inner
  mate_mate : ∀ e ∈ inner, mate (mate e) = e
  opposite : ∀ e ∈ inner, ∀ t : ℝ, edge r (mate e) t = edge r e (1 - t)

private theorem rim_sides (F : V → V) (r : ℝ × ℝ → V) :
    rim F r 0 1 0 1 = ∑ k, lineSecond F (fun t => r (side k t)) 0 1 := by
  have h2 := (reversal (fun _ => 0) F (fun u => r (u, 1)) 0 1).2
  have h3 := (reversal (fun _ => 0) F (fun v => r (0, v)) 0 1).2
  simp only [zero_add] at h2 h3
  rw [Fin.sum_univ_four, rim]
  simp only [side]
  rw [h2, h3]
  ring

/-- **The inner sides cancel.** Every inner side is run twice, in opposite
directions; the works around the single patches add up to the work along the
outer sides. -/
theorem inner_sides_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ × ℝ → V} (g : Gluing r) (F : V → V) :
    ∑ i, rim F (r i) 0 1 0 1 =
      ∑ e ∈ g.innerᶜ, lineSecond F (edge r e) 0 1 := by
  have h1 : ∑ i, rim F (r i) 0 1 0 1 = ∑ e, lineSecond F (edge r e) 0 1 := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => rim_sides F (r i)
  have h2 : ∑ e ∈ g.inner, lineSecond F (edge r e) 0 1 = 0 := by
    have hneg : ∀ e ∈ g.inner, lineSecond F (edge r (g.mate e)) 0 1 =
        -lineSecond F (edge r e) 0 1 := by
      intro e he
      have h : edge r (g.mate e) = fun t => edge r e (0 + 1 - t) := by
        funext t
        rw [g.opposite e he, zero_add]
      rw [h]
      exact (reversal (fun _ => 0) F (edge r e) 0 1).2
    have hsum : ∑ e ∈ g.inner, lineSecond F (edge r e) 0 1 =
        ∑ e ∈ g.inner, lineSecond F (edge r (g.mate e)) 0 1 :=
      (Finset.sum_bij' (fun e _ => g.mate e) (fun e _ => g.mate e)
        g.mate_inner g.mate_inner g.mate_mate g.mate_mate
        fun _ _ => rfl).symm
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hsum
    linarith
  rw [h1, ← Finset.sum_add_sum_compl g.inner, h2, zero_add]

end gluing

/-! ## Green's formula -/

/-- The oriented area of the parallelogram of two vectors of the plane. -/
def det2 (u v : E2) : ℝ := u 0 * v 1 - u 1 * v 0

/-- **Green's formula on a rectangle**, for a field `(P, Q)` of class `C¹`
near the closed rectangle `[a, b] × [c, d]`: the integral of
`∂Q/∂x - ∂P/∂y` over the rectangle is the work around its rim. -/
theorem green_rectangle {F : E2 → E2} {U : Set E2} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hm : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, !₂[x, y] ∈ U) :
    ∫ x in a..b, ∫ y in c..d, curl2 F !₂[x, y] =
      (∫ x in a..b, F !₂[x, c] 0) + (∫ y in c..d, F !₂[b, y] 1)
        - (∫ x in a..b, F !₂[x, d] 0) - ∫ y in c..d, F !₂[a, y] 1 := by
  have hr : ContDiff ℝ 2 fun p : ℝ × ℝ => (!₂[p.1, p.2] : E2) :=
    smooth2 contDiff_fst contDiff_snd
  have h1 : ∀ p : ℝ × ℝ,
      ru (fun p : ℝ × ℝ => (!₂[p.1, p.2] : E2)) p = !₂[1, 0] := fun p =>
    (patch_velocities (hr.differentiable (by norm_num) p)).1.unique
      (deriv2 (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))
  have h2 : ∀ p : ℝ × ℝ,
      rv (fun p : ℝ × ℝ => (!₂[p.1, p.2] : E2)) p = !₂[0, 1] := fun p =>
    (patch_velocities (hr.differentiable (by norm_num) p)).2.unique
      (deriv2 (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))
  have h := patch_and_rim hU hF (r := fun p => !₂[p.1, p.2]) hab hcd
    (fun p _ => hr.contDiffAt) (fun p hp => hm p.1 hp.1 p.2 hp.2)
  simp only [h1, h2, curl2_meaning] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_one, mul_zero, sub_zero] at h
  rw [h, rim]
  congr 1
  · congr 1
    · congr 1
      · rw [plane_form F (x := fun u => u) (y := fun _ => c)
          (x' := fun _ => 1) (y' := fun _ => 0) a b
          (fun t => hasDerivAt_id t) (fun t => hasDerivAt_const t c)]
        simp
      · rw [plane_form F (x := fun _ => b) (y := fun v => v)
          (x' := fun _ => 0) (y' := fun _ => 1) c d
          (fun t => hasDerivAt_const t b) (fun t => hasDerivAt_id t)]
        simp
    · rw [plane_form F (x := fun u => u) (y := fun _ => d)
        (x' := fun _ => 1) (y' := fun _ => 0) a b
        (fun t => hasDerivAt_id t) (fun t => hasDerivAt_const t d)]
      simp
  · rw [plane_form F (x := fun _ => a) (y := fun v => v)
      (x' := fun _ => 0) (y' := fun _ => 1) c d
      (fun t => hasDerivAt_const t a) (fun t => hasDerivAt_id t)]
    simp

private theorem det_pair (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

private theorem plane_equiv :
    MeasurePreserving (fun q : E2 => (q 0, q 1)) volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))

private theorem plane_embedding :
    MeasurableEmbedding (fun q : E2 => (q 0, q 1)) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.measurableEmbedding

/-- Change of variables from the plane of the parameters `(u, v)`. -/
private theorem change_plane {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {r : ℝ × ℝ → E2} (hd : ∀ p ∈ S, DifferentiableAt ℝ r p)
    (hi : InjOn r S) (g : E2 → ℝ) :
    ∫ q in r '' S, g q =
      ∫ p in S, |det2 (ru r p) (rv r p)| * g (r p) := by
  let ρ : ℝ × ℝ → ℝ × ℝ := fun p => (r p 0, r p 1)
  have hinj : Function.Injective (fun q : E2 => (q 0, q 1)) :=
    plane_embedding.injective
  have h1 : (fun q : E2 => (q 0, q 1)) ⁻¹' (ρ '' S) = r '' S := by
    ext q
    constructor
    · rintro ⟨p, hp, hpq⟩
      exact ⟨p, hp, hinj hpq⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  have h2 := plane_equiv.setIntegral_preimage_emb plane_embedding
    (fun z : ℝ × ℝ => g !₂[z.1, z.2]) (ρ '' S)
  rw [h1] at h2
  have h3 : ∀ q : E2, (!₂[q 0, q 1] : E2) = q := by
    intro q
    ext i
    fin_cases i <;> rfl
  simp only [h3] at h2
  have hρ : ∀ p ∈ S, HasFDerivWithinAt ρ (fderiv ℝ ρ p) S p := by
    intro p hp
    have h := hd p hp
    have h' := differentiableAt_euclidean.1 h
    exact ((h' 0).prodMk (h' 1)).hasFDerivAt.hasFDerivWithinAt
  have hv : ∀ p ∈ S, ∀ w, fderiv ℝ ρ p w =
      (fderiv ℝ r p w 0, fderiv ℝ r p w 1) := by
    intro p hp w
    have h := (hd p hp).hasFDerivAt
    have h0 := (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ).hasFDerivAt.comp p h
    have h1 := (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ).hasFDerivAt.comp p h
    have h2 : HasFDerivAt ρ _ p := h0.prodMk h1
    rw [h2.fderiv]
    rfl
  rw [h2, integral_image_eq_integral_abs_det_fderiv_smul volume hS hρ
    (fun p hp q hq h => hi hp hq (hinj h))]
  refine setIntegral_congr_fun hS fun p hp => ?_
  simp only [det_pair, hv p hp, smul_eq_mul, det2, ru, rv, ρ, h3]
  congr 2
  ring

private theorem interior_square :
    interior square = Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
  rw [square, interior_prod_eq, interior_Icc]

/-- An integral over the open square as two integrals over `[0, 1]`. -/
private theorem over_square {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g square) :
    ∫ p in interior square, g p =
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g (u, v) := by
  have hi : IntegrableOn g (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
      (volume.prod volume) := by
    refine (hg.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set ?_
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  rw [interior_square, Measure.volume_eq_prod, setIntegral_prod _ hi]
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- **A region of the plane cut into patches.** The patches are of class `C²`
up to the rim, one-to-one and with a positive Jacobian inside, they do not
overlap, and they fill `K` up to a set of area zero. -/
structure IsCutInto {ι : Type*} (K : Set E2) (r : ι → ℝ × ℝ → E2) :
    Prop where
  smooth : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p
  one_to_one : ∀ i, InjOn (r i) (interior square)
  positive : ∀ i, ∀ p ∈ interior square, 0 < det2 (ru (r i) p) (rv (r i) p)
  apart : Pairwise fun i j =>
    Disjoint (r i '' interior square) (r j '' interior square)
  fill : K =ᵐ[volume] ⋃ i, r i '' interior square

private theorem curl2_continuous {F : E2 → E2} {U : Set E2} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) : ContinuousOn (curl2 F) U := by
  have h := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have h' : ∀ i j : Fin 2, ContinuousOn (partialD F i j) U := fun i j =>
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).continuous.comp_continuousOn
      (h.clm_apply continuousOn_const)
  exact (h' 1 0).sub (h' 0 1)

/-- **Green's formula.** Let the region `K` be cut into finitely many patches
whose inner sides are glued in pairs, and let the field `F = (P, Q)` be of
class `C¹` on an open set that contains the closed patches. Then the integral
of `∂Q/∂x - ∂P/∂y` over `K` is the work of `F` along the outer sides. -/
theorem green {ι : Type*} [Fintype ι] [DecidableEq ι] {F : E2 → E2}
    {U : Set E2} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {K : Set E2}
    {r : ι → ℝ × ℝ → E2} (hK : IsCutInto K r)
    (hm : ∀ i, MapsTo (r i) square U) (g : Gluing r) :
    ∫ q in K, curl2 F q =
      ∑ e ∈ g.innerᶜ, lineSecond F (edge r e) 0 1 := by
  have hsub : interior square ⊆ square := interior_subset
  have hsm : MeasurableSet (interior square) := isOpen_interior.measurableSet
  have hcomp : IsCompact square := isCompact_Icc.prod isCompact_Icc
  have hcont : ∀ i, ContinuousOn (r i) square := fun i p hp =>
    (hK.smooth i p hp).continuousAt.continuousWithinAt
  have hd : ∀ i, ∀ p ∈ interior square, DifferentiableAt ℝ (r i) p :=
    fun i p hp => (hK.smooth i p (hsub hp)).differentiableAt (by norm_num)
  have hmeas : ∀ i, MeasurableSet (r i '' interior square) := fun i =>
    hsm.image_of_continuousOn_injOn ((hcont i).mono hsub) (hK.one_to_one i)
  have hint : ∀ i, IntegrableOn (curl2 F) (r i '' interior square) := by
    intro i
    have h1 : ContinuousOn (curl2 F) (r i '' square) :=
      (curl2_continuous hU hF).mono (image_subset_iff.2 (hm i))
    exact (h1.integrableOn_compact (hcomp.image_of_continuousOn
      (hcont i))).mono_set (image_mono hsub)
  rw [setIntegral_congr_set hK.fill,
    integral_iUnion_fintype hmeas hK.apart hint, ← inner_sides_cancel g F]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [change_plane hsm (hd i) (hK.one_to_one i),
    ← patch_and_rim hU hF zero_le_one zero_le_one (hK.smooth i)
      (fun p hp => hm i hp)]
  have h1 : ∀ p ∈ interior square,
      |det2 (ru (r i) p) (rv (r i) p)| * curl2 F (r i p) =
      ⟪fderiv ℝ F (r i p) (ru (r i) p), rv (r i) p⟫
        - ⟪fderiv ℝ F (r i p) (rv (r i) p), ru (r i) p⟫ := by
    intro p hp
    rw [curl2_meaning, abs_of_pos (hK.positive i p hp), mul_comm]
    rfl
  rw [setIntegral_congr_fun hsm h1]
  refine over_square (g := fun p =>
    ⟪fderiv ℝ F (r i p) (ru (r i) p), rv (r i) p⟫
      - ⟪fderiv ℝ F (r i p) (rv (r i) p), ru (r i) p⟫) ?_
  have hDF : ContinuousOn (fun p => fderiv ℝ F (r i p)) square :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp (hcont i) (hm i)
  have hru : ContinuousOn (ru (r i)) square := fun p hp =>
    (smooth_ru (hK.smooth i p hp)).continuousAt.continuousWithinAt
  have hrv : ContinuousOn (rv (r i)) square := fun p hp =>
    (smooth_rv (hK.smooth i p hp)).continuousAt.continuousWithinAt
  exact ((hDF.clm_apply hru).inner hrv).sub ((hDF.clm_apply hrv).inner hru)

private theorem turning_smooth {n : WithTop ℕ∞} : ContDiff ℝ n turning :=
  smooth2 (by fun_prop) (by fun_prop)

/-- The curl of the field `(-y, x)` is `2` at every point. -/
theorem turning_curl (p : E2) : curl2 turning p = 2 := by
  have hd : DifferentiableAt ℝ turning p :=
    (turning_smooth (n := 1)).differentiable (by norm_num) p
  have h1 : partialD turning 1 0 p = 1 := by
    refine partialD_of hd ?_
    have h : HasDerivAt (fun t : ℝ => p 0 + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (p 0)
    simpa [turning] using h
  have h2 : partialD turning 0 1 p = -1 := by
    refine partialD_of hd ?_
    have h : HasDerivAt (fun t : ℝ => -(p 1 + t)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (p 1)).fun_neg
    simpa [turning] using h
  rw [curl2, h1, h2]
  norm_num

/-- **Area from the rim.** The area of a region cut into patches is half the
integral of `x dy - y dx` along its outer sides. -/
theorem area_by_rim {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set E2}
    {r : ι → ℝ × ℝ → E2} (hK : IsCutInto K r) (g : Gluing r) :
    volume.real K =
      (∑ e ∈ g.innerᶜ, lineSecond turning (edge r e) 0 1) / 2 := by
  have h := green isOpen_univ (turning_smooth (n := 1)).contDiffOn hK
    (fun i => mapsTo_univ _ _) g
  rw [← h]
  simp only [turning_curl]
  simp

/-- A straight line in the plane has area zero. -/
private theorem null_line {w : E2} (hw : w ≠ 0) (c : ℝ) :
    volume {p : E2 | w 0 * p 0 + w 1 * p 1 = c} = 0 := by
  have hconv : Convex ℝ {p : E2 | w 0 * p 0 + w 1 * p 1 = c} := by
    intro p hp q hq s t _ _ hst
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at hp hq ⊢
    linear_combination s * hp + t * hq + c * hst
  have hclosed : IsClosed {p : E2 | w 0 * p 0 + w 1 * p 1 = c} :=
    isClosed_eq (by fun_prop) continuous_const
  have hint : interior {p : E2 | w 0 * p 0 + w 1 * p 1 = c} = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    have hcont : ContinuousAt (fun t : ℝ => p + t • w) 0 := by fun_prop
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        p + t • w ∈ {p : E2 | w 0 * p 0 + w 1 * p 1 = c} := by
      have : interior {p : E2 | w 0 * p 0 + w 1 * p 1 = c} ∈
          𝓝 (p + (0 : ℝ) • w) := by
        simpa using isOpen_interior.mem_nhds hp
      filter_upwards [hcont.eventually this] with t ht
        using interior_subset ht
    obtain ⟨t, ht, ht0⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    have h1 := interior_subset hp
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul] at ht h1
    have h2 : t * (w 0 ^ 2 + w 1 ^ 2) = 0 := by linear_combination ht - h1
    rcases mul_eq_zero.1 h2 with h | h
    · exact ht0 h
    · exact (sq_pos hw).ne' h
  have hf := hconv.addHaar_frontier volume
  rwa [frontier, hclosed.closure_eq, hint, sdiff_empty] at hf

/-- The ellipse with the semi-axes `a` and `b`, run anticlockwise. -/
noncomputable def ellipse (a b t : ℝ) : E2 := !₂[a * cos t, b * sin t]

/-- The region inside the ellipse, with its rim. -/
def ellipseRegion (a b : ℝ) : Set E2 :=
  {p | (p 0 / a) ^ 2 + (p 1 / b) ^ 2 ≤ 1}

private noncomputable def fan (a b : ℝ) (_ : Fin 1) (p : ℝ × ℝ) : E2 :=
  !₂[a * (p.1 * cos (2 * π * p.2)), b * (p.1 * sin (2 * π * p.2))]

private theorem fan_smooth (a b : ℝ) (i : Fin 1) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fan a b i) :=
  smooth2 (by fun_prop) (by fun_prop)

private theorem fan_ru (a b : ℝ) (i : Fin 1) (p : ℝ × ℝ) :
    ru (fan a b i) p =
      !₂[a * cos (2 * π * p.2), b * sin (2 * π * p.2)] := by
  refine (patch_velocities ((fan_smooth a b i (n := 1)).differentiable
    (by norm_num) p)).1.unique (deriv2 ?_ ?_)
  · simpa using
      ((hasDerivAt_id p.1).mul_const (cos (2 * π * p.2))).const_mul a
  · simpa using
      ((hasDerivAt_id p.1).mul_const (sin (2 * π * p.2))).const_mul b

private theorem fan_rv (a b : ℝ) (i : Fin 1) (p : ℝ × ℝ) :
    rv (fan a b i) p = !₂[a * (p.1 * (-sin (2 * π * p.2) * (2 * π))),
      b * (p.1 * (cos (2 * π * p.2) * (2 * π)))] := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (2 * π)
  refine (patch_velocities ((fan_smooth a b i (n := 1)).differentiable
    (by norm_num) p)).2.unique (deriv2 ?_ ?_)
  · exact (h.cos.const_mul p.1).const_mul a
  · exact (h.sin.const_mul p.1).const_mul b

private theorem same_angle {s s' t t' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (hc : s * cos (2 * π * t) = s' * cos (2 * π * t'))
    (hn : s * sin (2 * π * t) = s' * sin (2 * π * t')) :
    s = s' ∧ t = t' := by
  have h1 := sin_sq_add_cos_sq (2 * π * t)
  have h2 := sin_sq_add_cos_sq (2 * π * t')
  have hsq : s ^ 2 = s' ^ 2 := by
    have : (s * cos (2 * π * t)) ^ 2 + (s * sin (2 * π * t)) ^ 2 =
        (s' * cos (2 * π * t')) ^ 2 + (s' * sin (2 * π * t')) ^ 2 := by
      rw [hc, hn]
    linear_combination this - s ^ 2 * h1 + s' ^ 2 * h2
  have hss : s = s' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact h
    · linarith
  subst hss
  refine ⟨rfl, ?_⟩
  have hc' := mul_left_cancel₀ hs.ne' hc
  have hn' := mul_left_cancel₀ hs.ne' hn
  have h3 : cos (2 * π * t - 2 * π * t') = 1 := by
    rw [cos_sub, hc', hn']
    linear_combination h2
  have hπ := pi_pos
  have h4 := (cos_eq_one_iff_of_lt_of_lt
    (by nlinarith [ht.1, ht.2, ht'.1, ht'.2])
    (by nlinarith [ht.1, ht.2, ht'.1, ht'.2])).1 h3
  have h5 : 2 * π * (t - t') = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h5 with h | h
  · exact absurd h (by positivity)
  · linarith

/-- Every point off the axis `y = 0` has a polar angle strictly between `0`
and `2π`. -/
private theorem polar_of {x y : ℝ} (hy : y ≠ 0) :
    ∃ s t, 0 < s ∧ t ∈ Ioo (0 : ℝ) 1 ∧ x = s * cos (2 * π * t) ∧
      y = s * sin (2 * π * t) ∧ s ^ 2 = x ^ 2 + y ^ 2 := by
  let z : ℂ := ⟨x, y⟩
  have hz : z ≠ 0 := fun h => hy (congrArg Complex.im h)
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hsq : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hx : x = ‖z‖ * cos z.arg := by
    rw [Complex.norm_mul_cos_arg]
  have hy' : y = ‖z‖ * sin z.arg := by
    rw [Complex.norm_mul_sin_arg]
  have hπ := pi_pos
  have ha : z.arg ≠ 0 := by
    intro h
    rw [h, sin_zero, mul_zero] at hy'
    exact hy hy'
  rcases lt_or_gt_of_ne ha with h | h
  · refine ⟨‖z‖, (z.arg + 2 * π) / (2 * π), hn, ⟨?_, ?_⟩, ?_, ?_, hsq⟩
    · have := Complex.neg_pi_lt_arg z
      exact div_pos (by linarith) (by positivity)
    · rw [div_lt_one (by positivity)]
      linarith
    · rw [show 2 * π * ((z.arg + 2 * π) / (2 * π)) = z.arg + 2 * π by
        field_simp, cos_add_two_pi]
      exact hx
    · rw [show 2 * π * ((z.arg + 2 * π) / (2 * π)) = z.arg + 2 * π by
        field_simp, sin_add_two_pi]
      exact hy'
  · refine ⟨‖z‖, z.arg / (2 * π), hn, ⟨by positivity, ?_⟩, ?_, ?_, hsq⟩
    · rw [div_lt_one (by positivity)]
      linarith [Complex.arg_le_pi z]
    · rw [show 2 * π * (z.arg / (2 * π)) = z.arg by field_simp]
      exact hx
    · rw [show 2 * π * (z.arg / (2 * π)) = z.arg by field_simp]
      exact hy'

private theorem ellipse_convex (a b : ℝ) :
    Convex ℝ (ellipseRegion a b) := by
  intro p hp q hq s t hs ht hst
  simp only [ellipseRegion, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at hp hq ⊢
  have h1 : (s * p 0 + t * q 0) / a = s * (p 0 / a) + t * (q 0 / a) := by
    ring
  have h2 : (s * p 1 + t * q 1) / b = s * (p 1 / b) + t * (q 1 / b) := by
    ring
  rw [h1, h2]
  have ht' : t = 1 - s := by linarith
  subst ht'
  nlinarith [mul_nonneg hs ht, sq_nonneg (p 0 / a - q 0 / a),
    sq_nonneg (p 1 / b - q 1 / b), mul_le_mul_of_nonneg_left hp hs,
    mul_le_mul_of_nonneg_left hq ht,
    mul_nonneg (mul_nonneg hs ht) (sq_nonneg (p 0 / a - q 0 / a)),
    mul_nonneg (mul_nonneg hs ht) (sq_nonneg (p 1 / b - q 1 / b))]

private theorem fan_cuts {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsCutInto (ellipseRegion a b) (fan a b) where
  smooth i p _ := (fan_smooth a b i).contDiffAt
  one_to_one i := by
    rw [interior_square]
    rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ h
    have h0 := congrArg (fun q : E2 => q 0) h
    have h1 := congrArg (fun q : E2 => q 1) h
    simp only [fan, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    obtain ⟨h2, h3⟩ := same_angle hs.1 hs'.1 ht ht'
      (mul_left_cancel₀ ha.ne' h0) (mul_left_cancel₀ hb.ne' h1)
    exact Prod.ext h2 h3
  positive i p hp := by
    rw [interior_square] at hp
    have hs : 0 < p.1 := hp.1.1
    have h : det2 (ru (fan a b i) p) (rv (fan a b i) p) =
        a * b * p.1 * (2 * π) := by
      simp only [fan_ru, fan_rv, det2, PiLp.toLp_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination a * b * p.1 * (2 * π) *
        sin_sq_add_cos_sq (2 * π * p.2)
    rw [h]
    positivity
  apart i j hij := absurd (Subsingleton.elim i j) hij
  fill := by
    have hU : ⋃ i, fan a b i '' interior square =
        fan a b 0 '' interior square := by
      ext q
      simp only [mem_iUnion, Fin.exists_fin_one]
    rw [hU, ae_eq_set]
    constructor
    · -- what is missing lies on the axis or on the rim
      have hsub : ellipseRegion a b \ fan a b 0 '' interior square ⊆
          {p : E2 | (!₂[0, 1] : E2) 0 * p 0 + (!₂[0, 1] : E2) 1 * p 1 = 0} ∪
          frontier (ellipseRegion a b) := by
        rintro p ⟨hp, hnot⟩
        by_cases hy : p 1 = 0
        · left
          simp [hy]
        right
        rw [ellipseRegion, mem_ofPred_eq] at hp
        have hy' : p 1 / b ≠ 0 := div_ne_zero hy hb.ne'
        obtain ⟨s, t, hs, ht, h0, h1, h2⟩ := polar_of (x := p 0 / a) hy'
        rcases hp.lt_or_eq with hlt | heq
        · exfalso
          apply hnot
          refine ⟨(s, t), ?_, ?_⟩
          · rw [interior_square]
            refine ⟨⟨hs, ?_⟩, ht⟩
            change s < 1
            nlinarith
          · ext i
            fin_cases i
            · change a * (s * cos (2 * π * t)) = p 0
              rw [← h0]
              field_simp
            · change b * (s * sin (2 * π * t)) = p 1
              rw [← h1]
              field_simp
        · rw [frontier, Set.mem_sdiff]
          refine ⟨subset_closure hp, fun hint => ?_⟩
          have hcont : ContinuousAt (fun t : ℝ => (1 + t) • p) 0 := by
            fun_prop
          have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + t) • p ∈ ellipseRegion a b := by
            have : interior (ellipseRegion a b) ∈
                𝓝 ((1 + (0 : ℝ)) • p) := by
              simpa using isOpen_interior.mem_nhds hint
            filter_upwards [hcont.eventually this] with t ht
              using interior_subset ht
          obtain ⟨t, ht, ht0⟩ :=
            ((hev.filter_mono nhdsWithin_le_nhds).and
              (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
          simp only [ellipseRegion, mem_ofPred_eq, PiLp.smul_apply,
            smul_eq_mul] at ht
          have h3 : ((1 + t) * p 0 / a) ^ 2 + ((1 + t) * p 1 / b) ^ 2 =
              (1 + t) ^ 2 * ((p 0 / a) ^ 2 + (p 1 / b) ^ 2) := by ring
          rw [h3, heq] at ht
          have : (0 : ℝ) < t := ht0
          nlinarith
      refine measure_mono_null hsub (measure_union_null ?_
        ((ellipse_convex a b).addHaar_frontier volume))
      refine null_line ?_ 0
      intro h
      have := congrArg (fun q : E2 => q 1) h
      simp at this
    · have hsub : fan a b 0 '' interior square ⊆ ellipseRegion a b := by
        rintro _ ⟨⟨s, t⟩, hp, rfl⟩
        rw [interior_square] at hp
        have hs : 0 < s := hp.1.1
        have hs1 : s < 1 := hp.1.2
        have h0 : a * (s * cos (2 * π * t)) / a = s * cos (2 * π * t) := by
          field_simp
        have h1 : b * (s * sin (2 * π * t)) / b = s * sin (2 * π * t) := by
          field_simp
        simp only [ellipseRegion, mem_ofPred_eq, fan, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1]
        have h3 := sin_sq_add_cos_sq (2 * π * t)
        have h4 : (s * cos (2 * π * t)) ^ 2 + (s * sin (2 * π * t)) ^ 2 =
            s ^ 2 := by linear_combination s ^ 2 * h3
        rw [h4]
        nlinarith
      rw [sdiff_eq_empty.2 hsub]
      exact measure_empty

/-- The sides `v = 0` and `v = 1` of the fan are the same radius, run in
opposite directions. -/
private noncomputable def fan_glue (a b : ℝ) : Gluing (fan a b) where
  inner := {(0, 0), (0, 2)}
  mate e := if e.2 = 0 then (0, 2) else (0, 0)
  mate_inner := by decide
  mate_mate := by decide
  opposite := by
    intro e he t
    fin_cases he
    · simp [edge, side, fan]
    · simp [edge, side, fan]

/-- Running a curve at the constant speed `c`. -/
private theorem speed_up {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (F : V → V) (γ : ℝ → V) (c : ℝ) :
    lineSecond F (fun t => γ (c * t)) 0 1 = lineSecond F γ 0 c := by
  have hd : ∀ t, deriv (fun t => γ (c * t)) t = c • deriv γ (c * t) :=
    fun t => deriv_comp_mul_left c γ t
  have h := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun t => ⟪F (γ t), deriv γ t⟫) c
  simp only [mul_zero, mul_one] at h
  rw [lineSecond, lineSecond, ← h, ← intervalIntegral.integral_const_mul]
  simp only [hd, inner_smul_right]

private theorem fan_outer (F : E2 → E2) (a b : ℝ) :
    ∑ e ∈ (fan_glue a b).innerᶜ, lineSecond F (edge (fan a b) e) 0 1 =
      lineSecond F (ellipse a b) 0 (2 * π) := by
  have hc : (fan_glue a b).innerᶜ = {(0, 1), (0, 3)} := by
    change ({(0, 0), (0, 2)} : Finset (Fin 1 × Fin 4))ᶜ = _
    decide
  rw [hc, Finset.sum_pair (by decide)]
  have h3 : edge (fan a b) (0, 3) = fun _ => 0 := by
    funext t
    ext i
    fin_cases i <;> simp [edge, side, fan]
  have h1 : edge (fan a b) (0, 1) = fun t => ellipse a b (2 * π * t) := by
    funext t
    simp [edge, side, fan, ellipse]
  rw [h3, h1, speed_up]
  simp [lineSecond]

/-- **Green's formula for an ellipse**, in particular for a disc
(`a = b = R`): the integral of `∂Q/∂x - ∂P/∂y` over the region is the work
once around the ellipse. -/
theorem green_ellipse {F : E2 → E2} {U : Set E2} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hsub : ellipseRegion a b ⊆ U) :
    ∫ q in ellipseRegion a b, curl2 F q =
      lineSecond F (ellipse a b) 0 (2 * π) := by
  rw [green hU hF (fan_cuts ha hb) ?_ (fan_glue a b), fan_outer]
  rintro i ⟨s, t⟩ ⟨hs, ht⟩
  apply hsub
  have h0 : a * (s * cos (2 * π * t)) / a = s * cos (2 * π * t) := by
    field_simp
  have h1 : b * (s * sin (2 * π * t)) / b = s * sin (2 * π * t) := by
    field_simp
  simp only [ellipseRegion, mem_ofPred_eq, fan, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, h0, h1]
  have h3 := sin_sq_add_cos_sq (2 * π * t)
  have h4 : (s * cos (2 * π * t)) ^ 2 + (s * sin (2 * π * t)) ^ 2 =
      s ^ 2 := by linear_combination s ^ 2 * h3
  rw [h4]
  nlinarith [hs.1, hs.2]

private theorem ellipse_deriv (a b t : ℝ) :
    HasDerivAt (ellipse a b) !₂[-(a * sin t), b * cos t] t := by
  have h1 : HasDerivAt (fun t => a * cos t) (-(a * sin t)) t := by
    convert (hasDerivAt_cos t).const_mul a using 1
    ring
  exact deriv2 h1 ((hasDerivAt_sin t).const_mul b)

/-- The integral of `x dy - y dx` around the ellipse is `2 π a b`, and the
area inside is half of it, `π a b`. -/
theorem ellipse_area {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lineSecond turning (ellipse a b) 0 (2 * π) = 2 * (π * a * b) ∧
    volume.real (ellipseRegion a b) = π * a * b := by
  have h1 : lineSecond turning (ellipse a b) 0 (2 * π) =
      2 * (π * a * b) := by
    unfold lineSecond
    simp only [(ellipse_deriv a b _).deriv, inner2]
    simp only [turning, ellipse, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (fun t => -(b * sin t) * -(a * sin t) + a * cos t * (b * cos t))
        = fun _ => a * b by
      funext t
      linear_combination a * b * sin_sq_add_cos_sq t]
    simp
    ring
  refine ⟨h1, ?_⟩
  rw [area_by_rim (fan_cuts ha hb) (fan_glue a b), fan_outer, h1]
  ring

/-- One side of a polygon: along the segment from `A` to `B` the integral of
`x dy - y dx` is `x_A y_B - x_B y_A`. -/
theorem side_work (A B : E2) :
    lineSecond turning (fun t => A + t • (B - A)) 0 1 = det2 A B := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => A + t • (B - A)) (B - A) t := by
    intro t
    simpa using ((hasDerivAt_id t).smul_const (B - A)).const_add A
  have h : ∀ t : ℝ, ⟪turning (A + t • (B - A)), B - A⟫ = det2 A B := by
    intro t
    simp only [inner2, turning, det2, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  simp only [lineSecond, (hd _).deriv, h]
  simp

private theorem mem_triangle {A B C q : E2} :
    q ∈ convexHull ℝ {A, B, C} ↔ ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ l + m ≤ 1 ∧
      q = A + l • (B - A) + m • (C - A) := by
  constructor
  · intro hq
    refine convexHull_min (t := {q : E2 | ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧
      l + m ≤ 1 ∧ q = A + l • (B - A) + m • (C - A)}) ?_ ?_ hq
    · rintro p (rfl | rfl | rfl)
      · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, le_rfl, by norm_num, by norm_num, by simp⟩
    · rintro _ ⟨l, m, hl, hm, hlm, rfl⟩ _ ⟨l', m', hl', hm', hlm', rfl⟩
        s t hs ht hst
      refine ⟨s * l + t * l', s * m + t * m', by positivity, by positivity,
        by nlinarith, ?_⟩
      have : s = 1 - t := by linarith
      subst this
      module
  · rintro ⟨l, m, hl, hm, hlm, rfl⟩
    have hA : A ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
    have hC : C ∈ convexHull ℝ {A, B, C} := subset_convexHull ℝ _ (by simp)
    have h := (convex_convexHull ℝ {A, B, C}).sum_mem
      (t := (Finset.univ : Finset (Fin 3))) (w := ![1 - l - m, l, m])
      (z := ![A, B, C]) (by
        intro i _
        fin_cases i
        · change 0 ≤ 1 - l - m
          linarith
        · exact hl
        · exact hm) (by
        simp [Fin.sum_univ_three]
        ring) (by
        intro i _
        fin_cases i
        · exact hA
        · exact hB
        · exact hC)
    convert h using 1
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    module

private noncomputable def tri (A B C : E2) (_ : Fin 1) (p : ℝ × ℝ) : E2 :=
  A + (p.1 * (1 - p.2)) • (B - A) + (p.1 * p.2) • (C - A)

private theorem tri_smooth (A B C : E2) (i : Fin 1) {n : WithTop ℕ∞} :
    ContDiff ℝ n (tri A B C i) := by
  unfold tri
  fun_prop

private theorem tri_ru (A B C : E2) (i : Fin 1) (p : ℝ × ℝ) :
    ru (tri A B C i) p = (1 - p.2) • (B - A) + p.2 • (C - A) := by
  refine (patch_velocities ((tri_smooth A B C i (n := 1)).differentiable
    (by norm_num) p)).1.unique ?_
  have h1 : HasDerivAt (fun s : ℝ => s * (1 - p.2)) (1 - p.2) p.1 := by
    simpa using (hasDerivAt_id p.1).mul_const (1 - p.2)
  have h2 : HasDerivAt (fun s : ℝ => s * p.2) p.2 p.1 := by
    simpa using (hasDerivAt_id p.1).mul_const p.2
  exact ((h1.smul_const (B - A)).const_add A).add (h2.smul_const (C - A))

private theorem tri_rv (A B C : E2) (i : Fin 1) (p : ℝ × ℝ) :
    rv (tri A B C i) p = (-p.1) • (B - A) + p.1 • (C - A) := by
  refine (patch_velocities ((tri_smooth A B C i (n := 1)).differentiable
    (by norm_num) p)).2.unique ?_
  have h1 : HasDerivAt (fun s : ℝ => p.1 * (1 - s)) (-p.1) p.2 := by
    simpa using ((hasDerivAt_id p.2).const_sub 1).const_mul p.1
  have h2 : HasDerivAt (fun s : ℝ => p.1 * s) p.1 p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul p.1
  exact ((h1.smul_const (B - A)).const_add A).add (h2.smul_const (C - A))

/-- The line through two points has area zero. -/
private theorem null_side {A B : E2} (h : A ≠ B) :
    volume {q : E2 | det2 (q - A) (B - A) = 0} = 0 := by
  have hw : (!₂[(B - A) 1, -(B - A) 0] : E2) ≠ 0 := by
    intro h0
    apply h
    have h1 := congrArg (fun q : E2 => q 0) h0
    have h2 := congrArg (fun q : E2 => q 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.sub_apply, PiLp.zero_apply] at h1 h2
    ext i
    fin_cases i
    · change A 0 = B 0
      linarith
    · change A 1 = B 1
      linarith
  refine measure_mono_null (fun q hq => ?_)
    (null_line hw (A 0 * (B - A) 1 - A 1 * (B - A) 0))
  simp only [mem_ofPred_eq, det2, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, PiLp.sub_apply] at hq ⊢
  linear_combination hq

private theorem tri_cuts {A B C : E2} (h : 0 < det2 (B - A) (C - A)) :
    IsCutInto (convexHull ℝ {A, B, C}) (tri A B C) where
  smooth i p _ := (tri_smooth A B C i).contDiffAt
  one_to_one i := by
    rw [interior_square]
    rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ heq
    have h0 := congrArg (fun q : E2 => q 0) heq
    have h1 := congrArg (fun q : E2 => q 1) heq
    simp only [tri, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
    have hD := h.ne'
    have e1 : (s * (1 - t) - s' * (1 - t')) * det2 (B - A) (C - A) = 0 := by
      unfold det2
      linear_combination (C - A) 1 * h0 - (C - A) 0 * h1
    have e2 : (s * t - s' * t') * det2 (B - A) (C - A) = 0 := by
      unfold det2
      linear_combination (B - A) 0 * h1 - (B - A) 1 * h0
    have e3 := (mul_eq_zero.1 e1).resolve_right hD
    have e4 := (mul_eq_zero.1 e2).resolve_right hD
    have e5 : s = s' := by linear_combination e3 + e4
    subst e5
    have hs0 : s ≠ 0 := hs.1.ne'
    have e6 : s * (t - t') = 0 := by linear_combination e4
    have e7 := (mul_eq_zero.1 e6).resolve_left hs0
    exact Prod.ext rfl (by linarith)
  positive i p hp := by
    rw [interior_square] at hp
    have hs : 0 < p.1 := hp.1.1
    have he : det2 (ru (tri A B C i) p) (rv (tri A B C i) p) =
        p.1 * det2 (B - A) (C - A) := by
      simp only [tri_ru, tri_rv, det2, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [he]
    positivity
  apart i j hij := absurd (Subsingleton.elim i j) hij
  fill := by
    have hU : ⋃ i, tri A B C i '' interior square =
        tri A B C 0 '' interior square := by
      ext q
      simp only [mem_iUnion, Fin.exists_fin_one]
    have hAB : A ≠ B := by
      rintro rfl
      simp [det2] at h
    have hAC : A ≠ C := by
      rintro rfl
      simp [det2] at h
    have hBC : B ≠ C := by
      rintro rfl
      simp only [det2] at h
      linarith
    rw [hU, ae_eq_set]
    constructor
    · refine measure_mono_null ?_ (measure_union_null (measure_union_null
        (null_side hAB) (null_side hAC)) (null_side hBC))
      rintro q ⟨hq, hnot⟩
      obtain ⟨l, m, hl, hm, hlm, rfl⟩ := mem_triangle.1 hq
      rcases hl.eq_or_lt with rfl | hl'
      · left; right
        simp only [mem_ofPred_eq, det2, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        ring
      rcases hm.eq_or_lt with rfl | hm'
      · left; left
        simp only [mem_ofPred_eq, det2, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        ring
      rcases hlm.lt_or_eq with hlt | heq
      · exfalso
        apply hnot
        have hsum : 0 < l + m := by linarith
        refine ⟨(l + m, m / (l + m)), ?_, ?_⟩
        · rw [interior_square]
          refine ⟨⟨hsum, hlt⟩, ⟨by positivity, ?_⟩⟩
          change m / (l + m) < 1
          rw [div_lt_one hsum]
          linarith
        · simp only [tri]
          rw [show (l + m) * (1 - m / (l + m)) = l by field_simp; ring,
            show (l + m) * (m / (l + m)) = m by field_simp]
      · right
        have hl1 : l = 1 - m := by linarith
        subst hl1
        simp only [mem_ofPred_eq, det2, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        ring
    · have hsub : tri A B C 0 '' interior square ⊆
          convexHull ℝ {A, B, C} := by
        rintro _ ⟨⟨s, t⟩, hp, rfl⟩
        rw [interior_square] at hp
        have hs : 0 < s := hp.1.1
        have hs1 : s < 1 := hp.1.2
        have ht : 0 < t := hp.2.1
        have ht1 : t < 1 := hp.2.2
        refine mem_triangle.2 ⟨s * (1 - t), s * t, ?_, ?_, ?_, rfl⟩
        · exact mul_nonneg hs.le (by linarith)
        · positivity
        · nlinarith
      rw [sdiff_eq_empty.2 hsub]
      exact measure_empty

private noncomputable def tri_glue (A B C : E2) : Gluing (tri A B C) where
  inner := ∅
  mate e := e
  mate_inner := by simp
  mate_mate := by simp
  opposite := by simp

private theorem tri_rim (F : E2 → E2) (A B C : E2) :
    ∑ e ∈ (tri_glue A B C).innerᶜ, lineSecond F (edge (tri A B C) e) 0 1 =
      lineSecond F (fun t => A + t • (B - A)) 0 1
        + lineSecond F (fun t => B + t • (C - B)) 0 1
        + lineSecond F (fun t => C + t • (A - C)) 0 1 := by
  have hc : (tri_glue A B C).innerᶜ = Finset.univ := by
    change (∅ : Finset (Fin 1 × Fin 4))ᶜ = _
    simp
  have h0 : edge (tri A B C) (0, 0) = fun t => A + t • (B - A) := by
    funext t
    simp [edge, side, tri]
  have h1 : edge (tri A B C) (0, 1) = fun t => B + t • (C - B) := by
    funext t
    simp only [edge, side, tri]
    module
  have h2 : edge (tri A B C) (0, 2) = fun t => C + t • (A - C) := by
    funext t
    simp only [edge, side, tri]
    module
  have h3 : edge (tri A B C) (0, 3) = fun _ => A := by
    funext t
    simp [edge, side, tri]
  have h4 : lineSecond F (fun _ => A) 0 1 = 0 := by simp [lineSecond]
  rw [hc, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_four, h0, h1,
    h2, h3, h4, add_zero]

/-- **Green's formula for a triangle** `ABC`, run anticlockwise. A triangle
is a patch: one side of the square shrinks to the corner `A`. -/
theorem green_triangle {F : E2 → E2} {U : Set E2} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {A B C : E2}
    (h : 0 < det2 (B - A) (C - A)) (hsub : convexHull ℝ {A, B, C} ⊆ U) :
    ∫ q in convexHull ℝ {A, B, C}, curl2 F q =
      lineSecond F (fun t => A + t • (B - A)) 0 1
        + lineSecond F (fun t => B + t • (C - B)) 0 1
        + lineSecond F (fun t => C + t • (A - C)) 0 1 := by
  rw [green hU hF (tri_cuts h) (fun i p hp => hsub ?_) (tri_glue A B C),
    tri_rim]
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  refine mem_triangle.2 ⟨p.1 * (1 - p.2), p.1 * p.2,
    mul_nonneg h1 (by linarith), mul_nonneg h1 h3, ?_, rfl⟩
  linarith

private theorem triangle_positive {A B C : E2}
    (h : 0 < det2 (B - A) (C - A)) :
    volume.real (convexHull ℝ {A, B, C}) = det2 (B - A) (C - A) / 2 := by
  rw [area_by_rim (tri_cuts h) (tri_glue A B C), tri_rim, side_work,
    side_work, side_work]
  simp only [det2, PiLp.sub_apply]
  ring

/-- **The area of a triangle** with the vertices `A`, `B`, `C` is half of
`|det (B - A, C - A)|`. -/
theorem triangle_area (A B C : E2) :
    volume.real (convexHull ℝ {A, B, C}) = |det2 (B - A) (C - A)| / 2 := by
  rcases lt_trichotomy (det2 (B - A) (C - A)) 0 with h | h | h
  · have hs : det2 (C - A) (B - A) = -det2 (B - A) (C - A) := by
      unfold det2
      ring
    have h' : 0 < det2 (C - A) (B - A) := by linarith
    rw [show ({A, B, C} : Set E2) = {A, C, B} by
      rw [pair_comm], triangle_positive h', abs_of_neg h, hs]
  · have hz : volume (convexHull ℝ {A, B, C}) = 0 := by
      by_cases hAB : A = B
      · by_cases hAC : A = C
        · subst hAB
          subst hAC
          simp
        · refine measure_mono_null (fun q hq => ?_) (null_side hAC)
          obtain ⟨l, m, -, -, -, rfl⟩ := mem_triangle.1 hq
          subst hAB
          simp only [mem_ofPred_eq, det2, PiLp.add_apply, PiLp.smul_apply,
            PiLp.sub_apply, smul_eq_mul]
          ring
      · refine measure_mono_null (fun q hq => ?_) (null_side hAB)
        obtain ⟨l, m, -, -, -, rfl⟩ := mem_triangle.1 hq
        simp only [mem_ofPred_eq, det2, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul] at h ⊢
        linear_combination -m * h
    rw [Measure.real, hz, h]
    simp
  · rw [triangle_positive h, abs_of_pos h]

/-- **A polygon cut into triangles.** The polygon `K` has the vertices `p 0`,
`p 1`, … in this order. The triangles `T i` are run anticlockwise, have no
common area and fill `K`. The side from `p k` to `p (k + 1)` is the side
`outer k` of one triangle, and every other side of a triangle is a side of
another one, run in the opposite direction. -/
structure IsPolygon {ι : Type*} {n : ℕ} [NeZero n] (K : Set E2)
    (p : Fin n → E2) (T : ι → Fin 3 → E2) (outer : Fin n → ι × Fin 3)
    (mate : ι × Fin 3 → ι × Fin 3) : Prop where
  ccw : ∀ i, 0 < det2 (T i 1 - T i 0) (T i 2 - T i 0)
  apart : Pairwise fun i j =>
    AEDisjoint volume (convexHull ℝ {T i 0, T i 1, T i 2})
      (convexHull ℝ {T j 0, T j 1, T j 2})
  fill : K = ⋃ i, convexHull ℝ {T i 0, T i 1, T i 2}
  outer_inj : Function.Injective outer
  outer_start : ∀ k, T (outer k).1 (outer k).2 = p k
  outer_stop : ∀ k, T (outer k).1 ((outer k).2 + 1) = p (k + 1)
  mate_inner : ∀ e ∉ range outer, mate e ∉ range outer
  mate_mate : ∀ e ∉ range outer, mate (mate e) = e
  mate_start : ∀ e ∉ range outer,
    T (mate e).1 (mate e).2 = T e.1 (e.2 + 1)
  mate_stop : ∀ e ∉ range outer,
    T (mate e).1 ((mate e).2 + 1) = T e.1 e.2

/-- **The area of a polygon from its vertices.** If a polygon with the
vertices `p k = (x_k, y_k)`, in anticlockwise order, is cut into triangles,
then its area is half the sum of the numbers `x_k y_{k+1} - x_{k+1} y_k`. -/
theorem polygon_area {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n]
    {K : Set E2} {p : Fin n → E2} {T : ι → Fin 3 → E2}
    {outer : Fin n → ι × Fin 3} {mate : ι × Fin 3 → ι × Fin 3}
    (h : IsPolygon K p T outer mate) :
    volume.real K = (∑ k, det2 (p k) (p (k + 1))) / 2 := by
  classical
  let c : ι × Fin 3 → ℝ := fun e => det2 (T e.1 e.2) (T e.1 (e.2 + 1))
  have hT : ∀ i, volume.real (convexHull ℝ {T i 0, T i 1, T i 2}) =
      (∑ k, c (i, k)) / 2 := by
    intro i
    rw [triangle_positive (h.ccw i), Fin.sum_univ_three]
    simp only [c, det2, PiLp.sub_apply]
    norm_num
    ring
  have hcomp : ∀ i, IsCompact (convexHull ℝ {T i 0, T i 1, T i 2}) :=
    fun i => Finite.isCompact_convexHull ℝ (toFinite _)
  have hK : volume.real K =
      ∑ i, volume.real (convexHull ℝ {T i 0, T i 1, T i 2}) := by
    rw [h.fill, Measure.real, measure_iUnion₀ h.apart
      (fun i => (hcomp i).measurableSet.nullMeasurableSet), tsum_fintype,
      ENNReal.toReal_sum fun i _ => (hcomp i).measure_ne_top]
    rfl
  let O : Finset (ι × Fin 3) := Finset.univ.image outer
  have hO : ∀ e, e ∈ O ↔ e ∈ range outer := by simp [O]
  have hin : ∑ e ∈ Oᶜ, c e = 0 := by
    have hneg : ∀ e ∈ Oᶜ, c (mate e) = -c e := by
      intro e he
      rw [Finset.mem_compl, hO] at he
      simp only [c, h.mate_start e he, h.mate_stop e he, det2]
      ring
    have hmem : ∀ e ∈ Oᶜ, mate e ∈ Oᶜ := by
      intro e he
      rw [Finset.mem_compl, hO] at he ⊢
      exact h.mate_inner e he
    have hinv : ∀ e ∈ Oᶜ, mate (mate e) = e := by
      intro e he
      rw [Finset.mem_compl, hO] at he
      exact h.mate_mate e he
    have hsum : ∑ e ∈ Oᶜ, c e = ∑ e ∈ Oᶜ, c (mate e) :=
      (Finset.sum_bij' (fun e _ => mate e) (fun e _ => mate e) hmem hmem
        hinv hinv fun _ _ => rfl).symm
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hsum
    linarith
  have hout : ∑ e ∈ O, c e = ∑ k, det2 (p k) (p (k + 1)) := by
    rw [Finset.sum_image fun a _ b _ hab => h.outer_inj hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c, h.outer_start, h.outer_stop]
  rw [hK, Finset.sum_congr rfl fun i _ => hT i, ← Finset.sum_div,
    ← Fintype.sum_prod_type, ← Finset.sum_add_sum_compl O, hin, hout,
    add_zero]

/-- The vertices of the pentagon of the worked example: `(0, 0)`, `(4, 0)`,
`(5, 3)`, `(2, 5)`, `(-1, 2)`. -/
noncomputable def pentagon (k : Fin 5) : E2 :=
  !₂[![0, 4, 5, 2, -1] k, ![0, 0, 3, 5, 2] k]

/-- The pentagon is cut by the two diagonals from its first vertex. -/
private def fan3 : Fin 3 → Fin 3 → Fin 5 :=
  ![![0, 1, 2], ![0, 2, 3], ![0, 3, 4] ]

private def outer5 : Fin 5 → Fin 3 × Fin 3 :=
  ![(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)]

private def mate5 (e : Fin 3 × Fin 3) : Fin 3 × Fin 3 :=
  if e = (0, 2) then (1, 0) else if e = (1, 0) then (0, 2)
  else if e = (1, 2) then (2, 0) else (1, 2)

private theorem apart_of {A B : E2} (h : A ≠ B) {s t : Set E2}
    (hs : ∀ q ∈ s, 0 ≤ det2 (q - A) (B - A))
    (ht : ∀ q ∈ t, det2 (q - A) (B - A) ≤ 0) : AEDisjoint volume s t :=
  measure_mono_null (fun _ hq => le_antisymm (ht _ hq.2) (hs _ hq.1))
    (null_side h)

private theorem pentagon_ne {i j : Fin 5} (h : i ≠ j) :
    pentagon i ≠ pentagon j := by
  intro he
  have h0 := congrArg (fun q : E2 => q 0) he
  fin_cases i <;> fin_cases j <;> simp [pentagon] at h h0 <;>
    norm_num at h0

private theorem pentagon_polygon :
    IsPolygon (convexHull ℝ (range pentagon)) pentagon
      (fun i k => pentagon (fan3 i k)) outer5 mate5 where
  ccw i := by
    fin_cases i <;> simp [fan3, pentagon, det2] <;> norm_num
  apart := by
    have h01 : AEDisjoint volume
        (convexHull ℝ {pentagon 0, pentagon 1, pentagon 2})
        (convexHull ℝ {pentagon 0, pentagon 2, pentagon 3}) := by
      refine apart_of (pentagon_ne (i := 0) (j := 2) (by decide)) ?_ ?_
      · intro q hq
        obtain ⟨l, m, hl, hm, -, rfl⟩ := mem_triangle.1 hq
        simp [pentagon, det2]
        nlinarith
      · intro q hq
        obtain ⟨l, m, hl, hm, -, rfl⟩ := mem_triangle.1 hq
        simp [pentagon, det2]
        nlinarith
    have h02 : AEDisjoint volume
        (convexHull ℝ {pentagon 0, pentagon 1, pentagon 2})
        (convexHull ℝ {pentagon 0, pentagon 3, pentagon 4}) := by
      refine apart_of (pentagon_ne (i := 0) (j := 2) (by decide)) ?_ ?_
      · intro q hq
        obtain ⟨l, m, hl, hm, -, rfl⟩ := mem_triangle.1 hq
        simp [pentagon, det2]
        nlinarith
      · intro q hq
        obtain ⟨l, m, hl, hm, -, rfl⟩ := mem_triangle.1 hq
        simp [pentagon, det2]
        nlinarith
    have h12 : AEDisjoint volume
        (convexHull ℝ {pentagon 0, pentagon 2, pentagon 3})
        (convexHull ℝ {pentagon 0, pentagon 3, pentagon 4}) := by
      refine apart_of (pentagon_ne (i := 0) (j := 3) (by decide)) ?_ ?_
      · intro q hq
        obtain ⟨l, m, hl, hm, -, rfl⟩ := mem_triangle.1 hq
        simp [pentagon, det2]
        nlinarith
      · intro q hq
        obtain ⟨l, m, hl, hm, -, rfl⟩ := mem_triangle.1 hq
        simp [pentagon, det2]
        nlinarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h01
    · exact h02
    · exact h01.symm
    · exact absurd rfl hij
    · exact h12
    · exact h02.symm
    · exact h12.symm
    · exact absurd rfl hij
  fill := by
    apply Subset.antisymm
    · intro q hq
      have hb : 0 ≤ q 1 ∧ 3 * q 0 - q 1 ≤ 12 ∧ 2 * q 0 + 3 * q 1 ≤ 19 ∧
          q 1 - q 0 ≤ 3 ∧ 0 ≤ 2 * q 0 + q 1 := by
        refine convexHull_min (t := {q : E2 | 0 ≤ q 1 ∧
          3 * q 0 - q 1 ≤ 12 ∧ 2 * q 0 + 3 * q 1 ≤ 19 ∧ q 1 - q 0 ≤ 3 ∧
          0 ≤ 2 * q 0 + q 1}) ?_ ?_ hq
        · rintro _ ⟨k, rfl⟩
          fin_cases k <;> simp [pentagon] <;> norm_num
        · rintro x ⟨x1, x2, x3, x4, x5⟩ y ⟨y1, y2, y3, y4, y5⟩ s t hs ht hst
          have ht' : t = 1 - s := by linarith
          subst ht'
          simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
      obtain ⟨h1, h2, h3, h4, h5⟩ := hb
      rw [mem_iUnion]
      by_cases c1 : 0 ≤ 3 * q 0 - 5 * q 1
      · refine ⟨0, mem_triangle.2 ⟨(3 * q 0 - 5 * q 1) / 12, q 1 / 3,
          by linarith, by linarith, by linarith, ?_⟩⟩
        ext i
        fin_cases i <;> simp [fan3, pentagon]
        ring
      by_cases c2 : 0 ≤ 5 * q 0 - 2 * q 1
      · refine ⟨1, mem_triangle.2 ⟨(5 * q 0 - 2 * q 1) / 19,
          (5 * q 1 - 3 * q 0) / 19,
          by linarith, by linarith, by linarith, ?_⟩⟩
        ext i
        fin_cases i <;> simp [fan3, pentagon] <;> ring
      · refine ⟨2, mem_triangle.2 ⟨(2 * q 0 + q 1) / 9,
          (2 * q 1 - 5 * q 0) / 9,
          by linarith, by linarith, by linarith, ?_⟩⟩
        ext i
        fin_cases i <;> simp [fan3, pentagon] <;> ring
    · refine iUnion_subset fun i => convexHull_mono ?_
      rintro _ (rfl | rfl | rfl) <;> exact mem_range_self _
  outer_inj := by decide
  outer_start k := by
    fin_cases k <;> rfl
  outer_stop k := by
    fin_cases k <;> rfl
  mate_inner := by
    simp only [mem_range]
    decide
  mate_mate := by
    simp only [mem_range]
    decide
  mate_start := by
    have h : ∀ e, (¬ ∃ k, outer5 k = e) →
        fan3 (mate5 e).1 (mate5 e).2 = fan3 e.1 (e.2 + 1) := by decide
    intro e he
    exact congrArg pentagon (h e he)
  mate_stop := by
    have h : ∀ e, (¬ ∃ k, outer5 k = e) →
        fan3 (mate5 e).1 ((mate5 e).2 + 1) = fan3 e.1 e.2 := by decide
    intro e he
    exact congrArg pentagon (h e he)

/-- **The worked example.** The five numbers `x_k y_{k+1} - x_{k+1} y_k` are
`0`, `12`, `19`, `9` and `0`; the area of the pentagon is half their sum,
`20`. -/
theorem pentagon_area :
    (fun k => det2 (pentagon k) (pentagon (k + 1))) = ![0, 12, 19, 9, 0] ∧
    volume.real (convexHull ℝ (range pentagon)) = 20 := by
  have h : (fun k => det2 (pentagon k) (pentagon (k + 1))) =
      ![0, 12, 19, 9, 0] := by
    funext k
    fin_cases k <;> simp [pentagon, det2] <;> norm_num
  refine ⟨h, ?_⟩
  rw [polygon_area pentagon_polygon]
  have h' : ∀ k, det2 (pentagon k) (pentagon (k + 1)) =
      ![0, 12, 19, 9, 0] k := fun k => congrFun h k
  simp only [h', Fin.sum_univ_five]
  norm_num

/-! ## Surfaces: E, F, G and the area -/

/-- The coefficient `E = ⟨r_u, r_u⟩` of a patch. -/
noncomputable def coefE (r : ℝ × ℝ → E3) (p : ℝ × ℝ) : ℝ :=
  ⟪ru r p, ru r p⟫

/-- The coefficient `F = ⟨r_u, r_v⟩` of a patch. -/
noncomputable def coefF (r : ℝ × ℝ → E3) (p : ℝ × ℝ) : ℝ :=
  ⟪ru r p, rv r p⟫

/-- The coefficient `G = ⟨r_v, r_v⟩` of a patch. -/
noncomputable def coefG (r : ℝ × ℝ → E3) (p : ℝ × ℝ) : ℝ :=
  ⟪rv r p, rv r p⟫

/-- **Lengths on a surface.** A curve `(u(t), v(t))` in the plane of the
parameters becomes a curve on the surface with the speed
`√(E u'² + 2 F u' v' + G v'²)`. -/
theorem speed_on_surface {r : ℝ × ℝ → E3} {u v : ℝ → ℝ} {u' v' t : ℝ}
    (hr : DifferentiableAt ℝ r (u t, v t)) (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) :
    ‖deriv (fun s => r (u s, v s)) t‖ =
      √(coefE r (u t, v t) * u' ^ 2 + 2 * coefF r (u t, v t) * u' * v'
        + coefG r (u t, v t) * v' ^ 2) := by
  have h := hr.hasFDerivAt.comp_hasDerivAt t (hu.prodMk hv)
  have h1 : fderiv ℝ r (u t, v t) (u', v') =
      u' • ru r (u t, v t) + v' • rv r (u t, v t) := by
    rw [ru, rv, ← map_smul, ← map_smul, ← map_add]
    simp
  have h2 : deriv (fun s => r (u s, v s)) t =
      u' • ru r (u t, v t) + v' • rv r (u t, v t) := by
    rw [← h1]
    exact h.deriv
  have h3 : ‖deriv (fun s => r (u s, v s)) t‖ ^ 2 =
      coefE r (u t, v t) * u' ^ 2 + 2 * coefF r (u t, v t) * u' * v'
        + coefG r (u t, v t) * v' ^ 2 := by
    rw [h2, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, coefE, coefF, coefG,
      real_inner_comm (ru r (u t, v t)) (rv r (u t, v t))]
    simp
    ring
  rw [← h3, sqrt_sq (norm_nonneg _)]

/-- **The element of area.** The length of `r_u × r_v` is `√(EG - F²)`, and
`EG - F²` is never negative. -/
theorem area_element (r : ℝ × ℝ → E3) (p : ℝ × ℝ) :
    0 ≤ coefE r p * coefG r p - coefF r p ^ 2 ∧
    ‖cross (ru r p) (rv r p)‖ =
      √(coefE r p * coefG r p - coefF r p ^ 2) := by
  have h := IntroVectors.lagrange_identity (ru r p) (rv r p)
  have h1 : coefE r p * coefG r p - coefF r p ^ 2 =
      ‖cross (ru r p) (rv r p)‖ ^ 2 := by
    rw [coefE, coefG, coefF, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    linear_combination -h
  rw [h1]
  exact ⟨sq_nonneg _, (sqrt_sq (norm_nonneg _)).symm⟩

/-- **The surface integral of the first kind**, `∬ f dS`, over the patch `r`
with the parameters in `U`: the values of `f` times the small areas. -/
noncomputable def surfaceFirst (f : E3 → ℝ) (r : ℝ × ℝ → E3)
    (U : Set (ℝ × ℝ)) : ℝ :=
  ∫ p in U, f (r p) * √(coefE r p * coefG r p - coefF r p ^ 2)

/-- **The surface integral of the second kind**, the flux `∬ F · dS` of the
field `F` through the patch `r`, in the direction of `r_u × r_v`. -/
noncomputable def flux (F : E3 → E3) (r : ℝ × ℝ → E3) (U : Set (ℝ × ℝ)) :
    ℝ :=
  ∫ p in U, ⟪F (r p), cross (ru r p) (rv r p)⟫

/-- The flux is the integral of the first kind of the component of the field
along the unit normal `r_u × r_v / ‖r_u × r_v‖`. -/
theorem flux_by_first (F : E3 → E3) (r : ℝ × ℝ → E3) (U : Set (ℝ × ℝ)) :
    flux F r U = ∫ p in U,
      ⟪F (r p), ‖cross (ru r p) (rv r p)‖⁻¹ • cross (ru r p) (rv r p)⟫
        * √(coefE r p * coefG r p - coefF r p ^ 2) := by
  unfold flux
  congr 1
  funext p
  rw [← (area_element r p).2]
  by_cases h : cross (ru r p) (rv r p) = 0
  · simp [h]
  · have : ‖cross (ru r p) (rv r p)‖ ≠ 0 := norm_ne_zero_iff.2 h
    rw [inner_smul_right]
    field_simp

/-- The Jacobian of a change of the parameters `φ (s, t) = (u, v)`. -/
noncomputable def jacobian (φ : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ :=
  (ru φ p).1 * (rv φ p).2 - (rv φ p).1 * (ru φ p).2

private theorem cross_combination (x y : E3) (a b c d : ℝ) :
    cross (a • x + b • y) (c • x + d • y) = (a * d - c * b) • cross x y := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

private theorem cross_change {r : ℝ × ℝ → E3} {φ : ℝ × ℝ → ℝ × ℝ}
    {p : ℝ × ℝ} (hr : DifferentiableAt ℝ r (φ p))
    (hφ : DifferentiableAt ℝ φ p) :
    cross (ru (fun q => r (φ q)) p) (rv (fun q => r (φ q)) p) =
      jacobian φ p • cross (ru r (φ p)) (rv r (φ p)) := by
  have h : ∀ w, fderiv ℝ (fun q => r (φ q)) p w =
      (fderiv ℝ φ p w).1 • ru r (φ p) + (fderiv ℝ φ p w).2 • rv r (φ p) := by
    intro w
    have h1 := (hr.hasFDerivAt.comp p hφ.hasFDerivAt).fderiv
    rw [show (fun q => r (φ q)) = r ∘ φ from rfl, h1, ru, rv, ← map_smul,
      ← map_smul, ← map_add]
    simp
  rw [ru, rv, h, h, cross_combination]
  rfl

/-- **A change of parameters, first kind.** If `φ` is one-to-one and
differentiable on the open set `W`, then `r ∘ φ` over `W` and `r` over
`φ(W)` give the same integral of the first kind. -/
theorem surface_change {f : E3 → ℝ} {r : ℝ × ℝ → E3} {φ : ℝ × ℝ → ℝ × ℝ}
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hφ : DifferentiableOn ℝ φ W)
    (hi : InjOn φ W) (hr : ∀ p ∈ W, DifferentiableAt ℝ r (φ p)) :
    surfaceFirst f (fun p => r (φ p)) W = surfaceFirst f r (φ '' W) := by
  have hd : ∀ p ∈ W, DifferentiableAt ℝ φ p := fun p hp =>
    hφ.differentiableAt (hW.mem_nhds hp)
  rw [surfaceFirst, surfaceFirst,
    integral_image_eq_integral_abs_det_fderiv_smul volume hW.measurableSet
    (fun p hp => (hd p hp).hasFDerivAt.hasFDerivWithinAt) hi]
  refine setIntegral_congr_fun hW.measurableSet fun p hp => ?_
  simp only [← (area_element _ _).2]
  rw [cross_change (hr p hp) (hd p hp), norm_smul, Real.norm_eq_abs,
    det_pair, smul_eq_mul]
  simp only [jacobian, ru, rv]
  ring

/-- **A change of parameters, second kind.** If the Jacobian of `φ` is
positive, the flux stays the same; if it is negative, the normal turns over
and the flux changes its sign. -/
theorem flux_change {F : E3 → E3} {r : ℝ × ℝ → E3} {φ : ℝ × ℝ → ℝ × ℝ}
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hφ : DifferentiableOn ℝ φ W)
    (hi : InjOn φ W) (hr : ∀ p ∈ W, DifferentiableAt ℝ r (φ p)) :
    ((∀ p ∈ W, 0 < jacobian φ p) →
      flux F (fun p => r (φ p)) W = flux F r (φ '' W)) ∧
    ((∀ p ∈ W, jacobian φ p < 0) →
      flux F (fun p => r (φ p)) W = -flux F r (φ '' W)) := by
  have hd : ∀ p ∈ W, DifferentiableAt ℝ φ p := fun p hp =>
    hφ.differentiableAt (hW.mem_nhds hp)
  have h0 : flux F r (φ '' W) = ∫ p in W,
      |jacobian φ p| * ⟪F (r (φ p)), cross (ru r (φ p)) (rv r (φ p))⟫ := by
    rw [flux, integral_image_eq_integral_abs_det_fderiv_smul volume
      hW.measurableSet
      (fun p hp => (hd p hp).hasFDerivAt.hasFDerivWithinAt) hi]
    refine setIntegral_congr_fun hW.measurableSet fun p _ => ?_
    simp only [det_pair, smul_eq_mul, jacobian, ru, rv]
  constructor
  · intro hj
    rw [h0, flux]
    refine setIntegral_congr_fun hW.measurableSet fun p hp => ?_
    simp only [cross_change (hr p hp) (hd p hp), inner_smul_right,
      abs_of_pos (hj p hp)]
  · intro hj
    rw [h0, flux, ← integral_neg]
    refine setIntegral_congr_fun hW.measurableSet fun p hp => ?_
    simp only [cross_change (hr p hp) (hd p hp), inner_smul_right,
      abs_of_neg (hj p hp)]
    ring

/-- An integral over an open rectangle as two integrals. -/
private theorem over_rectangle {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    ∫ p in Ioo a b ×ˢ Ioo c d, g p = ∫ u in a..b, ∫ v in c..d, g (u, v) := by
  have hc : IntegrableOn g (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi : IntegrableOn g (Ioo a b ×ˢ Ioo c d) (volume.prod volume) :=
    hc.mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod, setIntegral_prod _ hi,
    intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
  rw [intervalIntegral.integral_of_le hcd, integral_Ioc_eq_integral_Ioo]

/-- The sphere of radius `R` about `0`, with the colatitude `θ` (the angle
from the north pole) and the longitude `φ`. -/
noncomputable def sphere (R : ℝ) (p : ℝ × ℝ) : E3 :=
  !₂[R * (sin p.1 * cos p.2), R * (sin p.1 * sin p.2), R * cos p.1]

private theorem sphere_smooth (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sphere R) :=
  smooth3 (by fun_prop) (by fun_prop) (by fun_prop)

private theorem sphere_ru (R : ℝ) (p : ℝ × ℝ) : ru (sphere R) p =
    !₂[R * (cos p.1 * cos p.2), R * (cos p.1 * sin p.2),
      R * (-sin p.1)] := by
  refine (patch_velocities ((sphere_smooth R (n := 1)).differentiable
    (by norm_num) p)).1.unique (deriv3 ?_ ?_ ?_)
  · exact ((hasDerivAt_sin p.1).mul_const (cos p.2)).const_mul R
  · exact ((hasDerivAt_sin p.1).mul_const (sin p.2)).const_mul R
  · exact (hasDerivAt_cos p.1).const_mul R

private theorem sphere_rv (R : ℝ) (p : ℝ × ℝ) : rv (sphere R) p =
    !₂[R * (sin p.1 * (-sin p.2)), R * (sin p.1 * cos p.2), 0] := by
  refine (patch_velocities ((sphere_smooth R (n := 1)).differentiable
    (by norm_num) p)).2.unique (deriv3 ?_ ?_ ?_)
  · exact ((hasDerivAt_cos p.2).const_mul (sin p.1)).const_mul R
  · exact ((hasDerivAt_sin p.2).const_mul (sin p.1)).const_mul R
  · exact hasDerivAt_const p.2 (R * cos p.1)

/-- For the sphere `E = R²`, `F = 0`, `G = R² sin² θ`, and `r_θ × r_φ` is
`R sin θ` times the vector from the centre: it points outwards. -/
theorem sphere_coefficients (R : ℝ) (p : ℝ × ℝ) :
    coefE (sphere R) p = R ^ 2 ∧ coefF (sphere R) p = 0 ∧
    coefG (sphere R) p = R ^ 2 * sin p.1 ^ 2 ∧
    cross (ru (sphere R) p) (rv (sphere R) p) =
      (R * sin p.1) • sphere R p := by
  have h1 := sin_sq_add_cos_sq p.1
  have h2 := sin_sq_add_cos_sq p.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [coefE, sphere_ru, inner3]
    simp
    linear_combination R ^ 2 * h1 + R ^ 2 * cos p.1 ^ 2 * h2
  · simp only [coefF, sphere_ru, sphere_rv, inner3]
    simp
    ring
  · simp only [coefG, sphere_rv, inner3]
    simp
    linear_combination R ^ 2 * sin p.1 ^ 2 * h2
  · ext i
    fin_cases i
    · simp [cross, sphere_ru, sphere_rv, sphere]
    · simp [cross, sphere_ru, sphere_rv, sphere]
    · simp [cross, sphere_ru, sphere_rv, sphere]
      linear_combination R ^ 2 * sin p.1 * cos p.1 * h2

/-- **The belt of a sphere.** The part of the sphere of radius `R` between
the colatitudes `α ≤ β` has the area `2πR` times its height
`R cos α - R cos β`: only the height matters, not the place. -/
theorem belt_area (R : ℝ) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ π) :
    surfaceFirst (fun _ => 1) (sphere R) (Ioo α β ×ˢ Ioo 0 (2 * π)) =
      2 * π * R * (R * cos α - R * cos β) := by
  have h : ∀ p ∈ Ioo α β ×ˢ Ioo (0 : ℝ) (2 * π),
      1 * √(coefE (sphere R) p * coefG (sphere R) p
        - coefF (sphere R) p ^ 2) = R ^ 2 * sin p.1 := by
    intro p hp
    obtain ⟨h1, h2, h3, -⟩ := sphere_coefficients R p
    have hs : 0 ≤ sin p.1 := sin_nonneg_of_nonneg_of_le_pi
      (hα.trans hp.1.1.le) (hp.1.2.le.trans hβ)
    rw [h1, h2, h3, one_mul, show R ^ 2 * (R ^ 2 * sin p.1 ^ 2) - 0 ^ 2 =
      (R ^ 2 * sin p.1) ^ 2 by ring, sqrt_sq (by positivity)]
  have hπ := pi_pos
  rw [surfaceFirst, setIntegral_congr_fun
    (measurableSet_Ioo.prod measurableSet_Ioo) h,
    over_rectangle (g := fun p => R ^ 2 * sin p.1) (by fun_prop) hαβ
      (by positivity)]
  simp only [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_sin]
  ring

/-- **The area of the sphere** of radius `R` is `4πR²`. -/
theorem sphere_area (R : ℝ) :
    surfaceFirst (fun _ => 1) (sphere R) (Ioo 0 π ×ˢ Ioo 0 (2 * π)) =
      4 * π * R ^ 2 := by
  rw [belt_area R le_rfl pi_pos.le le_rfl]
  simp
  ring

/-- **The flux of the field `(x, y, z)`** out of the sphere of radius `R` is
`4πR³`, three times the volume of the ball. -/
theorem position_flux (R : ℝ) :
    flux (fun q => q) (sphere R) (Ioo 0 π ×ˢ Ioo 0 (2 * π)) =
      4 * π * R ^ 3 := by
  have h : ∀ p, ⟪sphere R p, cross (ru (sphere R) p) (rv (sphere R) p)⟫ =
      R ^ 3 * sin p.1 := by
    intro p
    have h1 := sin_sq_add_cos_sq p.1
    have h2 := sin_sq_add_cos_sq p.2
    rw [(sphere_coefficients R p).2.2.2, inner_smul_right, inner3]
    simp only [sphere, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination R ^ 3 * sin p.1 * h1 + R ^ 3 * sin p.1 ^ 3 * h2
  have hπ := pi_pos
  simp only [flux, h]
  rw [over_rectangle (g := fun p => R ^ 3 * sin p.1) (by fun_prop) hπ.le
    (by positivity)]
  simp only [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_sin]
  simp
  ring

/-- The torus: a circle of radius `r` whose centre runs along a circle of
radius `R`; `u` is the angle on the small circle, `v` on the large one. -/
noncomputable def torus (R r : ℝ) (p : ℝ × ℝ) : E3 :=
  !₂[(R + r * cos p.1) * cos p.2, (R + r * cos p.1) * sin p.2, r * sin p.1]

private theorem torus_smooth (R r : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (torus R r) :=
  smooth3 (by fun_prop) (by fun_prop) (by fun_prop)

private theorem torus_ru (R r : ℝ) (p : ℝ × ℝ) : ru (torus R r) p =
    !₂[r * (-sin p.1) * cos p.2, r * (-sin p.1) * sin p.2,
      r * cos p.1] := by
  refine (patch_velocities ((torus_smooth R r (n := 1)).differentiable
    (by norm_num) p)).1.unique (deriv3 ?_ ?_ ?_)
  · exact (((hasDerivAt_cos p.1).const_mul r).const_add R).mul_const
      (cos p.2)
  · exact (((hasDerivAt_cos p.1).const_mul r).const_add R).mul_const
      (sin p.2)
  · exact (hasDerivAt_sin p.1).const_mul r

private theorem torus_rv (R r : ℝ) (p : ℝ × ℝ) : rv (torus R r) p =
    !₂[(R + r * cos p.1) * (-sin p.2), (R + r * cos p.1) * cos p.2, 0] := by
  refine (patch_velocities ((torus_smooth R r (n := 1)).differentiable
    (by norm_num) p)).2.unique (deriv3 ?_ ?_ ?_)
  · exact (hasDerivAt_cos p.2).const_mul (R + r * cos p.1)
  · exact (hasDerivAt_sin p.2).const_mul (R + r * cos p.1)
  · exact hasDerivAt_const p.2 (r * sin p.1)

/-- **The torus.** Here `E = r²`, `F = 0`, `G = (R + r cos u)²`, and for
`0 ≤ r ≤ R` the area is `4π²Rr`, the product of the lengths `2πR` and `2πr`
of the two circles. -/
theorem torus_area {R r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    (∀ p, coefE (torus R r) p = r ^ 2 ∧ coefF (torus R r) p = 0 ∧
      coefG (torus R r) p = (R + r * cos p.1) ^ 2) ∧
    surfaceFirst (fun _ => 1) (torus R r)
      (Ioo 0 (2 * π) ×ˢ Ioo 0 (2 * π)) = 4 * π ^ 2 * R * r := by
  have hc : ∀ p, coefE (torus R r) p = r ^ 2 ∧ coefF (torus R r) p = 0 ∧
      coefG (torus R r) p = (R + r * cos p.1) ^ 2 := by
    intro p
    have h1 := sin_sq_add_cos_sq p.1
    have h2 := sin_sq_add_cos_sq p.2
    refine ⟨?_, ?_, ?_⟩
    · simp only [coefE, torus_ru, inner3]
      simp
      linear_combination r ^ 2 * h1 + r ^ 2 * sin p.1 ^ 2 * h2
    · simp only [coefF, torus_ru, torus_rv, inner3]
      simp
      ring
    · simp only [coefG, torus_rv, inner3]
      simp
      linear_combination (R + r * cos p.1) ^ 2 * h2
  refine ⟨hc, ?_⟩
  have h : ∀ p : ℝ × ℝ, 1 * √(coefE (torus R r) p * coefG (torus R r) p
      - coefF (torus R r) p ^ 2) = r * (R + r * cos p.1) := by
    intro p
    obtain ⟨h1, h2, h3⟩ := hc p
    have h4 : 0 ≤ R + r * cos p.1 := by
      nlinarith [neg_one_le_cos p.1]
    rw [h1, h2, h3, one_mul, show r ^ 2 * (R + r * cos p.1) ^ 2 - 0 ^ 2 =
      (r * (R + r * cos p.1)) ^ 2 by ring, sqrt_sq (by positivity)]
  have hπ := pi_pos
  simp only [surfaceFirst, h]
  rw [over_rectangle (g := fun p => r * (R + r * cos p.1)) (by fun_prop)
    (by positivity) (by positivity)]
  simp only [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul]
  have hi : ∫ x in (0 : ℝ)..2 * π, (R + r * cos x) = 2 * π * R := by
    rw [intervalIntegral.integral_add (by simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [hi]
  ring

/-- **A graph** `z = h (x, y)`: `EG - F² = 1 + h_x² + h_y²`, so that the area
over `U` is the integral of `√(1 + h_x² + h_y²)`. -/
theorem graph_area {h : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : MeasurableSet U)
    (hh : ∀ p ∈ U, DifferentiableAt ℝ h p) :
    surfaceFirst (fun _ => 1) (fun p => !₂[p.1, p.2, h p]) U =
      ∫ p in U, √(1 + ru h p ^ 2 + rv h p ^ 2) := by
  have hd : ∀ p ∈ U, DifferentiableAt ℝ
      (fun p : ℝ × ℝ => (!₂[p.1, p.2, h p] : E3)) p := by
    intro p hp
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact differentiableAt_fst
    · exact differentiableAt_snd
    · exact hh p hp
  refine setIntegral_congr_fun hU fun p hp => ?_
  have h1 : ru (fun p : ℝ × ℝ => (!₂[p.1, p.2, h p] : E3)) p =
      !₂[1, 0, ru h p] :=
    (patch_velocities (hd p hp)).1.unique (deriv3 (hasDerivAt_id p.1)
      (hasDerivAt_const p.1 p.2) (patch_velocities (hh p hp)).1)
  have h2 : rv (fun p : ℝ × ℝ => (!₂[p.1, p.2, h p] : E3)) p =
      !₂[0, 1, rv h p] :=
    (patch_velocities (hd p hp)).2.unique (deriv3 (hasDerivAt_const p.2 p.1)
      (hasDerivAt_id p.2) (patch_velocities (hh p hp)).2)
  simp only [one_mul, coefE, coefF, coefG, h1, h2, inner3]
  congr 1
  simp
  ring

/-- **A check of the two areas.** They are the derivatives of the volumes
`4/3 π R³` of the ball, by `R`, and `2π² R r²` of the solid torus, by `r`: a
thin layer on a surface has nearly the volume area times thickness. -/
theorem area_from_volume (R r : ℝ) :
    HasDerivAt (fun s => 4 / 3 * π * s ^ 3) (4 * π * R ^ 2) R ∧
    HasDerivAt (fun s => 2 * π ^ 2 * R * s ^ 2) (4 * π ^ 2 * R * r) r := by
  constructor
  · convert (hasDerivAt_pow 3 R).const_mul (4 / 3 * π) using 1
    norm_num
    ring
  · convert (hasDerivAt_pow 2 r).const_mul (2 * π ^ 2 * R) using 1
    norm_num
    ring

/-- **The upper half of a spherical shell** of radius `R`: its area is `2πR²`,
the integral of the height is `∬ z dS = πR³`, and the mean height, the height
of the centre of mass of a homogeneous shell, is `R / 2`. -/
theorem half_shell {R : ℝ} (hR : 0 < R) :
    surfaceFirst (fun _ => 1) (sphere R) (Ioo 0 (π / 2) ×ˢ Ioo 0 (2 * π)) =
      2 * π * R ^ 2 ∧
    surfaceFirst (fun p => p 2) (sphere R)
      (Ioo 0 (π / 2) ×ˢ Ioo 0 (2 * π)) = π * R ^ 3 ∧
    π * R ^ 3 / (2 * π * R ^ 2) = R / 2 := by
  have hπ := pi_pos
  refine ⟨?_, ?_, by field_simp⟩
  · rw [belt_area R le_rfl (by positivity) (by linarith)]
    simp
    ring
  · have h : ∀ p ∈ Ioo 0 (π / 2) ×ˢ Ioo (0 : ℝ) (2 * π),
        sphere R p 2 * √(coefE (sphere R) p * coefG (sphere R) p
          - coefF (sphere R) p ^ 2) = R ^ 3 * (sin p.1 * cos p.1) := by
      intro p hp
      obtain ⟨h1, h2, h3, -⟩ := sphere_coefficients R p
      have hs : 0 ≤ sin p.1 := sin_nonneg_of_nonneg_of_le_pi hp.1.1.le
        (by linarith [hp.1.2])
      rw [h1, h2, h3, show R ^ 2 * (R ^ 2 * sin p.1 ^ 2) - 0 ^ 2 =
        (R ^ 2 * sin p.1) ^ 2 by ring, sqrt_sq (by positivity)]
      simp [sphere]
      ring
    rw [surfaceFirst, setIntegral_congr_fun
      (measurableSet_Ioo.prod measurableSet_Ioo) h,
      over_rectangle (g := fun p => R ^ 3 * (sin p.1 * cos p.1))
        (by fun_prop) (by positivity) (by positivity)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [show (fun u => (2 * π - 0) * (R ^ 3 * (sin u * cos u))) =
      fun u => 2 * π * R ^ 3 * (sin u * cos u) by funext u; ring,
      intervalIntegral.integral_const_mul, integral_sin_mul_cos₁]
    simp
    ring

/-! ## A region with a hole -/

/-- The closed ring between the circles of radius `a` and `b` about `0`. -/
def annulus (a b : ℝ) : Set E2 :=
  {p | a ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ b ^ 2}

private noncomputable def ringPatch (a b : ℝ) (_ : Fin 1) (p : ℝ × ℝ) : E2 :=
  !₂[(a + (b - a) * p.1) * cos (2 * π * p.2),
    (a + (b - a) * p.1) * sin (2 * π * p.2)]

private theorem ringPatch_smooth (a b : ℝ) (i : Fin 1) {n : WithTop ℕ∞} :
    ContDiff ℝ n (ringPatch a b i) :=
  smooth2 (by fun_prop) (by fun_prop)

private theorem ringPatch_det (a b : ℝ) (i : Fin 1) (p : ℝ × ℝ) :
    det2 (ru (ringPatch a b i) p) (rv (ringPatch a b i) p) =
      (b - a) * (a + (b - a) * p.1) * (2 * π) := by
  have hd := (ringPatch_smooth a b i (n := 1)).differentiable
    (by norm_num) p
  have h1 : HasDerivAt (fun s : ℝ => a + (b - a) * s) (b - a) p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul (b - a)).const_add a
  have h2 : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) p.2 := by
    simpa using (hasDerivAt_id p.2).const_mul (2 * π)
  have hu := (patch_velocities hd).1.unique (deriv2
    (h1.mul_const (cos (2 * π * p.2))) (h1.mul_const (sin (2 * π * p.2))))
  have hv := (patch_velocities hd).2.unique (deriv2
    (h2.cos.const_mul (a + (b - a) * p.1))
    (h2.sin.const_mul (a + (b - a) * p.1)))
  rw [hu, hv, det2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (b - a) * (a + (b - a) * p.1) * (2 * π) *
    sin_sq_add_cos_sq (2 * π * p.2)

private theorem ringPatch_sq (a b : ℝ) (i : Fin 1) (p : ℝ × ℝ) :
    ringPatch a b i p 0 ^ 2 + ringPatch a b i p 1 ^ 2 =
      (a + (b - a) * p.1) ^ 2 := by
  simp only [ringPatch, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  linear_combination (a + (b - a) * p.1) ^ 2 *
    sin_sq_add_cos_sq (2 * π * p.2)

private theorem null_circle (R : ℝ) (hR : 0 < R) :
    volume {p : E2 | p 0 ^ 2 + p 1 ^ 2 = R ^ 2} = 0 := by
  have h : {p : E2 | p 0 ^ 2 + p 1 ^ 2 = R ^ 2} = Metric.sphere 0 R := by
    ext p
    have h1 : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner2]
      ring
    rw [mem_sphere_zero_iff_norm, mem_ofPred_eq, ← h1]
    exact pow_left_inj₀ (norm_nonneg p) hR.le two_ne_zero
  rw [h]
  exact Measure.addHaar_sphere volume 0 R

private theorem ring_cuts {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsCutInto (annulus a b) (ringPatch a b) where
  smooth i p _ := (ringPatch_smooth a b i).contDiffAt
  one_to_one i := by
    rw [interior_square]
    rintro ⟨s, t⟩ ⟨hs, ht⟩ ⟨s', t'⟩ ⟨hs', ht'⟩ h
    have h0 := congrArg (fun q : E2 => q 0) h
    have h1 := congrArg (fun q : E2 => q 1) h
    have hba : 0 < b - a := sub_pos.2 hab
    obtain ⟨h2, h3⟩ := same_angle
      (add_pos ha (mul_pos hba hs.1)) (add_pos ha (mul_pos hba hs'.1))
      ht ht' h0 h1
    exact Prod.ext (mul_left_cancel₀ hba.ne' (add_left_cancel h2)) h3
  positive i p hp := by
    rw [interior_square] at hp
    have hs : 0 < p.1 := hp.1.1
    have hba : 0 < b - a := sub_pos.2 hab
    have hπ := pi_pos
    rw [ringPatch_det]
    positivity
  apart i j hij := absurd (Subsingleton.elim i j) hij
  fill := by
    have hba : 0 < b - a := sub_pos.2 hab
    have hU : ⋃ i, ringPatch a b i '' interior square =
        ringPatch a b 0 '' interior square := by
      ext q
      simp only [mem_iUnion, Fin.exists_fin_one]
    rw [hU, ae_eq_set]
    constructor
    · -- what is missing lies on the axis or on the two circles
      have hsub : annulus a b \ ringPatch a b 0 '' interior square ⊆
          {p : E2 | (!₂[0, 1] : E2) 0 * p 0 + (!₂[0, 1] : E2) 1 * p 1 = 0} ∪
          ({p : E2 | p 0 ^ 2 + p 1 ^ 2 = a ^ 2} ∪
            {p : E2 | p 0 ^ 2 + p 1 ^ 2 = b ^ 2}) := by
        rintro p ⟨hp, hnot⟩
        by_cases hy : p 1 = 0
        · left
          simp [hy]
        right
        by_contra hrim
        rw [mem_union, not_or] at hrim
        have h1 : a ^ 2 < p 0 ^ 2 + p 1 ^ 2 :=
          lt_of_le_of_ne hp.1 (Ne.symm hrim.1)
        have h2 : p 0 ^ 2 + p 1 ^ 2 < b ^ 2 := lt_of_le_of_ne hp.2 hrim.2
        obtain ⟨σ, t, hσ, ht, h3, h4, h5⟩ := polar_of (x := p 0) hy
        rw [← h5] at h1 h2
        have h6 : a < σ := lt_of_pow_lt_pow_left₀ 2 hσ.le h1
        have h7 : σ < b := lt_of_pow_lt_pow_left₀ 2 (by linarith) h2
        apply hnot
        refine ⟨((σ - a) / (b - a), t), ?_, ?_⟩
        · rw [interior_square]
          refine ⟨⟨div_pos (by linarith) hba, ?_⟩, ht⟩
          rw [div_lt_one hba]
          linarith
        · have h8 : a + (b - a) * ((σ - a) / (b - a)) = σ := by
            field_simp
            ring
          ext i
          fin_cases i
          · change (a + (b - a) * ((σ - a) / (b - a))) * cos (2 * π * t)
              = p 0
            rw [h8, h3]
          · change (a + (b - a) * ((σ - a) / (b - a))) * sin (2 * π * t)
              = p 1
            rw [h8, h4]
      refine measure_mono_null hsub (measure_union_null ?_
        (measure_union_null (null_circle a ha)
          (null_circle b (ha.trans hab))))
      refine null_line ?_ 0
      intro h
      have := congrArg (fun q : E2 => q 1) h
      simp at this
    · have hsub : ringPatch a b 0 '' interior square ⊆ annulus a b := by
        rintro _ ⟨p, hp, rfl⟩
        rw [interior_square] at hp
        have hs : 0 < p.1 := hp.1.1
        have hs1 : p.1 < 1 := hp.1.2
        rw [annulus, mem_ofPred_eq, ringPatch_sq]
        have h1 : 0 < (b - a) * p.1 := mul_pos hba hs
        have h2 : (b - a) * p.1 < b - a := by nlinarith
        constructor
        · exact pow_le_pow_left₀ ha.le (by linarith) 2
        · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
      rw [sdiff_eq_empty.2 hsub]
      exact measure_empty

private noncomputable def ring_glue (a b : ℝ) : Gluing (ringPatch a b) where
  inner := {(0, 0), (0, 2)}
  mate e := if e.2 = 0 then (0, 2) else (0, 0)
  mate_inner := by decide
  mate_mate := by decide
  opposite := by
    intro e he t
    fin_cases he
    · simp [edge, side, ringPatch]
    · simp [edge, side, ringPatch]

/-- **Green's formula for a ring.** The rim of a region with a hole has two
parts. The region lies on the left of both: the outer circle is run
anticlockwise, the inner one clockwise. -/
theorem green_ring {F : E2 → E2} {U : Set E2} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsub : annulus a b ⊆ U) :
    ∫ q in annulus a b, curl2 F q =
      lineSecond F (circle b) 0 (2 * π)
        - lineSecond F (circle a) 0 (2 * π) := by
  have hm : ∀ i, MapsTo (ringPatch a b i) square U := by
    rintro i p ⟨hs, -⟩
    apply hsub
    rw [annulus, mem_ofPred_eq, ringPatch_sq]
    have h1 : 0 ≤ (b - a) * p.1 := mul_nonneg (sub_pos.2 hab).le hs.1
    have h2 : (b - a) * p.1 ≤ b - a := by nlinarith [hs.2]
    constructor
    · exact pow_le_pow_left₀ ha.le (by linarith) 2
    · exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hc : (ring_glue a b).innerᶜ = {(0, 1), (0, 3)} := by
    change ({(0, 0), (0, 2)} : Finset (Fin 1 × Fin 4))ᶜ = _
    decide
  rw [green hU hF (ring_cuts ha hab) hm (ring_glue a b), hc,
    Finset.sum_pair (by decide)]
  have h1 : edge (ringPatch a b) (0, 1) = fun t => circle b (2 * π * t) := by
    funext t
    simp [edge, side, ringPatch, circle]
  have h3 : edge (ringPatch a b) (0, 3) =
      fun t => (fun s => circle a (2 * π * s)) (0 + 1 - t) := by
    funext t
    simp [edge, side, ringPatch, circle]
  rw [h1, h3, (reversal (fun _ => 0) F (fun s => circle a (2 * π * s))
    0 1).2, speed_up, speed_up]
  ring

/-! ## A block and its six faces: the formula behind Gauss -/

/-- The closed cube `[0, 1]³`, over which the blocks of a body are given. -/
def cube : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ square

private theorem square_compact : IsCompact square :=
  isCompact_Icc.prod isCompact_Icc

private theorem cube_compact : IsCompact cube :=
  isCompact_Icc.prod square_compact

/-- The cyclic exchange of the coordinates of a cube. -/
private def cyc : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L
        ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

private theorem cyc_apply (x y z : ℝ) : cyc (x, y, z) = (z, x, y) := rfl

private theorem cyc_preserves (g : ℝ × ℝ × ℝ → ℝ) :
    ∫ p in cube, g (cyc p) = ∫ p in cube, g p := by
  let e : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ :=
    MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_prodAssoc.symm).trans Measure.measurePreserving_swap
  have hc : ∀ p, cyc p = e p := fun p => rfl
  have hpre : e ⁻¹' cube = cube := by
    ext ⟨x, y, z⟩
    change (z, x, y) ∈ cube ↔ (x, y, z) ∈ cube
    simp only [cube, square, mem_prod]
    tauto
  have h := he.setIntegral_preimage_emb e.measurableEmbedding g cube
  rw [hpre] at h
  simpa only [hc] using h

private theorem cyc_cube {p : ℝ × ℝ × ℝ} (hp : p ∈ cube) : cyc p ∈ cube := by
  obtain ⟨x, y, z⟩ := p
  rw [cyc_apply]
  simp only [cube, square, mem_prod] at hp ⊢
  tauto

/-- Newton and Leibniz along the first axis, for every point of the face. -/
private theorem along {g : ℝ × ℝ × ℝ → ℝ}
    (hg : ∀ p ∈ cube, ContDiffAt ℝ 1 g p) :
    ∫ p in cube, fderiv ℝ g p (1, 0, 0) =
      (∫ q in square, g (1, q)) - ∫ q in square, g (0, q) := by
  have hc : ContinuousOn (fun p => fderiv ℝ g p (1, 0, 0)) cube :=
    fun p hp => (((hg p hp).fderiv_right (m := 0)
      (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
  have hgc : ContinuousOn g cube := fun p hp =>
    (hg p hp).continuousAt.continuousWithinAt
  have hi : IntegrableOn (fun p => fderiv ℝ g p (1, 0, 0))
      (Icc (0 : ℝ) 1 ×ˢ square) (volume.prod volume) :=
    hc.integrableOn_compact cube_compact
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, IntegrableOn (fun q => g (s, q)) square := by
    intro s hs
    have h : ContinuousOn (fun q => g (s, q)) square :=
      hgc.comp (by fun_prop) fun q hq => ⟨hs, hq⟩
    exact h.integrableOn_compact square_compact
  rw [← integral_sub (hs 1 (by simp)) (hs 0 (by simp))]
  rw [IntegrableOn, ← Measure.prod_restrict] at hi
  rw [cube, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_symm _ hi]
  refine setIntegral_congr_fun square_compact.measurableSet fun q hq => ?_
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x => g (x, q))
      (fderiv ℝ g (x, q) (1, 0, 0)) x := by
    intro x hx
    have h1 := ((hg (x, q) ⟨hx, hq⟩).differentiableAt
      (by norm_num)).hasFDerivAt
    exact h1.comp_hasDerivAt x
      ((hasDerivAt_id x).prodMk (hasDerivAt_const x q))
  change ∫ x in Icc (0 : ℝ) 1, fderiv ℝ g (x, q) (1, 0, 0) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    zero_le_one]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => g (x, q)) (fun x hx => ?_) ?_
  · rw [uIcc_of_le zero_le_one] at hx
    exact hd x hx
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact hc.comp (by fun_prop) fun x hx => ⟨hx, hq⟩

/-- **Gauss's formula on the cube** `[0, 1]³` for three functions of class
`C¹`, the coordinates of a field: Newton and Leibniz along each of the three
axes. Every difference is the flux through two opposite faces. -/
theorem gauss_cube {g₁ g₂ g₃ : ℝ × ℝ × ℝ → ℝ}
    (h₁ : ∀ p ∈ cube, ContDiffAt ℝ 1 g₁ p)
    (h₂ : ∀ p ∈ cube, ContDiffAt ℝ 1 g₂ p)
    (h₃ : ∀ p ∈ cube, ContDiffAt ℝ 1 g₃ p) :
    ∫ p in cube, (fderiv ℝ g₁ p (1, 0, 0) + fderiv ℝ g₂ p (0, 1, 0)
        + fderiv ℝ g₃ p (0, 0, 1)) =
      ((∫ q in square, g₁ (1, q)) - ∫ q in square, g₁ (0, q))
      + ((∫ q in square, g₂ (q.2, 1, q.1)) - ∫ q in square, g₂ (q.2, 0, q.1))
      + ((∫ q in square, g₃ (q.1, q.2, 1))
        - ∫ q in square, g₃ (q.1, q.2, 0)) := by
  have hcont : ∀ g : ℝ × ℝ × ℝ → ℝ, (∀ p ∈ cube, ContDiffAt ℝ 1 g p) →
      ∀ w, IntegrableOn (fun p => fderiv ℝ g p w) cube := by
    intro g hg w
    refine ContinuousOn.integrableOn_compact cube_compact fun p hp => ?_
    exact (((hg p hp).fderiv_right (m := 0)
      (by norm_num)).continuousAt.clm_apply
        continuousAt_const).continuousWithinAt
  have hchain : ∀ (g : ℝ × ℝ × ℝ → ℝ) (c : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ),
      (∀ p ∈ cube, c p ∈ cube) → (∀ p ∈ cube, ContDiffAt ℝ 1 g p) →
      ∀ w, ∀ p ∈ cube, fderiv ℝ (fun p => g (c p)) p w =
        fderiv ℝ g (c p) (c w) := by
    intro g c hc hg w p hp
    have := ((hg _ (hc p hp)).differentiableAt (by norm_num)).hasFDerivAt.comp
      p c.hasFDerivAt
    rw [show (fun p => g (c p)) = g ∘ c from rfl, this.fderiv]
    rfl
  have e2 : ∫ p in cube, fderiv ℝ g₂ p (0, 1, 0) =
      (∫ q in square, g₂ (q.2, 1, q.1))
        - ∫ q in square, g₂ (q.2, 0, q.1) := by
    rw [← cyc_preserves]
    refine (setIntegral_congr_fun cube_compact.measurableSet fun p hp =>
      (hchain g₂ cyc (fun _ => cyc_cube) h₂ (1, 0, 0) p hp).symm).trans ?_
    exact along fun p hp =>
      (h₂ _ (cyc_cube hp)).comp p cyc.contDiff.contDiffAt
  have e3 : ∫ p in cube, fderiv ℝ g₃ p (0, 0, 1) =
      (∫ q in square, g₃ (q.1, q.2, 1))
        - ∫ q in square, g₃ (q.1, q.2, 0) := by
    rw [← cyc_preserves, ← cyc_preserves]
    refine (setIntegral_congr_fun cube_compact.measurableSet fun p hp =>
      (hchain g₃ (cyc.comp cyc) (fun _ hp => cyc_cube (cyc_cube hp)) h₃
        (1, 0, 0) p hp).symm).trans ?_
    exact along fun p hp => (h₃ _ (cyc_cube (cyc_cube hp))).comp p
      (cyc.comp cyc).contDiff.contDiffAt
  have s1 := integral_add ((hcont _ h₁ (1, 0, 0)).add (hcont _ h₂ (0, 1, 0)))
    (hcont _ h₃ (0, 0, 1))
  have s2 := integral_add (hcont _ h₁ (1, 0, 0)) (hcont _ h₂ (0, 1, 0))
  simp only [Pi.add_apply] at s1
  rw [s1, s2, along h₁, e2, e3]

/-- The divergence of a field of `ℝⁿ`: the sum of the numbers `∂F_i/∂x_i`. -/
noncomputable def divergence {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i, partialD F i i p

/-- The divergence is the trace of the derivative, the same number as in the
file `IntroDifferential.lean`. -/
theorem divergence_is_trace {n : ℕ}
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    divergence F p = LinearMap.trace ℝ _ (fderiv ℝ F p).toLinearMap ∧
    divergence F p = IntroDifferential.divergence F p := by
  have h : divergence F p =
      LinearMap.trace ℝ _ (fderiv ℝ F p).toLinearMap := by
    rw [LinearMap.trace_eq_matrix_trace ℝ
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
    simp [partialD]
  exact ⟨h, h⟩

/-- **Green's formula for what flows out.** Under the hypotheses of `green`
the integral of the divergence `∂P/∂x + ∂Q/∂y` over `K` is the integral of
`P dy - Q dx` along the outer sides: the field `(P, Q)`, turned by a right
angle, puts its component along the outer normal in the place of the
component along the tangent. -/
theorem green_outflow {ι : Type*} [Fintype ι] [DecidableEq ι] {F : E2 → E2}
    {U : Set E2} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {K : Set E2}
    {r : ι → ℝ × ℝ → E2} (hK : IsCutInto K r)
    (hm : ∀ i, MapsTo (r i) square U) (g : Gluing r) :
    ∫ q in K, divergence F q = ∑ e ∈ g.innerᶜ,
      lineSecond (fun p => !₂[-F p 1, F p 0]) (edge r e) 0 1 := by
  have hc := fun i => (contDiffOn_euclidean.1 hF) i
  have hG : ContDiffOn ℝ 1 (fun p => (!₂[-F p 1, F p 0] : E2)) U := by
    rw [contDiffOn_euclidean]
    intro i
    fin_cases i
    · exact (hc 1).neg
    · exact hc 0
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hdiv : ∀ q ∈ U, divergence F q =
      curl2 (fun p => (!₂[-F p 1, F p 0] : E2)) q := by
    intro q hq
    have hFd := (hF.contDiffAt (hU.mem_nhds hq)).differentiableAt hone
    have hGd := (hG.contDiffAt (hU.mem_nhds hq)).differentiableAt hone
    have h1 : partialD (fun p => (!₂[-F p 1, F p 0] : E2)) 1 0 q =
        partialD F 0 0 q := partialD_of hGd (partialD_line hFd 0 0)
    have h2 : partialD (fun p => (!₂[-F p 1, F p 0] : E2)) 0 1 q =
        -partialD F 1 1 q := partialD_of hGd (partialD_line hFd 1 1).fun_neg
    rw [curl2, h1, h2, divergence, Fin.sum_univ_two]
    ring
  rw [← green hU hG hK hm g, setIntegral_congr_set hK.fill,
    setIntegral_congr_set hK.fill]
  have hmeas : ∀ i, MeasurableSet (r i '' interior square) := fun i =>
    isOpen_interior.measurableSet.image_of_continuousOn_injOn
      (fun p hp => (hK.smooth i p
        (interior_subset hp)).continuousAt.continuousWithinAt)
      (hK.one_to_one i)
  refine setIntegral_congr_fun (MeasurableSet.iUnion hmeas) fun q hq => ?_
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hq
  exact hdiv _ (hm i (interior_subset hp))

/-- **What the divergence measures.** For three vectors `a`, `b`, `c` the sum
`⟨DF a, b × c⟩ + ⟨DF b, c × a⟩ + ⟨DF c, a × b⟩` is the divergence times the
mixed product `[a, b, c]`: the trace without a basis. -/
theorem divergence_meaning (F : E3 → E3) (p a b c : E3) :
    ⟪fderiv ℝ F p a, cross b c⟫ + ⟪fderiv ℝ F p b, cross c a⟫
      + ⟪fderiv ℝ F p c, cross a b⟫ =
      divergence F p * ⟪cross a b, c⟫ := by
  simp only [inner3, fderiv_coord, Fin.sum_univ_three, divergence, cross]
  simp
  ring

private noncomputable def crossL : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E3)
      (F' := E3)).toLinearMap ∘ₗ LinearMap.mk₂ ℝ cross
      (by
        intro a b c
        ext i
        fin_cases i <;> simp [cross] <;> ring)
      (by
        intro k a b
        ext i
        fin_cases i <;> simp [cross] <;> ring)
      (by
        intro a b c
        ext i
        fin_cases i <;> simp [cross] <;> ring)
      (by
        intro k a b
        ext i
        fin_cases i <;> simp [cross] <;> ring))

private theorem crossL_apply (a b : E3) : crossL a b = cross a b := rfl

private theorem cross_smooth {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : WithTop ℕ∞} {a b : E → E3} {p : E}
    (ha : ContDiffAt ℝ n a p) (hb : ContDiffAt ℝ n b p) :
    ContDiffAt ℝ n (fun q => cross (a q) (b q)) p :=
  (crossL.contDiff.contDiffAt.comp p ha).clm_apply hb

private theorem cross_deriv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : E → E3} {p : E} (ha : DifferentiableAt ℝ a p)
    (hb : DifferentiableAt ℝ b p) (w : E) :
    fderiv ℝ (fun q => cross (a q) (b q)) p w =
      cross (a p) (fderiv ℝ b p w) + cross (fderiv ℝ a p w) (b p) := by
  have h := crossL.hasFDerivAt_of_bilinear ha.hasFDerivAt hb.hasFDerivAt
  rw [show (fun q => cross (a q) (b q)) = fun q => crossL (a q) (b q)
    from rfl, h.fderiv]
  simp [crossL_apply]

private theorem cross_swap (a b : E3) : cross a b = -cross b a := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The six faces of the cube, each with the parameters in the order for
which `r_u × r_v` points out of the cube. -/
def face : Fin 6 → ℝ × ℝ → ℝ × ℝ × ℝ
  | 0, q => (1, q.1, q.2)
  | 1, q => (0, q.2, q.1)
  | 2, q => (q.2, 1, q.1)
  | 3, q => (q.1, 0, q.2)
  | 4, q => (q.1, q.2, 1)
  | 5, q => (q.2, q.1, 0)

/-- The volume factor `[φ_x, φ_y, φ_z]` of a block `φ`. -/
noncomputable def volumeFactor (φ : ℝ × ℝ × ℝ → E3) (p : ℝ × ℝ × ℝ) : ℝ :=
  ⟪cross (fderiv ℝ φ p (1, 0, 0)) (fderiv ℝ φ p (0, 1, 0)),
    fderiv ℝ φ p (0, 0, 1)⟫

private theorem swap_square (g : ℝ × ℝ → ℝ) :
    ∫ q in square, g (q.2, q.1) = ∫ q in square, g q :=
  setIntegral_prod_swap (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) g

/-- The velocities along a face are images of the unit vectors. -/
private theorem face_velocities {φ : ℝ × ℝ × ℝ → E3}
    {L : ℝ × ℝ → ℝ × ℝ × ℝ} {L' : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {q : ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ (L q)) (hL : HasFDerivAt L L' q) :
    ru (fun q => φ (L q)) q = fderiv ℝ φ (L q) (L' (1, 0)) ∧
    rv (fun q => φ (L q)) q = fderiv ℝ φ (L q) (L' (0, 1)) := by
  have h := (hφ.hasFDerivAt.comp q hL).fderiv
  constructor
  · rw [ru, show (fun q => φ (L q)) = φ ∘ L from rfl, h]
    rfl
  · rw [rv, show (fun q => φ (L q)) = φ ∘ L from rfl, h]
    rfl

/-- **The formula behind Gauss.** Let `φ` be a block of class `C²` over the
closed cube and `F` a field of class `C¹` near its image. The integral of the
divergence times the volume factor over the cube is the flux of `F` out
through the six faces. The proof is Newton's and Leibniz's formula along each
of the three axes. -/
theorem block_and_faces {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {φ : ℝ × ℝ × ℝ → E3}
    (hφ : ∀ p ∈ cube, ContDiffAt ℝ 2 φ p) (hm : MapsTo φ cube U) :
    ∫ p in cube, divergence F (φ p) * volumeFactor φ p =
      ∑ k, flux F (fun q => φ (face k q)) square := by
  set d₁ : ℝ × ℝ × ℝ → E3 := fun p => fderiv ℝ φ p (1, 0, 0) with hd₁
  set d₂ : ℝ × ℝ × ℝ → E3 := fun p => fderiv ℝ φ p (0, 1, 0) with hd₂
  set d₃ : ℝ × ℝ × ℝ → E3 := fun p => fderiv ℝ φ p (0, 0, 1) with hd₃
  have hone : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  have hF' : ∀ p ∈ cube, ContDiffAt ℝ 1 (fun q => F (φ q)) p := fun p hp =>
    (hF.contDiffAt (hU.mem_nhds (hm hp))).comp p
      ((hφ p hp).of_le one_le_two)
  have hs : ∀ w, ∀ p ∈ cube, ContDiffAt ℝ 1 (fun q => fderiv ℝ φ q w) p :=
    fun w p hp => ((hφ p hp).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const
  have hs₁ := hs (1, 0, 0)
  have hs₂ := hs (0, 1, 0)
  have hs₃ := hs (0, 0, 1)
  have hg : ∀ a b : ℝ × ℝ × ℝ → E3, (∀ p ∈ cube, ContDiffAt ℝ 1 a p) →
      (∀ p ∈ cube, ContDiffAt ℝ 1 b p) →
      ∀ p ∈ cube, ContDiffAt ℝ 1 (fun q => ⟪F (φ q), cross (a q) (b q)⟫) p :=
    fun a b ha hb p hp => (hF' p hp).inner ℝ
      (cross_smooth (ha p hp) (hb p hp))
  have hdF : ∀ p ∈ cube, ∀ w, fderiv ℝ (fun q => F (φ q)) p w =
      fderiv ℝ F (φ p) (fderiv ℝ φ p w) := by
    intro p hp w
    have := ((hF.contDiffAt (hU.mem_nhds (hm hp))).differentiableAt
      hone).hasFDerivAt.comp p
      ((hφ p hp).differentiableAt (by norm_num)).hasFDerivAt
    rw [show (fun q => F (φ q)) = F ∘ φ from rfl, this.fderiv]
    rfl
  have hdg : ∀ a b : ℝ × ℝ × ℝ → E3, (∀ p ∈ cube, ContDiffAt ℝ 1 a p) →
      (∀ p ∈ cube, ContDiffAt ℝ 1 b p) → ∀ p ∈ cube, ∀ w,
      fderiv ℝ (fun q => ⟪F (φ q), cross (a q) (b q)⟫) p w =
        ⟪F (φ p), cross (a p) (fderiv ℝ b p w)
          + cross (fderiv ℝ a p w) (b p)⟫
        + ⟪fderiv ℝ F (φ p) (fderiv ℝ φ p w), cross (a p) (b p)⟫ := by
    intro a b ha hb p hp w
    rw [fderiv_inner_apply ℝ ((hF' p hp).differentiableAt hone)
      ((cross_smooth (ha p hp) (hb p hp)).differentiableAt hone),
      cross_deriv ((ha p hp).differentiableAt hone)
      ((hb p hp).differentiableAt hone), hdF p hp]
  have key := gauss_cube (hg d₂ d₃ hs₂ hs₃) (hg d₃ d₁ hs₃ hs₁)
    (hg d₁ d₂ hs₁ hs₂)
  have hL : ∫ p in cube, divergence F (φ p) * volumeFactor φ p =
      ∫ p in cube,
        (fderiv ℝ (fun q => ⟪F (φ q), cross (d₂ q) (d₃ q)⟫) p (1, 0, 0)
        + fderiv ℝ (fun q => ⟪F (φ q), cross (d₃ q) (d₁ q)⟫) p (0, 1, 0)
        + fderiv ℝ (fun q => ⟪F (φ q), cross (d₁ q) (d₂ q)⟫) p
          (0, 0, 1)) := by
    refine setIntegral_congr_fun cube_compact.measurableSet fun p hp => ?_
    rw [hdg d₂ d₃ hs₂ hs₃ p hp, hdg d₃ d₁ hs₃ hs₁ p hp,
      hdg d₁ d₂ hs₁ hs₂ p hp, volumeFactor, ← divergence_meaning]
    have m12 : fderiv ℝ d₂ p (1, 0, 0) = fderiv ℝ d₁ p (0, 1, 0) :=
      mixed (hφ p hp) (0, 1, 0) (1, 0, 0)
    have m13 : fderiv ℝ d₃ p (1, 0, 0) = fderiv ℝ d₁ p (0, 0, 1) :=
      mixed (hφ p hp) (0, 0, 1) (1, 0, 0)
    have m23 : fderiv ℝ d₃ p (0, 1, 0) = fderiv ℝ d₂ p (0, 0, 1) :=
      mixed (hφ p hp) (0, 0, 1) (0, 1, 0)
    rw [m12, m13, m23, cross_swap (fderiv ℝ d₁ p (0, 1, 0)) (d₃ p),
      cross_swap (fderiv ℝ d₁ p (0, 0, 1)) (d₂ p),
      cross_swap (fderiv ℝ d₂ p (0, 0, 1)) (d₁ p)]
    simp only [inner_add_right, inner_neg_right, hd₁, hd₂, hd₃]
    ring
  have hφd : ∀ p ∈ cube, DifferentiableAt ℝ φ p := fun p hp =>
    (hφ p hp).differentiableAt (by norm_num)
  have hsm : MeasurableSet square := square_compact.measurableSet
  have hin : ∀ k, ∀ q ∈ square, face k q ∈ cube := by
    rintro k ⟨s, t⟩ ⟨hs, ht⟩
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    fin_cases k
    · exact ⟨h1, hs, ht⟩
    · exact ⟨h0, ht, hs⟩
    · exact ⟨ht, h1, hs⟩
    · exact ⟨hs, h0, ht⟩
    · exact ⟨hs, ht, h1⟩
    · exact ⟨ht, hs, h0⟩
  have f0 : flux F (fun q => φ (face 0 q)) square =
      ∫ q in square, ⟪F (φ (1, q)), cross (d₂ (1, q)) (d₃ (1, q))⟫ := by
    refine setIntegral_congr_fun hsm fun q hq => ?_
    have h := face_velocities (hφd _ (hin 0 q hq))
      ((hasFDerivAt_const (1 : ℝ) q).prodMk (hasFDerivAt_id q))
    simp only [h.1, h.2]
    simp [face, hd₂, hd₃]
  have f1 : flux F (fun q => φ (face 1 q)) square =
      -∫ q in square, ⟪F (φ (0, q)), cross (d₂ (0, q)) (d₃ (0, q))⟫ := by
    rw [← swap_square, ← integral_neg]
    refine setIntegral_congr_fun hsm fun q hq => ?_
    have h := face_velocities (hφd _ (hin 1 q hq))
      ((hasFDerivAt_const (0 : ℝ) q).prodMk
        (hasFDerivAt_snd.prodMk hasFDerivAt_fst))
    simp only [h.1, h.2]
    rw [cross_swap]
    simp [face, hd₂, hd₃]
  have f2 : flux F (fun q => φ (face 2 q)) square =
      ∫ q in square, ⟪F (φ (q.2, 1, q.1)),
        cross (d₃ (q.2, 1, q.1)) (d₁ (q.2, 1, q.1))⟫ := by
    refine setIntegral_congr_fun hsm fun q hq => ?_
    have h := face_velocities (hφd _ (hin 2 q hq))
      (hasFDerivAt_snd.prodMk
        ((hasFDerivAt_const (1 : ℝ) q).prodMk hasFDerivAt_fst))
    simp only [h.1, h.2]
    simp [face, hd₁, hd₃]
  have f3 : flux F (fun q => φ (face 3 q)) square =
      -∫ q in square, ⟪F (φ (q.2, 0, q.1)),
        cross (d₃ (q.2, 0, q.1)) (d₁ (q.2, 0, q.1))⟫ := by
    rw [← swap_square, ← integral_neg]
    refine setIntegral_congr_fun hsm fun q hq => ?_
    have h := face_velocities (hφd _ (hin 3 q hq))
      (hasFDerivAt_fst.prodMk
        ((hasFDerivAt_const (0 : ℝ) q).prodMk hasFDerivAt_snd))
    simp only [h.1, h.2]
    rw [cross_swap]
    simp [face, hd₁, hd₃]
  have f4 : flux F (fun q => φ (face 4 q)) square =
      ∫ q in square, ⟪F (φ (q.1, q.2, 1)),
        cross (d₁ (q.1, q.2, 1)) (d₂ (q.1, q.2, 1))⟫ := by
    refine setIntegral_congr_fun hsm fun q hq => ?_
    have h := face_velocities (hφd _ (hin 4 q hq))
      (hasFDerivAt_fst.prodMk
        (hasFDerivAt_snd.prodMk (hasFDerivAt_const (1 : ℝ) q)))
    simp only [h.1, h.2]
    simp [face, hd₁, hd₂]
  have f5 : flux F (fun q => φ (face 5 q)) square =
      -∫ q in square, ⟪F (φ (q.1, q.2, 0)),
        cross (d₁ (q.1, q.2, 0)) (d₂ (q.1, q.2, 0))⟫ := by
    rw [← swap_square, ← integral_neg]
    refine setIntegral_congr_fun hsm fun q hq => ?_
    have h := face_velocities (hφd _ (hin 5 q hq))
      (hasFDerivAt_snd.prodMk
        (hasFDerivAt_fst.prodMk (hasFDerivAt_const (0 : ℝ) q)))
    simp only [h.1, h.2]
    rw [cross_swap]
    simp [face, hd₁, hd₂]
  rw [hL, key, Fin.sum_univ_six, f0, f1, f2, f3, f4, f5]
  ring

/-! ## Gauss and Ostrogradsky: bodies cut into blocks -/

/-- The triple of the coordinates of a point of space. -/
private noncomputable def triple : E3 →L[ℝ] ℝ × ℝ × ℝ :=
  (EuclideanSpace.proj 0).prod
    ((EuclideanSpace.proj 1).prod (EuclideanSpace.proj 2))

private theorem triple_apply (q : E3) : triple q = (q 0, q 1, q 2) := rfl

private theorem triple_preserves :
    MeasurePreserving triple volume volume := by
  have h1 := PiLp.volume_preserving_ofLp (Fin 3)
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 : MeasurePreserving (Prod.map (id : ℝ → ℝ)
      (MeasurableEquiv.finTwoArrow (α := ℝ))) (volume.prod volume)
      (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)
  exact h3.comp (h2.comp h1)

private theorem triple_embedding : MeasurableEmbedding triple := by
  have h3 : MeasurableEmbedding (Prod.map (id : ℝ → ℝ)
      (MeasurableEquiv.finTwoArrow (α := ℝ))) :=
    MeasurableEmbedding.id.prodMap
      (MeasurableEquiv.finTwoArrow (α := ℝ)).measurableEmbedding
  exact (h3.comp (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin 3 => ℝ) 0).measurableEmbedding).comp
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding

private theorem triple_onto (p : ℝ × ℝ × ℝ) :
    triple !₂[p.1, p.2.1, p.2.2] = p := rfl

/-- Change of variables from the parameters `(x, y, z)` of a block. -/
private theorem change_space {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S)
    {φ : ℝ × ℝ × ℝ → E3} (hd : ∀ p ∈ S, DifferentiableAt ℝ φ p)
    (hi : InjOn φ S) (g : E3 → ℝ) :
    ∫ q in φ '' S, g q = ∫ p in S, |volumeFactor φ p| * g (φ p) := by
  have h1 : φ '' S = (fun q => φ (triple q)) '' (triple ⁻¹' S) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨!₂[p.1, p.2.1, p.2.2], hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨triple p, hp, rfl⟩
  have hdet : ∀ L : ℝ × ℝ × ℝ →L[ℝ] E3, (L.comp triple).det =
      ⟪cross (L (1, 0, 0)) (L (0, 1, 0)), L (0, 0, 1)⟫ := by
    intro L
    have e0 : triple (EuclideanSpace.single 0 1) = (1, 0, 0) := by
      simp [triple_apply]
    have e1 : triple (EuclideanSpace.single 1 1) = (0, 1, 0) := by
      simp [triple_apply]
    have e2 : triple (EuclideanSpace.single 2 1) = (0, 0, 1) := by
      simp [triple_apply]
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three,
      inner3]
    simp [LinearMap.toMatrix_apply, e0, e1, e2, cross]
    ring
  rw [h1, integral_image_eq_integral_abs_det_fderiv_smul volume
    (triple.continuous.measurable hS) (f := fun q => φ (triple q))
    (f' := fun q => (fderiv ℝ φ (triple q)).comp triple)
    (fun q hq => ((hd _ hq).hasFDerivAt.comp q
      triple.hasFDerivAt).hasFDerivWithinAt)
    (fun q hq q' hq' h => triple_embedding.injective (hi hq hq' h))]
  simp only [hdet, smul_eq_mul]
  exact triple_preserves.setIntegral_preimage_emb triple_embedding
    (fun p => |volumeFactor φ p| * g (φ p)) S

/-- The sheet that the block `φ i` makes of the face `k` of the cube. -/
def sheet {ι X : Type*} (φ : ι → ℝ × ℝ × ℝ → X) (e : ι × Fin 6)
    (q : ℝ × ℝ) : X :=
  φ e.1 (face e.2 q)

/-- **A gluing of blocks** along their faces. The inner faces are paired. The
mate of an inner face is the same sheet turned over: the change `turn e` of
the parameters maps the open square one-to-one onto itself and has a negative
Jacobian. -/
structure FaceGluing {ι X : Type*} (φ : ι → ℝ × ℝ × ℝ → X) where
  inner : Finset (ι × Fin 6)
  mate : ι × Fin 6 → ι × Fin 6
  turn : ι × Fin 6 → ℝ × ℝ → ℝ × ℝ
  mate_inner : ∀ e ∈ inner, mate e ∈ inner
  mate_mate : ∀ e ∈ inner, mate (mate e) = e
  smooth : ∀ e ∈ inner, DifferentiableOn ℝ (turn e) (interior square)
  one_to_one : ∀ e ∈ inner, InjOn (turn e) (interior square)
  onto : ∀ e ∈ inner, turn e '' interior square = interior square
  negative : ∀ e ∈ inner, ∀ p ∈ interior square, jacobian (turn e) p < 0
  same : ∀ e ∈ inner, ∀ p ∈ interior square,
    sheet φ (mate e) p = sheet φ e (turn e p)

private theorem open_square_ae :
    (square : Set (ℝ × ℝ)) =ᵐ[volume] interior square := by
  have hc : Convex ℝ square := (convex_Icc 0 1).prod (convex_Icc 0 1)
  exact (interior_ae_eq_of_null_frontier
    (hc.addHaar_frontier volume)).symm

private theorem flux_open (F : E3 → E3) (r : ℝ × ℝ → E3) :
    flux F r square = flux F r (interior square) :=
  setIntegral_congr_set open_square_ae

private theorem flux_congr {F : E3 → E3} {r s : ℝ × ℝ → E3}
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) (h : ∀ p ∈ W, r p = s p) :
    flux F r W = flux F s W := by
  refine setIntegral_congr_fun hW.measurableSet fun p hp => ?_
  have he : r =ᶠ[𝓝 p] s := by
    filter_upwards [hW.mem_nhds hp] with q hq using h q hq
  simp only [ru, rv, he.fderiv_eq, h p hp]

private theorem face_in_cube (k : Fin 6) {q : ℝ × ℝ} (hq : q ∈ square) :
    face k q ∈ cube := by
  obtain ⟨s, t⟩ := q
  obtain ⟨hs, ht⟩ := hq
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  fin_cases k
  · exact ⟨h1, hs, ht⟩
  · exact ⟨h0, ht, hs⟩
  · exact ⟨ht, h1, hs⟩
  · exact ⟨hs, h0, ht⟩
  · exact ⟨hs, ht, h1⟩
  · exact ⟨ht, hs, h0⟩

private theorem face_smooth (k : Fin 6) : ContDiff ℝ 2 (face k) := by
  fin_cases k
  · exact contDiff_const.prodMk (contDiff_fst.prodMk contDiff_snd)
  · exact contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst)
  · exact contDiff_snd.prodMk (contDiff_const.prodMk contDiff_fst)
  · exact contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
  · exact contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  · exact contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)

/-- **The inner faces cancel.** The flux passes every inner face twice, with
opposite normals; what is left is the flux through the outer faces. -/
theorem inner_faces_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : ι → ℝ × ℝ × ℝ → E3}
    (hφ : ∀ i, ∀ p ∈ cube, ContDiffAt ℝ 2 (φ i) p) (g : FaceGluing φ)
    (F : E3 → E3) :
    ∑ i, ∑ k, flux F (fun q => φ i (face k q)) square =
      ∑ e ∈ g.innerᶜ, flux F (sheet φ e) square := by
  have h1 : ∑ i, ∑ k, flux F (fun q => φ i (face k q)) square =
      ∑ e, flux F (sheet φ e) square := by
    rw [Fintype.sum_prod_type]
    rfl
  have h2 : ∑ e ∈ g.inner, flux F (sheet φ e) square = 0 := by
    have hneg : ∀ e ∈ g.inner, flux F (sheet φ (g.mate e)) square =
        -flux F (sheet φ e) square := by
      intro e he
      have hd : ∀ p ∈ interior square,
          DifferentiableAt ℝ (sheet φ e) (g.turn e p) := by
        intro p hp
        have hq : g.turn e p ∈ square := by
          have := mem_image_of_mem (g.turn e) hp
          rw [g.onto e he] at this
          exact interior_subset this
        exact ((hφ e.1 _ (face_in_cube e.2 hq)).differentiableAt
          (by norm_num)).comp _
          ((face_smooth e.2).differentiable (by norm_num) _)
      rw [flux_open, flux_open, flux_congr isOpen_interior (g.same e he),
        (flux_change isOpen_interior (g.smooth e he) (g.one_to_one e he)
          hd).2 (g.negative e he), g.onto e he]
    have hsum : ∑ e ∈ g.inner, flux F (sheet φ e) square =
        ∑ e ∈ g.inner, flux F (sheet φ (g.mate e)) square :=
      (Finset.sum_bij' (fun e _ => g.mate e) (fun e _ => g.mate e)
        g.mate_inner g.mate_inner g.mate_mate g.mate_mate
        fun _ _ => rfl).symm
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib] at hsum
    linarith
  rw [h1, ← Finset.sum_add_sum_compl g.inner, h2, zero_add]

/-- **A body cut into blocks.** The blocks are of class `C²` up to the faces,
one-to-one and with a positive volume factor inside, they do not overlap, and
they fill `K` up to a set of volume zero. -/
structure IsBuiltOf {ι : Type*} (K : Set E3) (φ : ι → ℝ × ℝ × ℝ → E3) :
    Prop where
  smooth : ∀ i, ∀ p ∈ cube, ContDiffAt ℝ 2 (φ i) p
  one_to_one : ∀ i, InjOn (φ i) (interior cube)
  positive : ∀ i, ∀ p ∈ interior cube, 0 < volumeFactor (φ i) p
  apart : Pairwise fun i j =>
    Disjoint (φ i '' interior cube) (φ j '' interior cube)
  fill : K =ᵐ[volume] ⋃ i, φ i '' interior cube

private theorem open_cube_ae :
    interior cube =ᵐ[volume] (cube : Set (ℝ × ℝ × ℝ)) := by
  have hc : Convex ℝ cube :=
    (convex_Icc 0 1).prod ((convex_Icc 0 1).prod (convex_Icc 0 1))
  have : (volume : Measure (ℝ × ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)

private theorem divergence_continuous {F : E3 → E3} {U : Set E3}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) :
    ContinuousOn (divergence F) U := by
  have h := hF.continuousOn_fderiv_of_isOpen hU le_rfl
  have h' : ∀ i j : Fin 3, ContinuousOn (partialD F i j) U := fun i j =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp_continuousOn
      (h.clm_apply continuousOn_const)
  exact continuousOn_finsetSum _ fun i _ => h' i i

/-- **The formula of Gauss and Ostrogradsky.** Let the body `K` be cut into
finitely many blocks whose inner faces are glued in pairs, and let the field
`F` be of class `C¹` on an open set that contains the closed blocks. Then the
integral of the divergence over `K` is the flux of `F` out through the outer
faces. -/
theorem gauss {ι : Type*} [Fintype ι] [DecidableEq ι] {F : E3 → E3}
    {U : Set E3} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U) {K : Set E3}
    {φ : ι → ℝ × ℝ × ℝ → E3} (hK : IsBuiltOf K φ)
    (hm : ∀ i, MapsTo (φ i) cube U) (g : FaceGluing φ) :
    ∫ q in K, divergence F q =
      ∑ e ∈ g.innerᶜ, flux F (sheet φ e) square := by
  have hsub : interior cube ⊆ cube := interior_subset
  have hsm : MeasurableSet (interior cube) := isOpen_interior.measurableSet
  have hcont : ∀ i, ContinuousOn (φ i) cube := fun i p hp =>
    (hK.smooth i p hp).continuousAt.continuousWithinAt
  have hd : ∀ i, ∀ p ∈ interior cube, DifferentiableAt ℝ (φ i) p :=
    fun i p hp => (hK.smooth i p (hsub hp)).differentiableAt (by norm_num)
  have hmeas : ∀ i, MeasurableSet (φ i '' interior cube) := fun i =>
    hsm.image_of_continuousOn_injOn ((hcont i).mono hsub) (hK.one_to_one i)
  have hint : ∀ i, IntegrableOn (divergence F) (φ i '' interior cube) := by
    intro i
    have h1 : ContinuousOn (divergence F) (φ i '' cube) :=
      (divergence_continuous hU hF).mono (image_subset_iff.2 (hm i))
    exact (h1.integrableOn_compact (cube_compact.image_of_continuousOn
      (hcont i))).mono_set (image_mono hsub)
  rw [setIntegral_congr_set hK.fill,
    integral_iUnion_fintype hmeas hK.apart hint,
    ← inner_faces_cancel hK.smooth g F]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [change_space hsm (hd i) (hK.one_to_one i),
    ← block_and_faces hU hF (hK.smooth i) (hm i),
    ← setIntegral_congr_set open_cube_ae]
  refine setIntegral_congr_fun hsm fun p hp => ?_
  rw [abs_of_pos (hK.positive i p hp), mul_comm]

/-! ## The ball as one block -/

/-- The ball of radius `R` as one block: the parameters are the distance from
the centre, the colatitude and the longitude, each scaled to `[0, 1]`. -/
private noncomputable def ballBlock (R : ℝ) (_ : Fin 1) (p : ℝ × ℝ × ℝ) :
    E3 :=
  !₂[R * p.1 * (sin (π * p.2.1) * cos (2 * π * p.2.2)),
    R * p.1 * (sin (π * p.2.1) * sin (2 * π * p.2.2)),
    R * p.1 * cos (π * p.2.1)]

private theorem ballBlock_smooth (R : ℝ) (i : Fin 1) {n : WithTop ℕ∞} :
    ContDiff ℝ n (ballBlock R i) :=
  smooth3 (by fun_prop) (by fun_prop) (by fun_prop)

private theorem block_velocities {φ : ℝ × ℝ × ℝ → E3} {p : ℝ × ℝ × ℝ}
    (h : DifferentiableAt ℝ φ p) :
    HasDerivAt (fun s => φ (s, p.2.1, p.2.2)) (fderiv ℝ φ p (1, 0, 0)) p.1 ∧
    HasDerivAt (fun s => φ (p.1, s, p.2.2)) (fderiv ℝ φ p (0, 1, 0)) p.2.1 ∧
    HasDerivAt (fun s => φ (p.1, p.2.1, s)) (fderiv ℝ φ p (0, 0, 1))
      p.2.2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact h.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk
      ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2)))
  · exact h.hasFDerivAt.comp_hasDerivAt p.2.1
      ((hasDerivAt_const p.2.1 p.1).prodMk
        ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))
  · exact h.hasFDerivAt.comp_hasDerivAt p.2.2
      ((hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))

private theorem times (c t : ℝ) : HasDerivAt (fun s : ℝ => c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

private theorem ballBlock_factor (R : ℝ) (i : Fin 1) (p : ℝ × ℝ × ℝ) :
    volumeFactor (ballBlock R i) p =
      2 * π ^ 2 * R ^ 3 * p.1 ^ 2 * sin (π * p.2.1) := by
  obtain ⟨s, u, v⟩ := p
  have hd := (ballBlock_smooth R i (n := 1)).differentiable
    (by norm_num) (s, u, v)
  obtain ⟨h1, h2, h3⟩ := block_velocities hd
  have g1 := h1.unique (deriv3
    ((times R s).mul_const (sin (π * u) * cos (2 * π * v)))
    ((times R s).mul_const (sin (π * u) * sin (2 * π * v)))
    ((times R s).mul_const (cos (π * u))))
  have g2 := h2.unique (deriv3
    (((times π u).sin.mul_const (cos (2 * π * v))).const_mul (R * s))
    (((times π u).sin.mul_const (sin (2 * π * v))).const_mul (R * s))
    ((times π u).cos.const_mul (R * s)))
  have g3 := h3.unique (deriv3
    (((times (2 * π) v).cos.const_mul (sin (π * u))).const_mul (R * s))
    (((times (2 * π) v).sin.const_mul (sin (π * u))).const_mul (R * s))
    (hasDerivAt_const v (R * s * cos (π * u))))
  have e1 := sin_sq_add_cos_sq (π * u)
  have e2 := sin_sq_add_cos_sq (2 * π * v)
  rw [volumeFactor, g1, g2, g3, inner3]
  simp only [cross, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (2 * π ^ 2 * R ^ 3 * s ^ 2 * sin (π * u)) *
    (sin (2 * π * v) ^ 2 + cos (2 * π * v) ^ 2) * e1
    + (2 * π ^ 2 * R ^ 3 * s ^ 2 * sin (π * u)) * e2

private theorem interior_cube : interior cube =
    Ioo (0 : ℝ) 1 ×ˢ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rw [cube, interior_prod_eq, interior_square, interior_Icc]

private theorem null_plane : volume {q : E3 | q 1 = 0} = 0 := by
  have h := Measure.addHaar_submodule (volume : Measure E3)
    (LinearMap.ker (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).toLinearMap) (by
      intro h
      have h1 : (EuclideanSpace.single 1 1 : E3) ∈
          LinearMap.ker (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ).toLinearMap := by
        rw [h]
        trivial
      simp at h1)
  exact h

private theorem ballBlock_norm {R : ℝ} (hR : 0 < R) (i : Fin 1)
    {p : ℝ × ℝ × ℝ} (hp : 0 ≤ p.1) : ‖ballBlock R i p‖ = R * p.1 := by
  have e1 := sin_sq_add_cos_sq (π * p.2.1)
  have e2 := sin_sq_add_cos_sq (2 * π * p.2.2)
  rw [ballBlock, norm3, show (R * p.1 * (sin (π * p.2.1) *
    cos (2 * π * p.2.2))) ^ 2 + (R * p.1 * (sin (π * p.2.1) *
    sin (2 * π * p.2.2))) ^ 2 + (R * p.1 * cos (π * p.2.1)) ^ 2 =
    (R * p.1) ^ 2 by
      linear_combination (R * p.1) ^ 2 * e1
        + (R * p.1) ^ 2 * sin (π * p.2.1) ^ 2 * e2]
  exact sqrt_sq (by positivity)

private theorem ball_built {R : ℝ} (hR : 0 < R) :
    IsBuiltOf (Metric.closedBall 0 R) (ballBlock R) where
  smooth i p _ := (ballBlock_smooth R i).contDiffAt
  one_to_one i := by
    rw [interior_cube]
    rintro ⟨s, u, v⟩ ⟨hs, hu, hv⟩ ⟨s', u', v'⟩ ⟨hs', hu', hv'⟩ h
    have hπ := pi_pos
    simp only at hs hu hv hs' hu' hv'
    have hn := congrArg norm h
    rw [ballBlock_norm hR i hs.1.le, ballBlock_norm hR i hs'.1.le] at hn
    have hss : s = s' := mul_left_cancel₀ hR.ne' hn
    subst hss
    have hRs : R * s ≠ 0 := (mul_pos hR hs.1).ne'
    have h0 := congrArg (fun q : E3 => q 0) h
    have h1 := congrArg (fun q : E3 => q 1) h
    have h2 := congrArg (fun q : E3 => q 2) h
    simp only [ballBlock, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
    have hc := mul_left_cancel₀ hRs h2
    have huu : π * u = π * u' := injOn_cos
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      ⟨by nlinarith [hu'.1], by nlinarith [hu'.2]⟩ hc
    have hu2 : u = u' := mul_left_cancel₀ hπ.ne' huu
    subst hu2
    have hsin : 0 < sin (π * u) := sin_pos_of_pos_of_lt_pi
      (by nlinarith [hu.1]) (by nlinarith [hu.2])
    obtain ⟨-, h3⟩ := same_angle hsin hsin hv hv'
      (mul_left_cancel₀ hRs h0) (mul_left_cancel₀ hRs h1)
    rw [h3]
  positive i p hp := by
    rw [interior_cube] at hp
    have hs : 0 < p.1 := hp.1.1
    have hπ := pi_pos
    have hsin : 0 < sin (π * p.2.1) := sin_pos_of_pos_of_lt_pi
      (by nlinarith [hp.2.1.1]) (by nlinarith [hp.2.1.2])
    rw [ballBlock_factor]
    positivity
  apart i j hij := absurd (Subsingleton.elim i j) hij
  fill := by
    have hU : ⋃ i, ballBlock R i '' interior cube =
        ballBlock R 0 '' interior cube := by
      ext q
      simp only [mem_iUnion, Fin.exists_fin_one]
    rw [hU, ae_eq_set]
    constructor
    · -- what is missing lies on the plane `y = 0` or on the sphere
      have hsub : Metric.closedBall 0 R \ ballBlock R 0 '' interior cube ⊆
          {q : E3 | q 1 = 0} ∪ Metric.sphere 0 R := by
        rintro q ⟨hq, hnot⟩
        by_cases hy : q 1 = 0
        · exact Or.inl hy
        right
        rw [mem_closedBall_zero_iff] at hq
        rw [mem_sphere_zero_iff_norm]
        refine hq.eq_of_not_lt fun hlt => hnot ?_
        have hπ := pi_pos
        obtain ⟨σ, v, hσ, hv, h0, h1, h2⟩ := polar_of (x := q 0) hy
        have hN : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner3]
          ring
        have hq0 : q ≠ 0 := by
          rintro rfl
          exact hy rfl
        have hNp : 0 < ‖q‖ := norm_pos_iff.2 hq0
        have hNs : ‖q‖ ^ 2 = σ ^ 2 + q 2 ^ 2 := by rw [hN, h2]
        set c := q 2 / ‖q‖ with hc
        have hcq : ‖q‖ * c = q 2 := by
          rw [hc]
          field_simp
        have hc1 : c ^ 2 < 1 := by
          have h3 : ‖q‖ ^ 2 * c ^ 2 = q 2 ^ 2 := by rw [← hcq]; ring
          by_contra h4
          push Not at h4
          nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg ‖q‖),
            pow_pos hσ 2]
        have hc2 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one c).1 hc1)
        have hcos : cos (arccos c) = c := cos_arccos hc2.1.le hc2.2.le
        have hsin : ‖q‖ * sin (arccos c) = σ := by
          have h3 : 0 ≤ sin (arccos c) := sin_nonneg_of_nonneg_of_le_pi
            (arccos_nonneg c) (arccos_le_pi c)
          have h4 : (‖q‖ * sin (arccos c)) ^ 2 = σ ^ 2 := by
            have h5 := sin_sq_add_cos_sq (arccos c)
            rw [hcos] at h5
            have h6 : ‖q‖ ^ 2 * c ^ 2 = q 2 ^ 2 := by rw [← hcq]; ring
            linear_combination ‖q‖ ^ 2 * h5 + hNs - h6
          exact (pow_left_inj₀ (by positivity) hσ.le two_ne_zero).1 h4
        refine ⟨(‖q‖ / R, arccos c / π, v), ?_, ?_⟩
        · rw [interior_cube]
          refine ⟨⟨by positivity, (div_lt_one hR).2 hlt⟩,
            ⟨div_pos (arccos_pos.2 hc2.2) hπ, ?_⟩, hv⟩
          rw [div_lt_one hπ]
          refine lt_of_le_of_ne (arccos_le_pi c) fun h => ?_
          rw [arccos_eq_pi] at h
          linarith [hc2.1]
        · have e1 : R * (‖q‖ / R) = ‖q‖ := by field_simp
          have e2 : π * (arccos c / π) = arccos c := by field_simp
          ext i
          fin_cases i
          · change R * (‖q‖ / R) * (sin (π * (arccos c / π)) *
              cos (2 * π * v)) = q 0
            rw [e1, e2, h0, ← hsin]
            ring
          · change R * (‖q‖ / R) * (sin (π * (arccos c / π)) *
              sin (2 * π * v)) = q 1
            rw [e1, e2, h1, ← hsin]
            ring
          · change R * (‖q‖ / R) * cos (π * (arccos c / π)) = q 2
            rw [e1, e2, hcos, hcq]
      exact measure_mono_null hsub (measure_union_null null_plane
        (Measure.addHaar_sphere volume 0 R))
    · have hsub : ballBlock R 0 '' interior cube ⊆
          Metric.closedBall 0 R := by
        rintro _ ⟨p, hp, rfl⟩
        rw [interior_cube] at hp
        have hs : 0 < p.1 := hp.1.1
        have hs1 : p.1 < 1 := hp.1.2
        rw [mem_closedBall_zero_iff, ballBlock_norm hR 0 hs.le]
        nlinarith
      rw [sdiff_eq_empty.2 hsub]
      exact measure_empty

private theorem swap_jacobian (p : ℝ × ℝ) :
    jacobian (fun q : ℝ × ℝ => (q.2, q.1)) p = -1 := by
  have h : HasFDerivAt (fun q : ℝ × ℝ => (q.2, q.1))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℝ ℝ)) p :=
    hasFDerivAt_snd.prodMk hasFDerivAt_fst
  simp only [jacobian, ru, rv, h.fderiv]
  simp

private theorem swap_onto :
    (fun q : ℝ × ℝ => (q.2, q.1)) '' interior square = interior square := by
  rw [interior_square]
  ext ⟨s, t⟩
  constructor
  · rintro ⟨⟨s', t'⟩, ⟨hs, ht⟩, h⟩
    cases h
    exact ⟨ht, hs⟩
  · rintro ⟨hs, ht⟩
    exact ⟨(t, s), ⟨ht, hs⟩, rfl⟩

/-- The two faces `v = 0` and `v = 1` of the block are the same half disc,
with opposite normals. -/
private noncomputable def ball_glue (R : ℝ) : FaceGluing (ballBlock R) where
  inner := {(0, 4), (0, 5)}
  mate e := if e.2 = 4 then (0, 5) else (0, 4)
  turn _ q := (q.2, q.1)
  mate_inner := by decide
  mate_mate := by decide
  smooth _ _ := (differentiable_snd.prodMk
    differentiable_fst).differentiableOn
  one_to_one _ _ := by
    rintro ⟨s, t⟩ _ ⟨s', t'⟩ _ h
    cases h
    rfl
  onto _ _ := swap_onto
  negative _ _ p _ := by
    rw [swap_jacobian]
    norm_num
  same := by
    intro e he p _
    fin_cases he
    · simp [sheet, face, ballBlock]
    · simp [sheet, face, ballBlock]

private theorem cross_zero (w : E3) : cross 0 w = 0 ∧ cross w 0 = 0 := by
  constructor <;> ext i <;> fin_cases i <;> simp [cross]

private theorem scaled_flux (F : E3 → E3) {r : ℝ × ℝ → E3}
    (hr : Differentiable ℝ r) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    flux F (fun q => r (a * q.1, b * q.2)) square =
      flux F r (Ioo 0 a ×ˢ Ioo 0 b) := by
  have hd : ∀ p : ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ => (a * q.1, b * q.2))
      ((a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (b • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := fun p =>
    (hasFDerivAt_fst.const_mul a).prodMk (hasFDerivAt_snd.const_mul b)
  have himage : (fun q : ℝ × ℝ => (a * q.1, b * q.2)) '' interior square =
      Ioo 0 a ×ˢ Ioo 0 b := by
    rw [interior_square]
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨s, t⟩, ⟨hs, ht⟩, h⟩
      cases h
      exact ⟨⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩,
        ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩⟩
    · rintro ⟨hx, hy⟩
      refine ⟨(x / a, y / b), ⟨⟨div_pos hx.1 ha, (div_lt_one ha).2 hx.2⟩,
        ⟨div_pos hy.1 hb, (div_lt_one hb).2 hy.2⟩⟩, ?_⟩
      simp only
      rw [mul_div_cancel₀ x ha.ne', mul_div_cancel₀ y hb.ne']
  rw [flux_open, (flux_change isOpen_interior
    (fun p _ => (hd p).differentiableAt.differentiableWithinAt)
    (fun p _ q _ h => Prod.ext
      (mul_left_cancel₀ ha.ne' (congrArg Prod.fst h))
      (mul_left_cancel₀ hb.ne' (congrArg Prod.snd h)))
    (fun p _ => hr _)).1 (fun p _ => ?_), himage]
  simp only [jacobian, ru, rv, (hd p).fderiv]
  simp
  positivity

/-- **Gauss's formula for a ball** of radius `R`: the integral of the
divergence over the ball is the flux out through the sphere. -/
theorem gauss_ball {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall 0 R ⊆ U) :
    ∫ q in Metric.closedBall 0 R, divergence F q =
      flux F (sphere R) (Ioo 0 π ×ˢ Ioo 0 (2 * π)) := by
  have hm : ∀ i, MapsTo (ballBlock R i) cube U := by
    rintro i p ⟨hs, -⟩
    apply hsub
    rw [mem_closedBall_zero_iff, ballBlock_norm hR i hs.1]
    nlinarith [hs.2]
  have hc : (ball_glue R).innerᶜ = {(0, 0), (0, 1), (0, 2), (0, 3)} := by
    change ({(0, 4), (0, 5)} : Finset (Fin 1 × Fin 6))ᶜ = _
    decide
  rw [gauss hU hF (ball_built hR) hm (ball_glue R), hc,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  have f0 : sheet (ballBlock R) (0, 0) =
      fun q => sphere R (π * q.1, 2 * π * q.2) := by
    funext q
    simp [sheet, face, ballBlock, sphere]
  have f1 : flux F (sheet (ballBlock R) (0, 1)) square = 0 := by
    have h : sheet (ballBlock R) (0, 1) = fun _ => 0 := by
      funext q
      ext i
      fin_cases i <;> simp [sheet, face, ballBlock]
    simp [flux, h, ru, cross_zero]
  have f2 : flux F (sheet (ballBlock R) (0, 2)) square = 0 := by
    have h : sheet (ballBlock R) (0, 2) =
        fun q => !₂[0, 0, -(R * q.2)] := by
      funext q
      ext i
      fin_cases i <;> simp [sheet, face, ballBlock]
    have hu : ∀ p, ru (sheet (ballBlock R) (0, 2)) p = 0 := by
      intro p
      rw [h]
      have hs : ContDiff ℝ 1 fun q : ℝ × ℝ => (!₂[0, 0, -(R * q.2)] : E3) :=
        smooth3 contDiff_const contDiff_const (by fun_prop)
      refine (patch_velocities (hs.differentiable (by norm_num) p)).1.unique
        ?_
      exact hasDerivAt_const p.1 (!₂[0, 0, -(R * p.2)] : E3)
    simp [flux, hu, cross_zero]
  have f3 : flux F (sheet (ballBlock R) (0, 3)) square = 0 := by
    have h : sheet (ballBlock R) (0, 3) =
        fun q => !₂[0, 0, R * q.1] := by
      funext q
      ext i
      fin_cases i <;> simp [sheet, face, ballBlock]
    have hv : ∀ p, rv (sheet (ballBlock R) (0, 3)) p = 0 := by
      intro p
      rw [h]
      have hs : ContDiff ℝ 1 fun q : ℝ × ℝ => (!₂[0, 0, R * q.1] : E3) :=
        smooth3 contDiff_const contDiff_const (by fun_prop)
      refine (patch_velocities (hs.differentiable (by norm_num) p)).2.unique
        ?_
      exact hasDerivAt_const p.2 (!₂[0, 0, R * p.1] : E3)
    simp [flux, hv, cross_zero]
  rw [f1, f2, f3, f0, scaled_flux F
    ((sphere_smooth R (n := 1)).differentiable (by norm_num)) pi_pos
    (by positivity)]
  ring

/-! ## A point charge -/

/-- The field `r / ‖r‖³`: up to a constant factor the electric field of a
charge at the point `0`. -/
noncomputable def source (q : E3) : E3 := (‖q‖ ^ 3)⁻¹ • q

private theorem norm_along {p : E3} (hp : p ≠ 0) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => ‖p + t • EuclideanSpace.single i 1‖)
      (p i / ‖p‖) 0 := by
  have h1 : ∀ t : ℝ, ‖p + t • (EuclideanSpace.single i 1 : E3)‖ =
      √(‖p‖ ^ 2 + 2 * t * p i + t ^ 2) := by
    intro t
    rw [← sqrt_sq (norm_nonneg (p + _)), norm_add_sq_real, inner_smul_right,
      norm_smul, EuclideanSpace.inner_single_right]
    congr 1
    simp
    ring
  have hN : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have h2 : HasDerivAt (fun t : ℝ => ‖p‖ ^ 2 + 2 * t * p i + t ^ 2)
      (2 * p i) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const
      (p i)).const_add (‖p‖ ^ 2)
    simpa using h.fun_add ((hasDerivAt_id (0 : ℝ)).fun_pow 2)
  simp only [h1]
  convert h2.sqrt (by simpa using hN) using 1
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [sqrt_sq (norm_nonneg p)]
  field_simp

private theorem source_smooth {q : E3} (hq : q ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n source q :=
  (((contDiffAt_norm ℝ hq).pow 3).inv
    (pow_ne_zero 3 (norm_ne_zero_iff.2 hq))).smul contDiffAt_id

/-- The field of a point charge has the divergence `0` at every point outside
the charge. -/
theorem source_divergence {q : E3} (hq : q ≠ 0) :
    divergence source q = 0 := by
  have hN : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq
  have h : ∀ i, partialD source i i q =
      (‖q‖ ^ 3)⁻¹ - 3 * q i ^ 2 * (‖q‖ ^ 5)⁻¹ := by
    intro i
    refine partialD_of ((source_smooth hq (n := 1)).differentiableAt
      (by norm_num)) ?_
    have h1 := ((norm_along hq i).pow 3).inv (by simpa using hN)
    have h2 : HasDerivAt (fun t : ℝ => q i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (q i)
    have h3 := h1.mul h2
    have h4 : (fun t : ℝ => source (q + t • EuclideanSpace.single i 1) i) =
        fun t : ℝ => (‖q + t • (EuclideanSpace.single i 1 : E3)‖ ^ 3)⁻¹
          * (q i + t) := by
      funext t
      simp [source]
      ring
    rw [h4]
    refine h3.congr_deriv ?_
    simp
    field_simp
    ring
  have hs : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner3]
    ring
  simp only [divergence, Fin.sum_univ_three, h]
  field_simp
  linear_combination 3 * hs

private theorem star_product (s t k : ℝ) (e a b : E3) :
    ⟪e, cross (s • e + k • a) (t • e + k • b)⟫ = k ^ 2 * ⟪e, cross a b⟫ := by
  simp only [inner3, cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem unit_sphere (p : ℝ × ℝ) : ‖sphere 1 p‖ = 1 := by
  have h1 := sin_sq_add_cos_sq p.1
  have h2 := sin_sq_add_cos_sq p.2
  rw [sphere, norm3, show (1 * (sin p.1 * cos p.2)) ^ 2
    + (1 * (sin p.1 * sin p.2)) ^ 2 + (1 * cos p.1) ^ 2 = 1 by
      linear_combination h1 + sin p.1 ^ 2 * h2, sqrt_one]

/-- **The flux of a point charge is a solid angle.** Let a surface be given
in spherical coordinates, `r = ρ (θ, φ)` with `ρ > 0`. Then the flux of
`r / ‖r‖³` through any part of it is the integral of `sin θ`, the area that
the part covers on the unit sphere. For the whole surface it is `4π`. -/
theorem solid_angle {ρ : ℝ × ℝ → ℝ} (W : Set (ℝ × ℝ)) (hW : MeasurableSet W)
    (hd : ∀ p ∈ W, DifferentiableAt ℝ ρ p) (hρ : ∀ p ∈ W, 0 < ρ p) :
    flux source (fun p => ρ p • sphere 1 p) W = ∫ p in W, sin p.1 := by
  refine setIntegral_congr_fun hW fun p hp => ?_
  have hs := ((sphere_smooth 1 (n := 1)).differentiable
    (by norm_num) p).hasFDerivAt
  have h := (hd p hp).hasFDerivAt.fun_smul hs
  have hu : ru (fun p => ρ p • sphere 1 p) p =
      ru ρ p • sphere 1 p + ρ p • ru (sphere 1) p := by
    simp only [ru, h.fderiv]
    simp [add_comm]
  have hv : rv (fun p => ρ p • sphere 1 p) p =
      rv ρ p • sphere 1 p + ρ p • rv (sphere 1) p := by
    simp only [rv, h.fderiv]
    simp [add_comm]
  have hp0 := hρ p hp
  have hn : ‖ρ p • sphere 1 p‖ = ρ p := by
    rw [norm_smul, unit_sphere, mul_one, Real.norm_of_nonneg hp0.le]
  have h1 : ⟪sphere 1 p, cross (ru (sphere 1) p) (rv (sphere 1) p)⟫ =
      sin p.1 := by
    rw [(sphere_coefficients 1 p).2.2.2, inner_smul_right,
      real_inner_self_eq_norm_sq, unit_sphere]
    ring
  simp only
  rw [hu, hv, source, hn, inner_smul_left, inner_smul_left, star_product, h1]
  simp only [conj_trivial]
  field_simp

/-- The flux of `r / ‖r‖³` through a closed surface `r = ρ (θ, φ)` around the
charge is `4π`, for every positive differentiable `ρ`. -/
theorem flux_star {ρ : ℝ × ℝ → ℝ} (hd : Differentiable ℝ ρ)
    (hρ : ∀ p, 0 < ρ p) :
    flux source (fun p => ρ p • sphere 1 p) (Ioo 0 π ×ˢ Ioo 0 (2 * π)) =
      4 * π := by
  have hπ := pi_pos
  rw [solid_angle _ (measurableSet_Ioo.prod measurableSet_Ioo)
    (fun p _ => hd p) (fun p _ => hρ p),
    over_rectangle (g := fun p => sin p.1) (by fun_prop) hπ.le
      (by positivity)]
  simp only [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, integral_sin]
  simp
  ring

private theorem flux_sphere {R : ℝ} (hR : 0 < R) :
    flux source (sphere R) (Ioo 0 π ×ˢ Ioo 0 (2 * π)) = 4 * π := by
  have h := flux_star (ρ := fun _ => R) (differentiable_const R) fun _ => hR
  have h1 : (fun p => R • sphere 1 p) = sphere R := by
    funext p
    ext i
    fin_cases i <;> simp [sphere]
  rwa [h1] at h

/-- **The flux of a point charge through any closed surface.** Let the body
`K` be cut into blocks as in Gauss's formula, and let the outer faces avoid
the charge at `0`. If the charge is inside `K`, the flux of `r / ‖r‖³` out of
`K` is `4π`; if it is outside, the flux is `0`. The proof smears the charge
over a small ball: outside this ball nothing changes. -/
theorem point_charge {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set E3}
    {φ : ι → ℝ × ℝ × ℝ → E3} (hK : IsBuiltOf K φ) (g : FaceGluing φ)
    (h0 : ∀ e ∈ g.innerᶜ, ∀ q ∈ square, sheet φ e q ≠ 0) :
    (K ∈ 𝓝 0 →
      ∑ e ∈ g.innerᶜ, flux source (sheet φ e) square = 4 * π) ∧
    (Kᶜ ∈ 𝓝 0 → ∑ e ∈ g.innerᶜ, flux source (sheet φ e) square = 0) := by
  -- the outer faces are compact, so a whole ball around `0` avoids them
  have hC : IsCompact (⋃ e ∈ g.innerᶜ, sheet φ e '' square) := by
    refine (g.innerᶜ).isCompact_biUnion fun e _ => ?_
    refine square_compact.image_of_continuousOn fun q hq => ?_
    exact ((hK.smooth e.1 _ (face_in_cube e.2 hq)).continuousAt.comp
      (face_smooth e.2).continuous.continuousAt).continuousWithinAt
  have hC0 : (⋃ e ∈ g.innerᶜ, sheet φ e '' square)ᶜ ∈ 𝓝 (0 : E3) := by
    refine hC.isClosed.isOpen_compl.mem_nhds ?_
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    rintro e he ⟨q, hq, h⟩
    exact h0 e he q hq h
  -- the smeared field for a ball of radius `ε`
  have key : ∀ ε > 0, Metric.closedBall (0 : E3) ε ⊆
      (⋃ e ∈ g.innerᶜ, sheet φ e '' square)ᶜ →
      ∃ F : E3 → E3, ContDiff ℝ 1 F ∧
        (∀ q, ε ≤ ‖q‖ → divergence F q = 0) ∧
        flux F (sphere ε) (Ioo 0 π ×ˢ Ioo 0 (2 * π)) = 4 * π ∧
        ∑ e ∈ g.innerᶜ, flux source (sheet φ e) square =
          ∫ q in K, divergence F q := by
    intro ε hε hsub
    let f : ContDiffBump (0 : E3) :=
      ⟨ε / 3, ε / 2, by positivity, by linarith⟩
    let F : E3 → E3 := fun q => (1 - f q) • source q
    have hF1 : ∀ q, ε / 2 ≤ ‖q‖ → F q = source q := by
      intro q hq
      have h1 : f q = 0 := f.zero_of_le_dist (by simpa using hq)
      simp [F, h1]
    have hF : ContDiff ℝ 1 F := by
      rw [contDiff_iff_contDiffAt]
      intro q
      by_cases hq : q = 0
      · subst hq
        have h1 : F =ᶠ[𝓝 0] fun _ => 0 := by
          filter_upwards [Metric.closedBall_mem_nhds (0 : E3) f.rIn_pos]
            with p hp
          simp [F, f.one_of_mem_closedBall hp]
        exact contDiffAt_const.congr_of_eventuallyEq h1
      · exact (contDiffAt_const.sub f.contDiffAt).smul (source_smooth hq)
    have hbig : ∀ q, ε ≤ ‖q‖ → F =ᶠ[𝓝 q] source := by
      intro q hq
      have h1 : ∀ᶠ p in 𝓝 q, ε / 2 < ‖p‖ :=
        continuous_norm.continuousAt.eventually_const_lt (by linarith)
      filter_upwards [h1] with p hp using hF1 p hp.le
    refine ⟨F, hF, fun q hq => ?_, ?_, ?_⟩
    · have hq0 : q ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hq
        linarith
      rw [← source_divergence hq0]
      simp only [divergence, partialD, (hbig q hq).fderiv_eq]
    · rw [← flux_sphere hε]
      unfold flux
      congr 1
      funext p
      have h1 : ‖sphere ε p‖ = ε := by
        have : sphere ε p = ε • sphere 1 p := by
          ext i
          fin_cases i <;> simp [sphere]
        rw [this, norm_smul, unit_sphere, mul_one,
          Real.norm_of_nonneg hε.le]
      rw [hF1 _ (by linarith)]
    · rw [gauss isOpen_univ hF.contDiffOn hK (fun _ _ _ => mem_univ _) g]
      refine Finset.sum_congr rfl fun e he => ?_
      refine setIntegral_congr_fun square_compact.measurableSet
        fun q hq => ?_
      have h1 : ε < ‖sheet φ e q‖ := by
        by_contra h
        push Not at h
        refine hsub (mem_closedBall_zero_iff.2 h) ?_
        simp only [mem_iUnion]
        exact ⟨e, he, q, hq, rfl⟩
      simp only [hF1 _ (show ε / 2 ≤ ‖sheet φ e q‖ by linarith)]
  constructor
  · intro hin
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hin hC0)
    obtain ⟨F, hF, hdiv, hS, hsum⟩ := key ε hε fun q hq => (hsub hq).2
    have hmeas : NullMeasurableSet K volume := by
      have h1 : ∀ i, MeasurableSet (φ i '' interior cube) := fun i =>
        isOpen_interior.measurableSet.image_of_continuousOn_injOn
          (fun p hp => (hK.smooth i p
            (interior_subset hp)).continuousAt.continuousWithinAt)
          (hK.one_to_one i)
      exact (MeasurableSet.iUnion h1).nullMeasurableSet.congr hK.fill.symm
    rw [hsum, setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hmeas
      (fun q hq => (hsub hq).1) ?_,
      gauss_ball isOpen_univ hF.contDiffOn hε (subset_univ _), hS]
    refine Eventually.of_forall fun q hq => hdiv q ?_
    have h1 := hq.2
    rw [mem_closedBall_zero_iff] at h1
    linarith
  · intro hout
    obtain ⟨ε, hε, hsub⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem hout hC0)
    obtain ⟨F, hF, hdiv, hS, hsum⟩ := key ε hε fun q hq => (hsub hq).2
    rw [hsum]
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq => hdiv q ?_
    by_contra h
    push Not at h
    exact (hsub (mem_closedBall_zero_iff.2 h.le)).1 hq

/-! ## Stokes's formula -/

/-- The flux of the curl through one patch is the work around its rim. -/
theorem stokes_patch {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {r : ℝ × ℝ → E3} {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) (hr : ∀ p ∈ Icc a b ×ˢ Icc c d, ContDiffAt ℝ 2 r p)
    (hm : ∀ p ∈ Icc a b ×ˢ Icc c d, r p ∈ U) :
    flux (curl F) r (Icc a b ×ˢ Icc c d) = rim F r a b c d := by
  rw [← patch_and_rim hU hF hab hcd hr hm]
  simp only [curl_meaning]
  have hDF : ContinuousOn (fun p => fderiv ℝ F (r p))
      (Icc a b ×ˢ Icc c d) :=
    (hF.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (fun p hp => (hr p hp).continuousAt.continuousWithinAt) hm
  have hru : ContinuousOn (ru r) (Icc a b ×ˢ Icc c d) := fun p hp =>
    (smooth_ru (hr p hp)).continuousAt.continuousWithinAt
  have hrv : ContinuousOn (rv r) (Icc a b ×ˢ Icc c d) := fun p hp =>
    (smooth_rv (hr p hp)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun p => ⟪curl F (r p), cross (ru r p) (rv r p)⟫)
      (Icc a b ×ˢ Icc c d) := by
    simp only [← curl_meaning]
    exact ((hDF.clm_apply hru).inner hrv).sub
      ((hDF.clm_apply hrv).inner hru)
  have hi : IntegrableOn
      (fun p => ⟪curl F (r p), cross (ru r p) (rv r p)⟫)
      (Icc a b ×ˢ Icc c d) (volume.prod volume) :=
    hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [flux, Measure.volume_eq_prod, setIntegral_prod _ hi,
    intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
  rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]

/-- **Stokes's formula.** Let a surface be made of finitely many patches `r i`
of class `C²` over the closed square, glued in pairs along their inner sides,
and let the field `F` be of class `C¹` on an open set that contains the
patches. Then the flux of `∇ × F` through the surface is the work of `F`
along the outer sides. The normals are `r_u × r_v`, and the rims are run
anticlockwise in the plane of the parameters. -/
theorem stokes {ι : Type*} [Fintype ι] [DecidableEq ι] {F : E3 → E3}
    {U : Set E3} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    {r : ι → ℝ × ℝ → E3} (hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p)
    (hm : ∀ i, MapsTo (r i) square U) (g : Gluing r) :
    ∑ i, flux (curl F) (r i) square =
      ∑ e ∈ g.innerᶜ, lineSecond F (edge r e) 0 1 := by
  rw [← inner_sides_cancel g F]
  exact Finset.sum_congr rfl fun i _ => stokes_patch hU hF zero_le_one
    zero_le_one (hr i) fun p hp => hm i hp

/-- **A closed surface has no rim.** If all sides are inner sides, the flux of
the curl of every field of class `C¹` through the surface is `0`. -/
theorem stokes_closed {ι : Type*} [Fintype ι] [DecidableEq ι] {F : E3 → E3}
    {U : Set E3} (hU : IsOpen U) (hF : ContDiffOn ℝ 1 F U)
    {r : ι → ℝ × ℝ → E3} (hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p)
    (hm : ∀ i, MapsTo (r i) square U) (g : Gluing r)
    (hall : g.inner = Finset.univ) :
    ∑ i, flux (curl F) (r i) square = 0 := by
  rw [stokes hU hF hr hm g, hall]
  simp

/-- **Stokes's formula on a cap of the sphere**: the points with a
colatitude between `0` and `α`. The flux of `∇ × F` out through the cap is
the work of `F` along the parallel `θ = α`, run to the east. -/
theorem stokes_cap {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {R α : ℝ} (hα : 0 ≤ α)
    (hm : ∀ θ ∈ Icc 0 α, ∀ φ, sphere R (θ, φ) ∈ U) :
    flux (curl F) (sphere R) (Icc 0 α ×ˢ Icc 0 (2 * π)) =
      lineSecond F (fun φ => sphere R (α, φ)) 0 (2 * π) := by
  have hπ := pi_pos
  rw [stokes_patch hU hF hα (by positivity)
    (fun p _ => (sphere_smooth R).contDiffAt) (fun p hp => hm p.1 hp.1 p.2),
    rim]
  have h1 : (fun u => sphere R (u, 2 * π)) = fun u => sphere R (u, 0) := by
    funext u
    simp [sphere]
  have h2 : (fun v => sphere R (0, v)) = fun _ => sphere R (0, 0) := by
    funext v
    simp [sphere]
  have h3 : lineSecond F (fun v => sphere R (0, v)) 0 (2 * π) = 0 := by
    rw [h2]
    simp [lineSecond]
  rw [h1, h3]
  ring

/-- **In the plane `z = 0` Stokes's formula is Green's formula.** For two
vectors `u = (a, b, 0)` and `v = (c, d, 0)` of this plane `⟨∇ × F, u × v⟩` is
`∂F₂/∂x - ∂F₁/∂y` times `det (u, v)`. -/
theorem flat_is_green (F : E3 → E3) (p : E3) (a b c d : ℝ) :
    ⟪curl F p, cross !₂[a, b, 0] !₂[c, d, 0]⟫ =
      (partialD F 1 0 p - partialD F 0 1 p) * (a * d - b * c) := by
  rw [inner3]
  simp [curl, cross]

/-- The field `(-y, x, 0)`: the velocities of a rotation about the axis
`z`. -/
noncomputable def turning3 (p : E3) : E3 := !₂[-p 1, p 0, 0]

private theorem turning3_smooth {n : WithTop ℕ∞} : ContDiff ℝ n turning3 :=
  smooth3 (by fun_prop) (by fun_prop) contDiff_const

private theorem linear_partial {n : ℕ}
    {A : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hA : ContDiff ℝ 1 A) {p : EuclideanSpace ℝ (Fin n)} {i j : Fin n} {c : ℝ}
    (h : ∀ t : ℝ, A (p + t • EuclideanSpace.single j 1) i = A p i + t * c) :
    partialD A i j p = c := by
  refine partialD_of (hA.differentiable (by norm_num) p) ?_
  simp only [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (A p i)

/-- The curl of `(-y, x, 0)` is `(0, 0, 2)`: twice the angular velocity. -/
theorem turning3_curl (p : E3) : curl turning3 p = !₂[0, 0, 2] := by
  have hs := turning3_smooth (n := 1)
  have h : ∀ i j c, (∀ t : ℝ, turning3 (p + t • EuclideanSpace.single j 1) i
      = turning3 p i + t * c) → partialD turning3 i j p = c :=
    fun i j c => linear_partial hs
  rw [curl, h 2 1 0 (by simp [turning3]), h 1 2 0 (by simp [turning3]),
    h 0 2 0 (by simp [turning3]), h 2 0 0 (by simp [turning3]),
    h 1 0 1 (by simp [turning3]),
    h 0 1 (-1) (fun t => by simp [turning3]; ring)]
  norm_num

/-- **Stokes's formula checked on the upper half-sphere** of radius `1`, for
the field `(-y, x, 0)`: the flux of the curl `(0, 0, 2)` out through the
half-sphere and the work once around its rim are both `2π`, and so is the
flux up through the flat disc with the same rim. -/
theorem half_sphere :
    flux (curl turning3) (sphere 1) (Ioo 0 (π / 2) ×ˢ Ioo 0 (2 * π)) =
      2 * π ∧
    lineSecond turning3 (fun φ => sphere 1 (π / 2, φ)) 0 (2 * π) = 2 * π ∧
    flux (curl turning3)
      (fun p => !₂[p.1 * cos p.2, p.1 * sin p.2, 0])
      (Ioo 0 1 ×ˢ Ioo 0 (2 * π)) = 2 * π := by
  have hπ := pi_pos
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ p, ⟪curl turning3 (sphere 1 p),
        cross (ru (sphere 1) p) (rv (sphere 1) p)⟫ =
        sin (2 * p.1) := by
      intro p
      rw [turning3_curl, (sphere_coefficients 1 p).2.2.2, inner_smul_right,
        inner3, sin_two_mul]
      simp [sphere]
      ring
    simp only [flux, h]
    rw [over_rectangle (g := fun p => sin (2 * p.1)) (by fun_prop)
      (by positivity) (by positivity)]
    simp only [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun x => sin x)
      two_ne_zero, integral_sin]
    simp
    ring_nf
    simp
    ring
  · have h : (fun φ => sphere 1 (π / 2, φ)) =
        fun φ => !₂[cos φ, sin φ, 0] := by
      funext φ
      simp [sphere]
    rw [h, space_form turning3 (x := cos) (y := sin) (z := fun _ => 0)
      (x' := fun t => -sin t) (y' := cos) (z' := fun _ => 0) 0 (2 * π)
      hasDerivAt_cos hasDerivAt_sin fun t => hasDerivAt_const t 0]
    have h1 : ∀ t, turning3 !₂[cos t, sin t, 0] 0 * -sin t
        + turning3 !₂[cos t, sin t, 0] 1 * cos t
        + turning3 !₂[cos t, sin t, 0] 2 * 0 = 1 := by
      intro t
      simp [turning3]
      linear_combination sin_sq_add_cos_sq t
    simp only [h1]
    simp
  · have hs : ContDiff ℝ 1 fun p : ℝ × ℝ =>
        (!₂[p.1 * cos p.2, p.1 * sin p.2, 0] : E3) :=
      smooth3 (by fun_prop) (by fun_prop) contDiff_const
    have h : ∀ p : ℝ × ℝ, ⟪curl turning3
          ((fun p : ℝ × ℝ => (!₂[p.1 * cos p.2, p.1 * sin p.2, 0] : E3)) p),
        cross (ru (fun p : ℝ × ℝ =>
          (!₂[p.1 * cos p.2, p.1 * sin p.2, 0] : E3)) p)
          (rv (fun p : ℝ × ℝ =>
          (!₂[p.1 * cos p.2, p.1 * sin p.2, 0] : E3)) p)⟫ =
        2 * p.1 := by
      intro p
      have hd := hs.differentiable (by norm_num) p
      have h1 := (patch_velocities hd).1.unique (deriv3
        ((hasDerivAt_id p.1).mul_const (cos p.2))
        ((hasDerivAt_id p.1).mul_const (sin p.2)) (hasDerivAt_const p.1 0))
      have h2 := (patch_velocities hd).2.unique (deriv3
        ((hasDerivAt_cos p.2).const_mul p.1)
        ((hasDerivAt_sin p.2).const_mul p.1) (hasDerivAt_const p.2 0))
      rw [turning3_curl, h1, h2, inner3]
      simp [cross]
      linear_combination p.1 * sin_sq_add_cos_sq p.2
    simp only [flux, h]
    rw [over_rectangle (g := fun p => 2 * p.1) (by fun_prop) zero_le_one
      (by positivity)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    rw [show (fun u : ℝ => (2 * π - 0) * (2 * u)) = fun u => 4 * π * u by
      funext u; ring, intervalIntegral.integral_const_mul, integral_id]
    ring

/-! ## Small boxes and small loops -/

/-- The mean of a continuous function over a small copy of a set of volume
`1` tends to the value at the point. -/
private theorem mean_tends {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {S : Set E}
    (hS : IsCompact S) (hv : volume.real S = 1) {g : E3 → ℝ} {U : Set E3}
    (hU : IsOpen U) (hg : ContinuousOn g U) {p : E3} (hp : p ∈ U)
    {L : E → E3} (hL : Continuous L) :
    Tendsto (fun h : ℝ => ∫ x in S, g (p + h • L x)) (𝓝 0) (𝓝 (g p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : {q | q ∈ U ∧ |g q - g p| < ε / 2} ∈ 𝓝 p := by
    have h2 := (hg.continuousAt (hU.mem_nhds hp)).sub_const (g p)
    have h3 := h2.abs.eventually_lt_const (u := ε / 2) (by simpa using hε)
    exact (hU.eventually_mem hp).and h3
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 h1
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hL.continuousOn
  have hM0 : 0 < |M| + 1 := by positivity
  have h2 : ∀ᶠ h : ℝ in 𝓝 0, |h| < δ / (|M| + 1) := by
    have := Metric.ball_mem_nhds (0 : ℝ) (div_pos hδ hM0)
    filter_upwards [this] with h hh
    simpa using hh
  filter_upwards [h2] with h hh
  have hin : ∀ x ∈ S, p + h • L x ∈ U ∧ |g (p + h • L x) - g p| < ε / 2 := by
    intro x hx
    refine hball ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h3 : ‖L x‖ < |M| + 1 := by
      linarith [hM x hx, le_abs_self M]
    calc |h| * ‖L x‖ ≤ |h| * (|M| + 1) := by gcongr
      _ < δ / (|M| + 1) * (|M| + 1) := by gcongr
      _ = δ := by field_simp
  have hint : IntegrableOn (fun x => g (p + h • L x)) S := by
    refine ContinuousOn.integrableOn_compact hS ?_
    exact hg.comp (by fun_prop) fun x hx => (hin x hx).1
  have hfin : volume S < ⊤ := hS.measure_lt_top
  have hconst : IntegrableOn (fun _ : E => g p) S :=
    integrableOn_const hfin.ne
  have h4 : ∫ x in S, g (p + h • L x) - g p =
      (∫ x in S, g (p + h • L x)) - g p := by
    rw [integral_sub hint hconst, setIntegral_const, hv, one_smul]
  rw [Real.dist_eq, ← h4]
  have h5 := norm_setIntegral_le_of_norm_le_const (μ := volume) hfin
    (f := fun x => g (p + h • L x) - g p) (C := ε / 2)
    fun x hx => (hin x hx).2.le
  rw [hv, mul_one] at h5
  exact lt_of_le_of_lt h5 (by linarith)

private theorem square_volume : volume.real square = 1 := by
  rw [square, Measure.volume_eq_prod, measureReal_prod_prod]
  simp

private theorem cube_volume : volume.real cube = 1 := by
  rw [cube, Measure.volume_eq_prod, measureReal_prod_prod, square_volume]
  simp

/-- **The divergence is the outflow per volume.** The flux of `F` out of the
small box at `p` with the edges `h a`, `h b`, `h c`, divided by `h³`, tends to
the divergence at `p` times the mixed product `[a, b, c]`. -/
theorem outflow_small_box {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {p : E3} (hp : p ∈ U) (a b c : E3) :
    Tendsto (fun h : ℝ => (∑ k, flux F (fun q => p + h •
        ((face k q).1 • a + (face k q).2.1 • b + (face k q).2.2 • c))
          square) / h ^ 3)
      (𝓝[≠] 0) (𝓝 (divergence F p * ⟪cross a b, c⟫)) := by
  let L : ℝ × ℝ × ℝ →L[ℝ] E3 :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight a
      + ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight b
      + ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight c
  have hL : ∀ x, L x = x.1 • a + x.2.1 • b + x.2.2 • c := fun x => rfl
  have hφ : ∀ (h : ℝ) x, HasFDerivAt (fun x => p + h • L x) (h • L) x :=
    fun h x => (L.hasFDerivAt.const_smul h).const_add p
  have hvol : ∀ (h : ℝ) x, volumeFactor (fun x => p + h • L x) x =
      h ^ 3 * ⟪cross a b, c⟫ := by
    intro h x
    have hf : ∀ w, fderiv ℝ (fun x => p + h • L x) x w = h • L w := by
      intro w
      rw [(hφ h x).fderiv]
      rfl
    simp only [volumeFactor, hf]
    simp only [hL, inner3, cross]
    simp
    ring
  have hcont : ∀ h : ℝ, ContDiff ℝ 2 fun x => p + h • L x := fun h =>
    contDiff_const.add (h • L).contDiff
  have h1 := (mean_tends cube_compact cube_volume hU
    (divergence_continuous hU hF) hp L.continuous).mul_const ⟪cross a b, c⟫
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  have hmaps : ∀ᶠ h : ℝ in 𝓝 0, MapsTo (fun x => p + h • L x) cube U := by
    have h2 : IsCompact (L '' cube) := cube_compact.image L.continuous
    have h3 : ∀ y ∈ L '' cube, ∀ᶠ z : ℝ × E3 in 𝓝 (0, y),
        p + z.1 • z.2 ∈ U := by
      intro y _
      have h4 : ContinuousAt (fun z : ℝ × E3 => p + z.1 • z.2) (0, y) := by
        fun_prop
      refine h4.eventually_mem (hU.mem_nhds ?_)
      simpa using hp
    filter_upwards [h2.eventually_forall_of_forall_eventually
      (P := fun h y => p + h • y ∈ U) h3]
      with h hh x hx using hh _ (mem_image_of_mem L hx)
  filter_upwards [hmaps.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with h hh hh0
  have h5 := block_and_faces hU hF (φ := fun x => p + h • L x)
    (fun x _ => (hcont h).contDiffAt) hh
  simp only [hvol] at h5
  have h6 : (∑ k, flux F (fun q => p + h •
      ((face k q).1 • a + (face k q).2.1 • b + (face k q).2.2 • c)) square) =
      ∫ x in cube, divergence F (p + h • L x) * (h ^ 3 * ⟪cross a b, c⟫) :=
    h5.symm
  have hh1 : h ≠ 0 := hh0
  rw [h6, integral_mul_const]
  field_simp

/-- **The curl is the circulation per area.** The work of `F` around the small
parallelogram at `p` with the sides `h u`, `h v`, divided by `h²`, tends to
`⟨∇ × F, u × v⟩`. -/
theorem small_circulation {F : E3 → E3} {U : Set E3} (hU : IsOpen U)
    (hF : ContDiffOn ℝ 1 F U) {p : E3} (hp : p ∈ U) (u v : E3) :
    Tendsto (fun h : ℝ =>
        rim F (fun q => p + h • (q.1 • u + q.2 • v)) 0 1 0 1 / h ^ 2)
      (𝓝[≠] 0) (𝓝 ⟪curl F p, cross u v⟫) := by
  let L : ℝ × ℝ →L[ℝ] E3 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight u
      + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v
  have hL : ∀ x, L x = x.1 • u + x.2 • v := fun x => rfl
  have hr : ∀ (h : ℝ) x, HasFDerivAt (fun x => p + h • L x) (h • L) x :=
    fun h x => (L.hasFDerivAt.const_smul h).const_add p
  have hprod : ∀ (h : ℝ) x, cross (ru (fun x => p + h • L x) x)
      (rv (fun x => p + h • L x) x) = h ^ 2 • cross u v := by
    intro h x
    have hf : ∀ w, fderiv ℝ (fun x => p + h • L x) x w = h • L w := by
      intro w
      rw [(hr h x).fderiv]
      rfl
    simp only [ru, rv, hf]
    simp only [hL]
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have hcont : ∀ h : ℝ, ContDiff ℝ 2 fun x => p + h • L x := fun h =>
    contDiff_const.add (h • L).contDiff
  have hcurl : ContinuousOn (fun q => ⟪curl F q, cross u v⟫) U := by
    simp only [← curl_meaning]
    have h := hF.continuousOn_fderiv_of_isOpen hU le_rfl
    exact ((h.clm_apply continuousOn_const).inner continuousOn_const).sub
      ((h.clm_apply continuousOn_const).inner continuousOn_const)
  have h1 := mean_tends square_compact square_volume hU hcurl hp L.continuous
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  have hmaps : ∀ᶠ h : ℝ in 𝓝 0, MapsTo (fun x => p + h • L x) square U := by
    have h2 : IsCompact (L '' square) := square_compact.image L.continuous
    have h3 : ∀ y ∈ L '' square, ∀ᶠ z : ℝ × E3 in 𝓝 (0, y),
        p + z.1 • z.2 ∈ U := by
      intro y _
      have h4 : ContinuousAt (fun z : ℝ × E3 => p + z.1 • z.2) (0, y) := by
        fun_prop
      refine h4.eventually_mem (hU.mem_nhds ?_)
      simpa using hp
    filter_upwards [h2.eventually_forall_of_forall_eventually
      (P := fun h y => p + h • y ∈ U) h3]
      with h hh x hx using hh _ (mem_image_of_mem L hx)
  filter_upwards [hmaps.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with h hh hh0
  have h5 := stokes_patch hU hF (r := fun x => p + h • L x) zero_le_one
    zero_le_one (fun x _ => (hcont h).contDiffAt) fun x hx => hh hx
  simp only [flux, hprod, inner_smul_right] at h5
  have h6 : rim F (fun q => p + h • (q.1 • u + q.2 • v)) 0 1 0 1 =
      ∫ x in square, h ^ 2 * ⟪curl F (p + h • L x), cross u v⟫ := h5.symm
  have hh1 : h ≠ 0 := hh0
  rw [h6, integral_const_mul]
  field_simp

/-- The field `(-y, x, 0) / (x² + y²)`, which runs around the axis `z`. -/
noncomputable def whirl (p : E3) : E3 :=
  !₂[-p 1 / (p 0 ^ 2 + p 1 ^ 2), p 0 / (p 0 ^ 2 + p 1 ^ 2), 0]

private theorem whirl_smooth {p : E3} (hp : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    ContDiffAt ℝ 1 whirl p := by
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · change ContDiffAt ℝ 1
      (fun q : E3 => -q 1 / (q 0 ^ 2 + q 1 ^ 2)) p
    fun_prop (disch := exact hp)
  · change ContDiffAt ℝ 1
      (fun q : E3 => q 0 / (q 0 ^ 2 + q 1 ^ 2)) p
    fun_prop (disch := exact hp)
  · exact contDiffAt_const

/-- Outside the axis `z` the curl of the field `(-y, x, 0) / (x² + y²)` is
`0`. -/
theorem whirl_curl {p : E3} (hp : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    curl whirl p = 0 := by
  have hd := (whirl_smooth hp).differentiableAt (by norm_num)
  have hq : (!₂[p 0, p 1] : E2) ≠ 0 := by
    intro h
    apply hp
    have h0 := congrArg (fun q : E2 => q 0) h
    have h1 := congrArg (fun q : E2 => q 1) h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, PiLp.zero_apply] at h0 h1
    rw [h0, h1]
    ring
  have hc : ∀ i j c, (∀ t : ℝ, whirl (p + t • EuclideanSpace.single j 1) i
      = c) → partialD whirl i j p = 0 := by
    intro i j c h
    refine partialD_of hd ?_
    simp only [h]
    exact hasDerivAt_const 0 c
  have h10 : partialD whirl 1 0 p = partialD hole 1 0 !₂[p 0, p 1] := by
    refine partialD_of hd
      ((partialD_line (hole_differentiable hq) 1 0).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_))
    simp [whirl, hole]
  have h01 : partialD whirl 0 1 p = partialD hole 0 1 !₂[p 0, p 1] := by
    refine partialD_of hd
      ((partialD_line (hole_differentiable hq) 0 1).congr_of_eventuallyEq
        (Eventually.of_forall fun t => ?_))
    simp [whirl, hole]
  rw [curl, hc 2 1 0 (fun t => by simp [whirl]),
    hc 2 0 0 (fun t => by simp [whirl]),
    hc 1 2 (p 0 / (p 0 ^ 2 + p 1 ^ 2)) (fun t => by simp [whirl]),
    hc 0 2 (-p 1 / (p 0 ^ 2 + p 1 ^ 2)) (fun t => by simp [whirl]),
    h10, h01, (hole_test hq).1, (hole_test hq).2]
  ext i
  fin_cases i <;> simp

/-- **Every surface with this rim meets the axis.** The work of the field
`(-y, x, 0) / (x² + y²)` once around the unit circle in the plane `z = 0` is
`2π`. If a surface made of patches avoids the axis `z`, then the work of the
field along its outer sides is `0`, by Stokes's formula. -/
theorem axis_is_met {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ι → ℝ × ℝ → E3} (hr : ∀ i, ∀ p ∈ square, ContDiffAt ℝ 2 (r i) p)
    (hm : ∀ i, ∀ p ∈ square, r i p 0 ^ 2 + r i p 1 ^ 2 ≠ 0)
    (g : Gluing r) :
    lineSecond whirl (fun t => !₂[cos t, sin t, 0]) 0 (2 * π) = 2 * π ∧
    ∑ e ∈ g.innerᶜ, lineSecond whirl (edge r e) 0 1 = 0 := by
  constructor
  · rw [space_form whirl (x := cos) (y := sin) (z := fun _ => 0)
      (x' := fun t => -sin t) (y' := cos) (z' := fun _ => 0) 0 (2 * π)
      hasDerivAt_cos hasDerivAt_sin fun t => hasDerivAt_const t 0]
    have h1 : ∀ t, whirl !₂[cos t, sin t, 0] 0 * -sin t
        + whirl !₂[cos t, sin t, 0] 1 * cos t
        + whirl !₂[cos t, sin t, 0] 2 * 0 = 1 := by
      intro t
      simp [whirl]
      linear_combination sin_sq_add_cos_sq t
    simp only [h1]
    simp
  · have hU : IsOpen {p : E3 | p 0 ^ 2 + p 1 ^ 2 ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    rw [← stokes hU (fun p hp => (whirl_smooth hp).contDiffWithinAt) hr
      (fun i p hp => hm i p hp) g]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hs : MeasurableSet square := measurableSet_Icc.prod measurableSet_Icc
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
    rw [whirl_curl (hm i p hp), inner_zero_left]

/-! ## The operators: gradient, curl, divergence, Laplacian -/

section operators

open scoped Gradient InnerProductSpace Laplacian

/-- The field `(x, y, z)` has the divergence `3` at every point. -/
theorem position_divergence (p : E3) :
    divergence (fun q : E3 => q) p = 3 := by
  have h : ∀ i, partialD (fun q : E3 => q) i i p = 1 := fun i =>
    linear_partial contDiff_id (by simp)
  simp [divergence, h]

/-- **Volume as a flux.** The field `(x, y, z)` has the divergence `3`, so
the volume of a body is one third of the flux of this field out of it. -/
theorem volume_by_flux {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set E3}
    {φ : ι → ℝ × ℝ × ℝ → E3} (hK : IsBuiltOf K φ) (g : FaceGluing φ) :
    volume.real K =
      1 / 3 * ∑ e ∈ g.innerᶜ, flux (fun q => q) (sheet φ e) square := by
  rw [← gauss (F := fun q : E3 => q) isOpen_univ contDiff_id.contDiffOn hK
    (fun _ _ _ => mem_univ _) g]
  simp only [position_divergence, setIntegral_const, smul_eq_mul]
  ring

/-- **A linear field of the plane** `(a x + b y, c x + d y)` has the curl
`c - b` and the divergence `a + d`, the trace of its matrix. For the rotation
`(-y, x)`, the shear `(y, 0)` and the squeeze `(x, -y)` the curls are `2`,
`-1`, `0`, and all three divergences are `0`. -/
theorem linear_field (a b c d : ℝ) (p : E2) :
    curl2 (fun q => !₂[a * q 0 + b * q 1, c * q 0 + d * q 1]) p = c - b ∧
    divergence (fun q : E2 => (!₂[a * q 0 + b * q 1, c * q 0 + d * q 1] : E2))
      p = a + d := by
  have hs : ContDiff ℝ 1 fun q : E2 =>
      (!₂[a * q 0 + b * q 1, c * q 0 + d * q 1] : E2) :=
    smooth2 (by fun_prop) (by fun_prop)
  have h := fun i j k => linear_partial hs (p := p) (i := i) (j := j) (c := k)
  rw [curl2, divergence, Fin.sum_univ_two,
    h 0 0 a (fun t => by simp; ring), h 0 1 b (fun t => by simp; ring),
    h 1 0 c (fun t => by simp; ring), h 1 1 d (fun t => by simp; ring)]
  exact ⟨rfl, rfl⟩

private theorem gradient_coord {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ∇ f q i = fderiv ℝ f q (EuclideanSpace.single i 1) := by
  rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
  simp

private theorem gradient_smooth {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (∇ f) p := by
  rw [contDiffAt_euclidean]
  intro i
  simp only [gradient_coord]
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

/-- **The curl of a gradient is zero**, for a function of class `C²`. -/
theorem curl_gradient {f : E3 → ℝ} {p : E3} (hf : ContDiffAt ℝ 2 f p) :
    curl (∇ f) p = 0 := by
  refine (symmetric_iff_curl (fun q => q) 0 (∇ f) p).2.1 fun u v => ?_
  have hd := (gradient_smooth hf).differentiableAt (by norm_num)
  have h : ∀ u v : E3, ⟪fderiv ℝ (∇ f) p u, v⟫ =
      fderiv ℝ (fun q => fderiv ℝ f q v) p u := by
    intro u v
    have h1 := fderiv_inner_apply ℝ hd (differentiableAt_const v) u
    simp only [fderiv_fun_const, zero_apply, inner_zero_right,
      zero_add, inner_gradient_left] at h1
    exact h1.symm
  rw [h, h]
  exact mixed hf v u

/-- **The divergence of a curl is zero**, for a field of class `C²`. -/
theorem divergence_curl {F : E3 → E3} {p : E3} (hF : ContDiffAt ℝ 2 F p) :
    divergence (curl F) p = 0 := by
  have hs : ∀ i j : Fin 3, ContDiffAt ℝ 1 (partialD F i j) p := by
    intro i j
    have h1 := (hF.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (EuclideanSpace.single j 1 : E3)))
    exact contDiffAt_euclidean.1 h1 i
  have hd : ∀ i j : Fin 3, DifferentiableAt ℝ (partialD F i j) p :=
    fun i j => (hs i j).differentiableAt (by norm_num)
  have hcurl : DifferentiableAt ℝ (curl F) p := by
    rw [differentiableAt_euclidean]
    intro i
    fin_cases i
    · exact (hd 2 1).sub (hd 1 2)
    · exact (hd 0 2).sub (hd 2 0)
    · exact (hd 1 0).sub (hd 0 1)
  have hcoord : ∀ i : Fin 3, partialD (curl F) i i p =
      fderiv ℝ (fun q => curl F q i) p (EuclideanSpace.single i 1) := by
    intro i
    have h1 := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp p
      hcurl.hasFDerivAt
    exact (congrArg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
      h1.fderiv).symm
  have hsym : ∀ i j k : Fin 3,
      fderiv ℝ (partialD F i j) p (EuclideanSpace.single k 1) =
      fderiv ℝ (partialD F i k) p (EuclideanSpace.single j 1) := by
    intro i j k
    have h1 : ∀ j k : Fin 3,
        fderiv ℝ (partialD F i j) p (EuclideanSpace.single k 1) =
        fderiv ℝ (fun q => fderiv ℝ F q (EuclideanSpace.single j 1)) p
          (EuclideanSpace.single k 1) i := by
      intro j k
      have h2 : DifferentiableAt ℝ
          (fun q => fderiv ℝ F q (EuclideanSpace.single j 1)) p :=
        ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).differentiableAt (by norm_num)
      have h3 := (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp p
        h2.hasFDerivAt
      exact congrArg (fun L : E3 →L[ℝ] ℝ => L (EuclideanSpace.single k 1))
        h3.fderiv
    rw [h1, h1, mixed hF]
  have h0 : (fun q => curl F q 0) = partialD F 2 1 - partialD F 1 2 := rfl
  have h1 : (fun q => curl F q 1) = partialD F 0 2 - partialD F 2 0 := rfl
  have h2 : (fun q => curl F q 2) = partialD F 1 0 - partialD F 0 1 := rfl
  rw [divergence, Fin.sum_univ_three, hcoord, hcoord, hcoord, h0, h1, h2,
    fderiv_sub (hd 2 1) (hd 1 2), fderiv_sub (hd 0 2) (hd 2 0),
    fderiv_sub (hd 1 0) (hd 0 1)]
  simp only [sub_apply]
  rw [hsym 2 1 0, hsym 1 2 0, hsym 0 2 1]
  ring

private theorem cross_spans {w : E3} (h : ∀ u v : E3, ⟪w, cross u v⟫ = 0) :
    w = 0 := by
  ext i
  fin_cases i
  · simpa [inner3, cross] using h !₂[0, 1, 0] !₂[0, 0, 1]
  · simpa [inner3, cross] using h !₂[0, 0, 1] !₂[1, 0, 0]
  · simpa [inner3, cross] using h !₂[1, 0, 0] !₂[0, 1, 0]

/-- **A mirror and a field.** Let `𝒮` be a mirror and `𝒮F𝒮` the field that is
seen in it. Its divergence at `p` is that of `F` at `𝒮p`; its curl is the
reflected curl with the opposite sign: a mirror reverses a rotation. -/
theorem mirror_curl {S : E3 →ₗ[ℝ] E3} (hS : IntroVectors.IsMirror S)
    {F : E3 → E3} {p : E3} (hF : DifferentiableAt ℝ F (S p)) :
    divergence (fun q => S (F (S q))) p = divergence F (S p) ∧
    curl (fun q => S (F (S q))) p = -S (curl F (S p)) := by
  have hSS : ∀ x, S (S x) = x := by
    obtain ⟨n, hn, h1, h2⟩ := hS
    intro x
    have h3 := h2 (x - ⟪n, x⟫ • n) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hn]
      ring)
    have h4 : S x = x - ⟪n, x⟫ • n - ⟪n, x⟫ • n := by
      rw [map_sub, map_smul, h1] at h3
      rw [← h3]
      module
    rw [h4, map_sub, h3, map_smul, h1]
    module
  have hin : ∀ a b, ⟪S a, b⟫ = ⟪a, S b⟫ := by
    intro a b
    have h1 := (IntroVectors.mirror_products hS a (S b) 0).1
    rwa [hSS] at h1
  let T : E3 →L[ℝ] E3 := LinearMap.toContinuousLinearMap S
  have hD : fderiv ℝ (fun q => S (F (S q))) p =
      T.comp ((fderiv ℝ F (S p)).comp T) :=
    (T.hasFDerivAt.comp p
      ((show HasFDerivAt F (fderiv ℝ F (S p)) (T p) from
        hF.hasFDerivAt).comp p T.hasFDerivAt)).fderiv
  constructor
  · rw [(divergence_is_trace _ _).1, (divergence_is_trace _ _).1, hD]
    have h1 : (T.comp ((fderiv ℝ F (S p)).comp T)).toLinearMap =
        S * ((fderiv ℝ F (S p)).toLinearMap * S) := rfl
    have h2 : S * S = 1 := LinearMap.ext hSS
    rw [h1, LinearMap.trace_mul_comm, mul_assoc, h2, mul_one]
  · rw [eq_neg_iff_add_eq_zero]
    refine cross_spans fun u v => ?_
    have h1 : ∀ u v, ⟪fderiv ℝ (fun q => S (F (S q))) p u, v⟫ =
        ⟪fderiv ℝ F (S p) (S u), S v⟫ := by
      intro u v
      rw [hD, ← hin]
      rfl
    rw [inner_add_left, ← curl_meaning, h1, h1, curl_meaning, hin,
      (IntroVectors.mirror_products hS u v 0).2.1, inner_neg_right]
    ring

/-- The second derivative along a curve. -/
private theorem second_along {f : E2 → ℝ} {γ γ' : ℝ → E2} {w : E2} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (γ t)) (h1 : HasDerivAt γ (γ' t) t)
    (h2 : HasDerivAt γ' w t) :
    HasDerivAt (fun s => fderiv ℝ f (γ s) (γ' s))
      (fderiv ℝ (fderiv ℝ f) (γ t) (γ' t) (γ' t) + fderiv ℝ f (γ t) w) t := by
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (γ t)) (γ t) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  exact (hD.comp_hasDerivAt t h1).clm_apply h2

private theorem polar_algebra (H : E2 →L[ℝ] E2 →L[ℝ] ℝ) (D : E2 →L[ℝ] ℝ)
    (hs : H (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) =
      H (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1))
    {r : ℝ} (hr : r ≠ 0) (φ : ℝ) :
    H (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
      + H (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) =
    (H !₂[cos φ, sin φ] !₂[cos φ, sin φ] + D 0) + D !₂[cos φ, sin φ] / r
      + (H !₂[r * -sin φ, r * cos φ] !₂[r * -sin φ, r * cos φ]
        + D !₂[r * -cos φ, r * -sin φ]) / r ^ 2 := by
  have hv : ∀ x y : ℝ, (!₂[x, y] : E2) =
      x • EuclideanSpace.single 0 1 + y • EuclideanSpace.single 1 1 := by
    intro x y
    ext i
    fin_cases i <;> simp
  simp only [hv, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs,
    map_zero]
  have hsc := sin_sq_add_cos_sq φ
  field_simp
  linear_combination (-r * (H (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1) + H (EuclideanSpace.single 1 1)
      (EuclideanSpace.single 1 1))) * hsc

/-- **The Laplacian in polar coordinates.** With
`g (r, φ) = f (r cos φ, r sin φ)` the Laplacian of `f` at a point with
`r ≠ 0` is `g_rr + g_r / r + g_φφ / r²`. -/
theorem laplace_polar {f : E2 → ℝ} {r φ : ℝ} (hr : r ≠ 0)
    (hf : ContDiffAt ℝ 2 f !₂[r * cos φ, r * sin φ]) :
    let g := fun p : ℝ × ℝ => f !₂[p.1 * cos p.2, p.1 * sin p.2]
    Δ f !₂[r * cos φ, r * sin φ] =
      ru (ru g) (r, φ) + ru g (r, φ) / r + rv (rv g) (r, φ) / r ^ 2 := by
  intro g
  let P : ℝ × ℝ → E2 := fun p => !₂[p.1 * cos p.2, p.1 * sin p.2]
  have hPs : ContDiff ℝ 2 P := smooth2 (by fun_prop) (by fun_prop)
  have hg : ContDiffAt ℝ 2 g (r, φ) :=
    ContDiffAt.comp (r, φ) (g := f) (f := P) hf hPs.contDiffAt
  -- the velocities of the point along the coordinate lines
  have hPu : ∀ s t : ℝ, HasDerivAt (fun s => P (s, t)) !₂[cos t, sin t] s :=
    fun s t => deriv2
      (by simpa using (hasDerivAt_id s).mul_const (cos t))
      (by simpa using (hasDerivAt_id s).mul_const (sin t))
  have hPv : ∀ s t : ℝ, HasDerivAt (fun t => P (s, t))
      !₂[s * -sin t, s * cos t] t := fun s t => deriv2
    ((hasDerivAt_cos t).const_mul s) ((hasDerivAt_sin t).const_mul s)
  -- near the point the first derivatives are given by the chain rule
  have hnear : ∀ᶠ p in 𝓝 (r, φ), DifferentiableAt ℝ f (P p) := by
    have h1 : ∀ᶠ q in 𝓝 (P (r, φ)), DifferentiableAt ℝ f q :=
      (hf.eventually (by simp)).mono fun q hq =>
        hq.differentiableAt (by norm_num)
    exact hPs.continuous.continuousAt.eventually h1
  have hgd : ∀ p, DifferentiableAt ℝ f (P p) → DifferentiableAt ℝ g p :=
    fun p hp => hp.comp p (hPs.differentiable (by norm_num) p)
  have hgu : ∀ s t, DifferentiableAt ℝ f (P (s, t)) →
      ru g (s, t) = fderiv ℝ f (P (s, t)) !₂[cos t, sin t] := fun s t h =>
    (patch_velocities (hgd _ h)).1.unique
      (h.hasFDerivAt.comp_hasDerivAt s (hPu s t))
  have hgv : ∀ s t, DifferentiableAt ℝ f (P (s, t)) →
      rv g (s, t) = fderiv ℝ f (P (s, t)) !₂[s * -sin t, s * cos t] :=
    fun s t h => (patch_velocities (hgd _ h)).2.unique
      (h.hasFDerivAt.comp_hasDerivAt t (hPv s t))
  have h2 : ru (ru g) (r, φ) =
      fderiv ℝ (fderiv ℝ f) (P (r, φ)) !₂[cos φ, sin φ] !₂[cos φ, sin φ]
        + fderiv ℝ f (P (r, φ)) 0 := by
    have h3 := (patch_velocities ((smooth_ru hg).differentiableAt
      (by norm_num))).1
    refine h3.unique ((second_along (γ := fun s => P (s, φ))
      (γ' := fun _ => !₂[cos φ, sin φ]) hf (hPu r φ)
      (hasDerivAt_const r _)).congr_of_eventuallyEq ?_)
    have h4 : ContinuousAt (fun s : ℝ => (s, φ)) r := by fun_prop
    filter_upwards [h4.eventually hnear] with s hs using hgu s φ hs
  have h3 : rv (rv g) (r, φ) =
      fderiv ℝ (fderiv ℝ f) (P (r, φ)) !₂[r * -sin φ, r * cos φ]
        !₂[r * -sin φ, r * cos φ]
        + fderiv ℝ f (P (r, φ)) !₂[r * -cos φ, r * -sin φ] := by
    have h3 := (patch_velocities ((smooth_rv hg).differentiableAt
      (by norm_num))).2
    refine h3.unique ((second_along (γ := fun t => P (r, t))
      (γ' := fun t => !₂[r * -sin t, r * cos t]) hf (hPv r φ)
      (deriv2 ((hasDerivAt_sin φ).fun_neg.const_mul r)
        ((hasDerivAt_cos φ).const_mul r))).congr_of_eventuallyEq ?_)
    have h4 : ContinuousAt (fun t : ℝ => (r, t)) φ := by fun_prop
    filter_upwards [h4.eventually hnear] with t ht using hgv r t ht
  have hL : Δ f (P (r, φ)) =
      fderiv ℝ (fderiv ℝ f) (P (r, φ)) (EuclideanSpace.single 0 1)
          (EuclideanSpace.single 0 1)
        + fderiv ℝ (fderiv ℝ f) (P (r, φ)) (EuclideanSpace.single 1 1)
          (EuclideanSpace.single 1 1) := by
    rw [congrFun
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
        (EuclideanSpace.basisFun (Fin 2) ℝ)) (P (r, φ))]
    simp [iteratedFDeriv_two_apply, Fin.sum_univ_two]
  change Δ f (P (r, φ)) = _
  rw [hL, h2, h3, hgu r φ hnear.self_of_nhds]
  exact polar_algebra _ _ ((hf.isSymmSndFDerivAt (by simp)).eq _ _) hr φ

end operators

section harmonic

open scoped Laplacian

private theorem de_moivre (n : ℕ) (r φ : ℝ) :
    ((((r * cos φ : ℝ) : ℂ) + ((r * sin φ : ℝ) : ℂ) * Complex.I) ^ n).re =
      r ^ n * cos (n * φ) := by
  have h : (((r * cos φ : ℝ) : ℂ) + ((r * sin φ : ℝ) : ℂ) * Complex.I) ^ n =
      ((r ^ n : ℝ) : ℂ) * (((cos (n * φ) : ℝ) : ℂ)
        + ((sin (n * φ) : ℝ) : ℂ) * Complex.I) := by
    have h1 := Complex.cos_add_sin_mul_I_pow n (φ : ℂ)
    push_cast
    rw [← h1, ← mul_pow]
    ring
  rw [h, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

/-- **Harmonic functions.** The function `rⁿ cos nφ`, the real part of
`(x + iy)ⁿ`, has the Laplacian `0`: the three terms are `n (n - 1)`, `n` and
`-n²` times `rⁿ⁻² cos nφ`. -/
theorem harmonic_powers (n : ℕ) {r : ℝ} (hr : r ≠ 0) (φ : ℝ) :
    let f := fun p : E2 => (((p 0 : ℂ) + (p 1 : ℂ) * Complex.I) ^ n).re
    f !₂[r * cos φ, r * sin φ] = r ^ n * cos (n * φ) ∧
    Δ f !₂[r * cos φ, r * sin φ] = 0 := by
  intro f
  have hf : ContDiff ℝ 2 f := by
    have h0 : ContDiff ℝ 2 fun p : E2 => (p 0 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (by fun_prop)
    have h1 : ContDiff ℝ 2 fun p : E2 => (p 1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (by fun_prop)
    exact Complex.reCLM.contDiff.comp
      ((h0.add (h1.mul contDiff_const)).pow n)
  have hg : (fun p : ℝ × ℝ => f !₂[p.1 * cos p.2, p.1 * sin p.2]) =
      fun p => p.1 ^ n * cos (n * p.2) :=
    funext fun p => de_moivre n p.1 p.2
  refine ⟨de_moivre n r φ, ?_⟩
  have key := laplace_polar hr (hf.contDiffAt (x := !₂[r * cos φ, r * sin φ]))
  simp only [hg] at key
  rw [key]
  have hd : ∀ (k : ℕ) (c : ℝ) (p : ℝ × ℝ), DifferentiableAt ℝ
      (fun p : ℝ × ℝ => c * p.1 ^ k * cos (n * p.2)) p := by
    intro k c p
    fun_prop
  have hs : ∀ (k : ℕ) (c : ℝ) (p : ℝ × ℝ), DifferentiableAt ℝ
      (fun p : ℝ × ℝ => c * p.1 ^ k * sin (n * p.2)) p := by
    intro k c p
    fun_prop
  have hu : ∀ (k : ℕ) (c : ℝ),
      ru (fun p : ℝ × ℝ => c * p.1 ^ k * cos (n * p.2)) =
        fun p => c * k * p.1 ^ (k - 1) * cos (n * p.2) := by
    intro k c
    funext p
    have h1 := (((hasDerivAt_pow k p.1).const_mul c).mul_const
      (cos (n * p.2)))
    rw [(patch_velocities (hd k c p)).1.unique h1]
    ring
  have hv : ∀ (k : ℕ) (c : ℝ),
      rv (fun p : ℝ × ℝ => c * p.1 ^ k * cos (n * p.2)) =
        fun p => -(c * n) * p.1 ^ k * sin (n * p.2) := by
    intro k c
    funext p
    have h1 := ((times (n : ℝ) p.2).cos).const_mul (c * p.1 ^ k)
    rw [(patch_velocities (hd k c p)).2.unique h1]
    ring
  have hw : ∀ (k : ℕ) (c : ℝ),
      rv (fun p : ℝ × ℝ => c * p.1 ^ k * sin (n * p.2)) =
        fun p => c * n * p.1 ^ k * cos (n * p.2) := by
    intro k c
    funext p
    have h1 := ((times (n : ℝ) p.2).sin).const_mul (c * p.1 ^ k)
    rw [(patch_velocities (hs k c p)).2.unique h1]
    ring
  have h1 : (fun p : ℝ × ℝ => p.1 ^ n * cos (n * p.2)) =
      fun p => 1 * p.1 ^ n * cos (n * p.2) := by simp
  rw [h1, hu, hu, hv, hw]
  obtain _ | _ | k := n
  · simp
  · simp
    field_simp
    ring
  · push_cast
    field_simp
    ring

end harmonic

/-! ## A warning: inscribed triangles do not measure area -/

/-- **One triangle of Schwarz's lantern**, inscribed in the cylinder of
radius `1`: two corners at the angles `±α` on one circle, the third at the
angle `0` on a circle that lies higher by `h`. Its area is
`sin α √(h² + (1 - cos α)²)`. -/
theorem lantern_triangle {α : ℝ} (h : ℝ) (hα : 0 ≤ sin α) :
    1 / 2 * ‖cross ((!₂[cos α, sin α, 0] : E3) - !₂[cos α, -sin α, 0])
      ((!₂[1, 0, h] : E3) - !₂[cos α, -sin α, 0])‖ =
      sin α * √(h ^ 2 + (1 - cos α) ^ 2) := by
  have h1 : cross ((!₂[cos α, sin α, 0] : E3) - !₂[cos α, -sin α, 0])
      ((!₂[1, 0, h] : E3) - !₂[cos α, -sin α, 0]) =
      (2 * sin α) • !₂[h, 0, -(1 - cos α)] := by
    ext i
    fin_cases i
    · simp [cross]
      left
      ring
    · simp [cross]
    · simp [cross]
      ring
  rw [h1, norm_smul, norm3, Real.norm_of_nonneg (by positivity)]
  rw [show h ^ 2 + 0 ^ 2 + (-(1 - cos α)) ^ 2 = h ^ 2 + (1 - cos α) ^ 2 by
    ring]
  ring

/-- The area of the whole lantern inside a cylinder of radius `1` and height
`1`: `m` layers with `n` points on every circle make `2 m n` equal
triangles. -/
noncomputable def lantern (n m : ℕ) : ℝ :=
  2 * m * n * (sin (π / n) * √((1 / m) ^ 2 + (1 - cos (π / n)) ^ 2))

private theorem shrink {g : ℝ × ℝ → E3} (hg : Continuous g)
    (h0 : g (0, 0) = 0) :
    Tendsto (fun n : ℕ => ‖g (π / n, 1 / (n : ℝ) ^ 3)‖) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => π / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat π
  have h2 : Tendsto (fun n : ℕ => 1 / (n : ℝ) ^ 3) atTop (𝓝 0) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 3
    simpa [one_div] using this
  exact (hg.norm.tendsto' (0, 0) 0 (by rw [h0, norm_zero])).comp
    (h1.prodMk_nhds h2)

/-- With `m = n³` layers the three sides of every triangle of the lantern
tend to `0`: the triangles shrink to points. -/
theorem lantern_shrinks :
    Tendsto (fun n : ℕ => ‖(!₂[cos (π / n), sin (π / n), 0] : E3)
      - !₂[cos (π / n), -sin (π / n), 0]‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ‖(!₂[1, 0, 1 / (n : ℝ) ^ 3] : E3)
      - !₂[cos (π / n), sin (π / n), 0]‖) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ‖(!₂[1, 0, 1 / (n : ℝ) ^ 3] : E3)
      - !₂[cos (π / n), -sin (π / n), 0]‖) atTop (𝓝 0) := by
  have up : Continuous fun p : ℝ × ℝ => (!₂[1, 0, p.2] : E3) :=
    (smooth3 (n := 0) contDiff_const contDiff_const contDiff_snd).continuous
  have east : Continuous fun p : ℝ × ℝ =>
      (!₂[cos p.1, sin p.1, 0] : E3) :=
    (smooth3 (n := 0) (by fun_prop) (by fun_prop) contDiff_const).continuous
  have west : Continuous fun p : ℝ × ℝ =>
      (!₂[cos p.1, -sin p.1, 0] : E3) :=
    (smooth3 (n := 0) (by fun_prop) (by fun_prop) contDiff_const).continuous
  have h1 := shrink (east.sub west) (by simp)
  have h2 := shrink (up.sub east) (by simp)
  have h3 := shrink (up.sub west) (by simp)
  exact ⟨h1, h2, h3⟩

/-- **Schwarz's lantern.** The cylinder of radius `1` and height `1` has the
area `2π`. With `m = n` layers the areas of the inscribed lanterns tend to
`2π`; with `m = n³` layers they grow beyond every bound, although all the
triangles shrink to points (`lantern_shrinks`). -/
theorem lantern_limits :
    Tendsto (fun n : ℕ => lantern n n) atTop (𝓝 (2 * π)) ∧
    Tendsto (fun n : ℕ => lantern n (n ^ 3)) atTop atTop := by
  have hπ := pi_pos
  constructor
  · have h0 : Tendsto (fun n : ℕ => π / (n : ℝ)) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨tendsto_const_div_atTop_nhds_zero_nat π, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      exact (div_pos hπ this).ne'
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) * sin (π / n)) atTop (𝓝 π) := by
      have h2 := ((hasDerivAt_iff_tendsto_slope_zero.1
        (hasDerivAt_sin 0)).comp h0).const_mul π
      simp only [cos_zero, mul_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      simp
      field_simp
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) * (1 - cos (π / n))) atTop
        (𝓝 0) := by
      have h3 := ((hasDerivAt_iff_tendsto_slope_zero.1
        (hasDerivAt_cos 0)).comp h0).const_mul (-π)
      simp only [sin_zero, neg_zero, mul_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      simp
      field_simp
      ring
    have h3 : Tendsto (fun n : ℕ => 2 * ((n : ℝ) * sin (π / n)) *
        √(1 + ((n : ℝ) * (1 - cos (π / n))) ^ 2)) atTop
        (𝓝 (2 * π * √(1 + 0 ^ 2))) :=
      (h1.const_mul 2).mul ((h2.pow 2).const_add 1).sqrt
    rw [show 2 * π * √(1 + 0 ^ 2) = 2 * π by simp] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : √((1 / (n : ℝ)) ^ 2 + (1 - cos (π / n)) ^ 2) =
        1 / n * √(1 + ((n : ℝ) * (1 - cos (π / n))) ^ 2) := by
      rw [← sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / n),
        ← sqrt_mul (by positivity), sqrt_sq (by positivity)]
      congr 1
      field_simp
    rw [lantern, h4]
    field_simp
  · refine tendsto_atTop_mono' atTop (f₁ := fun n : ℕ => (n : ℝ)) ?_
      tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    -- Jordan's inequality `sin x ≥ 2x/π`, for `π/n` and for its half
    have h1 : 2 / n ≤ sin (π / n) := by
      have h := mul_le_sin (x := π / n) (by positivity)
        (by rw [div_le_div_iff₀ hn0 two_pos]; nlinarith)
      calc 2 / (n : ℝ) = 2 / π * (π / n) := by field_simp
        _ ≤ _ := h
    have h2 : 2 / (n : ℝ) ^ 2 ≤ 1 - cos (π / n) := by
      have h := mul_le_sin (x := π / n / 2) (by positivity) (by
        have : π / n ≤ π := div_le_self hπ.le (by linarith)
        linarith)
      have h3 : 1 / (n : ℝ) ≤ sin (π / n / 2) := by
        calc 1 / (n : ℝ) = 2 / π * (π / n / 2) := by field_simp
          _ ≤ _ := h
      have h4 : cos (π / n) = 1 - 2 * sin (π / n / 2) ^ 2 := by
        have h5 := cos_two_mul (π / n / 2)
        have h6 := sin_sq_add_cos_sq (π / n / 2)
        rw [show 2 * (π / n / 2) = π / n by ring] at h5
        linarith
      rw [h4]
      have h7 : (1 / (n : ℝ)) ^ 2 ≤ sin (π / n / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
      have h8 : 2 / (n : ℝ) ^ 2 = 2 * (1 / n) ^ 2 := by field_simp
      linarith
    have h3 : 2 / (n : ℝ) ^ 2 ≤ √((1 / ((n ^ 3 : ℕ) : ℝ)) ^ 2
        + (1 - cos (π / n)) ^ 2) := by
      refine le_sqrt_of_sq_le ?_
      have h4 := pow_le_pow_left₀ (by positivity) h2 2
      have h5 : 0 ≤ (1 / ((n ^ 3 : ℕ) : ℝ)) ^ 2 := by positivity
      linarith
    have hs : 0 ≤ sin (π / n) := le_trans (by positivity) h1
    rw [lantern]
    calc (n : ℝ) ≤ 8 * n := by linarith
      _ = 2 * ((n ^ 3 : ℕ) : ℝ) * n * (2 / n * (2 / n ^ 2)) := by
        push_cast
        field_simp
        norm_num
      _ ≤ _ := by gcongr

/-! ## The exercises -/

/-- **Exercise 1.** One turn of the helix `(cos t, sin t, t)` has the length
`2√2 π`. If its density is the height `z`, its mass is `2√2 π²`. -/
theorem ex_helix :
    lineFirst (fun _ => 1) (fun t => (!₂[cos t, sin t, t] : E3)) 0 (2 * π) =
      2 * √2 * π ∧
    lineFirst (fun p => p 2) (fun t => (!₂[cos t, sin t, t] : E3)) 0
      (2 * π) = 2 * √2 * π ^ 2 := by
  have h : ∀ t, ‖deriv (fun t => (!₂[cos t, sin t, t] : E3)) t‖ = √2 := by
    intro t
    rw [(deriv3 (hasDerivAt_cos t) (hasDerivAt_sin t)
      (hasDerivAt_id' t)).deriv, norm3]
    congr 1
    linear_combination sin_sq_add_cos_sq t
  constructor
  · simp only [lineFirst, h]
    simp
    ring
  · simp only [lineFirst, h]
    simp only [Matrix.cons_val, intervalIntegral.integral_mul_const,
      integral_id]
    ring

/-- **Exercise 2.** The field `(y², 2xy + 1)` has the potential `xy² + y`, so
its work from `(0, 0)` to `(1, 2)` is `6` along every curve. -/
theorem ex_potential :
    IsPotential univ (fun p : E2 => !₂[p 1 ^ 2, 2 * p 0 * p 1 + 1])
      (fun p => p 0 * p 1 ^ 2 + p 1) ∧
    ∀ w, Work univ (fun p : E2 => !₂[p 1 ^ 2, 2 * p 0 * p 1 + 1])
      !₂[0, 0] !₂[1, 2] w → w = 6 := by
  have h1 : IsPotential univ (fun p : E2 => !₂[p 1 ^ 2, 2 * p 0 * p 1 + 1])
      (fun p => p 0 * p 1 ^ 2 + p 1) := by
    intro p _
    refine grad2 ?_
    have h : HasFDerivAt (fun p : E2 => p 0 * p 1 ^ 2 + p 1) _ p :=
      ((coord 0 p).mul ((coord 1 p).pow 2)).add (coord 1 p)
    refine h.congr_fderiv ?_
    ext v
    simp
    ring
  refine ⟨h1, fun w hw => ?_⟩
  have hc : Continuous fun p : E2 =>
      (!₂[p 1 ^ 2, 2 * p 0 * p 1 + 1] : E2) :=
    (smooth2 (n := 0) (by fun_prop) (by fun_prop)).continuous
  rw [gradient_pieces h1 hc.continuousOn hw]
  simp
  norm_num

/-- **Exercise 3.** The work of the field `(exp (x²) - y, x + sin (y³))` once
around the ellipse with the semi-axes `3` and `2` is `12π`: Green's formula
does not see `exp (x²)` and `sin (y³)`. -/
theorem ex_green :
    lineSecond (fun p : E2 =>
        !₂[exp (p 0 ^ 2) - p 1, p 0 + sin (p 1 ^ 3)]) (ellipse 3 2) 0
      (2 * π) = 12 * π := by
  have hs : ContDiff ℝ 1 fun p : E2 =>
      (!₂[exp (p 0 ^ 2) - p 1, p 0 + sin (p 1 ^ 3)] : E2) :=
    smooth2 (by fun_prop) (by fun_prop)
  have h : ∀ p, curl2 (fun p : E2 =>
      !₂[exp (p 0 ^ 2) - p 1, p 0 + sin (p 1 ^ 3)]) p = 2 := by
    intro p
    have h1 := linear_partial hs (p := p) (i := 1) (j := 0) (c := 1)
      (fun t => by simp; ring)
    have h2 := linear_partial hs (p := p) (i := 0) (j := 1) (c := -1)
      (fun t => by simp; ring)
    rw [curl2, h1, h2]
    norm_num
  rw [← green_ellipse isOpen_univ hs.contDiffOn three_pos two_pos
    (subset_univ _)]
  simp only [h, setIntegral_const, smul_eq_mul,
    (ellipse_area three_pos two_pos).2]
  ring

/-- **Exercise 4.** A round loaf, a sphere of radius `R`, is cut into `n`
slices of the same thickness `2R / n`. Every slice has the same crust,
`4πR² / n`. -/
theorem ex_bread (R : ℝ) {n k : ℕ} (hk : k < n) :
    surfaceFirst (fun _ => 1) (sphere R)
      (Ioo (arccos (1 - 2 * k / n)) (arccos (1 - 2 * (k + 1) / n))
        ×ˢ Ioo 0 (2 * π)) = 4 * π * R ^ 2 / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le k).trans_lt hk
  have hk1 : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 2 * (k : ℝ) / n ≤ 2 * (k + 1) / n := by gcongr; linarith
  have h2 : 2 * ((k : ℝ) + 1) / n ≤ 2 := by
    rw [div_le_iff₀ hn]
    linarith
  have h3 : 0 ≤ 2 * (k : ℝ) / n := by positivity
  rw [belt_area R (arccos_nonneg _) (antitone_arccos (by linarith))
    (arccos_le_pi _), cos_arccos (by linarith) (by linarith),
    cos_arccos (by linarith) (by linarith)]
  field_simp
  ring

private theorem inner_algebra {v c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (h : q ^ 2 = c + v ^ 2) :
    (1 * (c * q) - v * (c * (2 * v / (2 * q)))) / (c * q) ^ 2 =
      (q ^ 3)⁻¹ := by
  field_simp
  linear_combination h

private theorem inner_primitive (u v : ℝ) :
    HasDerivAt (fun v => v / ((u ^ 2 + 1) * √(u ^ 2 + v ^ 2 + 1)))
      ((√(u ^ 2 + v ^ 2 + 1) ^ 3)⁻¹) v := by
  have h0 : 0 < u ^ 2 + v ^ 2 + 1 := by positivity
  have hc : 0 < u ^ 2 + 1 := by positivity
  have h1 : HasDerivAt (fun v : ℝ => u ^ 2 + v ^ 2 + 1) (2 * v) v := by
    simpa using (((hasDerivAt_id v).fun_pow 2).const_add
      (u ^ 2)).add_const 1
  have hq : 0 < √(u ^ 2 + v ^ 2 + 1) := sqrt_pos.2 h0
  rw [← inner_algebra (v := v) hc hq (by rw [sq_sqrt h0.le]; ring)]
  exact (hasDerivAt_id' v).fun_div ((h1.sqrt h0.ne').const_mul (u ^ 2 + 1))
    (mul_pos hc hq).ne'

private theorem arctan_algebra {u s : ℝ} (hs : 0 < s)
    (h : s ^ 2 = u ^ 2 + 2) :
    2 * (1 / (1 + (u / s) ^ 2) * ((1 * s - u * (2 * u / (2 * s))) / s ^ 2)) =
      2 / ((u ^ 2 + 1) * s) := by
  have h1 : 1 + (u / s) ^ 2 = (s ^ 2 + u ^ 2) / s ^ 2 := by field_simp
  have h2 : s ^ 2 + u ^ 2 ≠ 0 := by positivity
  have h3 : u ^ 2 + 1 ≠ 0 := by positivity
  rw [h1]
  field_simp
  linear_combination u ^ 2 * h

private theorem outer_primitive (u : ℝ) :
    HasDerivAt (fun u => 2 * arctan (u / √(u ^ 2 + 2)))
      (2 / ((u ^ 2 + 1) * √(u ^ 2 + 2))) u := by
  have h0 : (0 : ℝ) < u ^ 2 + 2 := by positivity
  have h1 : HasDerivAt (fun u : ℝ => u ^ 2 + 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).fun_pow 2).add_const 2
  have hq : 0 < √(u ^ 2 + 2) := sqrt_pos.2 h0
  rw [← arctan_algebra hq (sq_sqrt h0.le)]
  exact ((hasDerivAt_id' u).fun_div (h1.sqrt h0.ne')
    hq.ne').arctan.const_mul 2

private theorem inner_integral (u a : ℝ) :
    ∫ v in a..1, (√(u ^ 2 + v ^ 2 + 1) ^ 3)⁻¹ =
      1 / ((u ^ 2 + 1) * √(u ^ 2 + 2))
        - a / ((u ^ 2 + 1) * √(u ^ 2 + a ^ 2 + 1)) := by
  have hc : Continuous fun v : ℝ => (√(u ^ 2 + v ^ 2 + 1) ^ 3)⁻¹ := by
    have h1 : Continuous fun v : ℝ => √(u ^ 2 + v ^ 2 + 1) :=
      continuous_sqrt.comp (by fun_prop)
    exact (h1.pow 3).inv₀ fun v =>
      pow_ne_zero 3 (sqrt_ne_zero'.2 (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => inner_primitive u v) (hc.intervalIntegrable _ _),
    show u ^ 2 + (1 : ℝ) ^ 2 + 1 = u ^ 2 + 2 by ring]

private theorem outer_integral (a : ℝ) :
    ∫ u in a..1, 2 / ((u ^ 2 + 1) * √(u ^ 2 + 2)) =
      π / 3 - 2 * arctan (a / √(a ^ 2 + 2)) := by
  have hc : Continuous fun u : ℝ => 2 / ((u ^ 2 + 1) * √(u ^ 2 + 2)) := by
    have h1 : Continuous fun u : ℝ => √(u ^ 2 + 2) :=
      continuous_sqrt.comp (by fun_prop)
    have h2 : Continuous fun u : ℝ => u ^ 2 + 1 := by fun_prop
    exact continuous_const.div (h2.mul h1) fun u =>
      mul_ne_zero (show u ^ 2 + 1 ≠ 0 by positivity)
        (sqrt_ne_zero'.2 (by positivity))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => outer_primitive u) (hc.intervalIntegrable _ _),
    show (1 : ℝ) ^ 2 + 2 = 3 by norm_num, one_div, arctan_inv_sqrt_three]
  ring

private theorem face_flux {a : ℝ} (ha : a ≤ 1) :
    flux source (fun p => !₂[p.1, p.2, 1]) (Ioo a 1 ×ˢ Ioo a 1) =
      ∫ u in a..1, ∫ v in a..1, (√(u ^ 2 + v ^ 2 + 1) ^ 3)⁻¹ := by
  have hs : ContDiff ℝ 1 fun p : ℝ × ℝ => (!₂[p.1, p.2, 1] : E3) :=
    smooth3 contDiff_fst contDiff_snd contDiff_const
  have h : ∀ p : ℝ × ℝ, ⟪source !₂[p.1, p.2, 1],
      cross (ru (fun p : ℝ × ℝ => (!₂[p.1, p.2, 1] : E3)) p)
        (rv (fun p : ℝ × ℝ => (!₂[p.1, p.2, 1] : E3)) p)⟫ =
      (√(p.1 ^ 2 + p.2 ^ 2 + 1) ^ 3)⁻¹ := by
    intro p
    have hd := hs.differentiable (by norm_num) p
    have h1 := (patch_velocities hd).1.unique (deriv3 (hasDerivAt_id p.1)
      (hasDerivAt_const p.1 p.2) (hasDerivAt_const p.1 1))
    have h2 := (patch_velocities hd).2.unique (deriv3
      (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2)
      (hasDerivAt_const p.2 1))
    rw [h1, h2, source, norm3, inner3]
    simp [cross]
  have hpos : ∀ u v : ℝ, 0 < u ^ 2 + v ^ 2 + 1 := fun u v => by positivity
  have hc : Continuous fun p : ℝ × ℝ =>
      (√(p.1 ^ 2 + p.2 ^ 2 + 1) ^ 3)⁻¹ := by
    have h1 : Continuous fun p : ℝ × ℝ => √(p.1 ^ 2 + p.2 ^ 2 + 1) :=
      continuous_sqrt.comp (by fun_prop)
    exact (h1.pow 3).inv₀ fun p =>
      pow_ne_zero 3 (sqrt_ne_zero'.2 (hpos p.1 p.2))
  simp only [flux, h]
  rw [over_rectangle hc ha ha]

/-- **Exercise 5.** The flux of `r / ‖r‖³` through a face of a cube, computed
as a double integral. If the charge sits in the centre of a cube with the
edge `2`, one face gets `2π/3`, a sixth of `4π`. If it sits in a corner of a
cube with the edge `1`, each of the three faces that do not contain it gets
`π/6`, a quarter of that. -/
theorem ex_cube_face :
    flux source (fun p => !₂[p.1, p.2, 1]) (Ioo (-1) 1 ×ˢ Ioo (-1) 1) =
      2 * π / 3 ∧
    flux source (fun p => !₂[p.1, p.2, 1]) (Ioo 0 1 ×ˢ Ioo 0 1) =
      π / 6 := by
  constructor
  · rw [face_flux (by norm_num)]
    have h : ∀ u : ℝ, ∫ v in (-1 : ℝ)..1, (√(u ^ 2 + v ^ 2 + 1) ^ 3)⁻¹ =
        2 / ((u ^ 2 + 1) * √(u ^ 2 + 2)) := by
      intro u
      rw [inner_integral, show u ^ 2 + (-1 : ℝ) ^ 2 + 1 = u ^ 2 + 2 by ring]
      ring
    simp only [h]
    rw [outer_integral, show (-1 : ℝ) ^ 2 + 2 = 3 by norm_num, neg_div,
      arctan_neg, one_div, arctan_inv_sqrt_three]
    ring
  · rw [face_flux zero_le_one]
    have h : ∀ u : ℝ, ∫ v in (0 : ℝ)..1, (√(u ^ 2 + v ^ 2 + 1) ^ 3)⁻¹ =
        1 / 2 * (2 / ((u ^ 2 + 1) * √(u ^ 2 + 2))) := by
      intro u
      rw [inner_integral]
      ring
    simp only [h]
    rw [intervalIntegral.integral_const_mul, outer_integral]
    simp
    ring

/-- **Exercise 6.** An oscillator with the mass `m` and the frequency `ω`
moves as `q = a sin ωt`, `p = m q'`. Its energy is constant, and once around
the closed orbit in the plane of `q` and `p` the integral of `p dq` is
`2πE / ω`. -/
theorem ex_oscillator {m ω : ℝ} (a : ℝ) (hm : 0 < m) (hω : 0 < ω) :
    (∀ t, (m * (a * ω * cos (ω * t))) ^ 2 / (2 * m)
      + m * ω ^ 2 * (a * sin (ω * t)) ^ 2 / 2 = m * ω ^ 2 * a ^ 2 / 2) ∧
    lineSecond (fun x : E2 => !₂[x 1, 0])
      (fun t => !₂[a * sin (ω * t), m * (a * ω * cos (ω * t))]) 0
      (2 * π / ω) = 2 * π * (m * ω ^ 2 * a ^ 2 / 2) / ω := by
  constructor
  · intro t
    field_simp
    linear_combination a ^ 2 * sin_sq_add_cos_sq (ω * t)
  · have h1 : ∀ t, HasDerivAt (fun t => a * sin (ω * t))
        (a * (cos (ω * t) * ω)) t := fun t =>
      ((times ω t).sin).const_mul a
    have h2 : ∀ t, HasDerivAt (fun t => m * (a * ω * cos (ω * t)))
        (m * (a * ω * (-sin (ω * t) * ω))) t := fun t =>
      (((times ω t).cos).const_mul (a * ω)).const_mul m
    rw [plane_form _ 0 (2 * π / ω) h1 h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, zero_mul, add_zero]
    rw [show (fun t => m * (a * ω * cos (ω * t)) * (a * (cos (ω * t) * ω)))
        = fun t => m * a ^ 2 * ω ^ 2 * cos (ω * t) ^ 2 by
      funext t; ring, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hω.ne',
      integral_cos_sq, show ω * (2 * π / ω) = 2 * π by field_simp]
    simp
    field_simp

end IntroStokes
