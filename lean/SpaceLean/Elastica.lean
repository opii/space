import SpaceLean.Curves

/-!
# Elastic curves and the pendulum

The calculus of variations of chapter 2 of Pinkall and Gross, for curves in any space with a scalar
product.

* **The first variation** (`Variation`, `first_variation_length`, `first_variation_bending`): for a
  smooth family of curves that starts from a curve of unit speed, with all the terms at the ends.
  Behind it are the change of the length element (`speed_variation`), the commutator of `d/ds` and
  the variation (`arclength_derivative_variation`) and Schwarz's theorem (`dot_prime`).
* **Critical points**: the fundamental lemma for fields of vectors (`fundamental_lemma`), Lagrange's
  multiplier as linear algebra (`perp_inf_perp`, `multiplier`), the straight segments
  (`critical_length`), the free elastic curves (`free_elastica`) and the elastic curves of one
  length with their tension (`elastica`).
* **The pendulum** (`pendulum`, `pendulum_energy`): a curve is elastic exactly when its unit tangent
  moves like the bob of a spherical pendulum, and the tension is the energy. Circles
  (`circle_tension`), plane curves (`plane_pendulum`, `plane_curvature`), and the loop with two
  straight tails (`loop`).
-/

open MeasureTheory Set Filter Topology
open scoped Real RealInnerProductSpace ContDiff

namespace Elastica

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## 1. The first variation (P&G §2.2) -/

/-- **§2.B, the length element of a variation** (P&G Thm. 2.6). Let `v t` be the velocity of the
varied curve at one parameter and `v' = Y'` its rate. The speed changes by `⟨dY/ds, T⟩ |v|`: only
the stretching along the curve counts. -/
theorem speed_variation {v : ℝ → E} {v' : E} {t : ℝ} (hv : HasDerivAt v v' t) (h0 : v t ≠ 0) :
    HasDerivAt (fun u => ‖v u‖) (⟪‖v t‖⁻¹ • v', ‖v t‖⁻¹ • v t⟫ * ‖v t‖) t := by
  have hpos : 0 < ‖v t‖ := norm_pos_iff.mpr h0
  have h2 := (hv.norm_sq).sqrt (pow_pos hpos 2).ne'
  simp only [Real.sqrt_sq (norm_nonneg _)] at h2
  convert h2 using 1
  rw [inner_smul_left, inner_smul_right, real_inner_comm]
  simp only [conj_trivial]
  field_simp

/-- **§2.B, the arclength derivative does not commute with the variation** (P&G Thm. 2.7):
`(dg/ds)˙ = dġ/ds - ⟨dY/ds, T⟩ dg/ds`. Here `w t` is the `x`-derivative of `g` at one point. -/
theorem arclength_derivative_variation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {v : ℝ → E} {v' : E} {w : ℝ → F} {w' : F} {t : ℝ} (hv : HasDerivAt v v' t) (h0 : v t ≠ 0)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun u => ‖v u‖⁻¹ • w u)
      (‖v t‖⁻¹ • w' - ⟪‖v t‖⁻¹ • v', ‖v t‖⁻¹ • v t⟫ • ‖v t‖⁻¹ • w t) t := by
  have hpos : 0 < ‖v t‖ := norm_pos_iff.mpr h0
  refine (((speed_variation hv h0).inv hpos.ne').smul hw).congr_deriv ?_
  simp only [Pi.inv_apply]
  match_scalars <;> field_simp

/-- Differentiation under the integral sign for a family that is `C¹` near `t = 0`. -/
theorem hasDerivAt_integral {F : ℝ → ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hF : ContDiffOn ℝ 1 F.uncurry (Ioo (-ε) ε ×ˢ univ)) {F' : ℝ → ℝ}
    (hF' : ∀ x, HasDerivAt (fun t => F t x) (F' x) 0) (a b : ℝ) :
    HasDerivAt (fun t => ∫ x in a..b, F t x) (∫ x in a..b, F' x) 0 := by
  have hU : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have h := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (a := a) (b := b) hU
    (hF.mono (prod_mono_right (subset_univ _)))).hasDerivAt
  have hopen : IsOpen (Ioo (-ε) ε ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hd : ∀ x, fderiv ℝ (fun t => F t x) 0 =
      (fderiv ℝ F.uncurry (0, x)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
    intro x
    have h1 : HasFDerivAt F.uncurry (fderiv ℝ F.uncurry (0, x)) (0, x) :=
      ((hF.contDiffAt (hopen.mem_nhds ⟨by constructor <;> linarith, trivial⟩)).differentiableAt
        one_ne_zero).hasFDerivAt
    exact (h1.comp (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) x)).fderiv
  have hcont : Continuous fun x => fderiv ℝ (fun t => F t x) 0 := by
    have h2 : ContinuousOn (fderiv ℝ F.uncurry) (Ioo (-ε) ε ×ˢ univ) :=
      hF.continuousOn_fderiv_of_isOpen hopen le_rfl
    have h3 : Continuous fun x : ℝ => fderiv ℝ F.uncurry (0, x) := by
      rw [← continuousOn_univ]
      exact h2.comp (by fun_prop) fun x _ => ⟨by constructor <;> linarith, trivial⟩
    simp only [hd]
    exact h3.clm_comp continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hcont.intervalIntegrable _ _)] at h
  refine h.congr_deriv (intervalIntegral.integral_congr fun x _ => ?_)
  exact (hF' x).hasFDerivAt.fderiv ▸ by simp

section Family

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem family_x {Γ : ℝ → ℝ → F} (h : ContDiff ℝ ∞ Γ.uncurry) (t x : ℝ) :
    HasDerivAt (Γ t) (fderiv ℝ Γ.uncurry (t, x) (0, 1)) x := by
  have h1 : HasFDerivAt Γ.uncurry (fderiv ℝ Γ.uncurry (t, x)) (t, x) :=
    (h.differentiable (by simp) _).hasFDerivAt
  exact h1.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))

theorem family_t {Γ : ℝ → ℝ → F} (h : ContDiff ℝ ∞ Γ.uncurry) (t x : ℝ) :
    HasDerivAt (fun s => Γ s x) (fderiv ℝ Γ.uncurry (t, x) (1, 0)) t := by
  have h1 : HasFDerivAt Γ.uncurry (fderiv ℝ Γ.uncurry (t, x)) (t, x) :=
    (h.differentiable (by simp) _).hasFDerivAt
  exact h1.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem smooth_dir {f : ℝ × ℝ → F} (h : ContDiff ℝ ∞ f) (e : ℝ × ℝ) :
    ContDiff ℝ ∞ fun p => fderiv ℝ f p e :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_dx {Γ : ℝ → ℝ → F} (h : ContDiff ℝ ∞ Γ.uncurry) :
    ContDiff ℝ ∞ (fun t x => deriv (Γ t) x : ℝ → ℝ → F).uncurry := by
  have : (fun t x => deriv (Γ t) x : ℝ → ℝ → F).uncurry = fun p => fderiv ℝ Γ.uncurry p (0, 1) :=
    funext fun p => (family_x h p.1 p.2).deriv
  rw [this]
  exact smooth_dir h _

theorem smooth_dt {Γ : ℝ → ℝ → F} (h : ContDiff ℝ ∞ Γ.uncurry) :
    ContDiff ℝ ∞ (fun t x => deriv (fun s => Γ s x) t : ℝ → ℝ → F).uncurry := by
  have : (fun t x => deriv (fun s => Γ s x) t : ℝ → ℝ → F).uncurry =
      fun p => fderiv ℝ Γ.uncurry p (1, 0) :=
    funext fun p => (family_t h p.1 p.2).deriv
  rw [this]
  exact smooth_dir h _

/-- **§2.A: dot and prime commute** (P&G Thm. 2.2, Schwarz). -/
theorem dot_prime {Γ : ℝ → ℝ → F} (h : ContDiff ℝ ∞ Γ.uncurry) (t x : ℝ) :
    deriv (fun s => deriv (Γ s) x) t = deriv (fun y => deriv (fun s => Γ s y) t) x := by
  have h1 : (fun s => deriv (Γ s) x) = fun s => fderiv ℝ Γ.uncurry (s, x) (0, 1) :=
    funext fun s => (family_x h s x).deriv
  have h2 : (fun y => deriv (fun s => Γ s y) t) = fun y => fderiv ℝ Γ.uncurry (t, y) (1, 0) :=
    funext fun y => (family_t h t y).deriv
  have hsm : ContDiff ℝ ∞ (fderiv ℝ Γ.uncurry) := h.fderiv_right (m := ∞) (by simp)
  have h3 : HasFDerivAt (fderiv ℝ Γ.uncurry) (fderiv ℝ (fderiv ℝ Γ.uncurry) (t, x)) (t, x) :=
    (hsm.differentiable (by simp) _).hasFDerivAt
  have hs := (h.contDiffAt (x := (t, x))).isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  generalize fderiv ℝ (fderiv ℝ Γ.uncurry) (t, x) = D at h3 hs
  generalize fderiv ℝ Γ.uncurry = G at h1 h2 h3
  have h4 : HasDerivAt (fun s => G (s, x)) (D (1, 0)) t :=
    h3.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h5 : HasDerivAt (fun y => G (t, y)) (D (0, 1)) x :=
    h3.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have h6 : HasDerivAt (fun s => G (s, x) (0, 1)) (D (1, 0) (0, 1)) t := by
    simpa using h4.clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))
  have h7 : HasDerivAt (fun y => G (t, y) (1, 0)) (D (0, 1) (1, 0)) x := by
    simpa using h5.clm_apply (hasDerivAt_const x ((1, 0) : ℝ × ℝ))
  rw [h1, h2, h6.deriv, h7.deriv]
  exact hs

end Family

/-! ### The first variation of length and of bending energy -/

section First

variable {Γ : ℝ → ℝ → E} {γ Y : ℝ → E}

/-- The data of a variation (P&G Defs. 2.1–2.4): a family `Γ t` of curves, smooth in both
variables, regular for small `t`, that starts from the unit-speed curve `γ` with the velocity
`Y`. -/
structure Variation (Γ : ℝ → ℝ → E) (γ Y : ℝ → E) : Prop where
  smooth : ContDiff ℝ ∞ Γ.uncurry
  start : Γ 0 = γ
  field : ∀ x, deriv (fun t => Γ t x) 0 = Y x
  unit : ∀ x, ‖deriv γ x‖ = 1
  regular : ∃ ε > 0, ∀ t ∈ Ioo (-ε) ε, ∀ x, deriv (Γ t) x ≠ 0

theorem Variation.velocity (h : Variation Γ γ Y) (x : ℝ) :
    HasDerivAt (fun t => deriv (Γ t) x) (deriv Y x) 0 := by
  have h1 := family_t (smooth_dx h.smooth) 0 x
  have h2 := dot_prime h.smooth 0 x
  rw [funext h.field] at h2
  rw [← h2]
  exact h1.differentiableAt.hasDerivAt

theorem Variation.acceleration (h : Variation Γ γ Y) (x : ℝ) :
    HasDerivAt (fun t => deriv (deriv (Γ t)) x) (deriv (deriv Y) x) 0 := by
  have h1 := family_t (smooth_dx (smooth_dx h.smooth)) 0 x
  have h2 := dot_prime (smooth_dx h.smooth) 0 x
  have h3 : (fun y => deriv (fun s => deriv (Γ s) y) 0) = deriv Y := by
    funext y
    exact (h.velocity y).deriv
  rw [h3] at h2
  rw [← h2]
  exact h1.differentiableAt.hasDerivAt

theorem Variation.smooth_curve (h : Variation Γ γ Y) : ContDiff ℝ ∞ γ := by
  rw [← h.start]
  exact h.smooth.comp (contDiff_const.prodMk contDiff_id)

theorem Variation.smooth_field (h : Variation Γ γ Y) : ContDiff ℝ ∞ Y := by
  have h1 := smooth_dt h.smooth
  have : Y = fun x => (fun t x => deriv (fun s => Γ s x) t : ℝ → ℝ → E).uncurry (0, x) :=
    funext fun x => (h.field x).symm
  rw [this]
  exact h1.comp (contDiff_const.prodMk contDiff_id)

/-- **§2.B, the first variation of length** (P&G Thm. 2.9): the ends count by `⟨Y, T⟩`, the inside
by `-⟨Y, dT/ds⟩`. -/
theorem first_variation_length (h : Variation Γ γ Y) (a b : ℝ) :
    HasDerivAt (fun t => Curves.length (Γ t) a b)
      (⟪Y b, deriv γ b⟫ - ⟪Y a, deriv γ a⟫ - ∫ x in a..b, ⟪Y x, deriv (deriv γ) x⟫) 0 := by
  obtain ⟨ε, hε, hreg⟩ := h.regular
  have h1 := hasDerivAt_integral hε (F := fun t x => ‖deriv (Γ t) x‖)
    (F' := fun x => ⟪deriv Y x, deriv γ x⟫) ?_ ?_ a b
  · refine h1.congr_deriv ?_
    have hYd : ∀ x, HasDerivAt Y (deriv Y x) x := fun x =>
      (h.smooth_field.differentiable (by simp) x).hasDerivAt
    have hγ' : ContDiff ℝ ∞ (deriv γ) :=
      ((contDiff_succ_iff_deriv (n := ∞)).mp h.smooth_curve).2.2
    have hY' : ContDiff ℝ ∞ (deriv Y) :=
      ((contDiff_succ_iff_deriv (n := ∞)).mp h.smooth_field).2.2
    have hγd : ∀ x, HasDerivAt (deriv γ) (deriv (deriv γ) x) x := fun x =>
      (hγ'.differentiable (by simp) x).hasDerivAt
    have hd : ∀ x, HasDerivAt (fun x => ⟪Y x, deriv γ x⟫)
        (⟪Y x, deriv (deriv γ) x⟫ + ⟪deriv Y x, deriv γ x⟫) x := fun x =>
      (hYd x).inner ℝ (hγd x)
    have c1 : Continuous fun x => ⟪Y x, deriv (deriv γ) x⟫ :=
      h.smooth_field.continuous.inner (hγ'.continuous_deriv (by simp))
    have c2 : Continuous fun x => ⟪deriv Y x, deriv γ x⟫ := hY'.continuous.inner hγ'.continuous
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun x _ => hd x) ((c1.add c2).intervalIntegrable _ _)
    rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _)
      (c2.intervalIntegrable _ _)] at h2
    linarith
  · refine ContDiffOn.norm ℝ ((smooth_dx h.smooth).of_le (by simp)).contDiffOn ?_
    rintro ⟨t, x⟩ ⟨ht, -⟩
    exact hreg t ht x
  · intro x
    have h2 := speed_variation (h.velocity x) (hreg 0 (by constructor <;> linarith) x)
    simpa [h.start, h.unit x] using h2

/-- **The gradient of the bending energy** at a curve with the unit tangent `T`, the left side of
the equation of the free elastic curves (P&G Thm. 2.18):
`T''' + 3⟨T', T''⟩ T + (3/2)|T'|² T'`. -/
noncomputable def grad (T : ℝ → E) (x : ℝ) : E :=
  deriv (deriv (deriv T)) x + (3 * ⟪deriv T x, deriv (deriv T) x⟫) • T x +
    (3 / 2 * ‖deriv T x‖ ^ 2) • deriv T x

theorem smooth_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  ((contDiff_succ_iff_deriv (n := ∞)).mp h).2.2

theorem smooth_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    (h : ContDiff ℝ ∞ f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (h.differentiable (by simp) x).hasDerivAt

theorem continuous_grad {T : ℝ → E} (h : ContDiff ℝ ∞ T) : Continuous (grad T) := by
  have h1 := smooth_deriv h
  have h2 := smooth_deriv h1
  have h3 := smooth_deriv h2
  have c0 := h.continuous
  have c1 := h1.continuous
  have c2 := h2.continuous
  have c3 := h3.continuous
  unfold grad
  fun_prop

/-- A curve of constant speed: the acceleration is perpendicular to the velocity. -/
theorem unit_perp {T : ℝ → E} (h : ContDiff ℝ ∞ T) (h1 : ∀ x, ‖T x‖ = 1) (x : ℝ) :
    ⟪T x, deriv T x⟫ = 0 := by
  have h2 := (smooth_hasDerivAt h x).norm_sq
  have h3 : (fun x => ‖T x‖ ^ 2) = fun _ => 1 := by funext y; simp [h1 y]
  rw [h3] at h2
  have := h2.unique (hasDerivAt_const x (1 : ℝ))
  linarith

/-- The derivative of the density of the bending energy (P&G Thm. 2.8), at unit speed. -/
theorem density_variation {v A : ℝ → E} {v' A' : E} (hv : HasDerivAt v v' 0)
    (hA : HasDerivAt A A' 0) (h1 : ‖v 0‖ = 1) (h0 : ⟪v 0, A 0⟫ = 0) :
    HasDerivAt (fun t => (‖v t‖ ^ 2 * ‖A t‖ ^ 2 - ⟪v t, A t⟫ ^ 2) / ‖v t‖ ^ 5)
      (2 * ⟪A', A 0⟫ - 3 * ‖A 0‖ ^ 2 * ⟪v', v 0⟫) 0 := by
  have hne : v 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [h1]; norm_num)
  have e1 := speed_variation hv hne
  have e2 := hv.norm_sq
  have e3 := hA.norm_sq
  have e4 := hv.inner ℝ hA
  have key := ((e2.mul e3).sub (e4.pow 2)).div (e1.pow 5) (by rw [Pi.pow_apply, h1]; norm_num)
  refine key.congr_deriv ?_
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, h1, h0]
  have e5 := real_inner_comm v' (v 0)
  have e6 := real_inner_comm A' (A 0)
  norm_num
  linear_combination ‖A 0‖ ^ 2 * 2 * e5 + 2 * e6

/-- **§2.B, the first variation of the bending energy** (P&G Thm. 2.9), with the terms at the ends:
`[⟨Y', T'⟩ - ⟨Y, T'' + (3/2)|T'|² T⟩] + ∫ ⟨Y, T''' + 3⟨T', T''⟩ T + (3/2)|T'|² T'⟩ ds`. -/
theorem first_variation_bending (h : Variation Γ γ Y) (a b : ℝ) :
    HasDerivAt (fun t => Curves.bending (Γ t) a b)
      ((⟪deriv Y b, deriv (deriv γ) b⟫ - ⟪Y b, deriv (deriv (deriv γ)) b +
          (3 / 2 * ‖deriv (deriv γ) b‖ ^ 2) • deriv γ b⟫) -
        (⟪deriv Y a, deriv (deriv γ) a⟫ - ⟪Y a, deriv (deriv (deriv γ)) a +
          (3 / 2 * ‖deriv (deriv γ) a‖ ^ 2) • deriv γ a⟫) +
        ∫ x in a..b, ⟪Y x, grad (deriv γ) x⟫) 0 := by
  obtain ⟨ε, hε, hreg⟩ := h.regular
  have hsm := smooth_dx h.smooth
  have hsm2 := smooth_dx hsm
  have hγ := h.smooth_curve
  have hT := smooth_deriv hγ
  have hT1 := smooth_deriv hT
  have hT2 := smooth_deriv hT1
  have hY := h.smooth_field
  have hY1 := smooth_deriv hY
  have hY2 := smooth_deriv hY1
  have hperp : ∀ x, ⟪deriv γ x, deriv (deriv γ) x⟫ = 0 := unit_perp hT h.unit
  -- the bending energy by the formula for the curvature
  have hform : ∀ t ∈ Ioo (-ε) ε, Curves.bending (Γ t) a b = 1 / 2 * ∫ x in a..b,
      (‖deriv (Γ t) x‖ ^ 2 * ‖deriv (deriv (Γ t)) x‖ ^ 2 -
        ⟪deriv (Γ t) x, deriv (deriv (Γ t)) x⟫ ^ 2) / ‖deriv (Γ t) x‖ ^ 5 := by
    intro t ht
    have hr : Curves.Regular (Γ t) := ⟨(h.smooth.comp (contDiff_const.prodMk contDiff_id) :
      ContDiff ℝ ∞ fun x => Γ.uncurry (t, x)).of_le (by simp), hreg t ht⟩
    rw [Curves.bending]
    congr 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hpos := hr.speed_pos x
    have hcs := real_inner_mul_inner_self_le (deriv (Γ t) x) (deriv (deriv (Γ t)) x)
    simp only [real_inner_self_eq_norm_sq] at hcs
    rw [Curves.curvature_formula hr, div_pow, Real.sq_sqrt (by nlinarith)]
    field_simp
  have h1 := hasDerivAt_integral hε (F := fun t x => (‖deriv (Γ t) x‖ ^ 2 *
      ‖deriv (deriv (Γ t)) x‖ ^ 2 - ⟪deriv (Γ t) x, deriv (deriv (Γ t)) x⟫ ^ 2) /
        ‖deriv (Γ t) x‖ ^ 5)
    (F' := fun x => 2 * ⟪deriv (deriv Y) x, deriv (deriv γ) x⟫ -
      3 * ‖deriv (deriv γ) x‖ ^ 2 * ⟪deriv Y x, deriv γ x⟫) ?_ ?_ a b
  · have h2 : HasDerivAt (fun t => Curves.bending (Γ t) a b) (1 / 2 * ∫ x in a..b,
        (2 * ⟪deriv (deriv Y) x, deriv (deriv γ) x⟫ -
          3 * ‖deriv (deriv γ) x‖ ^ 2 * ⟪deriv Y x, deriv γ x⟫)) 0 :=
      (h1.const_mul (1 / 2)).congr_of_eventuallyEq
        (eventually_of_mem (Ioo_mem_nhds (by linarith) hε) hform)
    refine h2.congr_deriv ?_
    -- integration by parts
    have hd : ∀ x, HasDerivAt (fun x => ⟪deriv Y x, deriv (deriv γ) x⟫ -
        ⟪Y x, deriv (deriv (deriv γ)) x + (3 / 2 * ‖deriv (deriv γ) x‖ ^ 2) • deriv γ x⟫)
        (1 / 2 * (2 * ⟪deriv (deriv Y) x, deriv (deriv γ) x⟫ -
          3 * ‖deriv (deriv γ) x‖ ^ 2 * ⟪deriv Y x, deriv γ x⟫) - ⟪Y x, grad (deriv γ) x⟫) x := by
      intro x
      have e1 := (smooth_hasDerivAt hY1 x).inner ℝ (smooth_hasDerivAt hT1 x)
      have e2 := (((smooth_hasDerivAt hT1 x).norm_sq).const_mul (3 / 2 : ℝ)).smul
        (smooth_hasDerivAt hT x)
      have e3 := (smooth_hasDerivAt hY x).inner ℝ ((smooth_hasDerivAt hT2 x).add e2)
      refine (e1.sub e3).congr_deriv ?_
      simp only [grad, inner_add_right, inner_smul_right, Pi.add_apply, Pi.smul_apply']
      ring
    have hcF : Continuous fun x => 1 / 2 * (2 * ⟪deriv (deriv Y) x, deriv (deriv γ) x⟫ -
        3 * ‖deriv (deriv γ) x‖ ^ 2 * ⟪deriv Y x, deriv γ x⟫) := by
      have c0 := hT.continuous
      have c1 := hT1.continuous
      have c2 := hY1.continuous
      have c3 := hY2.continuous
      fun_prop
    have hcG : Continuous fun x => ⟪Y x, grad (deriv γ) x⟫ :=
      hY.continuous.inner (continuous_grad hT)
    have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun x _ => hd x) ((hcF.sub hcG).intervalIntegrable _ _)
    rw [intervalIntegral.integral_sub (hcF.intervalIntegrable _ _)
      (hcG.intervalIntegrable _ _), intervalIntegral.integral_const_mul] at h3
    linarith
  · have hr0 : ∀ p ∈ Ioo (-ε) ε ×ˢ (univ : Set ℝ),
        (fun t x => deriv (Γ t) x : ℝ → ℝ → E).uncurry p ≠ 0 := fun p hp => hreg p.1 hp.1 p.2
    have s1 := (hsm.of_le (m := 1) (by simp)).contDiffOn (s := Ioo (-ε) ε ×ˢ (univ : Set ℝ))
    have s2 := (hsm2.of_le (m := 1) (by simp)).contDiffOn (s := Ioo (-ε) ε ×ˢ (univ : Set ℝ))
    exact (((s1.norm_sq ℝ).mul (s2.norm_sq ℝ)).sub ((s1.inner ℝ s2).pow 2)).div
      ((s1.norm ℝ hr0).pow 5) fun p hp => pow_ne_zero 5 (norm_ne_zero_iff.mpr (hr0 p hp))
  · intro x
    have h2 := density_variation (h.velocity x) (h.acceleration x) (by rw [h.start, h.unit])
      (by rw [h.start, hperp])
    simpa only [h.start] using h2

end First

/-! ## 2. Critical points, the fundamental lemma and Lagrange's multiplier (P&G §2.3–2.4) -/

/-- **§2.C, the fundamental lemma** (P&G Thm. 2.15) for fields of vectors: a continuous field that
is orthogonal to every smooth field with support inside `(a, b)` vanishes on `[a, b]`. -/
theorem fundamental_lemma [CompleteSpace E] {G : ℝ → E} (hG : Continuous G) {a b : ℝ} (hab : a < b)
    (h : ∀ Y : ℝ → E, ContDiff ℝ ∞ Y → tsupport Y ⊆ Ioo a b → ∫ x in a..b, ⟪Y x, G x⟫ = 0) :
    ∀ x ∈ Icc a b, G x = 0 := by
  have hae := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (U := Ioo a b)
    (μ := volume) (f := G) (hG.locallyIntegrable.locallyIntegrableOn _) (fun g hg hgs hgt => by
      have hint : Integrable fun x => g x • G x :=
        (hg.continuous.smul hG).integrable_of_hasCompactSupport hgs.smul_right
      refine ext_inner_left ℝ fun e => ?_
      rw [inner_zero_right, ← integral_inner hint e]
      have h1 := h (fun x => g x • e) (hg.smul contDiff_const)
        ((tsupport_smul_subset_left g _).trans hgt)
      rw [intervalIntegral.integral_of_le hab.le] at h1
      rw [← h1, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Ioc a b
      · simp only [indicator_of_mem hx, inner_smul_left, inner_smul_right, conj_trivial]
      · have : g x = 0 := by
          by_contra h0
          exact hx (Ioo_subset_Ioc_self (hgt (subset_tsupport _ h0)))
        simp [indicator_of_notMem hx, this])
  have hEq : EqOn G (fun _ => 0) (Ioo a b) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_Ioo hG.continuousOn
      continuousOn_const
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact hae
  have hcl : EqOn G (fun _ => 0) (closure (Ioo a b)) := hEq.closure hG continuous_const
  rw [closure_Ioo hab.ne] at hcl
  exact hcl

/-- **§2.D, Lagrange's multiplier is linear algebra** (P&G Thm. 2.21). In a space with a scalar
product, complete or not, let nothing but `0` be orthogonal to all of `V`, and let `U` have finite
dimension. Then `(Uᗮ ∩ V)ᗮ = U`. -/
theorem perp_inf_perp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U V : Submodule ℝ H) [FiniteDimensional ℝ U] (hV : Vᗮ = ⊥) : (Uᗮ ⊓ V)ᗮ = U := by
  refine le_antisymm (fun x hx => ?_) (fun u hu => ?_)
  · -- as functionals on `V`, `⟨x, ·⟩` is a combination of the `⟨uᵢ, ·⟩`
    let b := Module.finBasis ℝ U
    let L : Fin (Module.finrank ℝ U) → V →ₗ[ℝ] ℝ := fun i =>
      ((innerSL ℝ (b i : H) : H →L[ℝ] ℝ) : H →ₗ[ℝ] ℝ).comp V.subtype
    let K : V →ₗ[ℝ] ℝ := ((innerSL ℝ x : H →L[ℝ] ℝ) : H →ₗ[ℝ] ℝ).comp V.subtype
    have hker : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := by
      intro v hv
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hv ⊢
      have hvU : (v : H) ∈ Uᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        have hsum := congrArg (Subtype.val) (b.sum_repr ⟨u, hu⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at hsum
        rw [← hsum, sum_inner]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [inner_smul_left]
        have : ⟪(b i : H), (v : H)⟫ = 0 := hv i
        rw [this, mul_zero]
      have := (Submodule.mem_orthogonal _ _).mp hx v ⟨hvU, v.2⟩
      change ⟪x, (v : H)⟫ = 0
      rw [real_inner_comm]; exact this
    have hspan := mem_span_of_iInf_ker_le_ker hker
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
    have hzero : x - ∑ i, c i • (b i : H) ∈ Vᗮ := by
      rw [Submodule.mem_orthogonal']
      intro v hv
      have h1 := LinearMap.congr_fun hc ⟨v, hv⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h1
      rw [inner_sub_left, sum_inner, sub_eq_zero]
      have h2 : ⟪x, v⟫ = K ⟨v, hv⟩ := rfl
      rw [h2, ← h1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left]; rfl
    rw [hV, Submodule.mem_bot, sub_eq_zero] at hzero
    rw [hzero]
    exact U.sum_mem fun i _ => U.smul_mem _ (b i).2
  · rw [Submodule.mem_orthogonal]
    intro v hv
    exact (Submodule.mem_orthogonal' _ _).mp hv.1 u hu

/-- **§2.D, the multiplier theorem for two integrals** (P&G Thm. 2.20): if every push `Y` with
support inside `(a, b)` that does not change the constraint to the first order does not change the
functional either, then the gradients are proportional. -/
theorem multiplier [CompleteSpace E] {G H : ℝ → E} (hG : Continuous G) (hH : Continuous H)
    {a b : ℝ} (hab : a < b) :
    (∀ Y : ℝ → E, ContDiff ℝ ∞ Y → tsupport Y ⊆ Ioo a b → ∫ x in a..b, ⟪Y x, H x⟫ = 0 →
      ∫ x in a..b, ⟪Y x, G x⟫ = 0) ↔ ∃ l : ℝ, ∀ x ∈ Icc a b, G x = l • H x := by
  constructor
  · intro h
    -- the space of the admissible pushes
    let V : Submodule ℝ (ℝ → E) :=
      { carrier := {Y | ContDiff ℝ ∞ Y ∧ tsupport Y ⊆ Ioo a b}
        add_mem' := fun {Y Z} hY hZ => ⟨hY.1.add hZ.1, (tsupport_add Y Z).trans
          (union_subset hY.2 hZ.2)⟩
        zero_mem' := ⟨contDiff_const, by simp⟩
        smul_mem' := fun c Y hY => ⟨contDiff_const.smul hY.1,
          (closure_mono fun x hx => by
            simp only [Function.mem_support, Pi.smul_apply] at hx ⊢
            exact fun h0 => hx (by rw [h0, smul_zero])).trans hY.2⟩ }
    have hI : ∀ {K : ℝ → E}, Continuous K → ∀ Y ∈ V,
        IntervalIntegrable (fun x => ⟪Y x, K x⟫) volume a b := fun hK Y hY =>
      (hY.1.continuous.inner hK).intervalIntegrable _ _
    let Φ : ∀ K : ℝ → E, Continuous K → V →ₗ[ℝ] ℝ := fun K hK =>
      { toFun := fun Y => ∫ x in a..b, ⟪(Y : ℝ → E) x, K x⟫
        map_add' := fun Y Z => by
          simp only [Submodule.coe_add, Pi.add_apply, inner_add_left]
          exact intervalIntegral.integral_add (hI hK Y Y.2) (hI hK Z Z.2)
        map_smul' := fun c Y => by
          simp only [Submodule.coe_smul, Pi.smul_apply, inner_smul_left, conj_trivial,
            RingHom.id_apply, smul_eq_mul]
          exact intervalIntegral.integral_const_mul _ _ }
    have hker : ⨅ _ : Unit, LinearMap.ker (Φ H hH) ≤ LinearMap.ker (Φ G hG) := by
      intro Y hY
      simp only [iInf_const, LinearMap.mem_ker] at hY ⊢
      exact h Y Y.2.1 Y.2.2 hY
    have hspan := mem_span_of_iInf_ker_le_ker hker
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
    simp only [Finset.univ_unique, Finset.sum_singleton] at hc
    refine ⟨c default, fun x hx => ?_⟩
    have := fundamental_lemma (G := fun x => G x - c default • H x)
      (hG.sub (hH.const_smul _)) hab (fun Y hY hYs => by
        have h1 := LinearMap.congr_fun hc ⟨Y, hY, hYs⟩
        have h2 : c default * ∫ x in a..b, ⟪Y x, H x⟫ = ∫ x in a..b, ⟪Y x, G x⟫ := h1
        simp only [inner_sub_right, inner_smul_right]
        rw [intervalIntegral.integral_sub (hI hG Y ⟨hY, hYs⟩)
          ((hI hH Y ⟨hY, hYs⟩).const_mul _), intervalIntegral.integral_const_mul, h2, sub_self])
      x hx
    exact sub_eq_zero.mp this
  · rintro ⟨l, hl⟩ Y - - h0
    have : ∫ x in a..b, ⟪Y x, G x⟫ = ∫ x in a..b, l * ⟪Y x, H x⟫ := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab.le] at hx
      simp only [hl x hx, inner_smul_right]
    rw [this, intervalIntegral.integral_const_mul, h0, mul_zero]

/-! ## 3. Elastic curves (P&G Thms. 2.16, 2.18 and 2.23) -/

/-- Pushing a curve of unit speed by a field with support inside `(a, b)` gives a variation. -/
theorem push {γ Y : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (h1 : ∀ x, ‖deriv γ x‖ = 1)
    (hY : ContDiff ℝ ∞ Y) {a b : ℝ} (hs : tsupport Y ⊆ Ioo a b) :
    Variation (fun t x => γ x + t • Y x) γ Y := by
  have hcs : HasCompactSupport Y :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport Y) (hs.trans Ioo_subset_Icc_self)
  obtain ⟨M, hM⟩ := (hcs.deriv).exists_bound_of_continuous (smooth_deriv hY).continuous
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hd : ∀ (t : ℝ) x, deriv (fun x => γ x + t • Y x) x = deriv γ x + t • deriv Y x := fun t x =>
    ((smooth_hasDerivAt hγ x).fun_add ((smooth_hasDerivAt hY x).fun_const_smul t)).deriv
  refine ⟨?_, by simp, fun x => ?_, h1, (M + 1)⁻¹, by positivity, fun t ht x h0 => ?_⟩
  · exact (hγ.comp contDiff_snd).add (contDiff_fst.smul (hY.comp contDiff_snd))
  · have : HasDerivAt (fun t : ℝ => γ x + t • Y x) (0 + (1 : ℝ) • Y x) 0 :=
      (hasDerivAt_const _ _).add ((hasDerivAt_id (0 : ℝ)).smul_const (Y x))
    simpa using this.deriv
  · rw [hd] at h0
    have h2 : ‖deriv γ x‖ = ‖t • deriv Y x‖ := by
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    rw [h1, norm_smul, Real.norm_eq_abs] at h2
    have h3 : |t| < (M + 1)⁻¹ := abs_lt.mpr ⟨ht.1, ht.2⟩
    have h4 : |t| * ‖deriv Y x‖ ≤ |t| * M := by gcongr; exact hM x
    have h5 : |t| * (M + 1) < 1 := by
      rwa [← lt_div_iff₀ (by positivity), one_div]
    nlinarith [abs_nonneg t]

/-- A field with support inside `(a, b)` and its derivative vanish at the ends. -/
theorem ends {Y : ℝ → E} {a b : ℝ} (hs : tsupport Y ⊆ Ioo a b) :
    Y a = 0 ∧ Y b = 0 ∧ deriv Y a = 0 ∧ deriv Y b = 0 := by
  have h : ∀ x, x ∉ Ioo a b → Y x = 0 ∧ deriv Y x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport fun h => hx (hs h),
      image_eq_zero_of_notMem_tsupport fun h => hx (hs (tsupport_deriv_subset h))⟩
  exact ⟨(h a (by simp)).1, (h b (by simp)).1, (h a (by simp)).2, (h b (by simp)).2⟩

/-- **§2.C, the critical points of length are the straight segments** (P&G Thm. 2.16). -/
theorem critical_length [CompleteSpace E] {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (h1 : ∀ x, ‖deriv γ x‖ = 1) {a b : ℝ} (hab : a < b) :
    (∀ (Γ : ℝ → ℝ → E) (Y : ℝ → E), Variation Γ γ Y → tsupport Y ⊆ Ioo a b →
      HasDerivAt (fun t => Curves.length (Γ t) a b) 0 0) ↔
      ∀ x ∈ Icc a b, γ x = γ a + (x - a) • deriv γ a := by
  have hT := smooth_deriv hγ
  constructor
  · intro h
    have h0 := fundamental_lemma (smooth_deriv hT).continuous hab (fun Y hY hs => by
      have e1 := first_variation_length (push hγ h1 hY hs) a b
      have e2 := h _ Y (push hγ h1 hY hs) hs
      obtain ⟨ya, yb, -, -⟩ := ends hs
      have := e1.unique e2
      rw [ya, yb, inner_zero_left, inner_zero_left] at this
      linarith)
    have hTc : ∀ x ∈ Icc a b, deriv γ x = deriv γ a :=
      constant_of_has_deriv_right_zero hT.continuous.continuousOn fun x hx => by
        have := (smooth_hasDerivAt hT x).hasDerivWithinAt (s := Ici x)
        rwa [h0 x (Ico_subset_Icc_self hx)] at this
    have hc : ∀ x ∈ Icc a b, γ x - (x - a) • deriv γ a = γ a - (a - a) • deriv γ a :=
      constant_of_has_deriv_right_zero (by have := hγ.continuous; fun_prop) fun x hx => by
        have e := (smooth_hasDerivAt hγ x).sub
          (((hasDerivAt_id x).sub_const a).smul_const (deriv γ a))
        rw [hTc x (Ico_subset_Icc_self hx), one_smul, sub_self] at e
        exact e.hasDerivWithinAt
    intro x hx
    have := hc x hx
    rw [sub_self, zero_smul, sub_zero, sub_eq_iff_eq_add] at this
    exact this
  · intro h Γ Y hV hs
    refine (first_variation_length hV a b).congr_deriv ?_
    obtain ⟨ya, yb, -, -⟩ := ends hs
    have hin : ∀ x ∈ Ioo a b, deriv (deriv γ) x = 0 := by
      intro x hx
      have e1 : ∀ᶠ y in 𝓝 x, γ y = γ a + (y - a) • deriv γ a :=
        eventually_of_mem (Icc_mem_nhds hx.1 hx.2) h
      have e2 : ∀ᶠ y in 𝓝 x, deriv γ y = deriv γ a := by
        filter_upwards [e1.eventually_nhds] with y hy
        rw [EventuallyEq.deriv_eq hy]
        have := (((hasDerivAt_id y).sub_const a).smul_const (deriv γ a)).const_add (γ a)
        simpa using this.deriv
      rw [EventuallyEq.deriv_eq e2]
      simp
    have : ∫ x in a..b, ⟪Y x, deriv (deriv γ) x⟫ = ∫ _ in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab.le] at hx
      by_cases hx' : x ∈ Ioo a b
      · simp only [hin x hx', inner_zero_right]
      · have : Y x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx' (hs h)
        simp only [this, inner_zero_left]
    rw [this, ya, yb]
    simp

/-- **§2.C, free elastic curves** (P&G Thm. 2.18): the critical points of the bending energy are
the solutions of `T''' + 3⟨T', T''⟩ T + (3/2)|T'|² T' = 0`. -/
theorem free_elastica [CompleteSpace E] {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (h1 : ∀ x, ‖deriv γ x‖ = 1) {a b : ℝ} (hab : a < b) :
    (∀ (Γ : ℝ → ℝ → E) (Y : ℝ → E), Variation Γ γ Y → tsupport Y ⊆ Ioo a b →
      HasDerivAt (fun t => Curves.bending (Γ t) a b) 0 0) ↔
      ∀ x ∈ Icc a b, grad (deriv γ) x = 0 := by
  have hT := smooth_deriv hγ
  have key : ∀ (Γ : ℝ → ℝ → E) (Y : ℝ → E), Variation Γ γ Y → tsupport Y ⊆ Ioo a b →
      HasDerivAt (fun t => Curves.bending (Γ t) a b)
        (∫ x in a..b, ⟪Y x, grad (deriv γ) x⟫) 0 := by
    intro Γ Y hV hs
    refine (first_variation_bending hV a b).congr_deriv ?_
    obtain ⟨ya, yb, ya', yb'⟩ := ends hs
    simp [ya, yb, ya', yb']
  constructor
  · intro h
    exact fundamental_lemma (continuous_grad hT) hab fun Y hY hs =>
      (key _ Y (push hγ h1 hY hs) hs).unique (h _ Y (push hγ h1 hY hs) hs)
  · intro h Γ Y hV hs
    refine (key Γ Y hV hs).congr_deriv ?_
    have : ∫ x in a..b, ⟪Y x, grad (deriv γ) x⟫ = ∫ _ in a..b, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le hab.le] at hx
      simp only [h x hx, inner_zero_right]
    rw [this]; simp

/-- **§2.D, torsion-free elastic curves** (P&G Def. 2.22 and Thm. 2.23). A curve is a critical point
of the bending energy among the curves of one length exactly when a constant `l`, the tension,
satisfies `T''' + 3⟨T', T''⟩ T + (3/2)|T'|² T' = l T'`. -/
theorem elastica [CompleteSpace E] {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ)
    (h1 : ∀ x, ‖deriv γ x‖ = 1) {a b : ℝ} (hab : a < b) :
    (∀ (Γ : ℝ → ℝ → E) (Y : ℝ → E), Variation Γ γ Y → tsupport Y ⊆ Ioo a b →
      HasDerivAt (fun t => Curves.length (Γ t) a b) 0 0 →
        HasDerivAt (fun t => Curves.bending (Γ t) a b) 0 0) ↔
      ∃ l : ℝ, ∀ x ∈ Icc a b, grad (deriv γ) x = l • deriv (deriv γ) x := by
  have hT := smooth_deriv hγ
  have kB : ∀ (Γ : ℝ → ℝ → E) (Y : ℝ → E), Variation Γ γ Y → tsupport Y ⊆ Ioo a b →
      HasDerivAt (fun t => Curves.bending (Γ t) a b)
        (∫ x in a..b, ⟪Y x, grad (deriv γ) x⟫) 0 := by
    intro Γ Y hV hs
    refine (first_variation_bending hV a b).congr_deriv ?_
    obtain ⟨ya, yb, ya', yb'⟩ := ends hs
    simp [ya, yb, ya', yb']
  have kL : ∀ (Γ : ℝ → ℝ → E) (Y : ℝ → E), Variation Γ γ Y → tsupport Y ⊆ Ioo a b →
      HasDerivAt (fun t => Curves.length (Γ t) a b)
        (-∫ x in a..b, ⟪Y x, deriv (deriv γ) x⟫) 0 := by
    intro Γ Y hV hs
    refine (first_variation_length hV a b).congr_deriv ?_
    obtain ⟨ya, yb, -, -⟩ := ends hs
    simp [ya, yb]
  rw [← multiplier (continuous_grad hT) (smooth_deriv hT).continuous hab]
  constructor
  · intro h Y hY hs h0
    have hV := push hγ h1 hY hs
    refine (kB _ Y hV hs).unique (h _ Y hV hs ?_)
    exact (kL _ Y hV hs).congr_deriv (by rw [h0, neg_zero])
  · intro h Γ Y hV hs h0
    refine (kB Γ Y hV hs).congr_deriv (h Y hV.smooth_field hs ?_)
    have := (kL Γ Y hV hs).unique h0
    linarith

/-! ## 4. The tangent is a pendulum (P&G Thm. 2.24) -/

/-- What `|T| = 1` says about the derivatives of `T`. -/
theorem unit_second {T : ℝ → E} (h : ContDiff ℝ ∞ T) (h1 : ∀ x, ‖T x‖ = 1) (x : ℝ) :
    ⟪T x, deriv (deriv T) x⟫ = -‖deriv T x‖ ^ 2 := by
  have e1 := (smooth_hasDerivAt h x).inner ℝ (smooth_hasDerivAt (smooth_deriv h) x)
  have h3 : (fun t => ⟪T t, deriv T t⟫) = fun _ => 0 := funext (unit_perp h h1)
  rw [h3] at e1
  have e2 := e1.unique (hasDerivAt_const x (0 : ℝ))
  rw [real_inner_self_eq_norm_sq] at e2
  linarith

/-- The vector `T'' + (3/2)|T'|² T - l T`, the force in the wire: its derivative is the left side of
the equation of the elastic curves. -/
noncomputable def force (T : ℝ → E) (l x : ℝ) : E :=
  deriv (deriv T) x + (3 / 2 * ‖deriv T x‖ ^ 2) • T x - l • T x

theorem hasDerivAt_force {T : ℝ → E} (h : ContDiff ℝ ∞ T) (l x : ℝ) :
    HasDerivAt (force T l) (grad T x - l • deriv T x) x := by
  have h1 := smooth_deriv h
  have h2 := smooth_deriv h1
  have e := ((smooth_hasDerivAt h2 x).add ((((smooth_hasDerivAt h1 x).norm_sq).const_mul
    (3 / 2 : ℝ)).smul (smooth_hasDerivAt h x))).sub ((smooth_hasDerivAt h x).const_smul l)
  refine e.congr_deriv ?_
  simp only [grad]
  match_scalars <;> ring

/-- **§2.E, the pendulum hidden in every elastic curve** (P&G Thm. 2.24). A curve with the unit
tangent `T` is elastic with the tension `l` exactly when for one constant vector `g`
`T'' - ⟨T'', T⟩ T = g - ⟨g, T⟩ T`, Newton's law of a bob on the unit sphere in the gravity `g`, and
`l = ½|T'|² - ⟨g, T⟩` is its energy. -/
theorem pendulum {T : ℝ → E} (h : ContDiff ℝ ∞ T) (h1 : ∀ x, ‖T x‖ = 1) {a b : ℝ} (hab : a < b)
    (l : ℝ) : (∀ x ∈ Icc a b, grad T x = l • deriv T x) ↔
      ∃ g : E, ∀ x ∈ Icc a b,
        deriv (deriv T) x - ⟪deriv (deriv T) x, T x⟫ • T x = g - ⟪g, T x⟫ • T x ∧
          l = 1 / 2 * ‖deriv T x‖ ^ 2 - ⟪g, T x⟫ := by
  have hu := unit_second h h1
  have hu' : ∀ x, ⟪deriv (deriv T) x, T x⟫ = -‖deriv T x‖ ^ 2 := fun x => by
    rw [real_inner_comm]; exact hu x
  have hTT : ∀ x, ⟪T x, T x⟫ = 1 := fun x => by rw [real_inner_self_eq_norm_sq, h1]; norm_num
  constructor
  · intro hE
    refine ⟨force T l a, fun x hx => ?_⟩
    have hconst : force T l x = force T l a :=
      constant_of_has_deriv_right_zero
        (fun x _ => (hasDerivAt_force h l x).continuousAt.continuousWithinAt) (fun x hx => by
          have := (hasDerivAt_force h l x).hasDerivWithinAt (s := Ici x)
          rwa [hE x (Ico_subset_Icc_self hx), sub_self] at this) x hx
    rw [← hconst]
    have hin : ⟪force T l x, T x⟫ = 1 / 2 * ‖deriv T x‖ ^ 2 - l := by
      rw [force, inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left, hTT, hu' x]
      simp only [conj_trivial]
      ring
    refine ⟨?_, by rw [hin]; ring⟩
    rw [hin, hu' x, force]
    module
  · rintro ⟨g, hg⟩ x hx
    have hconst : ∀ y ∈ Icc a b, force T l y = g := by
      intro y hy
      obtain ⟨e1, e2⟩ := hg y hy
      rw [hu' y] at e1
      have e3 : deriv (deriv T) y = g - ⟪g, T y⟫ • T y - ‖deriv T y‖ ^ 2 • T y := by
        rw [← e1]; module
      rw [force, e3, e2]
      module
    have e1 := (hasDerivAt_force h l x).hasDerivWithinAt (s := Icc a b)
    have e2 : HasDerivWithinAt (force T l) 0 (Icc a b) x :=
      (hasDerivWithinAt_const x _ g).congr hconst (hconst x hx)
    have := (uniqueDiffOn_Icc hab x hx).eq_deriv _ e1 e2
    exact sub_eq_zero.mp this

/-- The energy of the pendulum does not change along the curve. -/
theorem pendulum_energy {T : ℝ → E} (h : ContDiff ℝ ∞ T) (h1 : ∀ x, ‖T x‖ = 1) {g : E} {x : ℝ}
    (hN : deriv (deriv T) x - ⟪deriv (deriv T) x, T x⟫ • T x = g - ⟪g, T x⟫ • T x) :
    HasDerivAt (fun x => 1 / 2 * ‖deriv T x‖ ^ 2 - ⟪g, T x⟫) 0 x := by
  have e1 := ((smooth_hasDerivAt (smooth_deriv h) x).norm_sq).const_mul (1 / 2 : ℝ)
  have e2 := (hasDerivAt_const x g).inner ℝ (smooth_hasDerivAt h x)
  refine (e1.sub e2).congr_deriv ?_
  have hp := unit_perp h h1 x
  have e3 := congrArg (fun v => ⟪v, deriv T x⟫) hN
  simp only [inner_sub_left, inner_smul_left, hp, mul_zero, sub_zero] at e3
  rw [real_inner_comm] at e3
  simp only [inner_zero_left, add_zero]
  linarith

/-- **§2.D, circles are elastic**: a curve of constant curvature vector length `1/r` that satisfies
`T'' = -T/r²` has the tension `1/(2r²)`. -/
theorem circle_tension {T : ℝ → E} (h : ContDiff ℝ ∞ T) (h1 : ∀ x, ‖T x‖ = 1) {r : ℝ} (hr : 0 < r)
    (hT : ∀ x, deriv (deriv T) x = -(1 / r ^ 2) • T x) (x : ℝ) :
    ‖deriv T x‖ = 1 / r ∧ grad T x = (1 / (2 * r ^ 2)) • deriv T x := by
  have hk : ‖deriv T x‖ ^ 2 = 1 / r ^ 2 := by
    have := unit_second h h1 x
    rw [hT x, inner_smul_right, real_inner_self_eq_norm_sq, h1] at this
    linarith
  constructor
  · have : (0 : ℝ) ≤ 1 / r := by positivity
    rw [← abs_of_nonneg (norm_nonneg (deriv T x)), ← abs_of_nonneg this]
    exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (by rw [hk]; field_simp)
  · have h3 : deriv (deriv (deriv T)) x = -(1 / r ^ 2) • deriv T x := by
      rw [show deriv (deriv T) = fun x => -(1 / r ^ 2) • T x from funext hT]
      exact ((smooth_hasDerivAt h x).const_smul _).deriv
    have h4 : ⟪deriv T x, deriv (deriv T) x⟫ = 0 := by
      rw [hT x, inner_smul_right, real_inner_comm, unit_perp h h1, mul_zero]
    rw [grad, h3, h4, hk]
    match_scalars <;> field_simp <;> ring

/-! ## 5. Elastic curves of the plane -/

/-- **§2.E, in the plane**: with `T = (cos θ, sin θ)`, `θ'' = -g sin θ` and the energy
`l = ½θ'² - g cos θ`, the signed curvature `κ = θ'` solves `κ'' + ½κ³ - lκ = 0`. -/
theorem plane_curvature {θ κ : ℝ → ℝ} {g l : ℝ} (hθ : ∀ s, HasDerivAt θ (κ s) s)
    (hκ : ∀ s, HasDerivAt κ (-g * Real.sin (θ s)) s)
    (hl : ∀ s, l = 1 / 2 * κ s ^ 2 - g * Real.cos (θ s)) (s : ℝ) :
    HasDerivAt (deriv κ) (l * κ s - 1 / 2 * κ s ^ 3) s := by
  rw [show deriv κ = fun s => -g * Real.sin (θ s) from funext fun s => (hκ s).deriv]
  refine (((hθ s).sin).const_mul (-g)).congr_deriv ?_
  rw [hl s]
  ring

/-- The planar pendulum is the pendulum of `T = e^{iθ}` in the plane of complex numbers, with the
gravity `g` along the first axis. -/
theorem plane_pendulum {θ κ : ℝ → ℝ} {g q : ℝ} {s : ℝ} (hθ : ∀ s, HasDerivAt θ (κ s) s)
    (hκ : HasDerivAt κ q s) :
    let T : ℝ → ℂ := fun s => Complex.exp (θ s * Complex.I)
    (deriv (deriv T) s - ⟪deriv (deriv T) s, T s⟫ • T s = (g : ℂ) - ⟪(g : ℂ), T s⟫ • T s ↔
      q = -g * Real.sin (θ s)) ∧ ∀ s, deriv T s = (κ s * Complex.I) * T s := by
  intro T
  have hT : ∀ s, HasDerivAt T ((κ s * Complex.I) * T s) s := fun s => by
    refine (((hθ s).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
    simp only [T]; ring
  have hd : deriv T = fun s => (κ s * Complex.I) * T s := funext fun s => (hT s).deriv
  have hdd : deriv (deriv T) s = (q * Complex.I - κ s ^ 2) * T s := by
    rw [hd]
    refine (((hκ.ofReal_comp.mul_const Complex.I).mul (hT s))).deriv.trans ?_
    linear_combination (κ s : ℂ) ^ 2 * T s * Complex.I_sq
  refine ⟨?_, fun s => (hT s).deriv⟩
  rw [hdd]
  have hexp : T s = Real.cos (θ s) + Real.sin (θ s) * Complex.I := by
    simp only [T]; rw [Complex.exp_mul_I]; push_cast; ring
  have hsc := Real.sin_sq_add_cos_sq (θ s)
  have key : ∀ A B c z : ℝ, z ^ 2 + c ^ 2 = 1 →
      ((A : ℂ) * Complex.I - B ^ 2) * (c + z * Complex.I) - ⟪((A : ℂ) * Complex.I - B ^ 2) *
        (c + z * Complex.I), (c + z * Complex.I : ℂ)⟫ • (c + z * Complex.I : ℂ) =
          ((-(A * z) : ℝ) : ℂ) + ((A * c : ℝ) : ℂ) * Complex.I ∧
      (g : ℂ) - ⟪(g : ℂ), (c + z * Complex.I : ℂ)⟫ • (c + z * Complex.I : ℂ) =
          ((g * z ^ 2 : ℝ) : ℂ) + ((-(g * c * z) : ℝ) : ℂ) * Complex.I := by
    intro A B c z h
    have hz : z ^ 2 = 1 - c ^ 2 := by linarith
    constructor <;> apply Complex.ext <;> simp [Complex.inner, ← Complex.ofReal_pow] <;> ring_nf
    · linear_combination B ^ 2 * c * h
    · linear_combination B ^ 2 * z * h
    · linear_combination -g * h
    · exact Or.inl trivial
  rw [hexp, (key q (κ s) _ _ hsc).1, (key q (κ s) _ _ hsc).2]
  generalize Real.cos (θ s) = c at *
  generalize Real.sin (θ s) = z at *
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [-Complex.ofReal_mul, -Complex.ofReal_pow, -Complex.ofReal_neg] at h1 h2
    linear_combination c * h2 - z * h1 - q * hsc - g * z * hsc
  · rintro rfl
    congr 3 <;> ring

/-- **§2.E, the loop with two straight tails** (the separatrix, `l = g`): the pendulum that needs
infinite time to reach the top. The angle `θ = 4 arctan e^{√g s} - π` runs from `-π` to `π`, so the
tangent makes one full turn, and `κ = θ' = 2√g / cosh(√g s)`. -/
theorem loop {g : ℝ} (hg : 0 < g) :
    let θ : ℝ → ℝ := fun s => 4 * Real.arctan (Real.exp (√g * s)) - π
    let κ : ℝ → ℝ := fun s => 2 * √g / Real.cosh (√g * s)
    (∀ s, HasDerivAt θ (κ s) s) ∧ (∀ s, HasDerivAt κ (-g * Real.sin (θ s)) s) ∧
      (∀ s, 1 / 2 * κ s ^ 2 - g * Real.cos (θ s) = g) ∧
      Tendsto θ atBot (𝓝 (-π)) ∧ Tendsto θ atTop (𝓝 π) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = g :=
    ⟨√g, Real.sqrt_pos.mpr hg, Real.sq_sqrt hg.le⟩
  rw [Real.sqrt_sq hr.le]
  intro θ κ
  have hlin : ∀ s, HasDerivAt (fun s => r * s) r s := fun s => by
    simpa using (hasDerivAt_id s).const_mul r
  have hcosh : ∀ y : ℝ, Real.cosh y = (Real.exp y + (Real.exp y)⁻¹) / 2 := fun y => by
    rw [Real.cosh_eq, Real.exp_neg]
  have hsinh : ∀ y : ℝ, Real.sinh y = (Real.exp y - (Real.exp y)⁻¹) / 2 := fun y => by
    rw [Real.sinh_eq, Real.exp_neg]
  -- the sine and the cosine of `4 arctan u - π`
  have htrig : ∀ u : ℝ, 0 < u →
      Real.sin (4 * Real.arctan u - π) = -(4 * u * (1 - u ^ 2) / (1 + u ^ 2) ^ 2) ∧
      Real.cos (4 * Real.arctan u - π) = -(1 - 8 * u ^ 2 / (1 + u ^ 2) ^ 2) := by
    intro u hu
    have h1 : Real.cos (Real.arctan u) ^ 2 = 1 / (1 + u ^ 2) := Real.cos_sq_arctan u
    have h2 : Real.sin (Real.arctan u) = u * Real.cos (Real.arctan u) := by
      rw [Real.sin_arctan, Real.cos_arctan]; ring
    set c := Real.cos (Real.arctan u)
    set z := Real.sin (Real.arctan u)
    have e4 : 4 * Real.arctan u = 2 * (2 * Real.arctan u) := by ring
    constructor
    · rw [Real.sin_sub_pi, e4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
      change -(2 * (2 * z * c) * (2 * c ^ 2 - 1)) = _
      rw [h2, show 2 * (2 * (u * c) * c) * (2 * c ^ 2 - 1) =
        4 * u * c ^ 2 * (2 * c ^ 2 - 1) by ring, h1]
      field_simp
      ring
    · rw [Real.cos_sub_pi, e4, Real.cos_two_mul, Real.cos_two_mul]
      change -(2 * (2 * c ^ 2 - 1) ^ 2 - 1) = _
      rw [h1]
      field_simp
      ring
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, ?_, ?_⟩
  · refine ((((hlin s).exp.arctan).const_mul 4).sub_const π).congr_deriv ?_
    simp only [κ, hcosh]
    have := Real.exp_pos (r * s)
    field_simp
    ring
  · have hc := (hlin s).cosh
    have hpos := Real.cosh_pos (r * s)
    refine ((hasDerivAt_const s (2 * r)).div hc hpos.ne').congr_deriv ?_
    have := Real.exp_pos (r * s)
    rw [(htrig _ this).1, hcosh, hsinh]
    field_simp
    ring
  · have := Real.exp_pos (r * s)
    simp only [κ, θ]
    rw [(htrig _ this).2, hcosh]
    field_simp
    ring
  · have h1 : Tendsto (fun s : ℝ => r * s) atBot atBot := tendsto_id.const_mul_atBot hr
    have h2 := (Real.continuous_arctan.tendsto 0).comp (Real.tendsto_exp_atBot.comp h1)
    have h3 := (h2.const_mul 4).sub_const π
    simpa [θ, Function.comp_def] using h3
  · have h1 : Tendsto (fun s : ℝ => r * s) atTop atTop := tendsto_id.const_mul_atTop hr
    have h2 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Real.tendsto_exp_atTop.comp h1)
    have h3 := (h2.const_mul 4).sub_const π
    have e : 4 * (π / 2) - π = π := by ring
    rw [e] at h3
    exact h3

end Elastica
