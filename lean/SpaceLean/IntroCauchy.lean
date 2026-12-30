/-
Cauchy's theorem, his formula and series
(lesson `cauchy_theorem_formula_series`).

* The integral along a path (`pathIntegral`, `circle_is_path`): its two
  halves are a work and a flux (`work_and_flux`), the bound (`path_bound`),
  the difference of the values of a primitive (`along_primitive`,
  `closed_path`), the powers around a circle (`circle_powers`).
* Cauchy's theorem: a primitive on every convex region (`primitive_convex`,
  `cauchy_convex`), a disc (`cauchy_disc`), a closed path that moves
  (`deformation`, `moving_circle`), a line that moves (`gaussian_shifted`);
  Morera's theorem (`morera`) and limits (`uniform_limit`).
* Cauchy's formula (`cauchy_formula`, `mean_value`), all the derivatives
  (`derivative_formula`, `all_derivatives`), Taylor's theorem (`taylor`) and
  the disc that reaches to the nearest singularity (`taylor_radius`,
  `quotient_radius`, `radius_real_centre`, `bernoulli_radius`).
* What follows: the inequalities of Cauchy (`cauchy_inequality`), Liouville's
  theorem (`liouville`, `polynomial_growth`), the zero of a polynomial
  (`fundamental_algebra`), uniqueness (`uniqueness`, `from_the_line`), open
  images, the maximum of the modulus and Schwarz's lemma (`open_mapping`,
  `maximum_modulus`, `schwarz`).
* Isolated singularities: `removable`, `pole_form` and `three_kinds` with the
  theorem of Casorati and Weierstrass, `essential_example`; Laurent's series,
  which Mathlib does not have (`ring_formula`, `laurent`, `laurent_unique`),
  and two examples (`two_rings`, `essential_integral`).
* The answers of the six exercises (`ex_…`).

`∮ z in C(c, R), f z` is the integral over the circle `|z - c| = R` in the
positive direction, `DifferentiableOn ℂ f U` says that `f` has a complex
derivative at every point of the open set `U`, `HasSum a s` that the series
of the `a n` converges, in any order, to `s`, `ball c R` is the open disc and
`closedBall c R` the closed one, and `𝓝[≠] c` are the neighbourhoods of `c`
without `c`.
-/
import Mathlib
import SpaceLean.IntroStokes
import SpaceLean.IntroHolomorphic
import SpaceLean.Logarithm

namespace IntroCauchy

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval ComplexConjugate RealInnerProductSpace

/-! ## The integral along a path -/

/-- The integral of `f` along the path `γ`, from the time `a` to the time
`b`. -/
noncomputable def pathIntegral (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, f (γ t) * deriv γ t

/-- **The circle as a path** (§1.A): Mathlib's integral over a circle is the
integral along `t ↦ c + R e^{it}`, `0 ≤ t ≤ 2π`. -/
theorem circle_is_path (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    ∮ z in C(c, R), f z = pathIntegral f (circleMap c R) 0 (2 * π) := by
  simp only [circleIntegral, pathIntegral, smul_eq_mul, mul_comm]

/-- **Work and flux** (§1.A): the real part of the integral is the work of
the field `conj f` along the path, and the imaginary part is its flux through
the path, from the left side to the right one (`-i γ'` is the velocity turned
to the right by a right angle). -/
theorem work_and_flux {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (h : IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume a b) :
    (pathIntegral f γ a b).re =
        ∫ t in a..b, ⟪conj (f (γ t)), deriv γ t⟫ ∧
      (pathIntegral f γ a b).im =
        ∫ t in a..b, ⟪conj (f (γ t)), -I * deriv γ t⟫ := by
  constructor
  · have h1 := reCLM.intervalIntegral_comp_comm h
    simp only [reCLM_apply] at h1
    rw [pathIntegral, ← h1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Complex.inner]
    ring
  · have h1 := imCLM.intervalIntegral_comp_comm h
    simp only [imCLM_apply] at h1
    rw [pathIntegral, ← h1]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Complex.inner]
    ring

/-- **The bound** (§1.A): the integral is at most the largest value of `|f|`
on the path times the length of the path. -/
theorem path_bound {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ t ∈ Icc a b, ‖f (γ t)‖ ≤ M)
    (hi : IntervalIntegrable (fun t => ‖deriv γ t‖) volume a b) :
    ‖pathIntegral f γ a b‖ ≤ M * ∫ t in a..b, ‖deriv γ t‖ := by
  rw [pathIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hab
    (Eventually.of_forall fun t ht => ?_) (hi.const_mul M)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hM t (Ioc_subset_Icc_self ht))
    (norm_nonneg _)

/-- **Along a primitive** (§1.B): if `F' = f` on `U`, the integral along a
path in `U` is the difference of the values of `F` at its ends. The path is
continuous and has a velocity away from a countable set of corners. -/
theorem along_primitive {U : Set ℂ} {f F : ℂ → ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) {γ : ℝ → ℂ} {a b : ℝ} {s : Set ℝ}
    (hs : s.Countable) (hγ : ContinuousOn γ [[a, b]])
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ s, DifferentiableAt ℝ γ t)
    (hin : ∀ t ∈ [[a, b]], γ t ∈ U)
    (hi : IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume a b) :
    pathIntegral f γ a b = F (γ b) - F (γ a) := by
  refine integral_eq_of_hasDerivAt_off_countable (fun t => F (γ t)) _ hs
    ?_ ?_ hi
  · exact fun t ht => (hF _ (hin t ht)).continuousAt.comp_continuousWithinAt
      (hγ t ht)
  · intro t ht
    have h1 : t ∈ [[a, b]] := Ioo_subset_Icc_self ht.1
    exact (hF _ (hin t h1)).comp_of_eq t (hd t ht).hasDerivAt rfl

/-- **A closed path** (§1.B): along a closed path in a region where `f` has a
primitive the integral is zero. -/
theorem closed_path {U : Set ℂ} {f F : ℂ → ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) {γ : ℝ → ℂ} {a b : ℝ} {s : Set ℝ}
    (hs : s.Countable) (hγ : ContinuousOn γ [[a, b]])
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ s, DifferentiableAt ℝ γ t)
    (hin : ∀ t ∈ [[a, b]], γ t ∈ U)
    (hi : IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume a b)
    (hc : γ a = γ b) : pathIntegral f γ a b = 0 := by
  rw [along_primitive hF hs hγ hd hin hi, hc, sub_self]

/-- The velocity of a straight path. -/
theorem deriv_segment (p v : ℂ) (t : ℝ) :
    deriv (fun t : ℝ => p + t * v) t = v := by
  have h := ((hasDerivAt_id t).ofReal_comp.mul_const v).const_add p
  simpa using h.deriv

/-- **`z²` from `0` to `1 + i`** (§1.B): along the segment, and along every
other path of the kind above, the integral is
`(1 + i)³/3 = (-2 + 2i)/3`. -/
theorem square_any_path {γ : ℝ → ℂ} {a b : ℝ} {s : Set ℝ}
    (hs : s.Countable) (hγ : ContinuousOn γ [[a, b]])
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ s, DifferentiableAt ℝ γ t)
    (hi : IntervalIntegrable (fun t => γ t ^ 2 * deriv γ t) volume a b)
    (h0 : γ a = 0) (h1 : γ b = 1 + I) :
    pathIntegral (fun z => z ^ 2) γ a b = (-2 + 2 * I) / 3 := by
  have hF : ∀ z ∈ (univ : Set ℂ),
      HasDerivAt (fun z : ℂ => z ^ 3 / 3) (z ^ 2) z := by
    intro z _
    refine ((hasDerivAt_pow 3 z).div_const 3).congr_deriv ?_
    push_cast
    ring
  rw [along_primitive hF hs hγ hd (fun _ _ => mem_univ _) hi, h0, h1]
  linear_combination (1 + I / 3) * I_sq

/-- **`conj z` from `0` to `1 + i`** (§1.B): along the diagonal the integral
is `1`, along the two sides `0 → 1 → 1 + i` it is `1 + i`. The difference `i`
is `2i` times the area `1/2` of the triangle between the paths. -/
theorem conj_two_ways :
    pathIntegral conj (fun t => 0 + t * (1 + I)) 0 1 = 1 ∧
      pathIntegral conj (fun t => 0 + t * 1) 0 1 +
        pathIntegral conj (fun t => 1 + t * I) 0 1 = 1 + I := by
  have hx : ∫ t in (0 : ℝ)..1, (t : ℂ) = 1 / 2 := by
    rw [intervalIntegral.integral_ofReal, integral_id]
    norm_num
  have hci : IntervalIntegrable (fun t : ℝ => (t : ℂ)) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ => (t : ℂ)).intervalIntegrable _ _
  refine ⟨?_, ?_⟩
  · have h1 : ∀ t : ℝ, conj (0 + t * (1 + I)) *
        deriv (fun t : ℝ => 0 + t * (1 + I)) t = (t : ℂ) * 2 := by
      intro t
      rw [deriv_segment]
      simp only [map_add, map_mul, map_zero, map_one, conj_ofReal, conj_I]
      linear_combination -(t : ℂ) * I_sq
    rw [pathIntegral, intervalIntegral.integral_congr fun t _ => h1 t,
      intervalIntegral.integral_mul_const, hx]
    norm_num
  · have h1 : ∀ t : ℝ, conj (0 + (t : ℂ) * 1) *
        deriv (fun t : ℝ => 0 + (t : ℂ) * 1) t = (t : ℂ) := by
      intro t
      rw [deriv_segment]
      simp
    have h2 : ∀ t : ℝ, conj (1 + t * I) *
        deriv (fun t : ℝ => 1 + t * I) t = I + t := by
      intro t
      rw [deriv_segment]
      simp only [map_add, map_mul, map_one, conj_ofReal, conj_I]
      linear_combination -(t : ℂ) * I_sq
    rw [pathIntegral, pathIntegral,
      intervalIntegral.integral_congr fun t _ => h1 t,
      intervalIntegral.integral_congr fun t _ => h2 t,
      intervalIntegral.integral_add (by simp) hci, hx]
    simp
    ring

/-- **`conj z` around a circle** (§1.B): `2i` times the area `πR²`. -/
theorem conj_circle (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ∮ z in C(c, R), conj z = 2 * I * (π * R ^ 2 : ℝ) := by
  have hne : ∀ z ∈ sphere c R, z - c ≠ 0 := by
    intro z hz
    rw [← norm_ne_zero_iff, mem_sphere_iff_norm.1 hz]
    exact hR.ne'
  have h : EqOn (fun z => conj z)
      (fun z => conj c + (R : ℂ) ^ 2 * (z - c)⁻¹) (sphere c R) := by
    intro z hz
    have hn : ‖z - c‖ = R := mem_sphere_iff_norm.1 hz
    have h1 : conj (z - c) * (z - c) = (R : ℂ) ^ 2 := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, hn]
      push_cast
      ring
    have h2 : conj z - conj c = R ^ 2 * (z - c)⁻¹ := by
      rw [← map_sub, ← h1, mul_assoc, mul_inv_cancel₀ (hne z hz), mul_one]
    change conj z = conj c + (R : ℂ) ^ 2 * (z - c)⁻¹
    linear_combination h2
  have hc : CircleIntegrable (fun z => (R : ℂ) ^ 2 * (z - c)⁻¹) c R :=
    ContinuousOn.circleIntegrable hR.le fun z hz =>
      (continuousAt_const.mul ((continuousAt_id.sub
        continuousAt_const).inv₀ (hne z hz))).continuousWithinAt
  have h0 : ∮ _z in C(c, R), conj c = 0 :=
    (diffContOnCl_const (c := conj c)).circleIntegral_eq_zero hR.le
  rw [circleIntegral.integral_congr hR.le h,
    circleIntegral.integral_add
      (continuousOn_const.circleIntegrable hR.le) hc, h0,
    circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_center_inv c hR.ne']
  push_cast
  ring

/-- **The powers around a circle** (§1.C): of all the powers of `z - c`, with
exponents positive or negative, only `1/(z - c)` has an integral different
from zero, and its value `2πi` does not depend on the radius. -/
theorem circle_powers (c : ℂ) {R : ℝ} (hR : R ≠ 0) (n : ℤ) :
    ∮ z in C(c, R), (z - c) ^ n = if n = -1 then 2 * π * I else 0 := by
  split_ifs with h
  · subst h
    simpa using circleIntegral.integral_sub_center_inv c hR
  · exact circleIntegral.integral_sub_zpow_of_ne h c c R

/-- **A source and a whirl** (§1.C): around `0` the integral of `1/z` is
`2πi`, a flux only, and the integral of `-i/z` is `2π`, a work only. -/
theorem source_and_whirl {R : ℝ} (hR : R ≠ 0) :
    ∮ z in C(0, R), z⁻¹ = 2 * π * I ∧
      ∮ z in C(0, R), -I * z⁻¹ = 2 * π := by
  have h : ∮ z in C(0, R), z⁻¹ = 2 * π * I := by
    simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) hR
  refine ⟨h, ?_⟩
  rw [circleIntegral.integral_const_mul, h]
  linear_combination -(2 * π : ℂ) * I_sq

/-! ## Cauchy's theorem -/

/-- **Cauchy's theorem on a convex region** (§2.A): on an open convex set
every holomorphic function has a primitive. The derivative of the function is
not supposed to be continuous. -/
theorem primitive_convex {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasDerivAt F (f z) z := by
  -- the form `v ↦ f(z) v`; its derivative `(u, v) ↦ f'(z) u v` is symmetric
  have h2 : ∀ z ∈ U, HasFDerivAt
      (fun w => ContinuousLinearMap.mul ℝ ℂ (f w))
      ((ContinuousLinearMap.mul ℝ ℂ).comp
        ((fderiv ℂ f z).restrictScalars ℝ)) z := fun z hz =>
    (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z
      ((hf.differentiableAt (hU.mem_nhds hz)).hasFDerivAt.restrictScalars ℝ)
  obtain ⟨F, hF⟩ := hc.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (ω := fun w => ContinuousLinearMap.mul ℝ ℂ (f w))
    (fun z hz => (h2 z hz).differentiableAt.differentiableWithinAt)
    (fun z hz u v => by
      rw [(h2 z hz).fderiv]
      have hu : ∀ u : ℂ, fderiv ℂ f z u = deriv f z * u := by
        intro u
        have := (fderiv ℂ f z).map_smul u (1 : ℂ)
        simp only [smul_eq_mul, mul_one] at this
        rw [this, mul_comm]
        rfl
      simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.mul_apply', hu]
      ring)
  refine ⟨F, fun z hz => ?_⟩
  have h3 : HasFDerivAt F (ContinuousLinearMap.toSpanSingleton ℂ (f z)) z :=
    hasFDerivAt_of_restrictScalars ℝ (hF z hz) (by
      ext
      simp [mul_comm])
  simpa using h3.hasDerivAt

/-- **Cauchy's theorem for closed paths** (§2.A): the integral of a
holomorphic function along a closed path in an open convex set is zero. -/
theorem cauchy_convex {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {γ : ℝ → ℂ} {a b : ℝ}
    {s : Set ℝ} (hs : s.Countable) (hγ : ContinuousOn γ [[a, b]])
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ s, DifferentiableAt ℝ γ t)
    (hin : ∀ t ∈ [[a, b]], γ t ∈ U)
    (hi : IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume a b)
    (hcl : γ a = γ b) : pathIntegral f γ a b = 0 := by
  obtain ⟨F, hF⟩ := primitive_convex hU hc hf
  exact closed_path hF hs hγ hd hin hi hcl

/-- **Cauchy's theorem for a disc** (§2.A): it is enough that `f` is
holomorphic inside and continuous up to the circle. -/
theorem cauchy_disc {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContinuousOn f (closedBall c R))
    (hd : DifferentiableOn ℂ f (ball c R)) : ∮ z in C(c, R), f z = 0 :=
  circleIntegral_eq_zero_of_differentiable_on_off_countable hR
    countable_empty hf fun _ hz => hd.differentiableAt
      (isOpen_ball.mem_nhds hz.1)

/-- **A closed path may be moved** (§2.B). Let `H (s, t)`, `0 ≤ s, t ≤ 1`, be
a family of closed paths, twice continuously differentiable, in an open set
where `f` is holomorphic. Then the first path and the last one give the same
integral. The region may have holes; the family must not cross them. -/
theorem deformation {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {H : ℝ × ℝ → ℂ} (hH : ContDiff ℝ 2 H)
    (hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) ∈ U)
    (hcl : ∀ s, H (s, 0) = H (s, 1)) :
    pathIntegral f (fun t => H (0, t)) 0 1 =
      pathIntegral f (fun t => H (1, t)) 0 1 := by
  -- the two partial velocities
  have hd1 : Differentiable ℝ H := hH.differentiable (by norm_num)
  have hD : ContDiff ℝ 1 (fderiv ℝ H) := hH.fderiv_right (by norm_num)
  set A : ℝ × ℝ → ℂ := fun p => fderiv ℝ H p (0, 1) with hA
  set B : ℝ × ℝ → ℂ := fun p => fderiv ℝ H p (1, 0) with hB
  have hAc : ContDiff ℝ 1 A := hD.clm_apply contDiff_const
  have hBc : ContDiff ℝ 1 B := hD.clm_apply contDiff_const
  have hsym : ∀ p, fderiv ℝ A p (1, 0) = fderiv ℝ B p (0, 1) := by
    intro p
    have h1 : ∀ v w, fderiv ℝ (fun q => fderiv ℝ H q v) p w =
        fderiv ℝ (fderiv ℝ H) p w v := by
      intro v w
      have := ((hD.differentiable (by norm_num) p).hasFDerivAt.clm_apply
        (hasFDerivAt_const v p)).fderiv
      rw [this]
      simp
    rw [hA, hB, h1, h1]
    exact (hH.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  -- the derivative of `f ∘ H`
  have hfH : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      HasFDerivAt (fun q => f (H q))
        (ContinuousLinearMap.mul ℝ ℂ (deriv f (H p)) ∘L fderiv ℝ H p) p := by
    intro p hp
    have h1 := ((hf.differentiableAt (hU.mem_nhds
      (hin p.1 hp.1 p.2 hp.2))).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    refine (h1.comp p (hd1 p).hasFDerivAt).congr_fderiv ?_
    ext <;> simp [mul_comm]
  have hcf : ContinuousOn (fun q => f (H q))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :=
    fun p hp => (hfH p hp).continuousAt.continuousWithinAt
  set L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun p =>
    ContinuousLinearMap.mul ℝ ℂ (deriv f (H p)) ∘L fderiv ℝ H p with hL
  have hu : [[(0 : ℝ), 1]] = Icc 0 1 := uIcc_of_le zero_le_one
  have hz : ∀ p, (f (H p) • fderiv ℝ A p + A p • L p) (1, 0) +
      (-(f (H p) • fderiv ℝ B p + B p • L p)) (0, 1) = 0 := by
    intro p
    change (f (H p) * fderiv ℝ A p (1, 0) + A p * (deriv f (H p) * B p)) +
      -(f (H p) * fderiv ℝ B p (0, 1) + B p * (deriv f (H p) * A p)) = 0
    rw [hsym p]
    ring
  have hio : ∀ p ∈ Ioo (min (0 : ℝ) 1) (max 0 1) ×ˢ
      Ioo (min (0 : ℝ) 1) (max 0 1) \ (∅ : Set (ℝ × ℝ)),
      p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rintro p ⟨⟨h1, h2⟩, -⟩
    rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at h1 h2
    exact ⟨Ioo_subset_Icc_self h1, Ioo_subset_Icc_self h2⟩
  have key := integral2_divergence_prod_of_hasFDerivAt_off_countable
    (fun p => f (H p) * A p) (fun p => -(f (H p) * B p))
    (fun p => f (H p) • fderiv ℝ A p + A p • L p)
    (fun p => -(f (H p) • fderiv ℝ B p + B p • L p))
    0 0 1 1 ∅ countable_empty
    (by rw [hu]; exact hcf.mul hAc.continuous.continuousOn)
    (by rw [hu]; exact (hcf.mul hBc.continuous.continuousOn).neg)
    (fun p hp => (hfH p (hio p hp)).mul
      (hAc.differentiable (by norm_num) p).hasFDerivAt)
    (fun p hp => ((hfH p (hio p hp)).mul
      (hBc.differentiable (by norm_num) p).hasFDerivAt).neg)
    (by simp only [hz]; exact integrableOn_zero)
  -- the sides `t = 0` and `t = 1` cancel, because the paths are closed
  have hB01 : ∀ s, B (s, 0) = B (s, 1) := by
    intro s
    have h1 : ∀ t : ℝ, HasDerivAt (fun s => H (s, t)) (B (s, t)) s := by
      intro t
      exact (hd1 (s, t)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
    have h2 : (fun s => H (s, 0)) = fun s => H (s, 1) := funext hcl
    have h3 := h1 0
    rw [h2] at h3
    exact h3.unique (h1 1)
  have hvel : ∀ s t : ℝ, deriv (fun t => H (s, t)) t = A (s, t) := by
    intro s t
    exact ((hd1 (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
  simp only [hz, intervalIntegral.integral_zero, hcl, hB01, sub_self,
    zero_add] at key
  simp only [pathIntegral, hvel]
  exact (sub_eq_zero.1 key.symm).symm

/-- **One circle into another** (§2.B): if `f` is holomorphic on an open set
that contains every circle of the family with the centre `(1-s)c + sd` and the
radius `(1-s)r + sR`, then its integrals over the first and the last circle
are equal. The circles need not have the same centre. -/
theorem moving_circle {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {c d : ℂ} {r R : ℝ}
    (hin : ∀ s ∈ Icc (0 : ℝ) 1, ∀ θ : ℝ,
      circleMap ((1 - s) * c + s * d) ((1 - s) * r + s * R) θ ∈ U) :
    ∮ z in C(c, r), f z = ∮ z in C(d, R), f z := by
  have hcirc : ∀ (e : ℂ) (ρ : ℝ), ∮ z in C(e, ρ), f z =
      pathIntegral f (fun t => circleMap e ρ (2 * π * t)) 0 1 := by
    intro e ρ
    rw [circle_is_path]
    have h1 : ∀ t : ℝ, deriv (fun t => circleMap e ρ (2 * π * t)) t =
        (2 * π : ℝ) • deriv (circleMap e ρ) (2 * π * t) := by
      intro t
      exact (((hasDerivAt_circleMap e ρ (2 * π * t)).scomp t
        ((hasDerivAt_id t).const_mul (2 * π))).deriv).trans (by
          rw [(hasDerivAt_circleMap e ρ (2 * π * t)).deriv, mul_one])
    have h2 := intervalIntegral.smul_integral_comp_mul_left
      (a := 0) (b := 1)
      (fun t => f (circleMap e ρ t) * deriv (circleMap e ρ) t) (2 * π)
    rw [mul_zero, mul_one] at h2
    rw [pathIntegral, ← h2, ← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [h1, real_smul]
    ring
  have h := deformation hU hf
    (H := fun p => circleMap ((1 - p.1) * c + p.1 * d)
      ((1 - p.1) * r + p.1 * R) (2 * π * p.2))
    (by
      simp only [circleMap]
      have h1 : ContDiff ℝ 2 fun p : ℝ × ℝ => (p.1 : ℂ) :=
        ofRealCLM.contDiff.comp contDiff_fst
      have h2 : ContDiff ℝ 2 fun p : ℝ × ℝ => ((2 * π * p.2 : ℝ) : ℂ) :=
        ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)
      have h3 : ContDiff ℝ 2 fun p : ℝ × ℝ =>
          exp (((2 * π * p.2 : ℝ) : ℂ) * I) :=
        (h2.mul contDiff_const).cexp
      push_cast at h3 ⊢
      fun_prop)
    (fun s hs t _ => hin s hs _)
    (fun s => by
      have := periodic_circleMap ((1 - s) * c + s * d)
        ((1 - s) * r + s * R) 0
      simpa using this.symm)
  rw [hcirc, hcirc]
  simpa using h

/-- **The converse of Morera** (§2.C): a continuous function on an open set
is holomorphic exactly when its integral over the boundary of every rectangle
in the set is zero. -/
theorem morera {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContinuousOn f U) :
    DifferentiableOn ℂ f U ↔ ∀ z w : ℂ, Rectangle z w ⊆ U →
      (∫ x in z.re..w.re, f (x + z.im * I)) -
          (∫ x in z.re..w.re, f (x + w.im * I)) +
        I * (∫ y in z.im..w.im, f (w.re + y * I)) -
        I * (∫ y in z.im..w.im, f (z.re + y * I)) = 0 := by
  have h1 : IsConservativeOn f U ↔ ∀ z w : ℂ, Rectangle z w ⊆ U →
      (∫ x in z.re..w.re, f (x + z.im * I)) -
          (∫ x in z.re..w.re, f (x + w.im * I)) +
        I * (∫ y in z.im..w.im, f (w.re + y * I)) -
        I * (∫ y in z.im..w.im, f (z.re + y * I)) = 0 := by
    refine forall_congr' fun z => forall_congr' fun w => imp_congr_right
      fun _ => ?_
    have := wedgeIntegral_add_wedgeIntegral_eq z w f
    simp only [smul_eq_mul] at this
    rw [← this, eq_neg_iff_add_eq_zero]
  rw [← h1, ← isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU]
  exact ⟨fun h => h.1, fun h => ⟨h, hf⟩⟩

/-- **Limits of holomorphic functions** (§2.C): a locally uniform limit of
holomorphic functions is holomorphic, and the derivatives converge to its
derivative, locally uniformly as well. On the line this is false. -/
theorem uniform_limit {U : Set ℂ} (hU : IsOpen U) {F : ℕ → ℂ → ℂ}
    {f : ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (h : TendstoLocallyUniformlyOn F f atTop U) :
    DifferentiableOn ℂ f U ∧
      TendstoLocallyUniformlyOn (fun n => deriv (F n)) (deriv f) atTop U :=
  ⟨h.differentiableOn (Eventually.of_forall hF) hU,
    h.deriv (Eventually.of_forall hF) hU⟩

/-- **On the line a uniform limit may have a corner** (§2.C): the smooth
functions `√(x² + 1/n²)` differ from `|x|` by at most `1/n` everywhere. -/
theorem corner_limit {n : ℕ} (hn : 0 < n) (x : ℝ) :
    0 ≤ √(x ^ 2 + (1 / n) ^ 2) - |x| ∧
      √(x ^ 2 + (1 / n) ^ 2) - |x| ≤ 1 / n := by
  have h1 : (0 : ℝ) < 1 / n := by positivity
  constructor
  · rw [sub_nonneg, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [sq_abs x, abs_nonneg x, mul_nonneg h1.le (abs_nonneg x)]

/-! ## Cauchy's formula -/

/-- **Cauchy's formula** (§3.A): the values on the circle determine every
value inside. -/
theorem cauchy_formula {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hf : ContinuousOn f (closedBall c R))
    (hd : DifferentiableOn ℂ f (ball c R)) (hw : w ∈ ball c R) :
    ∮ z in C(c, R), f z / (z - w) = 2 * π * I * f w := by
  have h := circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    countable_empty hw hf fun z hz => hd.differentiableAt
      (isOpen_ball.mem_nhds hz.1)
  simpa [div_eq_inv_mul] using h

/-- **The mean value** (§3.A): the value at the centre is the mean of the
values on the circle. -/
theorem mean_value {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall c R))
    (hd : DifferentiableOn ℂ f (ball c R)) :
    f c = 1 / (2 * π) * ∫ θ in (0 : ℝ)..2 * π, f (c + R * exp (θ * I)) := by
  have h := cauchy_formula hf hd (mem_ball_self hR)
  have h1 : ∮ z in C(c, R), f z / (z - c) =
      I * ∫ θ in (0 : ℝ)..2 * π, f (c + R * exp (θ * I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have h0 : (R : ℂ) * exp (θ * I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hR.ne') (exp_ne_zero _)
    simp only [deriv_circleMap, circleMap, smul_eq_mul, zero_add,
      add_sub_cancel_left]
    field_simp
  have h2 : I * ((∫ θ in (0 : ℝ)..2 * π, f (c + R * exp (θ * I))) -
      2 * π * f c) = 0 := by
    linear_combination h - h1
  have h3 := (mul_eq_zero.1 h2).resolve_left I_ne_zero
  have h4 : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  rw [sub_eq_zero.1 h3, one_div, inv_mul_cancel_left₀ h4]

/-- **The formula for the derivatives** (§3.B). -/
theorem derivative_formula {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hf : ContinuousOn f (closedBall c R))
    (hd : DifferentiableOn ℂ f (ball c R)) (hw : w ∈ ball c R) (n : ℕ) :
    iteratedDeriv n f w = n.factorial / (2 * π * I) *
      ∮ z in C(c, R), f z / (z - w) ^ (n + 1) := by
  have hcl : DiffContOnCl ℂ f (ball c R) :=
    ⟨hd, by rwa [closure_ball c (pos_of_mem_ball hw).ne']⟩
  have h := hcl.circleIntegral_one_div_sub_pow_smul n hw
  have h1 : ∮ z in C(c, R), f z / (z - w) ^ (n + 1) =
      ∮ z in C(c, R), (1 / (z - w) ^ (n + 1)) • f z := by
    refine circleIntegral.integral_congr (pos_of_mem_ball hw).le
      fun z _ => ?_
    simp only [smul_eq_mul]
    ring
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h3 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [h1, h, smul_eq_mul]
  field_simp

/-- **One complex derivative gives all of them** (§3.B): the derivative of a
holomorphic function is holomorphic, so it is continuous, and the function is
infinitely differentiable. -/
theorem all_derivatives {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (deriv f) U ∧ ContinuousOn (deriv f) U ∧
      ContDiffOn ℂ ⊤ f U :=
  ⟨hf.deriv hU, (hf.deriv hU).continuousOn, hf.contDiffOn hU⟩

/-- **On the line one derivative gives no second one** (§3.B): the
derivative of `x|x|` is `2|x|`, and that has a corner at `0`. -/
theorem one_derivative_only :
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => x * |x|) (2 * |x|) x) ∧
      ¬ DifferentiableAt ℝ (fun x : ℝ => 2 * |x|) 0 := by
  constructor
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have h := ((hasDerivAt_id x).fun_mul (hasDerivAt_abs_neg hx))
      refine h.congr_deriv ?_
      simp only [id_eq, abs_of_neg hx]
      ring
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 (2 * |0|)) := by
        have := (continuous_abs (G := ℝ)).tendsto 0
        simp only [abs_zero] at this
        simpa using this.mono_left nhdsWithin_le_nhds
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : t ≠ 0 := ht
      simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
      field_simp
    · have h := ((hasDerivAt_id x).fun_mul (hasDerivAt_abs_pos hx))
      refine h.congr_deriv ?_
      simp only [id_eq, abs_of_pos hx]
      ring
  · intro h
    have h1 : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
      have := h.const_mul (1 / 2)
      simpa using this
    exact not_differentiableAt_abs_zero h1

/-- **Taylor's theorem** (§3.C): on every disc on which `f` is holomorphic it
is the sum of its Taylor series. -/
theorem taylor {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) {z : ℂ} (hz : z ∈ ball c R) :
    HasSum (fun n : ℕ => iteratedDeriv n f c / n.factorial * (z - c) ^ n)
      (f z) := by
  have hR := pos_of_mem_ball hz
  have h := hasSum_taylorSeries_on_ball (f := f) (c := c)
    (r := R.toNNReal) (z := z)
    (by rwa [Real.coe_toNNReal R hR.le])
    (by rwa [Real.coe_toNNReal R hR.le])
  refine h.congr_fun fun n => ?_
  simp only [smul_eq_mul]
  ring

/-- **The disc reaches to the nearest singularity** (§3.C). Let `f` be
holomorphic on the disc with the centre `c` and the radius `R`, and let
`|f(z)| → ∞` when `z` tends, inside the disc, to a point `b` of its circle.
Then the Taylor series converges for `|z - c| < R` and diverges for
`|z - c| > R`: its radius of convergence is exactly the distance to `b`. -/
theorem taylor_radius {f : ℂ → ℂ} {c b : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R)) (hR : 0 < R) (hb : ‖b - c‖ = R)
    (hinf : Tendsto (fun z => ‖f z‖) (𝓝[ball c R] b) atTop) :
    (∀ z, ‖z - c‖ < R → HasSum (fun n : ℕ =>
        iteratedDeriv n f c / n.factorial * (z - c) ^ n) (f z)) ∧
      ∀ z, R < ‖z - c‖ → ¬ Summable
        fun n : ℕ => iteratedDeriv n f c / n.factorial * (z - c) ^ n := by
  refine ⟨fun z hz => taylor hf (mem_ball_iff_norm.2 hz), fun z hz hs => ?_⟩
  -- the sum of a series that converges at `z` is continuous in the open
  -- disc through `z`, so it is bounded near `b`
  set a : ℕ → ℂ := fun n => iteratedDeriv n f c / n.factorial with ha
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, ‖a n * (z - c) ^ n‖ ≤ C := by
    obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
    exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
  obtain ⟨ρ, h1, h2⟩ := exists_between hz
  have hz0 : 0 < ‖z - c‖ := hR.trans hz
  have hq : ρ / ‖z - c‖ < 1 := (div_lt_one hz0).2 h2
  have hq0 : 0 ≤ ρ / ‖z - c‖ := div_nonneg (hR.trans h1).le hz0.le
  have hb1 : ∀ n, ∀ w ∈ closedBall c ρ,
      ‖a n * (w - c) ^ n‖ ≤ C * (ρ / ‖z - c‖) ^ n := by
    intro n w hw
    have hw1 : ‖w - c‖ ≤ ρ := mem_closedBall_iff_norm.1 hw
    calc ‖a n * (w - c) ^ n‖ = ‖a n‖ * ‖w - c‖ ^ n := by
          rw [norm_mul, norm_pow]
      _ ≤ ‖a n‖ * ρ ^ n := by gcongr
      _ = ‖a n * (z - c) ^ n‖ * (ρ / ‖z - c‖) ^ n := by
          rw [norm_mul, norm_pow, div_pow]
          field_simp
      _ ≤ C * (ρ / ‖z - c‖) ^ n := by
          gcongr
          exact hC n
  have hcont : ContinuousOn (fun w => ∑' n, a n * (w - c) ^ n)
      (closedBall c ρ) :=
    continuousOn_tsum (fun n => by fun_prop)
      ((summable_geometric_of_lt_one hq0 hq).mul_left C) hb1
  have hbρ : closedBall c ρ ∈ 𝓝 b := by
    refine mem_of_superset (isOpen_ball.mem_nhds ?_) ball_subset_closedBall
    rw [mem_ball_iff_norm, hb]
    exact h1
  have h3 : Tendsto (fun w => ‖f w‖) (𝓝[ball c R] b)
      (𝓝 ‖∑' n, a n * (b - c) ^ n‖) := by
    refine ((hcont.continuousAt hbρ).norm.tendsto.mono_left
      nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [(taylor hf hw).tsum_eq]
  have hne : (𝓝[ball c R] b).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball c hR.ne',
      mem_closedBall_iff_norm, hb]
  exact not_tendsto_nhds_of_tendsto_atTop hinf _ h3

/-- **A quotient of entire functions** (§3.C): the Taylor series of `h/g`
about `c` converges up to the nearest zero `b` of `g`, if `h` does not vanish
there. -/
theorem quotient_radius {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) {c b : ℂ} {R : ℝ} (hR : 0 < R)
    (h0 : ∀ z, ‖z - c‖ < R → g z ≠ 0) (hb : ‖b - c‖ = R) (hgb : g b = 0)
    (hhb : h b ≠ 0) :
    (∀ z, ‖z - c‖ < R → HasSum (fun n : ℕ =>
        iteratedDeriv n (fun z => h z / g z) c / n.factorial * (z - c) ^ n)
        (h z / g z)) ∧
      ∀ z, R < ‖z - c‖ → ¬ Summable fun n : ℕ =>
        iteratedDeriv n (fun z => h z / g z) c / n.factorial *
          (z - c) ^ n := by
  have hd : DifferentiableOn ℂ (fun z => h z / g z) (ball c R) :=
    fun z hz => ((hh z).div (hg z)
      (h0 z (mem_ball_iff_norm.1 hz))).differentiableWithinAt
  refine taylor_radius hd hR hb ?_
  have h1 : Tendsto g (𝓝[ball c R] b) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (hg b).continuousAt.tendsto
      rw [hgb] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact h0 z (mem_ball_iff_norm.1 hz)
  have h2 : Tendsto (fun z => ‖h z‖) (𝓝[ball c R] b) (𝓝 ‖h b‖) :=
    (hh b).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
  have h3 := h2.pos_mul_atTop (norm_pos_iff.2 hhb)
    (tendsto_norm_inv_nhdsNE_zero_atTop.comp h1)
  refine h3.congr fun z => ?_
  simp [div_eq_mul_inv]

/-- **`1/(1 + z²)` about a real point** (§3.C): the radius of convergence is
`√(1 + x²)`, the distance from `x` to `i` and to `-i`; it is `1`, `√2`, `√5`
for the centres `0`, `1`, `2`. -/
theorem radius_real_centre (x : ℝ) :
    (∀ z : ℂ, ‖z - x‖ < √(1 + x ^ 2) → HasSum (fun n : ℕ =>
        iteratedDeriv n (fun z : ℂ => 1 / (1 + z ^ 2)) x / n.factorial *
          (z - x) ^ n) (1 / (1 + z ^ 2))) ∧
      ∀ z : ℂ, √(1 + x ^ 2) < ‖z - x‖ → ¬ Summable fun n : ℕ =>
        iteratedDeriv n (fun z : ℂ => 1 / (1 + z ^ 2)) x / n.factorial *
          (z - x) ^ n := by
  have hn : ∀ s : ℝ, s ^ 2 = 1 → ‖(s * I : ℂ) - x‖ = √(1 + x ^ 2) := by
    intro s hs
    have h1 : ‖(s * I : ℂ) - x‖ = √((-x) ^ 2 + s ^ 2) := by
      rw [← norm_add_mul_I]
      congr 1
      push_cast
      ring
    rw [h1, hs]
    congr 1
    ring
  refine quotient_radius (g := fun z => 1 + z ^ 2) (h := fun _ => 1)
    (b := I) (by fun_prop) (by fun_prop) (by positivity) ?_
    (by simpa using hn 1 (by norm_num)) (by simp) one_ne_zero
  intro z hz h0
  have h1 : (z - I) * (z + I) = 0 := by linear_combination h0 - I_sq
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have h3 := hn 1 (by norm_num)
    rw [ofReal_one, one_mul, ← sub_eq_zero.1 h2] at h3
    exact hz.ne h3
  · have h3 := hn (-1) (by norm_num)
    rw [ofReal_neg, ofReal_one, neg_one_mul,
      ← eq_neg_of_add_eq_zero_left h2] at h3
    exact hz.ne h3

/-- **The Bernoulli series** (§3.C): `z/(e^z - 1)`, with the value `1` at `0`,
has a Taylor series about `0` with the radius of convergence `2π`: the nearest
points where the function is infinite are `2πi` and `-2πi`. -/
theorem bernoulli_radius :
    let f : ℂ → ℂ := fun z => if z = 0 then 1 else z / (exp z - 1)
    (∀ z : ℂ, ‖z‖ < 2 * π → HasSum
        (fun n : ℕ => iteratedDeriv n f 0 / n.factorial * z ^ n) (f z)) ∧
      ∀ z : ℂ, 2 * π < ‖z‖ → ¬ Summable
        fun n : ℕ => iteratedDeriv n f 0 / n.factorial * z ^ n := by
  intro f
  have hf : f = fun z => 1 / dslope exp 0 z := by
    funext z
    by_cases hz : z = 0
    · simp [f, hz, dslope_same]
    · rw [dslope_of_ne _ hz, slope_def_field]
      simp [f, hz]
  have hg : Differentiable ℂ (dslope exp 0) := by
    rw [← differentiableOn_univ, differentiableOn_dslope univ_mem]
    exact differentiable_exp.differentiableOn
  have h2 : ‖(2 * π * I : ℂ) - 0‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  have hne : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have key := quotient_radius (g := dslope exp 0) (h := fun _ => 1) (c := 0)
    (b := 2 * π * I) (R := 2 * π) hg (by fun_prop) (by positivity) ?_ h2
    (by rw [dslope_of_ne _ hne, slope_def_field, exp_two_pi_mul_I]; simp)
    one_ne_zero
  · simp only [sub_zero, ← hf] at key
    exact ⟨fun z hz => by rw [congrFun hf z]; exact key.1 z hz, key.2⟩
  intro z hz h0
  rw [sub_zero] at hz
  by_cases h1 : z = 0
  · rw [h1, dslope_same, Complex.deriv_exp, exp_zero] at h0
    exact one_ne_zero h0
  · rw [dslope_of_ne _ h1, slope_def_field, exp_zero, sub_zero,
      div_eq_zero_iff, sub_eq_zero] at h0
    obtain ⟨k, hk⟩ := exp_eq_one_iff.1 (h0.resolve_right h1)
    have h3 : ‖z‖ = |(k : ℝ)| * (2 * π) := by
      rw [hk]
      simp [abs_of_pos Real.pi_pos]
    have h4 : k ≠ 0 := by
      rintro rfl
      simp [hk] at h1
    have h5 : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast Int.one_le_abs h4
    nlinarith [Real.pi_pos]

/-! ## What follows from the formula -/

/-- **Cauchy's inequalities** (§4.A): if `|f| ≤ M` on the circle, the `n`-th
derivative at the centre is at most `n! M / Rⁿ`. -/
theorem cauchy_inequality {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : ContinuousOn f (closedBall c R))
    (hd : DifferentiableOn ℂ f (ball c R))
    (hM : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * M / R ^ n :=
  norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR
    ⟨hd, by rwa [closure_ball c hR.ne']⟩ hM

/-- **A bound for the factorial** (§4.A): Cauchy's inequality for `eᶻ` on the
circle of the radius `n` gives `(n/e)ⁿ ≤ n!`. For `n = 10` the left side lies
between `453999` and `454000`, and `10! = 3628800`. -/
theorem factorial_bound :
    (∀ n : ℕ, 0 < n → ((n : ℝ) / Real.exp 1) ^ n ≤ n.factorial) ∧
      453999 < (10 / Real.exp 1) ^ 10 ∧ (10 / Real.exp 1) ^ 10 < 454000 ∧
      Nat.factorial 10 = 3628800 := by
  refine ⟨fun n hn => ?_, ?_, ?_, by decide⟩
  · have hR : (0 : ℝ) < n := by exact_mod_cast hn
    have h := cauchy_inequality (f := exp) (c := 0) (R := n)
      (M := Real.exp n) hR continuous_exp.continuousOn
      differentiable_exp.differentiableOn (fun z hz => by
        rw [norm_exp]
        refine Real.exp_le_exp.2 ((re_le_norm z).trans_eq ?_)
        exact mem_sphere_zero_iff_norm.1 hz) n
    rw [iteratedDeriv_eq_iterate, iter_deriv_exp, exp_zero, norm_one,
      le_div_iff₀ (by positivity), one_mul] at h
    rw [div_pow, div_le_iff₀ (by positivity), ← Real.exp_natCast_mul, mul_one]
    exact h
  · have h := Real.exp_one_lt_d9
    have h1 := Real.exp_pos 1
    calc (453999 : ℝ) < (10 / 2.7182818286) ^ 10 := by norm_num
      _ ≤ (10 / Real.exp 1) ^ 10 := by gcongr
  · have h := Real.exp_one_gt_d9
    calc (10 / Real.exp 1) ^ 10 ≤ (10 / 2.7182818283) ^ 10 := by gcongr
      _ < (454000 : ℝ) := by norm_num

/-- **Liouville's theorem** (§4.A): a bounded holomorphic function of the
whole plane is constant. -/
theorem liouville {f : ℂ → ℂ} (hf : Differentiable ℂ f) {M : ℝ}
    (hM : ∀ z, ‖f z‖ ≤ M) : ∃ w, ∀ z, f z = w :=
  hf.exists_const_forall_eq_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨M, by rintro _ ⟨z, rfl⟩; exact hM z⟩)

/-- **Growth makes a polynomial** (§4.A): an entire function with
`|f(z)| ≤ A + B|z|ⁿ` is the polynomial of degree at most `n` of its Taylor
series. -/
theorem polynomial_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f) {A B : ℝ}
    {n : ℕ} (hM : ∀ z, ‖f z‖ ≤ A + B * ‖z‖ ^ n) (z : ℂ) :
    f z = ∑ k ∈ Finset.range (n + 1),
      iteratedDeriv k f 0 / k.factorial * z ^ k := by
  have hz : ∀ k, n < k → iteratedDeriv k f 0 = 0 := by
    intro k hk
    have h1 : ∀ R : ℝ, 0 < R →
        ‖iteratedDeriv k f 0‖ ≤ k.factorial * (A + B * R ^ n) / R ^ k :=
      fun R hR => cauchy_inequality hR hf.continuous.continuousOn
        hf.differentiableOn (fun w hw => by
          have := hM w
          rwa [mem_sphere_zero_iff_norm.1 hw] at this) k
    have h2 : Tendsto (fun R : ℝ =>
        k.factorial * (A + B * R ^ n) / R ^ k) atTop (𝓝 0) := by
      have h3 : Tendsto (fun R : ℝ => k.factorial * (A * (R ^ k)⁻¹ +
          B * (R ^ (k - n))⁻¹)) atTop (𝓝 0) := by
        have h4 := (tendsto_pow_atTop (α := ℝ)
          (by omega : k ≠ 0)).inv_tendsto_atTop
        have h5 := (tendsto_pow_atTop (α := ℝ)
          (by omega : k - n ≠ 0)).inv_tendsto_atTop
        simpa using ((h4.const_mul A).add (h5.const_mul B)).const_mul
          (k.factorial : ℝ)
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with R hR
      have h6 : R ^ k = R ^ n * R ^ (k - n) := by
        rw [← pow_add]
        congr 1
        omega
      rw [h6]
      field_simp
    exact norm_le_zero_iff.1 (ge_of_tendsto h2
      ((eventually_gt_atTop 0).mono h1))
  have hzb : z ∈ ball (0 : ℂ) (‖z‖ + 1) :=
    mem_ball_zero_iff.2 (lt_add_one ‖z‖)
  have h := taylor hf.differentiableOn hzb
  simp only [sub_zero] at h
  refine h.unique (hasSum_sum_of_ne_finset_zero fun k hk => ?_)
  rw [hz k (by simpa using hk)]
  simp

/-- **The fundamental theorem of algebra** (§4.A): a complex polynomial that
is not constant has a zero. If it had none, `1/p` would be bounded and
holomorphic on the whole plane. -/
theorem fundamental_algebra (p : Polynomial ℂ) (hp : 0 < p.degree) :
    ∃ z, p.eval z = 0 := by
  by_contra hne
  push Not at hne
  have hd : Differentiable ℂ fun z => (p.eval z)⁻¹ :=
    fun z => p.differentiable.differentiableAt.inv (hne z)
  have h0 : Tendsto (fun z => (p.eval z)⁻¹) (cocompact ℂ) (𝓝 0) := by
    have := p.tendsto_norm_atTop hp (tendsto_norm_cocompact_atTop (E := ℂ))
    refine tendsto_zero_iff_norm_tendsto_zero.2
      (this.inv_tendsto_atTop.congr fun z => ?_)
    simp
  have h1 := hd.apply_eq_of_tendsto_cocompact 0 h0
  exact inv_ne_zero (hne 0) h1

/-- **Uniqueness** (§4.B): two holomorphic functions on a connected open set
that agree at points `z_k ≠ a` with the limit `a` in the set are equal. -/
theorem uniqueness {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) {z : ℕ → ℂ} {a : ℂ} (ha : a ∈ U)
    (hz : Tendsto z atTop (𝓝 a))
    (hne : ∀ k, z k ≠ a) (h : ∀ k, f (z k) = g (z k)) : EqOn f g U := by
  refine (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hU) hc ha ?_
  have h1 : Tendsto z atTop (𝓝[≠] a) :=
    tendsto_nhdsWithin_iff.2 ⟨hz, Eventually.of_forall hne⟩
  exact h1.frequently (Eventually.of_forall h).frequently

/-- **From the line to the plane** (§4.B): two entire functions that agree at
every real number are equal. -/
theorem from_the_line {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h : ∀ x : ℝ, f x = g x) : f = g := by
  have h1 : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ)) atTop
      (𝓝 0) := by
    have := (continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [ofReal_zero] at this
    exact this
  have h2 := uniqueness isOpen_univ isPreconnected_univ hf.differentiableOn
    hg.differentiableOn (mem_univ 0) h1
    (fun k => by exact_mod_cast (by positivity : 1 / ((k : ℝ) + 1) ≠ 0))
    fun k => h _
  exact funext fun z => h2 (mem_univ z)

/-- **`sin² + cos² = 1` in the plane** (§4.B): it holds on the line. -/
theorem sin_cos_plane (z : ℂ) : sin z ^ 2 + cos z ^ 2 = 1 := by
  have h := from_the_line (f := fun z => sin z ^ 2 + cos z ^ 2)
    (g := fun _ => 1) (by fun_prop) (by fun_prop) (fun x => by
      rw [← ofReal_sin, ← ofReal_cos]
      exact_mod_cast Real.sin_sq_add_cos_sq x)
  exact congrFun h z

/-- **The limit point must lie in the region** (§4.B): `sin(1/z)` is zero at
the points `1/(kπ)`, `k = 1, 2, …`, which tend to `0`, and it is not the
constant zero. -/
theorem sine_of_inverse :
    (∀ k : ℕ, sin (1 / (1 / ((k + 1) * π) : ℂ)) = 0) ∧
      Tendsto (fun k : ℕ => (1 / ((k + 1) * π) : ℂ)) atTop (𝓝 0) ∧
      sin (1 / (2 / π : ℂ)) = 1 := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [one_div_one_div]
    exact_mod_cast sin_nat_mul_pi (k + 1)
  · have h1 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 1)) * (1 / π)) atTop
        (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ)).mul_const (1 / π)
    have h2 := (continuous_ofReal.tendsto 0).comp h1
    rw [ofReal_zero] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [one_div_mul_one_div]
  · rw [one_div_div]
    exact sin_pi_div_two

/-- **Images of regions are regions** (§4.C): a holomorphic function on a
connected open set is constant, or it maps open sets to open sets. -/
theorem open_mapping {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    (∃ w, ∀ z ∈ U, f z = w) ∨ ∀ V ⊆ U, IsOpen V → IsOpen (f '' V) :=
  (hf.analyticOnNhd hU).is_constant_or_isOpen hc

/-- **The maximum of the modulus** (§4.C): if `|f|` has a largest value at a
point inside a connected open set, `f` is constant there. -/
theorem maximum_modulus {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {c : ℂ} (hcU : c ∈ U)
    (hm : ∀ z ∈ U, ‖f z‖ ≤ ‖f c‖) : ∀ z ∈ U, f z = f c :=
  fun _ hz => eqOn_of_isPreconnected_of_isMaxOn_norm hc hU hf hcU
    (fun z hz => hm z hz) hz

/-- **Schwarz's lemma** (§4.C). Let `f` map the unit disc into the closed unit
disc, `f(0) = 0`. Then `|f(z)| ≤ |z|` and `|f'(0)| ≤ 1`; if `|f(z)| = |z|` at
one point `z ≠ 0`, then `f` is a rotation about `0`. -/
theorem schwarz {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (h0 : f 0 = 0) :
    (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ ‖z‖) ∧ ‖deriv f 0‖ ≤ 1 ∧
      ∀ a ∈ ball (0 : ℂ) 1, a ≠ 0 → ‖f a‖ = ‖a‖ →
        ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, f z = w * z := by
  have hmaps : MapsTo f (ball 0 1) (closedBall 0 1) :=
    fun z hz => mem_closedBall_zero_iff.2 (hm z hz)
  have hmaps' : MapsTo f (ball 0 1) (closedBall (f 0) 1) := by rwa [h0]
  refine ⟨fun z hz => norm_le_norm_of_mapsTo_ball hf hmaps h0
    (mem_ball_zero_iff.1 hz),
    norm_deriv_le_one_of_mapsTo_ball hf hmaps' one_pos, ?_⟩
  intro a ha ha0 hfa
  obtain ⟨w, hw, hwe⟩ := affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    hf hmaps' ⟨a, ha, by
      rw [dslope_of_ne _ ha0, slope_def_field, h0, sub_zero, sub_zero,
        norm_div, hfa, div_self (norm_ne_zero_iff.2 ha0), div_one]⟩
  refine ⟨w, by simpa using hw, fun z hz => ?_⟩
  have := hwe hz
  simpa [h0, mul_comm] using this

/-! ## Isolated singularities -/

/-- `f` is holomorphic near `c`, the point `c` itself excepted. -/
def IsolatedAt (f : ℂ → ℂ) (c : ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z

/-- **A removable singularity** (§5.A): if `f` is holomorphic and bounded near
`c`, the point `c` excepted, then `f` has a limit there, and with this value
at `c` it is holomorphic at `c` too. -/
theorem removable {f : ℂ → ℂ} {c : ℂ} (hf : IsolatedAt f c)
    (hb : ∃ M, ∀ᶠ z in 𝓝[≠] c, ‖f z‖ ≤ M) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ ∀ᶠ z in 𝓝[≠] c, f z = g z := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨s, hs, hsd⟩ := eventually_iff_exists_mem.1 (hf.and hM)
  obtain ⟨t, ht, hts⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hs
  have hd : DifferentiableOn ℂ f (t \ {c}) := fun z hz =>
    (hsd z (hts ⟨hz.1, hz.2⟩)).1.differentiableWithinAt
  have hbd : BddAbove (norm ∘ f '' (t \ {c})) :=
    ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact (hsd z (hts ⟨hz.1, hz.2⟩)).2⟩
  refine ⟨Function.update f c (limUnder (𝓝[≠] c) f),
    (differentiableOn_update_limUnder_of_bddAbove ht hd hbd).analyticAt ht,
    ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (Function.update_of_ne hz _ _).symm

/-- **`sin z / z` at `0`** (§5.A): the singularity is removable. -/
theorem sine_quotient :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = 1 ∧
      ∀ᶠ z in 𝓝[≠] 0, sin z / z = g z := by
  refine ⟨dslope sin 0, ?_, ?_, ?_⟩
  · have h : DifferentiableOn ℂ (dslope sin 0) univ :=
      (differentiableOn_dslope univ_mem).2
        differentiable_sin.differentiableOn
    exact h.analyticAt univ_mem
  · rw [dslope_same, Complex.deriv_sin, cos_zero]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [dslope_of_ne _ hz, slope_def_field, sin_zero, sub_zero, sub_zero]

/-- **A pole** (§5.A): if `|f(z)| → ∞` when `z → c`, then
`f(z) = g(z)/(z - c)ᵐ` near `c`, with `m ≥ 1`, `g` holomorphic at `c` and
`g(c) ≠ 0`. -/
theorem pole_form {f : ℂ → ℂ} {c : ℂ} (hf : IsolatedAt f c)
    (hinf : Tendsto (fun z => ‖f z‖) (𝓝[≠] c) atTop) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ g c ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] c, f z = g z / (z - c) ^ m := by
  -- `1/f` is bounded, and its extension `h` vanishes at `c`
  have hne : ∀ᶠ z in 𝓝[≠] c, f z ≠ 0 := by
    filter_upwards [hinf.eventually_gt_atTop 0] with z hz
    exact norm_pos_iff.1 hz
  have h1 : IsolatedAt (fun z => (f z)⁻¹) c := by
    filter_upwards [hf, hne] with z hz hz0
    exact hz.inv hz0
  obtain ⟨h, hh, hhe⟩ := removable h1 ⟨1, by
    filter_upwards [hinf.eventually_ge_atTop 1] with z hz
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hz⟩
  have hhc : h c = 0 := by
    have h2 : Tendsto (fun z => ‖(f z)⁻¹‖) (𝓝[≠] c) (𝓝 0) := by
      refine hinf.inv_tendsto_atTop.congr fun z => ?_
      simp
    have h3 : Tendsto (fun z => ‖h z‖) (𝓝[≠] c) (𝓝 ‖h c‖) :=
      hh.continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
    have h4 := tendsto_nhds_unique (h3.congr' (hhe.mono fun z hz => by
      rw [hz])) h2
    exact norm_eq_zero.1 h4
  have hnz : ¬ ∀ᶠ z in 𝓝 c, h z = 0 := by
    intro h0
    have h2 : ∀ᶠ z in 𝓝[≠] c, False := by
      filter_upwards [h0.filter_mono nhdsWithin_le_nhds, hhe, hne]
        with z hz hz1 hz2
      rw [hz] at hz1
      exact inv_ne_zero hz2 hz1
    exact h2.exists.elim fun _ h => h
  obtain ⟨m, k, hk, hk0, hke⟩ :=
    hh.exists_eventuallyEq_pow_smul_ne_zero_iff.2 hnz
  have hm : m ≠ 0 := by
    rintro rfl
    have := hke.self_of_nhds
    rw [hhc] at this
    simp only [pow_zero, one_smul] at this
    exact hk0 this.symm
  refine ⟨m, Nat.one_le_iff_ne_zero.2 hm, fun z => (k z)⁻¹, hk.inv hk0,
    inv_ne_zero hk0, ?_⟩
  filter_upwards [hke.filter_mono nhdsWithin_le_nhds, hhe] with z hz hz1
  rw [← inv_inv (f z), hz1, hz, smul_eq_mul, mul_inv, div_eq_mul_inv,
    mul_comm]

/-- **Three kinds of singularities** (§5.A), with the theorem of Casorati and
Weierstrass. Near an isolated singularity `c` either `f` agrees with a
function holomorphic at `c`, or `|f| → ∞`, or in every neighbourhood of `c`
the values of `f` come arbitrarily near to every complex number. -/
theorem three_kinds {f : ℂ → ℂ} {c : ℂ} (hf : IsolatedAt f c) :
    (∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ ∀ᶠ z in 𝓝[≠] c, f z = g z) ∨
      Tendsto (fun z => ‖f z‖) (𝓝[≠] c) atTop ∨
      ∀ w : ℂ, ∀ ε > 0, ∃ᶠ z in 𝓝[≠] c, ‖f z - w‖ < ε := by
  by_cases hd : ∀ w : ℂ, ∀ ε > 0, ∃ᶠ z in 𝓝[≠] c, ‖f z - w‖ < ε
  · exact Or.inr (Or.inr hd)
  push Not at hd
  obtain ⟨w, ε, hε, hw⟩ := hd
  -- `1/(f - w)` is bounded by `1/ε`
  have h0 : ∀ᶠ z in 𝓝[≠] c, f z - w ≠ 0 := by
    filter_upwards [hw] with z hz h
    rw [h, norm_zero] at hz
    linarith
  have h1 : IsolatedAt (fun z => (f z - w)⁻¹) c := by
    filter_upwards [hf, h0] with z hz hz0
    exact (hz.sub_const w).inv hz0
  obtain ⟨h, hh, hhe⟩ := removable h1 ⟨ε⁻¹, by
    filter_upwards [hw] with z hz
    rw [norm_inv]
    exact inv_anti₀ hε hz⟩
  have hfe : ∀ᶠ z in 𝓝[≠] c, f z = w + (h z)⁻¹ := by
    filter_upwards [hhe] with z hz
    rw [← hz, inv_inv]
    ring
  by_cases hhc : h c = 0
  · refine Or.inr (Or.inl ?_)
    have h2 : Tendsto h (𝓝[≠] c) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := hh.continuousAt.tendsto
        rw [hhc] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [hhe, h0] with z hz hz0
        rw [mem_compl_singleton_iff, ← hz]
        exact inv_ne_zero hz0
    have h3 := tendsto_norm_inv_nhdsNE_zero_atTop.comp h2
    have h4 := tendsto_atTop_add_const_right _ (-‖w‖) h3
    refine tendsto_atTop_mono' _ ?_ h4
    filter_upwards [hfe] with z hz
    have h5 : ‖(h z)⁻¹‖ ≤ ‖f z‖ + ‖w‖ := by
      have : (h z)⁻¹ = f z - w := by rw [hz]; ring
      rw [this]
      exact norm_sub_le _ _
    simp only [Function.comp_apply]
    linarith
  · exact Or.inl ⟨fun z => w + (h z)⁻¹,
      analyticAt_const.add (hh.inv hhc), hfe⟩

/-- **`e^{1/z}` near `0`** (§5.A): in every disc around `0`, however small,
it takes every value except `0`, and each of them infinitely often. -/
theorem essential_example {w : ℂ} (hw : w ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    {z : ℂ | z ≠ 0 ∧ ‖z‖ < ε ∧ exp (1 / z) = w}.Infinite := by
  obtain ⟨K, hK⟩ := exists_nat_gt (ε⁻¹ + ‖log w‖)
  set u : ℕ → ℂ := fun k => log w + ((k + K : ℕ) : ℂ) * (2 * π * I) with hu
  have hn : ∀ k, ε⁻¹ < ‖u k‖ := by
    intro k
    have h1 : ‖((k + K : ℕ) : ℂ) * (2 * π * I)‖ = (k + K) * (2 * π) := by
      simp [abs_of_pos Real.pi_pos]
      exact_mod_cast norm_natCast (k + K)
    have h2 : ‖((k + K : ℕ) : ℂ) * (2 * π * I)‖ ≤ ‖u k‖ + ‖log w‖ := by
      have h3 : ((k + K : ℕ) : ℂ) * (2 * π * I) = u k - log w := by
        simp [hu]
      rw [h3]
      exact norm_sub_le _ _
    rw [h1] at h2
    have h4 := Real.pi_gt_three
    have h5 : (0 : ℝ) ≤ k := k.cast_nonneg
    have h6 : (0 : ℝ) ≤ K := K.cast_nonneg
    nlinarith
  have hu0 : ∀ k, u k ≠ 0 := fun k => norm_pos_iff.1
    ((inv_pos.2 hε).trans (hn k))
  refine infinite_of_injective_forall_mem (f := fun k => (u k)⁻¹) ?_ ?_
  · intro j k hjk
    have h1 : u j = u k := inv_injective hjk
    have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have h3 := mul_right_cancel₀ h2 (add_left_cancel h1)
    have h4 : j + K = k + K := by exact_mod_cast h3
    omega
  · intro k
    refine ⟨inv_ne_zero (hu0 k), ?_, ?_⟩
    · rw [norm_inv]
      exact inv_lt_of_inv_lt₀ hε (hn k)
    · rw [one_div, inv_inv, hu]
      simp only
      rw [exp_add, exp_log hw, exp_nat_mul_two_pi_mul_I, mul_one]

/-- **The three directions** (§5.A): `|e^{1/z}|` tends to `∞` along the
positive real axis and to `0` along the negative one, and it is `1` on the
imaginary axis. -/
theorem essential_axes :
    Tendsto (fun x : ℝ => ‖exp (1 / (x : ℂ))‖) (𝓝[>] 0) atTop ∧
      Tendsto (fun x : ℝ => ‖exp (1 / (x : ℂ))‖) (𝓝[<] 0) (𝓝 0) ∧
      ∀ y : ℝ, ‖exp (1 / (y * I))‖ = 1 := by
  have h : ∀ x : ℝ, ‖exp (1 / (x : ℂ))‖ = Real.exp x⁻¹ := by
    intro x
    rw [norm_exp, one_div, ← ofReal_inv, ofReal_re]
  refine ⟨?_, ?_, fun y => ?_⟩
  · simp only [h]
    exact Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero
  · simp only [h]
    exact Real.tendsto_exp_atBot.comp tendsto_inv_nhdsLT_zero
  · have h1 : 1 / ((y : ℂ) * I) = ((-y⁻¹ : ℝ) : ℂ) * I := by
      rw [one_div, mul_inv, inv_I]
      push_cast
      ring
    rw [h1, norm_exp_ofReal_mul_I]

/-! ## Laurent's series -/

/-- **Cauchy's formula for a ring** (§5.B): the value between two circles is
the difference of two integrals. -/
theorem ring_formula {f : ℂ → ℂ} {c w : ℂ} {r R : ℝ} (hr : 0 < r)
    (hrw : r < ‖w - c‖) (hwR : ‖w - c‖ < R)
    (hf : ContinuousOn f (closedBall c R \ ball c r))
    (hd : ∀ z ∈ ball c R \ closedBall c r, DifferentiableAt ℂ f z) :
    (∮ z in C(c, R), f z / (z - w)) - ∮ z in C(c, r), f z / (z - w) =
      2 * π * I * f w := by
  have hR : 0 < R := hr.trans (hrw.trans hwR)
  have hopen : IsOpen (ball c R \ closedBall c r) :=
    isOpen_ball.sdiff isClosed_closedBall
  have hwm : w ∈ ball c R \ closedBall c r :=
    ⟨mem_ball_iff_norm.2 hwR, fun h =>
      hrw.not_ge (mem_closedBall_iff_norm.1 h)⟩
  have hsub : ball c R \ closedBall c r ⊆ closedBall c R \ ball c r :=
    sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  have hnhds : closedBall c R \ ball c r ∈ 𝓝 w :=
    mem_of_superset (hopen.mem_nhds hwm) hsub
  have hcont : ContinuousOn (dslope f w) (closedBall c R \ ball c r) :=
    (continuousOn_dslope hnhds).2 ⟨hf, hd w hwm⟩
  have h1 := circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr (hrw.trans hwR).le (countable_singleton w) hcont fun z hz =>
      (differentiableAt_dslope_of_ne hz.2).2 (hd z hz.1)
  -- away from `w` the quotient of differences splits into two parts
  have h2 : ∀ ρ : ℝ, 0 < ρ → ρ ≠ ‖w - c‖ →
      sphere c ρ ⊆ closedBall c R \ ball c r →
      ∮ z in C(c, ρ), dslope f w z = (∮ z in C(c, ρ), f z / (z - w)) -
        f w * ∮ z in C(c, ρ), (z - w)⁻¹ := by
    intro ρ hρ hρw hρs
    have hzw : ∀ z ∈ sphere c ρ, z ≠ w := by
      rintro z hz rfl
      exact hρw (mem_sphere_iff_norm.1 hz).symm
    have hinv : ContinuousOn (fun z => (z - w)⁻¹) (sphere c ρ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun z hz =>
        sub_ne_zero.2 (hzw z hz)
    have hi1 : CircleIntegrable (fun z => f z / (z - w)) c ρ :=
      ContinuousOn.circleIntegrable hρ.le ((hf.mono hρs).div
        (continuousOn_id.sub continuousOn_const)
        fun z hz => sub_ne_zero.2 (hzw z hz))
    have hi2 : CircleIntegrable (fun z => f w * (z - w)⁻¹) c ρ :=
      ContinuousOn.circleIntegrable hρ.le (continuousOn_const.mul hinv)
    rw [← circleIntegral.integral_const_mul,
      ← circleIntegral.integral_sub hi1 hi2]
    refine circleIntegral.integral_congr hρ.le fun z hz => ?_
    rw [dslope_of_ne _ (hzw z hz), slope_def_field]
    ring
  rw [h2 R hR hwR.ne' fun z hz => by
      have := mem_sphere_iff_norm.1 hz
      exact ⟨sphere_subset_closedBall hz, fun h => by
        have := mem_ball_iff_norm.1 h
        linarith⟩,
    h2 r hr hrw.ne fun z hz => by
      have := mem_sphere_iff_norm.1 hz
      exact ⟨mem_closedBall_iff_norm.2 (by linarith), fun h => by
        have := mem_ball_iff_norm.1 h
        linarith⟩,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_iff_norm.2 hwR)]
    at h1
  have h3 : ∮ z in C(c, r), (z - w)⁻¹ = 0 := by
    have hout : w ∉ closedBall c r := hwm.2
    simpa using Logarithm.circle_outside hr.le hout
  rw [h3] at h1
  linear_combination h1

/-- The inner part of the ring as a series of negative powers. -/
theorem inner_series {f : ℂ → ℂ} {c w : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : CircleIntegrable f c r) (hw : r < ‖w - c‖) :
    HasSum (fun m : ℕ => ∮ z in C(c, r),
        ((z - c) / (w - c)) ^ m • (w - c)⁻¹ • f z)
      (∮ z in C(c, r), (w - z)⁻¹ • f z) := by
  have hw0 : 0 < ‖w - c‖ := hr.trans hw
  have hwc : w - c ≠ 0 := norm_pos_iff.1 hw0
  have hq : r / ‖w - c‖ ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg hr.le hw0.le, (div_lt_one hw0).2 hw⟩
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun m θ => r * ‖w - c‖⁻¹ * ‖f (circleMap c r θ)‖ *
      (r / ‖w - c‖) ^ m) (fun m => ?_) (fun m => ?_) ?_ ?_ ?_
  · simp only [deriv_circleMap, smul_eq_mul]
    refine (Measurable.aestronglyMeasurable ?_).mul
      ((Measurable.aestronglyMeasurable ?_).mul
        (aestronglyMeasurable_const.mul hf.def'.1)) <;> fun_prop
  · refine Eventually.of_forall fun θ _ => le_of_eq ?_
    simp only [deriv_circleMap, norm_smul, norm_mul, norm_pow, norm_div,
      norm_inv, circleMap_sub_center, norm_circleMap_zero, norm_I, mul_one,
      abs_of_pos hr]
    ring
  · exact Eventually.of_forall fun _ _ =>
      (summable_geometric_of_lt_one hq.1 hq.2).mul_left _
  · simpa only [tsum_mul_left, tsum_geometric_of_lt_one hq.1 hq.2] using
      (hf.norm.const_mul (r * ‖w - c‖⁻¹)).mul_const _
  · refine Eventually.of_forall fun θ _ => HasSum.const_smul _ ?_
    simp only [smul_smul]
    refine HasSum.smul_const ?_ _
    have h1 : ‖(circleMap c r θ - c) / (w - c)‖ < 1 := by
      simpa [abs_of_pos hr] using hq.2
    convert (hasSum_geometric_of_norm_lt_one h1).mul_right (w - c)⁻¹ using 1
    have h2 : w - circleMap c r θ ≠ 0 := by
      intro h
      have h3 : w = circleMap c r θ := sub_eq_zero.1 h
      rw [h3, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr] at hw
      exact lt_irrefl _ hw
    rw [← mul_inv, sub_mul, div_mul_cancel₀ _ hwc, one_mul,
      sub_sub_sub_cancel_right]

/-- The coefficient `a_n` of Laurent's series of `f` about `c`, computed on
the circle of the radius `ρ`. -/
noncomputable def laurentCoeff (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) (n : ℤ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ z in C(c, ρ), f z / (z - c) ^ (n + 1)

/-- **What is left after the integration** (§5.B): the integral over the
circle is `2πi` times the coefficient of `1/(z - c)`. -/
theorem residue_formula (f : ℂ → ℂ) (c : ℂ) (ρ : ℝ) :
    ∮ z in C(c, ρ), f z = 2 * π * I * laurentCoeff f c ρ (-1) := by
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [laurentCoeff, neg_add_cancel, mul_inv_cancel_left₀ hpi]
  simp only [zpow_zero, div_one]

/-- The open ring `r < |z - c| < R`. -/
def openRing (c : ℂ) (r R : ℝ) : Set ℂ := {z | r < ‖z - c‖ ∧ ‖z - c‖ < R}

theorem isOpen_openRing (c : ℂ) (r R : ℝ) : IsOpen (openRing c r R) := by
  have h : Continuous fun z : ℂ => ‖z - c‖ := by fun_prop
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

/-- **The radius does not matter** (§5.B): two circles of the ring give the
same coefficient. -/
theorem coeff_radius {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hf : DifferentiableOn ℂ f (openRing c r R)) {ρ σ : ℝ} (hr0 : 0 ≤ r)
    (h1 : r < ρ) (h2 : ρ ≤ σ) (h3 : σ < R) (n : ℤ) :
    laurentCoeff f c σ n = laurentCoeff f c ρ n := by
  have hρ : 0 < ρ := hr0.trans_lt h1
  have hsub : closedBall c σ \ ball c ρ ⊆ openRing c r R := by
    rintro z ⟨hz1, hz2⟩
    rw [mem_closedBall_iff_norm] at hz1
    rw [mem_ball_iff_norm, not_lt] at hz2
    exact ⟨h1.trans_le hz2, hz1.trans_lt h3⟩
  have hd : DifferentiableOn ℂ (fun z => f z / (z - c) ^ (n + 1))
      (openRing c r R) := by
    intro z hz
    have h0 : z - c ≠ 0 := norm_pos_iff.1 (hr0.trans_lt hz.1)
    exact (hf z hz).div (((differentiableAt_id.sub_const c).zpow
      (Or.inl h0)).differentiableWithinAt) (zpow_ne_zero _ h0)
  rw [laurentCoeff, laurentCoeff,
    circleIntegral_eq_of_differentiable_on_annulus_off_countable hρ h2
      countable_empty (hd.continuousOn.mono hsub) fun z hz =>
        hd.differentiableAt ((isOpen_openRing c r R).mem_nhds (hsub
          (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
            hz.1)))]

/-- **Laurent's theorem** (§5.B). A function holomorphic in the ring
`r < |z - c| < R` is there the sum of a series of powers of `z - c` with
positive and negative exponents; the coefficients are integrals over any
circle of the ring. -/
theorem laurent {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr0 : 0 ≤ r)
    (hf : DifferentiableOn ℂ f (openRing c r R)) {ρ : ℝ} (hρ1 : r < ρ)
    (hρ2 : ρ < R) {w : ℂ} (hw : w ∈ openRing c r R) :
    HasSum (fun n : ℤ => laurentCoeff f c ρ n * (w - c) ^ n) (f w) := by
  obtain ⟨s, hs1, hs2⟩ := exists_between hw.1
  obtain ⟨S, hS1, hS2⟩ := exists_between hw.2
  have hs : 0 < s := hr0.trans_lt hs1
  have hS : 0 < S := hs.trans (hs2.trans hS1)
  have hwc : w - c ≠ 0 := norm_pos_iff.1 (hs.trans hs2)
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcoeff : ∀ σ, r < σ → σ < R → ∀ n,
      laurentCoeff f c σ n = laurentCoeff f c ρ n := by
    intro σ h1 h2 n
    rcases le_total ρ σ with h | h
    · exact coeff_radius hf hr0 hρ1 h h2 n
    · exact (coeff_radius hf hr0 h1 h hρ2 n).symm
  have hsub : closedBall c S \ ball c s ⊆ openRing c r R := by
    rintro z ⟨hz1, hz2⟩
    rw [mem_closedBall_iff_norm] at hz1
    rw [mem_ball_iff_norm, not_lt] at hz2
    exact ⟨hs1.trans_le hz2, hz1.trans_lt hS2⟩
  have hsph : ∀ σ, s ≤ σ → σ ≤ S → sphere c σ ⊆ openRing c r R := by
    intro σ h1 h2 z hz
    have := mem_sphere_iff_norm.1 hz
    exact ⟨by linarith, by linarith⟩
  have hint : ∀ σ, s ≤ σ → σ ≤ S → CircleIntegrable f c σ := fun σ h1 h2 =>
    (hf.continuousOn.mono (hsph σ h1 h2)).circleIntegrable (hs.le.trans h1)
  have hring := ring_formula hs hs2 hS1 (hf.continuousOn.mono hsub)
    fun z hz => hf.differentiableAt ((isOpen_openRing c r R).mem_nhds
      (hsub (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
        hz)))
  have houter := hasSum_two_pi_I_cauchyPowerSeries_integral
    (hint S (hs2.trans hS1).le le_rfl) hS1
  have hinner := inner_series hs (hint s le_rfl (hs2.trans hS1).le) hs2
  have h1 : HasSum (fun n : ℕ => 2 * π * I *
      (laurentCoeff f c ρ n * (w - c) ^ (n : ℤ)))
      (∮ z in C(c, S), f z / (z - w)) := by
    convert houter using 1
    · funext n
      rw [← hcoeff S (hs1.trans (hs2.trans hS1)) hS2, laurentCoeff,
        ← mul_assoc, mul_inv_cancel_left₀ hpi, mul_comm,
        ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hS.le fun z _ => ?_
      simp only [smul_eq_mul, zpow_natCast, div_pow]
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, pow_succ]
      field_simp
    · refine circleIntegral.integral_congr hS.le fun z _ => ?_
      simp only [smul_eq_mul, add_sub_cancel]
      ring
  have h2 : HasSum (fun n : ℕ => 2 * π * I *
      (laurentCoeff f c ρ (-(n + 1 : ℤ)) * (w - c) ^ (-(n + 1 : ℤ))))
      (-∮ z in C(c, s), f z / (z - w)) := by
    convert hinner using 1
    · funext n
      rw [← hcoeff s hs1 (hs2.trans (hS1.trans hS2)), laurentCoeff,
        ← mul_assoc, mul_inv_cancel_left₀ hpi, mul_comm,
        ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hs.le fun z _ => ?_
      simp only [smul_eq_mul, div_pow]
      rw [show (-(n + 1 : ℤ) + 1) = -(n : ℤ) by ring, zpow_neg,
        zpow_neg, zpow_natCast,
        show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
        zpow_natCast, pow_succ]
      field_simp
    · rw [← neg_one_mul, ← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr hs.le fun z _ => ?_
      simp only [smul_eq_mul]
      rw [← neg_sub z w, inv_neg]
      ring
  have h3 := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => 2 * π * I *
    (laurentCoeff f c ρ n * (w - c) ^ n)) h1 h2
  rw [← sub_eq_add_neg, hring] at h3
  have h4 := h3.mul_left (2 * π * I)⁻¹
  simpa only [inv_mul_cancel_left₀ hpi] using h4

/-- **The coefficients can be read from any expansion** (§5.B): if a series
of powers with positive and negative exponents has the sum `f` in the ring,
its coefficients are the integrals of Laurent's theorem. -/
theorem laurent_unique {f : ℂ → ℂ} {c : ℂ} {r R : ℝ} (hr0 : 0 ≤ r)
    {b : ℤ → ℂ} (h : ∀ z ∈ openRing c r R,
      HasSum (fun n : ℤ => b n * (z - c) ^ n) (f z)) {ρ : ℝ}
    (hρ1 : r < ρ) (hρ2 : ρ < R) (m : ℤ) : laurentCoeff f c ρ m = b m := by
  obtain ⟨s, hs1, hs2⟩ := exists_between hρ1
  obtain ⟨S, hS1, hS2⟩ := exists_between hρ2
  have hs : 0 < s := hr0.trans_lt hs1
  have hρ : 0 < ρ := hs.trans hs2
  have hS : 0 < S := hρ.trans hS1
  -- the terms are bounded on the circles of the radii `s` and `S`
  have hbd : ∀ σ, r < σ → σ < R → 0 < σ → ∃ C, ∀ n, ‖b n‖ * σ ^ n ≤ C := by
    intro σ h1 h2 h3
    have hσ : ‖c + (σ : ℂ) - c‖ = σ := by simp [abs_of_pos h3]
    have h4 := (h (c + σ) ⟨by rwa [hσ], by rwa [hσ]⟩).summable
    obtain ⟨C, hC⟩ :=
      h4.tendsto_cofinite_zero.norm.bddAbove_range_of_cofinite
    refine ⟨C, fun n => ?_⟩
    have h5 := hC ⟨n, rfl⟩
    simpa [abs_of_pos h3] using h5
  obtain ⟨C, hC⟩ := hbd s hs1 (hs2.trans hρ2) hs
  obtain ⟨D, hD⟩ := hbd S (hρ1.trans hS1) hS2 hS
  set q : ℝ := max (ρ / S) (s / ρ) with hq
  have hq1 : q < 1 := max_lt ((div_lt_one hS).2 hS1) ((div_lt_one hρ).2 hs2)
  have hq0 : 0 ≤ q := le_max_of_le_left (div_nonneg hρ.le hS.le)
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (zpow_pos hs 0).le).trans
    (hC 0)
  have hD0 : 0 ≤ D := (mul_nonneg (norm_nonneg _) (zpow_pos hS 0).le).trans
    (hD 0)
  have hB : ∀ n : ℤ, ‖b n‖ * ρ ^ n ≤ (C + D) * q ^ n.natAbs := by
    intro n
    rcases le_total 0 n with hn | hn
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have h1 := hD k
      rw [zpow_natCast] at h1
      rw [zpow_natCast, Int.natAbs_natCast]
      calc ‖b k‖ * ρ ^ k = ‖b k‖ * S ^ k * (ρ / S) ^ k := by
            rw [div_pow]
            field_simp
        _ ≤ D * q ^ k := by
            gcongr
            exact le_max_left _ _
        _ ≤ (C + D) * q ^ k := by
            gcongr
            linarith
    · obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat hn
      have h1 := hC (-k)
      rw [zpow_neg, zpow_natCast] at h1
      rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      calc ‖b (-k)‖ * (ρ ^ k)⁻¹ = ‖b (-k)‖ * (s ^ k)⁻¹ * (s / ρ) ^ k := by
            rw [div_pow]
            field_simp
        _ ≤ C * q ^ k := by
            gcongr
            exact le_max_right _ _
        _ ≤ (C + D) * q ^ k := by
            gcongr
            linarith
  have hsum : Summable fun n : ℤ => q ^ n.natAbs := by
    refine Summable.of_nat_of_neg ?_ ?_ <;>
      simpa using summable_geometric_of_lt_one hq0 hq1
  have key : HasSum
      (fun n : ℤ => ∮ z in C(c, ρ), b n * (z - c) ^ (n - m - 1))
      (∮ z in C(c, ρ), f z / (z - c) ^ (m + 1)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ρ * ((C + D) * q ^ n.natAbs * ρ ^ (-m - 1)))
      (fun n => ?_) (fun n => ?_) ?_ ?_ ?_
    · simp only [deriv_circleMap, smul_eq_mul]
      refine Measurable.aestronglyMeasurable ?_
      fun_prop
    · refine Eventually.of_forall fun θ _ => ?_
      have h1 : ρ ^ (n - m - 1) = ρ ^ n * ρ ^ (-m - 1) := by
        rw [← zpow_add₀ hρ.ne']
        congr 1
        ring
      simp only [deriv_circleMap, norm_smul, norm_mul, norm_zpow,
        circleMap_sub_center, norm_circleMap_zero, norm_I, mul_one,
        abs_of_pos hρ]
      rw [h1, ← mul_assoc ‖b n‖]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB n)
        (zpow_pos hρ _).le) hρ.le
    · exact Eventually.of_forall fun _ _ =>
        ((hsum.mul_left _).mul_right _).mul_left _
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => HasSum.const_smul _ ?_
      have h1 : ‖circleMap c ρ θ - c‖ = ρ := by
        rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ]
      have h0 : circleMap c ρ θ - c ≠ 0 := by
        rw [← norm_pos_iff, h1]
        exact hρ
      have h2 := (h (circleMap c ρ θ) ⟨by rwa [h1], by rwa [h1]⟩).div_const
        ((circleMap c ρ θ - c) ^ (m + 1))
      convert h2 using 2 with n
      rw [mul_div_assoc, ← zpow_sub₀ h0]
      ring_nf
  have hval : ∀ n : ℤ, ∮ z in C(c, ρ), b n * (z - c) ^ (n - m - 1) =
      if n = m then b m * (2 * π * I) else 0 := by
    intro n
    rw [circleIntegral.integral_const_mul]
    split_ifs with hn
    · subst hn
      rw [show n - n - 1 = -1 by ring]
      simp only [zpow_neg_one]
      rw [circleIntegral.integral_sub_center_inv c hρ.ne']
    · rw [circleIntegral.integral_sub_zpow_of_ne (by omega), mul_zero]
  simp only [hval] at key
  have h1 := key.unique (hasSum_ite_eq m _)
  rw [laurentCoeff, h1, mul_comm (b m), inv_mul_cancel_left₀
    (by simp [Real.pi_ne_zero])]

/-! ## Computed examples -/

/-- **`eᶻ/(z - 1)` around `|z| = 2`** (§3.A): the formula of Cauchy with
`f = eᶻ`, `w = 1` gives `2πi e`. -/
theorem exp_over_circle : ∮ z in C(0, 2), exp z / (z - 1) =
    2 * π * I * exp 1 :=
  cauchy_formula continuous_exp.continuousOn
    differentiable_exp.differentiableOn (by simp)

/-- **The Gaussian along a parallel line** (§2.B): the integral of `e^{-z²}`
over the line `z = x + ib` does not depend on `b`. The real part gives the
integral of `e^{-x²} cos 2bx`. -/
theorem gaussian_shifted (b : ℝ) :
    ∫ x : ℝ, exp (-(x + b * I) ^ 2) = √π ∧
      ∫ x : ℝ, Real.exp (-x ^ 2) * Real.cos (2 * b * x) =
        √π * Real.exp (-b ^ 2) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I
    (b := 1) (by simp) b
  have h1 : ∫ x : ℝ, exp (-(x + b * I) ^ 2) = √π := by
    have h2 : ((π : ℂ) / 1) ^ (1 / 2 : ℂ) = ((√π : ℝ) : ℂ) := by
      rw [div_one, Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
      norm_num
    rw [← h2, ← h]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [neg_mul, one_mul]
  refine ⟨h1, ?_⟩
  have h3 : ∀ x : ℝ, Real.exp (-x ^ 2) * Real.cos (2 * b * x) =
      (exp (-(x + b * I) ^ 2)).re * Real.exp (-b ^ 2) := by
    intro x
    have h4 : -((x : ℂ) + b * I) ^ 2 =
        ((-x ^ 2 + b ^ 2 : ℝ) : ℂ) + ((-(2 * b * x) : ℝ) : ℂ) * I := by
      push_cast
      linear_combination -(b : ℂ) ^ 2 * I_sq
    rw [h4, exp_re]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
    rw [Real.cos_neg, Real.exp_add, Real.exp_neg (b ^ 2)]
    field_simp
  have hint : Integrable fun x : ℝ => exp (-(x + b * I) ^ 2) := by
    by_contra hni
    rw [integral_undef hni] at h1
    have : (√π : ℝ) = 0 := by exact_mod_cast h1.symm
    exact (Real.sqrt_pos.2 Real.pi_pos).ne' this
  simp only [h3]
  rw [integral_mul_const]
  congr 1
  have h5 := reCLM.integral_comp_comm hint
  simp only [reCLM_apply] at h5
  rw [h5, h1, ofReal_re]

/-- **One function, two rings** (§5.B): `1/(z(z - 1))` is
`-1/z - 1 - z - z² - …` for `0 < |z| < 1` and `1/z² + 1/z³ + …` for
`|z| > 1`. Its integral is `-2πi` over a circle around `0` of a radius below
`1`, and `0` when the radius is above `1`. -/
theorem two_rings :
    (∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → HasSum (fun n : ℕ => -z ^ n)
        (1 / (z * (z - 1)) + 1 / z)) ∧
      (∀ z : ℂ, 1 < ‖z‖ → HasSum (fun n : ℕ => 1 / z ^ (n + 2))
        (1 / (z * (z - 1)))) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        ∮ z in C(0, ρ), 1 / (z * (z - 1)) = -(2 * π * I)) ∧
      ∀ ρ : ℝ, 1 < ρ → ∮ z in C(0, ρ), 1 / (z * (z - 1)) = 0 := by
  refine ⟨fun z h0 hz => ?_, fun z hz => ?_, fun ρ h0 h1 => ?_,
    fun ρ h1 => ?_⟩
  · have h1 : z - 1 ≠ 0 := by
      rintro h
      rw [sub_eq_zero.1 h, norm_one] at hz
      exact lt_irrefl _ hz
    convert (hasSum_geometric_of_norm_lt_one hz).neg using 1
    have h2 : 1 - z ≠ 0 := by
      rw [← neg_sub]
      exact neg_ne_zero.2 h1
    field_simp
    ring
  · have h0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
    have h1 : z - 1 ≠ 0 := by
      rintro h
      rw [sub_eq_zero.1 h, norm_one] at hz
      exact lt_irrefl _ hz
    have h2 : ‖z⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hz
    convert (hasSum_geometric_of_norm_lt_one h2).mul_left (z ^ 2)⁻¹ using 1
    · funext n
      rw [inv_pow, ← mul_inv, ← pow_add, one_div, add_comm]
    · have h3 : 1 - z⁻¹ = (z - 1) / z := by field_simp
      rw [h3]
      field_simp
  · have hne : ∀ z ∈ closedBall (0 : ℂ) ρ, z - 1 ≠ 0 := by
      intro z hz h
      rw [mem_closedBall_zero_iff, sub_eq_zero.1 h, norm_one] at hz
      linarith
    have hd : DifferentiableOn ℂ (fun z : ℂ => (z - 1)⁻¹)
        (closedBall 0 ρ) := by
      intro z hz
      have h2 := hne z hz
      exact (by fun_prop (disch := exact h2) : DifferentiableAt ℂ
        (fun z : ℂ => (z - 1)⁻¹) z).differentiableWithinAt
    have h2 := cauchy_formula hd.continuousOn
      (hd.mono ball_subset_closedBall) (mem_ball_self h0)
    have h3 : ∮ z in C(0, ρ), 1 / (z * (z - 1)) =
        ∮ z in C(0, ρ), (z - 1)⁻¹ / (z - 0) := by
      refine circleIntegral.integral_congr h0.le fun z _ => ?_
      simp only [sub_zero, mul_inv, div_eq_mul_inv]
      ring
    rw [h3, h2]
    norm_num
  · have hρ : 0 < ρ := one_pos.trans h1
    have ha : (0 : ℂ) ∈ ball 0 ρ := mem_ball_self hρ
    have hb : (1 : ℂ) ∈ ball 0 ρ := by simpa using h1
    have hi : ∀ w ∈ ball (0 : ℂ) ρ,
        CircleIntegrable (fun z => (z - w)⁻¹) 0 ρ := fun w hw =>
      circleIntegrable_sub_inv_iff.2 (Or.inr (by
        rw [abs_of_pos hρ, mem_sphere]
        exact (mem_ball.1 hw).ne))
    have h2 : ∮ z in C(0, ρ), 1 / (z * (z - 1)) =
        ∮ z in C(0, ρ), ((z - 1)⁻¹ - (z - 0)⁻¹) := by
      refine circleIntegral.integral_congr hρ.le fun z hz => ?_
      have h3 : ‖z‖ = ρ := mem_sphere_zero_iff_norm.1 hz
      have h4 : z ≠ 0 := norm_pos_iff.1 (h3 ▸ hρ)
      have h5 : z - 1 ≠ 0 := by
        intro h
        rw [sub_eq_zero.1 h, norm_one] at h3
        exact h1.ne h3
      simp only [sub_zero]
      field_simp
      ring
    rw [h2, circleIntegral.integral_sub (hi 1 hb) (hi 0 ha),
      circleIntegral.integral_sub_inv_of_mem_ball hb,
      circleIntegral.integral_sub_inv_of_mem_ball ha, sub_self]

/-- **`e^{1/z}` around `0`** (§5.B): the coefficient of `1/z` in the series
`Σ 1/(n! zⁿ)` is `1`, so the integral over every circle around `0` is
`2πi`. -/
theorem essential_integral {ρ : ℝ} (hρ : 0 < ρ) :
    ∮ z in C(0, ρ), exp (1 / z) = 2 * π * I := by
  set b : ℤ → ℂ := fun n =>
    if n ≤ 0 then ((n.natAbs.factorial : ℂ))⁻¹ else 0 with hb
  have h : ∀ z ∈ openRing 0 0 (ρ + 1),
      HasSum (fun n : ℤ => b n * (z - 0) ^ n) (exp (1 / z)) := by
    intro z _
    have h1 : HasSum (fun n : ℕ => (1 / z) ^ n / n.factorial)
        (exp (1 / z)) := by
      have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℂ) (1 / z)
      rwa [← exp_eq_exp_ℂ] at this
    have hinj : Function.Injective fun n : ℕ => -(n : ℤ) := by
      intro m n h
      simpa using h
    refine (hinj.hasSum_iff ?_).1 ?_
    · intro n hn
      have : ¬ n ≤ 0 := by
        intro h
        obtain ⟨k, rfl⟩ := Int.exists_eq_neg_ofNat h
        exact hn ⟨k, rfl⟩
      simp [hb, this]
    · refine h1.congr_fun fun n => ?_
      simp [hb, div_eq_mul_inv, mul_comm]
  have h2 := laurent_unique le_rfl h hρ (lt_add_one ρ) (-1)
  have h3 : b (-1) = 1 := by simp [hb]
  rw [h3, laurentCoeff] at h2
  simp only [neg_add_cancel, zpow_zero, div_one] at h2
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rwa [inv_mul_eq_iff_eq_mul₀ hpi, mul_one] at h2

/-! ## The answers of the exercises -/

/-- Exercise 1: `∮ eᶻ/z³ dz = πi` over the unit circle. -/
theorem ex_cube : ∮ z in C(0, 1), exp z / z ^ 3 = π * I := by
  have h := derivative_formula (f := exp) (c := 0) (R := 1)
    continuous_exp.continuousOn differentiable_exp.differentiableOn
    (mem_ball_self one_pos) 2
  have h1 : iteratedDeriv 2 exp (0 : ℂ) = 1 := by
    rw [iteratedDeriv_eq_iterate, iter_deriv_exp, exp_zero]
  rw [h1] at h
  simp only [sub_zero, Nat.factorial] at h
  norm_num at h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp at h
  linear_combination -h

/-- Exercise 2: `1/(z² - 2z + 2)` has its poles at `1 ± i`. About a real point
`x` the radius of convergence is `√(1 + (x - 1)²)`: `√2` about `0` and `√5`
about `3`. -/
theorem ex_radius (x : ℝ) :
    (∀ z : ℂ, ‖z - x‖ < √(1 + (x - 1) ^ 2) → HasSum (fun n : ℕ =>
        iteratedDeriv n (fun z : ℂ => 1 / (z ^ 2 - 2 * z + 2)) x /
          n.factorial * (z - x) ^ n) (1 / (z ^ 2 - 2 * z + 2))) ∧
      (∀ z : ℂ, √(1 + (x - 1) ^ 2) < ‖z - x‖ → ¬ Summable fun n : ℕ =>
        iteratedDeriv n (fun z : ℂ => 1 / (z ^ 2 - 2 * z + 2)) x /
          n.factorial * (z - x) ^ n) ∧
      √(1 + (0 - 1) ^ 2) = √2 ∧ √(1 + (3 - 1) ^ 2) = √5 := by
  have hn : ∀ s : ℝ, s ^ 2 = 1 →
      ‖(1 + s * I : ℂ) - x‖ = √(1 + (x - 1) ^ 2) := by
    intro s hs
    have h1 : ‖(1 + s * I : ℂ) - x‖ = √((1 - x) ^ 2 + s ^ 2) := by
      rw [← norm_add_mul_I]
      congr 1
      push_cast
      ring
    rw [h1, hs]
    congr 1
    ring
  have key := quotient_radius (g := fun z => z ^ 2 - 2 * z + 2)
    (h := fun _ => 1) (c := x) (b := 1 + I) (R := √(1 + (x - 1) ^ 2))
    (by fun_prop) (by fun_prop) (by positivity) ?_
    (by simpa using hn 1 (by norm_num))
    (by linear_combination I_sq) one_ne_zero
  · exact ⟨key.1, key.2, by norm_num, by norm_num⟩
  intro z hz h0
  have h1 : (z - (1 + I)) * (z - (1 - I)) = 0 := by
    linear_combination h0 - I_sq
  rcases mul_eq_zero.1 h1 with h2 | h2
  · have h3 := hn 1 (by norm_num)
    rw [ofReal_one, one_mul, ← sub_eq_zero.1 h2] at h3
    exact hz.ne h3
  · have h3 := hn (-1) (by norm_num)
    rw [ofReal_neg, ofReal_one, neg_one_mul, ← sub_eq_add_neg,
      ← sub_eq_zero.1 h2] at h3
    exact hz.ne h3

/-- Exercise 3: an entire function with `|f(z)| ≤ 5 + |z|` is `a + bz` with
`|b| ≤ 1`. -/
theorem ex_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hM : ∀ z, ‖f z‖ ≤ 5 + ‖z‖) :
    ∃ a b : ℂ, ‖b‖ ≤ 1 ∧ ∀ z, f z = a + b * z := by
  refine ⟨f 0, deriv f 0, ?_, fun z => ?_⟩
  · have h1 : ∀ R : ℝ, 0 < R → ‖deriv f 0‖ ≤ 5 * R⁻¹ + 1 := by
      intro R hR
      have h2 := cauchy_inequality (M := 5 + R) hR
        hf.continuous.continuousOn hf.differentiableOn (c := 0)
        (fun w hw => by
          have := hM w
          rwa [mem_sphere_zero_iff_norm.1 hw] at this) 1
      rw [iteratedDeriv_one] at h2
      refine h2.trans_eq ?_
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
      field_simp
    have h2 : Tendsto (fun R : ℝ => 5 * R⁻¹ + 1) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (5 : ℝ)).add_const 1
    exact ge_of_tendsto h2 ((eventually_gt_atTop 0).mono h1)
  · have h := polynomial_growth (A := 5) (B := 1) (n := 1) hf
      (fun z => by simpa using hM z) z
    simpa [Finset.sum_range_succ] using h

/-- Exercise 4: the mean of `eᶻ` over the unit circle is `e⁰ = 1`; its real
part is an integral with `e^{cos φ} cos(sin φ)`. -/
theorem ex_mean :
    ∫ φ in (0 : ℝ)..2 * π, Real.exp (Real.cos φ) * Real.cos (Real.sin φ) =
      2 * π := by
  have h := mean_value (f := exp) (c := 0) (R := 1) one_pos
    continuous_exp.continuousOn differentiable_exp.differentiableOn
  have hpi : (2 * π : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have h1 : ∫ φ in (0 : ℝ)..2 * π, exp (exp (φ * I)) = 2 * π := by
    simp only [ofReal_one, zero_add, one_mul, exp_zero] at h
    field_simp at h
    exact h.symm
  have hc : Continuous fun φ : ℝ => exp (exp (φ * I)) := by fun_prop
  have h2 := reCLM.intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 (2 * π))
  simp only [reCLM_apply] at h2
  rw [h1] at h2
  have h3 : ∀ φ : ℝ, (exp (exp (φ * I))).re =
      Real.exp (Real.cos φ) * Real.cos (Real.sin φ) := by
    intro φ
    rw [exp_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
  simp only [h3] at h2
  rw [h2]
  simp

/-- Exercise 5: a holomorphic map of the unit disc into itself with `f(0) = 0`
and `f(1/2) = i/2` is the rotation by a right angle, so `f(1/3) = i/3`. -/
theorem ex_rotation {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ≤ 1) (h0 : f 0 = 0)
    (h1 : f (1 / 2) = I / 2) : f (1 / 3) = I / 3 := by
  have hh : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num
  obtain ⟨w, -, hw⟩ := (schwarz hf hm h0).2.2 (1 / 2) hh (by norm_num) (by
    rw [h1]
    norm_num)
  have h2 := hw _ hh
  rw [h1] at h2
  have h3 : w = I := by linear_combination -2 * h2
  rw [hw _ (by rw [mem_ball_zero_iff]; norm_num), h3]
  ring

/-- Exercise 6: about the point `1`, for `0 < |z - 1| < 1`, the function
`1/(z(z - 1))` is `1/(z - 1) - 1 + (z - 1) - (z - 1)² + …`, and the integral
over a small circle around `1` is `2πi`. -/
theorem ex_second_pole :
    (∀ z : ℂ, z ≠ 1 → ‖z - 1‖ < 1 →
        HasSum (fun n : ℕ => (-1) ^ (n + 1) * (z - 1) ^ n)
          (1 / (z * (z - 1)) - 1 / (z - 1))) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        ∮ z in C(1, ρ), 1 / (z * (z - 1)) = 2 * π * I := by
  refine ⟨fun z h1 hz => ?_, fun ρ h0 h1 => ?_⟩
  · have h2 : z - 1 ≠ 0 := sub_ne_zero.2 h1
    have h3 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have h4 : ‖-(z - 1)‖ < 1 := by rwa [norm_neg]
    convert (hasSum_geometric_of_norm_lt_one h4).neg using 1
    · funext n
      rw [show -(z - 1) = (-1) * (z - 1) by ring, mul_pow, pow_succ]
      ring
    · have h5 : 1 - -(z - 1) = z := by ring
      rw [h5]
      field_simp
      ring
  · have hne : ∀ z ∈ closedBall (1 : ℂ) ρ, z ≠ 0 := by
      rintro z hz rfl
      rw [mem_closedBall, dist_eq_norm] at hz
      norm_num at hz
      linarith
    have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (closedBall 1 ρ) :=
      fun z hz => (differentiableAt_inv (hne z hz)).differentiableWithinAt
    have h2 := cauchy_formula hd.continuousOn
      (hd.mono ball_subset_closedBall) (mem_ball_self h0)
    have h3 : ∮ z in C(1, ρ), 1 / (z * (z - 1)) =
        ∮ z in C(1, ρ), z⁻¹ / (z - 1) := by
      refine circleIntegral.integral_congr h0.le fun z _ => ?_
      simp only [mul_inv, div_eq_mul_inv, one_mul]
    rw [h3, h2]
    norm_num

end IntroCauchy
