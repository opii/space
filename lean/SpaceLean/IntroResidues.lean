/-
Residues and contour integrals (lesson `residues_contours`).

* The residue (§1): the limit over small circles (`residue`) is the
  coefficient `a₋₁` of Laurent's series, the same on every circle
  (`residue_eq_coeff`, `circle_eq_residue`); one power and its primitive
  (`residue_zpow`, `power_primitive`); the rules `residue_holomorphic`,
  `residue_removable`, `residue_simple`, `residue_limit`, `residue_quotient`,
  `residue_pole`, `residue_add`, `residue_const_mul`; the examples
  `ex_double_pole`, `ex_simple_pole`, `ex_simple_pole_neg`, `ex_essential`.
* The residue theorem, which Mathlib does not have (§2): for a disc with
  finitely many singular points of any kind (`residue_theorem`), for a closed
  path with corners in a convex region, with winding numbers
  (`residue_theorem_path`), and for a half-disc (`halfDisc_theorem`); the two
  poles of `1/(1 + z²)` inside a large circle (`circle_one_add_sq_zero`,
  `circle_one_add_sq_bound`); Green's formula with the derivative by `z̄`
  (`dbar`, `dbar_eq_zero_iff`, `green_dbar`).
* Real integrals (§3.A–B): closing the contour (`arc_bound`,
  `real_integral_limit`, `halfDisc_one_add_sq`, `limit_one_add_sq`), Jordan's
  lemma (`jordan_integral`, `jordan_tendsto_zero`, `fourier_integral_limit`),
  and the integrals `limit_fourier`, `integral_cos_div_one_add_sq`,
  `yukawa_limit`.
* A sum (§3.C): the residues of `π cot (πz)/z²` (`residue_cot_mul`,
  `residue_cot`, `residue_cot_sq`, `residue_cot_sq_zero`,
  `residues_cot_sq_sum`), and Euler's sum from the residue theorem alone, on
  the circles of radius `N + 1/2` (`cot_bound`, `cot_circle_bound`,
  `basel_partial`, `basel_by_residues`).
* The branch `L` of the logarithm (§3.D–G): its derivative off the cut
  (`keyholeLog_hasDerivAt`) and its two banks (`keyholeLog_upper`,
  `keyholeLog_lower`); the residues with `L` (`residue_keyhole`); the keyhole
  formula on three examples, each integral computed by a second method
  (`keyhole_check_one`, `keyhole_check_sq`, `keyhole_check_cubic`, with
  `integral_Ioi_sq_add_sq`, `integral_Ioi_log_div_sq_add_sq`,
  `integral_Ioi_one_add_cube`); a power in place of the logarithm
  (`integral_Ioi_rpow_div_one_add`, `integral_Ioi_inv_sqrt_mul`).
* Windings (§4): `winding`, `winding_circle`, the whole number of a closed
  path with corners (`winding_integer`); the logarithmic derivative
  (`residue_logDeriv`) and the argument principle with poles
  (`argument_principle`, `zeros_minus_poles`, `image_winding`); the zeros of
  a polynomial (`polynomial_zeros`); the turning of the tangent
  (`tangent_winding`); the form `dz` at infinity and the residues on the
  sphere (`dz_at_infinity`, `residueAtInfinity`, `residues_sum_zero`).
* The hyperbolic plane (§5): the lemma of Schwarz and Pick for the derivative
  (`schwarz_pick_deriv`).
* Quantum mechanics, as far as it is computation (§6): `residue_resolvent`,
  `evolution_contour`, `half_residue`, `poisson_weight`,
  `bohr_sommerfeld_expansion`, `bohr_sommerfeld_residue`.
* The answers of the exercises (`ex_…`, `exercise_…`).

`∮ z in C(c, R), f z` is the integral over the circle `|z - c| = R` in the
positive direction, `circleMap c R θ` is its point `c + R e^{iθ}`,
`DifferentiableOn ℂ f U` says that `f` has a complex derivative at every
point of `U`, `ball c R` is the open disc and `closedBall c R` the closed
one, `↑S` is a finite set `S` of points read as a set, `𝓝[≠] c` are the
neighbourhoods of `c` without `c`, `Tendsto F atTop (𝓝 l)` says that `F R`
tends to `l` as `R` grows, and `keyholeLog` is the branch `L` of
`Cauchy.lean`. `IntroCauchy.pathIntegral f γ a b` is the integral of `f`
along the path `γ`, and `IntroConformal.zeros f c R` the number of zeros of
`f` in the disc, each with its order.
-/
import Mathlib
import SpaceLean.Cauchy
import SpaceLean.IntroCauchy
import SpaceLean.IntroConformal

namespace IntroResidues

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

/-! ## §1. The residue -/

/-- The residue of `f` at `c`: the limit, for small circles around `c`, of
their integral divided by `2πi`. -/
noncomputable def residue (f : ℂ → ℂ) (c : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ρ : ℝ => (2 * π * I)⁻¹ * ∮ z in C(c, ρ), f z

theorem two_pi_I_ne_zero : (2 * π * I : ℂ) ≠ 0 := by
  simp [Real.pi_ne_zero]

/-- The punctured disc as a ring. -/
theorem punctured_eq (c : ℂ) (R : ℝ) :
    ball c R \ {c} = IntroCauchy.openRing c 0 R := by
  ext z
  simp only [Set.mem_sdiff, mem_ball, mem_singleton_iff, IntroCauchy.openRing,
    mem_ofPred_eq, dist_eq_norm, norm_pos_iff, sub_ne_zero]
  tauto

/-- A circle around `s` lies in the punctured disc. -/
theorem sphere_subset_punctured {s : ℂ} {r R : ℝ} (hr : 0 < r)
    (hrR : r < R) : sphere s r ⊆ ball s R \ {s} := by
  intro z hz
  have hz' := mem_sphere_iff_norm.1 hz
  refine ⟨mem_ball_iff_norm.2 (by linarith), fun hzs => ?_⟩
  rw [mem_singleton_iff.1 hzs, sub_self, norm_zero] at hz'
  linarith

/-- **The residue is the coefficient of `1/(z - c)`** (§1.A): if `f` is
holomorphic in a disc around `c`, the point `c` excepted, its residue is the
coefficient `a₋₁` of Laurent's series, computed on any circle of the disc. -/
theorem residue_eq_coeff {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R \ {c})) {ρ : ℝ} (h0 : 0 < ρ)
    (hρ : ρ < R) : residue f c = IntroCauchy.laurentCoeff f c ρ (-1) := by
  rw [punctured_eq] at hf
  have hconst : ∀ σ, 0 < σ → σ < R → (2 * π * I)⁻¹ * ∮ z in C(c, σ), f z
      = IntroCauchy.laurentCoeff f c ρ (-1) := by
    intro σ h1 h2
    rw [IntroCauchy.residue_formula, inv_mul_cancel_left₀ two_pi_I_ne_zero]
    rcases le_total ρ σ with h | h
    · exact IntroCauchy.coeff_radius hf le_rfl h0 h h2 _
    · exact (IntroCauchy.coeff_radius hf le_rfl h1 h hρ _).symm
  refine Tendsto.limUnder_eq ?_
  refine tendsto_const_nhds.congr' ?_
  have hmem : Ioo (0 : ℝ) R ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (h0.trans hρ)
  filter_upwards [hmem] with σ hσ
  exact (hconst σ hσ.1 hσ.2).symm

/-- **What is left after the integration** (§1.A): the integral of `f` over
a circle around `c`, inside a disc where `c` is the only singular point, is
`2πi` times the residue. -/
theorem circle_eq_residue {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (ball c R \ {c})) {ρ : ℝ} (h0 : 0 < ρ)
    (hρ : ρ < R) : ∮ z in C(c, ρ), f z = 2 * π * I * residue f c := by
  rw [residue_eq_coeff hf h0 hρ, IntroCauchy.residue_formula]

/-- The residue sees only the values near the point. -/
theorem residue_congr {f g : ℂ → ℂ} {c : ℂ} (h : f =ᶠ[𝓝[≠] c] g) :
    residue f c = residue g c := by
  unfold residue
  have h1 : (fun ρ : ℝ => (2 * π * I)⁻¹ * ∮ z in C(c, ρ), f z)
      =ᶠ[𝓝[>] (0 : ℝ)] fun ρ : ℝ => (2 * π * I)⁻¹ * ∮ z in C(c, ρ), g z := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 h
    have hmem : Ioo (0 : ℝ) ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε
    filter_upwards [hmem] with ρ hρ
    congr 1
    refine circleIntegral.integral_congr hρ.1.le fun z hz => ?_
    have hz' := mem_sphere_iff_norm.1 hz
    refine hball ⟨?_, ?_⟩
    · rw [mem_ball_iff_norm, hz']
      exact hρ.2
    · intro hzc
      rw [mem_singleton_iff.1 hzc, sub_self, norm_zero] at hz'
      exact hρ.1.ne hz'
  rw [limUnder, limUnder, Filter.map_congr h1]

/-- **A removable singularity** (§1.B): where `f` is holomorphic, or can be
made so, the residue is zero. -/
theorem residue_holomorphic {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) : residue f c = 0 := by
  have h1 := circle_eq_residue (hf.mono sdiff_subset) (half_pos hR)
    (half_lt_self hR)
  have h2 : ∮ z in C(c, R / 2), f z = 0 :=
    IntroCauchy.cauchy_disc (half_pos hR).le
      (hf.continuousOn.mono (closedBall_subset_ball (half_lt_self hR)))
      (hf.mono (ball_subset_ball (half_lt_self hR).le))
  rw [h2] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left two_pi_I_ne_zero

/-- **A simple pole** (§1.B): the residue of `g(z)/(z - c)` at `c` is
`g(c)`. -/
theorem residue_simple {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball c R)) :
    residue (fun z => g z / (z - c)) c = g c := by
  have hd : DifferentiableOn ℂ (fun z => g z / (z - c)) (ball c R \ {c}) := by
    refine (hg.mono sdiff_subset).div (by fun_prop) fun z hz => ?_
    exact sub_ne_zero.2 hz.2
  have h1 := circle_eq_residue hd (half_pos hR) (half_lt_self hR)
  have h2 : ∮ z in C(c, R / 2), g z / (z - c) = 2 * π * I * g c :=
    IntroCauchy.cauchy_formula
      (hg.continuousOn.mono (closedBall_subset_ball (half_lt_self hR)))
      (hg.mono (ball_subset_ball (half_lt_self hR).le))
      (mem_ball_self (half_pos hR))
  rw [h2] at h1
  exact (mul_left_cancel₀ two_pi_I_ne_zero h1).symm

/-- **The limit formula** (§1.B): if `(z - c) f(z)` has the limit `L` at
`c`, the residue of `f` at `c` is `L`. -/
theorem residue_limit {f : ℂ → ℂ} {c L : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (hL : Tendsto (fun z => (z - c) * f z) (𝓝[≠] c) (𝓝 L)) :
    residue f c = L := by
  set g : ℂ → ℂ := Function.update (fun z => (z - c) * f z) c L with hg
  have hgd : DifferentiableOn ℂ g (ball c R) := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (ball_mem_nhds c hR)).1 ⟨?_, ?_⟩
    · refine DifferentiableOn.congr (f := fun z => (z - c) * f z) ?_ ?_
      · exact (by fun_prop : DifferentiableOn ℂ (fun z : ℂ => z - c) _).mul hf
      · intro z hz
        exact Function.update_of_ne hz.2 _ _
    · exact continuousAt_update_same.2 hL
  have h1 : f =ᶠ[𝓝[≠] c] fun z => g z / (z - c) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z - c ≠ 0 := sub_ne_zero.2 hz
    rw [hg, Function.update_of_ne hz, mul_div_assoc, mul_comm,
      div_mul_cancel₀ _ hz']
  rw [residue_congr h1, residue_simple hR hgd, hg, Function.update_self]

/-- **The quotient rule** (§1.B): at a simple zero `c` of `Q` the residue
of `P/Q` is `P(c)/Q'(c)`. -/
theorem residue_quotient {P Q : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hP : DifferentiableOn ℂ P (ball c R))
    (hQ : DifferentiableOn ℂ Q (ball c R)) (h0 : Q c = 0)
    (h1 : deriv Q c ≠ 0) :
    residue (fun z => P z / Q z) c = P c / deriv Q c := by
  have hQd : HasDerivAt Q (deriv Q c) c :=
    (hQ.differentiableAt (ball_mem_nhds c hR)).hasDerivAt
  have hne : ∀ᶠ z in 𝓝[≠] c, Q z ≠ 0 := by
    have h := hQd.eventually_ne (c := 0) h1
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hne
  have hr : 0 < min ε R := lt_min hε hR
  have hsub : ball c (min ε R) ⊆ ball c R :=
    ball_subset_ball (min_le_right _ _)
  refine residue_limit hr ?_ ?_
  · refine ((hP.mono hsub).mono sdiff_subset).div
      ((hQ.mono hsub).mono sdiff_subset) fun z hz => ?_
    exact hball ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
  · have hslope : Tendsto (fun z => (Q z - Q c) / (z - c)) (𝓝[≠] c)
        (𝓝 (deriv Q c)) := by
      have h := hasDerivAt_iff_tendsto_slope.1 hQd
      refine h.congr fun z => ?_
      rw [slope_def_field]
    have hPc : Tendsto P (𝓝[≠] c) (𝓝 (P c)) :=
      ((hP.differentiableAt
        (ball_mem_nhds c hR)).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    refine (hPc.div hslope h1).congr' ?_
    filter_upwards [self_mem_nhdsWithin, hne] with z hz hQz
    have hz' : z - c ≠ 0 := sub_ne_zero.2 hz
    simp only [Pi.div_apply, h0, sub_zero]
    field_simp

/-- **A pole of order `m + 1`** (§1.B): the residue of `g(z)/(z - c)^{m+1}`
is the Taylor coefficient `g⁽ᵐ⁾(c)/m!`. -/
theorem residue_pole {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (ball c R)) (m : ℕ) :
    residue (fun z => g z / (z - c) ^ (m + 1)) c
      = iteratedDeriv m g c / m.factorial := by
  have hd : DifferentiableOn ℂ (fun z => g z / (z - c) ^ (m + 1))
      (ball c R \ {c}) := by
    refine (hg.mono sdiff_subset).div (by fun_prop) fun z hz => ?_
    exact pow_ne_zero _ (sub_ne_zero.2 hz.2)
  have h1 := circle_eq_residue hd (half_pos hR) (half_lt_self hR)
  have h2 := IntroCauchy.derivative_formula
    (hg.continuousOn.mono (closedBall_subset_ball (half_lt_self hR)))
    (hg.mono (ball_subset_ball (half_lt_self hR).le))
    (mem_ball_self (half_pos hR)) m
  rw [h1] at h2
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [h2]
  field_simp [two_pi_I_ne_zero]

/-- **A double pole** (§1.C): the residue of `eᶻ/(z - 1)²` at `1` is `e`. -/
theorem ex_double_pole :
    residue (fun z => exp z / (z - 1) ^ 2) 1 = exp 1 := by
  have h := residue_pole (g := exp) (c := 1) one_pos
    differentiable_exp.differentiableOn 1
  simpa [iteratedDeriv_one] using h

/-- **A simple pole by the quotient rule** (§1.C): the residue of
`1/(1 + z²)` at `i` is `1/(2i)`, because `Q'(z) = 2z`. -/
theorem ex_simple_pole :
    residue (fun z => 1 / (1 + z ^ 2)) I = 1 / (2 * I) := by
  have hd : deriv (fun z : ℂ => 1 + z ^ 2) I = 2 * I := by simp
  have h := residue_quotient (P := fun _ => 1) (Q := fun z => 1 + z ^ 2)
    (c := I) one_pos (differentiableOn_const _) (by fun_prop) (by simp)
    (by rw [hd]; simp)
  rw [hd] at h
  exact h

/-- **An essential singularity** (§1.C): the residue of `e^{1/z}` at `0` is
`1`, the coefficient of `1/z` in its series. -/
theorem ex_essential : residue (fun z => exp (1 / z)) 0 = 1 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => exp (1 / z))
      (ball 0 1 \ {0}) := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    exact (by fun_prop (disch := assumption) :
      DifferentiableAt ℂ (fun z : ℂ => exp (1 / z)) z).differentiableWithinAt
  have h1 := circle_eq_residue hd (half_pos one_pos) (half_lt_self one_pos)
  rw [IntroCauchy.essential_integral (half_pos one_pos)] at h1
  exact mul_left_cancel₀ two_pi_I_ne_zero (h1.symm.trans (mul_one _).symm)

/-! ### More rules for the residue -/

/-- If every small circle gives the same integral `2πi L`, the residue
is `L`. -/
theorem residue_of_circles {f : ℂ → ℂ} {c L : ℂ} {R : ℝ} (hR : 0 < R)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∮ z in C(c, ρ), f z = 2 * π * I * L) :
    residue f c = L := by
  refine Tendsto.limUnder_eq ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with ρ hρ
  rw [h ρ hρ.1 hρ.2, inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- **One power** (§1.A): the residue of `(z - c)^n` at `c` is `1` for
`n = -1` and `0` for every other whole `n`. -/
theorem residue_zpow (c : ℂ) (n : ℤ) :
    residue (fun z => (z - c) ^ n) c = if n = -1 then 1 else 0 := by
  refine residue_of_circles one_pos fun ρ h0 _ => ?_
  rw [IntroCauchy.circle_powers c h0.ne' n]
  split_ifs <;> simp

/-- **Why only that power** (§1.A): every other power has a primitive,
the next power divided by its exponent. -/
theorem power_primitive (c : ℂ) {n : ℤ} (hn : n ≠ -1) {z : ℂ} (hz : z ≠ c) :
    HasDerivAt (fun z : ℂ => (z - c) ^ (n + 1) / ((n : ℂ) + 1))
      ((z - c) ^ n) z := by
  have hn' : (n : ℂ) + 1 ≠ 0 := by
    intro h
    have h' : ((n + 1 : ℤ) : ℂ) = 0 := by
      push_cast
      exact h
    exact hn (by have := Int.cast_eq_zero.1 h'; omega)
  have h1 := (hasDerivAt_zpow (n + 1) (z - c)
    (Or.inl (sub_ne_zero.2 hz))).comp z ((hasDerivAt_id z).sub_const c)
  have h2 := h1.div_const ((n : ℂ) + 1)
  convert h2 using 1
  · rfl
  · rw [add_sub_cancel_right, mul_one]
    push_cast
    field_simp

/-- The residue of a sum is the sum of the residues. -/
theorem residue_add {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (hg : DifferentiableOn ℂ g (ball c R \ {c})) :
    residue (fun z => f z + g z) c = residue f c + residue g c := by
  refine residue_of_circles hR fun ρ h0 h1 => ?_
  have hc : ∀ {h : ℂ → ℂ}, DifferentiableOn ℂ h (ball c R \ {c}) →
      CircleIntegrable h c ρ := fun hh =>
    (hh.continuousOn.mono (sphere_subset_punctured h0 h1)).circleIntegrable
      h0.le
  rw [circleIntegral.integral_add (hc hf) (hc hg),
    circle_eq_residue hf h0 h1, circle_eq_residue hg h0 h1]
  ring

/-- A constant factor comes out of the residue. -/
theorem residue_const_mul {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R \ {c})) (a : ℂ) :
    residue (fun z => a * f z) c = a * residue f c := by
  refine residue_of_circles hR fun ρ h0 h1 => ?_
  rw [circleIntegral.integral_const_mul, circle_eq_residue hf h0 h1]
  ring

/-- **A removable singularity** (§1.B): a function bounded near the point
has the residue zero there. -/
theorem residue_removable {f : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R \ {c}))
    (hM : ∀ᶠ z in 𝓝[≠] c, ‖f z‖ ≤ M) : residue f c = 0 := by
  refine residue_limit hR hf ?_
  have h0 : Tendsto (fun z : ℂ => ‖z - c‖ * M) (𝓝[≠] c) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ => ‖z - c‖ * M) (𝓝 c) (𝓝 (‖c - c‖ * M)) :=
      (((continuous_id.sub continuous_const).norm.mul
        continuous_const).tendsto c)
    rw [sub_self, norm_zero, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hM] with z hz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

/-! ## §2. The residue theorem -/

/-- A circle seen from outside: `(2πi)⁻¹ ∮ f(z)/(w - z) dz`. -/
noncomputable def outer (f : ℂ → ℂ) (s : ℂ) (ρ : ℝ) (w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ z in C(s, ρ), (w - z)⁻¹ • f z

/-- A circle seen from inside: Cauchy's integral
`(2πi)⁻¹ ∮ f(z)/(z - w) dz`. -/
noncomputable def inner (f : ℂ → ℂ) (s : ℂ) (ρ : ℝ) (w : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * ∮ z in C(s, ρ), (z - w)⁻¹ • f z

theorem outer_term (f : ℂ → ℂ) (s w : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) (m : ℕ) :
    ∮ z in C(s, ρ), ((z - s) / (w - s)) ^ m • (w - s)⁻¹ • f z
      = ((w - s)⁻¹) ^ (m + 1) * ∮ z in C(s, ρ), (z - s) ^ m * f z := by
  rw [← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr hρ fun z _ => ?_
  simp only [smul_eq_mul]
  rw [div_eq_mul_inv, mul_pow]
  ring

/-- Seen from outside, the integral is a series of negative powers, so it is
holomorphic outside the circle. -/
theorem outer_differentiable {f : ℂ → ℂ} {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (sphere s ρ)) :
    DifferentiableOn ℂ (outer f s ρ) {w | ρ < ‖w - s‖} := by
  obtain ⟨M, hM⟩ := (isCompact_sphere s ρ).exists_bound_of_continuousOn hf
  have hint : CircleIntegrable f s ρ := hf.circleIntegrable hρ.le
  intro w hw
  obtain ⟨r, hr1, hr2⟩ := exists_between (show ρ < ‖w - s‖ from hw)
  have hr : 0 < r := hρ.trans hr1
  have hopen : IsOpen {w : ℂ | r < ‖w - s‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have hsum : ∀ v ∈ {w : ℂ | r < ‖w - s‖}, outer f s ρ v = (2 * π * I)⁻¹ *
      ∑' m : ℕ, ((v - s)⁻¹) ^ (m + 1)
        * ∮ z in C(s, ρ), (z - s) ^ m * f z := by
    intro v hv
    have h := (IntroCauchy.inner_series hρ hint (hr1.trans hv)).tsum_eq
    simp only [outer_term f s v hρ.le] at h
    rw [outer, h]
  have hF : ∀ m : ℕ, DifferentiableOn ℂ (fun v : ℂ => ((v - s)⁻¹) ^ (m + 1) *
      ∮ z in C(s, ρ), (z - s) ^ m * f z) {w : ℂ | r < ‖w - s‖} := by
    intro m v hv
    have hv0 : v - s ≠ 0 := norm_pos_iff.1 (hr.trans hv)
    exact (by fun_prop (disch := assumption) : DifferentiableAt ℂ
      (fun v : ℂ => ((v - s)⁻¹) ^ (m + 1) *
        ∮ z in C(s, ρ), (z - s) ^ m * f z) v).differentiableWithinAt
  have hbound : ∀ (m : ℕ) (v : ℂ), v ∈ {w : ℂ | r < ‖w - s‖} →
      ‖((v - s)⁻¹) ^ (m + 1) * ∮ z in C(s, ρ), (z - s) ^ m * f z‖
        ≤ 2 * π * ρ * (|M| / r) * (ρ / r) ^ m := by
    intro m v hv
    have hv' : r < ‖v - s‖ := hv
    have h1 : ‖∮ z in C(s, ρ), (z - s) ^ m * f z‖
        ≤ 2 * π * ρ * (ρ ^ m * |M|) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le
        fun z hz => ?_
      rw [norm_mul, norm_pow, mem_sphere_iff_norm.1 hz]
      exact mul_le_mul_of_nonneg_left ((hM z hz).trans (le_abs_self M))
        (by positivity)
    have h2 : ‖((v - s)⁻¹) ^ (m + 1)‖ ≤ (r⁻¹) ^ (m + 1) := by
      rw [norm_pow, norm_inv]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hv'.le) _
    calc ‖((v - s)⁻¹) ^ (m + 1) * ∮ z in C(s, ρ), (z - s) ^ m * f z‖
        ≤ (r⁻¹) ^ (m + 1) * (2 * π * ρ * (ρ ^ m * |M|)) := by
          rw [norm_mul]
          exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
      _ = 2 * π * ρ * (|M| / r) * (ρ / r) ^ m := by
          rw [inv_pow, div_pow]
          field_simp
          ring
  have hu : Summable fun m : ℕ => 2 * π * ρ * (|M| / r) * (ρ / r) ^ m :=
    (summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hr).2 hr1)).mul_left _
  have hdiff := (differentiableOn_tsum_of_summable_norm hu hF hopen
    hbound).const_mul (2 * π * I)⁻¹
  have hout : DifferentiableOn ℂ (outer f s ρ) {w : ℂ | r < ‖w - s‖} :=
    hdiff.congr hsum
  exact (hout.differentiableAt (hopen.mem_nhds hr2)).differentiableWithinAt

/-- Seen from inside, the integral is Cauchy's: it is holomorphic in the
disc. -/
theorem inner_differentiable {f : ℂ → ℂ} {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (sphere s ρ)) :
    DifferentiableOn ℂ (inner f s ρ) (ball s ρ) := by
  have hint : CircleIntegrable f s ρ := hf.circleIntegrable hρ.le
  lift ρ to NNReal using hρ.le
  have h := (hasFPowerSeriesOn_cauchy_integral hint
    (by exact_mod_cast hρ)).differentiableOn
  rw [Metric.eball_coe] at h
  refine h.congr fun w _ => ?_
  simp only [inner, smul_eq_mul]

/-- **Two circles** (Cauchy's formula for a ring): between the circles `f`
is the sum of what the outer circle gives inside it and what the inner circle
gives outside it. -/
theorem inner_add_outer {f : ℂ → ℂ} {s w : ℂ} {r R : ℝ} (hr : 0 < r)
    (hrw : r < ‖w - s‖) (hwR : ‖w - s‖ < R)
    (hc : ContinuousOn f (closedBall s R \ ball s r))
    (hd : ∀ z ∈ ball s R \ closedBall s r, DifferentiableAt ℂ f z) :
    f w = inner f s R w + outer f s r w := by
  have h := IntroCauchy.ring_formula hr hrw hwR hc hd
  have e1 : ∮ z in C(s, R), (z - w)⁻¹ • f z
      = ∮ z in C(s, R), f z / (z - w) := by
    congr 1
    funext z
    rw [smul_eq_mul, div_eq_inv_mul]
  have e2 : ∮ z in C(s, r), (w - z)⁻¹ • f z
      = -1 * ∮ z in C(s, r), f z / (z - w) := by
    rw [← circleIntegral.integral_const_mul]
    congr 1
    funext z
    rw [smul_eq_mul, ← neg_sub z w, inv_neg, div_eq_inv_mul]
    ring
  have h3 : f w = (2 * π * I)⁻¹ * (2 * π * I * f w) := by
    rw [inv_mul_cancel_left₀ two_pi_I_ne_zero]
  rw [inner, outer, e1, e2, h3, ← h]
  ring

/-- The function with one singular point removed: in the disc of radius `2ρ`
around `s` it is Cauchy's integral of `f` over the circle of that radius,
and outside it is `f` minus what the circle of radius `ρ` gives. -/
noncomputable def peel (f : ℂ → ℂ) (s : ℂ) (ρ : ℝ) (w : ℂ) : ℂ :=
  if ‖w - s‖ < 2 * ρ then inner f s (2 * ρ) w else f w - outer f s ρ w

section Peel

variable {f : ℂ → ℂ} {s : ℂ} {ρ : ℝ}

theorem outer_diff (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s})) :
    DifferentiableOn ℂ (outer f s ρ) {w | ρ < ‖w - s‖} :=
  outer_differentiable hρ
    (hf.continuousOn.mono (sphere_subset_punctured hρ (by linarith)))

theorem peel_outside (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s})) {w : ℂ}
    (hw : ρ < ‖w - s‖) : peel f s ρ w = f w - outer f s ρ w := by
  unfold peel
  split_ifs with h
  · have hopen : IsOpen (ball s (3 * ρ) \ {s}) :=
      isOpen_ball.sdiff isClosed_singleton
    have hsub : closedBall s (2 * ρ) \ ball s ρ ⊆ ball s (3 * ρ) \ {s} := by
      rintro z ⟨hz1, hz2⟩
      rw [mem_closedBall_iff_norm] at hz1
      rw [mem_ball_iff_norm, not_lt] at hz2
      refine ⟨mem_ball_iff_norm.2 (by linarith), fun hzs => ?_⟩
      rw [mem_singleton_iff.1 hzs, sub_self, norm_zero] at hz2
      linarith
    have h1 := inner_add_outer hρ hw h (hf.continuousOn.mono hsub)
      fun z hz => hf.differentiableAt (hopen.mem_nhds (hsub
        ⟨ball_subset_closedBall hz.1,
          fun h' => hz.2 (ball_subset_closedBall h')⟩))
    rw [h1]
    ring
  · rfl

theorem peel_inside (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s})) :
    DifferentiableOn ℂ (peel f s ρ) (ball s (2 * ρ)) := by
  refine (inner_differentiable (by positivity) (hf.continuousOn.mono
    (sphere_subset_punctured (by positivity) (by linarith)))).congr
    fun w hw => ?_
  rw [peel, ite_eq_left (mem_ball_iff_norm.1 hw)]

theorem peel_differentiableAt (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s})) {w : ℂ}
    (hw : ρ < ‖w - s‖) (hfw : DifferentiableAt ℂ f w) :
    DifferentiableAt ℂ (peel f s ρ) w := by
  have hopen : IsOpen {w : ℂ | ρ < ‖w - s‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have hO := (outer_diff hρ hf).differentiableAt (hopen.mem_nhds hw)
  refine (hfw.sub hO).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds hw] with v hv
  exact peel_outside hρ hf hv

/-- Around a large circle the part that was taken away gives the residue. -/
theorem outer_circle (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s})) {c : ℂ} {R : ℝ}
    (hsR : ‖s - c‖ + 3 * ρ < R) :
    ∮ z in C(c, R), outer f s ρ z = 2 * π * I * residue f s := by
  have hopen : IsOpen {w : ℂ | ρ < ‖w - s‖} :=
    isOpen_lt continuous_const (by fun_prop)
  have hmove := IntroCauchy.moving_circle hopen (outer_diff hρ hf) (c := c)
    (d := s) (r := R) (R := 3 * ρ / 2) ?_
  · rw [hmove]
    have hcong : ∮ z in C(s, 3 * ρ / 2), outer f s ρ z
        = ∮ z in C(s, 3 * ρ / 2), (f z - inner f s (2 * ρ) z) := by
      refine circleIntegral.integral_congr (by positivity) fun z hz => ?_
      have hz' := mem_sphere_iff_norm.1 hz
      have h1 := peel_outside hρ hf (w := z) (by linarith)
      have h2 : peel f s ρ z = inner f s (2 * ρ) z := by
        rw [peel, ite_eq_left (by linarith)]
      rw [h2] at h1
      rw [h1]
      ring
    have hd := inner_differentiable (f := f) (s := s) (ρ := 2 * ρ)
      (by positivity) (hf.continuousOn.mono
        (sphere_subset_punctured (by positivity) (by linarith)))
    have hzero : ∮ z in C(s, 3 * ρ / 2), inner f s (2 * ρ) z = 0 :=
      IntroCauchy.cauchy_disc (by positivity)
        (hd.continuousOn.mono (closedBall_subset_ball (by linarith)))
        (hd.mono (ball_subset_ball (by linarith)))
    rw [hcong, circleIntegral.integral_sub, hzero, sub_zero,
      circle_eq_residue hf (by positivity) (by linarith)]
    · exact (hf.continuousOn.mono (sphere_subset_punctured (by positivity)
        (by linarith))).circleIntegrable (by positivity)
    · exact (hd.continuousOn.mono (sphere_subset_closedBall.trans
        (closedBall_subset_ball (by linarith)))).circleIntegrable
        (by positivity)
  · intro σ hσ θ
    have hsc : 0 ≤ ‖s - c‖ := norm_nonneg _
    have hR' : 0 ≤ (1 - σ) * R + σ * (3 * ρ / 2) := by
      have h1 : 0 ≤ (1 - σ) * R :=
        mul_nonneg (by linarith [hσ.2]) (by linarith)
      have h2 : 0 ≤ σ * (3 * ρ / 2) := mul_nonneg hσ.1 (by positivity)
      linarith
    have h1 : ‖circleMap ((1 - σ) * c + σ * s)
        ((1 - σ) * R + σ * (3 * ρ / 2)) θ - ((1 - σ) * c + σ * s)‖
        = (1 - σ) * R + σ * (3 * ρ / 2) := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_nonneg hR']
    have h2 : ‖((1 - σ) * c + σ * s : ℂ) - s‖ = (1 - σ) * ‖s - c‖ := by
      have h : ((1 - σ) * c + σ * s : ℂ) - s
          = ((1 - σ : ℝ) : ℂ) * (c - s) := by
        push_cast
        ring
      rw [h, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hσ.2]), norm_sub_rev]
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      (circleMap ((1 - σ) * c + σ * s) ((1 - σ) * R + σ * (3 * ρ / 2)) θ) s
      ((1 - σ) * c + σ * s : ℂ)
    rw [h1, norm_sub_rev s, h2] at h3
    have h4 : (1 - σ) * (3 * ρ) ≤ (1 - σ) * (R - ‖s - c‖) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith [hσ.2])
    have h5 : σ * ρ ≤ ρ := mul_le_of_le_one_left hρ.le hσ.2
    show ρ < ‖circleMap ((1 - σ) * c + σ * s)
      ((1 - σ) * R + σ * (3 * ρ / 2)) θ - s‖
    nlinarith

end Peel

/-- Subtracting a holomorphic function does not change a residue. -/
theorem residue_sub_holomorphic {f g : ℂ → ℂ} {t : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : DifferentiableOn ℂ f (ball t ε \ {t}))
    (hg : DifferentiableOn ℂ g (ball t ε)) :
    residue (fun z => f z - g z) t = residue f t := by
  have hfg : DifferentiableOn ℂ (fun z => f z - g z) (ball t ε \ {t}) :=
    hf.sub (hg.mono sdiff_subset)
  have h1 := circle_eq_residue hfg (half_pos hε) (half_lt_self hε)
  have h2 := circle_eq_residue hf (half_pos hε) (half_lt_self hε)
  have h3 : ∮ z in C(t, ε / 2), g z = 0 :=
    IntroCauchy.cauchy_disc (half_pos hε).le
      (hg.continuousOn.mono (closedBall_subset_ball (half_lt_self hε)))
      (hg.mono (ball_subset_ball (half_lt_self hε).le))
  rw [circleIntegral.integral_sub
    ((hf.continuousOn.mono (sphere_subset_punctured (half_pos hε)
      (half_lt_self hε))).circleIntegrable (half_pos hε).le)
    ((hg.continuousOn.mono (sphere_subset_closedBall.trans
      (closedBall_subset_ball (half_lt_self hε)))).circleIntegrable
      (half_pos hε).le), h2, h3, sub_zero] at h1
  exact (mul_left_cancel₀ two_pi_I_ne_zero h1).symm

/-- Around a point of an open set there is a disc that contains no other
point of a given finite set. -/
theorem exists_ball_sdiff {U : Set ℂ} (hU : IsOpen U) (S : Finset ℂ)
    {t : ℂ} (ht : t ∈ U) : ∃ ε > 0, ball t ε \ {t} ⊆ U \ ↑S := by
  have hopen : IsOpen (U \ (↑(S.erase t) : Set ℂ)) :=
    hU.sdiff (Finset.finite_toSet _).isClosed
  have hmem : t ∈ U \ (↑(S.erase t) : Set ℂ) :=
    ⟨ht, fun h => (Finset.mem_erase.1 (Finset.mem_coe.1 h)).1 rfl⟩
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hopen t hmem
  refine ⟨ε, hε, fun z hz => ⟨(hsub hz.1).1, fun hzS => (hsub hz.1).2 ?_⟩⟩
  exact Finset.mem_coe.2 (Finset.mem_erase.2
    ⟨fun h => hz.2 (mem_singleton_iff.2 h), Finset.mem_coe.1 hzS⟩)

section Peel

variable {f : ℂ → ℂ} {s : ℂ} {ρ : ℝ} {V : Set ℂ} {T : Finset ℂ}

theorem ne_of_far {w : ℂ} (hρ : 0 < ρ) (hw : ρ < ‖w - s‖) : w ≠ s := by
  rintro rfl
  rw [sub_self, norm_zero] at hw
  linarith

theorem notMem_insert {w : ℂ} (h1 : w ≠ s) (h2 : w ∉ (↑T : Set ℂ)) :
    w ∉ (↑(insert s T) : Set ℂ) := by
  intro h
  rcases Finset.mem_insert.1 (Finset.mem_coe.1 h) with h | h
  · exact h1 h
  · exact h2 (Finset.mem_coe.2 h)

/-- The other singular points are far from the one that is removed. -/
theorem far_of_subset (hsT : s ∉ T)
    (hsub : ball s (3 * ρ) \ {s} ⊆ V \ (↑(insert s T) : Set ℂ)) {t : ℂ}
    (ht : t ∈ T) : 3 * ρ ≤ ‖t - s‖ := by
  by_contra hlt
  have hts : t ∉ ({s} : Set ℂ) := fun h => hsT (mem_singleton_iff.1 h ▸ ht)
  exact (hsub ⟨mem_ball_iff_norm.2 (not_le.1 hlt), hts⟩).2
    (Finset.mem_coe.2 (Finset.mem_insert_of_mem ht))

/-- With one singular point removed the function is holomorphic where it
was, and at that point too. -/
theorem peel_differentiableOn (hV : IsOpen V) (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (V \ (↑(insert s T) : Set ℂ)))
    (hsub : ball s (3 * ρ) \ {s} ⊆ V \ (↑(insert s T) : Set ℂ)) :
    DifferentiableOn ℂ (peel f s ρ) (V \ ↑T) := by
  have hf' : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s}) := hf.mono hsub
  have hopenS : IsOpen (V \ (↑(insert s T) : Set ℂ)) :=
    hV.sdiff (Finset.finite_toSet _).isClosed
  intro w hw
  by_cases hws : ‖w - s‖ < 2 * ρ
  · exact ((peel_inside hρ hf').differentiableAt (isOpen_ball.mem_nhds
      (mem_ball_iff_norm.2 hws))).differentiableWithinAt
  · have hw' : ρ < ‖w - s‖ := by linarith [not_lt.1 hws]
    exact (peel_differentiableAt hρ hf' hw' (hf.differentiableAt
      (hopenS.mem_nhds ⟨hw.1, notMem_insert (ne_of_far hρ hw') hw.2⟩))
      ).differentiableWithinAt

/-- The residues at the other singular points do not change. -/
theorem residue_peel (hV : IsOpen V) (hρ : 0 < ρ) (hsT : s ∉ T)
    (hf : DifferentiableOn ℂ f (V \ (↑(insert s T) : Set ℂ)))
    (hsub : ball s (3 * ρ) \ {s} ⊆ V \ (↑(insert s T) : Set ℂ)) {t : ℂ}
    (ht : t ∈ T) (htV : t ∈ V) :
    residue (peel f s ρ) t = residue f t := by
  have hf' : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s}) := hf.mono hsub
  obtain ⟨ε₁, hε₁, hsub₁⟩ := exists_ball_sdiff hV (insert s T) htV
  have hts := far_of_subset hsT hsub ht
  have hnear : ∀ v ∈ ball t (min ε₁ ρ), ρ < ‖v - s‖ := by
    intro v hv
    have h1 := mem_ball_iff_norm.1 hv
    have h2 := min_le_right ε₁ ρ
    have h3 := norm_sub_le_norm_sub_add_norm_sub t v s
    rw [norm_sub_rev t v] at h3
    linarith
  have hcongr : peel f s ρ =ᶠ[𝓝[≠] t] fun v => f v - outer f s ρ v := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds t (lt_min hε₁ hρ))] with v hv
    exact peel_outside hρ hf' (hnear v hv)
  rw [residue_congr hcongr]
  exact residue_sub_holomorphic (lt_min hε₁ hρ)
    (hf.mono fun z hz =>
      hsub₁ ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩)
    ((outer_diff hρ hf').mono fun v hv => hnear v hv)

end Peel

/-- **The residue theorem.** A function is holomorphic in a disc except at
finitely many points, and continuous up to the circle. Then its integral
around the circle is `2πi` times the sum of its residues. Nothing is asked
of the singular points: poles and essential singularities alike. -/
theorem residue_theorem {c : ℂ} {R : ℝ} (hR : 0 < R) (S : Finset ℂ) :
    ∀ f : ℂ → ℂ, (↑S : Set ℂ) ⊆ ball c R →
      ContinuousOn f (closedBall c R \ ↑S) →
      DifferentiableOn ℂ f (ball c R \ ↑S) →
      ∮ z in C(c, R), f z = 2 * π * I * ∑ s ∈ S, residue f s := by
  induction S using Finset.induction_on with
  | empty =>
    intro f _ hc hd
    have h0 : ∀ A : Set ℂ, A \ (↑(∅ : Finset ℂ) : Set ℂ) = A := by simp
    rw [h0] at hc hd
    rw [Finset.sum_empty, mul_zero]
    exact IntroCauchy.cauchy_disc hR.le hc hd
  | insert s T hsT ih =>
    intro f hS hc hd
    have hsB : s ∈ ball c R :=
      hS (Finset.mem_coe.2 (Finset.mem_insert_self s T))
    have hTB : (↑T : Set ℂ) ⊆ ball c R := fun t ht =>
      hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 ht)))
    obtain ⟨ε, hε, hsub'⟩ := exists_ball_sdiff isOpen_ball (insert s T) hsB
    have hδ : 0 < R - ‖s - c‖ := by
      have := mem_ball_iff_norm.1 hsB
      linarith
    obtain ⟨ρ, hρ, hρδ, hρε⟩ :
        ∃ ρ > 0, 4 * ρ ≤ R - ‖s - c‖ ∧ 4 * ρ ≤ ε :=
      ⟨min (R - ‖s - c‖) ε / 4, div_pos (lt_min hδ hε) (by norm_num),
        by linarith [min_le_left (R - ‖s - c‖) ε],
        by linarith [min_le_right (R - ‖s - c‖) ε]⟩
    have hsub : ball s (3 * ρ) \ {s}
        ⊆ ball c R \ (↑(insert s T) : Set ℂ) := fun z hz =>
      hsub' ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
    have hf' : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s}) := hd.mono hsub
    have hopen : IsOpen {w : ℂ | ρ < ‖w - s‖} :=
      isOpen_lt continuous_const (by fun_prop)
    have hhc : ContinuousOn (peel f s ρ) (closedBall c R \ ↑T) := by
      intro w hw
      by_cases hws : ‖w - s‖ < 2 * ρ
      · exact ((peel_inside hρ hf').differentiableAt (isOpen_ball.mem_nhds
          (mem_ball_iff_norm.2 hws))).continuousAt.continuousWithinAt
      · have hw' : ρ < ‖w - s‖ := by linarith [not_lt.1 hws]
        have hws' := ne_of_far hρ hw'
        have hfw : ContinuousWithinAt f (closedBall c R \ ↑T) w := by
          refine (hc w ⟨hw.1, notMem_insert hws' hw.2⟩
            ).mono_of_mem_nhdsWithin (mem_of_superset (inter_mem_nhdsWithin _
              (isOpen_compl_singleton.mem_nhds hws')) ?_)
          rintro z ⟨hz1, hz2⟩
          exact ⟨hz1.1, notMem_insert (mem_compl_singleton_iff.1 hz2) hz1.2⟩
        have hO : ContinuousWithinAt (outer f s ρ) (closedBall c R \ ↑T) w :=
          ((outer_diff hρ hf').differentiableAt
            (hopen.mem_nhds hw')).continuousAt.continuousWithinAt
        refine (hfw.sub hO).congr_of_eventuallyEq ?_ (peel_outside hρ hf' hw')
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hw')]
          with v hv
        exact peel_outside hρ hf' hv
    have hhd := peel_differentiableOn isOpen_ball hρ hd hsub
    have hsph : ∀ z ∈ sphere c R, ρ < ‖z - s‖ := by
      intro z hz
      have h1 := mem_sphere_iff_norm.1 hz
      have h3 := norm_sub_le_norm_sub_add_norm_sub z s c
      linarith
    have hsplit : ∮ z in C(c, R), f z = (∮ z in C(c, R), peel f s ρ z)
        + ∮ z in C(c, R), outer f s ρ z := by
      rw [← circleIntegral.integral_add]
      · refine circleIntegral.integral_congr hR.le fun z hz => ?_
        rw [peel_outside hρ hf' (hsph z hz)]
        ring
      · exact (hhc.mono fun z hz => ⟨sphere_subset_closedBall hz, fun hzT =>
          (mem_ball_iff_norm.1 (hTB hzT)).ne (mem_sphere_iff_norm.1 hz)⟩
          ).circleIntegrable hR.le
      · exact ((outer_diff hρ hf').continuousOn.mono hsph).circleIntegrable
          hR.le
    rw [hsplit, ih (peel f s ρ) hTB hhc hhd,
      outer_circle hρ hf' (by linarith), Finset.sum_insert hsT,
      Finset.sum_congr rfl fun t ht => residue_peel isOpen_ball hρ hsT hd
        hsub ht (hTB (Finset.mem_coe.2 ht))]
    ring

/-! ### A closed path in a convex region -/

/-- The integrals that are the coefficients of the outer series. -/
noncomputable def moment (f : ℂ → ℂ) (s : ℂ) (ρ : ℝ) (m : ℕ) : ℂ :=
  ∮ z in C(s, ρ), (z - s) ^ m * f z

theorem moment_zero (f : ℂ → ℂ) (s : ℂ) (ρ : ℝ) :
    moment f s ρ 0 = ∮ z in C(s, ρ), f z := by
  simp [moment]

theorem moment_term_bound {f : ℂ → ℂ} {s v : ℂ} {ρ r M : ℝ} (hρ : 0 < ρ)
    (hr : 0 < r) (hM : ∀ z ∈ sphere s ρ, ‖f z‖ ≤ M) (hv : r ≤ ‖v - s‖)
    (m : ℕ) : ‖((v - s)⁻¹) ^ (m + 1) * moment f s ρ m‖
      ≤ 2 * π * ρ * (|M| / r) * (ρ / r) ^ m := by
  have h1 : ‖moment f s ρ m‖ ≤ 2 * π * ρ * (ρ ^ m * |M|) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hρ.le
      fun z hz => ?_
    rw [norm_mul, norm_pow, mem_sphere_iff_norm.1 hz]
    exact mul_le_mul_of_nonneg_left ((hM z hz).trans (le_abs_self M))
      (by positivity)
  have h2 : ‖((v - s)⁻¹) ^ (m + 1)‖ ≤ (r⁻¹) ^ (m + 1) := by
    rw [norm_pow, norm_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ hr hv) _
  calc ‖((v - s)⁻¹) ^ (m + 1) * moment f s ρ m‖
      ≤ (r⁻¹) ^ (m + 1) * (2 * π * ρ * (ρ ^ m * |M|)) := by
        rw [norm_mul]
        exact mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = 2 * π * ρ * (|M| / r) * (ρ / r) ^ m := by
        rw [inv_pow, div_pow]
        field_simp
        ring

/-- Outside the circle the integral is a series of negative powers. -/
theorem outer_series {f : ℂ → ℂ} {s v : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (sphere s ρ)) (hv : ρ < ‖v - s‖) :
    HasSum (fun m : ℕ => ((v - s)⁻¹) ^ (m + 1) * moment f s ρ m)
      (2 * π * I * outer f s ρ v) := by
  have h := IntroCauchy.inner_series hρ (hf.circleIntegrable hρ.le) hv
  simp only [outer_term f s v hρ.le] at h
  rw [outer, ← mul_assoc, mul_inv_cancel₀ two_pi_I_ne_zero, one_mul]
  exact h

/-- Without its first term, the outer series has a primitive: the series
of the primitives of its terms. The first term, a multiple of `1/(w - s)`,
has none, and that is the whole reason for the residue. -/
theorem outer_tail_primitive {f : ℂ → ℂ} {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ContinuousOn f (sphere s ρ)) :
    ∃ H : ℂ → ℂ, ∀ w : ℂ, ρ < ‖w - s‖ → HasDerivAt H (outer f s ρ w
      - (2 * π * I)⁻¹ * moment f s ρ 0 * (w - s)⁻¹) w := by
  obtain ⟨M, hM⟩ := (isCompact_sphere s ρ).exists_bound_of_continuousOn hf
  refine ⟨fun w => (2 * π * I)⁻¹ * ∑' m : ℕ,
    -(((w - s)⁻¹) ^ (m + 1) * moment f s ρ (m + 1) / ((m : ℂ) + 1)), ?_⟩
  intro w hw
  obtain ⟨r, hr1, hr2⟩ := exists_between hw
  have hr : 0 < r := hρ.trans hr1
  have hδ : 0 < ‖w - s‖ - r := sub_pos.2 hr2
  have hball : ∀ y ∈ ball w (‖w - s‖ - r), r ≤ ‖y - s‖ := by
    intro y hy
    have h1 := mem_ball_iff_norm.1 hy
    have h2 := norm_sub_le_norm_sub_add_norm_sub w y s
    rw [norm_sub_rev w y] at h2
    linarith
  have hu : Summable fun m : ℕ =>
      2 * π * ρ * (|M| / r) * (ρ / r) ^ (m + 1) :=
    ((summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hr).2 hr1)).mul_left _).comp_injective
      (add_left_injective 1)
  have hg : ∀ (m : ℕ) (y : ℂ), y ∈ ball w (‖w - s‖ - r) → HasDerivAt
      (fun y : ℂ => -(((y - s)⁻¹) ^ (m + 1) * moment f s ρ (m + 1)
        / ((m : ℂ) + 1)))
      (((y - s)⁻¹) ^ (m + 1 + 1) * moment f s ρ (m + 1)) y := by
    intro m y hy
    have hy0 : y - s ≠ 0 := norm_pos_iff.1 (hr.trans_le (hball y hy))
    have hm : (m : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have h1 := (((hasDerivAt_id y).sub_const s).inv hy0).pow (m + 1)
    have h2 := ((h1.mul_const (moment f s ρ (m + 1))).div_const
      ((m : ℂ) + 1)).neg
    convert h2 using 1
    · funext x
      simp
    · simp only [Pi.inv_apply, id, add_tsub_cancel_right, Nat.cast_add,
        Nat.cast_one]
      have hu2 : (-1 : ℂ) / (y - s) ^ 2 = -((y - s)⁻¹) ^ 2 := by
        rw [inv_pow, neg_div, one_div]
      rw [hu2]
      generalize (y - s)⁻¹ = u
      rw [eq_comm, neg_eq_iff_eq_neg, div_eq_iff hm]
      ring
  have hg' : ∀ (m : ℕ) (y : ℂ), y ∈ ball w (‖w - s‖ - r) →
      ‖((y - s)⁻¹) ^ (m + 1 + 1) * moment f s ρ (m + 1)‖
        ≤ 2 * π * ρ * (|M| / r) * (ρ / r) ^ (m + 1) :=
    fun m y hy => moment_term_bound hρ hr hM (hball y hy) (m + 1)
  have hw0 : w ∈ ball w (‖w - s‖ - r) := mem_ball_self hδ
  have hg0 : Summable fun m : ℕ =>
      -(((w - s)⁻¹) ^ (m + 1) * moment f s ρ (m + 1) / ((m : ℂ) + 1)) := by
    refine Summable.of_norm_bounded (hu.mul_left ‖w - s‖) fun m => ?_
    have hws : w - s ≠ 0 := norm_pos_iff.1 (hr.trans hr2)
    have h1 := hg' m w hw0
    have h2 : ‖(m : ℂ) + 1‖ = (m : ℝ) + 1 := by
      have := Complex.norm_natCast (m + 1)
      push_cast at this
      exact this
    have h3 : ((w - s)⁻¹) ^ (m + 1) * moment f s ρ (m + 1)
        = (w - s) * (((w - s)⁻¹) ^ (m + 1 + 1) * moment f s ρ (m + 1)) := by
      rw [pow_succ ((w - s)⁻¹) (m + 1)]
      field_simp
    rw [norm_neg, norm_div, h3, norm_mul, h2]
    have h4 : 0 ≤ ‖w - s‖
        * ‖((w - s)⁻¹) ^ (m + 1 + 1) * moment f s ρ (m + 1)‖ := by
      positivity
    calc ‖w - s‖ * ‖((w - s)⁻¹) ^ (m + 1 + 1) * moment f s ρ (m + 1)‖
          / ((m : ℝ) + 1)
        ≤ ‖w - s‖ * ‖((w - s)⁻¹) ^ (m + 1 + 1) * moment f s ρ (m + 1)‖ :=
          div_le_self h4 (by linarith [Nat.cast_nonneg (α := ℝ) m])
      _ ≤ ‖w - s‖ * (2 * π * ρ * (|M| / r) * (ρ / r) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
  have hmain := (hasDerivAt_tsum_of_isPreconnected hu isOpen_ball
    (convex_ball w (‖w - s‖ - r)).isPreconnected hg hg' hw0 hg0
    hw0).const_mul (2 * π * I)⁻¹
  convert hmain using 1
  have hs := outer_series hρ hf hw
  have h5 := hs.summable.tsum_eq_zero_add
  rw [hs.tsum_eq] at h5
  have h6 : outer f s ρ w = (2 * π * I)⁻¹ * (2 * π * I * outer f s ρ w) := by
    rw [← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]
  rw [h6, h5]
  simp only [zero_add, pow_one]
  ring

open IntroCauchy in
/-- Along a closed path that stays outside the circle, the part that was
taken away gives the residue times the integral of `1/(z - s)`. -/
theorem outer_path {f : ℂ → ℂ} {s : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s})) {γ : ℝ → ℂ}
    {a b : ℝ} {N : Set ℝ} (hN : N.Countable) (hγ : ContinuousOn γ [[a, b]])
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ N, DifferentiableAt ℝ γ t)
    (hin : ∀ t ∈ [[a, b]], ρ < ‖γ t - s‖)
    (hi : IntervalIntegrable (deriv γ) volume a b) (hcl : γ a = γ b) :
    pathIntegral (outer f s ρ) γ a b
      = residue f s * pathIntegral (fun z => (z - s)⁻¹) γ a b := by
  have hfc : ContinuousOn f (sphere s ρ) :=
    hf.continuousOn.mono (sphere_subset_punctured hρ (by linarith))
  obtain ⟨H, hH⟩ := outer_tail_primitive hρ hfc
  have hK : (2 * π * I)⁻¹ * moment f s ρ 0 = residue f s := by
    rw [moment_zero, circle_eq_residue hf hρ (by linarith), ← mul_assoc,
      inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]
  simp only [hK] at hH
  have hco : ContinuousOn (fun t => outer f s ρ (γ t)) [[a, b]] :=
    (outer_diff hρ hf).continuousOn.comp hγ hin
  have hci : ContinuousOn (fun t => (γ t - s)⁻¹) [[a, b]] :=
    (hγ.sub continuousOn_const).inv₀ fun t ht =>
      norm_pos_iff.1 (hρ.trans (hin t ht))
  have hi1 := hi.continuousOn_mul hco
  have hi2 := hi.continuousOn_mul hci
  have heq : (fun t => (outer f s ρ (γ t) - residue f s * (γ t - s)⁻¹)
      * deriv γ t) = fun t => outer f s ρ (γ t) * deriv γ t
        - residue f s * ((γ t - s)⁻¹ * deriv γ t) := by
    funext t
    ring
  have h0 := closed_path (U := {w : ℂ | ρ < ‖w - s‖})
    (f := fun w => outer f s ρ w - residue f s * (w - s)⁻¹) (F := H)
    (fun z hz => hH z hz) hN hγ hd hin
    (by rw [heq]; exact hi1.sub (hi2.const_mul _)) hcl
  unfold pathIntegral at h0 ⊢
  rw [heq, intervalIntegral.integral_sub hi1 (hi2.const_mul _),
    intervalIntegral.integral_const_mul] at h0
  exact sub_eq_zero.1 h0

/-- The winding number of a closed path around a point. -/
noncomputable def winding (γ : ℝ → ℂ) (a b : ℝ) (s : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * IntroCauchy.pathIntegral (fun z => (z - s)⁻¹) γ a b

open IntroCauchy in
/-- **The residue theorem for a closed path.** In an open convex set let
`f` be holomorphic except at finitely many points, and let a closed path,
with corners, avoid them. Then the integral of `f` along the path is `2πi`
times the sum of the residues, each counted as many times as the path
winds around its point. -/
theorem residue_theorem_path {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) {γ : ℝ → ℂ} {a b : ℝ} {N : Set ℝ}
    (hN : N.Countable) (hγ : ContinuousOn γ [[a, b]])
    (hd : ∀ t ∈ Ioo (min a b) (max a b) \ N, DifferentiableAt ℝ γ t)
    (hi : IntervalIntegrable (deriv γ) volume a b) (hcl : γ a = γ b)
    (S : Finset ℂ) : ∀ f : ℂ → ℂ, (↑S : Set ℂ) ⊆ U →
      (∀ t ∈ [[a, b]], γ t ∈ U \ ↑S) → DifferentiableOn ℂ f (U \ ↑S) →
      pathIntegral f γ a b
        = 2 * π * I * ∑ s ∈ S, winding γ a b s * residue f s := by
  induction S using Finset.induction_on with
  | empty =>
    intro f _ hin hdf
    have h0 : ∀ A : Set ℂ, A \ (↑(∅ : Finset ℂ) : Set ℂ) = A := by simp
    simp only [h0] at hin hdf
    rw [Finset.sum_empty, mul_zero]
    exact cauchy_convex hU hconv hdf hN hγ hd hin
      (hi.continuousOn_mul (hdf.continuousOn.comp hγ hin)) hcl
  | insert s T hsT ih =>
    intro f hS hin hdf
    have hsU : s ∈ U := hS (Finset.mem_coe.2 (Finset.mem_insert_self s T))
    have hTU : (↑T : Set ℂ) ⊆ U := fun t ht =>
      hS (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 ht)))
    obtain ⟨ε, hε, hsub'⟩ := exists_ball_sdiff hU (insert s T) hsU
    have hcont : ContinuousOn (fun t => ‖γ t - s‖) [[a, b]] :=
      (hγ.sub continuousOn_const).norm
    obtain ⟨t₀, ht₀, hmin⟩ :=
      isCompact_uIcc.exists_isMinOn nonempty_uIcc hcont
    have hd0 : 0 < ‖γ t₀ - s‖ := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
      exact (hin t₀ ht₀).2
        (Finset.mem_coe.2 (h ▸ Finset.mem_insert_self s T))
    obtain ⟨ρ, hρ, hρd, hρε⟩ :
        ∃ ρ > 0, 4 * ρ ≤ ‖γ t₀ - s‖ ∧ 4 * ρ ≤ ε :=
      ⟨min ‖γ t₀ - s‖ ε / 4, div_pos (lt_min hd0 hε) (by norm_num),
        by linarith [min_le_left ‖γ t₀ - s‖ ε],
        by linarith [min_le_right ‖γ t₀ - s‖ ε]⟩
    have hpath : ∀ t ∈ [[a, b]], ρ < ‖γ t - s‖ := by
      intro t ht
      linarith [isMinOn_iff.1 hmin t ht]
    have hsub : ball s (3 * ρ) \ {s} ⊆ U \ (↑(insert s T) : Set ℂ) :=
      fun z hz => hsub' ⟨ball_subset_ball (by linarith) hz.1, hz.2⟩
    have hf' : DifferentiableOn ℂ f (ball s (3 * ρ) \ {s}) := hdf.mono hsub
    have hinT : ∀ t ∈ [[a, b]], γ t ∈ U \ (↑T : Set ℂ) := fun t ht =>
      ⟨(hin t ht).1, fun h => (hin t ht).2
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 h)))⟩
    have hhd := peel_differentiableOn hU hρ hdf hsub
    have hi1 := hi.continuousOn_mul (g := fun t => peel f s ρ (γ t))
      (hhd.continuousOn.comp hγ hinT)
    have hi2 := hi.continuousOn_mul (g := fun t => outer f s ρ (γ t))
      ((outer_diff hρ hf').continuousOn.comp hγ hpath)
    have hsplit : pathIntegral f γ a b = pathIntegral (peel f s ρ) γ a b
        + pathIntegral (outer f s ρ) γ a b := by
      unfold pathIntegral
      rw [← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [peel_outside hρ hf' (hpath t ht)]
      ring
    have hw : 2 * π * I * (winding γ a b s * residue f s) = residue f s
        * pathIntegral (fun z => (z - s)⁻¹) γ a b := by
      rw [winding, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ two_pi_I_ne_zero, one_mul, mul_comm]
    rw [hsplit, ih (peel f s ρ) hTU hinT hhd,
      outer_path hρ hf' hN hγ hd hpath hi hcl, Finset.sum_insert hsT,
      Finset.sum_congr rfl fun t ht => by
        rw [residue_peel hU hρ hsT hdf hsub ht (hTU (Finset.mem_coe.2 ht))],
      mul_add, hw]
    ring

/-! ### Green's formula with the derivative by `z̄` -/

/-- The derivative by `z̄` (§2): `∂f/∂z̄ = ½ (∂f/∂x + i ∂f/∂y)`. -/
noncomputable def dbar (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (IntroHolomorphic.dX f z + I * IntroHolomorphic.dY f z) / 2

/-- **The Cauchy–Riemann equations say `∂f/∂z̄ = 0`** (§2). -/
theorem dbar_eq_zero_iff {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    dbar f z = 0 ↔ DifferentiableAt ℂ f z := by
  have h := (IntroHolomorphic.cauchy_riemann hf).out 1 2
  rw [h, dbar]
  constructor
  · intro h0
    have h1 : IntroHolomorphic.dX f z + I * IntroHolomorphic.dY f z = 0 := by
      rcases div_eq_zero_iff.1 h0 with h | h
      · exact h
      · norm_num at h
    linear_combination (-I) * h1 + IntroHolomorphic.dY f z * I_sq
  · intro h1
    rw [h1]
    linear_combination (IntroHolomorphic.dX f z / 2) * I_sq

/-- **Green's formula with `∂f/∂z̄`** (§2), on a rectangle: the integral of
`f dz` over the boundary is `2i` times the integral of `∂f/∂z̄` over the
rectangle. Where `f` is holomorphic the integrand on the right is zero. -/
theorem green_dbar {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 f U) (z w : ℂ) (hzw : Rectangle z w ⊆ U) :
    (∫ x in z.re..w.re, f (x + z.im * I))
        - (∫ x in z.re..w.re, f (x + w.im * I))
        + I * (∫ y in z.im..w.im, f (w.re + y * I))
        - I * (∫ y in z.im..w.im, f (z.re + y * I))
      = ∫ x in z.re..w.re, ∫ y in z.im..w.im,
          2 * I * dbar f (x + y * I) := by
  have hd : ∀ p ∈ U, DifferentiableAt ℝ f p := fun p hp =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)
  have hcont : ContinuousOn (fun p => fderiv ℝ f p) U :=
    hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hopen : ∀ p ∈ Ioo (min z.re w.re) (max z.re w.re)
      ×ℂ Ioo (min z.im w.im) (max z.im w.im) \ (∅ : Set ℂ), p ∈ U := by
    intro p hp
    refine hzw ?_
    have h1 := (Complex.mem_reProdIm.1 hp.1)
    exact Complex.mem_reProdIm.2
      ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩
  have hint : IntegrableOn
      (fun p => I • fderiv ℝ f p 1 - fderiv ℝ f p I)
      ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) := by
    refine ContinuousOn.integrableOn_compact
      (isCompact_uIcc.reProdIm isCompact_uIcc) ?_
    have h1 : ContinuousOn (fun p => fderiv ℝ f p 1) U :=
      hcont.clm_apply continuousOn_const
    have h2 : ContinuousOn (fun p => fderiv ℝ f p I) U :=
      hcont.clm_apply continuousOn_const
    exact ((h1.const_smul I).sub h2).mono hzw
  have h := Complex.integral_boundary_rect_of_hasFDerivAt_real_off_countable
    f (fderiv ℝ f) z w ∅ countable_empty (hf.continuousOn.mono hzw)
    (fun p hp => (hd p (hopen p hp)).hasFDerivAt) hint
  simp only [smul_eq_mul] at h
  rw [h]
  refine intervalIntegral.integral_congr fun x hx => ?_
  refine intervalIntegral.integral_congr fun y hy => ?_
  have hp : (x : ℂ) + y * I ∈ U := by
    refine hzw (Complex.mem_reProdIm.2 ⟨?_, ?_⟩)
    · simpa using hx
    · simpa using hy
  have hpart := IntroHolomorphic.partials (hd _ hp)
  show I * fderiv ℝ f (x + y * I) 1 - fderiv ℝ f (x + y * I) I
    = 2 * I * dbar f (x + y * I)
  rw [dbar, hpart.1, hpart.2]
  linear_combination (-(fderiv ℝ f (x + y * I) I)) * I_sq

/-! ## §3.A–B. Real integrals: the half-disc -/

/-- The boundary of the upper half-disc of radius `R` as one closed path:
the segment from `-R` to `R` for `-R ≤ t ≤ R`, then the half-circle back
to `-R` for `R ≤ t ≤ R + π`. -/
noncomputable def halfDisc (R : ℝ) (t : ℝ) : ℂ :=
  if t ≤ R then (t : ℂ) else circleMap 0 R (t - R)

theorem halfDisc_of_le {R t : ℝ} (h : t ≤ R) : halfDisc R t = t := by
  rw [halfDisc, ite_eq_left h]

theorem halfDisc_of_lt {R t : ℝ} (h : R < t) :
    halfDisc R t = circleMap 0 R (t - R) := by
  rw [halfDisc, ite_eq_right (not_le.2 h)]

theorem halfDisc_continuous (R : ℝ) : Continuous (halfDisc R) := by
  show Continuous fun t : ℝ =>
    if t ≤ R then (t : ℂ) else circleMap 0 R (t - R)
  refine Continuous.if_le continuous_ofReal
    ((continuous_circleMap 0 R).comp (continuous_id.sub continuous_const))
    continuous_id continuous_const ?_
  intro t ht
  subst ht
  simp [circleMap]

theorem halfDisc_hasDerivAt_left {R t : ℝ} (h : t < R) :
    HasDerivAt (halfDisc R) 1 t := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with u hu
  exact halfDisc_of_le (le_of_lt hu)

theorem halfDisc_hasDerivAt_right {R t : ℝ} (h : R < t) :
    HasDerivAt (halfDisc R) (circleMap 0 R (t - R) * I) t := by
  have h1 : HasDerivAt (fun t : ℝ => circleMap 0 R (t - R))
      (circleMap 0 R (t - R) * I) t :=
    (hasDerivAt_circleMap 0 R (t - R)).comp_sub_const t R
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with u hu
  exact halfDisc_of_lt hu

theorem ae_ne_real (R : ℝ) : ∀ᵐ t : ℝ, t ≠ R := by
  simp [ae_iff, measure_singleton]

theorem halfDisc_deriv_integrable (R a b : ℝ) :
    IntervalIntegrable (deriv (halfDisc R)) volume a b := by
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := max 1 |R|)
    measure_Ioc_lt_top.ne (measurable_deriv _).aestronglyMeasurable
    (ae_restrict_of_ae ?_)
  filter_upwards [ae_ne_real R] with t ht
  rcases lt_or_gt_of_ne ht with h | h
  · rw [(halfDisc_hasDerivAt_left h).deriv, norm_one]
    exact le_max_left _ _
  · rw [(halfDisc_hasDerivAt_right h).deriv, norm_mul, norm_circleMap_zero,
      Complex.norm_I, mul_one]
    exact le_max_right _ _

theorem halfDisc_closed {R : ℝ} (hR : 0 ≤ R) :
    halfDisc R (-R) = halfDisc R (R + π) := by
  rw [halfDisc_of_le (by linarith),
    halfDisc_of_lt (by linarith [Real.pi_pos]), add_sub_cancel_left]
  simp [circleMap]

theorem halfDisc_norm_le {R t : ℝ} (hR : 0 ≤ R)
    (ht : t ∈ Icc (-R) (R + π)) : ‖halfDisc R t‖ ≤ R := by
  rcases le_or_gt t R with h | h
  · rw [halfDisc_of_le h, Complex.norm_real]
    exact abs_le.2 ⟨ht.1, h⟩
  · rw [halfDisc_of_lt h, norm_circleMap_zero, abs_of_nonneg hR]

theorem halfDisc_im_nonneg {R t : ℝ} (hR : 0 ≤ R)
    (ht : t ∈ Icc (-R) (R + π)) : 0 ≤ (halfDisc R t).im := by
  rcases le_or_gt t R with h | h
  · rw [halfDisc_of_le h, Complex.ofReal_im]
  · rw [halfDisc_of_lt h]
    have h1 : (circleMap 0 R (t - R)).im = R * Real.sin (t - R) := by
      rw [circleMap, zero_add, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im]
    rw [h1]
    exact mul_nonneg hR (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [ht.2]))

theorem halfDisc_ne {R t : ℝ} {s : ℂ} (hs : ‖s‖ < R) (him : 0 < s.im) :
    halfDisc R t ≠ s := by
  intro h
  rcases le_or_gt t R with h' | h'
  · rw [halfDisc_of_le h'] at h
    rw [← h, Complex.ofReal_im] at him
    exact lt_irrefl _ him
  · rw [halfDisc_of_lt h'] at h
    have h1 := norm_circleMap_zero R (t - R)
    rw [h, abs_of_nonneg (by linarith [norm_nonneg s])] at h1
    linarith

/-- The integral along the boundary of the half-disc is the integral over
the segment plus the integral over the half-circle. -/
theorem halfDisc_integral {R : ℝ} (hR : 0 ≤ R) {g : ℂ → ℂ}
    (hg : ContinuousOn (fun t => g (halfDisc R t)) [[-R, R + π]]) :
    IntroCauchy.pathIntegral g (halfDisc R) (-R) (R + π)
      = (∫ x in -R..R, g x)
        + ∫ θ in 0..π, g (circleMap 0 R θ) * (circleMap 0 R θ * I) := by
  have hπ := Real.pi_pos
  have hi := (halfDisc_deriv_integrable R (-R) (R + π)).continuousOn_mul hg
  have hsub1 : [[-R, R]] ⊆ [[-R, R + π]] := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hsub2 : [[R, R + π]] ⊆ [[-R, R + π]] := by
    rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact Icc_subset_Icc (by linarith) le_rfl
  unfold IntroCauchy.pathIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set hsub1) (hi.mono_set hsub2)]
  congr 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_ne_real R] with t ht htI
    rw [uIoc_of_le (by linarith)] at htI
    have hlt : t < R := lt_of_le_of_ne htI.2 ht
    rw [halfDisc_of_le hlt.le, (halfDisc_hasDerivAt_left hlt).deriv,
      mul_one]
  · have h2 : ∫ t in R..R + π, g (halfDisc R t) * deriv (halfDisc R) t
        = ∫ t in R..R + π, (fun θ : ℝ => g (circleMap 0 R θ)
          * (circleMap 0 R θ * I)) (t - R) := by
      refine intervalIntegral.integral_congr_ae
        (Filter.Eventually.of_forall fun t htI => ?_)
      rw [uIoc_of_le (by linarith)] at htI
      rw [halfDisc_of_lt htI.1, (halfDisc_hasDerivAt_right htI.1).deriv]
    rw [h2, intervalIntegral.integral_comp_sub_right
      (fun θ : ℝ => g (circleMap 0 R θ) * (circleMap 0 R θ * I)) R,
      sub_self, add_sub_cancel_left]

theorem halfDisc_differentiableAt {R t : ℝ} (h : t ≠ R) :
    DifferentiableAt ℝ (halfDisc R) t := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (halfDisc_hasDerivAt_left h).differentiableAt
  · exact (halfDisc_hasDerivAt_right h).differentiableAt

/-- **Cauchy's theorem for the half-disc**: for a function holomorphic on
an open convex set that contains the closed upper half-disc, the segment
and the half-circle cancel. -/
theorem halfDisc_cauchy {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    {R : ℝ} (hR : 0 ≤ R) (hUR : ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.im → z ∈ U)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) :
    (∫ x in -R..R, g x)
      + ∫ θ in 0..π, g (circleMap 0 R θ) * (circleMap 0 R θ * I) = 0 := by
  have hπ := Real.pi_pos
  have hin : ∀ t ∈ [[-R, R + π]], halfDisc R t ∈ U := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact hUR _ (halfDisc_norm_le hR ht) (halfDisc_im_nonneg hR ht)
  have hcont : ContinuousOn (fun t => g (halfDisc R t)) [[-R, R + π]] :=
    hg.continuousOn.comp (halfDisc_continuous R).continuousOn hin
  rw [← halfDisc_integral hR hcont]
  exact IntroCauchy.cauchy_convex hU hconv hg (countable_singleton R)
    (halfDisc_continuous R).continuousOn
    (fun t ht => halfDisc_differentiableAt
      fun h => ht.2 (mem_singleton_iff.2 h)) hin
    ((halfDisc_deriv_integrable R _ _).continuousOn_mul hcont)
    (halfDisc_closed hR)

/-- The boundary of the half-disc winds once around every point of the
open half-disc. The whole circle winds once; the lower half of the disc,
which does not contain the point, adds nothing. -/
theorem halfDisc_winding {R : ℝ} (hR : 0 < R) {s : ℂ} (hs : ‖s‖ < R)
    (him : 0 < s.im) : winding (halfDisc R) (-R) (R + π) s = 1 := by
  have hπ := Real.pi_pos
  have hcm : ∀ θ : ℝ, circleMap 0 R θ - s ≠ 0 := by
    intro θ h
    have h1 := norm_circleMap_zero R θ
    rw [sub_eq_zero.1 h, abs_of_pos hR] at h1
    linarith
  have hcont : ContinuousOn (fun t => (halfDisc R t - s)⁻¹)
      [[-R, R + π]] :=
    ((halfDisc_continuous R).continuousOn.sub continuousOn_const).inv₀
      fun t _ => sub_ne_zero.2 (halfDisc_ne hs him)
  have h1 := halfDisc_integral hR.le (g := fun z => (z - s)⁻¹) hcont
  have hFc : Continuous fun θ : ℝ =>
      (circleMap 0 R θ - s)⁻¹ * (circleMap 0 R θ * I) :=
    (((continuous_circleMap 0 R).sub continuous_const).inv₀ hcm).mul
      ((continuous_circleMap 0 R).mul continuous_const)
  have h2 : ∮ z in C(0, R), (z - s)⁻¹ = 2 * π * I :=
    circleIntegral.integral_sub_inv_of_mem_ball
      (mem_ball_zero_iff.2 hs)
  have hcirc : ∮ z in C(0, R), (z - s)⁻¹ = ∫ θ in 0..2 * π,
      (circleMap 0 R θ - s)⁻¹ * (circleMap 0 R θ * I) := by
    unfold circleIntegral
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [deriv_circleMap, smul_eq_mul]
    ring
  have hneg : ∀ θ : ℝ, circleMap 0 R (θ + π) = -circleMap 0 R θ := by
    intro θ
    simp [circleMap, add_mul, Complex.exp_add]
  have hlow : ∫ θ in π..2 * π,
      (circleMap 0 R θ - s)⁻¹ * (circleMap 0 R θ * I)
      = ∫ θ in 0..π, (circleMap 0 R θ + s)⁻¹ * (circleMap 0 R θ * I) := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := π)
      (fun θ : ℝ => (circleMap 0 R θ - s)⁻¹ * (circleMap 0 R θ * I)) π
    rw [zero_add, ← two_mul] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hneg]
    rw [show -circleMap 0 R θ - s = -(circleMap 0 R θ + s) by ring, inv_neg]
    ring
  have hV : IsOpen {w : ℂ | -s.im < w.im} :=
    isOpen_lt continuous_const Complex.continuous_im
  have hg : DifferentiableOn ℂ (fun w : ℂ => (w + s)⁻¹)
      {w : ℂ | -s.im < w.im} := by
    intro w hw
    have hne : w + s ≠ 0 := by
      intro h
      have h' : (w + s).im = 0 := by rw [h, Complex.zero_im]
      rw [Complex.add_im] at h'
      have hw' : -s.im < w.im := hw
      linarith
    have hd : DifferentiableAt ℂ (fun w : ℂ => (w + s)⁻¹) w :=
      (differentiableAt_id.add_const s).inv hne
    exact hd.differentiableWithinAt
  have h3 := halfDisc_cauchy hV (convex_halfSpace_im_gt _) hR.le
    (fun z _ hz => show -s.im < z.im by linarith) hg
  have h4 : ∫ x in -R..R, ((x : ℂ) + s)⁻¹
      = -∫ x in -R..R, ((x : ℂ) - s)⁻¹ := by
    have h := intervalIntegral.integral_comp_neg (a := -R) (b := R)
      (fun x : ℝ => ((x : ℂ) - s)⁻¹)
    rw [neg_neg] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [Complex.ofReal_neg]
    rw [show -(x : ℂ) - s = -((x : ℂ) + s) by ring, inv_neg, neg_neg]
  have h5 : (∫ θ in 0..π, (circleMap 0 R θ - s)⁻¹ * (circleMap 0 R θ * I))
      + ∫ θ in π..2 * π, (circleMap 0 R θ - s)⁻¹ * (circleMap 0 R θ * I)
      = ∫ θ in 0..2 * π, (circleMap 0 R θ - s)⁻¹ * (circleMap 0 R θ * I) :=
    intervalIntegral.integral_add_adjacent_intervals
      (hFc.intervalIntegrable 0 π) (hFc.intervalIntegrable π (2 * π))
  rw [← hcirc, h2, hlow] at h5
  rw [winding, h1, inv_mul_eq_iff_eq_mul₀ two_pi_I_ne_zero, mul_one]
  rw [h4] at h3
  linear_combination h5 - h3

/-- **The residue theorem for the half-disc.** A function is holomorphic
on an open convex set that contains the closed upper half-disc of radius
`R`, except at finitely many points of the open half-disc. Then the
integral over the segment `[-R, R]` plus the integral over the half-circle
is `2πi` times the sum of the residues. -/
theorem halfDisc_theorem {U : Set ℂ} (hU : IsOpen U) (hconv : Convex ℝ U)
    {R : ℝ} (hR : 0 < R) (hUR : ∀ z : ℂ, ‖z‖ ≤ R → 0 ≤ z.im → z ∈ U)
    (S : Finset ℂ) (hS : ∀ s ∈ S, ‖s‖ < R ∧ 0 < s.im) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U \ ↑S)) :
    (∫ x in -R..R, f x)
      + ∫ θ in 0..π, f (circleMap 0 R θ) * (circleMap 0 R θ * I)
      = 2 * π * I * ∑ s ∈ S, residue f s := by
  have hπ := Real.pi_pos
  have hin : ∀ t ∈ [[-R, R + π]], halfDisc R t ∈ U \ (↑S : Set ℂ) := by
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    exact ⟨hUR _ (halfDisc_norm_le hR.le ht) (halfDisc_im_nonneg hR.le ht),
      fun h => halfDisc_ne (hS _ (Finset.mem_coe.1 h)).1
        (hS _ (Finset.mem_coe.1 h)).2 rfl⟩
  have hSU : (↑S : Set ℂ) ⊆ U := fun s hs =>
    hUR s (hS s (Finset.mem_coe.1 hs)).1.le (hS s (Finset.mem_coe.1 hs)).2.le
  have hcont : ContinuousOn (fun t => f (halfDisc R t)) [[-R, R + π]] :=
    hf.continuousOn.comp (halfDisc_continuous R).continuousOn hin
  rw [← halfDisc_integral hR.le hcont,
    residue_theorem_path hU hconv (countable_singleton R)
      (halfDisc_continuous R).continuousOn
      (fun t ht => halfDisc_differentiableAt
        fun h => ht.2 (mem_singleton_iff.2 h))
      (halfDisc_deriv_integrable R _ _) (halfDisc_closed hR.le) S f hSU
      hin hf]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [halfDisc_winding hR (hS s hs).1 (hS s hs).2, one_mul]

/-! ### Closing the contour -/

theorem circleMap_im (R θ : ℝ) : (circleMap 0 R θ).im = R * Real.sin θ := by
  rw [circleMap, zero_add, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_im]

/-- **The half-circle is short** (§3.A): its integral is at most the
largest value of `|g|` on it times its length `πR`. -/
theorem arc_bound {g : ℂ → ℂ} {R M : ℝ} (hR : 0 ≤ R)
    (hM : ∀ z : ℂ, ‖z‖ = R → 0 ≤ z.im → ‖g z‖ ≤ M) :
    ‖∫ θ in 0..π, g (circleMap 0 R θ) * (circleMap 0 R θ * I)‖
      ≤ π * R * M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
    (b := π) (C := M * R)
    (f := fun θ => g (circleMap 0 R θ) * (circleMap 0 R θ * I)) ?_
  · rw [sub_zero, abs_of_pos Real.pi_pos] at h
    linarith
  · intro θ hθ
    rw [uIoc_of_le Real.pi_pos.le] at hθ
    have hn : ‖circleMap 0 R θ‖ = R := by
      rw [norm_circleMap_zero, abs_of_nonneg hR]
    have him : 0 ≤ (circleMap 0 R θ).im := by
      rw [circleMap_im]
      exact mul_nonneg hR
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, hn]
    exact mul_le_mul_of_nonneg_right (hM _ hn him) hR

/-- If `|g|` on the half-circle of radius `R` falls faster than `1/R`, the
integral over the half-circle tends to zero. -/
theorem arc_tendsto_zero {g : ℂ → ℂ} {M : ℝ → ℝ}
    (hM : ∀ᶠ R in atTop, ∀ z : ℂ, ‖z‖ = R → 0 ≤ z.im → ‖g z‖ ≤ M R)
    (hlim : Tendsto (fun R => R * M R) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ =>
      ∫ θ in 0..π, g (circleMap 0 R θ) * (circleMap 0 R θ * I))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun R => π * (R * M R)) atTop (𝓝 0) := by
    simpa using hlim.const_mul π
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hM, eventually_ge_atTop 0] with R hR h0R
  have := arc_bound h0R hR
  linarith

/-- **Closing the contour** (§3.A). Let `f` be holomorphic on an open
convex set that contains the closed upper half-plane, except at finitely
many points above the real axis, and let its integrals over the large
half-circles tend to zero. Then the integrals over `[-R, R]` tend to `2πi`
times the sum of the residues. -/
theorem real_integral_limit {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hUH : ∀ z : ℂ, 0 ≤ z.im → z ∈ U) (S : Finset ℂ)
    (hS : ∀ s ∈ S, 0 < s.im) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (U \ ↑S))
    (harc : Tendsto (fun R : ℝ =>
      ∫ θ in 0..π, f (circleMap 0 R θ) * (circleMap 0 R θ * I))
      atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ x in -R..R, f x) atTop
      (𝓝 (2 * π * I * ∑ s ∈ S, residue f s)) := by
  have h := (tendsto_const_nhds
    (x := 2 * π * I * ∑ s ∈ S, residue f s)).sub harc
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (∑ s ∈ S, ‖s‖)] with R hR
  have hR0 : 0 < R :=
    lt_of_le_of_lt (Finset.sum_nonneg fun s _ => norm_nonneg s) hR
  have hS' : ∀ s ∈ S, ‖s‖ < R ∧ 0 < s.im := fun s hs =>
    ⟨lt_of_le_of_lt
      (Finset.single_le_sum (f := fun s : ℂ => ‖s‖)
        (fun s _ => norm_nonneg s) hs) hR, hS s hs⟩
  have := halfDisc_theorem hU hconv hR0 (fun z _ hz => hUH z hz) S hS' hf
  rw [← this]
  ring

/-- **Jordan's inequality**: `∫₀^π e^{-a sin θ} dθ ≤ π/a`. The sine stays
above the chord, `sin θ ≥ 2θ/π` on the first quarter. -/
theorem jordan_integral {a : ℝ} (ha : 0 < a) :
    ∫ θ in 0..π, Real.exp (-(a * Real.sin θ)) ≤ π / a := by
  have hπ := Real.pi_pos
  have hcont : Continuous fun θ : ℝ => Real.exp (-(a * Real.sin θ)) := by
    fun_prop
  have hsym : ∫ θ in π / 2..π, Real.exp (-(a * Real.sin θ))
      = ∫ θ in 0..π / 2, Real.exp (-(a * Real.sin θ)) := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π / 2)
      (fun θ : ℝ => Real.exp (-(a * Real.sin θ))) π
    simp only [Real.sin_pi_sub, sub_zero] at h
    rw [h]
    congr 1
    ring
  have hle : ∫ θ in 0..π / 2, Real.exp (-(a * Real.sin θ))
      ≤ ∫ θ in 0..π / 2, Real.exp (-(2 * a / π) * θ) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      (hcont.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ hθ => ?_
    refine Real.exp_le_exp.2 ?_
    have h1 := Real.mul_le_sin hθ.1 hθ.2
    have h2 : a * (2 / π * θ) ≤ a * Real.sin θ :=
      mul_le_mul_of_nonneg_left h1 ha.le
    have h3 : -(2 * a / π) * θ = -(a * (2 / π * θ)) := by ring
    rw [h3]
    linarith
  have hval : ∫ θ in 0..π / 2, Real.exp (-(2 * a / π) * θ)
      = (1 - Real.exp (-a)) * (π / (2 * a)) := by
    have hc : -(2 * a / π) ≠ 0 := by
      have : 0 < 2 * a / π := by positivity
      linarith
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.exp x) hc,
      integral_exp, mul_zero, Real.exp_zero, smul_eq_mul]
    have h4 : -(2 * a / π) * (π / 2) = -a := by
      field_simp
    rw [h4]
    field_simp
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (π / 2))
    (hcont.intervalIntegrable (π / 2) π), hsym]
  have h5 : (1 - Real.exp (-a)) * (π / (2 * a)) ≤ π / (2 * a) := by
    have h6 : 0 ≤ Real.exp (-a) := (Real.exp_pos _).le
    have h7 : 0 ≤ π / (2 * a) := by positivity
    nlinarith
  have h8 : π / a = π / (2 * a) + π / (2 * a) := by
    field_simp
    ring
  rw [hval] at hle
  linarith

/-- **Jordan's lemma** on one half-circle: with the factor `e^{irz}`,
`r > 0`, the integral over the half-circle is at most `πM/r`, whatever
the radius. -/
theorem jordan_arc_bound {g : ℂ → ℂ} {R M r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hM : ∀ z : ℂ, ‖z‖ = R → 0 ≤ z.im → ‖g z‖ ≤ M) :
    ‖∫ θ in 0..π, g (circleMap 0 R θ) * exp (I * r * circleMap 0 R θ)
      * (circleMap 0 R θ * I)‖ ≤ π * M / r := by
  have hM0 : 0 ≤ M := by
    have := hM R (by rw [Complex.norm_real, Real.norm_of_nonneg hR.le])
      (by simp)
    exact (norm_nonneg _).trans this
  have hcont : Continuous fun θ : ℝ =>
      M * R * Real.exp (-(r * R * Real.sin θ)) := by
    fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := π)
    (μ := volume) Real.pi_pos.le
    (f := fun θ => g (circleMap 0 R θ) * exp (I * r * circleMap 0 R θ)
      * (circleMap 0 R θ * I))
    (g := fun θ => M * R * Real.exp (-(r * R * Real.sin θ)))
    (Filter.Eventually.of_forall fun θ hθ => ?_)
    (hcont.intervalIntegrable _ _)
  · refine h.trans ?_
    rw [intervalIntegral.integral_const_mul]
    have hj := jordan_integral (mul_pos hr hR)
    have h1 : M * R * ∫ θ in 0..π, Real.exp (-(r * R * Real.sin θ))
        ≤ M * R * (π / (r * R)) :=
      mul_le_mul_of_nonneg_left hj (by positivity)
    have h2 : M * R * (π / (r * R)) = π * M / r := by
      field_simp
    linarith
  · have hn : ‖circleMap 0 R θ‖ = R := by
      rw [norm_circleMap_zero, abs_of_pos hR]
    have him : 0 ≤ (circleMap 0 R θ).im := by
      rw [circleMap_im]
      exact mul_nonneg hR.le
        (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le hθ.2)
    have hre : (I * r * circleMap 0 R θ).re = -(r * R * Real.sin θ) := by
      have : I * r * circleMap 0 R θ = (r : ℂ) * (I * circleMap 0 R θ) := by
        ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re, circleMap_im]
      ring
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, hn,
      Complex.norm_exp, hre]
    have := hM _ hn him
    have hexp : 0 ≤ Real.exp (-(r * R * Real.sin θ)) := (Real.exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_right this hexp]

/-- **Jordan's lemma** (§3.B): if `g` tends to zero on the large
half-circles, however slowly, the integrals of `g(z) e^{irz}` over them
tend to zero. -/
theorem jordan_tendsto_zero {g : ℂ → ℂ} {M : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hM : ∀ᶠ R in atTop, ∀ z : ℂ, ‖z‖ = R → 0 ≤ z.im → ‖g z‖ ≤ M R)
    (hlim : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ θ in 0..π, g (circleMap 0 R θ)
      * exp (I * r * circleMap 0 R θ) * (circleMap 0 R θ * I))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun R => π * M R / r) atTop (𝓝 0) := by
    simpa using (hlim.const_mul π).div_const r
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hM, eventually_gt_atTop 0] with R hR h0R
  exact jordan_arc_bound h0R hr hR

/-! ### Three integrals over the whole line -/

theorem halfPlane_open (a : ℝ) : IsOpen {z : ℂ | a < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

theorem norm_sq_add_ge (z c : ℂ) : ‖z‖ ^ 2 - ‖c‖ ≤ ‖z ^ 2 + c‖ := by
  have h := norm_sub_norm_le (z ^ 2) (-c)
  rw [norm_pow, norm_neg, sub_neg_eq_add] at h
  exact h

theorem tendsto_div_sq_sub (C a : ℝ) :
    Tendsto (fun R : ℝ => C * R / (R ^ 2 - a)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h2 : Tendsto (fun R : ℝ => 1 - a * R⁻¹ ^ 2) atTop
      (𝓝 (1 - a * 0 ^ 2)) :=
    tendsto_const_nhds.sub ((h1.pow 2).const_mul a)
  have h3 : Tendsto (fun R : ℝ => C * R⁻¹ / (1 - a * R⁻¹ ^ 2)) atTop
      (𝓝 (C * 0 / (1 - a * 0 ^ 2))) :=
    (h1.const_mul C).div h2 (by norm_num)
  rw [mul_zero, zero_div] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (|a| + 1)] with R hR
  have ha := le_abs_self a
  have ha0 := abs_nonneg a
  have hR0 : R ≠ 0 := by linarith
  have hne : R ^ 2 - a ≠ 0 := by nlinarith
  field_simp

theorem sq_add_sq_ne_zero {m : ℝ} {z : ℂ} (hz : -m < z.im)
    (hne : z ≠ I * m) : z ^ 2 + (m : ℂ) ^ 2 ≠ 0 := by
  have h1 : z ^ 2 + (m : ℂ) ^ 2 = (z - I * m) * (z + I * m) := by
    ring_nf
    rw [I_sq]
    ring
  rw [h1]
  refine mul_ne_zero (sub_ne_zero.2 hne) fun h => ?_
  have h2 : (z + I * m).im = 0 := by rw [h, Complex.zero_im]
  rw [Complex.add_im, Complex.I_mul_im, Complex.ofReal_re] at h2
  linarith

/-- Functions `P(z)/(z² + m²)`, `P` entire: holomorphic above the line
`Im z = -m` except at `im`. -/
theorem div_sq_add_sq_differentiableOn {P : ℂ → ℂ} (hP : Differentiable ℂ P)
    (m : ℝ) : DifferentiableOn ℂ (fun z => P z / (z ^ 2 + (m : ℂ) ^ 2))
      ({z : ℂ | -m < z.im} \ (↑({I * m} : Finset ℂ) : Set ℂ)) := by
  intro z hz
  have hne : z ^ 2 + (m : ℂ) ^ 2 ≠ 0 :=
    sq_add_sq_ne_zero hz.1 fun h => hz.2 (by simp [h])
  have hd : DifferentiableAt ℂ (fun z : ℂ => z ^ 2 + (m : ℂ) ^ 2) z := by
    fun_prop
  exact (hP.differentiableAt.div hd hne).differentiableWithinAt

/-- Their residue at `im` is `P(im)/(2im)`. -/
theorem residue_div_sq_add_sq {P : ℂ → ℂ} (hP : Differentiable ℂ P) {m : ℝ}
    (hm : m ≠ 0) : residue (fun z => P z / (z ^ 2 + (m : ℂ) ^ 2)) (I * m)
      = P (I * m) / (2 * (I * m)) := by
  have hd : deriv (fun z : ℂ => z ^ 2 + (m : ℂ) ^ 2) (I * m)
      = 2 * (I * m) := by
    simp
  have h0 : (I * m) ^ 2 + (m : ℂ) ^ 2 = 0 := by
    rw [mul_pow, I_sq]
    ring
  have hm' : (2 : ℂ) * (I * m) ≠ 0 :=
    mul_ne_zero two_ne_zero
      (mul_ne_zero I_ne_zero (Complex.ofReal_ne_zero.2 hm))
  have h := residue_quotient (P := P)
    (Q := fun z => z ^ 2 + (m : ℂ) ^ 2) (c := I * m) one_pos
    hP.differentiableOn (by fun_prop) h0 (by rw [hd]; exact hm')
  rw [hd] at h
  exact h

/-- On the circle of radius `R > m` they are at most `C/(R² - m²)`, if
`|P| ≤ C` there. -/
theorem norm_div_sq_add_sq_le {P : ℂ → ℂ} {C R m : ℝ} (hm : 0 ≤ m)
    (hR : m < R) {z : ℂ} (hz : ‖z‖ = R) (hP : ‖P z‖ ≤ C) :
    ‖P z / (z ^ 2 + (m : ℂ) ^ 2)‖ ≤ C / (R ^ 2 - m ^ 2) := by
  have h1 : R ^ 2 - m ^ 2 ≤ ‖z ^ 2 + (m : ℂ) ^ 2‖ := by
    have h := norm_sq_add_ge z ((m : ℂ) ^ 2)
    rw [hz, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm] at h
    exact h
  have h2 : 0 < R ^ 2 - m ^ 2 := by nlinarith
  rw [norm_div]
  exact div_le_div₀ ((norm_nonneg _).trans hP) hP h2 h1

/-- The integrals over `[-R, R]` of `P(x)/(x² + m²)` tend to
`π P(im)/m`, if `P` is entire and bounded in the upper half-plane. -/
theorem limit_div_sq_add_sq {P : ℂ → ℂ} (hP : Differentiable ℂ P) {C m : ℝ}
    (hm : 0 < m) (hC : ∀ z : ℂ, 0 ≤ z.im → ‖P z‖ ≤ C) :
    Tendsto (fun R : ℝ => ∫ x in -R..R, P x / ((x : ℂ) ^ 2 + (m : ℂ) ^ 2))
      atTop (𝓝 (π * P (I * m) / m)) := by
  have harc := arc_tendsto_zero
    (g := fun z => P z / (z ^ 2 + (m : ℂ) ^ 2))
    (M := fun R => C / (R ^ 2 - m ^ 2)) ?_ ?_
  · have h := real_integral_limit (halfPlane_open (-m))
      (convex_halfSpace_im_gt _)
      (fun z hz => show -m < z.im by linarith) {I * m}
      (fun s hs => by rw [Finset.mem_singleton.1 hs]; simpa using hm)
      (div_sq_add_sq_differentiableOn hP m) harc
    rw [Finset.sum_singleton, residue_div_sq_add_sq hP hm.ne'] at h
    have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    have hval : 2 * π * I * (P (I * m) / (2 * (I * m)))
        = π * P (I * m) / m := by
      field_simp
    rw [hval] at h
    exact h
  · filter_upwards [eventually_gt_atTop m] with R hR z hz him
    exact norm_div_sq_add_sq_le hm.le hR hz (hC z him)
  · refine (tendsto_div_sq_sub C (m ^ 2)).congr fun R => ?_
    ring

/-- **The integral of §3.A, for every radius.** For `R > 1` the segment
`[-R, R]` and the half-circle together give `2πi · 1/(2i) = π`. -/
theorem halfDisc_one_add_sq {R : ℝ} (hR : 1 < R) :
    (∫ x in -R..R, 1 / ((x : ℂ) ^ 2 + 1))
      + ∫ θ in 0..π, 1 / (circleMap 0 R θ ^ 2 + 1) * (circleMap 0 R θ * I)
      = (π : ℂ) := by
  have h := halfDisc_theorem (halfPlane_open (-1)) (convex_halfSpace_im_gt _)
    (by linarith : (0 : ℝ) < R)
    (fun z _ hz => show (-1 : ℝ) < z.im by linarith) {I * (1 : ℝ)}
    (fun s hs => by rw [Finset.mem_singleton.1 hs]; simpa using hR)
    (div_sq_add_sq_differentiableOn (P := fun _ => 1)
      (differentiable_const _) 1)
  rw [Finset.sum_singleton, residue_div_sq_add_sq (differentiable_const _)
    one_ne_zero] at h
  simp only [Complex.ofReal_one, one_pow, mul_one] at h
  rw [h]
  field_simp

/-- **The limit of §3.A**: the half-circle drops out and
`∫_{-R}^{R} dx/(1 + x²) → π`. -/
theorem limit_one_add_sq :
    Tendsto (fun R : ℝ => ∫ x in -R..R, 1 / ((x : ℂ) ^ 2 + 1)) atTop
      (𝓝 (π : ℂ)) := by
  have h := limit_div_sq_add_sq (P := fun _ => 1) (differentiable_const _)
    (C := 1) one_pos fun z _ => by simp
  simpa using h

theorem norm_exp_I_mul_le {z : ℂ} (hz : 0 ≤ z.im) : ‖exp (I * z)‖ ≤ 1 := by
  rw [Complex.norm_exp, Complex.I_mul_re]
  exact Real.exp_le_one_iff.2 (by linarith)

/-- **The limit of §3.B**: with `e^{iz}`, which is at most `1` above the
axis, `∫_{-R}^{R} e^{ix}/(1 + x²) dx → 2πi · e^{-1}/(2i) = π/e`. -/
theorem limit_fourier :
    Tendsto (fun R : ℝ => ∫ x in -R..R, exp (I * x) / ((x : ℂ) ^ 2 + 1))
      atTop (𝓝 ((π : ℂ) / exp 1)) := by
  have h := limit_div_sq_add_sq (P := fun z => exp (I * z)) (by fun_prop)
    (C := 1) one_pos fun z hz => norm_exp_I_mul_le hz
  have hval : (π : ℂ) * exp (I * (I * ((1 : ℝ) : ℂ))) / ((1 : ℝ) : ℂ)
      = π / exp 1 := by
    rw [Complex.ofReal_one, mul_one, I_mul_I, Complex.exp_neg, div_one,
      div_eq_mul_inv]
  rw [hval] at h
  simpa using h

/-- **The Fourier integral of §3.B**:
`∫_{-∞}^{∞} cos x/(1 + x²) dx = π/e`. -/
theorem integral_cos_div_one_add_sq :
    ∫ x : ℝ, Real.cos x / (x ^ 2 + 1) = π / Real.exp 1 := by
  have hint : Integrable fun x : ℝ => Real.cos x / (x ^ 2 + 1) := by
    refine integrable_inv_one_add_sq.mono'
      (Continuous.aestronglyMeasurable ?_)
      (Filter.Eventually.of_forall fun x => ?_)
    · exact Real.continuous_cos.div (by fun_prop) fun x => by positivity
    · rw [Real.norm_eq_abs, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < x ^ 2 + 1), div_eq_mul_inv,
        add_comm (x ^ 2) 1]
      exact mul_le_of_le_one_left (by positivity) (Real.abs_cos_le_one x)
  have h1 := intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot
    tendsto_id
  have hcast : ∀ x : ℝ, (x : ℂ) ^ 2 + 1 = ((x ^ 2 + 1 : ℝ) : ℂ) := by
    intro x
    push_cast
    ring
  have hnum : Continuous fun x : ℝ => exp (I * (x : ℂ)) := by fun_prop
  have hden : Continuous fun x : ℝ => (x : ℂ) ^ 2 + 1 := by fun_prop
  have hpos : ∀ x : ℝ, (x : ℂ) ^ 2 + 1 ≠ 0 := by
    intro x
    rw [hcast x]
    have hx : (0 : ℝ) < x ^ 2 + 1 := by positivity
    exact Complex.ofReal_ne_zero.2 hx.ne'
  have hc : Continuous fun x : ℝ => exp (I * x) / ((x : ℂ) ^ 2 + 1) :=
    hnum.div hden hpos
  have h3 : ∀ R : ℝ, (∫ x in -R..R, exp (I * x) / ((x : ℂ) ^ 2 + 1)).re
      = ∫ x in -R..R, Real.cos x / (x ^ 2 + 1) := by
    intro R
    have hcomm : ∫ x in -R..R,
        Complex.reCLM (exp (I * x) / ((x : ℂ) ^ 2 + 1))
        = Complex.reCLM (∫ x in -R..R, exp (I * x) / ((x : ℂ) ^ 2 + 1)) :=
      Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hcast x, Complex.div_ofReal_re, mul_comm I,
      Complex.exp_ofReal_mul_I_re]
  have h2 := (Complex.continuous_re.tendsto _).comp limit_fourier
  have hre : ((π : ℂ) / exp 1).re = π / Real.exp 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_exp, ← Complex.ofReal_div,
      Complex.ofReal_re]
  rw [hre] at h2
  exact tendsto_nhds_unique h1 (h2.congr h3)

/-- **Fourier integrals by residues** (§3.B, §6.C). Let `g` be holomorphic
on an open convex set that contains the closed upper half-plane, except at
finitely many points above the axis, and let it tend to zero on the large
half-circles. Then for `r > 0` the integrals of `g(x) e^{irx}` over
`[-R, R]` tend to `2πi` times the sum of the residues of `g(z) e^{irz}`. -/
theorem fourier_integral_limit {U : Set ℂ} (hU : IsOpen U)
    (hconv : Convex ℝ U) (hUH : ∀ z : ℂ, 0 ≤ z.im → z ∈ U) (S : Finset ℂ)
    (hS : ∀ s ∈ S, 0 < s.im) {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (U \ ↑S)) {M : ℝ → ℝ}
    (hM : ∀ᶠ R in atTop, ∀ z : ℂ, ‖z‖ = R → 0 ≤ z.im → ‖g z‖ ≤ M R)
    (hlim : Tendsto M atTop (𝓝 0)) :
    Tendsto (fun R : ℝ => ∫ x in -R..R, g x * exp (I * r * x)) atTop
      (𝓝 (2 * π * I * ∑ s ∈ S,
        residue (fun z => g z * exp (I * r * z)) s)) := by
  have hexp : Differentiable ℂ fun z : ℂ => exp (I * r * z) := by fun_prop
  have hf : DifferentiableOn ℂ (fun z => g z * exp (I * r * z))
      (U \ ↑S) := fun z hz =>
    (hg z hz).fun_mul hexp.differentiableAt.differentiableWithinAt
  exact real_integral_limit (f := fun z => g z * exp (I * r * z)) hU hconv
    hUH S hS hf (jordan_tendsto_zero hr hM hlim)

/-- **Yukawa's integral** (§6.C): for `m, r > 0` the integrals of
`k e^{ikr}/(k² + m²)` over `[-R, R]` tend to `iπ e^{-mr}`. The integrand
falls only like `1/k`, so the half-circle needs Jordan's lemma. -/
theorem yukawa_limit {m r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    Tendsto (fun R : ℝ => ∫ k in -R..R,
      (k : ℂ) / ((k : ℂ) ^ 2 + (m : ℂ) ^ 2) * exp (I * r * k)) atTop
      (𝓝 (I * π * exp (-(m * r)))) := by
  have h := fourier_integral_limit (halfPlane_open (-m))
    (convex_halfSpace_im_gt _) (fun z hz => show -m < z.im by linarith)
    {I * m} (fun s hs => by rw [Finset.mem_singleton.1 hs]; simpa using hm)
    hr (div_sq_add_sq_differentiableOn (P := fun z => z) differentiable_id m)
    (M := fun R => R / (R ^ 2 - m ^ 2)) ?_ ?_
  · rw [Finset.sum_singleton] at h
    have hfun : (fun z : ℂ => z / (z ^ 2 + (m : ℂ) ^ 2) * exp (I * r * z))
        = fun z => (z * exp (I * r * z)) / (z ^ 2 + (m : ℂ) ^ 2) := by
      funext z
      ring
    have hres := residue_div_sq_add_sq
      (P := fun z => z * exp (I * r * z)) (by fun_prop) hm.ne'
    rw [hfun, hres] at h
    have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
    have hval : 2 * π * I * (I * m * exp (I * r * (I * m)) / (2 * (I * m)))
        = I * π * exp (-(m * r)) := by
      have hexp : I * r * (I * m) = -((m : ℂ) * r) := by
        ring_nf
        rw [I_sq]
        ring
      rw [hexp]
      field_simp
    rw [hval] at h
    exact h
  · filter_upwards [eventually_gt_atTop m] with R hR z hz _
    exact norm_div_sq_add_sq_le (P := fun z => z) hm.le hR hz hz.le
  · refine (tendsto_div_sq_sub 1 (m ^ 2)).congr fun R => ?_
    ring

/-- The number in the formula of §6.C: the imaginary part of the limit,
divided by `4π²r`, is Yukawa's potential `e^{-mr}/(4πr)`. -/
theorem yukawa_value (m : ℝ) {r : ℝ} (hr : 0 < r) :
    1 / (4 * π ^ 2 * r) * (I * π * exp (-((m : ℂ) * r))).im
      = Real.exp (-(m * r)) / (4 * π * r) := by
  have h : I * π * exp (-((m : ℂ) * r))
      = ((π * Real.exp (-(m * r)) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  field_simp

/-! ### The two poles of `1/(1 + z²)` -/

/-- The lower pole (§1.C): the residue of `1/(1 + z²)` at `-i` is
`-1/(2i)`. -/
theorem ex_simple_pole_neg :
    residue (fun z => 1 / (1 + z ^ 2)) (-I) = -(1 / (2 * I)) := by
  have hd : deriv (fun z : ℂ => 1 + z ^ 2) (-I) = 2 * (-I) := by simp
  have h := residue_quotient (P := fun _ => 1) (Q := fun z => 1 + z ^ 2)
    (c := -I) one_pos (differentiableOn_const _) (by fun_prop) (by simp)
    (by rw [hd]; simp)
  rw [hd] at h
  rw [h]
  field_simp

theorem one_add_sq_ne_zero {z : ℂ}
    (hz : z ∉ (↑({I, -I} : Finset ℂ) : Set ℂ)) : 1 + z ^ 2 ≠ 0 := by
  have h1 : 1 + z ^ 2 = (z - I) * (z + I) := by
    ring_nf
    rw [I_sq]
    ring
  rw [h1]
  refine mul_ne_zero (sub_ne_zero.2 fun h => hz (by simp [h])) fun h => hz ?_
  have h2 : z = -I := eq_neg_of_add_eq_zero_left h
  simp [h2]

/-- **Both poles inside** (§1.C): around every circle `|z| = R`, `R > 1`,
the integral of `1/(1 + z²)` is `2πi(1/(2i) - 1/(2i)) = 0`. -/
theorem circle_one_add_sq_zero {R : ℝ} (hR : 1 < R) :
    ∮ z in C(0, R), 1 / (1 + z ^ 2) = (0 : ℂ) := by
  have hne : (I : ℂ) ≠ -I := by
    intro h
    have h' := congrArg Complex.im h
    simp at h'
    linarith
  have hdiff : Differentiable ℂ fun z : ℂ => 1 + z ^ 2 := by fun_prop
  have hD : ∀ z : ℂ, z ∉ (↑({I, -I} : Finset ℂ) : Set ℂ) →
      DifferentiableAt ℂ (fun z : ℂ => 1 / (1 + z ^ 2)) z := by
    intro z hz
    exact (differentiableAt_const (1 : ℂ)).fun_div hdiff.differentiableAt
      (one_add_sq_ne_zero hz)
  have hS : (↑({I, -I} : Finset ℂ) : Set ℂ) ⊆ ball 0 R := by
    intro s hs
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> simpa [mem_ball_zero_iff] using hR
  have hc : ContinuousOn (fun z : ℂ => 1 / (1 + z ^ 2))
      (closedBall 0 R \ (↑({I, -I} : Finset ℂ) : Set ℂ)) := fun z hz =>
    (hD z hz.2).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℂ (fun z : ℂ => 1 / (1 + z ^ 2))
      (ball 0 R \ (↑({I, -I} : Finset ℂ) : Set ℂ)) := fun z hz =>
    (hD z hz.2).differentiableWithinAt
  rw [residue_theorem (by linarith : (0 : ℝ) < R) {I, -I} _ hS hc hd,
    Finset.sum_pair hne, ex_simple_pole, ex_simple_pole_neg]
  ring

/-- **Sanity check** (§1.C): on the circle of radius `R > 1` the integral
is at most `2πR/(R² - 1)`, which is as small as one likes. -/
theorem circle_one_add_sq_bound {R : ℝ} (hR : 1 < R) :
    ‖∮ z in C(0, R), 1 / (1 + z ^ 2)‖ ≤ 2 * π * R / (R ^ 2 - 1) := by
  have h := circleIntegral.norm_integral_le_of_norm_le_const (c := 0)
    (R := R) (C := 1 / (R ^ 2 - 1)) (f := fun z => 1 / (1 + z ^ 2))
    (by linarith) fun z hz => ?_
  · rw [mul_one_div] at h
    exact h
  · have hz' : ‖z‖ = R := by simpa using hz
    have h1 := norm_div_sq_add_sq_le (P := fun _ => 1) (C := 1) (m := 1)
      zero_le_one hR hz' (by simp)
    simpa [add_comm] using h1

/-! ## §3.C. A sum from the cotangent -/

/-- Away from the whole numbers `sin (πz)` is not zero. -/
theorem sin_pi_mul_ne_zero {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) :
    Complex.sin (π * z) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine hz k (mul_left_cancel₀ hπ ?_)
  rw [hk]
  ring

/-- **The cotangent picks the values at the whole numbers** (§3.C):
`π cot (πz)` has a simple pole with the residue `1` at every whole number
`n`, so the residue of `π cot (πz) h(z)` there is `h(n)`. -/
theorem residue_cot_mul {h : ℂ → ℂ} (n : ℤ) {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (ball (n : ℂ) R)) :
    residue (fun z => π * Complex.cot (π * z) * h z) n = h n := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hform : (fun z => π * Complex.cot (π * z) * h z)
      = fun z => (π * Complex.cos (π * z) * h z) / Complex.sin (π * z) := by
    funext z
    rw [Complex.cot_eq_cos_div_sin]
    ring
  have hP : DifferentiableOn ℂ (fun z => π * Complex.cos (π * z) * h z)
      (ball (n : ℂ) R) := by
    have h1 : Differentiable ℂ
        (fun z : ℂ => (π : ℂ) * Complex.cos (π * z)) := by
      fun_prop
    exact fun z hz => (h1.differentiableAt.fun_mul
      (hh.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
  have hQ : Differentiable ℂ (fun z : ℂ => Complex.sin (π * z)) := by
    fun_prop
  have hQd : deriv (fun z : ℂ => Complex.sin (π * z)) n
      = Complex.cos (π * n) * π := by
    have h1 : HasDerivAt (fun z : ℂ => Complex.sin (π * z))
        (Complex.cos (π * n) * (π * 1)) (n : ℂ) :=
      ((hasDerivAt_id (n : ℂ)).const_mul (π : ℂ)).csin
    rw [h1.deriv, mul_one]
  have hsin : Complex.sin (π * n) = 0 := by
    rw [mul_comm]
    exact Complex.sin_int_mul_pi n
  have hcos : Complex.cos (π * n) ≠ 0 := by
    intro h0
    have h1 := Complex.sin_sq_add_cos_sq (π * n)
    rw [hsin, h0] at h1
    norm_num at h1
  have hne : deriv (fun z : ℂ => Complex.sin (π * z)) n ≠ 0 := by
    rw [hQd]
    exact mul_ne_zero hcos hπ
  rw [hform, residue_quotient hR hP hQ.differentiableOn hsin hne, hQd]
  show π * Complex.cos (π * n) * h n / (Complex.cos (π * n) * π) = h n
  field_simp

/-- `π cot (πz)` has the residue `1` at every whole number (§3.C). -/
theorem residue_cot (n : ℤ) :
    residue (fun z => π * Complex.cot (π * z)) n = 1 := by
  have h := residue_cot_mul (h := fun _ => 1) n one_pos
    (differentiableOn_const _)
  simpa using h

/-- **The residues of §3.C away from the origin**: `π cot (πz)/z²` has the
residue `1/n²` at the whole number `n ≠ 0`. -/
theorem residue_cot_sq {n : ℤ} (hn : n ≠ 0) :
    residue (fun z => π * Complex.cot (π * z) / z ^ 2) n
      = 1 / (n : ℂ) ^ 2 := by
  have hd : DifferentiableOn ℂ (fun z : ℂ => 1 / z ^ 2) (ball (n : ℂ) 1) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [mem_ball_iff_norm, zero_sub, norm_neg, Complex.norm_intCast] at hz
      have h2 : |n| < 1 := by exact_mod_cast hz
      exact hn (Int.abs_lt_one_iff.1 h2)
    have hp : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) z := by fun_prop
    exact ((differentiableAt_const (1 : ℂ)).fun_div hp
      (pow_ne_zero 2 hz0)).differentiableWithinAt
  have h := residue_cot_mul n one_pos hd
  have hform : (fun z => π * Complex.cot (π * z) / z ^ 2)
      = fun z => π * Complex.cot (π * z) * (1 / z ^ 2) := by
    funext z
    rw [mul_one_div]
  rw [hform, h]

/-- The next term of the cotangent (§3.C): `(w cot w - 1)/w² → -1/3` at
the origin, from `cot w = 1/w - w/3 - …`. -/
theorem cot_limit :
    Tendsto (fun w : ℂ => (w * Complex.cot w - 1) / w ^ 2) (𝓝[≠] 0)
      (𝓝 (-(1 / 3))) := by
  have hu : Tendsto
      (fun w : ℂ => (w * Complex.cos w - Complex.sin w) / w ^ 3) (𝓝[≠] 0)
      (𝓝 (-(1 / 3))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun w : ℂ => ‖w‖) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun w : ℂ => ‖w‖) (𝓝 0) (𝓝 ‖(0 : ℂ)‖) :=
        continuous_norm.tendsto 0
      rw [norm_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
    have hball : closedBall (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds 0 one_pos)
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hw0
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    have hw0' : w ≠ 0 := hw0
    have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw0'
    have hc := Complex.cos_bound hw1
    have hs := Complex.sin_bound hw1
    have heq : (w * Complex.cos w - Complex.sin w) / w ^ 3 - -(1 / 3)
        = (w * (Complex.cos w - (1 - w ^ 2 / 2))
            - (Complex.sin w - (w - w ^ 3 / 6))) / w ^ 3 := by
      field_simp
      ring
    rw [heq, norm_div, norm_pow, div_le_iff₀ (pow_pos hwpos 3)]
    have h5 : ‖w‖ ^ 5 ≤ ‖w‖ ^ 4 :=
      pow_le_pow_of_le_one (norm_nonneg w) hw1 (by norm_num)
    calc ‖w * (Complex.cos w - (1 - w ^ 2 / 2))
            - (Complex.sin w - (w - w ^ 3 / 6))‖
        ≤ ‖w * (Complex.cos w - (1 - w ^ 2 / 2))‖
            + ‖Complex.sin w - (w - w ^ 3 / 6)‖ := norm_sub_le _ _
      _ ≤ ‖w‖ * (‖w‖ ^ 4 * (5 / 96)) + ‖w‖ ^ 5 / 100 := by
          rw [norm_mul]
          gcongr
      _ ≤ ‖w‖ * ‖w‖ ^ 3 := by
          nlinarith [pow_nonneg (norm_nonneg w) 5]
  have hv : Tendsto (fun w : ℂ => Complex.sin w / w) (𝓝[≠] 0) (𝓝 1) := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 (Complex.hasDerivAt_sin 0)
    rw [Complex.cos_zero] at h1
    refine h1.congr fun w => ?_
    rw [slope_def_field, Complex.sin_zero, sub_zero, sub_zero]
  have hquot := hu.div hv one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  have hsin : ∀ᶠ w : ℂ in 𝓝[≠] 0, Complex.sin w ≠ 0 := by
    filter_upwards [hv.eventually_ne one_ne_zero] with w hw h0
    exact hw (by rw [h0, zero_div])
  filter_upwards [hsin, self_mem_nhdsWithin] with w hs hw0
  have hw0' : w ≠ 0 := hw0
  show (w * Complex.cos w - Complex.sin w) / w ^ 3 / (Complex.sin w / w)
    = (w * Complex.cot w - 1) / w ^ 2
  rw [Complex.cot_eq_cos_div_sin]
  field_simp

/-- Away from the whole numbers `π cot (πz)/z²` is holomorphic. -/
theorem cot_sq_differentiableAt {z : ℂ} (hz : ∀ n : ℤ, z ≠ n) :
    DifferentiableAt ℂ (fun z : ℂ => π * Complex.cot (π * z) / z ^ 2) z := by
  have hz0 : z ≠ 0 := by
    have h := hz 0
    rwa [Int.cast_zero] at h
  have hsin : Complex.sin (π * z) ≠ 0 := sin_pi_mul_ne_zero hz
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.cos (π * z)) z := by
    fun_prop
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.sin (π * z)) z := by
    fun_prop
  have h3 : DifferentiableAt ℂ (fun z : ℂ =>
      (π : ℂ) * (Complex.cos (π * z) / Complex.sin (π * z))) z :=
    (differentiableAt_const _).fun_mul (h1.fun_div h2 hsin)
  have h4 : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) z := by fun_prop
  have h5 := h3.fun_div h4 (pow_ne_zero 2 hz0)
  refine h5.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [Complex.cot_eq_cos_div_sin]

/-- In the unit disc without its centre `π cot (πz)/z²` is holomorphic. -/
theorem cot_sq_differentiableOn :
    DifferentiableOn ℂ (fun z : ℂ => π * Complex.cot (π * z) / z ^ 2)
      (ball 0 1 \ {0}) := by
  intro z hz
  have hz0 : z ≠ 0 := hz.2
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
  refine (cot_sq_differentiableAt fun n hn => ?_).differentiableWithinAt
  have h1 : ‖(n : ℂ)‖ < 1 := hn ▸ hzn
  rw [Complex.norm_intCast] at h1
  have h2 : |n| < 1 := by exact_mod_cast h1
  rw [Int.abs_lt_one_iff.1 h2, Int.cast_zero] at hn
  exact hz0 hn

/-- **The residue of §3.C at the origin**: `π cot (πz)/z²` has the residue
`-π²/3` at `0`. -/
theorem residue_cot_sq_zero :
    residue (fun z => π * Complex.cot (π * z) / z ^ 2) 0
      = -((π : ℂ) ^ 2 / 3) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hpow : DifferentiableOn ℂ (fun z : ℂ => (z - 0) ^ (-3 : ℤ))
      (ball 0 1 \ {0}) := by
    intro z hz
    have hd : DifferentiableAt ℂ (fun z : ℂ => z - 0) z := by fun_prop
    have hz0 : z - 0 ≠ 0 := by
      rw [sub_zero]
      exact hz.2
    exact (hd.zpow (Or.inl hz0)).differentiableWithinAt
  have hr : DifferentiableOn ℂ
      (fun z : ℂ => π * Complex.cot (π * z) / z ^ 2 - (z - 0) ^ (-3 : ℤ))
      (ball 0 1 \ {0}) := cot_sq_differentiableOn.sub hpow
  have hlim : Tendsto (fun z : ℂ => (z - 0) *
      (π * Complex.cot (π * z) / z ^ 2 - (z - 0) ^ (-3 : ℤ))) (𝓝[≠] 0)
      (𝓝 (-((π : ℂ) ^ 2 / 3))) := by
    have hscale : Tendsto (fun z : ℂ => (π : ℂ) * z) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun z : ℂ => (π : ℂ) * z) (𝓝 0)
            (𝓝 ((π : ℂ) * 0)) :=
          (continuous_const.mul continuous_id).tendsto 0
        rw [mul_zero] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact mul_ne_zero hπ hz
    have h1 := (cot_limit.comp hscale).const_mul ((π : ℂ) ^ 2)
    have h2 : (π : ℂ) ^ 2 * -(1 / 3) = -((π : ℂ) ^ 2 / 3) := by ring
    rw [h2] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz0 : z ≠ 0 := hz
    have hz3 : z ^ (-3 : ℤ) = (z ^ 3)⁻¹ := by
      rw [zpow_neg]
      norm_cast
    simp only [Function.comp_apply, sub_zero]
    rw [hz3]
    field_simp
  have hres := residue_limit one_pos hr hlim
  have hsplit : (fun z : ℂ => π * Complex.cot (π * z) / z ^ 2)
      = fun z => (π * Complex.cot (π * z) / z ^ 2 - (z - 0) ^ (-3 : ℤ))
          + (z - 0) ^ (-3 : ℤ) := by
    funext z
    ring
  rw [hsplit, residue_add one_pos hr hpow, hres, residue_zpow 0 (-3)]
  simp

/-- **Euler's sum from the residues** (§3.C): the residues of
`π cot (πz)/z²` at all the whole numbers add up to zero, which is
`2 Σ 1/n² - π²/3 = 0`. The value of the sum is Mathlib's `hasSum_zeta_two`. -/
theorem residues_cot_sq_sum :
    HasSum (fun n : ℤ =>
      residue (fun z => π * Complex.cot (π * z) / z ^ 2) (n : ℂ)) 0 := by
  have hz : HasSum (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ 2)
      ((π : ℂ) ^ 2 / 6) := by
    have h1 := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
      sub_zero] at h1
    have h2 := Complex.hasSum_ofReal.2 h1
    push_cast at h2
    exact h2
  have hpos : HasSum (fun n : ℕ =>
      residue (fun z => π * Complex.cot (π * z) / z ^ 2) ((n : ℤ) : ℂ))
      (-((π : ℂ) ^ 2 / 3) + (π : ℂ) ^ 2 / 6) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    have hf0 : residue (fun z => π * Complex.cot (π * z) / z ^ 2)
        (((0 : ℕ) : ℤ) : ℂ) = -((π : ℂ) ^ 2 / 3) := by
      simpa using residue_cot_sq_zero
    rw [Finset.sum_range_one, hf0]
    have hterm : ∀ n : ℕ,
        residue (fun z => π * Complex.cot (π * z) / z ^ 2)
          (((n + 1 : ℕ) : ℤ) : ℂ) = 1 / ((n : ℂ) + 1) ^ 2 := by
      intro n
      rw [residue_cot_sq (n := ((n + 1 : ℕ) : ℤ))
        (by exact_mod_cast Nat.succ_ne_zero n)]
      push_cast
      rfl
    simp only [hterm]
    convert hz using 1
    ring
  have hneg : HasSum (fun n : ℕ =>
      residue (fun z => π * Complex.cot (π * z) / z ^ 2)
        ((-((n : ℤ) + 1) : ℤ) : ℂ)) ((π : ℂ) ^ 2 / 6) := by
    have hterm : ∀ n : ℕ,
        residue (fun z => π * Complex.cot (π * z) / z ^ 2)
          ((-((n : ℤ) + 1) : ℤ) : ℂ) = 1 / ((n : ℂ) + 1) ^ 2 := by
      intro n
      have hne : (-((n : ℤ) + 1)) ≠ 0 := by omega
      rw [residue_cot_sq hne]
      push_cast
      ring
    simp only [hterm]
    exact hz
  have h := HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ =>
      residue (fun z => π * Complex.cot (π * z) / z ^ 2) (n : ℂ)) hpos hneg
  convert h using 1
  ring

/-! ### Euler's sum from the residue theorem alone -/

/-- `|sin z|² = sin² x + sinh² y`. -/
theorem norm_sin_sq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hc := Real.cosh_sq z.im
  have hs := Real.sin_sq_add_cos_sq z.re
  rw [Complex.sin_eq z, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_add_mul_I]
  linear_combination (Real.sin z.re ^ 2) * hc + (Real.sinh z.im ^ 2) * hs

/-- `|cos z|² = cos² x + sinh² y`. -/
theorem norm_cos_sq (z : ℂ) :
    ‖Complex.cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h := norm_sin_sq (z + π / 2)
  have hre : (z + (π : ℂ) / 2).re = z.re + π / 2 := by simp
  have him : (z + (π : ℂ) / 2).im = z.im := by simp
  rwa [Complex.sin_add_pi_div_two, hre, him, Real.sin_add_pi_div_two] at h

/-- **The cotangent on the circles between the whole numbers** (§3.C): on
the circle of radius `N + 1/2` one has `|cos πz| ≤ (5/3) |sin πz|`. -/
theorem cot_bound (N : ℕ) {z : ℂ} (hz : ‖z‖ = N + 1 / 2) :
    ‖Complex.cos (π * z)‖ ^ 2 ≤ 25 / 9 * ‖Complex.sin (π * z)‖ ^ 2 := by
  have hπ := Real.pi_pos
  have hπ3 : (3 : ℝ) < π := Real.pi_gt_three
  have hre : ((π : ℂ) * z).re = π * z.re := by simp
  have him : ((π : ℂ) * z).im = π * z.im := by simp
  rw [norm_cos_sq, norm_sin_sq, hre, him]
  have hxy : z.re ^ 2 + z.im ^ 2 = ((N : ℝ) + 1 / 2) ^ 2 := by
    rw [← hz, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc1 : Real.cos (π * z.re) ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have hs0 : 0 ≤ Real.sin (π * z.re) ^ 2 := sq_nonneg _
  have hS0 : 0 ≤ Real.sinh (π * z.im) ^ 2 := sq_nonneg _
  by_cases hy4 : 1 / 4 ≤ |z.im|
  · have h1 : 3 / 4 ≤ |Real.sinh (π * z.im)| := by
      rw [Real.abs_sinh, abs_mul, abs_of_pos hπ]
      have h2 : π * |z.im| ≤ Real.sinh (π * |z.im|) :=
        Real.self_le_sinh_iff.2 (by positivity)
      nlinarith [abs_nonneg z.im]
    have h3 : 9 / 16 ≤ Real.sinh (π * z.im) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (Real.sinh (π * z.im))]
    linarith
  · rw [not_le] at hy4
    have hy2 : z.im ^ 2 < 1 / 16 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg z.im]
    have hxr : |z.re| ≤ N + 1 / 2 := by
      by_contra h
      rw [not_le] at h
      have h1 : ((N : ℝ) + 1 / 2) ^ 2 < |z.re| ^ 2 := by nlinarith
      rw [sq_abs] at h1
      nlinarith [sq_nonneg z.im]
    have hxl : (N : ℝ) + 3 / 8 ≤ |z.re| := by
      by_contra h
      rw [not_le] at h
      have h1 : |z.re| ^ 2 < ((N : ℝ) + 3 / 8) ^ 2 := by
        nlinarith [abs_nonneg z.re]
      rw [sq_abs] at h1
      nlinarith
    have hcos : Real.cos (2 * (π * z.re)) ≤ 0 := by
      have h1 : Real.cos (2 * (π * z.re))
          = Real.cos (2 * π * |z.re| - N * (2 * π)) := by
        rw [Real.cos_sub_nat_mul_two_pi, ← Real.cos_abs (2 * (π * z.re))]
        congr 1
        rw [abs_mul, abs_mul, abs_of_pos hπ, abs_of_pos two_pos]
        ring
      have e1 := mul_le_mul_of_nonneg_left hxl hπ.le
      have e2 := mul_le_mul_of_nonneg_left hxr hπ.le
      rw [h1]
      refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_ <;> nlinarith
    have hsq := Real.cos_sq (π * z.re)
    have hss := Real.sin_sq_add_cos_sq (π * z.re)
    linarith

/-- **The integrals over the large circles tend to zero** (§3.C): the
integral of `π cot (πz)/z²` over the circle of radius `N + 1/2` is at most
`(10π²/3)/(N + 1/2)`. -/
theorem cot_circle_bound (N : ℕ) :
    ‖∮ z in C(0, (N : ℝ) + 1 / 2), π * Complex.cot (π * z) / z ^ 2‖
      ≤ 10 * π ^ 2 / 3 / (N + 1 / 2) := by
  have hπ := Real.pi_pos
  have hr : (0 : ℝ) < N + 1 / 2 := by positivity
  have h := circleIntegral.norm_integral_le_of_norm_le_const hr.le
    (C := π * (5 / 3) / ((N : ℝ) + 1 / 2) ^ 2)
    (f := fun z => π * Complex.cot (π * z) / z ^ 2) (c := 0) ?_
  · refine h.trans (le_of_eq ?_)
    field_simp
    norm_num
  · intro z hz
    have hzn : ‖z‖ = N + 1 / 2 := mem_sphere_zero_iff_norm.1 hz
    have hb := cot_bound N hzn
    have hcs : ‖Complex.cos (π * z)‖ ≤ 5 / 3 * ‖Complex.sin (π * z)‖ := by
      have h1 : ‖Complex.cos (π * z)‖ ^ 2
          ≤ (5 / 3 * ‖Complex.sin (π * z)‖) ^ 2 := by
        rw [mul_pow]
        norm_num
        linarith
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h1
    have hq : ‖Complex.cos (π * z)‖ / ‖Complex.sin (π * z)‖ ≤ 5 / 3 :=
      div_le_of_le_mul₀ (norm_nonneg _) (by norm_num) hcs
    rw [norm_div, norm_mul, norm_pow, hzn, Complex.cot_eq_cos_div_sin,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hπ.le]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hq hπ.le) (by positivity)

/-- The whole numbers from `-N` to `N`, as complex numbers. -/
noncomputable def wholeNumbers (N : ℕ) : Finset ℂ :=
  (Finset.Icc (-(N : ℤ)) N).image fun n : ℤ => (n : ℂ)

/-- A sum over the whole numbers from `-N` to `N`, taken in pairs. -/
theorem sum_symmetric (F : ℤ → ℂ) (N : ℕ) :
    ∑ n ∈ Finset.Icc (-(N : ℤ)) N, F n
      = F 0 + ∑ k ∈ Finset.range N, (F (k + 1) + F (-(k + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hset : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ)
        = insert ((N : ℤ) + 1)
            (insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) N)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add,
        Nat.cast_one]
      omega
    rw [hset, Finset.sum_insert, Finset.sum_insert, ih,
      Finset.sum_range_succ]
    · ring
    all_goals
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega

/-- The residues of `π cot (πz)/z²` inside the circle of radius `N + 1/2`
add up to `-π²/3 + 2 (1 + 1/4 + … + 1/N²)`. -/
theorem residues_cot_sq_partial (N : ℕ) :
    ∑ s ∈ wholeNumbers N,
        residue (fun z => π * Complex.cot (π * z) / z ^ 2) s
      = -((π : ℂ) ^ 2 / 3)
        + 2 * ∑ k ∈ Finset.range N, 1 / ((k : ℂ) + 1) ^ 2 := by
  rw [wholeNumbers,
    Finset.sum_image (fun a _ b _ h => Int.cast_injective h),
    sum_symmetric]
  have h0 : residue (fun z => π * Complex.cot (π * z) / z ^ 2)
      ((0 : ℤ) : ℂ) = -((π : ℂ) ^ 2 / 3) := by
    simpa using residue_cot_sq_zero
  have hk : ∀ k : ℕ,
      residue (fun z => π * Complex.cot (π * z) / z ^ 2)
          (((k : ℤ) + 1 : ℤ) : ℂ)
        + residue (fun z => π * Complex.cot (π * z) / z ^ 2)
          ((-((k : ℤ) + 1) : ℤ) : ℂ)
        = 2 * (1 / ((k : ℂ) + 1) ^ 2) := by
    intro k
    rw [residue_cot_sq (by omega), residue_cot_sq (by omega)]
    push_cast
    ring
  rw [h0, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => hk k

/-- **How far the partial sums are from `π²/6`** (§3.C): at most
`(5π/6)/(N + 1/2)`, by the residue theorem on the circle of radius
`N + 1/2`. -/
theorem basel_partial (N : ℕ) :
    ‖(∑ k ∈ Finset.range N, 1 / ((k : ℂ) + 1) ^ 2) - (π : ℂ) ^ 2 / 6‖
      ≤ 5 * π / 6 / (N + 1 / 2) := by
  have hπ := Real.pi_pos
  have hr : (0 : ℝ) < N + 1 / 2 := by positivity
  have hmem : ∀ n : ℤ, (n : ℂ) ∈ closedBall (0 : ℂ) ((N : ℝ) + 1 / 2) →
      (n : ℂ) ∈ (↑(wholeNumbers N) : Set ℂ) := by
    intro n hn
    rw [mem_closedBall_zero_iff, Complex.norm_intCast] at hn
    have h1 : |n| ≤ (N : ℤ) := by
      by_contra h
      rw [not_le] at h
      have h2 : ((N : ℤ) + 1 : ℤ) ≤ |n| := h
      have h3 : ((N : ℝ) + 1) ≤ |(n : ℝ)| := by exact_mod_cast h2
      linarith
    rw [Finset.mem_coe, wholeNumbers, Finset.mem_image]
    exact ⟨n, Finset.mem_Icc.2 (abs_le.1 h1), rfl⟩
  have hS : (↑(wholeNumbers N) : Set ℂ) ⊆ ball 0 ((N : ℝ) + 1 / 2) := by
    intro s hs
    rw [Finset.mem_coe, wholeNumbers, Finset.mem_image] at hs
    obtain ⟨n, hn, rfl⟩ := hs
    rw [mem_ball_zero_iff, Complex.norm_intCast]
    have h1 := abs_le.2 (Finset.mem_Icc.1 hn)
    have h2 : |(n : ℝ)| ≤ (N : ℝ) := by exact_mod_cast h1
    linarith
  have hd : ∀ z ∈ closedBall (0 : ℂ) ((N : ℝ) + 1 / 2)
      \ (↑(wholeNumbers N) : Set ℂ),
      DifferentiableAt ℂ
        (fun z : ℂ => π * Complex.cot (π * z) / z ^ 2) z := by
    intro z hz
    refine cot_sq_differentiableAt fun n hn => hz.2 ?_
    rw [hn]
    exact hmem n (hn ▸ hz.1)
  have h := residue_theorem hr (wholeNumbers N)
    (fun z => π * Complex.cot (π * z) / z ^ 2) hS
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz =>
      (hd z ⟨ball_subset_closedBall hz.1, hz.2⟩).differentiableWithinAt)
  rw [residues_cot_sq_partial] at h
  have hb := cot_circle_bound N
  rw [h] at hb
  have heq : 2 * (π : ℂ) * I * (-((π : ℂ) ^ 2 / 3)
      + 2 * ∑ k ∈ Finset.range N, 1 / ((k : ℂ) + 1) ^ 2)
      = (4 * π * I) * ((∑ k ∈ Finset.range N, 1 / ((k : ℂ) + 1) ^ 2)
          - (π : ℂ) ^ 2 / 6) := by
    ring
  have h4 : ‖(4 * π * I : ℂ)‖ = 4 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hπ.le]
    norm_num
  rw [heq, norm_mul, h4] at hb
  rw [le_div_iff₀ hr]
  rw [le_div_iff₀ hr] at hb
  nlinarith

/-- **Euler's sum by residues** (§3.C), complete: the residue theorem on the
circles of radius `N + 1/2`, the two residues and the bound of the cotangent
give `1 + 1/4 + 1/9 + … = π²/6`, with no other input. -/
theorem basel_by_residues :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity),
    tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ => 5 * π / 6 / ((N : ℝ) + 1 / 2)) atTop
      (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hlim
  have h := basel_partial N
  have hcast : (((∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1) ^ 2)
      - π ^ 2 / 6 : ℝ) : ℂ)
      = (∑ k ∈ Finset.range N, 1 / ((k : ℂ) + 1) ^ 2) - (π : ℂ) ^ 2 / 6 := by
    push_cast
    rfl
  rw [← Complex.norm_real, hcast]
  exact h

/-! ## §3.D. The branch `L` with its cut along the positive axis -/

/-- The plane without the cut: the points off the half-line `x ≥ 0`. -/
def offCut : Set ℂ := {z | z.re < 0 ∨ z.im ≠ 0}

theorem neg_mem_slitPlane {z : ℂ} (hz : z ∈ offCut) : -z ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_pos,
    neg_ne_zero]
  exact hz

/-- **`L` is holomorphic off the cut, and `L' = 1/z`** (§3.D). -/
theorem keyholeLog_hasDerivAt {z : ℂ} (hz : z ∈ offCut) :
    HasDerivAt keyholeLog z⁻¹ z := by
  have h1 : HasDerivAt (fun w : ℂ => Complex.log (-w)) ((-z)⁻¹ * -1) z :=
    (Complex.hasStrictDerivAt_log (neg_mem_slitPlane hz)).hasDerivAt.comp z
      (hasDerivAt_neg z)
  have h3 : HasDerivAt keyholeLog ((-z)⁻¹ * -1) z := h1.add_const (π * I)
  have h4 : (-z)⁻¹ * -1 = z⁻¹ := by rw [inv_neg, neg_mul_neg, mul_one]
  rwa [h4] at h3

/-- A disc around a point off the real axis that stays off the cut. -/
theorem ball_subset_offCut (c : ℂ) : ball c |c.im| ⊆ offCut := by
  intro z hz
  refine Or.inr fun h => ?_
  have h1 : |c.im| ≤ ‖z - c‖ := by
    have h2 := Complex.abs_im_le_norm (z - c)
    rwa [Complex.sub_im, h, zero_sub, abs_neg] at h2
  exact absurd (mem_ball_iff_norm.1 hz) (not_lt.2 h1)

/-- A disc around a point of the left half-plane that stays off the cut. -/
theorem ball_subset_offCut_of_re_neg (c : ℂ) : ball c (-c.re) ⊆ offCut := by
  intro z hz
  refine Or.inl ?_
  have h1 := Complex.abs_re_le_norm (z - c)
  have h2 := mem_ball_iff_norm.1 hz
  rw [Complex.sub_re] at h1
  have h3 := (abs_lt.1 (lt_of_le_of_lt h1 h2)).2
  linarith

/-- **The upper bank** (§3.D): just above the cut `L` tends to `ln x`. -/
theorem keyholeLog_upper {x : ℝ} (hx : 0 < x) :
    Tendsto keyholeLog (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 (Real.log x)) := by
  have hre : (-(x : ℂ)).re < 0 := by simp [hx]
  have him : (-(x : ℂ)).im = 0 := by simp
  have h1 := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    hre him
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝[{z : ℂ | z.im < 0}] (-(x : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (continuous_neg.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  have h2 := (h1.comp hneg).add_const ((π : ℂ) * I)
  have hval : ((Real.log ‖-(x : ℂ)‖ : ℝ) : ℂ) - π * I + π * I
      = (Real.log x : ℂ) := by
    rw [norm_neg, Complex.norm_of_nonneg hx.le]
    ring
  rw [hval] at h2
  exact h2

/-- **The lower bank** (§3.D): just below the cut `L` tends to
`ln x + 2πi`. -/
theorem keyholeLog_lower {x : ℝ} (hx : 0 < x) :
    Tendsto keyholeLog (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝 (Real.log x + 2 * π * I)) := by
  have hre : (-(x : ℂ)).re < 0 := by simp [hx]
  have him : (-(x : ℂ)).im = 0 := by simp
  have h1 := Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
    hre him
  have hneg : Tendsto (fun z : ℂ => -z) (𝓝[{z : ℂ | z.im < 0}] (x : ℂ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] (-(x : ℂ))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (continuous_neg.tendsto _).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z.im < 0 := hz
      show 0 ≤ (-z).im
      rw [Complex.neg_im]
      linarith
  have h2 := (h1.comp hneg).add_const ((π : ℂ) * I)
  have hval : ((Real.log ‖-(x : ℂ)‖ : ℝ) : ℂ) + π * I + π * I
      = (Real.log x : ℂ) + 2 * π * I := by
    rw [norm_neg, Complex.norm_of_nonneg hx.le]
    ring
  rw [hval] at h2
  exact h2

/-! ## §3.E–G. The residues with `L`; the integrals by a second method -/

/-- **A simple pole off the cut** (§3.E–F): the residue of `P L^k / Q` at a
simple zero `c` of `Q` is `P(c) L(c)^k / Q'(c)`, with the value of this same
branch. -/
theorem residue_keyhole {P Q : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hcut : ball c R ⊆ offCut) (hP : DifferentiableOn ℂ P (ball c R))
    (hQ : DifferentiableOn ℂ Q (ball c R)) (h0 : Q c = 0)
    (h1 : deriv Q c ≠ 0) (k : ℕ) :
    residue (fun z => P z * keyholeLog z ^ k / Q z) c
      = P c * keyholeLog c ^ k / deriv Q c := by
  have hL : DifferentiableOn ℂ keyholeLog (ball c R) := fun z hz =>
    (keyholeLog_hasDerivAt (hcut hz)).differentiableAt.differentiableWithinAt
  have hnum : DifferentiableOn ℂ (fun z => P z * keyholeLog z ^ k)
      (ball c R) := hP.fun_mul (hL.fun_pow k)
  exact residue_quotient hR hnum hQ h0 h1

theorem deriv_sq_add_const (b z : ℂ) :
    deriv (fun w : ℂ => w ^ 2 + b) z = 2 * z := by
  have h : HasDerivAt (fun w : ℂ => w ^ 2 + b) (2 * z) z := by
    simpa using ((hasDerivAt_id z).fun_pow 2).add_const b
  exact h.deriv

/-- The residue of `L^k/(z² + a²)` at the upper pole `ia` (§3.E–F). -/
theorem residue_keyhole_upper {a : ℝ} (ha : 0 < a) (k : ℕ) :
    residue (fun z => keyholeLog z ^ k / (z ^ 2 + (a : ℂ) ^ 2)) (a * I)
      = (Real.log a + π / 2 * I) ^ k / (2 * I * a) := by
  have hc : ((a : ℂ) * I).im = a := by simp
  have hsub : ball ((a : ℂ) * I) a ⊆ offCut := by
    have h := ball_subset_offCut ((a : ℂ) * I)
    rwa [hc, abs_of_pos ha] at h
  have hQ : Differentiable ℂ (fun z : ℂ => z ^ 2 + (a : ℂ) ^ 2) := by
    fun_prop
  have h0 : (fun z : ℂ => z ^ 2 + (a : ℂ) ^ 2) (a * I) = 0 := by
    show ((a : ℂ) * I) ^ 2 + (a : ℂ) ^ 2 = 0
    rw [mul_pow, I_sq]
    ring
  have h1 : deriv (fun z : ℂ => z ^ 2 + (a : ℂ) ^ 2) (a * I) ≠ 0 := by
    rw [deriv_sq_add_const]
    simp [ha.ne']
  have h := residue_keyhole (P := fun _ => 1) ha hsub
    (differentiableOn_const _) hQ.differentiableOn h0 h1 k
  simp only [one_mul] at h
  rw [h, keyholeLog_mul_I ha, deriv_sq_add_const]
  ring

/-- The residue of `L^k/(z² + a²)` at the lower pole `-ia` (§3.E–F). -/
theorem residue_keyhole_lower {a : ℝ} (ha : 0 < a) (k : ℕ) :
    residue (fun z => keyholeLog z ^ k / (z ^ 2 + (a : ℂ) ^ 2)) (-(a * I))
      = -((Real.log a + 3 * π / 2 * I) ^ k / (2 * I * a)) := by
  have hc : (-((a : ℂ) * I)).im = -a := by simp
  have hsub : ball (-((a : ℂ) * I)) a ⊆ offCut := by
    have h := ball_subset_offCut (-((a : ℂ) * I))
    rwa [hc, abs_neg, abs_of_pos ha] at h
  have hQ : Differentiable ℂ (fun z : ℂ => z ^ 2 + (a : ℂ) ^ 2) := by
    fun_prop
  have h0 : (fun z : ℂ => z ^ 2 + (a : ℂ) ^ 2) (-(a * I)) = 0 := by
    show (-((a : ℂ) * I)) ^ 2 + (a : ℂ) ^ 2 = 0
    rw [neg_sq, mul_pow, I_sq]
    ring
  have h1 : deriv (fun z : ℂ => z ^ 2 + (a : ℂ) ^ 2) (-(a * I)) ≠ 0 := by
    rw [deriv_sq_add_const]
    simp [ha.ne']
  have h := residue_keyhole (P := fun _ => 1) ha hsub
    (differentiableOn_const _) hQ.differentiableOn h0 h1 k
  simp only [one_mul] at h
  rw [h, keyholeLog_neg_mul_I ha, deriv_sq_add_const]
  ring

/-- **The keyhole on `1/(x² + a²)`** (§3.E): the residues of `f L` at the two
poles add up to `-π/(2a)`. -/
theorem keyhole_sum_one {a : ℝ} (ha : 0 < a) :
    residue (fun z => keyholeLog z / (z ^ 2 + (a : ℂ) ^ 2)) (a * I)
      + residue (fun z => keyholeLog z / (z ^ 2 + (a : ℂ) ^ 2)) (-(a * I))
      = -(π / (2 * a)) := by
  have h1 := residue_keyhole_upper ha 1
  have h2 := residue_keyhole_lower ha 1
  simp only [pow_one] at h1 h2
  rw [h1, h2]
  linear_combination keyhole_residues_one ha.ne' (Real.log a)

/-- The same integral by a second method (§3.E):
`∫₀^∞ dx/(x² + a²) = π/(2a)`. -/
theorem integral_Ioi_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), 1 / (x ^ 2 + a ^ 2) = π / (2 * a) := by
  have h := integral_comp_mul_left_Ioi
    (fun x : ℝ => 1 / (x ^ 2 + a ^ 2)) 0 ha
  have h2 : ∀ x : ℝ, 1 / ((a * x) ^ 2 + a ^ 2)
      = (a ^ 2)⁻¹ * (1 + x ^ 2)⁻¹ := by
    intro x
    field_simp
    ring
  simp only [h2, mul_zero] at h
  rw [integral_const_mul, integral_Ioi_inv_one_add_sq, Real.arctan_zero,
    sub_zero, smul_eq_mul] at h
  have h3 : ∫ x in Ioi (0 : ℝ), 1 / (x ^ 2 + a ^ 2)
      = a * ((a ^ 2)⁻¹ * (π / 2)) := by
    rw [h, mul_inv_cancel_left₀ ha.ne']
  rw [h3]
  field_simp

/-- **The keyhole formula on the first example** (§3.E):
`∫₀^∞ f dx = -Σ Res(f L)` for `f = 1/(x² + a²)`, with the integral computed
by a second method. -/
theorem keyhole_check_one {a : ℝ} (ha : 0 < a) :
    ((∫ x in Ioi (0 : ℝ), 1 / (x ^ 2 + a ^ 2) : ℝ) : ℂ)
      = -(residue (fun z => keyholeLog z / (z ^ 2 + (a : ℂ) ^ 2)) (a * I)
          + residue (fun z => keyholeLog z / (z ^ 2 + (a : ℂ) ^ 2))
              (-(a * I))) := by
  rw [integral_Ioi_sq_add_sq ha, keyhole_sum_one ha]
  push_cast
  ring

/-- **The raised power** (§3.F): the residues of `f L²` at the two poles of
`1/(z² + a²)` add up to `-π ln a/a - iπ²/a`. -/
theorem keyhole_sum_sq {a : ℝ} (ha : 0 < a) :
    residue (fun z => keyholeLog z ^ 2 / (z ^ 2 + (a : ℂ) ^ 2)) (a * I)
      + residue (fun z => keyholeLog z ^ 2 / (z ^ 2 + (a : ℂ) ^ 2))
          (-(a * I))
      = -(π * Real.log a / a) - π ^ 2 / a * I := by
  rw [residue_keyhole_upper ha, residue_keyhole_lower ha]
  linear_combination keyhole_residues_sq ha.ne' (Real.log a)

/-- `∫₀^∞ ln t/(1 + t²) dt = 0`: the substitution `t ↦ 1/t` changes the
sign of the integral (§3.F, the sanity check). -/
theorem integral_log_div_one_add_sq :
    ∫ t in Ioi (0 : ℝ), Real.log t / (1 + t ^ 2) = 0 := by
  have h := integral_comp_rpow_Ioi
    (fun t : ℝ => Real.log t / (1 + t ^ 2)) (p := -1) (by norm_num)
  have h2 : ∀ x ∈ Ioi (0 : ℝ),
      (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
          (Real.log (x ^ (-1 : ℝ)) / (1 + (x ^ (-1 : ℝ)) ^ 2))
        = -(Real.log x / (1 + x ^ 2)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hp : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show ((-1 : ℝ) - 1) = -(2 : ℝ) by norm_num, Real.rpow_neg hx0.le,
        Real.rpow_two]
    rw [Real.rpow_neg_one, Real.log_inv, abs_neg, abs_one, one_mul,
      smul_eq_mul, hp]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_neg] at h
  linarith

/-- `ln t/(1 + t²)` is integrable on the half-line. -/
theorem integrableOn_log_div_one_add_sq :
    IntegrableOn (fun t : ℝ => Real.log t / (1 + t ^ 2)) (Ioi 0) := by
  have hmeas : Measurable (fun t : ℝ => Real.log t / (1 + t ^ 2)) :=
    Real.measurable_log.div (by fun_prop)
  have hden : ∀ t : ℝ, 1 ≤ 1 + t ^ 2 := fun t => by nlinarith [sq_nonneg t]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have hlog : IntegrableOn Real.log (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        intervalIntegral.intervalIntegrable_log'
    refine Integrable.mono' hlog.norm hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun t _ => ?_)
    rw [norm_div, Real.norm_of_nonneg (by linarith [hden t] : 0 ≤ 1 + t ^ 2)]
    exact div_le_self (norm_nonneg _) (hden t)
  · have hpow : IntegrableOn (fun t : ℝ => 2 * t ^ (-(3 / 2) : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul 2
    refine Integrable.mono' hpow hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2
      (Eventually.of_forall fun t ht => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := by linarith
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hlog : Real.log t ≤ 2 * t ^ (1 / 2 : ℝ) := by
      have h := Real.log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    have hsplit : t ^ (-(3 / 2) : ℝ) = t ^ (1 / 2 : ℝ) / t ^ 2 := by
      rw [show (-(3 / 2) : ℝ) = 1 / 2 - 2 by norm_num, Real.rpow_sub ht0,
        Real.rpow_two]
    have hhalf : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0.le _
    rw [norm_div, Real.norm_of_nonneg hlog0,
      Real.norm_of_nonneg (by linarith [hden t] : 0 ≤ 1 + t ^ 2), hsplit,
      ← mul_div_assoc]
    have ht2 : 0 < t ^ 2 := by positivity
    exact div_le_div₀ (by linarith) hlog ht2 (by linarith)

/-- **The integral of §3.F by a second method**:
`∫₀^∞ ln x/(x² + a²) dx = π ln a/(2a)`. -/
theorem integral_Ioi_log_div_sq_add_sq {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi (0 : ℝ), Real.log x / (x ^ 2 + a ^ 2)
      = π * Real.log a / (2 * a) := by
  have h := integral_comp_mul_left_Ioi
    (fun x : ℝ => Real.log x / (x ^ 2 + a ^ 2)) 0 ha
  have h2 : ∀ t ∈ Ioi (0 : ℝ), Real.log (a * t) / ((a * t) ^ 2 + a ^ 2)
      = Real.log a / a ^ 2 * (1 + t ^ 2)⁻¹
        + (a ^ 2)⁻¹ * (Real.log t / (1 + t ^ 2)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    rw [Real.log_mul ha.ne' ht0.ne']
    field_simp
    ring
  have hi1 : IntegrableOn
      (fun t : ℝ => Real.log a / a ^ 2 * (1 + t ^ 2)⁻¹) (Ioi 0) :=
    integrable_inv_one_add_sq.integrableOn.const_mul _
  have hi2 : IntegrableOn
      (fun t : ℝ => (a ^ 2)⁻¹ * (Real.log t / (1 + t ^ 2))) (Ioi 0) :=
    integrableOn_log_div_one_add_sq.const_mul _
  rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi h2,
    integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_Ioi_inv_one_add_sq, integral_log_div_one_add_sq,
    Real.arctan_zero, mul_zero, add_zero, sub_zero, smul_eq_mul] at h
  have h3 : ∫ x in Ioi (0 : ℝ), Real.log x / (x ^ 2 + a ^ 2)
      = a * (Real.log a / a ^ 2 * (π / 2)) := by
    rw [h, mul_inv_cancel_left₀ ha.ne']
  rw [h3]
  field_simp

/-- **The raised power on the same example** (§3.F): with both integrals
computed by a second method,
`-4πi ∫ f ln x dx + 4π² ∫ f dx = 2πi Σ Res(f L²)`. -/
theorem keyhole_check_sq {a : ℝ} (ha : 0 < a) :
    -(4 * π * I)
        * ((∫ x in Ioi (0 : ℝ), Real.log x / (x ^ 2 + a ^ 2) : ℝ) : ℂ)
      + 4 * π ^ 2 * ((∫ x in Ioi (0 : ℝ), 1 / (x ^ 2 + a ^ 2) : ℝ) : ℂ)
      = 2 * π * I
        * (residue (fun z => keyholeLog z ^ 2 / (z ^ 2 + (a : ℂ) ^ 2))
              (a * I)
          + residue (fun z => keyholeLog z ^ 2 / (z ^ 2 + (a : ℂ) ^ 2))
              (-(a * I))) := by
  rw [integral_Ioi_log_div_sq_add_sq ha, integral_Ioi_sq_add_sq ha,
    keyhole_sum_sq ha]
  push_cast
  linear_combination (2 * (π : ℂ) ^ 3 / a) * I_sq

/-- The number of the first example of §3.F, `a = 2`:
`π ln 2/4 ≈ 0.5444`. -/
theorem log_example_number :
    0.5443 < π * Real.log 2 / (2 * 2) ∧
      π * Real.log 2 / (2 * 2) < 0.5445 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

/-- The number of the last example of §3.F: `π³/8 ≈ 3.8758`. -/
theorem pi_cube_number : 3.8757 < π ^ 3 / 8 ∧ π ^ 3 / 8 < 3.8759 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 : (3.141592 : ℝ) ^ 3 < π ^ 3 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h4 : π ^ 3 < (3.141593 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ h2 Real.pi_pos.le (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    norm_num at h3 ⊢
    linarith
  · rw [div_lt_iff₀ (by norm_num)]
    norm_num at h4 ⊢
    linarith

/-- **A power in place of the logarithm, `α = 1/2`** (§3.G):
`∫₀^∞ dx/(√x (1 + x)) = π`, by the substitution `x = t²`. -/
theorem integral_Ioi_inv_sqrt_mul :
    ∫ x in Ioi (0 : ℝ), 1 / (√x * (1 + x)) = π := by
  have h := integral_comp_rpow_Ioi
    (fun y : ℝ => 1 / (√y * (1 + y))) (p := 2) (by norm_num)
  have h2 : ∀ x ∈ Ioi (0 : ℝ),
      (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) •
          (1 / (√(x ^ (2 : ℝ)) * (1 + x ^ (2 : ℝ))))
        = 2 * (1 + x ^ 2)⁻¹ := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hp : x ^ ((2 : ℝ) - 1) = x := by
      rw [show ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
    rw [Real.rpow_two, Real.sqrt_sq hx0.le, abs_of_pos two_pos, smul_eq_mul,
      hp]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul,
    integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero] at h
  linarith

/-! ### The keyhole on `1/(1 + x³)` -/

theorem sqrt_three_sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The third pole `e^{5iπ/3} = 1/2 - i√3/2` is a cube root of `-1` too. -/
theorem cube_root_neg_one_conj : ((1 : ℂ) / 2 - √3 / 2 * I) ^ 3 = -1 := by
  have h3 := sqrt_three_sq
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hs3 : ((√3 : ℝ) : ℂ) ^ 3 = 3 * (√3 : ℝ) := by
    linear_combination ((√3 : ℝ) : ℂ) * h3
  linear_combination (3 * ((√3 : ℝ) : ℂ) ^ 2 / 8) * I_sq
    - (((√3 : ℝ) : ℂ) ^ 3 / 8) * hI3 - (3 / 8 : ℂ) * h3 + (I / 8) * hs3

theorem exp_two_pi_div_three :
    exp (((2 * π / 3 : ℝ) : ℂ) * I) = -(1 / 2) + √3 / 2 * I := by
  have hc : Real.cos (2 * π / 3) = -(1 / 2) := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (2 * π / 3) = √3 / 2 := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  push_cast
  ring

theorem exp_neg_two_pi_div_three :
    exp (((-(2 * π / 3) : ℝ) : ℂ) * I) = -(1 / 2) - √3 / 2 * I := by
  have hc : Real.cos (-(2 * π / 3)) = -(1 / 2) := by
    rw [Real.cos_neg, show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (-(2 * π / 3)) = -(√3 / 2) := by
    rw [Real.sin_neg, show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
  push_cast
  ring

/-- `L(e^{iπ/3}) = iπ/3` (§3.E). -/
theorem keyholeLog_cube_root :
    keyholeLog (1 / 2 + √3 / 2 * I) = π / 3 * I := by
  have hπ := Real.pi_pos
  have h : -((1 : ℂ) / 2 + √3 / 2 * I)
      = exp (((-(2 * π / 3) : ℝ) : ℂ) * I) := by
    rw [exp_neg_two_pi_div_three]
    ring
  rw [keyholeLog, h, Complex.log_exp (by simp; linarith) (by simp; linarith)]
  push_cast
  ring

/-- `L(e^{5iπ/3}) = 5iπ/3` (§3.E). -/
theorem keyholeLog_cube_root_conj :
    keyholeLog (1 / 2 - √3 / 2 * I) = 5 * π / 3 * I := by
  have hπ := Real.pi_pos
  have h : -((1 : ℂ) / 2 - √3 / 2 * I)
      = exp (((2 * π / 3 : ℝ) : ℂ) * I) := by
    rw [exp_two_pi_div_three]
    ring
  rw [keyholeLog, h, Complex.log_exp (by simp; linarith) (by simp; linarith)]
  push_cast
  ring

theorem deriv_one_add_cube (z : ℂ) :
    deriv (fun w : ℂ => 1 + w ^ 3) z = 3 * z ^ 2 := by
  have h : HasDerivAt (fun w : ℂ => 1 + w ^ 3) (3 * z ^ 2) z := by
    simpa using ((hasDerivAt_id z).fun_pow 3).const_add 1
  exact h.deriv

/-- The residue of `L/(1 + z³)` at a pole `c` off the cut is
`L(c)/(3c²) = -c L(c)/3` (§3.E). -/
theorem residue_keyhole_cubic {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hcut : ball c R ⊆ offCut) (hc : c ^ 3 = -1) :
    residue (fun z => keyholeLog z / (1 + z ^ 3)) c
      = -(1 / 3) * (c * keyholeLog c) := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  have hQ : Differentiable ℂ (fun z : ℂ => 1 + z ^ 3) := by fun_prop
  have h0 : (fun z : ℂ => 1 + z ^ 3) c = 0 := by
    show 1 + c ^ 3 = 0
    rw [hc]
    ring
  have h1 : deriv (fun z : ℂ => 1 + z ^ 3) c ≠ 0 := by
    rw [deriv_one_add_cube]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hc0)
  have h := residue_keyhole (P := fun _ => 1) hR hcut
    (differentiableOn_const _) hQ.differentiableOn h0 h1 1
  simp only [one_mul, pow_one] at h
  rw [h, deriv_one_add_cube]
  field_simp
  linear_combination (keyholeLog c) * hc

/-- **The keyhole on `1/(1 + x³)`** (§3.E): the residues of `f L` at the
three poles add up to `-2π√3/9`. -/
theorem keyhole_sum_cubic :
    residue (fun z => keyholeLog z / (1 + z ^ 3)) (1 / 2 + √3 / 2 * I)
      + residue (fun z => keyholeLog z / (1 + z ^ 3)) (-1)
      + residue (fun z => keyholeLog z / (1 + z ^ 3)) (1 / 2 - √3 / 2 * I)
      = -(2 * π * √3 / 9) := by
  have hs3 : (0 : ℝ) < √3 / 2 := by positivity
  have hs1 : ball ((1 : ℂ) / 2 + √3 / 2 * I) (√3 / 2) ⊆ offCut := by
    have h := ball_subset_offCut ((1 : ℂ) / 2 + √3 / 2 * I)
    have him : ((1 : ℂ) / 2 + √3 / 2 * I).im = √3 / 2 := by simp
    rwa [him, abs_of_pos hs3] at h
  have hs2 : ball (-1 : ℂ) 1 ⊆ offCut := by
    have h := ball_subset_offCut_of_re_neg (-1 : ℂ)
    simpa using h
  have hs3' : ball ((1 : ℂ) / 2 - √3 / 2 * I) (√3 / 2) ⊆ offCut := by
    have h := ball_subset_offCut ((1 : ℂ) / 2 - √3 / 2 * I)
    have him : ((1 : ℂ) / 2 - √3 / 2 * I).im = -(√3 / 2) := by simp
    rwa [him, abs_neg, abs_of_pos hs3] at h
  rw [residue_keyhole_cubic hs3 hs1 cube_root_neg_one,
    residue_keyhole_cubic one_pos hs2 (by norm_num),
    residue_keyhole_cubic hs3 hs3' cube_root_neg_one_conj,
    keyholeLog_cube_root, keyholeLog_neg_one, keyholeLog_cube_root_conj]
  linear_combination keyhole_residues_cubic

/-- **The same integral by a second method** (§3.E): a primitive of
`1/(1 + x³)` gives `∫₀^∞ dx/(1 + x³) = 2π/(3√3)`. -/
theorem integral_Ioi_one_add_cube :
    ∫ x in Ioi (0 : ℝ), 1 / (1 + x ^ 3) = 2 * π / (3 * √3) := by
  have hs : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  have hq : ∀ x : ℝ, 0 < x ^ 2 - x + 1 := fun x => by
    nlinarith [sq_nonneg (2 * x - 1)]
  set F : ℝ → ℝ := fun x =>
    1 / 6 * (2 * Real.log (x + 1) - Real.log (x ^ 2 - x + 1))
      + 1 / √3 * Real.arctan ((2 * x - 1) / √3) with hF
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (1 / (1 + x ^ 3)) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : x + 1 ≠ 0 := by linarith
    have h2 : x ^ 2 - x + 1 ≠ 0 := (hq x).ne'
    have h3 : 1 + x ^ 3 ≠ 0 := by positivity
    have d1 : HasDerivAt (fun x : ℝ => Real.log (x + 1)) (1 / (x + 1)) x :=
      ((hasDerivAt_id x).add_const 1).log h1
    have d2 : HasDerivAt (fun x : ℝ => x ^ 2 - x + 1) (2 * x - 1) x := by
      have h :=
        (((hasDerivAt_id x).fun_pow 2).sub (hasDerivAt_id x)).add_const
          (1 : ℝ)
      simpa using h
    have d3 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 - x + 1))
        ((2 * x - 1) / (x ^ 2 - x + 1)) x := d2.log h2
    have d4 : HasDerivAt (fun x : ℝ => (2 * x - 1) / √3) (2 / √3) x := by
      have h := (((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const 1).div_const
        (√3)
      simpa using h
    have d5 : HasDerivAt (fun x : ℝ => Real.arctan ((2 * x - 1) / √3))
        (√3 / (2 * (x ^ 2 - x + 1))) x := by
      refine d4.arctan.congr_deriv ?_
      have e1 : 1 + (2 * x - 1) ^ 2 / 3 = 4 * (x ^ 2 - x + 1) / 3 := by ring
      have key : ∀ q : ℝ, 0 < q →
          1 / (4 * q / 3) * (2 / √3) = √3 / (2 * q) := by
        intro q hq0
        rw [one_div, inv_div, div_mul_div_comm,
          div_eq_div_iff (mul_pos (mul_pos four_pos hq0) hs0).ne'
            (mul_pos two_pos hq0).ne']
        linear_combination (-4 * q) * hs
      rw [div_pow, hs, e1, key _ (hq x)]
    have d6 := (((d1.const_mul (2 : ℝ)).sub d3).const_mul (1 / 6 : ℝ)).add
      (d5.const_mul (1 / √3))
    refine d6.congr_deriv ?_
    have key : ∀ q : ℝ, q ≠ 0 → q = x ^ 2 - x + 1 →
        1 / 6 * (2 * (1 / (x + 1)) - (2 * x - 1) / q)
          + 1 / √3 * (√3 / (2 * q)) = 1 / ((x + 1) * q) := by
      intro q hq0 hqd
      have hs0' : √3 ≠ 0 := hs0.ne'
      field_simp
      rw [hqd]
      ring
    rw [key _ h2 rfl]
    congr 1
    ring
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 1 / (1 + x ^ 3) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    positivity
  have hlim : Tendsto F atTop (𝓝 (1 / 6 * 0 + 1 / √3 * (π / 2))) := by
    have hu : Tendsto (fun x : ℝ =>
        (1 + x⁻¹) ^ 2 / (1 - x⁻¹ + x⁻¹ ^ 2)) atTop
        (𝓝 ((1 + 0) ^ 2 / (1 - 0 + 0 ^ 2))) := by
      have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
      exact ((tendsto_const_nhds.add hi).pow 2).div
        ((tendsto_const_nhds.sub hi).add (hi.pow 2)) (by norm_num)
    have hlog : Tendsto (fun x : ℝ =>
        2 * Real.log (x + 1) - Real.log (x ^ 2 - x + 1)) atTop (𝓝 0) := by
      have h1 : (1 + 0 : ℝ) ^ 2 / (1 - 0 + 0 ^ 2) = 1 := by norm_num
      rw [h1] at hu
      have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp hu
      rw [Real.log_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hx1 : x + 1 ≠ 0 := by linarith
      have hx' : x ≠ 0 := hx.ne'
      have e : 2 * Real.log (x + 1) = Real.log ((x + 1) ^ 2) := by
        rw [Real.log_pow]
        norm_num
      have e1 : (1 + x⁻¹) ^ 2 = (x + 1) ^ 2 / x ^ 2 := by
        field_simp
      have e2 : 1 - x⁻¹ + x⁻¹ ^ 2 = (x ^ 2 - x + 1) / x ^ 2 := by
        field_simp
      rw [Function.comp_apply, e, ← Real.log_div (pow_ne_zero 2 hx1)
        (hq x).ne', e1, e2, div_div_div_cancel_right₀ (pow_ne_zero 2 hx')]
    have harg : Tendsto (fun x : ℝ => (2 * x - 1) / √3) atTop atTop := by
      refine Tendsto.atTop_div_const hs0 ?_
      have h := tendsto_atTop_add_const_right atTop (-1 : ℝ)
        (tendsto_id.const_mul_atTop (two_pos : (0 : ℝ) < 2))
      simpa [sub_eq_add_neg] using h
    have hatan : Tendsto (fun x : ℝ => Real.arctan ((2 * x - 1) / √3)) atTop
        (𝓝 (π / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
    exact (hlog.const_mul (1 / 6)).add (hatan.const_mul (1 / √3))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  have hF0 : F 0 = -(1 / √3 * (π / 6)) := by
    have h1 : ((2 : ℝ) * 0 - 1) / √3 = -(√3)⁻¹ := by
      rw [mul_zero, zero_sub, neg_div, one_div]
    simp only [hF]
    rw [h1, Real.arctan_neg, Real.arctan_inv_sqrt_three]
    norm_num
  rw [hF0]
  field_simp
  ring

/-- **The keyhole formula on the second example** (§3.E):
`∫₀^∞ f dx = -Σ Res(f L)` for `f = 1/(1 + x³)`, with the integral computed
by a second method. -/
theorem keyhole_check_cubic :
    ((∫ x in Ioi (0 : ℝ), 1 / (1 + x ^ 3) : ℝ) : ℂ)
      = -(residue (fun z => keyholeLog z / (1 + z ^ 3)) (1 / 2 + √3 / 2 * I)
          + residue (fun z => keyholeLog z / (1 + z ^ 3)) (-1)
          + residue (fun z => keyholeLog z / (1 + z ^ 3))
              (1 / 2 - √3 / 2 * I)) := by
  rw [integral_Ioi_one_add_cube, keyhole_sum_cubic]
  have hs0 : ((√3 : ℝ) : ℂ) ≠ 0 := by
    have h : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
    exact_mod_cast h.ne'
  push_cast
  rw [neg_neg, div_eq_div_iff (mul_ne_zero (by norm_num) hs0) (by norm_num)]
  linear_combination (-6 * (π : ℂ)) * sqrt_three_sq

/-- `1.73205 < √3 < 1.73206`. -/
theorem sqrt_three_bounds : (1.73205 : ℝ) < √3 ∧ √3 < (1.73206 : ℝ) := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

/-- The number of the second example of §3.E: `2π/(3√3) ≈ 1.2092`. -/
theorem one_add_cube_number :
    1.2091 < 2 * π / (3 * √3) ∧ 2 * π / (3 * √3) < 1.2093 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  obtain ⟨h3, h4⟩ := sqrt_three_bounds
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-! ### A power in place of the logarithm -/

/-- **Euler's integral for the reflection formula** (§3.G), by a second
method: for `0 < α < 1`,
`∫₀^∞ x^{α-1}/(1 + x) dx = π/sin (πα)`. The substitution `x = t/(1 - t)`
turns it into Euler's Beta integral, and Mathlib's reflection formula of
the gamma function gives its value. -/
theorem integral_Ioi_rpow_div_one_add {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∫ x in Ioi (0 : ℝ), x ^ (α - 1) / (1 + x) = π / Real.sin (π * α) := by
  -- Euler's Beta integral, in real numbers
  have hbeta : ((∫ x in (0 : ℝ)..1, x ^ (α - 1) * (1 - x) ^ (-α) : ℝ) : ℂ)
      = π / Complex.sin (π * α) := by
    have hg := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (α : ℂ))
      (t := 1 - (α : ℂ)) (by simpa using h0) (by simpa using h1)
    rw [Complex.Gamma_mul_Gamma_one_sub, add_sub_cancel, Complex.Gamma_one,
      one_mul] at hg
    rw [hg, Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have hx1 : (0 : ℝ) ≤ 1 - x := by linarith [hx.2]
    show ((x ^ (α - 1) * (1 - x) ^ (-α) : ℝ) : ℂ)
      = (x : ℂ) ^ ((α : ℂ) - 1) * (1 - (x : ℂ)) ^ (1 - (α : ℂ) - 1)
    rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1, Complex.ofReal_cpow hx1]
    push_cast
    congr 2
    ring
  -- the substitution `x = t/(1 + t)`
  have himage : (fun t : ℝ => t / (1 + t)) '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht0 : (0 : ℝ) < t := ht
      exact ⟨by positivity, (div_lt_one (by linarith)).2 (by linarith)⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨x / (1 - x), div_pos hx0 (sub_pos.2 hx1), ?_⟩
      have h2 : (1 - x) ≠ 0 := (sub_pos.2 hx1).ne'
      show x / (1 - x) / (1 + x / (1 - x)) = x
      field_simp
      ring
  have hinj : InjOn (fun t : ℝ => t / (1 + t)) (Ioi 0) := by
    intro a ha b hb hab
    have ha0 : (0 : ℝ) < a := ha
    have hb0 : (0 : ℝ) < b := hb
    have h2 : a / (1 + a) = b / (1 + b) := hab
    rw [div_eq_div_iff (by linarith) (by linarith)] at h2
    nlinarith
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ => t / (1 + t)) (1 / (1 + t) ^ 2)
        (Ioi 0) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h2 : (1 + t) ≠ 0 := by linarith
    have h3 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have h4 := (hasDerivAt_id t).fun_div h3 h2
    refine (h4.congr_deriv ?_).hasDerivWithinAt
    simp only [id]
    field_simp
    ring
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv hinj (fun x : ℝ => x ^ (α - 1) * (1 - x) ^ (-α))
  rw [himage] at hsub
  have hint : ∀ t ∈ Ioi (0 : ℝ),
      |1 / (1 + t) ^ 2| • ((t / (1 + t)) ^ (α - 1)
          * (1 - t / (1 + t)) ^ (-α))
        = t ^ (α - 1) / (1 + t) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := ht
    have h2 : (0 : ℝ) < 1 + t := by linarith
    have e1 : 1 - t / (1 + t) = (1 + t)⁻¹ := by
      field_simp
      ring
    have e2 : ((1 + t)⁻¹) ^ (-α) = (1 + t) ^ α := by
      rw [Real.inv_rpow h2.le, Real.rpow_neg h2.le, inv_inv]
    have e3 : (1 + t) ^ α = (1 + t) ^ (α - 1) * (1 + t) := by
      rw [← Real.rpow_add_one h2.ne']
      congr 1
      ring
    have hp : (0 : ℝ) < (1 + t) ^ (α - 1) := Real.rpow_pos_of_pos h2 _
    rw [abs_of_pos (by positivity), smul_eq_mul, e1, e2,
      Real.div_rpow ht0.le h2.le, e3]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hint] at hsub
  rw [← hsub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hfin : ((π / Real.sin (π * α) : ℝ) : ℂ) = π / Complex.sin (π * α) := by
    push_cast
    rfl
  exact_mod_cast hbeta.trans hfin.symm

/-- The case `α = 1/2` of the formula agrees with the substitution
`x = t²` (§3.G). -/
theorem reflection_half : π / Real.sin (π * (1 / 2)) = π := by
  rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two, div_one]

/-- The case `α = 1/3` (§3.G): `π/sin (π/3) = 2π/√3 ≈ 3.6276`. -/
theorem reflection_third :
    π / Real.sin (π * (1 / 3)) = 2 * π / √3 ∧
      3.6275 < 2 * π / √3 ∧ 2 * π / √3 < 3.6277 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  obtain ⟨h3, h4⟩ := sqrt_three_bounds
  refine ⟨?_, ?_, ?_⟩
  · rw [show π * (1 / 3) = π / 3 by ring, Real.sin_pi_div_three]
    field_simp
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-! ## §4. Residues count windings -/

/-- **A circle winds once** around every point inside it (§4.A). -/
theorem winding_circle {c s : ℂ} {R : ℝ} (hs : s ∈ ball c R) :
    winding (circleMap c R) 0 (2 * π) s = 1 := by
  rw [winding, ← IntroCauchy.circle_is_path,
    circleIntegral.integral_sub_inv_of_mem_ball hs,
    inv_mul_cancel₀ two_pi_I_ne_zero]

/-- A circle does not wind around a point outside it (§4.A). -/
theorem winding_circle_outside {c s : ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hs : s ∉ closedBall c R) : winding (circleMap c R) 0 (2 * π) s = 0 := by
  have hne : ∀ z ∈ closedBall c R, z - s ≠ 0 := fun z hz h =>
    hs (by rwa [← sub_eq_zero.1 h])
  have hd : DifferentiableOn ℂ (fun z : ℂ => (z - s)⁻¹) (closedBall c R) := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun z : ℂ => z - s) z := by fun_prop
    exact (h1.fun_inv (hne z hz)).differentiableWithinAt
  rw [winding, ← IntroCauchy.circle_is_path,
    IntroCauchy.cauchy_disc hR hd.continuousOn
      (hd.mono ball_subset_closedBall), mul_zero]

/-- **The winding number is a whole number** (§4.A): for a closed path that
avoids the point, with a velocity that is continuous except at countably
many corners. -/
theorem winding_integer {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) {N : Set ℝ}
    (hN : N.Countable) (hγ : ContinuousOn γ (Icc a b))
    (hd : ∀ t ∈ Ioo a b \ N,
      DifferentiableAt ℝ γ t ∧ ContinuousAt (deriv γ) t)
    (hi : IntervalIntegrable (deriv γ) volume a b) (hcl : γ a = γ b)
    {s : ℂ} (hs : ∀ t ∈ Icc a b, γ t ≠ s) :
    ∃ n : ℤ, winding γ a b s = n := by
  set φ : ℝ → ℂ := fun t => (γ t - s)⁻¹ * deriv γ t with hφ
  have hcont : ContinuousOn (fun t => (γ t - s)⁻¹) [[a, b]] := by
    rw [uIcc_of_le hab]
    exact (hγ.sub continuousOn_const).inv₀ fun t ht =>
      sub_ne_zero.2 (hs t ht)
  have hφi : IntervalIntegrable φ volume a b := hi.continuousOn_mul hcont
  set F : ℝ → ℂ := fun t => ∫ u in a..t, φ u with hF
  set h : ℝ → ℂ := fun t => exp (-F t) * (γ t - s) with hh
  have hFc : ContinuousOn F (Icc a b) := by
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).1 hφi
    rw [← uIcc_of_le hab] at h1 ⊢
    exact intervalIntegral.continuousOn_primitive_interval h1
  have hFd : ∀ t ∈ Ioo a b \ N, HasDerivAt F (φ t) t := by
    intro t ht
    have hsub : Ioo a b ∈ 𝓝 t := Ioo_mem_nhds ht.1.1 ht.1.2
    have hmeas : StronglyMeasurableAtFilter φ (𝓝 t) := by
      refine ⟨Ioo a b, hsub, ?_⟩
      have h1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hφi
      exact h1.aestronglyMeasurable.mono_set Ioo_subset_Ioc_self
    have hct : ContinuousAt φ t := by
      have h1 : ContinuousAt (fun t => (γ t - s)⁻¹) t :=
        hcont.continuousAt (by
          rw [uIcc_of_le hab]
          exact Icc_mem_nhds ht.1.1 ht.1.2)
      exact h1.mul (hd t ht).2
    have hint : IntervalIntegrable φ volume a t := hφi.mono_set (by
      rw [uIcc_of_le hab, uIcc_of_le ht.1.1.le]
      exact Icc_subset_Icc le_rfl ht.1.2.le)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hct
  have hhd : ∀ t ∈ Ioo a b \ N, HasDerivAt h ((fun _ => (0 : ℂ)) t) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => exp (-F t)) (exp (-F t) * -(φ t)) t :=
      (hFd t ht).neg.cexp
    have h2 : HasDerivAt (fun t => γ t - s) (deriv γ t) t :=
      (hd t ht).1.hasDerivAt.sub_const s
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    have hne : γ t - s ≠ 0 :=
      sub_ne_zero.2 (hs t (Ioo_subset_Icc_self ht.1))
    simp only [hφ]
    field_simp
    ring
  have hhc : ContinuousOn h (Icc a b) :=
    hFc.neg.cexp.mul (hγ.sub continuousOn_const)
  have hconst := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
    h (fun _ => (0 : ℂ)) hab hN hhc hhd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hconst
  have hb : h b = h a := sub_eq_zero.1 hconst.symm
  have hFa : F a = 0 := intervalIntegral.integral_same
  have hexp : exp (F b) = 1 := by
    have h1 : exp (-F b) * (γ b - s) = γ a - s := by
      have h2 := hb
      simp only [hh, hFa, neg_zero, exp_zero, one_mul] at h2
      exact h2
    rw [hcl] at h1
    have hne : γ b - s ≠ 0 := sub_ne_zero.2 (hs b (right_mem_Icc.2 hab))
    have h2 : exp (-F b) = 1 :=
      mul_right_cancel₀ hne (h1.trans (one_mul _).symm)
    rw [Complex.exp_neg, inv_eq_one] at h2
    exact h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp
  refine ⟨n, ?_⟩
  have hFb : IntroCauchy.pathIntegral (fun z => (z - s)⁻¹) γ a b = F b := rfl
  rw [winding, hFb, hn, ← mul_assoc, mul_comm, ← mul_assoc,
    mul_inv_cancel₀ two_pi_I_ne_zero, one_mul]

/-- **The logarithmic derivative at a zero or a pole** (§4.B). If near `c`
the function is `(z - c) ^ k` times a holomorphic function without zeros,
then `f'/f` has the residue `k` at `c`: the order of a zero, or minus the
order of a pole. -/
theorem residue_logDeriv {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R) (k : ℤ)
    (hg : DifferentiableOn ℂ g (ball c R)) (hg0 : ∀ z ∈ ball c R, g z ≠ 0)
    (hf : ∀ z ∈ ball c R \ {c}, f z = (z - c) ^ k * g z) :
    residue (fun z => deriv f z / f z) c = k := by
  have hopen : IsOpen (ball c R \ {c}) := isOpen_ball.sdiff isClosed_singleton
  have hform : ∀ z ∈ ball c R \ {c},
      deriv f z / f z = (k : ℂ) / (z - c) + deriv g z / g z := by
    intro z hz
    have hzc : z - c ≠ 0 := sub_ne_zero.2 hz.2
    have hgz := hg0 z hz.1
    have hgd : HasDerivAt g (deriv g z) z :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hz.1)).hasDerivAt
    have hpow : HasDerivAt (fun w : ℂ => (w - c) ^ k)
        (k * (z - c) ^ (k - 1)) z :=
      HasDerivAt.comp_sub_const z c (hasDerivAt_zpow k (z - c) (Or.inl hzc))
    have hprod := hpow.fun_mul hgd
    have heq : f =ᶠ[𝓝 z] fun w => (w - c) ^ k * g w :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hz) hf
    rw [heq.deriv_eq, hprod.deriv, hf z hz, zpow_sub_one₀ hzc]
    field_simp
  have hev : (fun z => deriv f z / f z) =ᶠ[𝓝[≠] c]
      fun z => (k : ℂ) / (z - c) + deriv g z / g z := by
    have hmem : ball c R \ {c} ∈ 𝓝[≠] c :=
      sdiff_mem_nhdsWithin_compl (ball_mem_nhds c hR) {c}
    filter_upwards [hmem] with z hz using hform z hz
  have h1 : DifferentiableOn ℂ (fun z : ℂ => (k : ℂ) / (z - c))
      (ball c R \ {c}) := by
    intro z hz
    have hd : DifferentiableAt ℂ (fun z : ℂ => z - c) z := by fun_prop
    exact ((differentiableAt_const (k : ℂ)).fun_div hd
      (sub_ne_zero.2 hz.2)).differentiableWithinAt
  have h2 : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c R) :=
    (hg.deriv isOpen_ball).fun_div hg hg0
  have h3 : residue (fun z : ℂ => (k : ℂ) / (z - c)) c = k :=
    residue_simple (g := fun _ => (k : ℂ)) hR (differentiableOn_const _)
  rw [residue_congr hev,
    residue_add (f := fun z : ℂ => (k : ℂ) / (z - c))
      (g := fun z => deriv g z / g z) hR h1 (h2.mono sdiff_subset),
    h3, residue_holomorphic hR h2, add_zero]

/-- A finite product of whole powers of `z - s` is holomorphic away from the
points `s`. -/
theorem powers_differentiableAt (k : ℂ → ℤ) (T : Finset ℂ) {z : ℂ}
    (hz : z ∉ (↑T : Set ℂ)) :
    DifferentiableAt ℂ (fun w => ∏ s ∈ T, (w - s) ^ k s) z := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hza : z ≠ a := fun h => hz (by simp [h])
    have hzT : z ∉ (↑T : Set ℂ) := fun h =>
      hz (by simp [Finset.mem_coe.1 h])
    simp only [Finset.prod_insert ha]
    have h1 : DifferentiableAt ℂ (fun w : ℂ => w - a) z := by fun_prop
    exact (h1.zpow (Or.inl (sub_ne_zero.2 hza))).fun_mul (ih hzT)

theorem powers_ne_zero (k : ℂ → ℤ) (T : Finset ℂ) {z : ℂ}
    (hz : z ∉ (↑T : Set ℂ)) : ∏ s ∈ T, (z - s) ^ k s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun s hs =>
    zpow_ne_zero _ (sub_ne_zero.2 ?_)
  rintro rfl
  exact hz (Finset.mem_coe.2 hs)

/-- **The argument principle** (§4.B). Near a closed disc let `f` be the
product of the powers `(z - s) ^ k s`, over finitely many points `s` of the
open disc, and of a holomorphic function without zeros: a zero of order
`k s` where `k s` is positive, a pole of order `-k s` where it is negative.
Then the integral of `f'/f` over the rim is `2πi` times the sum of the
exponents: the number of zeros minus the number of poles. -/
theorem argument_principle {U : Set ℂ} (hU : IsOpen U) {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hUR : closedBall c R ⊆ U) (S : Finset ℂ)
    (hS : (↑S : Set ℂ) ⊆ ball c R) (k : ℂ → ℤ) {f g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hg0 : ∀ z ∈ U, g z ≠ 0)
    (hf : ∀ z ∈ U \ ↑S, f z = (∏ s ∈ S, (z - s) ^ k s) * g z) :
    ∮ z in C(c, R), deriv f z / f z = 2 * π * I * ∑ s ∈ S, (k s : ℂ) := by
  classical
  have hopen : IsOpen (U \ (↑S : Set ℂ)) :=
    hU.sdiff S.finite_toSet.isClosed
  have hfd : DifferentiableOn ℂ f (U \ ↑S) := by
    have h : DifferentiableOn ℂ
        (fun z => (∏ s ∈ S, (z - s) ^ k s) * g z) (U \ ↑S) := fun z hz =>
      ((powers_differentiableAt k S hz.2).fun_mul
        (hg.differentiableAt (hU.mem_nhds hz.1))).differentiableWithinAt
    exact h.congr hf
  have hf0 : ∀ z ∈ U \ (↑S : Set ℂ), f z ≠ 0 := by
    intro z hz
    rw [hf z hz]
    exact mul_ne_zero (powers_ne_zero k S hz.2) (hg0 z hz.1)
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) (U \ ↑S) :=
    (hfd.deriv hopen).fun_div hfd hf0
  rw [residue_theorem hR S _ hS
    (hq.continuousOn.mono fun z hz => ⟨hUR hz.1, hz.2⟩)
    (hq.mono fun z hz => ⟨hUR (ball_subset_closedBall hz.1), hz.2⟩)]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsU : s ∈ U :=
    hUR (ball_subset_closedBall (hS (Finset.mem_coe.2 hs)))
  obtain ⟨ε, hε, hsub⟩ := exists_ball_sdiff hU S hsU
  have hballU : ball s ε ⊆ U := by
    intro z hz
    by_cases hzs : z = s
    · rw [hzs]
      exact hsU
    · exact (hsub ⟨hz, hzs⟩).1
  have hballS : ∀ z ∈ ball s ε, z ∉ (↑(S.erase s) : Set ℂ) := by
    intro z hz hzS
    have h1 := Finset.mem_erase.1 (Finset.mem_coe.1 hzS)
    exact (hsub ⟨hz, h1.1⟩).2 (Finset.mem_coe.2 h1.2)
  refine residue_logDeriv
    (g := fun z => (∏ t ∈ S.erase s, (z - t) ^ k t) * g z) hε (k s)
    ?_ ?_ ?_
  · exact fun z hz =>
      ((powers_differentiableAt k (S.erase s) (hballS z hz)).fun_mul
        (hg.differentiableAt
          (hU.mem_nhds (hballU hz)))).differentiableWithinAt
  · exact fun z hz =>
      mul_ne_zero (powers_ne_zero k (S.erase s) (hballS z hz))
        (hg0 z (hballU hz))
  · intro z hz
    rw [hf z (hsub hz),
      ← Finset.mul_prod_erase S (fun t => (z - t) ^ k t) hs, mul_assoc]

/-- **Zeros minus poles** (§4.B), in the words of Mathlib: for the quotient
of two functions holomorphic near a closed disc and without zeros on the
rim, the integral of the logarithmic derivative counts the zeros of the
numerator minus the zeros of the denominator, each with its order. -/
theorem zeros_minus_poles {p q : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hp : AnalyticOnNhd ℂ p (closedBall c R))
    (hq : AnalyticOnNhd ℂ q (closedBall c R))
    (hp0 : ∀ z ∈ sphere c R, p z ≠ 0) (hq0 : ∀ z ∈ sphere c R, q z ≠ 0) :
    ∮ z in C(c, R), deriv (fun w => p w / q w) z / (p z / q z)
      = 2 * π * I * ((IntroConformal.zeros p c R : ℂ)
          - IntroConformal.zeros q c R) := by
  have hcongr : EqOn (fun z => deriv (fun w => p w / q w) z / (p z / q z))
      (fun z => deriv p z / p z - deriv q z / q z) (sphere c R) := by
    intro z hz
    have hzc : z ∈ closedBall c R := sphere_subset_closedBall hz
    have hpd := (hp z hzc).differentiableAt
    have hqd := (hq z hzc).differentiableAt
    have hpz := hp0 z hz
    have hqz := hq0 z hz
    have hder : deriv (fun w => p w / q w) z
        = (deriv p z * q z - p z * deriv q z) / q z ^ 2 :=
      (hpd.hasDerivAt.fun_div hqd.hasDerivAt hqz).deriv
    show deriv (fun w => p w / q w) z / (p z / q z)
      = deriv p z / p z - deriv q z / q z
    rw [hder]
    field_simp
  have hc : ∀ k : ℂ → ℂ, AnalyticOnNhd ℂ k (closedBall c R) →
      (∀ z ∈ sphere c R, k z ≠ 0) →
      ContinuousOn (fun z => deriv k z / k z) (sphere c R) := by
    intro k hk k0 z hz
    have h2 := hk z (sphere_subset_closedBall hz)
    exact (h2.deriv.div h2 (k0 z hz)).continuousAt.continuousWithinAt
  rw [circleIntegral.integral_congr hR.le hcongr,
    circleIntegral.integral_sub ((hc p hp hp0).circleIntegrable hR.le)
      ((hc q hq hq0).circleIntegrable hR.le),
    IntroConformal.zeros_integral hR hp hp0,
    IntroConformal.zeros_integral hR hq hq0]
  ring

/-- **The image of the circle** (§4.B): the integral of `f'/f` over a
circle, divided by `2πi`, is the winding number around the origin of the
image of the circle under `f`. -/
theorem image_winding {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : ∀ θ : ℝ, DifferentiableAt ℂ f (circleMap c R θ)) :
    winding (fun θ => f (circleMap c R θ)) 0 (2 * π) 0
      = (2 * π * I)⁻¹ * ∮ z in C(c, R), deriv f z / f z := by
  rw [winding]
  congr 1
  unfold IntroCauchy.pathIntegral circleIntegral
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hderiv : deriv (fun θ : ℝ => f (circleMap c R θ)) θ
      = circleMap 0 R θ * I * deriv f (circleMap c R θ) :=
    ((hf θ).hasDerivAt.scomp θ (hasDerivAt_circleMap c R θ)).deriv
  simp only [sub_zero, hderiv, deriv_circleMap, smul_eq_mul]
  ring

/-- **The turning of the tangent** (§4.C): for the unit tangent
`T = exp (iα)` the integral of `dT/T` divided by `2πi` is the change of the
angle `α`, the integral of the curvature, divided by `2π`. -/
theorem tangent_winding {α : ℝ → ℝ} {a b : ℝ}
    (hα : ∀ t, DifferentiableAt ℝ α t) (hc : Continuous (deriv α)) :
    winding (fun t => exp (I * α t)) a b 0 = (α b - α a) / (2 * π) := by
  have h1 : ∀ t, HasDerivAt (fun t : ℝ => exp (I * α t))
      (exp (I * α t) * (I * ((deriv α t : ℝ) : ℂ))) t := by
    intro t
    have h2 : HasDerivAt (fun t : ℝ => (α t : ℂ))
        ((deriv α t : ℝ) : ℂ) t :=
      (hα t).hasDerivAt.ofReal_comp
    exact (h2.const_mul I).cexp
  have h3 : IntroCauchy.pathIntegral (fun z : ℂ => (z - 0)⁻¹)
      (fun t => exp (I * α t)) a b = I * ((α b - α a : ℝ) : ℂ) := by
    unfold IntroCauchy.pathIntegral
    have h4 : ∀ t ∈ [[a, b]],
        (exp (I * α t) - 0)⁻¹ * deriv (fun t : ℝ => exp (I * α t)) t
          = I * ((deriv α t : ℝ) : ℂ) := by
      intro t _
      rw [(h1 t).deriv, sub_zero, ← mul_assoc,
        inv_mul_cancel₀ (exp_ne_zero _), one_mul]
    rw [intervalIntegral.integral_congr h4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_deriv_eq_sub (fun t _ => hα t)
        (hc.intervalIntegrable _ _)]
  rw [winding, h3]
  push_cast
  field_simp

/-- **The form `dz` at infinity** (§4.C): in the coordinate `w = 1/z` it is
`-dw/w²`, a double pole. -/
theorem dz_at_infinity {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (fun w : ℂ => w⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw

/-- The count on the sphere (§4.C): no zero, one double pole, genus `0`. -/
theorem sphere_count : (0 : ℤ) - 2 = 2 * 0 - 2 := by norm_num

/-- The residue at infinity: minus the residue at `0` of `f(1/w)/w²`, which
is the form `f dz` written in the coordinate `w = 1/z`. -/
noncomputable def residueAtInfinity (f : ℂ → ℂ) : ℂ :=
  -residue (fun w => f w⁻¹ / w ^ 2) 0

/-- The change of coordinate `w = 1/z` carries the circle of radius `R` to
the circle of radius `1/R`, run in the opposite sense. -/
theorem circle_inversion (f : ℂ → ℂ) {R : ℝ} (hR : R ≠ 0) :
    ∮ w in C(0, R⁻¹), f w⁻¹ / w ^ 2 = ∮ z in C(0, R), f z := by
  have hinv : ∀ θ : ℝ, (circleMap 0 R⁻¹ θ)⁻¹ = circleMap 0 R (2 * π - θ) := by
    intro θ
    have h1 : circleMap 0 R (2 * π - θ) = circleMap 0 R (-θ) := by
      have h := periodic_circleMap 0 R (-θ)
      rw [← h]
      congr 1
      ring
    rw [h1, circleMap_zero, circleMap_zero, mul_inv, ← Complex.exp_neg]
    push_cast
    rw [inv_inv]
    congr 2
    ring
  have hne : ∀ θ : ℝ, circleMap 0 R⁻¹ θ ≠ 0 := fun θ =>
    circleMap_ne_center (inv_ne_zero hR)
  have h2 : ∀ θ ∈ [[(0 : ℝ), 2 * π]],
      deriv (circleMap 0 R⁻¹) θ •
          (f (circleMap 0 R⁻¹ θ)⁻¹ / circleMap 0 R⁻¹ θ ^ 2)
        = (fun θ => deriv (circleMap 0 R) θ • f (circleMap 0 R θ))
            (2 * π - θ) := by
    intro θ _
    have h3 := hne θ
    simp only [deriv_circleMap, smul_eq_mul]
    rw [← hinv θ]
    field_simp
  unfold circleIntegral
  rw [intervalIntegral.integral_congr h2,
    intervalIntegral.integral_comp_sub_left
      (fun θ => deriv (circleMap 0 R) θ • f (circleMap 0 R θ)) (2 * π)]
  simp

/-- **The residues on the sphere add up to zero** (§4.C): a function that is
holomorphic in the plane except at finitely many points has the sum of its
residues equal to minus the residue at infinity. -/
theorem residues_sum_zero (S : Finset ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (↑S : Set ℂ)ᶜ) :
    (∑ s ∈ S, residue f s) + residueAtInfinity f = 0 := by
  set R₁ : ℝ := 1 + ∑ s ∈ S, ‖s‖ with hR₁
  have hsum : 0 ≤ ∑ s ∈ S, ‖s‖ := Finset.sum_nonneg fun s _ => norm_nonneg s
  have hR₁pos : 0 < R₁ := by linarith
  have hlt : ∀ s ∈ S, ‖s‖ < R₁ := by
    intro s hs
    have h1 : ‖s‖ ≤ ∑ t ∈ S, ‖t‖ :=
      Finset.single_le_sum (f := fun t : ℂ => ‖t‖)
        (fun t _ => norm_nonneg t) hs
    linarith
  set R : ℝ := R₁ + 1 with hRdef
  have hR : 0 < R := by linarith
  have hS : (↑S : Set ℂ) ⊆ ball 0 R := by
    intro s hs
    rw [mem_ball_zero_iff]
    linarith [hlt s (Finset.mem_coe.1 hs)]
  have hcompl : ∀ A : Set ℂ, A \ (↑S : Set ℂ) ⊆ (↑S : Set ℂ)ᶜ :=
    fun A z hz => hz.2
  have h1 := residue_theorem hR S f hS
    (hf.continuousOn.mono (hcompl _)) (hf.mono (hcompl _))
  -- the function in the coordinate `w = 1/z`
  have hg : DifferentiableOn ℂ (fun w : ℂ => f w⁻¹ / w ^ 2)
      (ball 0 R₁⁻¹ \ {0}) := by
    intro w hw
    have hw0 : w ≠ 0 := hw.2
    have hwn : ‖w‖ < R₁⁻¹ := mem_ball_zero_iff.1 hw.1
    have hbig : R₁ < ‖w⁻¹‖ := by
      rw [norm_inv]
      exact (lt_inv_comm₀ hR₁pos (norm_pos_iff.2 hw0)).2 hwn
    have hnot : w⁻¹ ∉ (↑S : Set ℂ) := fun h =>
      absurd (hlt _ (Finset.mem_coe.1 h)) (not_lt.2 hbig.le)
    have hfd : DifferentiableAt ℂ f w⁻¹ :=
      hf.differentiableAt (S.finite_toSet.isClosed.isOpen_compl.mem_nhds hnot)
    have hinv : DifferentiableAt ℂ (fun w : ℂ => w⁻¹) w :=
      (differentiableAt_id.fun_inv hw0)
    have hcomp : DifferentiableAt ℂ (fun w : ℂ => f w⁻¹) w :=
      hfd.comp w hinv
    have hpow : DifferentiableAt ℂ (fun w : ℂ => w ^ 2) w := by fun_prop
    exact (hcomp.fun_div hpow (pow_ne_zero 2 hw0)).differentiableWithinAt
  have hRinv : R⁻¹ < R₁⁻¹ := by
    rw [inv_lt_inv₀ hR hR₁pos]
    linarith
  have h2 := circle_eq_residue hg (inv_pos.2 hR) hRinv
  rw [circle_inversion f hR.ne', h1] at h2
  have h3 := mul_left_cancel₀ two_pi_I_ne_zero h2
  rw [residueAtInfinity, h3, add_neg_cancel]

/-- **The fundamental theorem of algebra in one picture** (§4.B): on a
large circle a polynomial of degree `n` differs from its leading term by
less than that term, so by Rouché's theorem it has exactly `n` zeros inside,
each counted with its order. -/
theorem polynomial_zeros (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ < R →
      IntroConformal.zeros (fun z => p.eval z) 0 R = p.natDegree := by
  have ha0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  have hapos : 0 < ‖p.leadingCoeff‖ := norm_pos_iff.2 ha0
  set M : ℝ := ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ with hM
  refine ⟨max 1 (M / ‖p.leadingCoeff‖), fun R hR => ?_⟩
  have hR1 : 1 < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hRM : M / ‖p.leadingCoeff‖ < R := lt_of_le_of_lt (le_max_right _ _) hR
  have hRpos : 0 < R := by linarith
  have hMR : M < ‖p.leadingCoeff‖ * R := by
    rw [div_lt_iff₀ hapos] at hRM
    linarith
  have hf : AnalyticOnNhd ℂ (fun z => p.eval z) (closedBall 0 R) :=
    fun z _ => p.differentiable.analyticAt z
  have hg : AnalyticOnNhd ℂ (fun z : ℂ => p.leadingCoeff * z ^ p.natDegree)
      (closedBall 0 R) :=
    fun z _ => analyticAt_const.mul (analyticAt_id.pow _)
  rw [IntroConformal.rouche hRpos hf hg,
    IntroConformal.zeros_power ha0 _ hRpos]
  intro z hz
  have hzn : ‖z‖ = R := mem_sphere_zero_iff_norm.1 hz
  have hdiff : p.eval z - p.leadingCoeff * z ^ p.natDegree
      = ∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
      Polynomial.coeff_natDegree]
    ring
  show ‖p.eval z - p.leadingCoeff * z ^ p.natDegree‖
    < ‖p.leadingCoeff * z ^ p.natDegree‖
  rw [hdiff, norm_mul, norm_pow, hzn]
  have hterm : ∀ i ∈ Finset.range p.natDegree,
      ‖p.coeff i * z ^ i‖ ≤ ‖p.coeff i‖ * (R ^ p.natDegree / R) := by
    intro i hi
    rw [norm_mul, norm_pow, hzn]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [le_div_iff₀ hRpos, ← pow_succ]
    exact pow_le_pow_right₀ hR1.le (Finset.mem_range.1 hi)
  have hRn : 0 < R ^ p.natDegree := pow_pos hRpos _
  calc ‖∑ i ∈ Finset.range p.natDegree, p.coeff i * z ^ i‖
      ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i * z ^ i‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range p.natDegree,
          ‖p.coeff i‖ * (R ^ p.natDegree / R) := Finset.sum_le_sum hterm
    _ = M * (R ^ p.natDegree / R) := by rw [hM, Finset.sum_mul]
    _ < ‖p.leadingCoeff‖ * R ^ p.natDegree := by
        rw [mul_div_assoc', div_lt_iff₀ hRpos]
        nlinarith [mul_lt_mul_of_pos_right hMR hRn]

/-! ## §5. The hyperbolic plane -/

/-- **The lemma of Schwarz and Pick for the derivative** (§5.B): a
holomorphic map of the unit disc into itself does not stretch the hyperbolic
element of length, `|f'(z)|/(1 - |f(z)|²) ≤ 1/(1 - |z|²)`. It is the limit
of the lemma for two points, `IntroConformal.schwarz_pick`. -/
theorem schwarz_pick_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖deriv f z‖ / (1 - ‖f z‖ ^ 2) ≤ 1 / (1 - ‖z‖ ^ 2) := by
  have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.1 (hm hzb)
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : 0 < 1 - ‖f z‖ ^ 2 := by nlinarith [norm_nonneg (f z)]
  have hd : HasDerivAt f (deriv f z) z :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hzb)).hasDerivAt
  have hslope : Tendsto (fun w => ‖slope f z w‖ ^ 2) (𝓝[≠] z)
      (𝓝 (‖deriv f z‖ ^ 2)) :=
    ((hasDerivAt_iff_tendsto_slope.1 hd).norm).pow 2
  have hcf : ContinuousAt f z := hd.continuousAt
  have hright : Tendsto (fun w => (1 - ‖f z‖ ^ 2) * (1 - ‖f w‖ ^ 2)
      / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))) (𝓝[≠] z)
      (𝓝 ((1 - ‖f z‖ ^ 2) * (1 - ‖f z‖ ^ 2)
        / ((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)))) := by
    have hc : ContinuousAt (fun w => (1 - ‖f z‖ ^ 2) * (1 - ‖f w‖ ^ 2)
        / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))) z := by
      refine ContinuousAt.div ?_ ?_ (mul_pos h1 h1).ne'
      · exact continuousAt_const.mul
          (continuousAt_const.sub (hcf.norm.pow 2))
      · exact continuousAt_const.mul
          (continuousAt_const.sub (continuousAt_id.norm.pow 2))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ w in 𝓝[≠] z, ‖slope f z w‖ ^ 2
      ≤ (1 - ‖f z‖ ^ 2) * (1 - ‖f w‖ ^ 2)
        / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
    have hball : ball (0 : ℂ) 1 ∈ 𝓝[≠] z :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds hzb)
    filter_upwards [hball, self_mem_nhdsWithin] with w hw hwz
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hm hw)
    have h3 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h4 : 0 < 1 - ‖f w‖ ^ 2 := by nlinarith [norm_nonneg (f w)]
    have hn : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hwz)
    have hp := IntroConformal.schwarz_pick hf hm hz hw1
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hp
    rw [slope_def_field, norm_div, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity),
      norm_sub_rev (f w) (f z), norm_sub_rev w z]
    linarith
  have hlim := le_of_tendsto_of_tendsto hslope hright hle
  have h5 : ‖deriv f z‖ ^ 2
      ≤ ((1 - ‖f z‖ ^ 2) / (1 - ‖z‖ ^ 2)) ^ 2 := by
    rw [div_pow, sq (1 - ‖f z‖ ^ 2), sq (1 - ‖z‖ ^ 2)]
    exact hlim
  have h6 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h5
  rw [div_le_div_iff₀ h2 h1]
  have h7 := (le_div_iff₀ h1).1 h6
  linarith

/-! ## §6. Quantum mechanics: what is computation -/

/-- **A level is a pole of the resolvent** (§6.A): the entry `a/(E - z)`
has the residue `-a` at `z = E`. -/
theorem residue_resolvent (a E : ℂ) :
    residue (fun z => a / (E - z)) E = -a := by
  have h := residue_simple (g := fun _ => -a) (c := E) one_pos
    (differentiableOn_const _)
  rw [← h]
  refine residue_congr (Filter.Eventually.of_forall fun z => ?_)
  show a / (E - z) = -a / (z - E)
  rw [← neg_sub z E, div_neg, neg_div]

/-- The other levels add nothing there (§6.A). -/
theorem residue_resolvent_other (a : ℂ) {E E' : ℂ} (h : E' ≠ E) :
    residue (fun z => a / (E' - z)) E = 0 := by
  refine residue_holomorphic (R := ‖E' - E‖)
    (norm_pos_iff.2 (sub_ne_zero.2 h)) fun z hz => ?_
  have hne : E' - z ≠ 0 := by
    intro h0
    have hz' : z = E' := (sub_eq_zero.1 h0).symm
    subst hz'
    exact lt_irrefl _ (mem_ball_iff_norm.1 hz)
  have hd : DifferentiableAt ℂ (fun z : ℂ => E' - z) z := by fun_prop
  exact ((differentiableAt_const a).div hd hne).differentiableWithinAt

/-- **Dynamics as a contour integral** (§6.B): for a level `E` inside the
contour, `(1/2πi) ∮ e^{-itz}/(z - E) dz = e^{-itE}`. -/
theorem evolution_contour {c E : ℂ} {R : ℝ} (hE : E ∈ ball c R) (t : ℝ) :
    (2 * π * I)⁻¹ * ∮ z in C(c, R), exp (-I * t * z) / (z - E)
      = exp (-I * t * E) := by
  have hc : Continuous fun z : ℂ => exp (-I * t * z) := by fun_prop
  have hd : Differentiable ℂ fun z : ℂ => exp (-I * t * z) := by fun_prop
  rw [IntroCauchy.cauchy_formula (f := fun z => exp (-I * t * z))
    hc.continuousOn hd.differentiableOn hE,
    inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- **Half a residue** (§6.D): the half-circle of radius `ε` around a
simple pole gives `iπ`, half of `2πi`, whatever `ε` is. -/
theorem half_residue {ε : ℝ} (hε : ε ≠ 0) (x₀ : ℂ) :
    ∫ θ in 0..π, (circleMap x₀ ε θ - x₀)⁻¹ * (circleMap 0 ε θ * I)
      = I * π := by
  have h : ∀ θ : ℝ,
      (circleMap x₀ ε θ - x₀)⁻¹ * (circleMap 0 ε θ * I) = I := by
    intro θ
    have hne : circleMap 0 ε θ ≠ 0 := circleMap_ne_center hε
    rw [circleMap_sub_center]
    field_simp
  simp only [h]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul,
    mul_comm]

/-- **The weight of the delta function** (§6.D): the imaginary part of
`1/(x - iε)` is `ε/(x² + ε²)`, and its integral is `π` for every
`ε > 0`. -/
theorem poisson_weight {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, ε / (x ^ 2 + ε ^ 2) = π := by
  have h := Measure.integral_comp_mul_left
    (fun x : ℝ => (1 + x ^ 2)⁻¹) ε⁻¹
  rw [integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hε,
    smul_eq_mul] at h
  have h2 : ∀ x : ℝ, ε / (x ^ 2 + ε ^ 2)
      = ε⁻¹ * (1 + (ε⁻¹ * x) ^ 2)⁻¹ := by
    intro x
    field_simp
    ring
  simp only [h2]
  rw [integral_const_mul, h]
  field_simp

/-- **The expansion of §6.F**: the square of `i(x - a²/(2x))` is
`a² - x²` up to a term of the order `1/x²`. -/
theorem bohr_sommerfeld_expansion (a : ℂ) {x : ℂ} (hx : x ≠ 0) :
    (I * (x - a ^ 2 / (2 * x))) ^ 2
      = a ^ 2 - x ^ 2 - a ^ 4 / (4 * x ^ 2) := by
  rw [mul_pow, I_sq]
  field_simp
  ring

/-- **The residue of §6.F**: only the term with `1/x` counts, and
`2πi` times its coefficient is `π a²`. -/
theorem bohr_sommerfeld_residue (a : ℂ) :
    2 * π * I * residue (fun x : ℂ => I * (x - a ^ 2 / (2 * x))) 0
      = π * a ^ 2 := by
  have h := residue_simple (g := fun x : ℂ => I * x ^ 2 - I * a ^ 2 / 2)
    (c := 0) one_pos (by fun_prop)
  have hc : (fun x : ℂ => I * (x - a ^ 2 / (2 * x)))
      =ᶠ[𝓝[≠] 0] fun x => (I * x ^ 2 - I * a ^ 2 / 2) / (x - 0) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    rw [sub_zero]
    field_simp
  rw [residue_congr hc, h]
  have hI : I * I = -1 := I_mul_I
  linear_combination (π * a ^ 2 / 2 : ℂ) * (-2) * hI

/-! ## The answers of the exercises -/

/-- Exercise 2: the residue of `1/(z² + 4)` at `2i` is `1/(4i)`. -/
theorem ex_quarter :
    residue (fun z => 1 / (z ^ 2 + 4)) (2 * I) = 1 / (4 * I) := by
  have hd : deriv (fun z : ℂ => z ^ 2 + 4) (2 * I) = 4 * I := by
    simp
    ring
  have h0 : (2 * I) ^ 2 + (4 : ℂ) = 0 := by
    rw [mul_pow, I_sq]
    ring
  have h := residue_quotient (P := fun _ => 1) (Q := fun z => z ^ 2 + 4)
    (c := 2 * I) one_pos (differentiableOn_const _) (by fun_prop) h0
    (by rw [hd]; simp)
  rw [hd] at h
  exact h

/-- Exercise 5: a hyperbolic surface of genus `3` has the area `8π`. -/
theorem ex_genus_three : -(2 * π * (2 - 2 * 3)) = 8 * π := by ring

/-! ### The two exercises with the keyhole -/

theorem deriv_linear_pair (c : ℂ) :
    deriv (fun z : ℂ => (z + 1) * (z + 2)) c = (c + 2) + (c + 1) := by
  have h : HasDerivAt (fun z : ℂ => (z + 1) * (z + 2))
      (1 * (c + 2) + (c + 1) * 1) c :=
    ((hasDerivAt_id c).add_const 1).fun_mul ((hasDerivAt_id c).add_const 2)
  rw [h.deriv]
  ring

/-- `L(-2) = ln 2 + iπ`. -/
theorem keyholeLog_neg_two : keyholeLog (-2) = Real.log 2 + π * I := by
  rw [keyholeLog, neg_neg, Complex.ofReal_log (by norm_num)]
  norm_num

/-- **Exercise 7, the residues**: those of `L/((z + 1)(z + 2))` at `-1` and
`-2` are `iπ` and `-(ln 2 + iπ)`, and they add up to `-ln 2`. -/
theorem exercise_keyhole_residues :
    residue (fun z => keyholeLog z / ((z + 1) * (z + 2))) (-1)
      + residue (fun z => keyholeLog z / ((z + 1) * (z + 2))) (-2)
      = -(Real.log 2 : ℂ) := by
  have hQ : Differentiable ℂ (fun z : ℂ => (z + 1) * (z + 2)) := by fun_prop
  have hs1 : ball (-1 : ℂ) 1 ⊆ offCut := by
    have h := ball_subset_offCut_of_re_neg (-1 : ℂ)
    simpa using h
  have hs2 : ball (-2 : ℂ) 2 ⊆ offCut := by
    have h := ball_subset_offCut_of_re_neg (-2 : ℂ)
    simpa using h
  have h1 := residue_keyhole (P := fun _ => 1) one_pos hs1
    (differentiableOn_const _) hQ.differentiableOn
    (by norm_num) (by rw [deriv_linear_pair]; norm_num) 1
  have h2 := residue_keyhole (P := fun _ => 1) two_pos hs2
    (differentiableOn_const _) hQ.differentiableOn
    (by norm_num) (by rw [deriv_linear_pair]; norm_num) 1
  simp only [one_mul, pow_one] at h1 h2
  rw [h1, h2, deriv_linear_pair, deriv_linear_pair, keyholeLog_neg_one,
    keyholeLog_neg_two]
  ring

/-- **Exercise 7, the integral by partial fractions**:
`∫₀^∞ dx/((x + 1)(x + 2)) = ln 2`. -/
theorem exercise_keyhole_integral :
    ∫ x in Ioi (0 : ℝ), 1 / ((x + 1) * (x + 2)) = Real.log 2 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => Real.log (x + 1) - Real.log (x + 2))
        (1 / ((x + 1) * (x + 2))) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h3 : x + 1 ≠ 0 := by linarith
    have h4 : x + 2 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x + 1)) (1 / (x + 1)) x :=
      ((hasDerivAt_id x).add_const 1).log h3
    have h2 : HasDerivAt (fun x : ℝ => Real.log (x + 2)) (1 / (x + 2)) x :=
      ((hasDerivAt_id x).add_const 2).log h4
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 1 / ((x + 1) * (x + 2)) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    positivity
  have hlim : Tendsto (fun x : ℝ => Real.log (x + 1) - Real.log (x + 2))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 - (x + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_id))
    rw [sub_zero] at h1
    have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
    rw [Real.log_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h3 : x + 1 ≠ 0 := by linarith
    have h4 : x + 2 ≠ 0 := by linarith
    rw [Function.comp_apply, ← Real.log_div h3 h4]
    congr 1
    field_simp
    ring
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  norm_num

/-- **Exercise 7**: the keyhole formula `∫₀^∞ f dx = -Σ Res(f L)` on
`f = 1/((x + 1)(x + 2))`. -/
theorem exercise_keyhole :
    ((∫ x in Ioi (0 : ℝ), 1 / ((x + 1) * (x + 2)) : ℝ) : ℂ)
      = -(residue (fun z => keyholeLog z / ((z + 1) * (z + 2))) (-1)
          + residue (fun z => keyholeLog z / ((z + 1) * (z + 2))) (-2)) := by
  rw [exercise_keyhole_integral, exercise_keyhole_residues, neg_neg]

/-- **Exercise 8, the residue at the double pole**: that of
`L²/(1 + z)²` at `-1` is `(L²)'(-1) = 2L(-1)/(-1) = -2πi`. -/
theorem exercise_double_pole :
    residue (fun z => keyholeLog z ^ 2 / (1 + z) ^ 2) (-1)
      = -(2 * π * I) := by
  have hs : ball (-1 : ℂ) 1 ⊆ offCut := by
    have h := ball_subset_offCut_of_re_neg (-1 : ℂ)
    simpa using h
  have hd : ∀ z ∈ ball (-1 : ℂ) 1,
      HasDerivAt (fun z => keyholeLog z ^ 2)
        (2 * keyholeLog z ^ (2 - 1) * z⁻¹) z := fun z hz =>
    (keyholeLog_hasDerivAt (hs hz)).fun_pow 2
  have hg : DifferentiableOn ℂ (fun z => keyholeLog z ^ 2) (ball (-1) 1) :=
    fun z hz => (hd z hz).differentiableAt.differentiableWithinAt
  have h := residue_pole one_pos hg 1
  have hform : (fun z => keyholeLog z ^ 2 / (1 + z) ^ 2)
      = fun z => keyholeLog z ^ 2 / (z - (-1)) ^ (1 + 1) := by
    funext z
    congr 1
    ring
  rw [hform, h, iteratedDeriv_one,
    (hd (-1) (mem_ball_self one_pos)).deriv, keyholeLog_neg_one]
  norm_num
  ring

/-- **Exercise 8, the first integral**: `∫₀^∞ ln x/(1 + x)² dx = 0`, by the
substitution `x ↦ 1/x`. -/
theorem exercise_log_integral :
    ∫ x in Ioi (0 : ℝ), Real.log x / (1 + x) ^ 2 = 0 := by
  have h := integral_comp_rpow_Ioi
    (fun t : ℝ => Real.log t / (1 + t) ^ 2) (p := -1) (by norm_num)
  have h2 : ∀ x ∈ Ioi (0 : ℝ),
      (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
          (Real.log (x ^ (-1 : ℝ)) / (1 + x ^ (-1 : ℝ)) ^ 2)
        = -(Real.log x / (1 + x) ^ 2) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hp : x ^ ((-1 : ℝ) - 1) = (x ^ 2)⁻¹ := by
      rw [show ((-1 : ℝ) - 1) = -(2 : ℝ) by norm_num, Real.rpow_neg hx0.le,
        Real.rpow_two]
    have h1 : (1 + x) ≠ 0 := by linarith
    rw [Real.rpow_neg_one, Real.log_inv, abs_neg, abs_one, one_mul,
      smul_eq_mul, hp]
    field_simp
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_neg] at h
  linarith

/-- **Exercise 8, the second integral**: `∫₀^∞ dx/(1 + x)² = 1`. -/
theorem exercise_inv_sq_integral :
    ∫ x in Ioi (0 : ℝ), 1 / (1 + x) ^ 2 = 1 := by
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(1 + x)⁻¹) (1 / (1 + x) ^ 2) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 : (1 + x) ≠ 0 := by linarith
    have h2 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
      simpa using (hasDerivAt_id x).const_add 1
    refine (h2.fun_inv h1).neg.congr_deriv ?_
    field_simp
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ 1 / (1 + x) ^ 2 := fun x _ => by
    positivity
  have hlim : Tendsto (fun x : ℝ => -(1 + x)⁻¹) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (1 + x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa using h1.neg
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim]
  norm_num

/-- **Exercise 8**: the relation of the raised power,
`-4πi ∫ f ln x dx + 4π² ∫ f dx = 2πi Res(f L², -1)`, on `f = 1/(1 + x)²`. -/
theorem exercise_keyhole_sq :
    -(4 * π * I) * ((∫ x in Ioi (0 : ℝ), Real.log x / (1 + x) ^ 2 : ℝ) : ℂ)
      + 4 * π ^ 2 * ((∫ x in Ioi (0 : ℝ), 1 / (1 + x) ^ 2 : ℝ) : ℂ)
      = 2 * π * I
        * residue (fun z => keyholeLog z ^ 2 / (1 + z) ^ 2) (-1) := by
  rw [exercise_log_integral, exercise_inv_sq_integral, exercise_double_pole]
  push_cast
  linear_combination (4 * (π : ℂ) ^ 2) * I_sq

end IntroResidues
