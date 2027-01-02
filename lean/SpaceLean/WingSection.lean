/-
The wing section: circulation, conformal maps and lift
(lesson `wing_section_circulation_lift`).

* The force of the pressure on an element of the contour (`force_element`)
  and the identity behind Blasius' formula: where the flow is tangent to the
  contour, `|w|² dz̄ = w² dz` (`blasius_pointwise`).
* A function holomorphic outside a disc that tends to zero at infinity is
  `O(1/|z|)` (`decay`); its circle integrals do not depend on the radius
  (`circle_invariant`), so the integral of its square is zero
  (`square_integral_zero`).
* **The theorem of Kutta and Joukowski** for every flow holomorphic outside a
  disc: `∮ w² dz = 2 w∞ ∮ w dz` (`kutta_joukowski_integral`), so the force is
  `ρ U Γ`, at a right angle to the stream (`kutta_joukowski`,
  `lift_perpendicular`).
* The cylinder with circulation: its surface is a streamline
  (`cylinder_tangent`), its circulation is `Γ` (`cylinder_circulation`), its
  velocity at infinity (`cylinder_at_infinity`) and the force on it
  (`cylinder_lift`).
* Kutta's condition at an angle of attack: the circulation that puts the
  stagnation point at the trailing edge (`kutta_value`, `kutta_angle`), the
  lift coefficient (`lift_coefficient`).
* The flat plate: the lift acts at a quarter of the chord (`quarter_chord`).
* The balance of an aeroplane: the neutral point (`neutral_point`) and the
  condition of static stability (`static_stability`).
* The numbers of the lesson (`five_degrees`, `wing_example`, `plate_example`,
  `balance_example`, `lift_example`).
-/
import Mathlib

open Complex Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace WingSection

/-! ## 1. Pressure and Blasius' identity -/

/-- The force of the pressure `p` on an element `dz = dx + i dy` of a contour
run with the body on the left: `d(X - iY) = -i p dz̄`, that is `dX = -p dy`,
`dY = p dx`. -/
theorem force_element (p dx dy : ℝ) :
    -I * p * conj ((dx : ℂ) + dy * I) = ((-(p * dy) : ℝ) : ℂ) - ((p * dx : ℝ) : ℂ) * I := by
  simp only [map_add, map_mul, conj_ofReal, conj_I]
  push_cast
  linear_combination ((p : ℂ) * dy) * I_sq

/-- **Blasius' identity**: where the velocity is tangent to the contour, the
number `w dz` is real, and then `|w|² dz̄ = w² dz`. -/
theorem blasius_pointwise {w dz : ℂ} (h : (w * dz).im = 0) :
    (normSq w : ℂ) * conj dz = w ^ 2 * dz := by
  have h1 : conj (w * dz) = w * dz := conj_eq_iff_im.2 h
  rw [map_mul] at h1
  rw [← mul_conj]
  calc w * conj w * conj dz = w * (conj w * conj dz) := by ring
    _ = w * (w * dz) := by rw [h1]
    _ = w ^ 2 * dz := by ring

/-! ## 2. Functions holomorphic outside a disc -/

private theorem outside_open (R₀ : ℝ) : IsOpen {z : ℂ | R₀ < ‖z‖} :=
  isOpen_lt continuous_const continuous_norm

/-- A function holomorphic outside a disc is integrable on every circle
outside it. -/
theorem circle_integrable {f : ℂ → ℂ} {R₀ r : ℝ} (h0 : 0 ≤ R₀) (hr : R₀ < r)
    (hf : DifferentiableOn ℂ f {z : ℂ | R₀ < ‖z‖}) : CircleIntegrable f 0 r := by
  refine (hf.continuousOn.mono fun z hz => ?_).circleIntegrable (h0.trans hr.le)
  have hz' : ‖z‖ = r := by simpa using hz
  show R₀ < ‖z‖
  rw [hz']
  exact hr

/-- **The integral over a circle does not depend on the radius**, for a
function holomorphic outside a disc. -/
theorem circle_invariant {f : ℂ → ℂ} {R₀ r s : ℝ} (h0 : 0 ≤ R₀)
    (hf : DifferentiableOn ℂ f {z : ℂ | R₀ < ‖z‖}) (hr : R₀ < r) (hrs : r ≤ s) :
    ∮ z in C(0, s), f z = ∮ z in C(0, r), f z := by
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    (lt_of_le_of_lt h0 hr) hrs Set.countable_empty ?_ ?_
  · refine hf.continuousOn.mono fun z hz => ?_
    have h1 : ¬ ‖z‖ < r := fun h => hz.2 (by simpa using h)
    show R₀ < ‖z‖
    linarith [not_lt.1 h1]
  · intro z hz
    have h1 : ¬ ‖z‖ ≤ r := fun h => hz.1.2 (by simpa using h)
    exact hf.differentiableAt ((outside_open R₀).mem_nhds (hr.trans (not_le.1 h1)))

/-- **Decay at infinity**: a function holomorphic outside a disc that tends
to zero at infinity is bounded by `C / |z|` far away. The proof looks at
`ζ ↦ g(1/ζ)`, which has a removable singularity at `0` and vanishes there. -/
theorem decay {g : ℂ → ℂ} {R₀ : ℝ} (hR : 0 < R₀)
    (hg : DifferentiableOn ℂ g {z : ℂ | R₀ < ‖z‖})
    (h0 : Tendsto g (Bornology.cobounded ℂ) (𝓝 0)) :
    ∃ C R₁ : ℝ, R₀ < R₁ ∧ ∀ z : ℂ, R₁ ≤ ‖z‖ → ‖g z‖ ≤ C / ‖z‖ := by
  classical
  obtain ⟨h, hh⟩ : ∃ h : ℂ → ℂ, h = Function.update (fun ζ : ℂ => g ζ⁻¹) 0 0 := ⟨_, rfl⟩
  have hball : ball (0 : ℂ) R₀⁻¹ ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ (inv_pos.2 hR)
  have hd : DifferentiableOn ℂ h (ball 0 R₀⁻¹ \ {0}) := by
    intro ζ hζ
    have hζ0 : ζ ≠ 0 := hζ.2
    have hpos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    have hlt : ‖ζ‖ < R₀⁻¹ := by simpa using hζ.1
    have hn : R₀ < ‖ζ⁻¹‖ := by
      rw [norm_inv, lt_inv_comm₀ hR hpos]
      exact hlt
    have h1 : DifferentiableAt ℂ (fun ζ : ℂ => g ζ⁻¹) ζ :=
      (hg.differentiableAt ((outside_open R₀).mem_nhds hn)).comp ζ (differentiableAt_inv hζ0)
    have h2 : h =ᶠ[𝓝 ζ] fun ζ : ℂ => g ζ⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hζ0] with x hx
      rw [hh, Function.update_of_ne hx]
    exact (h1.congr_of_eventuallyEq h2).differentiableWithinAt
  have hc : ContinuousAt h 0 := by
    rw [hh, continuousAt_update_same]
    exact h0.comp tendsto_inv₀_nhdsNE_zero
  have hdiff : DifferentiableOn ℂ h (ball 0 R₀⁻¹) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hball).1 ⟨hd, hc⟩
  have hderiv := (hdiff.differentiableAt hball).hasDerivAt
  obtain ⟨C, hC⟩ := hderiv.isBigO_sub.bound
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff.1 hC
  have e0 : h 0 = 0 := by rw [hh, Function.update_self]
  refine ⟨C, max (2 * R₀) (2 / ε), ?_, ?_⟩
  · have := le_max_left (2 * R₀) (2 / ε)
    linarith
  · intro z hz
    have hz1 : 2 / ε ≤ ‖z‖ := (le_max_right _ _).trans hz
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hz1
    have hz0 : z ≠ 0 := norm_pos_iff.1 hzpos
    have hdist : dist z⁻¹ 0 < ε := by
      rw [dist_zero_right, norm_inv, inv_lt_comm₀ hzpos hε]
      have : ε⁻¹ < 2 / ε := by
        rw [div_eq_mul_inv]
        linarith [inv_pos.2 hε]
      linarith
    have hb := hεb hdist
    have e1 : h z⁻¹ = g z := by
      rw [hh, Function.update_of_ne (inv_ne_zero hz0), inv_inv]
    rw [e1, e0, sub_zero, sub_zero, norm_inv] at hb
    rw [div_eq_mul_inv]
    exact hb

/-- The square of such a function has the integral zero over every circle
outside the disc: the integral does not depend on the radius and is at most
`2π C² / r`. -/
theorem square_integral_zero {g : ℂ → ℂ} {R₀ : ℝ} (hR : 0 < R₀)
    (hg : DifferentiableOn ℂ g {z : ℂ | R₀ < ‖z‖})
    (h0 : Tendsto g (Bornology.cobounded ℂ) (𝓝 0)) {r : ℝ} (hr : R₀ < r) :
    ∮ z in C(0, r), g z ^ 2 = 0 := by
  obtain ⟨C, R₁, hR₁, hb⟩ := decay hR hg h0
  have hg2 : DifferentiableOn ℂ (fun z => g z ^ 2) {z : ℂ | R₀ < ‖z‖} := hg.pow 2
  by_contra hne
  have hpos : 0 < ‖∮ z in C(0, r), g z ^ 2‖ := norm_pos_iff.2 hne
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = max (max r R₁)
      (2 * π * C ^ 2 / ‖∮ z in C(0, r), g z ^ 2‖ + 1) := ⟨_, rfl⟩
  have hsr : r ≤ s := hs ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hs1 : R₁ ≤ s := hs ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hs2 : 2 * π * C ^ 2 / ‖∮ z in C(0, r), g z ^ 2‖ < s := by
    have := hs ▸ le_max_right (max r R₁) (2 * π * C ^ 2 / ‖∮ z in C(0, r), g z ^ 2‖ + 1)
    linarith
  have hs0 : 0 < s := (hR.trans hr).trans_le hsr
  have e := circle_invariant hR.le hg2 hr hsr
  have hbound : ‖∮ z in C(0, s), g z ^ 2‖ ≤ 2 * π * s * (C / s) ^ 2 := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hs0.le fun z hz => ?_
    have hz' : ‖z‖ = s := by simpa using hz
    rw [norm_pow]
    have h1 := hb z (by rw [hz']; exact hs1)
    rw [hz'] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [e] at hbound
  have e2 : 2 * π * s * (C / s) ^ 2 = 2 * π * C ^ 2 / s := by
    field_simp
  rw [e2] at hbound
  have h3 : 2 * π * C ^ 2 / s < ‖∮ z in C(0, r), g z ^ 2‖ := by
    rw [div_lt_comm₀ hs0 hpos]
    exact hs2
  linarith

/-! ## 3. The theorem of Kutta and Joukowski -/

private theorem const_integral (a : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    ∮ _z in C(0, r), a = 0 :=
  Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr Set.countable_empty
    continuousOn_const fun _ _ => differentiableAt_const _

/-- **The integral of the square of the velocity**: if the complex velocity
`w` is holomorphic outside a disc and tends to `w∞` at infinity, then on
every circle outside the disc `∮ w² dz = 2 w∞ ∮ w dz`. -/
theorem kutta_joukowski_integral {w : ℂ → ℂ} {winf : ℂ} {R₀ : ℝ} (hR : 0 < R₀)
    (hw : DifferentiableOn ℂ w {z : ℂ | R₀ < ‖z‖})
    (hinf : Tendsto w (Bornology.cobounded ℂ) (𝓝 winf)) {r : ℝ} (hr : R₀ < r) :
    ∮ z in C(0, r), w z ^ 2 = 2 * winf * ∮ z in C(0, r), w z := by
  have hg : DifferentiableOn ℂ (fun z => w z - winf) {z : ℂ | R₀ < ‖z‖} := hw.sub_const winf
  have h0 : Tendsto (fun z => w z - winf) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa using hinf.sub_const winf
  have hsq := square_integral_zero hR hg h0 hr
  have hr0 : 0 ≤ r := (hR.trans hr).le
  have hi1 : CircleIntegrable (fun z => (w z - winf) ^ 2) 0 r :=
    circle_integrable hR.le hr (hg.pow 2)
  have hi2 : CircleIntegrable (fun z => 2 * winf * w z) 0 r :=
    circle_integrable hR.le hr (hw.const_mul _)
  have hi3 : CircleIntegrable (fun _ : ℂ => -(winf ^ 2)) 0 r := circleIntegrable_const _ _ _
  have hi23 : CircleIntegrable (fun z => 2 * winf * w z + -(winf ^ 2)) 0 r := hi2.add hi3
  calc ∮ z in C(0, r), w z ^ 2
      = ∮ z in C(0, r), ((w z - winf) ^ 2 + (2 * winf * w z + -(winf ^ 2))) :=
        circleIntegral.integral_congr hr0 fun z _ => by ring
    _ = (∮ z in C(0, r), (w z - winf) ^ 2) +
          ((∮ z in C(0, r), 2 * winf * w z) + ∮ _z in C(0, r), -(winf ^ 2)) := by
        rw [circleIntegral.integral_add hi1 hi23, circleIntegral.integral_add hi2 hi3]
    _ = 2 * winf * ∮ z in C(0, r), w z := by
        rw [hsq, circleIntegral.integral_const_mul, const_integral _ hr0, zero_add, add_zero]

/-- **The theorem of Kutta and Joukowski.** Let the complex velocity `w` be
holomorphic outside a disc, let it tend to `U e^{-iα}` at infinity, and let
its circulation be `Γ`. Then the force `X - iY` given by Blasius' formula,
`(iρ/2) ∮ w² dz`, is `iρ U Γ e^{-iα}`. -/
theorem kutta_joukowski {w : ℂ → ℂ} {R₀ : ℝ} (hR : 0 < R₀)
    (hw : DifferentiableOn ℂ w {z : ℂ | R₀ < ‖z‖}) {U α Γ : ℝ} (ρ : ℝ)
    (hinf : Tendsto w (Bornology.cobounded ℂ) (𝓝 (U * exp (-(α * I))))) {r : ℝ}
    (hr : R₀ < r) (hΓ : ∮ z in C(0, r), w z = Γ) :
    I * ρ / 2 * ∮ z in C(0, r), w z ^ 2 = I * ρ * U * Γ * exp (-(α * I)) := by
  rw [kutta_joukowski_integral hR hw hinf hr, hΓ]
  ring

/-- **The force is at a right angle to the stream and has the size
`ρ |U Γ|`**: no drag, only lift. -/
theorem lift_perpendicular (ρ U Γ α : ℝ) :
    (conj (I * ρ * U * Γ * exp (-(α * I))) * conj (exp (α * I))).re = 0 ∧
      ‖I * ρ * U * Γ * exp (-(α * I))‖ = |ρ * U * Γ| := by
  have h2 : I * (ρ : ℂ) * U * Γ = I * ((ρ * U * Γ : ℝ) : ℂ) := by
    push_cast
    ring
  constructor
  · rw [← map_mul]
    have e : I * ρ * U * Γ * exp (-(α * I)) * exp (α * I) = I * ((ρ * U * Γ : ℝ) : ℂ) := by
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one, h2]
    rw [e]
    simp
  · have h1 : ‖exp (-(α * I))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_mul, h1, mul_one, h2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]

/-! ## 4. The cylinder with circulation -/

/-- The complex velocity of the flow past a cylinder of radius `R`: a stream
of speed `U` at the angle `α`, its mirror image in the circle, and a vortex
of circulation `Γ`. -/
noncomputable def cyl (U α R Γ : ℝ) (z : ℂ) : ℂ :=
  U * (exp (-(α * I)) - (R : ℂ) ^ 2 * exp (α * I) / z ^ 2) + Γ / (2 * π * I * z)

/-- **The cylinder is a streamline**: on `|z| = R` the velocity is tangent to
the circle, and its tangential component is `-2U sin(θ - α) + Γ/(2πR)`. -/
theorem cylinder_tangent {U α R Γ : ℝ} {z : ℂ} (hR : 0 < R) (hz : ‖z‖ = R) :
    cyl U α R Γ z * (I * z) =
      ((-2 * U * (exp (-(α * I)) * z).im + Γ / (2 * π) : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz
    exact hR.ne hz
  have hR2 : (R : ℂ) ^ 2 = z * conj z := by
    rw [mul_conj, normSq_eq_norm_sq, hz]
    push_cast
    rfl
  have hconj : conj (exp (-(α * I))) = exp (α * I) := by
    rw [← Complex.exp_conj]
    simp
  have h3 := Complex.sub_conj (exp (-(α * I)) * z)
  rw [map_mul, hconj] at h3
  have e1 : z * conj z * exp (α * I) / z ^ 2 * (I * z) = I * (exp (α * I) * conj z) := by
    field_simp
  have e2 : (Γ : ℂ) / (2 * π * I * z) * (I * z) = Γ / (2 * π) := by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  unfold cyl
  rw [hR2]
  calc (U * (exp (-(α * I)) - z * conj z * exp (α * I) / z ^ 2) + Γ / (2 * π * I * z)) * (I * z)
      = U * (I * (exp (-(α * I)) * z) - z * conj z * exp (α * I) / z ^ 2 * (I * z)) +
          Γ / (2 * π * I * z) * (I * z) := by ring
    _ = U * (I * (exp (-(α * I)) * z - exp (α * I) * conj z)) + Γ / (2 * π) := by
        rw [e1, e2]
        ring
    _ = _ := by
        rw [h3]
        push_cast
        linear_combination (2 * (U : ℂ) * ((exp (-(α * I)) * z).im : ℂ)) * I_sq

/-- **The circulation of the flow past the cylinder is `Γ`**, on every
circle about its axis. -/
theorem cylinder_circulation (U α R Γ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∮ z in C(0, r), cyl U α R Γ z = Γ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hd2 : DifferentiableOn ℂ
      (fun z : ℂ => -(U * (R : ℂ) ^ 2 * exp (α * I)) * (z - 0) ^ (-2 : ℤ)) {z : ℂ | 0 < ‖z‖} :=
    fun z hz => (((differentiableAt_id.sub_const 0).zpow
      (Or.inl (by simpa using norm_pos_iff.1 hz))).const_mul _).differentiableWithinAt
  have hd3 : DifferentiableOn ℂ
      (fun z : ℂ => (Γ : ℂ) / (2 * π * I) * (z - 0)⁻¹) {z : ℂ | 0 < ‖z‖} :=
    fun z hz => (((differentiableAt_id.sub_const 0).inv
      (by simpa using norm_pos_iff.1 hz)).const_mul _).differentiableWithinAt
  have hi1 : CircleIntegrable (fun _ : ℂ => (U : ℂ) * exp (-(α * I))) 0 r :=
    circleIntegrable_const _ _ _
  have hi2 := circle_integrable le_rfl hr hd2
  have hi3 := circle_integrable le_rfl hr hd3
  have hi23 : CircleIntegrable (fun z : ℂ => -(U * (R : ℂ) ^ 2 * exp (α * I)) * (z - 0) ^ (-2 : ℤ) +
      (Γ : ℂ) / (2 * π * I) * (z - 0)⁻¹) 0 r := hi2.add hi3
  have hA : ∮ z in C(0, r), ((U : ℂ) * exp (-(α * I)) +
      (-(U * (R : ℂ) ^ 2 * exp (α * I)) * (z - 0) ^ (-2 : ℤ) +
        (Γ : ℂ) / (2 * π * I) * (z - 0)⁻¹)) = (Γ : ℂ) := by
    rw [circleIntegral.integral_add hi1 hi23, circleIntegral.integral_add hi2 hi3,
      const_integral ((U : ℂ) * exp (-(α * I))) hr.le,
      circleIntegral.integral_const_mul, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_zpow_of_ne (by norm_num),
      circleIntegral.integral_sub_center_inv 0 hr.ne']
    field_simp
    ring
  rw [← hA]
  refine circleIntegral.integral_congr hr.le fun z hz => ?_
  have hz0 : z ≠ 0 := by
    intro h
    have : ‖z‖ = r := by simpa using hz
    rw [h, norm_zero] at this
    exact hr.ne this
  show cyl U α R Γ z = _
  unfold cyl
  rw [sub_zero, zpow_neg, zpow_ofNat]
  field_simp
  ring

/-- Far from the cylinder the velocity is that of the stream. -/
theorem cylinder_at_infinity (U α R Γ : ℝ) :
    Tendsto (cyl U α R Γ) (Bornology.cobounded ℂ) (𝓝 (U * exp (-(α * I)))) := by
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (Bornology.cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hA : Tendsto (fun z : ℂ => (R : ℂ) ^ 2 * exp (α * I) * (z⁻¹ * z⁻¹))
      (Bornology.cobounded ℂ) (𝓝 0) := by
    have := (hinv.mul hinv).const_mul ((R : ℂ) ^ 2 * exp (α * I))
    rwa [mul_zero, mul_zero] at this
  have hB : Tendsto (fun z : ℂ => (Γ : ℂ) / (2 * π * I) * z⁻¹)
      (Bornology.cobounded ℂ) (𝓝 0) := by
    have := hinv.const_mul ((Γ : ℂ) / (2 * π * I))
    rwa [mul_zero] at this
  have hC : Tendsto (fun z : ℂ => (U : ℂ) * (exp (-(α * I)) -
      (R : ℂ) ^ 2 * exp (α * I) * (z⁻¹ * z⁻¹)) + (Γ : ℂ) / (2 * π * I) * z⁻¹)
      (Bornology.cobounded ℂ) (𝓝 ((U : ℂ) * (exp (-(α * I)) - 0) + 0)) :=
    ((tendsto_const_nhds.sub hA).const_mul _).add hB
  rw [sub_zero, add_zero] at hC
  refine hC.congr fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · simp [cyl]
  · have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    unfold cyl
    field_simp

/-- **The lift of the cylinder**: the force `X - iY` on a cylinder of radius
`R` with circulation `Γ` in a stream `U e^{iα}` is `iρ U Γ e^{-iα}`. -/
theorem cylinder_lift (ρ U α Γ : ℝ) {R r : ℝ} (hR : 0 < R) (hr : R < r) :
    I * ρ / 2 * ∮ z in C(0, r), cyl U α R Γ z ^ 2 = I * ρ * U * Γ * exp (-(α * I)) := by
  have hd : DifferentiableOn ℂ (cyl U α R Γ) {z : ℂ | R < ‖z‖} := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (hR.trans hz)
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz0
    have hden : 2 * (π : ℂ) * I * z ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hπ) I_ne_zero) hz0
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (U : ℂ) * (exp (-(α * I)) -
        (R : ℂ) ^ 2 * exp (α * I) / z ^ 2) + (Γ : ℂ) / (2 * π * I * z)) z := by
      fun_prop (disch := assumption)
    exact h1.differentiableWithinAt
  exact kutta_joukowski hR hd ρ (cylinder_at_infinity U α R Γ) hr
    (cylinder_circulation U α R Γ (hR.trans hr))

/-! ## 5. Kutta's condition -/

/-- **Kutta's value of the circulation.** Write `a = e^{-iα}` for the stream
and `R b = R e^{-iβ}` for the vector from the centre of the circle to the
point that becomes the trailing edge. The velocity of the flow past the
circle vanishes at that point for the circulation `Γ = 4π U R Im(ab)`. -/
theorem kutta_value {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (U : ℝ) {R : ℝ} (hR : R ≠ 0) :
    (U : ℂ) * (a - (R : ℂ) ^ 2 * conj a / ((R : ℂ) * b) ^ 2) +
      ((4 * π * U * R * (a * b).im : ℝ) : ℂ) / (2 * π * I * ((R : ℂ) * b)) = 0 := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    exact zero_ne_one ha
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, norm_zero] at hb
    exact zero_ne_one hb
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hca : conj a = a⁻¹ := (Complex.inv_eq_conj ha).symm
  have hcb : conj b = b⁻¹ := (Complex.inv_eq_conj hb).symm
  have him : (((a * b).im : ℝ) : ℂ) = (a * b - a⁻¹ * b⁻¹) / (2 * I) := by
    rw [Complex.im_eq_sub_conj, map_mul, hca, hcb]
  push_cast
  rw [him, hca]
  field_simp
  linear_combination (4 * (U : ℂ) * a ^ 2 * b ^ 2 - 4 * U) * I_sq

/-- With `a = e^{-iα}` and `b = e^{-iβ}` the imaginary part is `-sin(α + β)`:
the circulation is `Γ = -4π U R sin(α + β)`. -/
theorem kutta_angle (α β : ℝ) :
    (exp (-(α * I)) * exp (-(β * I))).im = -Real.sin (α + β) ∧
      ‖exp (-(α * I))‖ = 1 := by
  constructor
  · rw [← Complex.exp_add]
    have e : -((α : ℂ) * I) + -((β : ℂ) * I) = ((-(α + β) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  · rw [Complex.norm_exp]
    simp

/-- **The lift coefficient** of a section with the chord `c`: the lift
`-ρ U Γ` with Kutta's circulation, divided by `½ ρ U² c`, is
`8π R sin(α + β) / c`. -/
theorem lift_coefficient {ρ U c : ℝ} (hρ : ρ ≠ 0) (hU : U ≠ 0) (hc : c ≠ 0) (R s : ℝ) :
    -(ρ * U * (-(4 * π * U * R * s))) / (ρ * U ^ 2 / 2 * c) = 8 * π * R * s / c := by
  field_simp
  ring

/-! ## 6. The flat plate -/

/-- **The lift of a flat plate acts at a quarter of the chord.** With
`x = (c/2)(1 - cos θ)` the load is proportional to `(1 + cos θ) dθ`; its
moment about the leading edge divided by its sum is `c/4`. -/
theorem quarter_chord (c : ℝ) :
    (∫ θ in (0 : ℝ)..π, c / 2 * (1 - Real.cos θ) * (1 + Real.cos θ)) /
      (∫ θ in (0 : ℝ)..π, (1 + Real.cos θ)) = c / 4 := by
  have h1 : ∫ θ in (0 : ℝ)..π, (1 + Real.cos θ) = π := by
    rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), integral_cos]
    simp
  have h2 : ∫ θ in (0 : ℝ)..π, c / 2 * (1 - Real.cos θ) * (1 + Real.cos θ) = c / 2 * (π / 2) := by
    have e : ∀ θ : ℝ, c / 2 * (1 - Real.cos θ) * (1 + Real.cos θ) = c / 2 * Real.sin θ ^ 2 := by
      intro θ
      linear_combination (-(c / 2)) * Real.sin_sq_add_cos_sq θ
    simp_rw [e]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq]
    simp
  rw [h1, h2]
  field_simp
  ring

/-! ## 7. The balance of an aeroplane -/

/-- **The neutral point.** The moment about the centre of gravity of two
lifting surfaces whose lifts grow with the angle at the rates `a_w`, `a_t`
is the moment of the whole growth of lift applied at one point, the mean of
their positions weighted by these rates. -/
theorem neutral_point {aw at' : ℝ} (h : aw + at' ≠ 0) (xw xt xg α : ℝ) :
    -(xw - xg) * aw * α - (xt - xg) * at' * α =
      -((aw * xw + at' * xt) / (aw + at') - xg) * (aw + at') * α := by
  field_simp
  ring

/-- **Static stability**: the moment falls when the angle grows exactly when
the centre of gravity lies ahead of the neutral point. -/
theorem static_stability {a : ℝ} (ha : 0 < a) (xn xg : ℝ) :
    -(xn - xg) * a < 0 ↔ xg < xn := by
  constructor
  · intro h
    by_contra hcon
    have : 0 ≤ (xg - xn) * a := mul_nonneg (by linarith) ha.le
    linarith
  · intro h
    have : 0 < (xn - xg) * a := mul_pos (by linarith) ha
    linarith

/-! ## 8. Numbers -/

/-- The sine and the cosine of five degrees. -/
theorem five_degrees :
    0.08715 < Real.sin (π / 36) ∧ Real.sin (π / 36) < 0.08716 ∧
      0.99618 < Real.cos (π / 36) ∧ Real.cos (π / 36) < 0.99620 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have hx1 : (0.0872664 : ℝ) < π / 36 := by linarith
  have hx2 : π / 36 < (0.0872665 : ℝ) := by linarith
  have hx0 : (0 : ℝ) < π / 36 := by linarith
  have habs : |π / 36| ≤ 1 := by
    rw [abs_of_pos hx0]
    linarith
  have hs := abs_le.1 (Real.sin_bound habs)
  have hc := abs_le.1 (Real.cos_bound habs)
  rw [abs_of_pos hx0] at hs hc
  have p2l : (0.0872664 : ℝ) ^ 2 ≤ (π / 36) ^ 2 := pow_le_pow_left₀ (by norm_num) hx1.le 2
  have p2u : (π / 36) ^ 2 ≤ (0.0872665 : ℝ) ^ 2 := pow_le_pow_left₀ hx0.le hx2.le 2
  have p3u : (π / 36) ^ 3 ≤ (0.0872665 : ℝ) ^ 3 := pow_le_pow_left₀ hx0.le hx2.le 3
  have p3l : (0.0872664 : ℝ) ^ 3 ≤ (π / 36) ^ 3 := pow_le_pow_left₀ (by norm_num) hx1.le 3
  have p4u : (π / 36) ^ 4 ≤ (0.0872665 : ℝ) ^ 4 := pow_le_pow_left₀ hx0.le hx2.le 4
  have p5u : (π / 36) ^ 5 ≤ (0.0872665 : ℝ) ^ 5 := pow_le_pow_left₀ hx0.le hx2.le 5
  norm_num at p2l p2u p3u p3l p4u p5u
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [hs.1, hs.2, hc.1, hc.2]

/-- The wing of the introductory course, `c = (-1 + i)/10`: the radius times
the sine of the angle is `0.1` at zero angle of attack and
`1.1 sin 5° + 0.1 cos 5°` at five degrees; the lift coefficients times the
chord. -/
theorem wing_example :
    2.513 < 8 * π * (0.1 : ℝ) ∧ 8 * π * (0.1 : ℝ) < 2.514 ∧
      4.912 < 8 * π * (1.1 * Real.sin (π / 36) + 0.1 * Real.cos (π / 36)) ∧
      8 * π * (1.1 * Real.sin (π / 36) + 0.1 * Real.cos (π / 36)) < 4.915 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  obtain ⟨s1, s2, c1, c2⟩ := five_degrees
  have hq1 : (0.195482 : ℝ) < 1.1 * Real.sin (π / 36) + 0.1 * Real.cos (π / 36) := by linarith
  have hq2 : 1.1 * Real.sin (π / 36) + 0.1 * Real.cos (π / 36) < (0.195496 : ℝ) := by linarith
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- The flat plate at five degrees: `C_L = 2π sin 5°`. -/
theorem plate_example :
    0.5475 < 2 * π * Real.sin (π / 36) ∧ 2 * π * Real.sin (π / 36) < 0.5477 := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  obtain ⟨s1, s2, _, _⟩ := five_degrees
  constructor <;> nlinarith

/-- A wing of `16 m²` with the slope `5` at `2.00 m` and a tail of `3 m²`
with the slope `3` at `6.50 m`: the neutral point is at `2.455 m`, and with
the centre of gravity at `2.30 m` and the chord `1.5 m` the static margin is
a little over ten per cent. -/
theorem balance_example :
    (2.455 : ℝ) < (80 * 2 + 9 * 6.5) / (80 + 9) ∧ ((80 : ℝ) * 2 + 9 * 6.5) / (80 + 9) < 2.456 ∧
      (0.103 : ℝ) < ((80 * 2 + 9 * 6.5) / (80 + 9) - 2.30) / 1.5 ∧
      (((80 : ℝ) * 2 + 9 * 6.5) / (80 + 9) - 2.30) / 1.5 < 0.104 := by
  norm_num

/-- A plate of chord `1.5 m` at four degrees in air at `60 m/s`: the lift per
metre of span is `½ ρ U² c · 2π sin 4°`; with `sin 4°` between `0.06975` and
`0.06976` it lies between `1449` and `1450` newtons. -/
theorem lift_example {s : ℝ} (h1 : 0.06975 < s) (h2 : s < 0.06976) :
    1449 < 1.225 / 2 * 60 ^ 2 * 1.5 * (2 * π * s) ∧
      1.225 / 2 * 60 ^ 2 * 1.5 * (2 * π * s) < 1450 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  constructor <;> nlinarith

end WingSection
