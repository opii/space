/-
Complex numbers and holomorphic functions
(lesson `complex_numbers_holomorphic_functions`).

* The plane and the sphere: the argument is known up to whole turns
  (`same_direction`) and has no continuous choice around `0`
  (`no_continuous_argument`); the `n` roots of a complex number
  (`nth_roots`, `cube_roots`); the stereographic projection
  (`sphere_point`, `sphere_inverse`, `far_is_north`), which sends circles
  to circles and lines and back (`circles_to_circles`,
  `circles_from_circles`), and the mirrors of the sphere behind `1/z`
  (`inverse_half_turn`).
* The complex derivative: the limit and its rules (`derivative_is_limit`,
  `rules`, `elementary`), the turn with a scaling (`turn_and_scale`,
  `derivative_is_differential`), the conditions of Cauchy and Riemann
  (`cauchy_riemann`, `derivative_value`), the maps that are excluded
  (`conj_nowhere`, `only_turns`, `norm_sq`, `conditions_not_enough`), and
  the trace as a velocity (`trace_is_divergence`, `rate_and_turning`,
  `spiral`).
* Angles: they are kept (`angle_kept`), and right angles are enough
  (`conformal_iff`); the images of a grid under `z²` and `1/z`
  (`square_grid`, `reciprocal_grid`); the inverse function
  (`inverse_derivative`, `log_derivative`).
* Harmonic functions: both halves of a holomorphic function
  (`re_im_harmonic`, `gradients`), the conjugate function on a convex set
  (`conjugate_exists`, `conjugate_unique`), the hole
  (`log_no_conjugate`), and new coordinates (`laplacian_conformal`,
  `harmonic_comp`, `corner`).
* The answers of the six exercises (`ex_…`).

`HasDerivAt f c z` says that `f` has the complex derivative `c` at `z`, and
`DifferentiableAt ℝ f z` that it is differentiable as a map of the plane.
`dX g z` and `dY g z` are the partial derivatives by `x` and by `y`,
`conj z` is `z̄`, `⟪p, q⟫` the scalar product of two vectors of the plane,
and `Δ u` the Laplacian. Decimals are enclosed between two bounds.
-/
import Mathlib
import SpaceLean.IntroDifferential
import SpaceLean.IntroStokes

namespace IntroHolomorphic

open Complex Set Filter Topology
open scoped RealInnerProductSpace ComplexConjugate

/-! ## The plane and the sphere -/

/-- **The argument is known up to whole turns** (§1.A): two angles give the
same direction exactly when they differ by a multiple of `2π`. -/
theorem same_direction (φ ψ : ℝ) :
    exp (φ * I) = exp (ψ * I) ↔ ∃ k : ℤ, φ - ψ = 2 * Real.pi * k := by
  rw [exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : ((φ - ψ : ℝ) : ℂ) * I = ((2 * Real.pi * k : ℝ) : ℂ) * I := by
      push_cast
      linear_combination h
    exact_mod_cast mul_right_cancel₀ I_ne_zero h1
  · have h1 : (φ : ℂ) = ψ + 2 * Real.pi * k := by
      have : φ = ψ + 2 * Real.pi * k := by linarith
      exact_mod_cast this
    rw [h1]
    ring

/-- **No continuous angle on the plane without the origin** (§1.A): a walk
once around `0` changes the angle by `2π`. -/
theorem no_continuous_argument :
    ¬ ∃ φ : ℂ → ℝ, ContinuousOn φ {0}ᶜ ∧
      ∀ z ≠ 0, z = ‖z‖ * exp (φ z * I) := by
  rintro ⟨φ, hc, h⟩
  have hne : ∀ t : ℝ, exp (t * I) ≠ 0 := fun t => exp_ne_zero _
  have hk : ∀ t : ℝ, ∃ k : ℤ, φ (exp (t * I)) - t = 2 * Real.pi * k := by
    intro t
    have h1 := h _ (hne t)
    rw [norm_exp_ofReal_mul_I, ofReal_one, one_mul] at h1
    exact (same_direction _ _).mp h1.symm
  choose k hk using hk
  have hcont : Continuous fun t : ℝ => φ (exp (t * I)) - t := by
    refine Continuous.sub ?_ continuous_id
    refine hc.comp_continuous (by fun_prop) fun t => hne t
  have hkc : Continuous k := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : (fun n : ℤ => (n : ℝ)) ∘ k =
        fun t : ℝ => (φ (exp (t * I)) - t) / (2 * Real.pi) := by
      funext t
      simp only [Function.comp_apply, hk t]
      field_simp
    rw [this]
    exact hcont.div_const _
  have e : k 0 = k (2 * Real.pi) := hkc.isConst_of_preconnectedSpace _ _
  have h0 := hk 0
  have h1 := hk (2 * Real.pi)
  have e1 : exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
    push_cast
    exact exp_two_pi_mul_I
  rw [e1] at h1
  simp only [ofReal_zero, zero_mul, exp_zero] at h0
  rw [e] at h0
  linarith [Real.pi_pos]

/-- The root number `k` of the equation `z ^ n = ρ e^{iψ}`. -/
noncomputable def root (n : ℕ) (ρ ψ : ℝ) (k : ℕ) : ℂ :=
  (ρ ^ (1 / n : ℝ) : ℝ) * exp (((ψ + 2 * Real.pi * k) / n : ℝ) * I)

/-- Each root is the one before it, turned by the angle `2π/n`. -/
theorem root_succ (n : ℕ) (ρ ψ : ℝ) (k : ℕ) :
    root n ρ ψ (k + 1) = root n ρ ψ k * exp (2 * Real.pi * I / n) := by
  have : exp (((ψ + 2 * Real.pi * (k + 1 : ℕ)) / n : ℝ) * I) =
      exp (((ψ + 2 * Real.pi * k) / n : ℝ) * I) *
        exp (2 * Real.pi * I / n) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  unfold root
  rw [this]
  ring

/-- **The roots of a complex number** (§1.A). For `n ≥ 1`, `ρ > 0` the
equation `z ^ n = ρ e^{iψ}` has exactly the solutions `ρ^{1/n} e^{i(ψ +
2πk)/n}` with `k = 0, …, n - 1`, and they are all different. -/
theorem nth_roots {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (ψ : ℝ) :
    (∀ z : ℂ, z ^ n = ρ * exp (ψ * I) ↔ ∃ k < n, z = root n ρ ψ k) ∧
    ∀ j < n, ∀ k < n, root n ρ ψ j = root n ρ ψ k → j = k := by
  have hn0 : n ≠ 0 := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
  have prim := isPrimitiveRoot_exp n hn0
  have : NeZero n := ⟨hn0⟩
  have step : ∀ k, root n ρ ψ k =
      root n ρ ψ 0 * exp (2 * Real.pi * I / n) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [root_succ, ih, pow_succ, mul_assoc]
  have h0 : root n ρ ψ 0 ^ n = ρ * exp (ψ * I) := by
    unfold root
    rw [mul_pow, ← exp_natCast_mul, ← ofReal_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hρ.le]
    congr 2
    · rw [one_div_mul_cancel hnR, Real.rpow_one]
    · push_cast
      field_simp
      ring
  have hne : root n ρ ψ 0 ≠ 0 := by
    intro h
    rw [h, zero_pow hn0] at h0
    have : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    exact mul_ne_zero this (exp_ne_zero _) h0.symm
  refine ⟨fun z => ⟨fun hz => ?_, ?_⟩, fun j hj k hk h => ?_⟩
  · have h1 : (z / root n ρ ψ 0) ^ n = 1 := by
      rw [div_pow, hz, h0, div_self]
      rw [← h0]
      exact pow_ne_zero _ hne
    obtain ⟨k, hk, e⟩ := prim.eq_pow_of_pow_eq_one h1
    refine ⟨k, hk, ?_⟩
    rw [step k, e]
    field_simp
  · rintro ⟨k, -, rfl⟩
    rw [step k, mul_pow, h0, ← pow_mul, mul_comm k n, pow_mul,
      prim.pow_eq_one, one_pow, mul_one]
  · rw [step j, step k] at h
    exact prim.pow_inj hj hk (mul_left_cancel₀ hne h)

/-- **Worked example** (§1.A): the cube roots of `8i` are `√3 + i`, `-√3 + i`
and `-2i`, and their sum is `0`. -/
theorem cube_roots :
    (∀ z : ℂ, z ^ 3 = 8 * I ↔
      z = Real.sqrt 3 + I ∨ z = -Real.sqrt 3 + I ∨ z = -(2 * I)) ∧
    ((Real.sqrt 3 : ℂ) + I) + (-Real.sqrt 3 + I) + -(2 * I) = 0 := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have hf : ∀ z : ℂ, z ^ 3 - 8 * I = (z - (Real.sqrt 3 + I)) *
      ((z - (-Real.sqrt 3 + I)) * (z - -(2 * I))) := by
    intro z
    have hI : I ^ 2 = -1 := I_sq
    linear_combination (z + 2 * I) * h3 + (3 * z - 2 * I) * hI
  refine ⟨fun z => ?_, by ring⟩
  rw [← sub_eq_zero, hf, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero,
    sub_eq_zero]

/-- **The stereographic projection** (§1.B): the point of the unit sphere that
belongs to the point `z` of the plane, seen from the north pole. -/
noncomputable def sphere (z : ℂ) : ℝ × ℝ × ℝ :=
  (2 * z.re / (normSq z + 1), 2 * z.im / (normSq z + 1),
    (normSq z - 1) / (normSq z + 1))

private theorem nz (z : ℂ) : normSq z + 1 ≠ 0 := by
  have := normSq_nonneg z
  positivity

/-- **Where the line meets the sphere** (§1.B). The points of the line from
the north pole `(0, 0, 1)` to `z = x + iy` are `(tx, ty, 1 - t)`. For `t ≠ 0`
such a point lies on the unit sphere exactly when `t = 2 / (1 + |z|²)`, and
then it is the point `sphere z`, which is not the north pole. -/
theorem sphere_point (z : ℂ) :
    (∀ t : ℝ, t ≠ 0 → ((t * z.re) ^ 2 + (t * z.im) ^ 2 + (1 - t) ^ 2 = 1 ↔
      t = 2 / (1 + normSq z))) ∧
    sphere z = (2 / (1 + normSq z) * z.re, 2 / (1 + normSq z) * z.im,
      1 - 2 / (1 + normSq z)) ∧
    (sphere z).1 ^ 2 + (sphere z).2.1 ^ 2 + (sphere z).2.2 ^ 2 = 1 ∧
    (sphere z).2.2 ≠ 1 := by
  have h := nz z
  have h' : 1 + normSq z ≠ 0 := by rwa [add_comm]
  have e : normSq z = z.re ^ 2 + z.im ^ 2 := by rw [normSq_apply]; ring
  refine ⟨fun t ht => ⟨fun H => ?_, ?_⟩, ?_, ?_, fun H => ?_⟩
  · rw [eq_div_iff h']
    have : t * (t * (1 + normSq z) - 2) = 0 := by rw [e]; linear_combination H
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 ht
    · linarith
  · rintro rfl
    have : (2 / (1 + normSq z)) * (1 + normSq z) = 2 := div_mul_cancel₀ _ h'
    have h2 : (2 / (1 + normSq z)) * (2 / (1 + normSq z) * (1 + normSq z) - 2)
        = 0 := by rw [this]; ring
    rw [e] at h2 ⊢
    linear_combination h2
  · simp only [sphere, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  · simp only [sphere]
    field_simp
    rw [e]
    ring
  · simp only [sphere] at H
    rw [div_eq_one_iff_eq h] at H
    linarith

/-- **The way back** (§1.B): every point of the sphere except the north pole
belongs to exactly one point of the plane, `z = (X + iY) / (1 - Z)`. -/
theorem sphere_inverse {X Y Z : ℝ} (h : X ^ 2 + Y ^ 2 + Z ^ 2 = 1)
    (hZ : Z ≠ 1) (z : ℂ) :
    sphere z = (X, Y, Z) ↔ z = (X + Y * I) / (1 - Z) := by
  have hZ' : 1 - Z ≠ 0 := sub_ne_zero.mpr (Ne.symm hZ)
  have hC : (1 - Z : ℂ) ≠ 0 := by exact_mod_cast hZ'
  have e : normSq z = z.re ^ 2 + z.im ^ 2 := by rw [normSq_apply]; ring
  constructor
  · intro H
    simp only [sphere, Prod.mk.injEq] at H
    obtain ⟨h1, h2, h3⟩ := H
    have hn := nz z
    rw [eq_div_iff hC]
    rw [div_eq_iff hn] at h1 h2 h3
    have hk : (1 - Z) * (normSq z + 1) = 2 := by linarith
    apply Complex.ext <;> simp only [mul_re, mul_im, sub_re, sub_im, one_re,
      one_im, ofReal_re, ofReal_im, add_re, add_im, I_re, I_im, mul_zero,
      sub_zero, mul_one, add_zero, zero_add]
    · have : (normSq z + 1) * (z.re * (1 - Z) - X) = 0 := by
        linear_combination z.re * hk + h1
      linarith [(mul_eq_zero.mp this).resolve_left hn]
    · have : (normSq z + 1) * (z.im * (1 - Z) - Y) = 0 := by
        linear_combination z.im * hk + h2
      linarith [(mul_eq_zero.mp this).resolve_left hn]
  · intro H
    have H' : z = ⟨X / (1 - Z), Y / (1 - Z)⟩ := by
      rw [H, mk_eq_add_mul_I]
      push_cast
      field_simp
    have hre : z.re = X / (1 - Z) := by rw [H']
    have him : z.im = Y / (1 - Z) := by rw [H']
    have hn : normSq z = (1 + Z) / (1 - Z) := by
      rw [e, hre, him]
      field_simp
      linear_combination h
    have h2 : normSq z + 1 = 2 / (1 - Z) := by
      rw [hn]; field_simp; ring
    have h3 : normSq z - 1 = 2 * Z / (1 - Z) := by
      rw [hn]; field_simp; ring
    simp only [sphere, h2, h3, hre, him, Prod.mk.injEq]
    refine ⟨by field_simp, by field_simp, by field_simp⟩

/-- **Far away is near the north pole** (§1.B): when `|z|` grows without
bound, in whatever direction, the point on the sphere tends to `(0, 0, 1)`. -/
theorem far_is_north :
    Tendsto sphere (cocompact ℂ) (𝓝 ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := by
  have hN : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  have hinv : Tendsto (fun z : ℂ => 2 / ‖z‖) (cocompact ℂ) (𝓝 0) :=
    hN.const_div_atTop 2
  have hsq : Tendsto (fun z : ℂ => normSq z + 1) (cocompact ℂ) atTop := by
    have : Tendsto (fun z : ℂ => ‖z‖ ^ 2 + 1) (cocompact ℂ) atTop :=
      tendsto_atTop_add_const_right _ _
        ((tendsto_pow_atTop two_ne_zero).comp hN)
    simpa only [Complex.normSq_eq_norm_sq] using this
  have bound : ∀ (a : ℝ) (z : ℂ), 0 < ‖z‖ → |a| ≤ ‖z‖ →
      ‖2 * a / (normSq z + 1)‖ ≤ 2 / ‖z‖ := by
    intro a z hz ha
    rw [Complex.normSq_eq_norm_sq, Real.norm_eq_abs, abs_div, abs_mul,
      abs_two, abs_of_pos (by positivity : (0:ℝ) < ‖z‖ ^ 2 + 1),
      div_le_div_iff₀ (by positivity) hz]
    nlinarith [norm_nonneg z]
  have hpos : ∀ᶠ z in cocompact ℂ, 0 < ‖z‖ := hN.eventually_gt_atTop 0
  refine Tendsto.prodMk_nhds ?_ (Tendsto.prodMk_nhds ?_ ?_)
  · exact squeeze_zero_norm' (hpos.mono fun z hz =>
      bound _ z hz (abs_re_le_norm z)) hinv
  · exact squeeze_zero_norm' (hpos.mono fun z hz =>
      bound _ z hz (abs_im_le_norm z)) hinv
  · have : (fun z : ℂ => (normSq z - 1) / (normSq z + 1)) =
        fun z => 1 - 2 / (normSq z + 1) := by
      funext z
      have := nz z
      field_simp
      ring
    rw [this]
    simpa using (hsq.const_div_atTop 2).const_sub 1

/-- The point of `z` on the sphere lies in the plane `αX + βY + γZ = δ`. -/
def OnPlane (α β γ δ : ℝ) (z : ℂ) : Prop :=
  α * (sphere z).1 + β * (sphere z).2.1 + γ * (sphere z).2.2 = δ

/-- **Circles go to circles or lines** (§1.B). A plane `αX + βY + γZ = δ` cuts
the unit sphere in a circle when `δ² < α² + β² + γ²`. The point of `z` lies in
the plane exactly when `(γ - δ)|z|² + 2αx + 2βy = γ + δ`. For `γ ≠ δ` this is
a circle. For `γ = δ`, when the plane contains the north pole, it is a line.
-/
theorem circles_to_circles {α β γ δ : ℝ}
    (h : δ ^ 2 < α ^ 2 + β ^ 2 + γ ^ 2) :
    (∀ z, OnPlane α β γ δ z ↔
      (γ - δ) * normSq z + 2 * α * z.re + 2 * β * z.im = γ + δ) ∧
    (γ ≠ δ → ∃ (c : ℂ) (r : ℝ), 0 < r ∧
      ∀ z, OnPlane α β γ δ z ↔ ‖z - c‖ = r) ∧
    (γ = δ → (α ≠ 0 ∨ β ≠ 0) ∧
      ∀ z, OnPlane α β γ δ z ↔ α * z.re + β * z.im = δ) := by
  have key : ∀ z, OnPlane α β γ δ z ↔
      (γ - δ) * normSq z + 2 * α * z.re + 2 * β * z.im = γ + δ := by
    intro z
    have hn := nz z
    simp only [OnPlane, sphere]
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div,
      ← add_div, div_eq_iff hn]
    constructor <;> intro H <;> linear_combination H
  refine ⟨key, fun hγ => ?_, fun hγ => ⟨?_, fun z => ?_⟩⟩
  · have hd : γ - δ ≠ 0 := sub_ne_zero.mpr hγ
    have hR : 0 < (α ^ 2 + β ^ 2 + γ ^ 2 - δ ^ 2) / (γ - δ) ^ 2 := by
      have : 0 < (γ - δ) ^ 2 := by positivity
      exact div_pos (by linarith) this
    refine ⟨⟨-α / (γ - δ), -β / (γ - δ)⟩, √((α ^ 2 + β ^ 2 + γ ^ 2 - δ ^ 2) /
      (γ - δ) ^ 2), Real.sqrt_pos.mpr hR, fun z => ?_⟩
    rw [key z, ← Real.sqrt_sq (norm_nonneg (z - _)),
      Real.sqrt_inj (by positivity) hR.le, ← Complex.normSq_eq_norm_sq,
      eq_div_iff (by positivity), normSq_apply, normSq_apply]
    simp only [sub_re, sub_im]
    have e1 : (z.re - -α / (γ - δ)) = (z.re * (γ - δ) + α) / (γ - δ) := by
      field_simp; ring
    have e2 : (z.im - -β / (γ - δ)) = (z.im * (γ - δ) + β) / (γ - δ) := by
      field_simp; ring
    rw [e1, e2]
    have e3 :
        ((z.re * (γ - δ) + α) / (γ - δ) * ((z.re * (γ - δ) + α) / (γ - δ)) +
          (z.im * (γ - δ) + β) / (γ - δ) * ((z.im * (γ - δ) + β) / (γ - δ))) *
        (γ - δ) ^ 2 =
        (z.re * (γ - δ) + α) ^ 2 + (z.im * (γ - δ) + β) ^ 2 := by
      field_simp
    rw [e3]
    constructor
    · intro H
      linear_combination (γ - δ) * H
    · intro H
      apply mul_left_cancel₀ hd
      linear_combination H
  · by_contra H
    push Not at H
    rw [H.1, H.2, hγ] at h
    simp at h
  · rw [key z, hγ, sub_self, zero_mul, zero_add]
    constructor <;> intro H <;> linarith

/-- **And back** (§1.B): every circle and every line of the plane comes from a
circle of the sphere; for a line its plane contains the north pole. -/
theorem circles_from_circles :
    (∀ (c : ℂ) (r : ℝ), 0 < r → ∃ α β γ δ : ℝ,
      δ ^ 2 < α ^ 2 + β ^ 2 + γ ^ 2 ∧ γ ≠ δ ∧
        ∀ z, ‖z - c‖ = r ↔ OnPlane α β γ δ z) ∧
    ∀ α β δ : ℝ, (α ≠ 0 ∨ β ≠ 0) → δ ^ 2 < α ^ 2 + β ^ 2 + δ ^ 2 ∧
      ∀ z : ℂ, α * z.re + β * z.im = δ ↔ OnPlane α β δ δ z := by
  constructor
  · intro c r hr
    have hlt : ((r ^ 2 - normSq c - 1) / 2) ^ 2 < (-c.re) ^ 2 + (-c.im) ^ 2 +
        ((r ^ 2 - normSq c + 1) / 2) ^ 2 := by
      rw [normSq_apply]
      nlinarith [pow_pos hr 2]
    refine ⟨-c.re, -c.im, (r ^ 2 - normSq c + 1) / 2,
      (r ^ 2 - normSq c - 1) / 2, hlt, by intro H; linarith, fun z => ?_⟩
    rw [(circles_to_circles hlt).1 z, ← Real.sqrt_sq (norm_nonneg (z - c)),
      ← Real.sqrt_sq hr.le, Real.sqrt_inj (by positivity) (by positivity),
      ← Complex.normSq_eq_norm_sq, Real.sqrt_sq hr.le, normSq_apply,
      normSq_apply, normSq_apply]
    simp only [sub_re, sub_im]
    constructor <;> intro H <;> linear_combination H
  · intro α β δ hαβ
    have hlt : δ ^ 2 < α ^ 2 + β ^ 2 + δ ^ 2 := by
      rcases hαβ with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg α,
        sq_nonneg β]
    refine ⟨hlt, fun z => ?_⟩
    rw [(circles_to_circles hlt).1 z]
    constructor <;> intro H <;> linarith

/-- **Worked example** (§1.B): the point of `1 + 2i` is `(1/3, 2/3, 2/3)`, and
the great circle `X = Z` belongs to the circle `|z - 1| = √2`. -/
theorem sphere_example :
    sphere (1 + 2 * I) = (1 / 3, 2 / 3, 2 / 3) ∧
    ((1 / 3 : ℂ) + (2 / 3) * I) / (1 - 2 / 3) = 1 + 2 * I ∧
    ∀ z : ℂ, (sphere z).1 = (sphere z).2.2 ↔ ‖z - 1‖ = √2 := by
  refine ⟨?_, ?_, fun z => ?_⟩
  · simp [sphere, normSq_apply]
    norm_num
  · field_simp
    ring
  · have hn := nz z
    simp only [sphere]
    rw [div_left_inj₀ hn, ← Real.sqrt_sq (norm_nonneg (z - 1)),
      Real.sqrt_inj (by positivity) (by norm_num),
      ← Complex.normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, one_re, one_im]
    constructor <;> intro H <;> linear_combination -H

/-- **Mirrors of the sphere** (§1.B): `z ↦ z̄` is the mirror in the plane
`Y = 0`, `z ↦ 1/z̄` the mirror in the plane of the equator, and `z ↦ 1/z` is
their product, the half-turn about the axis through `1` and `-1`. -/
theorem inverse_half_turn {z : ℂ} (hz : z ≠ 0) :
    sphere (conj z) = ((sphere z).1, -(sphere z).2.1, (sphere z).2.2) ∧
    sphere (conj z)⁻¹ = ((sphere z).1, (sphere z).2.1, -(sphere z).2.2) ∧
    sphere z⁻¹ = ((sphere z).1, -(sphere z).2.1, -(sphere z).2.2) := by
  have hn : normSq z ≠ 0 := by simpa using hz
  have h1 := nz z
  have e1 : (normSq z)⁻¹ + 1 = (normSq z + 1) / normSq z := by
    field_simp
    ring
  have e2 : (normSq z)⁻¹ - 1 = -(normSq z - 1) / normSq z := by
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [sphere, normSq_conj, conj_re, conj_im, Prod.mk.injEq]
    exact ⟨trivial, by ring, trivial⟩
  · simp only [sphere, normSq_conj, normSq_inv, conj_re, conj_im, inv_re,
      inv_im, e1, e2, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · simp only [sphere, normSq_inv, inv_re, inv_im, e1, e2, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-! ## The complex derivative -/

/-- **The complex derivative** (§2.A) is the limit of the quotient for `h →
0`, where `h` comes through complex numbers. -/
theorem derivative_is_limit (f : ℂ → ℂ) (c z : ℂ) :
    HasDerivAt f c z ↔
      Tendsto (fun h => (f (z + h) - f z) / h) (𝓝[≠] 0) (𝓝 c) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [smul_eq_mul, div_eq_inv_mul]

/-- **The rules** (§2.A): sum, product, quotient, composition. -/
theorem rules {f g : ℂ → ℂ} {a b z : ℂ} (hf : HasDerivAt f a z)
    (hg : HasDerivAt g b z) :
    HasDerivAt (fun w => f w + g w) (a + b) z ∧
    HasDerivAt (fun w => f w * g w) (a * g z + f z * b) z ∧
    (g z ≠ 0 →
      HasDerivAt (fun w => f w / g w) ((a * g z - f z * b) / g z ^ 2) z) ∧
    ∀ (k : ℂ → ℂ) (c : ℂ), HasDerivAt k c (f z) →
      HasDerivAt (fun w => k (f w)) (c * a) z :=
  ⟨hf.add hg, hf.mul hg, fun h => hf.div hg h, fun _ _ hk => hk.comp z hf⟩

/-- **The elementary functions** (§2.A), with the cosine and the sine defined
by the exponential function. -/
theorem elementary (z : ℂ) :
    (∀ n : ℕ, HasDerivAt (fun w : ℂ => w ^ n) (n * z ^ (n - 1)) z) ∧
    HasDerivAt exp (exp z) z ∧
    (cos z = (exp (I * z) + exp (-(I * z))) / 2 ∧
      sin z = (exp (I * z) - exp (-(I * z))) / (2 * I)) ∧
    HasDerivAt sin (cos z) z ∧ HasDerivAt cos (-sin z) z := by
  refine ⟨fun n => hasDerivAt_pow n z, hasDerivAt_exp z, ⟨?_, ?_⟩,
    hasDerivAt_sin z, hasDerivAt_cos z⟩
  · rw [cos, neg_mul, mul_comm z I]
  · rw [sin, neg_mul, mul_comm z I]
    have hI : I ≠ 0 := I_ne_zero
    field_simp
    linear_combination (exp (-(I * z)) - exp (I * z)) * I_sq

/-- On the imaginary axis the cosine is not bounded (§2.A):
`cos (iy) = cosh y`, and `cos (10 i) > 11013`. -/
theorem cosine_unbounded :
    (∀ y : ℝ, cos (y * I) = Real.cosh y) ∧ 11013 < Real.cosh 10 := by
  refine ⟨fun y => by rw [cos_mul_I, ofReal_cosh], ?_⟩
  have h1 : (22026 : ℝ) < Real.exp 10 := by
    have h := Real.exp_one_gt_d9
    have e : Real.exp 10 = Real.exp 1 ^ 10 := by
      rw [← Real.exp_natCast_mul]; norm_num
    rw [e]
    calc (22026 : ℝ) < 2.7182818283 ^ 10 := by norm_num
      _ < Real.exp 1 ^ 10 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [Real.cosh_eq]
  have := Real.exp_pos (-10)
  linarith

/-- Real multiples of `w ≠ 0` that tend to `0` without reaching it. -/
private theorem line_tendsto {w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : Continuous fun t : ℝ => (t : ℂ) * w := by fun_prop
    have : Tendsto (fun t : ℝ => (t : ℂ) * w) (𝓝 0) (𝓝 0) := by
      simpa using hc.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    exact mul_ne_zero hC hw

/-- **The mirror has no complex derivative** (§2.A): for real steps the
quotient of `z ↦ z̄` is `1`, for imaginary steps it is `-1`. -/
theorem conj_nowhere (z : ℂ) :
    (∀ t : ℝ, t ≠ 0 → (conj (z + t) - conj z) / t = 1 ∧
      (conj (z + t * I) - conj z) / (t * I) = -1) ∧
    ¬ DifferentiableAt ℂ (fun w => conj w) z := by
  have key : ∀ t : ℝ, t ≠ 0 → (conj (z + t) - conj z) / (t : ℂ) = 1 ∧
      (conj (z + t * I) - conj z) / (t * I) = -1 := by
    intro t ht
    have h : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    constructor
    · simp only [map_add, conj_ofReal, add_sub_cancel_left]
      exact div_self h
    · simp only [map_add, map_mul, conj_ofReal, conj_I, add_sub_cancel_left]
      field_simp
  refine ⟨key, fun hd => ?_⟩
  have hl := (derivative_is_limit _ _ _).mp hd.hasDerivAt
  have hr := line_tendsto one_ne_zero
  have hi := line_tendsto I_ne_zero
  have h1 := (hl.comp hr).congr' (f₂ := fun _ => (1 : ℂ)) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using (key t ht).1)
  have h2 := (hl.comp hi).congr' (f₂ := fun _ => (-1 : ℂ)) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (key t ht).2)
  have e := (tendsto_nhds_unique h1 tendsto_const_nhds).symm.trans
    (tendsto_nhds_unique h2 tendsto_const_nhds)
  norm_num at e

/-- The matrix of the multiplication by `c = a + ib` (§2.B). -/
def turnScale (c : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![c.re, -c.im; c.im, c.re]

/-- **A turn with a scaling** (§2.B). The multiplication by `c` has in real
coordinates the matrix `(a, -b; b, a)`. It is the rotation by the argument of
`c` multiplied by `|c|`; its determinant is `|c|²` and its trace `2a`. -/
theorem turn_and_scale (c h : ℂ) :
    ![(c * h).re, (c * h).im] = (turnScale c).mulVec ![h.re, h.im] ∧
    turnScale c = ‖c‖ • !![Real.cos c.arg, -Real.sin c.arg;
      Real.sin c.arg, Real.cos c.arg] ∧
    (turnScale c).det = ‖c‖ ^ 2 ∧ (turnScale c).trace = 2 * c.re := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [turnScale, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, mul_re, mul_im] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [turnScale]
  · rw [turnScale, Matrix.det_fin_two_of, ← Complex.normSq_eq_norm_sq,
      normSq_apply]
    ring
  · rw [turnScale, Matrix.trace_fin_two_of]
    ring

/-- **The complex derivative is a differential** (§2.B): `f` has at `z` the
complex derivative `c` exactly when its differential, as a map of the plane,
is the multiplication `h ↦ c h`. -/
theorem derivative_is_differential (f : ℂ → ℂ) (c z : ℂ) :
    HasDerivAt f c z ↔ HasFDerivAt f (c • (1 : ℂ →L[ℝ] ℂ)) z := by
  refine ⟨fun h => h.complexToReal_fderiv, fun h => ?_⟩
  refine hasFDerivAt_of_restrictScalars ℝ h ?_
  ext
  simp [mul_comm]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative by `x`: the velocity of the value when `z` moves to
the right with the speed `1` (§2.B). -/
noncomputable def dX (g : ℂ → F) (z : ℂ) : F :=
  deriv (fun t : ℝ => g (z + t)) 0

/-- The partial derivative by `y`: the velocity of the value when `z` moves
upwards with the speed `1` (§2.B). -/
noncomputable def dY (g : ℂ → F) (z : ℂ) : F :=
  deriv (fun t : ℝ => g (z + t * I)) 0

/-- For a differentiable function the partial derivatives are the values of
the differential at `1` and at `i`. -/
theorem partials {g : ℂ → F} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    dX g z = fderiv ℝ g z 1 ∧ dY g z = fderiv ℝ g z I := by
  have hx : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 := by
    simpa using (ofRealCLM.hasDerivAt (x := (0:ℝ))).const_add z
  have hy : HasDerivAt (fun t : ℝ => z + (t : ℂ) * I) I 0 := by
    simpa using ((ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const I).const_add z
  have h : HasFDerivAt g (fderiv ℝ g z) (z + ((0:ℝ) : ℂ)) := by
    simpa using hg.hasFDerivAt
  have h' : HasFDerivAt g (fderiv ℝ g z) (z + ((0:ℝ) : ℂ) * I) := by
    simpa using hg.hasFDerivAt
  exact ⟨(h.comp_hasDerivAt (0:ℝ) hx).deriv,
    (h'.comp_hasDerivAt (0:ℝ) hy).deriv⟩

/-- The real and the imaginary part of the differential. -/
theorem partials_parts {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    (dX (fun w => (f w).re) z = (dX f z).re ∧
      dY (fun w => (f w).re) z = (dY f z).re) ∧
    dX (fun w => (f w).im) z = (dX f z).im ∧
      dY (fun w => (f w).im) z = (dY f z).im := by
  have hr : HasFDerivAt (fun w => (f w).re) (reCLM.comp (fderiv ℝ f z)) z :=
    reCLM.hasFDerivAt.comp z hf.hasFDerivAt
  have hi : HasFDerivAt (fun w => (f w).im) (imCLM.comp (fderiv ℝ f z)) z :=
    imCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [(partials hr.differentiableAt).1, (partials hr.differentiableAt).2,
    (partials hi.differentiableAt).1, (partials hi.differentiableAt).2,
    (partials hf).1, (partials hf).2, hr.fderiv, hi.fderiv]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **The Cauchy–Riemann conditions** (§2.B). Let `f = u + iv` be
differentiable at `z` as a map of the plane. Three statements are equivalent:
`f` has a complex derivative at `z`; `∂f/∂y = i ∂f/∂x`; `∂u/∂x = ∂v/∂y` and
`∂u/∂y = -∂v/∂x`. -/
theorem cauchy_riemann {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    List.TFAE [DifferentiableAt ℂ f z,
      dY f z = I * dX f z,
      dX (fun w => (f w).re) z = dY (fun w => (f w).im) z ∧
        dY (fun w => (f w).re) z = -dX (fun w => (f w).im) z] := by
  have h12 : DifferentiableAt ℂ f z ↔ dY f z = I * dX f z := by
    rw [differentiableAt_complex_iff_differentiableAt_real,
      (partials hf).1, (partials hf).2]
    simp [hf]
  have h23 : dY f z = I * dX f z ↔
      (dX (fun w => (f w).re) z = dY (fun w => (f w).im) z ∧
        dY (fun w => (f w).re) z = -dX (fun w => (f w).im) z) := by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := partials_parts hf
    rw [h1, h2, h3, h4, Complex.ext_iff]
    simp only [mul_re, mul_im, I_re, I_im, zero_mul, one_mul, zero_sub,
      zero_add]
    exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
  tfae_have 1 ↔ 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_finish

/-- **The value of the derivative** (§2.B): `f' = ∂f/∂x = ∂u/∂x + i ∂v/∂x`. -/
theorem derivative_value {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    deriv f z = dX f z ∧
    deriv f z = dX (fun w => (f w).re) z + dX (fun w => (f w).im) z * I := by
  have hr : DifferentiableAt ℝ f z := hf.restrictScalars ℝ
  have h : dX f z = deriv f z := by
    rw [(partials hr).1, hf.hasDerivAt.complexToReal_fderiv.fderiv]
    simp
  obtain ⟨⟨h1, -⟩, h3, -⟩ := partials_parts hr
  exact ⟨h.symm, by rw [h1, h3, re_add_im, h]⟩

/-- **Only turns with a scaling** (§2.B). A shear, a mirror and a squeeze
never have the matrix of a multiplication, except for the identity and the
half-turn. -/
theorem only_turns (c : ℂ) :
    (∀ s : ℝ, turnScale c = !![1, s; 0, 1] → s = 0) ∧
    (∀ t : ℝ, turnScale c ≠
      !![Real.cos t, Real.sin t; Real.sin t, -Real.cos t]) ∧
    ∀ s : ℝ, s ≠ 0 → turnScale c = !![s, 0; 0, s⁻¹] → s = 1 ∨ s = -1 := by
  refine ⟨fun s h => ?_, fun t h => ?_, fun s hs h => ?_⟩
  · have h1 := congrFun (congrFun h 0) 1
    have h2 := congrFun (congrFun h 1) 0
    simp [turnScale] at h1 h2
    linarith
  · have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 1) 1
    have h3 := congrFun (congrFun h 0) 1
    have h4 := congrFun (congrFun h 1) 0
    simp [turnScale] at h1 h2 h3 h4
    have hc : Real.cos t = 0 := by linarith
    have hs : Real.sin t = 0 := by linarith
    have := Real.sin_sq_add_cos_sq t
    rw [hc, hs] at this
    norm_num at this
  · have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 1) 1
    simp [turnScale] at h1 h2
    have e : s = s⁻¹ := h1.symm.trans h2
    refine mul_self_eq_one_iff.mp ?_
    calc s * s = s⁻¹ * s := by rw [← e]
      _ = 1 := inv_mul_cancel₀ hs

/-- **Worked example** (§2.B): `|z|²` has a complex derivative only at `0`,
and there it is `0`. -/
theorem norm_sq (z : ℂ) :
    (DifferentiableAt ℂ (fun w : ℂ => ((normSq w : ℝ) : ℂ)) z ↔ z = 0) ∧
    HasDerivAt (fun w : ℂ => ((normSq w : ℝ) : ℂ)) 0 0 := by
  have h0 : HasDerivAt (fun w : ℂ => ((normSq w : ℝ) : ℂ)) 0 0 := by
    rw [derivative_is_limit]
    have : Tendsto (fun h : ℂ => conj h) (𝓝[≠] 0) (𝓝 0) := by
      have h1 : Tendsto (fun h : ℂ => conj h) (𝓝 0) (𝓝 (conj 0)) :=
        continuous_conj.tendsto 0
      rw [map_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    simp only [zero_add, normSq_zero, ofReal_zero, sub_zero,
      normSq_eq_conj_mul_self]
    field_simp
  refine ⟨⟨fun hd => ?_, fun h => h ▸ h0.differentiableAt⟩, h0⟩
  by_contra hz
  refine (conj_nowhere z).2 ?_
  have h1 : DifferentiableAt ℂ (fun w : ℂ => ((normSq w : ℝ) : ℂ) / w) z :=
    hd.div differentiableAt_id hz
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw
  have hw' : w ≠ 0 := hw
  rw [normSq_eq_conj_mul_self]
  field_simp

/-- **The conditions alone are not enough** (§2.B). The function `z⁵/|z|⁴`,
with the value `0` at `0`, equals `z` on both axes, so the Cauchy–Riemann
conditions hold at `0`; but on the diagonal the quotient is `-1`, and there is
no complex derivative at `0`. -/
theorem conditions_not_enough :
    let f : ℂ → ℂ := fun z => z ^ 5 / (‖z‖ : ℂ) ^ 4
    (∀ t : ℝ, f t = t ∧ f (t * I) = t * I) ∧ dX f 0 = 1 ∧ dY f 0 = I ∧
    (∀ t : ℝ, t ≠ 0 → f (t * (1 + I)) / (t * (1 + I)) = -1) ∧
    ¬ DifferentiableAt ℂ f 0 := by
  intro f
  have hn : ∀ z : ℂ, (‖z‖ : ℂ) ^ 4 = ((normSq z : ℝ) : ℂ) ^ 2 := by
    intro z
    rw [Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have ax : ∀ t : ℝ, f t = t ∧ f (t * I) = t * I := by
    intro t
    by_cases ht : t = 0
    · subst ht; simp [f]
    have hC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    constructor
    · simp only [f, hn, normSq_ofReal]
      push_cast
      field_simp
    · simp only [f, hn, normSq_mul, normSq_ofReal, normSq_I]
      push_cast
      field_simp
      exact I_pow_four
  have diag : ∀ t : ℝ, t ≠ 0 → f (t * (1 + I)) / (t * (1 + I)) = -1 := by
    intro t ht
    have hC : (t : ℂ) ≠ 0 := by exact_mod_cast ht
    have h1 : (1 + I : ℂ) ≠ 0 := by
      intro h
      have := congrArg re h
      simp at this
    have e : normSq (1 + I) = 2 := by simp [normSq_apply]; norm_num
    simp only [f, hn, normSq_mul, normSq_ofReal, e]
    have h4 : (1 + I : ℂ) ^ 4 = -4 := by
      have : (1 + I : ℂ) ^ 2 = 2 * I := by linear_combination I_sq
      calc (1 + I : ℂ) ^ 4 = ((1 + I) ^ 2) ^ 2 := by ring
        _ = -4 := by rw [this]; linear_combination 4 * I_sq
    push_cast
    field_simp
    linear_combination h4
  have dx : dX f 0 = 1 := by
    have : (fun t : ℝ => f (0 + t)) = fun t : ℝ => (t : ℂ) := by
      funext t; rw [zero_add, (ax t).1]
    rw [dX, this]
    exact (ofRealCLM.hasDerivAt (x := (0:ℝ))).deriv.trans (by simp)
  have dy : dY f 0 = I := by
    have : (fun t : ℝ => f (0 + t * I)) = fun t : ℝ => (t : ℂ) * I := by
      funext t; rw [zero_add, (ax t).2]
    rw [dY, this]
    exact ((ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const I).deriv.trans
      (by simp)
  refine ⟨ax, dx, dy, diag, fun hd => ?_⟩
  have hv : deriv f 0 = 1 := (derivative_value hd).1.trans dx
  have hl := (derivative_is_limit _ _ _).mp hd.hasDerivAt
  rw [hv] at hl
  have h1I : (1 + I : ℂ) ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
  have hr := line_tendsto h1I
  have h1 := (hl.comp hr).congr' (f₂ := fun _ => (-1 : ℂ)) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have f0 : f 0 = 0 := by simp [f]
    simp only [Function.comp_apply, zero_add, f0, sub_zero]
    exact diag t ht)
  have e := tendsto_nhds_unique h1 tendsto_const_nhds
  norm_num at e

/-- **The trace is the divergence** (§2.C). Read `f` as a field of velocities.
If it has the complex derivative `c` at `z`, its divergence there is `2 Re c`;
as a map it multiplies areas near `z` by the determinant `|c|²`. -/
theorem trace_is_divergence {f : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt f c z) :
    IntroDifferential.divergence f z = 2 * c.re ∧
    (fderiv ℝ f z).det = ‖c‖ ^ 2 := by
  have hf := h.complexToReal_fderiv.fderiv
  have e : ((fderiv ℝ f z : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      Algebra.lmul ℝ ℂ c := by
    rw [hf]
    ext
    simp
  constructor
  · rw [IntroDifferential.divergence, e, ← Algebra.trace_apply,
      Algebra.trace_complex_apply]
  · rw [ContinuousLinearMap.det, e, ← Algebra.norm_apply,
      Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

/-- **The rate of the lengths and the speed of the turning** (§2.C). If `δ`
moves with the velocity `c δ`, the logarithm of `δ(s)/δ(t)` has at `s = t` the
derivative `c`. Its real part `Re c` is the rate at which the length grows,
its imaginary part `Im c` the speed at which `δ` turns. -/
theorem rate_and_turning {δ : ℝ → ℂ} {c : ℂ} {t : ℝ} (h0 : δ t ≠ 0)
    (h : HasDerivAt δ (c * δ t) t) :
    HasDerivAt (fun s => log (δ s / δ t)) c t ∧
    HasDerivAt (fun s => Real.log (‖δ s‖ / ‖δ t‖)) c.re t ∧
    HasDerivAt (fun s => arg (δ s / δ t)) c.im t := by
  have h1 : HasDerivAt (fun s => δ s / δ t) c t := by
    have := h.div_const (δ t)
    rwa [mul_div_assoc, div_self h0, mul_one] at this
  have h2 : HasDerivAt (fun s => log (δ s / δ t)) c t := by
    have := h1.clog_real (by rw [div_self h0]; exact one_mem_slitPlane)
    rwa [div_self h0, div_one] at this
  have h3 : HasDerivAt (fun s => reCLM (log (δ s / δ t))) (reCLM c) t :=
    reCLM.hasFDerivAt.comp_hasDerivAt t h2
  have h4 : HasDerivAt (fun s => imCLM (log (δ s / δ t))) (imCLM c) t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t h2
  refine ⟨h2, ?_, ?_⟩
  · simpa only [reCLM_apply, log_re, norm_div] using h3
  · simpa only [imCLM_apply, log_im] using h4

/-- **Worked example** (§2.C): the spiral `ż = cz`. The solution is `e^{ct}
z₀`; lengths are multiplied by `e^{t Re c}` and areas, by the determinant, by
`e^{t · 2 Re c}`. For `c = -1/10 + i` one turn, `t = 2π`, gives the factors
`0.5335` and `0.2846`. -/
theorem spiral (c z₀ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (c * s) * z₀) (c * (exp (c * t) * z₀)) t ∧
    ‖exp (c * t)‖ = Real.exp (c.re * t) ∧
    (turnScale (exp (c * t))).det = Real.exp ((turnScale c).trace * t) ∧
    (0.5334 < Real.exp (-(1 / 10) * (2 * Real.pi)) ∧
      Real.exp (-(1 / 10) * (2 * Real.pi)) < 0.5336) ∧
    0.2845 < Real.exp (2 * -(1 / 10) * (2 * Real.pi)) ∧
      Real.exp (2 * -(1 / 10) * (2 * Real.pi)) < 0.2847 := by
  have hn : ‖exp (c * t)‖ = Real.exp (c.re * t) := by
    rw [norm_exp]; simp
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have up : Real.exp (0.62832 : ℝ) < 1.8746 := by
    refine lt_of_le_of_lt (Real.exp_bound' (x := 0.62832) (by norm_num)
      (by norm_num) (n := 7) (by norm_num)) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have dn : (1.8744 : ℝ) < Real.exp 0.62831 := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (x := 0.62831)
      (by norm_num) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have e : Real.exp (-(1 / 10) * (2 * Real.pi)) =
      (Real.exp (Real.pi / 5))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  have l1 : Real.exp (Real.pi / 5) < 1.8746 :=
    (Real.exp_lt_exp.mpr (by linarith)).trans up
  have l2 : 1.8744 < Real.exp (Real.pi / 5) :=
    dn.trans (Real.exp_lt_exp.mpr (by linarith))
  have lo : (0.53344 : ℝ) < (Real.exp (Real.pi / 5))⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    exact l1.trans (by norm_num)
  have hi : (Real.exp (Real.pi / 5))⁻¹ < 0.53351 := by
    rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    exact lt_trans (by norm_num) l2
  have sq : Real.exp (2 * -(1 / 10) * (2 * Real.pi)) =
      (Real.exp (Real.pi / 5))⁻¹ ^ 2 := by
    rw [← e, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
  refine ⟨?_, hn, ?_, ⟨by rw [e]; linarith, by rw [e]; linarith⟩, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 := (h1.cexp).mul_const z₀
    convert h2 using 1
    ring
  · rw [(turn_and_scale _ 0).2.2.1, (turn_and_scale c 0).2.2.2, hn,
      ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  · rw [sq]; nlinarith
  · rw [sq]; nlinarith

/-! ## Angles are kept -/

/-- **The angle between two curves is kept** (§3.A). Two curves pass through
`z` with the velocities `p` and `q`. If `f' = c ≠ 0` at `z`, the images have
the velocities `cp` and `cq`, and the quotient, whose argument is the angle
from the first to the second, is the same. -/
theorem angle_kept {f : ℂ → ℂ} {c z p q : ℂ} (hf : HasDerivAt f c z)
    (hc : c ≠ 0) {γ₁ γ₂ : ℝ → ℂ} (h₁ : HasDerivAt γ₁ p 0)
    (h₂ : HasDerivAt γ₂ q 0) (e₁ : γ₁ 0 = z) (e₂ : γ₂ 0 = z) :
    HasDerivAt (fun t => f (γ₁ t)) (c * p) 0 ∧
    HasDerivAt (fun t => f (γ₂ t)) (c * q) 0 ∧
    c * q / (c * p) = q / p := by
  refine ⟨?_, ?_, mul_div_mul_left q p hc⟩
  · exact HasDerivAt.comp (0:ℝ) (e₁ ▸ hf) h₁
  · exact HasDerivAt.comp (0:ℝ) (e₂ ▸ hf) h₂

private theorem inner_eq (p q : ℂ) : ⟪p, q⟫ = (conj p * q).re := by
  simp [Complex.inner, mul_comm]

/-- **Right angles are enough** (§3.A). Let `f` be differentiable at `z` as a
map of the plane. Its differential sends perpendicular vectors to
perpendicular vectors exactly when `f` or `f̄`, the function followed by the
mirror, has a complex derivative at `z`. -/
theorem conformal_iff {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    (∀ p q : ℂ, ⟪p, q⟫ = 0 → ⟪fderiv ℝ f z p, fderiv ℝ f z q⟫ = 0) ↔
      DifferentiableAt ℂ f z ∨
        DifferentiableAt ℂ (fun w => conj (f w)) z := by
  have hcf : HasFDerivAt (fun w => conj (f w))
      ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z :=
    (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hf.hasFDerivAt
  constructor
  · intro H
    set L := fderiv ℝ f z with hL
    have h1 : ⟪L 1, L I⟫ = 0 := H 1 I (by simp)
    have h2 : ⟪L (1 + I), L (1 - I)⟫ = 0 := H _ _ (by simp)
    rw [map_add, map_sub] at h2
    generalize hp : L 1 = p at h1 h2
    generalize hq : L I = q at h1 h2
    rw [inner_eq] at h1 h2
    simp only [mul_re, conj_re, conj_im, add_re, add_im, sub_re,
      sub_im] at h1 h2
    have e1 : p.re * q.re + p.im * q.im = 0 := by linarith
    have e2 : p.re ^ 2 + p.im ^ 2 = q.re ^ 2 + q.im ^ 2 := by nlinarith
    have e3 : (q.re + p.im) * (q.re - p.im) = 0 ∧
        (q.im - p.re) * (q.im + p.re) = 0 := by
      have k1 : (q.re ^ 2 - p.im ^ 2) * (p.re ^ 2 + p.im ^ 2) = 0 := by
        linear_combination (p.re * q.re - p.im * q.im) * e1 - p.im ^ 2 * e2
      have k2 : (q.im ^ 2 - p.re ^ 2) * (p.re ^ 2 + p.im ^ 2) = 0 := by
        linear_combination (p.im * q.im - p.re * q.re) * e1 - p.re ^ 2 * e2
      by_cases h0 : p.re ^ 2 + p.im ^ 2 = 0
      · have a1 : p.re = 0 := by nlinarith [sq_nonneg p.re, sq_nonneg p.im]
        have a2 : p.im = 0 := by nlinarith [sq_nonneg p.re, sq_nonneg p.im]
        rw [h0] at e2
        have a3 : q.re = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.im]
        have a4 : q.im = 0 := by nlinarith [sq_nonneg q.re, sq_nonneg q.im]
        rw [a1, a2, a3, a4]
        norm_num
      · have b1 := (mul_eq_zero.mp k1).resolve_right h0
        have b2 := (mul_eq_zero.mp k2).resolve_right h0
        exact ⟨by linear_combination b1, by linear_combination b2⟩
    have e4 : q = I * p ∨ q = -(I * p) := by
      have : (q - I * p) * (q + I * p) = 0 := by
        have hq2 : q.re ^ 2 = p.im ^ 2 := by linear_combination e3.1
        have hq3 : q.im ^ 2 = p.re ^ 2 := by linear_combination e3.2
        have hx : q.re * q.im = -(p.re * p.im) := by
          by_cases h0 : p.re * p.im = 0
          · rcases mul_eq_zero.mp h0 with h | h
            · rw [h] at hq3 ⊢
              have : q.im = 0 := by nlinarith [sq_nonneg q.im]
              rw [this]; ring
            · rw [h] at hq2 ⊢
              have : q.re = 0 := by nlinarith [sq_nonneg q.re]
              rw [this]; ring
          · apply mul_left_cancel₀ h0
            linear_combination (p.im * q.im) * e1 - p.im ^ 2 * hq3
        apply Complex.ext <;> simp only [mul_re, mul_im, sub_re, sub_im,
          add_re, add_im, I_re, I_im, zero_re, zero_im]
        · linear_combination hq2 - hq3
        · linear_combination 2 * hx
      rcases mul_eq_zero.mp this with h | h
      · exact .inl (sub_eq_zero.mp h)
      · exact .inr (eq_neg_of_add_eq_zero_left h)
    rcases e4 with h | h
    · refine .inl ((cauchy_riemann hf).out 1 2 |>.mpr ?_)
      rw [(partials hf).1, (partials hf).2, ← hL, hp, hq, h]
    · refine .inr ((cauchy_riemann hcf.differentiableAt).out 1 2 |>.mpr ?_)
      rw [(partials hcf.differentiableAt).1, (partials
        hcf.differentiableAt).2, hcf.fderiv]
      change conj (L I) = I * conj (L 1)
      rw [hp, hq, h]
      simp
  · rintro (h | h) p q hpq
    · rw [h.hasDerivAt.complexToReal_fderiv.fderiv, inner_eq]
      rw [inner_eq] at hpq
      have hv : ∀ v, (deriv f z • (1 : ℂ →L[ℝ] ℂ)) v = deriv f z * v :=
        fun v => by simp
      rw [hv, hv, map_mul]
      have : conj (deriv f z) * conj p * (deriv f z * q) =
          ((normSq (deriv f z) : ℝ) : ℂ) * (conj p * q) := by
        rw [normSq_eq_conj_mul_self]; ring
      rw [this, re_ofReal_mul, hpq, mul_zero]
    · set c := deriv (fun w => conj (f w)) z
      have hc := h.hasDerivAt.complexToReal_fderiv.unique hcf
      have hv : ∀ v, fderiv ℝ f z v = conj (c * v) := by
        intro v
        have := congrArg (fun M : ℂ →L[ℝ] ℂ => conj (M v)) hc
        simpa using this.symm
      rw [inner_eq] at hpq ⊢
      rw [hv, hv, conj_conj, map_mul]
      have : c * p * (conj c * conj q) =
          ((normSq c : ℝ) : ℂ) * conj (conj p * q) := by
        rw [normSq_eq_conj_mul_self, map_mul, conj_conj]; ring
      rw [this, re_ofReal_mul, conj_re, hpq, mul_zero]

/-- **The square of a grid** (§3.B). Under `z ↦ z²` the line `x = a`, `a ≠ 0`,
goes onto the parabola `u = a² - v²/(4a²)` and the line `y = a` onto the
parabola `u = v²/(4a²) - a²`. Both have the focus `0`: the distance from `0`
equals the distance from the directrix `u = ± 2a²`. -/
theorem square_grid {a : ℝ} (ha : a ≠ 0) :
    (range fun y : ℝ => ((a : ℂ) + y * I) ^ 2) =
      {w | w.re = a ^ 2 - w.im ^ 2 / (4 * a ^ 2)} ∧
    (range fun x : ℝ => ((x : ℂ) + a * I) ^ 2) =
      {w | w.re = w.im ^ 2 / (4 * a ^ 2) - a ^ 2} ∧
    (∀ w : ℂ, w.re = a ^ 2 - w.im ^ 2 / (4 * a ^ 2) →
      ‖w‖ = 2 * a ^ 2 - w.re) ∧
    ∀ w : ℂ, w.re = w.im ^ 2 / (4 * a ^ 2) - a ^ 2 →
      ‖w‖ = w.re - -(2 * a ^ 2) := by
  have hn : ∀ w : ℂ, ‖w‖ = √(w.re ^ 2 + w.im ^ 2) := by
    intro w
    rw [← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq,
      normSq_apply]
    congr 1; ring
  have hsq : 0 < a ^ 2 := by positivity
  refine ⟨?_, ?_, fun w hw => ?_, fun w hw => ?_⟩
  · ext w
    simp only [mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      simp only [pow_two, mul_re, mul_im, add_re, add_im, ofReal_re,
        ofReal_im, I_re, I_im]
      field_simp
      ring
    · intro hw
      refine ⟨w.im / (2 * a), Complex.ext ?_ ?_⟩
      · rw [hw]
        simp only [pow_two, mul_re, mul_im, add_re, add_im, ofReal_re,
          ofReal_im, I_re, I_im]
        field_simp
        ring
      · simp only [pow_two, mul_re, mul_im, add_re, add_im, ofReal_re,
          ofReal_im, I_re, I_im]
        field_simp
        ring
  · ext w
    simp only [mem_range, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, rfl⟩
      simp only [pow_two, mul_re, mul_im, add_re, add_im, ofReal_re,
        ofReal_im, I_re, I_im]
      field_simp
      ring
    · intro hw
      refine ⟨w.im / (2 * a), Complex.ext ?_ ?_⟩
      · rw [hw]
        simp only [pow_two, mul_re, mul_im, add_re, add_im, ofReal_re,
          ofReal_im, I_re, I_im]
        field_simp
        ring
      · simp only [pow_two, mul_re, mul_im, add_re, add_im, ofReal_re,
          ofReal_im, I_re, I_im]
        field_simp
        ring
  · have h1 : 0 ≤ w.im ^ 2 / (4 * a ^ 2) := by positivity
    have h2 : w.im ^ 2 = 4 * a ^ 2 * (a ^ 2 - w.re) := by
      rw [hw]; field_simp; ring
    rw [hn, h2, show w.re ^ 2 + 4 * a ^ 2 * (a ^ 2 - w.re) =
      (2 * a ^ 2 - w.re) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  · have h1 : 0 ≤ w.im ^ 2 / (4 * a ^ 2) := by positivity
    have h2 : w.im ^ 2 = 4 * a ^ 2 * (a ^ 2 + w.re) := by
      rw [hw]; field_simp; ring
    rw [hn, h2, show w.re ^ 2 + 4 * a ^ 2 * (a ^ 2 + w.re) =
      (w.re - -(2 * a ^ 2)) ^ 2 by ring, Real.sqrt_sq (by linarith)]

/-- **The reciprocal of a grid** (§3.B). Under `z ↦ 1/z` the line `x = a`, `a
≠ 0`, goes onto the circle through `0` with the centre `1/(2a)`, and the line
`y = a` onto the circle through `0` with the centre `-i/(2a)`; only the point
`0` itself is not reached. -/
theorem reciprocal_grid {a : ℝ} (ha : a ≠ 0) :
    (range fun y : ℝ => ((a : ℂ) + y * I)⁻¹) =
      {w : ℂ | ‖w - 1 / (2 * a)‖ = 1 / (2 * |a|)} \ {0} ∧
    (range fun x : ℝ => ((x : ℂ) + a * I)⁻¹) =
      {w : ℂ | ‖w - -(I / (2 * a))‖ = 1 / (2 * |a|)} \ {0} := by
  have hC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have key : ∀ (w c : ℂ), normSq c = 1 / (4 * a ^ 2) →
      (‖w - c‖ = 1 / (2 * |a|) ↔ normSq w = 2 * (w * conj c).re) := by
    intro w c hc
    have h1 : (1 / (2 * |a|) : ℝ) = √(1 / (4 * a ^ 2)) := by
      rw [show (1 / (4 * a ^ 2) : ℝ) = (1 / (2 * |a|)) ^ 2 by
        rw [div_pow, mul_pow, sq_abs]; norm_num, Real.sqrt_sq (by positivity)]
    rw [h1, ← Real.sqrt_sq (norm_nonneg (w - c)),
      Real.sqrt_inj (by positivity) (by positivity),
      ← Complex.normSq_eq_norm_sq, normSq_sub, hc]
    constructor <;> intro H <;> linarith
  have c1 : normSq (1 / (2 * a) : ℂ) = 1 / (4 * a ^ 2) := by
    rw [show (1 / (2 * a) : ℂ) = ((1 / (2 * a) : ℝ) : ℂ) by push_cast; rfl,
      normSq_ofReal]
    field_simp
    norm_num
  have c2 : normSq (-(I / (2 * a)) : ℂ) = 1 / (4 * a ^ 2) := by
    rw [normSq_neg, show (I / (2 * a) : ℂ) = I * (1 / (2 * a)) by ring,
      normSq_mul, normSq_I, one_mul, c1]
  constructor
  · ext w
    simp only [mem_range, Set.mem_sdiff, Set.mem_ofPred_eq, mem_singleton_iff]
    rw [key w _ c1]
    have hr : (w * conj (1 / (2 * a) : ℂ)).re = w.re / (2 * a) := by
      rw [show (1 / (2 * a) : ℂ) = ((1 / (2 * a) : ℝ) : ℂ) by push_cast; rfl,
        conj_ofReal, mul_comm, re_ofReal_mul]
      ring
    rw [hr]
    constructor
    · rintro ⟨y, rfl⟩
      have h0 : (a : ℂ) + y * I ≠ 0 := by
        intro h
        have := congrArg re h
        simp at this
        exact ha this
      refine ⟨?_, inv_ne_zero h0⟩
      have hn : normSq ((a : ℂ) + y * I) ≠ 0 := by simpa using h0
      have hre : ((a : ℂ) + y * I).re = a := by simp
      rw [normSq_inv, inv_re, hre]
      field_simp
    · rintro ⟨h, hw⟩
      have hn : normSq w ≠ 0 := by simpa using hw
      refine ⟨(w⁻¹).im, ?_⟩
      have : (a : ℂ) + (w⁻¹).im * I = w⁻¹ := by
        have hre : (w⁻¹).re = a := by
          rw [inv_re, h]
          have hwr : w.re ≠ 0 := by
            intro h3
            rw [h3] at h
            simp at h
            exact hw h
          field_simp
        rw [← hre, re_add_im]
      rw [this, inv_inv]
  · ext w
    simp only [mem_range, Set.mem_sdiff, Set.mem_ofPred_eq, mem_singleton_iff]
    rw [key w _ c2]
    have hr : (w * conj (-(I / (2 * a)) : ℂ)).re = -w.im / (2 * a) := by
      rw [show (-(I / (2 * a)) : ℂ) = ((-(1 / (2 * a)) : ℝ) : ℂ) * I by
        push_cast; ring, map_mul, conj_ofReal, conj_I]
      simp [mul_re, mul_im]
      field_simp
    rw [hr]
    constructor
    · rintro ⟨x, rfl⟩
      have h0 : (x : ℂ) + a * I ≠ 0 := by
        intro h
        have := congrArg im h
        simp at this
        exact ha this
      refine ⟨?_, inv_ne_zero h0⟩
      have hn : normSq ((x : ℂ) + a * I) ≠ 0 := by simpa using h0
      have him : ((x : ℂ) + a * I).im = a := by simp
      rw [normSq_inv, inv_im, him]
      field_simp
    · rintro ⟨h, hw⟩
      have hn : normSq w ≠ 0 := by simpa using hw
      refine ⟨(w⁻¹).re, ?_⟩
      have : ((w⁻¹).re : ℂ) + a * I = w⁻¹ := by
        have him : (w⁻¹).im = a := by
          rw [inv_im, h]
          have hwr : w.im ≠ 0 := by
            intro h3
            rw [h3] at h
            simp at h
            exact hw h
          field_simp
        rw [← him, re_add_im]
      rw [this, inv_inv]

/-- **Worked example** (§3.B): the lines `x = 1` and `y = 1` cross at `1 + i`.
Their images are the circles of the radius `1/2` about `1/2` and `-i/2`; they
meet at `(1 - i)/2`, where their radii are perpendicular. -/
theorem reciprocal_example :
    (1 + I)⁻¹ = (1 - I) / 2 ∧ ‖(1 - I) / 2 - 1 / 2‖ = 1 / 2 ∧
    ‖(1 - I) / 2 - -(I / 2)‖ = 1 / 2 ∧
    ⟪(1 - I) / 2 - 1 / 2, (1 - I) / 2 - -(I / 2)⟫ = 0 := by
  have h1 : (1 - I) / 2 - 1 / 2 = -(I / 2) := by ring
  have h2 : (1 - I) / 2 - -(I / 2) = 1 / 2 := by ring
  have hz : (1 + I : ℂ) ≠ 0 := by
    intro h
    have := congrArg re h
    simp at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inv_eq_iff_eq_inv, inv_div, eq_div_iff]
    · linear_combination -I_sq
    · intro h
      have := congrArg re h
      simp at this
  · rw [h1]; simp
  · rw [h2]; simp
  · have : conj (-(I / 2) : ℂ) * (1 / 2) = (1 / 4 : ℝ) * I := by
      simp only [map_neg, map_div₀, conj_I, map_ofNat]
      push_cast
      ring
    rw [h1, h2, inner_eq, this]
    simp

/-- **The inverse function** (§3.C). If `f` is holomorphic near `z` and
`f'(z) ≠ 0`, then `f` has near `z` an inverse function `g`, and `g` has at
`f(z)` the derivative `1/f'(z)`. -/
theorem inverse_derivative {f : ℂ → ℂ} {z : ℂ}
    (hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w) (h0 : deriv f z ≠ 0) :
    ∃ g : ℂ → ℂ, (∀ᶠ w in 𝓝 z, g (f w) = w) ∧
      (∀ᶠ w in 𝓝 (f z), f (g w) = w) ∧
      HasDerivAt g (deriv f z)⁻¹ (f z) := by
  obtain ⟨U, hU, hUo, hz⟩ := eventually_nhds_iff.mp hf
  have ha : AnalyticAt ℂ f z :=
    DifferentiableOn.analyticAt (s := U)
      (fun w hw => (hU w hw).differentiableWithinAt) (hUo.mem_nhds hz)
  have hs := ha.hasStrictDerivAt
  exact ⟨hs.localInverse f _ z h0, hs.eventually_left_inverse h0,
    hs.eventually_right_inverse h0, (hs.to_localInverse h0).hasDerivAt⟩

/-- **The logarithm and the square root** (§3.C): outside the cut, the
negative real axis with `0`, the principal value of the logarithm has the
derivative `1/z`, and `√z = e^{(Log z)/2}` has the derivative `1/(2√z)`. -/
theorem log_derivative {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt log z⁻¹ z ∧ exp (log z / 2) ^ 2 = z ∧
    HasDerivAt (fun w => exp (log w / 2)) (1 / (2 * exp (log z / 2))) z := by
  have h0 : z ≠ 0 := slitPlane_ne_zero hz
  have h1 := hasDerivAt_log hz
  have h2 : exp (log z / 2) ^ 2 = z := by
    rw [← exp_natCast_mul]
    push_cast
    rw [mul_div_cancel₀ _ two_ne_zero, exp_log h0]
  refine ⟨h1, h2, ?_⟩
  have h3 := (h1.div_const 2).cexp
  convert h3 using 1
  have h4 := exp_ne_zero (log z / 2)
  field_simp
  exact h2.symm


/-! ## Harmonic functions -/

section Harmonic

open InnerProductSpace Laplacian Gradient

/-- **The Laplacian in coordinates** (§4.A): for a function with continuous
second derivatives `Δu = ∂²u/∂x² + ∂²u/∂y²`. -/
theorem laplacian_xy {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    Δ u z = dX (dX u) z + dY (dY u) z := by
  have h1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u w := by
    filter_upwards [hu.eventually (by simp)] with w hw
    exact hw.differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hX : dX (dX u) z = fderiv ℝ (fderiv ℝ u) z 1 1 := by
    have e : dX u =ᶠ[𝓝 z] fun w => fderiv ℝ u w 1 :=
      h1.mono fun w hw => (partials hw).1
    have h3 : HasFDerivAt (fun w => fderiv ℝ u w 1)
        ((fderiv ℝ (fderiv ℝ u) z).flip 1) z := by
      simpa using h2.hasFDerivAt.clm_apply (hasFDerivAt_const (1:ℂ) z)
    have h4 := h3.congr_of_eventuallyEq e
    rw [(partials h4.differentiableAt).1, h4.fderiv]
    rfl
  have hY : dY (dY u) z = fderiv ℝ (fderiv ℝ u) z I I := by
    have e : dY u =ᶠ[𝓝 z] fun w => fderiv ℝ u w I :=
      h1.mono fun w hw => (partials hw).2
    have h3 : HasFDerivAt (fun w => fderiv ℝ u w I)
        ((fderiv ℝ (fderiv ℝ u) z).flip I) z := by
      simpa using h2.hasFDerivAt.clm_apply (hasFDerivAt_const I z)
    have h4 := h3.congr_of_eventuallyEq e
    rw [(partials h4.differentiableAt).2, h4.fderiv]
    rfl
  rw [hX, hY, laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

/-- **Both halves are harmonic** (§4.A). If `f` is holomorphic on an open set,
its real and its imaginary part have the Laplacian `0` there. -/
theorem re_im_harmonic {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HarmonicAt (fun w => (f w).re) z ∧ HarmonicAt (fun w => (f w).im) z ∧
    Δ (fun w => (f w).re) z = 0 ∧ Δ (fun w => (f w).im) z = 0 := by
  have ha : AnalyticAt ℂ f z := hf.analyticAt (hU.mem_nhds hz)
  exact ⟨ha.harmonicAt_re, ha.harmonicAt_im,
    ha.harmonicAt_re.2.self_of_nhds, ha.harmonicAt_im.2.self_of_nhds⟩

private theorem toDual_eq (a v : ℂ) : toDual ℝ ℂ a v = (conj a * v).re := by
  rw [toDual_apply_apply, inner_eq]

/-- **The two gradients** (§4.A): `∇u` is the mirror image of `f'`, and `∇v`
is `∇u` turned by a right angle. So the gradients are perpendicular and both
have the length `|f'|`. -/
theorem gradients {f : ℂ → ℂ} {c z : ℂ} (h : HasDerivAt f c z) :
    HasGradientAt (fun w => (f w).re) (conj c) z ∧
    HasGradientAt (fun w => (f w).im) (I * conj c) z ∧
    ⟪conj c, I * conj c⟫ = 0 ∧ ‖conj c‖ = ‖c‖ ∧ ‖I * conj c‖ = ‖c‖ := by
  have hv : ∀ v, (c • (1 : ℂ →L[ℝ] ℂ)) v = c * v := fun v => by simp
  refine ⟨?_, ?_, ?_, by simp, by simp⟩
  · rw [hasGradientAt_iff_hasFDerivAt]
    refine (reCLM.hasFDerivAt.comp z h.complexToReal_fderiv).congr_fderiv ?_
    ext v
    rw [toDual_eq, conj_conj]
    change ((c • (1 : ℂ →L[ℝ] ℂ)) v).re = _
    rw [hv]
  · rw [hasGradientAt_iff_hasFDerivAt]
    refine (imCLM.hasFDerivAt.comp z h.complexToReal_fderiv).congr_fderiv ?_
    ext v
    rw [toDual_eq, map_mul, conj_conj, conj_I]
    change ((c • (1 : ℂ →L[ℝ] ℂ)) v).im = _
    rw [hv]
    simp [mul_re, mul_im]
  · rw [inner_eq, conj_conj, show c * (I * conj c) = (c * conj c) * I by ring,
      mul_conj, re_ofReal_mul, I_re, mul_zero]

/-- **Worked example** (§4.A): `z² = (x² - y²) + 2xy i` and
`z³ = (x³ - 3xy²) + (3x²y - y³) i`. -/
theorem conjugate_examples (x y : ℝ) :
    ((x : ℂ) + y * I) ^ 2 = (x ^ 2 - y ^ 2 : ℝ) + (2 * x * y : ℝ) * I ∧
    ((x : ℂ) + y * I) ^ 3 =
      (x ^ 3 - 3 * x * y ^ 2 : ℝ) + (3 * x ^ 2 * y - y ^ 3 : ℝ) * I := by
  constructor
  · push_cast
    linear_combination (y : ℂ) ^ 2 * I_sq
  · push_cast
    linear_combination (3 * (x : ℂ) * y ^ 2 + y ^ 3 * I) * I_sq

/-- The paraboloid `x² + y²` has the Laplacian `4`, so on no open set is it
the real part of a holomorphic function (§4.A). -/
theorem no_conjugate_paraboloid :
    (∀ z : ℂ, Δ (fun w : ℂ => ‖w‖ ^ 2) z = 4) ∧
    ∀ U : Set ℂ, IsOpen U → U.Nonempty → ¬ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f U ∧ ∀ w ∈ U, (f w).re = ‖w‖ ^ 2 := by
  have h4 : ∀ z : ℂ, Δ (fun w : ℂ => ‖w‖ ^ 2) z = 4 := by
    intro z
    have hc : ContDiffAt ℝ 2 (fun w : ℂ => ‖w‖ ^ 2) z :=
      (contDiff_norm_sq ℝ).contDiffAt
    have hs : ∀ w : ℂ, ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := fun w => by
      rw [← normSq_eq_norm_sq, normSq_apply]
    have e1 : dX (fun w : ℂ => ‖w‖ ^ 2) = fun w => 2 * w.re := by
      funext w
      have h : HasDerivAt (fun t : ℝ => (w.re + t) * (w.re + t) + w.im * w.im)
          (2 * w.re) 0 := by
        have h1 := (hasDerivAt_id (0:ℝ)).const_add w.re
        refine ((h1.mul h1).add_const _).congr_deriv ?_
        simp; ring
      unfold dX
      rw [← h.deriv]
      congr 1
      funext t
      change ‖w + (t : ℂ)‖ ^ 2 = _
      rw [hs]; simp
    have e2 : dY (fun w : ℂ => ‖w‖ ^ 2) = fun w => 2 * w.im := by
      funext w
      have h : HasDerivAt (fun t : ℝ => w.re * w.re + (w.im + t) * (w.im + t))
          (2 * w.im) 0 := by
        have h1 := (hasDerivAt_id (0:ℝ)).const_add w.im
        refine ((h1.mul h1).const_add _).congr_deriv ?_
        simp; ring
      unfold dY
      rw [← h.deriv]
      congr 1
      funext t
      change ‖w + (t : ℂ) * I‖ ^ 2 = _
      rw [hs]; simp
    have e3 : dX (fun w : ℂ => 2 * w.re) z = 2 := by
      have h : HasDerivAt (fun t : ℝ => 2 * (z.re + t)) 2 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).const_add z.re).const_mul 2
      unfold dX
      rw [← h.deriv]
      congr 1
      funext t
      simp
    have e4 : dY (fun w : ℂ => 2 * w.im) z = 2 := by
      have h : HasDerivAt (fun t : ℝ => 2 * (z.im + t)) 2 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).const_add z.im).const_mul 2
      unfold dY
      rw [← h.deriv]
      congr 1
      funext t
      simp
    rw [laplacian_xy hc, e1, e2, e3, e4]
    norm_num
  refine ⟨h4, ?_⟩
  rintro U hU ⟨z, hz⟩ ⟨f, hf, h⟩
  have h1 := (re_im_harmonic hU hf hz).2.2.1
  have h2 : (fun w => (f w).re) =ᶠ[𝓝 z] fun w : ℂ => ‖w‖ ^ 2 :=
    eventually_of_mem (hU.mem_nhds hz) h
  have h3 := (laplacian_congr_nhds h2).self_of_nhds
  rw [h1, h4] at h3
  norm_num at h3

/-- **When a conjugate exists** (§4.B). A harmonic function `u` on an open
convex set is the real part of a holomorphic function `f`, and `f' = ∂u/∂x - i
∂u/∂y`. The imaginary part is a potential of the gradient of `u` turned by a
right angle. -/
theorem conjugate_exists {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u U) :
    ∃ f : ℂ → ℂ, (∀ z ∈ U, (f z).re = u z) ∧
      ∀ z ∈ U, HasDerivAt f (dX u z - I * dY u z) z := by
  set g : ℂ → ℂ := fun z => fderiv ℝ u z 1 - I * fderiv ℝ u z I with hg
  have hgd : ∀ z ∈ U, DifferentiableAt ℂ g z := fun z hz =>
    HarmonicAt.differentiableAt_complex_partial (hu z hz)
  have hdu : ∀ z ∈ U, DifferentiableAt ℝ u z := fun z hz =>
    (hu z hz).1.differentiableAt (by norm_num)
  have hF : ∀ z ∈ U, HasFDerivAt (fun w => I * conj (g w))
      (I • (conjCLE : ℂ →L[ℝ] ℂ).comp (deriv g z • (1 : ℂ →L[ℝ] ℂ))) z := by
    intro z hz
    exact ((conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z
      (hgd z hz).hasDerivAt.complexToReal_fderiv).const_mul I
  obtain ⟨v, hv⟩ := IntroStokes.test_sufficient hU hc
    (F := fun w => I * conj (g w))
    (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
    (fun z hz a b => by
      rw [(hF z hz).fderiv]
      have e : ∀ a : ℂ, (I • (conjCLE : ℂ →L[ℝ] ℂ).comp
          (deriv g z • (1 : ℂ →L[ℝ] ℂ))) a = I * conj (deriv g z * a) := by
        intro a; simp
      rw [e, e, inner_eq, inner_eq]
      congr 1
      simp only [map_mul, conj_conj, conj_I]
      ring)
  refine ⟨fun z => u z + v z * I, fun z _ => by simp, fun z hz => ?_⟩
  have h1 : HasFDerivAt (fun w => (u w : ℂ))
      (ofRealCLM.comp (fderiv ℝ u z)) z :=
    ofRealCLM.hasFDerivAt.comp z (hdu z hz).hasFDerivAt
  have h2 : HasFDerivAt (fun w => (v w : ℂ) * I)
      ((ofRealCLM.comp (toDual ℝ ℂ (I * conj (g z)))).smulRight I) z :=
    (ofRealCLM.hasFDerivAt.comp z (hv z hz)).mul_const' I
  rw [(partials (hdu z hz)).1, (partials (hdu z hz)).2]
  change HasDerivAt _ (g z) z
  rw [hasDerivAt_iff_hasFDerivAt]
  refine hasFDerivAt_of_restrictScalars ℝ (h1.add h2) ?_
  ext v
  have hL : fderiv ℝ u z v =
      v.re * fderiv ℝ u z 1 + v.im * fderiv ℝ u z I := by
    have e : v = v.re • (1:ℂ) + v.im • I := by simp
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change v * g z =
    ((fderiv ℝ u z v : ℝ) : ℂ) + ((toDual ℝ ℂ (I * conj (g z)) v : ℝ) : ℂ) * I
  rw [toDual_eq, hL]
  apply Complex.ext <;> simp [hg, mul_re, mul_im]
  ring

/-- **The conjugate is unique up to a constant** (§4.B). Two holomorphic
functions on a connected open set with the same real part differ by an
imaginary constant. -/
theorem conjugate_unique {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (h : ∀ z ∈ U, (f z).re = (g z).re) :
    ∃ b : ℝ, ∀ z ∈ U, f z = g z + b * I := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, h₀⟩
  · exact ⟨0, fun z hz => absurd hz (notMem_empty z)⟩
  have hd : DifferentiableOn ℂ (fun z => f z - g z) U := hf.sub hg
  have h0 : ∀ z ∈ U, deriv (fun z => f z - g z) z = 0 := by
    intro z hz
    have h1 := (gradients (hd.differentiableAt (hU.mem_nhds hz)).hasDerivAt).1
    have h2 : (fun w => (f w - g w).re) =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      rw [sub_re, h w hw, sub_self]
    have h3 : HasGradientAt (fun w => (f w - g w).re) 0 z := by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]
      exact (hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq h2
    have h4 := h1.unique h3
    simpa using h4
  refine ⟨(f z₀ - g z₀).im, fun z hz => ?_⟩
  have h5 : f z - g z = f z₀ - g z₀ :=
    hU.is_const_of_deriv_eq_zero hc hd h0 hz h₀
  have h6 : f z₀ - g z₀ = ((f z₀ - g z₀).im : ℂ) * I := by
    apply Complex.ext <;> simp [h z₀ h₀]
  rw [← h6, ← h5]
  ring

/-- **The hole** (§4.B). `ln|z|` is harmonic on the plane without the origin,
but it is not there the real part of a holomorphic function: the derivative
would be `1/z`, whose integral once around `0` is `2πi` and not `0`. -/
theorem log_no_conjugate :
    HarmonicOnNhd (fun z : ℂ => Real.log ‖z‖) {0}ᶜ ∧
    ¬ ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {0}ᶜ ∧
      ∀ z ≠ 0, (f z).re = Real.log ‖z‖ := by
  refine ⟨fun z hz => analyticAt_id.harmonicAt_log_norm hz, ?_⟩
  rintro ⟨f, hf, h⟩
  have hd : ∀ z ≠ 0, HasDerivAt f z⁻¹ z := by
    intro z hz
    have hU : ({0}ᶜ : Set ℂ) ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds hz
    have h1 := (hf.differentiableAt hU).hasDerivAt
    have h2 := (gradients h1).1.gradient
    have h3 : (fun w => (f w).re) =ᶠ[𝓝 z] fun w : ℂ => Real.log ‖w‖ :=
      eventually_of_mem hU fun w hw => h w hw
    rw [h3.gradient_eq, (IntroDifferential.laplacian_potentials hz).1] at h2
    have h4 : deriv f z = z⁻¹ := by
      rw [← conj_conj (deriv f z), ← h2, inv_def, normSq_eq_norm_sq]
      simp [mul_comm]
    rwa [h4] at h1
  have h1 : (∮ z in C(0, 1), z⁻¹) = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := f)
      zero_le_one fun z hz => (hd z ?_).hasDerivWithinAt
    rintro rfl
    simp at hz
  have h2 := circleIntegral.integral_sub_center_inv (0:ℂ) one_ne_zero
  simp only [sub_zero] at h2
  rw [h1] at h2
  exact two_pi_I_ne_zero h2.symm

/-- **New coordinates** (§4.C). If `f` is holomorphic near `z` and `u` has
continuous second derivatives at `f(z)`, then
`Δ(u ∘ f)(z) = |f'(z)|² (Δu)(f(z))`. -/
theorem laplacian_conformal {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    {u : ℂ → ℝ} (hu : ContDiffAt ℝ 2 u (f z)) :
    Δ (fun w => u (f w)) z = ‖deriv f z‖ ^ 2 * Δ u (f z) := by
  set c := deriv f z with hc
  set B := fderiv ℝ (fderiv ℝ u) (f z) with hB
  have hfd : ∀ᶠ w in 𝓝 z, HasDerivAt f (deriv f w) w := by
    filter_upwards [hf.eventually_analyticAt] with w hw
    exact hw.differentiableAt.hasDerivAt
  have hud : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ u (f w) := by
    refine hf.continuousAt.eventually ?_
    filter_upwards [hu.eventually (by simp)] with w hw
    exact hw.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun w => u (f w)) =ᶠ[𝓝 z] fun w =>
      (fderiv ℝ u (f w)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv f w)) := by
    filter_upwards [hfd, hud] with w h1 h2
    refine (h2.hasFDerivAt.comp w h1.complexToReal_fderiv).fderiv.trans ?_
    ext v
    simp
  have h2 : HasFDerivAt (fderiv ℝ u) B (f z) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
  have h3 := h2.comp z hfd.self_of_nhds.complexToReal_fderiv
  have h4 : HasFDerivAt (fun w => ContinuousLinearMap.mul ℝ ℂ (deriv f w))
      ((ContinuousLinearMap.mul ℝ ℂ).comp
        (deriv (deriv f) z • (1 : ℂ →L[ℝ] ℂ))) z :=
    (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z
      hf.deriv.differentiableAt.hasDerivAt.complexToReal_fderiv
  have h5 := (h3.clm_comp h4).congr_of_eventuallyEq h1
  have h6 : ∀ a b : ℂ, fderiv ℝ (fderiv ℝ fun w => u (f w)) z a b =
      B (c * a) (c * b) +
        fderiv ℝ u (f z) (deriv (deriv f) z * a * b) := by
    intro a b
    rw [h5.fderiv]
    simp [add_comm, mul_assoc, hc]
  have h7 : ∀ a b : ℂ, B a b = a.re * (b.re * B 1 1 + b.im * B 1 I) +
      a.im * (b.re * B I 1 + b.im * B I I) := by
    intro a b
    have ea : a = a.re • (1:ℂ) + a.im • I := by simp
    have eb : ∀ L : ℂ →L[ℝ] ℝ, L b = b.re * L 1 + b.im * L I := by
      intro L
      have e : b = b.re • (1:ℂ) + b.im • I := by simp
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have e2 : B a = a.re • B 1 + a.im • B I := by
      conv_lhs => rw [ea]
      rw [map_add, map_smul, map_smul]
    rw [e2]
    change a.re * B 1 b + a.im * B I b = _
    rw [eb, eb]
  have h8 : ∀ w : ℂ → ℝ, ∀ p, Δ w p =
      fderiv ℝ (fderiv ℝ w) p 1 1 + fderiv ℝ (fderiv ℝ w) p I I := by
    intro w p
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    simp [iteratedFDeriv_two_apply]
  have h9 : deriv (deriv f) z * I * I = -(deriv (deriv f) z * 1 * 1) := by
    linear_combination deriv (deriv f) z * I_sq
  rw [h8, h8, h6, h6, h9, map_neg, h7 (c * 1), h7 (c * I),
    ← normSq_eq_norm_sq, normSq_apply]
  simp only [mul_one, mul_re, mul_im, I_re, I_im, mul_zero, zero_sub,
    add_zero]
  ring

/-- **Harmonic functions stay harmonic** (§4.C) in holomorphic coordinates. -/
theorem harmonic_comp {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) {u : ℂ → ℝ}
    (hu : HarmonicAt u (f z)) : HarmonicAt (fun w => u (f w)) z := by
  constructor
  · exact hu.1.comp z (hf.contDiffAt.restrict_scalars ℝ)
  · filter_upwards [hf.eventually_analyticAt,
      hf.continuousAt.eventually hu.eventually] with w h1 h2
    rw [laplacian_conformal h1 h2.1, h2.2.self_of_nhds]
    simp

/-- **Powers in polar coordinates** (§4.C): the harmonic functions
`rⁿ cos nφ` and `rⁿ sin nφ` are the two halves of `zⁿ`. -/
theorem powers_polar (r φ : ℝ) (n : ℕ) :
    (((r : ℂ) * exp (φ * I)) ^ n).re = r ^ n * Real.cos (n * φ) ∧
    (((r : ℂ) * exp (φ * I)) ^ n).im = r ^ n * Real.sin (n * φ) := by
  have h : ((r : ℂ) * exp (φ * I)) ^ n =
      ((r ^ n : ℝ) : ℂ) * exp ((n * φ : ℝ) * I) := by
    rw [mul_pow, ← exp_natCast_mul]
    push_cast
    ring_nf
  rw [h, re_ofReal_mul, im_ofReal_mul, exp_ofReal_mul_I_re,
    exp_ofReal_mul_I_im]
  exact ⟨rfl, rfl⟩

/-- **Worked example** (§4.C): the corner. `Im z² = 2xy` is harmonic, it is
zero on both coordinate axes, and its gradient at `z = x + iy` is `(2y, 2x)`,
which has the length `2|z|`. -/
theorem corner (z : ℂ) :
    (z ^ 2).im = 2 * z.re * z.im ∧
    HarmonicAt (fun w : ℂ => (w ^ 2).im) z ∧
    (∀ t : ℝ, ((t : ℂ) ^ 2).im = 0 ∧ ((t * I : ℂ) ^ 2).im = 0) ∧
    HasGradientAt (fun w : ℂ => (w ^ 2).im) (2 * z.im + 2 * z.re * I) z ∧
    ‖(2 * z.im + 2 * z.re * I : ℂ)‖ = 2 * ‖z‖ := by
  have hd : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have e : (2 * z.im + 2 * z.re * I : ℂ) = I * conj (2 * z) := by
    apply Complex.ext <;> simp
  have h := gradients hd
  refine ⟨by rw [pow_two, mul_im]; ring, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact AnalyticAt.harmonicAt_im (by fun_prop)
  · rw [← ofReal_pow, ofReal_im]
  · rw [mul_pow, I_sq, ← ofReal_pow, mul_neg_one, neg_im, ofReal_im, neg_zero]
  · rw [e]; exact h.2.1
  · rw [e, h.2.2.2.2]; simp

end Harmonic


/-! ## The exercises -/

/-- If `f` and the function followed by the mirror, `f̄`, both have a complex
derivative at `z`, then `f'(z) = 0`: the matrix is a turn with a scaling and a
mirror with a scaling at once. -/
theorem both_holomorphic {f : ℂ → ℂ} {z : ℂ} (h₁ : DifferentiableAt ℂ f z)
    (h₂ : DifferentiableAt ℂ (fun w => conj (f w)) z) : deriv f z = 0 := by
  have hf := h₁.hasDerivAt.complexToReal_fderiv
  have hg := h₂.hasDerivAt.complexToReal_fderiv
  have hc := (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hf
  have e := hg.unique hc
  have e1 := congrArg (fun M : ℂ →L[ℝ] ℂ => M 1) e
  have e2 := congrArg (fun M : ℂ →L[ℝ] ℂ => M I) e
  simp at e1 e2
  rw [e1] at e2
  have h3 : conj (deriv f z) * I = 0 := by linear_combination e2 / 2
  have h4 := (mul_eq_zero.mp h3).resolve_right I_ne_zero
  simpa using h4

/-- **Exercise 1**: the four solutions of `z⁴ = -4`. -/
theorem ex_fourth_roots (z : ℂ) :
    z ^ 4 = -4 ↔ z = 1 + I ∨ z = -1 + I ∨ z = -1 - I ∨ z = 1 - I := by
  have h : z ^ 4 + 4 =
      (z - (1 + I)) * ((z - (-1 + I)) *
        ((z - (-1 - I)) * (z - (1 - I)))) := by
    linear_combination (2 * z ^ 2 + 3 - I ^ 2) * I_sq
  rw [← sub_eq_zero (b := (-4 : ℂ)), sub_neg_eq_add, h]
  simp only [mul_eq_zero, sub_eq_zero]

/-- **Exercise 2**: the point of the sphere above `3 + 4i`, and the opposite
point: it belongs to `-1/z̄`. -/
theorem ex_opposite :
    sphere (3 + 4 * I) = (3 / 13, 4 / 13, 12 / 13) ∧
    ∀ z : ℂ, z ≠ 0 → sphere (-(conj z)⁻¹) =
      (-(sphere z).1, -(sphere z).2.1, -(sphere z).2.2) := by
  constructor
  · have h : normSq (3 + 4 * I) = 25 := by
      rw [normSq_apply]; simp; norm_num
    unfold sphere
    rw [h]
    simp
    norm_num
  · intro z hz
    have hn : normSq z ≠ 0 := by simpa using hz
    have h1 := nz z
    have hm : normSq (-(conj z)⁻¹) = (normSq z)⁻¹ := by
      rw [normSq_neg, normSq_inv, normSq_conj]
    have e1 : (normSq z)⁻¹ + 1 = (normSq z + 1) / normSq z := by
      field_simp
      ring
    have e2 : (normSq z)⁻¹ - 1 = -(normSq z - 1) / normSq z := by
      field_simp
      ring
    simp only [sphere, hm, neg_re, neg_im, inv_re, inv_im, conj_re, conj_im,
      normSq_conj, e1, e2, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

private theorem dX_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℂ → F} {z : ℂ} {c : F}
    (h : HasDerivAt (fun t : ℝ => g (z + t)) c 0) : dX g z = c := h.deriv

private theorem dY_of {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℂ → F} {z : ℂ} {c : F}
    (h : HasDerivAt (fun t : ℝ => g (z + t * I)) c 0) : dY g z = c := h.deriv

/-- **Exercise 3**: for real `a`, `b` the function
`(x² + ay²) + bxy i` is holomorphic exactly when `a = -1` and `b = 2`; then it
is `z²`. -/
theorem ex_polynomial (a b : ℝ) :
    Differentiable ℂ (fun z : ℂ =>
      ((z.re ^ 2 + a * z.im ^ 2 : ℝ) : ℂ) + ((b * z.re * z.im : ℝ) : ℂ) * I) ↔
      a = -1 ∧ b = 2 := by
  constructor
  · intro h
    have h1 := h (1 + I)
    have hr := h1.restrictScalars ℝ
    obtain ⟨k1, k2⟩ := (cauchy_riemann hr).out 1 3 |>.mp h1
    have er : (fun w : ℂ => (((w.re ^ 2 + a * w.im ^ 2 : ℝ) : ℂ) +
        ((b * w.re * w.im : ℝ) : ℂ) * I).re) =
        fun w => w.re ^ 2 + a * w.im ^ 2 := by
      funext w; simp [-ofReal_pow]
    have ei : (fun w : ℂ => (((w.re ^ 2 + a * w.im ^ 2 : ℝ) : ℂ) +
        ((b * w.re * w.im : ℝ) : ℂ) * I).im) =
        fun w => b * w.re * w.im := by
      funext w; simp [-ofReal_pow]
    have hid := hasDerivAt_id (0:ℝ)
    have d1 : dX (fun w : ℂ => w.re ^ 2 + a * w.im ^ 2) (1 + I) = 2 := by
      refine dX_of ?_
      have h := ((hid.const_add 1).pow 2).add_const (a * 1)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
      · simp
      · simp
    have d2 : dY (fun w : ℂ => w.re ^ 2 + a * w.im ^ 2) (1 + I) = 2 * a := by
      refine dY_of ?_
      have h := (((hid.const_add 1).pow 2).const_mul a).const_add 1
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
      · simp; ring
      · simp
    have d3 : dX (fun w : ℂ => b * w.re * w.im) (1 + I) = b := by
      refine dX_of ?_
      have h := (hid.const_add 1).const_mul b
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
      · simp
      · simp
    have d4 : dY (fun w : ℂ => b * w.re * w.im) (1 + I) = b := by
      refine dY_of ?_
      have h := (hid.const_add 1).const_mul b
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
      · simp
      · simp
    rw [er, ei, d1, d4] at k1
    rw [er, ei, d2, d3] at k2
    exact ⟨by linarith, k1.symm⟩
  · rintro ⟨rfl, rfl⟩
    have e : (fun z : ℂ => ((z.re ^ 2 + -1 * z.im ^ 2 : ℝ) : ℂ) +
        ((2 * z.re * z.im : ℝ) : ℂ) * I) = fun z => z ^ 2 := by
      funext z
      conv_rhs => rw [← re_add_im z, (conjugate_examples z.re z.im).1]
      congr 3
      ring
    rw [e]
    fun_prop

/-- **Exercise 4**: the exponential turns by a right angle and doubles all
small lengths exactly at the points `ln 2 + i(π/2 + 2πk)`. -/
theorem ex_exponential (z : ℂ) :
    deriv exp z = 2 * I ↔
      ∃ k : ℤ, z = Real.log 2 + (Real.pi / 2 + 2 * Real.pi * k) * I := by
  have h : (2 * I : ℂ) = exp (Real.log 2 + Real.pi / 2 * I) := by
    rw [exp_add, exp_pi_div_two_mul_I, ← ofReal_exp,
      Real.exp_log (by norm_num)]
    norm_num
  rw [(hasDerivAt_exp z).deriv, h, exp_eq_exp_iff_exists_int]
  refine exists_congr fun k => ?_
  constructor <;> intro H <;> rw [H] <;> ring

/-- **Exercise 5**: a holomorphic function on a connected open set with all
its values on the unit circle is constant. -/
theorem ex_unit_circle {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (h : ∀ z ∈ U, ‖f z‖ = 1) :
    ∃ c, ∀ z ∈ U, f z = c := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, h₀⟩
  · exact ⟨0, fun z hz => absurd hz (notMem_empty z)⟩
  refine ⟨f z₀, fun z hz =>
    hU.is_const_of_deriv_eq_zero hc hf (fun w hw => ?_) hz h₀⟩
  have hd := hf.differentiableAt (hU.mem_nhds hw)
  have hne : f w ≠ 0 := by
    intro h0
    have := h w hw
    rw [h0, norm_zero] at this
    norm_num at this
  have e : (fun v => conj (f v)) =ᶠ[𝓝 w] fun v => (f v)⁻¹ := by
    filter_upwards [hU.mem_nhds hw] with v hv
    rw [inv_def, normSq_eq_norm_sq, h v hv]
    simp
  exact both_holomorphic hd ((hd.inv hne).congr_of_eventuallyEq e)

/-- **Exercise 6**: the steady temperature `arg(z)/π` of the upper half-plane.
It is harmonic, its limits on the edge are `0` on the right and `1` on the
left of the origin, and at `1 + i√3` it is `1/3`. -/
theorem ex_plate :
    (∀ z : ℂ, 0 < z.im →
      InnerProductSpace.HarmonicAt (fun w => arg w / Real.pi) z) ∧
    (∀ x : ℝ, 0 < x → Tendsto (fun w => arg w / Real.pi)
      (𝓝[{w | 0 ≤ w.im}] (x : ℂ)) (𝓝 0)) ∧
    (∀ x : ℝ, x < 0 → Tendsto (fun w => arg w / Real.pi)
      (𝓝[{w | 0 ≤ w.im}] (x : ℂ)) (𝓝 1)) ∧
    arg (1 + √3 * I) / Real.pi = 1 / 3 := by
  refine ⟨fun z hz => ?_, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have hs : z ∈ slitPlane := .inr hz.ne'
    have h : AnalyticAt ℂ (fun w => log w / Real.pi) z :=
      (analyticAt_clog hs).div analyticAt_const
        (by exact_mod_cast Real.pi_ne_zero)
    refine (InnerProductSpace.harmonicAt_congr_nhds
      (.of_forall fun w => ?_)).mp h.harmonicAt_im
    rw [div_ofReal_im, log_im]
  · have h1 : ContinuousAt arg (x : ℂ) := continuousAt_arg (.inl (by simpa))
    have h2 := (h1.div_const Real.pi).tendsto
    rw [arg_ofReal_of_nonneg hx.le, zero_div] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  · have h1 : ContinuousWithinAt arg {w : ℂ | 0 ≤ w.im} (x : ℂ) :=
      continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa) (by simp)
    have h2 := (h1.div_const Real.pi).tendsto
    rwa [arg_ofReal_of_neg hx, div_self Real.pi_ne_zero] at h2
  · have h : (1 + √3 * I : ℂ) =
        (2 : ℝ) * (Real.cos (Real.pi / 3) + Real.sin (Real.pi / 3) * I) := by
      rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast
      ring
    have h2 : arg (1 + √3 * I) = Real.pi / 3 := by
      rw [h]
      push_cast
      have := arg_mul_cos_add_sin_mul_I (r := 2) (θ := Real.pi / 3)
        (by norm_num) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      push_cast at this
      exact this
    rw [h2]
    have := Real.pi_ne_zero
    field_simp

end IntroHolomorphic
