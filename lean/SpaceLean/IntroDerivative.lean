/-
The derivative, Taylor's formula and kinematics
(lesson `derivative_taylor_kinematics`).

* The derivative: the expansion `f (x + h) = f x + h m + o(h)`, for numbers
  and for vectors (`derivative_definition`), the rules with the proofs of the
  lesson (`product_rule`, `chain_rule`), the inverse function
  (`inverse_rule`), and the table.
* From one point to an interval: Fermat, then `rolle` from the greatest and
  the least value, `cauchy` from `rolle` and `lagrange` from `cauchy`; what is
  left of them for vectors (`displacement_bound`), the sign of the
  derivative, and L'Hôpital's rule for `0/0` and for `|g| → ∞` (`lhopital`,
  `lhopital_infinite`).
* Taylor's formula with Peano's remainder (`taylor_peano`), the uniqueness of
  an expansion, Lagrange's remainder by Rolle, used `n + 1` times
  (`taylor_lagrange`), five expansions to every order, and errors.
* Convex functions (`convexity`), extrema by the first derivative that does
  not vanish (`first_nonzero_derivative`), and a function that no derivative
  sees (`flat_function`).
* Kinematics: velocity by components, the projectile, the circle, the Moon,
  vectors of constant length (`constant_length`), and equal areas in equal
  times (`equal_areas`).
* Curvature as the term of the second order (`curvature_as_limit`), the
  osculating circle as the only one with contact of the second order
  (`osculating_circle`), and the acceleration split into the part along the
  path and the part across it (`acceleration_plane`).
* The answers of the six exercises (`ex_…`).

`HasDerivAt f m x` says that `f` has the derivative `m` at `x`, and
`u =o[𝓝 0] w` that `u = o(w)` at `0`. In Taylor's formula a function comes
with the list `F 0, F 1, F 2, …` of itself and its successive derivatives.
Decimals are enclosed between two bounds.
-/
import Mathlib

namespace IntroDerivative

open Filter Topology Asymptotics Set
open scoped RealInnerProductSpace

/-! ## The definition -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The definition.** `m` is the derivative of `f` at `x` exactly when
`f (x + h) = f x + h m + o(h)`, and exactly when the difference quotients
tend to `m` as `h → 0`, `h ≠ 0`. The values of `f` may be vectors. -/
theorem derivative_definition (f : ℝ → E) (m : E) (x : ℝ) :
    (HasDerivAt f m x ↔
      (fun h => f (x + h) - (f x + h • m)) =o[𝓝 0] fun h => h) ∧
    (HasDerivAt f m x ↔
      Tendsto (fun h => h⁻¹ • (f (x + h) - f x)) (𝓝[≠] 0) (𝓝 m)) := by
  refine ⟨?_, hasDerivAt_iff_tendsto_slope_zero⟩
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [sub_sub]

/-- **The best line.** If `k` is not the derivative `m`, then for all small
`h ≠ 0` the line with the slope `k` misses the graph by more than the
tangent does. -/
theorem best_line {f : ℝ → ℝ} {m x : ℝ} (hf : HasDerivAt f m x) {k : ℝ}
    (hk : k ≠ m) : ∀ᶠ h in 𝓝[≠] 0,
      |f (x + h) - (f x + m * h)| < |f (x + h) - (f x + k * h)| := by
  have h1 := (derivative_definition f m x).1.1 hf
  have hkm : 0 < |k - m| := abs_pos.2 (sub_ne_zero.2 hk)
  have hd : 0 < |k - m| / 3 := by positivity
  have h2 := (h1.def hd).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  filter_upwards [h2, self_mem_nhdsWithin] with h hh h0
  have h0' : 0 < |h| := abs_pos.2 h0
  simp only [Real.norm_eq_abs, smul_eq_mul] at hh
  rw [mul_comm h m] at hh
  have h3 := abs_sub_abs_le_abs_sub ((k - m) * h)
    (-(f (x + h) - (f x + k * h)))
  have e : (k - m) * h - -(f (x + h) - (f x + k * h)) =
      f (x + h) - (f x + m * h) := by ring
  rw [e, abs_neg, abs_mul] at h3
  nlinarith [mul_pos hkm h0']

/-- The falling stone `s(t) = g t²/2`: the increment is `g t h + g h²/2`, so
the velocity is `g t`. With `g = 9.81` it is `19.62` after two seconds; the
mean velocities over the next `0.1` and `0.01` are `20.1105` and
`19.66905`. -/
theorem falling_stone (g t h : ℝ) :
    g / 2 * (t + h) ^ 2 = g / 2 * t ^ 2 + g * t * h + g / 2 * h ^ 2 ∧
      HasDerivAt (fun t => g / 2 * t ^ 2) (g * t) t ∧
      (9.81 : ℝ) * 2 = 19.62 ∧
      ((9.81 : ℝ) / 2 * 2.1 ^ 2 - 9.81 / 2 * 2 ^ 2) / 0.1 = 20.1105 ∧
      ((9.81 : ℝ) / 2 * 2.01 ^ 2 - 9.81 / 2 * 2 ^ 2) / 0.01 = 19.66905 := by
  refine ⟨by ring, ?_, by norm_num, by norm_num, by norm_num⟩
  refine ((hasDerivAt_pow 2 t).const_mul (g / 2)).congr_deriv ?_
  norm_num; ring

/-- A function with a derivative at `x` is continuous at `x`. -/
theorem differentiable_continuous {f : ℝ → E} {m : E} {x : ℝ}
    (hf : HasDerivAt f m x) : ContinuousAt f x := hf.continuousAt

/-- **The converse fails.** `|x|` is continuous and has no derivative at `0`:
its quotients are `1` on the right and `-1` on the left. -/
theorem abs_corner : Continuous (fun x : ℝ => |x|) ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 ∧
    (∀ h : ℝ, 0 < h → (|0 + h| - |0|) / h = 1) ∧
    ∀ h : ℝ, h < 0 → (|0 + h| - |0|) / h = -1 := by
  refine ⟨continuous_abs, not_differentiableAt_abs_zero, ?_, ?_⟩
  · intro h hh
    rw [zero_add, abs_zero, sub_zero, abs_of_pos hh, div_self hh.ne']
  · intro h hh
    rw [zero_add, abs_zero, sub_zero, abs_of_neg hh, neg_div,
      div_self hh.ne]

end Definition

/-! ## The rules -/

/-- Sums and multiples are differentiated term by term. -/
theorem linear_rule {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (a b : ℝ) :
    HasDerivAt (fun t => a * f t + b * g t) (a * f' + b * g') x :=
  (hf.const_mul a).add (hg.const_mul b)

/-- **The product rule**, proved as in the lesson: multiply the two
expansions, and every term that is left over is `o(h)`. -/
theorem product_rule {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => f t * g t) (f' * g x + f x * g') x := by
  rw [(derivative_definition _ _ _).1]
  have hr := (derivative_definition f f' x).1.1 hf
  have hs := (derivative_definition g g' x).1.1 hg
  have e : (fun h => f (x + h) * g (x + h) -
      (f x * g x + h • (f' * g x + f x * g'))) = fun h =>
      f' * g' * (h * h) + (f (x + h) - (f x + h • f')) * g (x + h) +
        (f x + h * f') * (g (x + h) - (g x + h • g')) := by
    funext h; simp only [smul_eq_mul]; ring
  rw [e]
  have hh : (fun h : ℝ => h) =o[𝓝 0] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).2 tendsto_id
  have h1 : (fun h : ℝ => f' * g' * (h * h)) =o[𝓝 0] fun h => h := by
    refine IsLittleO.const_mul_left ?_ _
    simpa using hh.mul_isBigO (isBigO_refl (fun h : ℝ => h) (𝓝 0))
  have hgc : Tendsto (fun h => g (x + h)) (𝓝 0) (𝓝 (g x)) := by
    have := hg.continuousAt.tendsto.comp
      (show Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 x) by
        have h : Continuous fun h : ℝ => x + h := by fun_prop
        simpa using h.tendsto 0)
    exact this
  have h2 : (fun h => (f (x + h) - (f x + h • f')) * g (x + h)) =o[𝓝 0]
      fun h => h := by
    simpa using hr.mul_isBigO (hgc.isBigO_one ℝ)
  have hfc : Tendsto (fun h : ℝ => f x + h * f') (𝓝 0) (𝓝 (f x)) := by
    have : Continuous fun h : ℝ => f x + h * f' := by fun_prop
    simpa using this.tendsto 0
  have h3 : (fun h => (f x + h * f') * (g (x + h) - (g x + h • g'))) =o[𝓝 0]
      fun h => h := by
    simpa using (hfc.isBigO_one ℝ).mul_isLittleO hs
  exact (h1.add h2).add h3

/-- **The chain rule**, proved as in the lesson: the increment `k` of the
inner function is `f' h + o(h)`, and `o(k)` is `o(h)`. No step divides by
`k`. -/
theorem chain_rule {f g : ℝ → ℝ} {f' g' x : ℝ} (hg : HasDerivAt g g' (f x))
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => g (f t)) (g' * f') x := by
  rw [(derivative_definition _ _ _).1]
  have hr := (derivative_definition f f' x).1.1 hf
  have hs := (derivative_definition g g' (f x)).1.1 hg
  set k : ℝ → ℝ := fun h => f (x + h) - f x with hk
  have hkO : k =O[𝓝 0] fun h => h := by
    have h1 : k = fun h => (f (x + h) - (f x + h • f')) + h • f' := by
      funext h; simp only [hk]; ring
    rw [h1]
    refine hr.isBigO.add ?_
    simpa [mul_comm] using
      (isBigO_refl (fun h : ℝ => h) (𝓝 0)).const_mul_left f'
  have hk0 : Tendsto k (𝓝 0) (𝓝 0) := hkO.trans_tendsto tendsto_id
  have h2 := (hs.comp_tendsto hk0).trans_isBigO hkO
  have h3 := (hr.const_mul_left g').add h2
  refine h3.congr_left fun h => ?_
  simp only [Function.comp_apply, hk, smul_eq_mul, add_sub_cancel]
  ring

/-- **The quotient rule.** -/
theorem quotient_rule {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) (h0 : g x ≠ 0) :
    HasDerivAt (fun t => f t / g t) ((f' * g x - f x * g') / g x ^ 2) x :=
  hf.div hg h0

private theorem inverse_continuous {f g : ℝ → ℝ} {a b x : ℝ}
    (hx : x ∈ Ioo a b) (hc : ContinuousOn f (Ioo a b))
    (hf : StrictMonoOn f (Ioo a b)) (hg : ∀ t ∈ Ioo a b, g (f t) = t) :
    ContinuousAt g (f x) ∧ f '' Ioo a b ∈ 𝓝 (f x) := by
  obtain ⟨a', ha1, ha2⟩ := exists_between hx.1
  obtain ⟨b', hb1, hb2⟩ := exists_between hx.2
  have ha' : a' ∈ Ioo a b := ⟨ha1, ha2.trans hx.2⟩
  have hb' : b' ∈ Ioo a b := ⟨hx.1.trans hb1, hb2⟩
  have hsub : Icc a' b' ⊆ Ioo a b := fun t ht =>
    ⟨ha1.trans_le ht.1, ht.2.trans_lt hb2⟩
  have him : f '' Ioo a b ∈ 𝓝 (f x) := by
    refine mem_of_superset
      (Icc_mem_nhds (hf ha' hx ha2) (hf hx hb' hb1)) ?_
    exact (intermediate_value_Icc (ha2.trans hb1).le (hc.mono hsub)).trans
      (image_mono hsub)
  refine ⟨?_, him⟩
  have hgm : StrictMonoOn g (f '' Ioo a b) := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    rw [hg s hs, hg t ht]
    exact (hf.lt_iff_lt hs ht).1 hst
  refine hgm.continuousAt_of_image_mem_nhds him ?_
  have h1 : g '' (f '' Ioo a b) = Ioo a b := by
    ext t
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      rw [hg s hs]; exact hs
    · intro ht
      exact ⟨f t, ⟨t, ht, rfl⟩, hg t ht⟩
  rw [h1, hg x hx]
  exact Ioo_mem_nhds hx.1 hx.2

/-- **The inverse function.** Let `f` be continuous and one-to-one on an open
interval, with the inverse `g`. If `f` has a derivative `m ≠ 0` at `x`, then
`g` has the derivative `1/m` at `f x`. -/
theorem inverse_rule {f g : ℝ → ℝ} {a b x m : ℝ} (hx : x ∈ Ioo a b)
    (hc : ContinuousOn f (Ioo a b)) (hi : InjOn f (Ioo a b))
    (hg : ∀ t ∈ Ioo a b, g (f t) = t) (hf : HasDerivAt f m x) (hm : m ≠ 0) :
    HasDerivAt g (1 / m) (f x) := by
  have key : ContinuousAt g (f x) ∧ f '' Ioo a b ∈ 𝓝 (f x) := by
    rcases hc.strictMonoOn_of_injOn_Ioo (hx.1.trans hx.2) hi with h | h
    · exact inverse_continuous hx hc h hg
    · have h1 := inverse_continuous (f := fun t => -f t)
        (g := fun y => g (-y)) hx hc.neg
        (fun s hs t ht hst => neg_lt_neg (h hs ht hst))
        (fun t ht => by rw [neg_neg]; exact hg t ht)
      constructor
      · have h2 : ContinuousAt ((fun y => g (-y)) ∘ fun y => -y) (f x) :=
          ContinuousAt.comp (f := fun y : ℝ => -y) h1.1
            continuous_neg.continuousAt
        refine h2.congr (Eventually.of_forall fun y => ?_)
        simp
      · have h2 := continuous_neg.continuousAt.preimage_mem_nhds
          (x := f x) h1.2
        refine mem_of_superset h2 ?_
        rintro y ⟨t, ht, hy⟩
        exact ⟨t, ht, neg_injective hy⟩
  rw [one_div]
  have hgx := hg x hx
  refine HasDerivAt.of_local_left_inverse key.1 (by rwa [hgx]) hm ?_
  filter_upwards [key.2] with y hy
  obtain ⟨t, ht, rfl⟩ := hy
  rw [hg t ht]

/-- The mirror in the line `y = x` exchanges the coordinates, so it takes the
direction `(1, m)` to `(m, 1)`, which has the slope `1/m`. -/
theorem mirror_slope {m : ℝ} (hm : m ≠ 0) :
    (Prod.swap ((1 : ℝ), m)) = (m, 1) ∧ (m, (1 : ℝ)) = m • (1, 1 / m) := by
  refine ⟨rfl, ?_⟩
  simp [hm]

/-- **A horizontal tangent becomes a vertical one.** If `f` has the
derivative `0` at `x`, its inverse has no derivative at `f x`: the chain rule
would say `1 = g' (f x) · 0`. -/
theorem inverse_vertical {f g : ℝ → ℝ} {x : ℝ} (hf : HasDerivAt f 0 x)
    (hg : ∀ᶠ t in 𝓝 x, g (f t) = t) : ¬ DifferentiableAt ℝ g (f x) := by
  intro h
  have h1 := h.hasDerivAt.comp x hf
  have h2 : HasDerivAt (fun t : ℝ => t) (deriv g (f x) * 0) x :=
    h1.congr_of_eventuallyEq (hg.mono fun t ht => ht.symm)
  have h3 := h2.unique (hasDerivAt_id' x)
  simp at h3

/-- The cube root, the inverse of `x³`, has no derivative at `0`. -/
theorem cube_root_vertical {g : ℝ → ℝ} (hg : ∀ x : ℝ, g (x ^ 3) = x) :
    ¬ DifferentiableAt ℝ g 0 := by
  have h : HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
    simpa using hasDerivAt_pow 3 (0 : ℝ)
  simpa using inverse_vertical h (Eventually.of_forall hg)

/-! ## The table -/

/-- The exponential to the first order, with a bound for the rest: both sides
come from `1 + h ≤ eʰ`, the right one from `1 - h ≤ e⁻ʰ`. -/
theorem exp_first_order {h : ℝ} (hh : h < 1) :
    0 ≤ Real.exp h - 1 - h ∧ Real.exp h - 1 - h ≤ h ^ 2 / (1 - h) := by
  have h1 := Real.add_one_le_exp h
  have h2 := Real.add_one_le_exp (-h)
  have h3 : 0 < 1 - h := by linarith
  refine ⟨by linarith, ?_⟩
  rw [le_div_iff₀ h3]
  have h4 : Real.exp h * (1 - h) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos h).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  nlinarith

/-- The cosine to the first order: `0 ≤ 1 - cos h ≤ h²/2`. -/
theorem cos_first_order (h : ℝ) :
    0 ≤ 1 - Real.cos h ∧ 1 - Real.cos h ≤ h ^ 2 / 2 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := h)
  have h2 := Real.cos_le_one h
  constructor <;> linarith

/-- **The two limits behind the table**: `sin h / h → 1` and
`(eʰ - 1)/h → 1`. -/
theorem two_limits :
    Tendsto (fun h : ℝ => Real.sin h / h) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (fun h : ℝ => (Real.exp h - 1) / h) (𝓝[≠] 0) (𝓝 1) := by
  constructor
  · have h := hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_sin 0)
    simpa [div_eq_inv_mul] using h
  · have h := hasDerivAt_iff_tendsto_slope_zero.1 (Real.hasDerivAt_exp 0)
    simpa [div_eq_inv_mul] using h

/-- **The table of derivatives.** -/
theorem table (x α a : ℝ) (n : ℕ) :
    HasDerivAt (fun t => t ^ n) (n * x ^ (n - 1)) x ∧
    (0 < x → HasDerivAt (fun t => t ^ α) (α * x ^ (α - 1)) x) ∧
    HasDerivAt Real.exp (Real.exp x) x ∧
    (0 < a → HasDerivAt (fun t => a ^ t) (a ^ x * Real.log a) x) ∧
    (0 < x → HasDerivAt Real.log (1 / x) x) ∧
    HasDerivAt Real.sin (Real.cos x) x ∧
    HasDerivAt Real.cos (-Real.sin x) x ∧
    (Real.cos x ≠ 0 → HasDerivAt Real.tan (1 / Real.cos x ^ 2) x) ∧
    (|x| < 1 → HasDerivAt Real.arcsin (1 / √(1 - x ^ 2)) x) ∧
    HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x ∧
    HasDerivAt Real.sinh (Real.cosh x) x ∧
    HasDerivAt Real.cosh (Real.sinh x) x := by
  refine ⟨hasDerivAt_pow n x, fun hx => ?_, Real.hasDerivAt_exp x,
    fun ha => ?_, fun hx => ?_, Real.hasDerivAt_sin x, Real.hasDerivAt_cos x,
    fun hx => Real.hasDerivAt_tan hx, fun hx => ?_, Real.hasDerivAt_arctan x,
    Real.hasDerivAt_sinh x, Real.hasDerivAt_cosh x⟩
  · exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  · exact (Real.hasStrictDerivAt_const_rpow ha x).hasDerivAt
  · rw [one_div]; exact Real.hasDerivAt_log hx.ne'
  · have h := abs_lt.1 hx
    exact Real.hasDerivAt_arcsin h.1.ne' h.2.ne

/-- The hyperbolic part of the table. -/
theorem table_hyperbolic (x : ℝ) :
    HasDerivAt Real.sinh (Real.cosh x) x ∧
    HasDerivAt Real.cosh (Real.sinh x) x ∧
    HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x ∧
    HasDerivAt Real.arsinh (1 / √(1 + x ^ 2)) x ∧
    (|x| < 1 → HasDerivAt Real.artanh (1 / (1 - x ^ 2)) x) := by
  refine ⟨Real.hasDerivAt_sinh x, Real.hasDerivAt_cosh x, ?_, ?_,
    fun hx => ?_⟩
  · have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
      (Real.cosh_pos x).ne'
    have e : Real.tanh = Real.sinh / Real.cosh := by
      funext y
      exact Real.tanh_eq_sinh_div_cosh y
    rw [e]
    refine h.congr_deriv ?_
    rw [← sq, ← sq, Real.cosh_sq x]
    congr 1
    ring
  · rw [one_div]
    exact Real.hasDerivAt_arsinh x
  · obtain ⟨h1, h2⟩ := abs_lt.1 hx
    have h3 : (1 : ℝ) - x ≠ 0 := by linarith
    have h4 : (1 : ℝ) + x ≠ 0 := by linarith
    have hp : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
      simpa using (hasDerivAt_id' x).const_add 1
    have hm : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub 1
    have h5 := ((hp.fun_div hm h3).log (div_ne_zero h4 h3)).const_mul
      (1 / 2)
    have h6 : Real.artanh =ᶠ[𝓝 x]
        fun y => 1 / 2 * Real.log ((1 + y) / (1 - y)) := by
      filter_upwards [Ioo_mem_nhds h1 h2] with y hy
      exact Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩
    refine (h5.congr_of_eventuallyEq h6).congr_deriv ?_
    have h7 : (1 : ℝ) - x ^ 2 ≠ 0 := by
      rw [show (1 : ℝ) - x ^ 2 = (1 - x) * (1 + x) by ring]
      exact mul_ne_zero h3 h4
    field_simp
    ring

/-! ## The mean value theorems -/

/-- **Fermat.** If `f` has a greatest or a least value near an interior point
`x`, and a derivative there, the derivative is `0`. Proof as in the lesson:
otherwise `f (x + t) - f x` would change its sign with `t`. -/
theorem fermat {f : ℝ → ℝ} {m x : ℝ} (hf : HasDerivAt f m x)
    (h : IsLocalExtr f x) : m = 0 := by
  by_contra hm
  -- near `0` the increment `f (x + t) - f x` has the sign of `m t`
  have h1 := ((derivative_definition f m x).1.1 hf).def
    (half_pos (abs_pos.2 hm))
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (f (x + t) - f x) * (m * t) := by
    filter_upwards [h1.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht h0
    have h3 : 0 < |m * t| := abs_pos.2 (mul_ne_zero hm h0)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at ht
    have h4 : |f (x + t) - f x - m * t| < |m * t| := by
      rw [show f (x + t) - f x - m * t = f (x + t) - (f x + t * m) by ring]
      rw [abs_mul] at h3 ⊢
      linarith
    have h5 := sq_lt_sq.2 h4
    nlinarith [sq_nonneg (f (x + t) - f x)]
  -- so it takes both signs
  have hx : Tendsto (fun t : ℝ => x + t) (𝓝 0) (𝓝 x) := by
    have : Continuous fun t : ℝ => x + t := by fun_prop
    simpa using this.tendsto 0
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  have key : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < (f (x + t) - f x) * (m * t) ∧
      0 < (f (x + -t) - f x) * (m * -t) := h2.and (hneg.eventually h2)
  rcases h with h | h
  all_goals
    have h6 := (hx.eventually h).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    obtain ⟨t, ⟨ha, hb⟩, hc, hd⟩ :=
      (key.and (h6.and (hneg.eventually h6))).exists
    have h7 : 0 < m * t ∨ m * t < 0 := by
      rcases lt_trichotomy (m * t) 0 with h | h | h
      · exact Or.inr h
      · rw [h] at ha; simp at ha
      · exact Or.inl h
    rw [mul_neg] at hb
    rcases h7 with h7 | h7 <;> nlinarith

/-- **The point must be interior.** On `[0, 1]` the function `f(x) = x` is
greatest at the end `1`, where its derivative is `1`. -/
theorem fermat_interior : IsMaxOn (fun x : ℝ => x) (Icc 0 1) 1 ∧
    HasDerivAt (fun x : ℝ => x) 1 1 :=
  ⟨fun _ hx => hx.2, hasDerivAt_id' 1⟩

/-- **Rolle.** Continuous on `[a, b]`, a derivative inside, equal values at
the ends: somewhere inside the tangent is horizontal. -/
theorem rolle {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (he : f a = f b)
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f' c = 0 := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.2 hab.le
  obtain ⟨c, hcI, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨d, hdI, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  by_cases h1 : c ∈ Ioo a b
  · exact ⟨c, h1, fermat (hf c h1)
      (Or.inl (hmin.isLocalMin (Icc_mem_nhds h1.1 h1.2)))⟩
  by_cases h2 : d ∈ Ioo a b
  · exact ⟨d, h2, fermat (hf d h2)
      (Or.inr (hmax.isLocalMax (Icc_mem_nhds h2.1 h2.2)))⟩
  -- both extreme values are taken at the ends: the function is constant
  have ends : ∀ x ∈ Icc a b, x ∉ Ioo a b → f x = f a := by
    intro x hx hx'
    rcases hx.1.eq_or_lt with h | h
    · rw [h]
    · rcases hx.2.eq_or_lt with h' | h'
      · rw [h', he]
      · exact absurd ⟨h, h'⟩ hx'
  have hm : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  refine ⟨(a + b) / 2, hm, fermat (hf _ hm) (Or.inl ?_)⟩
  filter_upwards [Icc_mem_nhds hm.1 hm.2] with t ht
  have h3 := hmax (Ioo_subset_Icc_self hm)
  have h4 := hmin ht
  simp only [mem_ofPred_eq] at h3 h4
  rw [ends d hdI h2] at h3
  rw [ends c hcI h1] at h4
  exact h3.trans h4

/-- **One corner is enough to spoil it.** `|x|` has equal values at `-1` and
`1`, and no point between with the derivative `0`. -/
theorem rolle_needs_derivative : |(-1 : ℝ)| = |1| ∧
    ∀ c ∈ Ioo (-1 : ℝ) 1, ¬ HasDerivAt (fun x : ℝ => |x|) 0 c := by
  refine ⟨by norm_num, fun c _ h => ?_⟩
  rcases lt_trichotomy c 0 with hc | hc | hc
  · have h1 := h.unique (hasDerivAt_abs_neg hc)
    norm_num at h1
  · subst hc
    exact not_differentiableAt_abs_zero h.differentiableAt
  · have h1 := h.unique (hasDerivAt_abs_pos hc)
    norm_num at h1

/-- **Cauchy's mean value theorem**: at some moment the velocity `(f', g')`
of a plane motion is parallel to the displacement: their determinant is `0`.
Proof: Rolle for the determinant of the displacement and the way from the
start, which is `0` at both ends. -/
theorem cauchy {f f' g g' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hfc : ContinuousOn f (Icc a b)) (hgc : ContinuousOn g (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) :
    ∃ c ∈ Ioo a b, (f b - f a) * g' c - (g b - g a) * f' c = 0 :=
  rolle (f := fun t =>
      (f b - f a) * (g t - g a) - (g b - g a) * (f t - f a)) hab
    ((continuousOn_const.mul (hgc.sub continuousOn_const)).sub
      (continuousOn_const.mul (hfc.sub continuousOn_const)))
    (by ring)
    fun t ht => (((hg t ht).sub_const _).const_mul _).fun_sub
      (((hf t ht).sub_const _).const_mul _)

/-- **Lagrange's mean value theorem.** Somewhere inside, the tangent is
parallel to the chord: Cauchy's theorem with `g t = t`. -/
theorem lagrange {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b))
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ∃ c ∈ Ioo a b, f b - f a = f' c * (b - a) := by
  obtain ⟨c, h1, h2⟩ := cauchy (g := fun t => t) (g' := fun _ => 1) hab hc
    continuousOn_id hf fun t _ => hasDerivAt_id' t
  exact ⟨c, h1, by linarith⟩

/-- **The road.** `12` km in `0.1` h: at some moment the velocity was exactly
`120` km/h. -/
theorem road_example {s v : ℝ → ℝ} (hs : ∀ t, HasDerivAt s (v t) t)
    (h : s 0.1 - s 0 = 12) : ∃ t ∈ Ioo (0 : ℝ) 0.1, v t = 120 := by
  obtain ⟨c, h1, h2⟩ := lagrange (a := 0) (b := 0.1) (by norm_num)
    (fun x _ => (hs x).continuousAt.continuousWithinAt) (fun x _ => hs x)
  refine ⟨c, h1, ?_⟩
  rw [h] at h2
  linarith

/-- **False for vectors.** One lap on the circle ends where it began, and the
velocity is never `0`; its length is always `1`. -/
theorem no_vector_mean_value :
    let r : ℝ → ℂ := fun t => Complex.exp (t * Complex.I)
    r (2 * Real.pi) - r 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt r (Complex.I * r t) t ∧
        ‖Complex.I * r t‖ = 1 := by
  intro r
  constructor
  · simp only [r]
    push_cast
    rw [Complex.exp_two_pi_mul_I]
    simp
  · intro t
    constructor
    · have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I)
          Complex.I t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const
          Complex.I
      have h2 := h1.cexp
      rwa [mul_comm] at h2
    · simp [r, Complex.norm_exp_ofReal_mul_I]

section Vector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **What remains for vectors.** At some moment the speed is at least the
length of the displacement divided by the time. Proof: Lagrange's theorem for
the component of the motion along the displacement. -/
theorem displacement_bound {r v : ℝ → E} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn r (Icc a b))
    (hr : ∀ t ∈ Ioo a b, HasDerivAt r (v t) t) :
    ∃ c ∈ Ioo a b, ‖r b - r a‖ ≤ (b - a) * ‖v c‖ := by
  set d := r b - r a with hd
  obtain ⟨c, h1, h2⟩ := lagrange (f := fun t => inner ℝ d (r t))
    (f' := fun t => inner ℝ d (v t)) hab
    (continuousOn_const.inner hc)
    (fun t ht => by
      simpa using (hasDerivAt_const t d).inner ℝ (hr t ht))
  refine ⟨c, h1, ?_⟩
  have h3 : ‖d‖ * ‖d‖ ≤ ‖d‖ * ((b - a) * ‖v c‖) := by
    have h4 : inner ℝ d (r b) - inner ℝ d (r a) = ‖d‖ * ‖d‖ := by
      rw [← inner_sub_right, ← hd, real_inner_self_eq_norm_mul_norm]
    rw [← h4, h2]
    have h5 := real_inner_le_norm d (v c)
    have h6 : 0 ≤ b - a := (sub_pos.2 hab).le
    nlinarith [mul_le_mul_of_nonneg_right h5 h6]
  rcases (norm_nonneg d).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (sub_pos.2 hab).le (norm_nonneg _)
  · exact le_of_mul_le_mul_left h3 h0

/-- **Derivative zero, function constant**, on an interval (here a convex set
of numbers). For numbers `f y - f x = f' c (y - x) = 0`; for vectors use the
bound of the displacement. -/
theorem constant_of_zero {f : ℝ → E} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y := by
  have key : ∀ x ∈ s, ∀ y ∈ s, x < y → f x = f y := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ s := hs.ordConnected.out hx hy
    obtain ⟨c, _, h2⟩ := displacement_bound (v := fun _ => (0 : E)) hxy
      (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hsub (Ioo_subset_Icc_self ht)))
    rw [norm_zero, mul_zero] at h2
    exact (sub_eq_zero.1 (norm_le_zero_iff.1 h2)).symm
  rcases lt_trichotomy x y with h | h | h
  · exact key x hx y hy h
  · rw [h]
  · exact (key y hy x hx h).symm

end Vector

/-- **An interval is needed.** `x/|x|` has the derivative `0` at every
`x ≠ 0`, and takes the two values `1` and `-1`. -/
theorem interval_needed :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x : ℝ => x / |x|) 0 x) ∧
      (1 : ℝ) / |1| = 1 ∧ (-1 : ℝ) / |(-1)| = -1 := by
  refine ⟨fun x hx => ?_, by norm_num, by norm_num⟩
  rcases lt_or_gt_of_ne hx with h | h
  · refine (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    rw [abs_of_neg ht, div_neg, div_self (ne_of_lt ht)]
  · refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    rw [abs_of_pos ht, div_self (ne_of_gt ht)]

/-- Two functions with the same derivative on an interval differ by a
constant. -/
theorem same_derivative {f g f' : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ s, HasDerivAt g (f' x) x) {x y : ℝ} (hx : x ∈ s)
    (hy : y ∈ s) : f x - g x = f y - g y :=
  constant_of_zero (f := fun t => f t - g t) hs
    (fun t ht => by simpa using (hf t ht).fun_sub (hg t ht)) hx hy

/-- **The sign of the derivative.** On an interval, `f' ≥ 0` everywhere
exactly when `f` does not decrease; and `f' > 0` everywhere makes `f`
strictly increasing. -/
theorem increasing {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    ((∀ x ∈ Ioo a b, 0 ≤ f' x) ↔ MonotoneOn f (Ioo a b)) ∧
      ((∀ x ∈ Ioo a b, 0 < f' x) → StrictMonoOn f (Ioo a b)) := by
  have hL : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y →
      ∃ c ∈ Ioo a b, f y - f x = f' c * (y - x) := by
    intro x hx y hy hxy
    have hsub : Icc x y ⊆ Ioo a b := ordConnected_Ioo.out hx hy
    obtain ⟨c, h1, h2⟩ := lagrange hxy
      (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hsub (Ioo_subset_Icc_self ht)))
    exact ⟨c, hsub (Ioo_subset_Icc_self h1), h2⟩
  refine ⟨⟨fun h x hx y hy hxy => ?_, fun h x hx => ?_⟩,
    fun h x hx y hy hxy => ?_⟩
  · rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    · obtain ⟨c, h1, h2⟩ := hL x hx y hy hxy
      have := mul_nonneg (h c h1) (sub_pos.2 hxy).le
      linarith
  · have h1 := (hf x hx).hasDerivWithinAt (s := Ioo a b)
    have h2 := h.derivWithin_nonneg (x := x)
    rwa [h1.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hx)] at h2
  · obtain ⟨c, h1, h2⟩ := hL x hx y hy hxy
    have := mul_pos (h c h1) (sub_pos.2 hxy)
    linarith

/-- `f' > 0` is not necessary: `x³` is strictly increasing and has the
derivative `0` at `0`. -/
theorem cube_increasing : StrictMono (fun x : ℝ => x ^ 3) ∧
    HasDerivAt (fun x : ℝ => x ^ 3) 0 0 :=
  ⟨Odd.strictMono_pow (by decide), by simpa using hasDerivAt_pow 3 (0 : ℝ)⟩

/-! ## L'Hôpital's rule -/

/-- **L'Hôpital's rule for `0/0`.** Here `x → a`, from both sides or from
one, or `x → ±∞`. If `f → 0`, `g → 0`, `g' ≠ 0` near the limit point, and
`f'/g'` has a limit `m` (a number or `±∞`), then `f/g` has the same limit. -/
theorem lhopital {l m : Filter ℝ} {a : ℝ}
    (hl : l = 𝓝[≠] a ∨ l = 𝓝[>] a ∨ l = 𝓝[<] a ∨ l = atTop ∨ l = atBot)
    {f f' g g' : ℝ → ℝ} (hf : ∀ᶠ x in l, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in l, HasDerivAt g (g' x) x) (h0 : ∀ᶠ x in l, g' x ≠ 0)
    (hf0 : Tendsto f l (𝓝 0)) (hg0 : Tendsto g l (𝓝 0))
    (h : Tendsto (fun x => f' x / g' x) l m) :
    Tendsto (fun x => f x / g x) l m := by
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · exact HasDerivAt.lhopital_zero_nhdsNE hf hg h0 hf0 hg0 h
  · exact HasDerivAt.lhopital_zero_nhdsGT hf hg h0 hf0 hg0 h
  · exact HasDerivAt.lhopital_zero_nhdsLT hf hg h0 hf0 hg0 h
  · exact HasDerivAt.lhopital_zero_atTop hf hg h0 hf0 hg0 h
  · exact HasDerivAt.lhopital_zero_atBot hf hg h0 hf0 hg0 h

/-- The case `g → ∞` for a one-sided approach: every neighbourhood contains a
point `c` and, for all later `x`, the whole segment between `c` and `x`. On
this segment `cauchy` gives
`f x / g x - L = (q - L) + (f c - q g c) / g x`, where `q` is a value of
`f'/g'`. -/
private theorem lhopital_infinite_aux {l : Filter ℝ}
    (hl : ∀ s ∈ l, ∃ c ∈ s, ∀ᶠ x in l, x ≠ c ∧ uIcc c x ⊆ s)
    {f f' g g' : ℝ → ℝ} {L : ℝ} (hf : ∀ᶠ x in l, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in l, HasDerivAt g (g' x) x) (h0 : ∀ᶠ x in l, g' x ≠ 0)
    (hinf : Tendsto (fun x => |g x|) l atTop)
    (h : Tendsto (fun x => f' x / g' x) l (𝓝 L)) :
    Tendsto (fun x => f x / g x) l (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_nhds.1 h) (ε / 2) (half_pos hε)
  obtain ⟨c, _, h2⟩ := hl _ (hf.and (hg.and (h0.and h1)))
  set M := |f c| + (|L| + ε / 2) * |g c| with hM
  have hM0 : 0 ≤ M := by positivity
  filter_upwards [h2, hinf.eventually_gt_atTop (2 * M / ε),
    hinf.eventually_gt_atTop 0] with x hx hgx hg0
  obtain ⟨hxc, hsub⟩ := hx
  -- Cauchy's theorem between `c` and `x`
  have hC : ∃ ξ ∈ uIcc c x, (f x - f c) * g' ξ = (g x - g c) * f' ξ := by
    rcases lt_or_gt_of_ne hxc with hlt | hlt
    · rw [uIcc_of_ge hlt.le] at hsub ⊢
      obtain ⟨ξ, h3, h4⟩ := cauchy hlt
        (fun t ht => (hsub ht).1.continuousAt.continuousWithinAt)
        (fun t ht => (hsub ht).2.1.continuousAt.continuousWithinAt)
        (fun t ht => (hsub (Ioo_subset_Icc_self ht)).1)
        (fun t ht => (hsub (Ioo_subset_Icc_self ht)).2.1)
      exact ⟨ξ, Ioo_subset_Icc_self h3, by linarith⟩
    · rw [uIcc_of_le hlt.le] at hsub ⊢
      obtain ⟨ξ, h3, h4⟩ := cauchy hlt
        (fun t ht => (hsub ht).1.continuousAt.continuousWithinAt)
        (fun t ht => (hsub ht).2.1.continuousAt.continuousWithinAt)
        (fun t ht => (hsub (Ioo_subset_Icc_self ht)).1)
        (fun t ht => (hsub (Ioo_subset_Icc_self ht)).2.1)
      exact ⟨ξ, Ioo_subset_Icc_self h3, by linarith⟩
  obtain ⟨ξ, h3, h4⟩ := hC
  obtain ⟨_, _, h5, h6⟩ := hsub h3
  rw [Real.dist_eq] at h6 ⊢
  set q := f' ξ / g' ξ with hq
  have h7 : f x = f c + q * (g x - g c) := by
    rw [hq]; field_simp; linarith
  have hgx0 : g x ≠ 0 := abs_pos.1 hg0
  have h8 : f x / g x - L = (q - L) + (f c - q * g c) / g x := by
    rw [h7]; field_simp; ring
  have h9 : |q| ≤ |L| + ε / 2 := by
    have := abs_sub_abs_le_abs_sub q L
    linarith
  have h10 : |f c - q * g c| ≤ M := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, hM]
    gcongr
  have h11 : |(f c - q * g c) / g x| < ε / 2 := by
    rw [abs_div, div_lt_iff₀ hg0]
    rw [div_lt_iff₀ hε] at hgx
    linarith
  rw [h8]
  linarith [abs_add_le (q - L) ((f c - q * g c) / g x)]

/-- **L'Hôpital's rule for `|g| → ∞`.** Nothing is asked of `f` but its
derivative. If `f'/g'` tends to a number `L`, so does `f/g`. -/
theorem lhopital_infinite {l : Filter ℝ} {a : ℝ}
    (hl : l = 𝓝[≠] a ∨ l = 𝓝[>] a ∨ l = 𝓝[<] a ∨ l = atTop ∨ l = atBot)
    {f f' g g' : ℝ → ℝ} {L : ℝ} (hf : ∀ᶠ x in l, HasDerivAt f (f' x) x)
    (hg : ∀ᶠ x in l, HasDerivAt g (g' x) x) (h0 : ∀ᶠ x in l, g' x ≠ 0)
    (hinf : Tendsto (fun x => |g x|) l atTop)
    (h : Tendsto (fun x => f' x / g' x) l (𝓝 L)) :
    Tendsto (fun x => f x / g x) l (𝓝 L) := by
  have hR : ∀ s ∈ 𝓝[>] a, ∃ c ∈ s, ∀ᶠ x in 𝓝[>] a,
      x ≠ c ∧ uIcc c x ⊆ s := by
    intro s hs
    obtain ⟨u, hu, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
    obtain ⟨c, h1, h2⟩ := exists_between (mem_Ioi.1 hu)
    refine ⟨c, hs ⟨h1, h2⟩, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT h1] with x hx
    refine ⟨hx.2.ne, ?_⟩
    rw [uIcc_of_ge hx.2.le]
    exact fun t ht => hs ⟨hx.1.trans_le ht.1, ht.2.trans_lt h2⟩
  have hLe : ∀ s ∈ 𝓝[<] a, ∃ c ∈ s, ∀ᶠ x in 𝓝[<] a,
      x ≠ c ∧ uIcc c x ⊆ s := by
    intro s hs
    obtain ⟨u, hu, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hs
    obtain ⟨c, h1, h2⟩ := exists_between (mem_Iio.1 hu)
    refine ⟨c, hs ⟨h1, h2⟩, ?_⟩
    filter_upwards [Ioo_mem_nhdsLT h2] with x hx
    refine ⟨hx.1.ne', ?_⟩
    rw [uIcc_of_le hx.1.le]
    exact fun t ht => hs ⟨h1.trans_le ht.1, ht.2.trans_lt hx.2⟩
  rcases hl with rfl | rfl | rfl | rfl | rfl
  · rw [← nhdsLT_sup_nhdsGT] at *
    simp only [eventually_sup, tendsto_sup] at *
    exact ⟨lhopital_infinite_aux hLe hf.1 hg.1 h0.1 hinf.1 h.1,
      lhopital_infinite_aux hR hf.2 hg.2 h0.2 hinf.2 h.2⟩
  · exact lhopital_infinite_aux hR hf hg h0 hinf h
  · exact lhopital_infinite_aux hLe hf hg h0 hinf h
  · refine lhopital_infinite_aux (fun s hs => ?_) hf hg h0 hinf h
    obtain ⟨c, hc⟩ := mem_atTop_sets.1 hs
    refine ⟨c, hc c le_rfl, ?_⟩
    filter_upwards [eventually_gt_atTop c] with x hx
    refine ⟨hx.ne', ?_⟩
    rw [uIcc_of_le hx.le]
    exact fun t ht => hc t ht.1
  · refine lhopital_infinite_aux (fun s hs => ?_) hf hg h0 hinf h
    obtain ⟨c, hc⟩ := mem_atBot_sets.1 hs
    refine ⟨c, hc c le_rfl, ?_⟩
    filter_upwards [eventually_lt_atBot c] with x hx
    refine ⟨hx.ne, ?_⟩
    rw [uIcc_of_ge hx.le]
    exact fun t ht => hc t ht.2

/-- `(1 - cos x)/x² → 1/2` as `x → 0`, by the rule: the quotient of the
derivatives is `sin x / (2x)`. -/
theorem lhopital_example :
    Tendsto (fun x : ℝ => (1 - Real.cos x) / x ^ 2) (𝓝[≠] 0)
      (𝓝 (1 / 2)) := by
  refine lhopital (a := 0) (f' := Real.sin) (g' := fun x => 2 * x)
    (Or.inl rfl) (Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => ?_) ?_ ?_ ?_ ?_
  · simpa using (Real.hasDerivAt_cos x).const_sub 1
  · simpa using hasDerivAt_pow 2 x
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero two_ne_zero hx
  · have : Continuous fun x : ℝ => 1 - Real.cos x := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · have : Continuous fun x : ℝ => x ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · have h2 := two_limits.1.const_mul (1 / 2 : ℝ)
    rw [mul_one] at h2
    refine h2.congr fun x => ?_
    rw [div_mul_div_comm, one_mul]

/-- **The order of growth**: for every `α > 0`, `ln x / x^α → 0` and
`x^α / eˣ → 0` as `x → ∞`. The first is the rule: the quotient of the
derivatives is `1/(α x^α)`. The second is the first after `x = ln u`. -/
theorem growth {α : ℝ} (hα : 0 < α) :
    Tendsto (fun x => Real.log x / x ^ α) atTop (𝓝 0) ∧
      Tendsto (fun x => x ^ α / Real.exp x) atTop (𝓝 0) := by
  have key : ∀ α : ℝ, 0 < α →
      Tendsto (fun x => Real.log x / x ^ α) atTop (𝓝 0) := by
    intro α hα
    refine lhopital_infinite (a := 0) (f' := fun x => x⁻¹)
      (g' := fun x => α * x ^ (α - 1))
      (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) ?_ ?_ ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact Real.hasDerivAt_log hx.ne'
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact (mul_pos hα (Real.rpow_pos_of_pos hx _)).ne'
    · exact tendsto_abs_atTop_atTop.comp (tendsto_rpow_atTop hα)
    · have h1 : Tendsto (fun x : ℝ => (α * x ^ α)⁻¹) atTop (𝓝 0) :=
        ((tendsto_rpow_atTop hα).const_mul_atTop hα).inv_tendsto_atTop
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [Real.rpow_sub_one hx.ne']
      field_simp
  refine ⟨key α hα, ?_⟩
  have h1 := ((key (1 / α) (by positivity)).comp Real.tendsto_exp_atTop)
  have h2 := h1.rpow_const (p := α) (Or.inr hα.le)
  rw [Real.zero_rpow hα.ne'] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply, Real.log_exp]
  rw [Real.div_rpow hx.le (Real.rpow_nonneg (Real.exp_pos x).le _),
    ← Real.rpow_mul (Real.exp_pos x).le, one_div,
    inv_mul_cancel₀ hα.ne', Real.rpow_one]

/-- **Check the form first.** At `0` the quotient `cos x / (1 + x)` is not
`0/0`: its limit is `1`, while the quotient of the derivatives tends to
`0`. -/
theorem lhopital_form :
    Tendsto (fun x : ℝ => Real.cos x / (1 + x)) (𝓝[≠] 0) (𝓝 1) ∧
      Tendsto (fun x : ℝ => -Real.sin x / 1) (𝓝[≠] 0) (𝓝 0) := by
  constructor
  · have h : ContinuousAt (fun x : ℝ => Real.cos x / (1 + x)) 0 := by
      have h1 : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
      exact Real.continuous_cos.continuousAt.div h1 (by norm_num)
    have h1 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h1
  · have h : Continuous fun x : ℝ => -Real.sin x / 1 := by fun_prop
    simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))

/-- **The rule works in one direction only.** `x² sin(1/x) / x → 0`, but the
quotient of the derivatives, `2x sin(1/x) - cos(1/x)`, has no limit at
`0`. -/
theorem lhopital_no_converse :
    Tendsto (fun x : ℝ => x ^ 2 * Real.sin (1 / x) / x) (𝓝[≠] 0) (𝓝 0) ∧
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun x => x ^ 2 * Real.sin (1 / x))
      (2 * x * Real.sin (1 / x) - Real.cos (1 / x)) x) ∧
    ∀ L : ℝ, ¬ Tendsto (fun x : ℝ =>
      2 * x * Real.sin (1 / x) - Real.cos (1 / x)) (𝓝[≠] 0) (𝓝 L) := by
  refine ⟨?_, fun x hx => ?_, fun L hL => ?_⟩
  · have h1 : Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left
        nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ 0 := hx
    have e : x ^ 2 * Real.sin (1 / x) / x = x * Real.sin (1 / x) := by
      field_simp
    rw [e, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
  · have h1 : HasDerivAt (fun x : ℝ => 1 / x) (-(x ^ 2)⁻¹) x := by
      simpa [one_div] using hasDerivAt_inv hx
    have h2 := (hasDerivAt_pow 2 x).mul h1.sin
    refine h2.congr_deriv ?_
    norm_num
    field_simp
    ring
  · have key : ∀ m : ℕ, Tendsto
        (fun n : ℕ => 1 / ((2 * (n : ℝ) + 1 + m) * Real.pi)) atTop
        (𝓝[≠] 0) := by
      intro m
      have h1 : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1 + m) * Real.pi)
          atTop atTop := by
        refine Tendsto.atTop_mul_const Real.pi_pos ?_
        refine tendsto_atTop_add_const_right _ _ ?_
        refine tendsto_atTop_add_const_right _ _ ?_
        exact tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · refine h1.inv_tendsto_atTop.congr fun n => ?_
        rw [Pi.inv_apply, one_div]
      · have : 0 < (2 * (n : ℝ) + 1 + m) * Real.pi := by positivity
        exact (one_div_pos.2 this).ne'
    have hodd := hL.comp (key 0)
    have heven := hL.comp (key 1)
    have h1 : L = 1 := by
      refine tendsto_nhds_unique hodd (tendsto_const_nhds.congr fun n => ?_)
      have e : (2 * (n : ℝ) + 1 + (0 : ℕ)) * Real.pi =
          n * (2 * Real.pi) + Real.pi := by push_cast; ring
      simp only [Function.comp_apply, one_div_one_div, e]
      rw [Real.sin_add_pi, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
      have : Real.sin (n * (2 * Real.pi)) = 0 := by
        have := Real.sin_nat_mul_pi (2 * n)
        push_cast at this
        rwa [show (2 * (n : ℝ)) * Real.pi = n * (2 * Real.pi) by ring]
          at this
      rw [this]; ring
    have h2 : L = -1 := by
      refine tendsto_nhds_unique heven
        (tendsto_const_nhds.congr fun n => ?_)
      have e : (2 * (n : ℝ) + 1 + (1 : ℕ)) * Real.pi =
          ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      simp only [Function.comp_apply, one_div_one_div, e]
      rw [Real.cos_nat_mul_two_pi]
      have : Real.sin (((n + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        have := Real.sin_nat_mul_pi (2 * (n + 1))
        push_cast at this ⊢
        rwa [show (2 * ((n : ℝ) + 1)) * Real.pi =
          (n + 1) * (2 * Real.pi) by ring] at this
      rw [this]; ring
    linarith

/-! ## Taylor's formula -/

section Factorials

open scoped Nat

section Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The polynomial with the coefficients `c k / k!`: its derivative is the
polynomial of the shifted coefficients. -/
private theorem poly_deriv (c : ℕ → E) (m : ℕ) (h : ℝ) :
    HasDerivAt
      (fun h : ℝ => ∑ k ∈ Finset.range (m + 1), (h ^ k / k !) • c k)
      (∑ k ∈ Finset.range m, (h ^ k / k !) • c (k + 1)) h := by
  have h1 : (fun h : ℝ => ∑ k ∈ Finset.range (m + 1), (h ^ k / k !) • c k) =
      fun h : ℝ => (∑ k ∈ Finset.range m,
        (h ^ (k + 1) / (k + 1)!) • c (k + 1)) + c 0 := by
    funext h
    rw [Finset.sum_range_succ']
    simp
  rw [h1]
  refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun k _ => ?_)
  refine HasDerivAt.smul_const ?_ _
  have h2 := (hasDerivAt_pow (k + 1) h).div_const (((k + 1)! : ℕ) : ℝ)
  refine h2.congr_deriv ?_
  rw [Nat.factorial_succ]
  push_cast
  have : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- **The Taylor polynomial** with the coefficients `c k / k!` has at `0` the
derivatives `c 0, c 1, …, c n`: it meets a function in its value and in its
first `n` derivatives. -/
theorem taylor_polynomial (c : ℕ → E) {n j : ℕ} (hj : j ≤ n) :
    iteratedDeriv j
      (fun h : ℝ => ∑ k ∈ Finset.range (n + 1), (h ^ k / k !) • c k) 0 =
      c j := by
  induction j generalizing c n with
  | zero =>
    rw [iteratedDeriv_zero, Finset.sum_range_succ']
    simp
  | succ j ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 : deriv (fun h : ℝ =>
        ∑ k ∈ Finset.range (m + 1 + 1), (h ^ k / k !) • c k) =
        fun h : ℝ => ∑ k ∈ Finset.range (m + 1),
          (h ^ k / k !) • c (k + 1) :=
      funext fun h => (poly_deriv c (m + 1) h).deriv
    rw [iteratedDeriv_succ', h1]
    exact ih (fun k => c (k + 1)) (by omega)

/-- If `R' = o(hᵐ)` and `R 0 = 0`, then `R = o(hᵐ⁺¹)`: the mean value
inequality. -/
private theorem little_o_of_deriv {R R' : ℝ → E} {m : ℕ}
    (hR : ∀ᶠ h in 𝓝 0, HasDerivAt R (R' h) h) (h0 : R 0 = 0)
    (ho : R' =o[𝓝 0] fun h => h ^ m) :
    R =o[𝓝 0] fun h => h ^ (m + 1) := by
  rw [isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff_ball.1 (hR.and (ho.def hc))
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  have hsub : ∀ t ∈ Metric.closedBall (0 : ℝ) |h|, t ∈ Metric.ball 0 δ := by
    intro t ht
    rw [mem_closedBall_zero_iff] at ht
    rw [mem_ball_zero_iff] at hh ⊢
    exact ht.trans_lt hh
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := R) (f' := R') (C := c * |h| ^ m) (x := 0) (y := h)
    (fun t ht => (hball t (hsub t ht)).1.hasDerivWithinAt)
    (fun t ht => ?_) (convex_closedBall (0 : ℝ) |h|)
    (Metric.mem_closedBall_self (abs_nonneg h)) (by simp)
  · rw [h0, sub_zero, sub_zero, Real.norm_eq_abs] at h1
    rw [norm_pow, Real.norm_eq_abs, pow_succ, ← mul_assoc]
    exact h1
  · refine (hball t (hsub t ht)).2.trans ?_
    rw [norm_pow]
    rw [mem_closedBall_zero_iff] at ht
    gcongr

/-- **Taylor's formula with Peano's remainder.** `F 0 = f`, and `F 1`, `F 2`,
… are its successive derivatives: up to the order `n` near `a`, of the order
`n + 1` at `a` alone. The values may be vectors. Then
`f (a + h) = ∑ hᵏ/k! F k a + o(hⁿ⁺¹)`, the sum over `k ≤ n + 1`. -/
theorem taylor_peano {n : ℕ} {F : ℕ → ℝ → E} {a : ℝ}
    (hF : ∀ k < n, ∀ᶠ t in 𝓝 a, HasDerivAt (F k) (F (k + 1) t) t)
    (hn : HasDerivAt (F n) (F (n + 1) a) a) :
    (fun h => F 0 (a + h) -
      ∑ k ∈ Finset.range (n + 2), (h ^ k / k !) • F k a)
      =o[𝓝 0] fun h => h ^ (n + 1) := by
  induction n generalizing F with
  | zero =>
    have h1 := (derivative_definition (F 0) (F 1 a) a).1.1 hn
    simpa [Finset.sum_range_succ] using h1
  | succ n ih =>
    have h1 := ih (F := fun k => F (k + 1))
      (fun k hk => hF (k + 1) (by omega)) hn
    refine little_o_of_deriv ?_ ?_ h1
    · have h2 := hF 0 (by omega)
      have h3 : Tendsto (fun h : ℝ => a + h) (𝓝 0) (𝓝 a) := by
        have h : Continuous fun h : ℝ => a + h := by fun_prop
        simpa using h.tendsto 0
      filter_upwards [h3.eventually h2] with h hh
      exact (hh.comp_const_add a h).sub (poly_deriv (fun k => F k a) _ h)
    · rw [Finset.sum_range_succ']
      simp

/-- A polynomial of degree at most `n` that is `o(hⁿ)` has only zero
coefficients: look at the constant term, divide by `h`, repeat. -/
private theorem poly_zero {n : ℕ} {e : ℕ → E}
    (h : (fun h : ℝ => ∑ k ∈ Finset.range (n + 1), h ^ k • e k)
      =o[𝓝[≠] 0] fun h => h ^ n) : ∀ k ≤ n, e k = 0 := by
  induction n generalizing e with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      one_smul] at h
    exact tendsto_nhds_unique tendsto_const_nhds
      ((isLittleO_one_iff ℝ).1 h)
  | succ n ih =>
    have h0 : e 0 = 0 := by
      have h1 : Tendsto (fun h : ℝ =>
          ∑ k ∈ Finset.range (n + 1 + 1), h ^ k • e k) (𝓝[≠] 0)
          (𝓝 (e 0)) := by
        have h2 : Continuous fun h : ℝ =>
          ∑ k ∈ Finset.range (n + 1 + 1), h ^ k • e k := by fun_prop
        have h3 := (h2.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
        have h4 : ∑ k ∈ Finset.range (n + 1 + 1), (0 : ℝ) ^ k • e k =
            e 0 := by
          rw [Finset.sum_range_succ']; simp
        rwa [h4] at h3
      have h5 : Tendsto (fun h : ℝ => h ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
        have : Continuous fun h : ℝ => h ^ (n + 1) := by fun_prop
        simpa using (this.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := {0}ᶜ))
      exact tendsto_nhds_unique h1 (h.isBigO.trans_tendsto h5)
    have h1 := (isBigO_refl (fun h : ℝ => h⁻¹) (𝓝[≠] 0)).smul_isLittleO h
    have h2 : (fun h : ℝ => ∑ k ∈ Finset.range (n + 1), h ^ k • e (k + 1))
        =o[𝓝[≠] 0] fun h => h ^ n := by
      refine h1.congr' ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≠ 0 := ht
        rw [Finset.sum_range_succ', h0, smul_zero, add_zero,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_smul]
        congr 1
        field_simp
        ring
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : t ≠ 0 := ht
        rw [smul_eq_mul]
        field_simp
        ring
    intro k hk
    cases k with
    | zero => exact h0
    | succ k => exact ih h2 k (by omega)

/-- **The expansion is unique.** If a polynomial of degree at most `n` meets
`f (a + h)` up to `o(hⁿ)`, its coefficients are determined. So an expansion
found in any way is Taylor's. -/
theorem expansion_unique {n : ℕ} {f : ℝ → E} {c d : ℕ → E} {a : ℝ}
    (hc : (fun h : ℝ => f (a + h) -
      ∑ k ∈ Finset.range (n + 1), h ^ k • c k) =o[𝓝 0] fun h => h ^ n)
    (hd : (fun h : ℝ => f (a + h) -
      ∑ k ∈ Finset.range (n + 1), h ^ k • d k) =o[𝓝 0] fun h => h ^ n) :
    ∀ k ≤ n, c k = d k := by
  have h1 := (hd.sub hc).mono (nhdsWithin_le_nhds (s := {0}ᶜ))
  have h2 : (fun h : ℝ =>
      ∑ k ∈ Finset.range (n + 1), h ^ k • (c k - d k))
      =o[𝓝[≠] 0] fun h => h ^ n := by
    refine h1.congr_left fun h => ?_
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  exact fun k hk => sub_eq_zero.1 (poly_zero h2 k hk)

end Taylor

/-- Rolle used `n + 1` times: `G 0 = G 1 = … = G n = 0` at `a`, and `G 0 = 0`
at `x` too; then the derivative of order `n + 1` vanishes somewhere
between. -/
private theorem rolle_repeated {n : ℕ} {G : ℕ → ℝ → ℝ} {a x : ℝ}
    (hax : a ≠ x) (hc : ∀ k ≤ n, ContinuousOn (G k) (uIcc a x))
    (hG : ∀ k ≤ n, ∀ t ∈ uIoo a x, HasDerivAt (G k) (G (k + 1) t) t)
    (h0 : ∀ k ≤ n, G k a = 0) (hx : G 0 x = 0) :
    ∃ c ∈ uIoo a x, G (n + 1) c = 0 := by
  have step : ∀ k ≤ n, ∀ y ∈ uIcc a x, a ≠ y → G k y = 0 →
      ∃ c ∈ uIoo a y, G (k + 1) c = 0 := by
    intro k hk y hy hay h1
    have hsub : uIcc a y ⊆ uIcc a x := uIcc_subset_uIcc_left hy
    have hsub' : uIoo a y ⊆ uIoo a x := by
      rcases lt_or_gt_of_ne hay with h | h
      · have hax' : a ≤ x := by
          by_contra hlt
          rw [uIcc_of_ge (not_le.1 hlt).le] at hy
          exact absurd hy.2 (not_le.2 h)
        rw [uIoo_of_le h.le, uIoo_of_le hax']
        rw [uIcc_of_le hax'] at hy
        exact Ioo_subset_Ioo_right hy.2
      · have hax' : x ≤ a := by
          by_contra hlt
          rw [uIcc_of_le (not_le.1 hlt).le] at hy
          exact absurd hy.1 (not_le.2 h)
        rw [uIoo_of_ge h.le, uIoo_of_ge hax']
        rw [uIcc_of_ge hax'] at hy
        exact Ioo_subset_Ioo_left hy.1
    rcases lt_or_gt_of_ne hay with h | h
    · rw [uIoo_of_le h.le] at hsub' ⊢
      rw [uIcc_of_le h.le] at hsub
      exact rolle h ((hc k hk).mono hsub) (by rw [h0 k hk, h1])
        (fun t ht => hG k hk t (hsub' ht))
    · rw [uIoo_of_ge h.le] at hsub' ⊢
      rw [uIcc_of_ge h.le] at hsub
      exact rolle h ((hc k hk).mono hsub) (by rw [h0 k hk, h1])
        (fun t ht => hG k hk t (hsub' ht))
  have key : ∀ k ≤ n, ∃ c ∈ uIoo a x, G (k + 1) c = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => step 0 (Nat.zero_le _) x right_mem_uIcc hax hx
    | succ k ih =>
      intro hk
      obtain ⟨c, h1, h2⟩ := ih (by omega)
      have hca : a ≠ c := by
        rintro rfl
        rcases le_total a x with h | h
        · rw [uIoo_of_le h] at h1; exact lt_irrefl _ h1.1
        · rw [uIoo_of_ge h] at h1; exact lt_irrefl _ h1.2
      obtain ⟨d, h3, h4⟩ :=
        step (k + 1) hk c (uIoo_subset_uIcc_self h1) hca h2
      refine ⟨d, ?_, h4⟩
      rcases le_total a x with h | h
      · rw [uIoo_of_le h] at h1 ⊢
        rw [uIoo_of_le h1.1.le] at h3
        exact ⟨h3.1, h3.2.trans h1.2⟩
      · rw [uIoo_of_ge h] at h1 ⊢
        rw [uIoo_of_ge h1.2.le] at h3
        exact ⟨h1.1.trans h3.1, h3.2⟩
  exact key n le_rfl

/-- **Taylor's formula with Lagrange's remainder.** `F 0 = f`, and `F 1`, …,
`F n` are its successive derivatives, continuous between `a` and `x` with the
ends; the derivative `F (n + 1)` exists strictly between. Then the error of
the Taylor polynomial is the next term, taken at some point `c` strictly
between `a` and `x`. -/
theorem taylor_lagrange {n : ℕ} {F : ℕ → ℝ → ℝ} {a x : ℝ} (hax : a ≠ x)
    (hc : ∀ k ≤ n, ContinuousOn (F k) (uIcc a x))
    (hF : ∀ k ≤ n, ∀ t ∈ uIoo a x, HasDerivAt (F k) (F (k + 1) t) t) :
    ∃ c ∈ uIoo a x, F 0 x =
      ∑ k ∈ Finset.range (n + 1), (x - a) ^ k / k ! * F k a +
        (x - a) ^ (n + 1) / (n + 1)! * F (n + 1) c := by
  have hxa : (x - a) ^ (n + 1) ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hax.symm)
  have hfac : (((n + 1)! : ℕ) : ℝ) ≠ 0 := by positivity
  -- the constant that makes the error vanish at `x`
  set K : ℝ := (F 0 x - ∑ k ∈ Finset.range (n + 1),
    (x - a) ^ k / k ! * F k a) * (n + 1)! / (x - a) ^ (n + 1) with hK
  let d : ℕ → ℝ := fun k => if k ≤ n then F k a else K
  let P : ℕ → ℝ → ℝ := fun k t =>
    ∑ j ∈ Finset.range (n + 2 - k), ((t - a) ^ j / j !) • d (j + k)
  have hP : ∀ k ≤ n, ∀ t, HasDerivAt (P k) (P (k + 1) t) t := by
    intro k hk t
    have h1 := (poly_deriv (fun j => d (j + k)) (n + 1 - k)
      (t - a)).comp_sub_const t a
    have e1 : n + 1 - k + 1 = n + 2 - k := by omega
    have e2 : n + 2 - (k + 1) = n + 1 - k := by omega
    simp only [P, e2]
    rw [e1] at h1
    refine h1.congr_deriv (Finset.sum_congr rfl fun j _ => ?_)
    rw [show j + 1 + k = j + (k + 1) by ring]
  have hP0 : ∀ k ≤ n, P k a = F k a := by
    intro k hk
    have e1 : n + 2 - k = (n + 1 - k) + 1 := by omega
    simp only [P, e1, sub_self]
    rw [Finset.sum_range_succ']
    simp [d, hk]
  have hPx : P 0 x = F 0 x := by
    simp only [P, Nat.sub_zero, add_zero, smul_eq_mul]
    rw [Finset.sum_range_succ]
    have h1 : ∑ j ∈ Finset.range (n + 1), (x - a) ^ j / j ! * d j =
        ∑ j ∈ Finset.range (n + 1), (x - a) ^ j / j ! * F j a := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have : j ≤ n := by
        have := Finset.mem_range.1 hj; omega
      simp [d, this]
    have h2 : d (n + 1) = K := by simp [d]
    rw [h1, h2, hK]
    field_simp
    ring
  obtain ⟨c, h1, h2⟩ := rolle_repeated (n := n)
    (G := fun k t => F k t - P k t) hax
    (fun k hk => (hc k hk).sub
      (fun t _ => (hP k hk t).continuousAt.continuousWithinAt))
    (fun k hk t ht => (hF k hk t ht).sub (hP k hk t))
    (fun k hk => by rw [hP0 k hk, sub_self]) (by rw [hPx, sub_self])
  refine ⟨c, h1, ?_⟩
  have h3 : P (n + 1) c = K := by
    have e1 : n + 2 - (n + 1) = 1 := by omega
    simp only [P, e1]
    simp [d]
  have h4 : F (n + 1) c = K := by rw [← h3]; exact sub_eq_zero.1 h2
  rw [h4, hK]
  field_simp
  ring

/-! ## Five expansions -/

/-- `eʰ = ∑ hᵏ/k! + o(hⁿ)`, the sum over `k ≤ n`, here with `n + 1` for
`n`. Every derivative of `eˣ` is `eˣ`. -/
theorem expand_exp (n : ℕ) :
    (fun h => Real.exp h - ∑ k ∈ Finset.range (n + 2), h ^ k / k !)
      =o[𝓝 0] fun h => h ^ (n + 1) := by
  have h1 := taylor_peano (n := n) (F := fun _ => Real.exp) (a := 0)
    (fun k _ => Eventually.of_forall Real.hasDerivAt_exp)
    (Real.hasDerivAt_exp 0)
  simpa using h1

/-- **The derivative of the sine is the sine a quarter turn ahead**, so the
derivative of order `k` is `sin (x + k π/2)`. -/
theorem sin_quarter_turn (k : ℕ) (x : ℝ) :
    HasDerivAt (fun x => Real.sin (x + k * (Real.pi / 2)))
      (Real.sin (x + (k + 1 : ℕ) * (Real.pi / 2))) x := by
  have h1 := ((hasDerivAt_id' x).add_const (k * (Real.pi / 2))).sin
  refine h1.congr_deriv ?_
  rw [mul_one]
  push_cast
  rw [show x + (k + 1) * (Real.pi / 2) = x + k * (Real.pi / 2) + Real.pi / 2
    by ring, Real.sin_add_pi_div_two]

private theorem sin_quarter (k : ℕ) :
    Real.sin ((2 * k : ℕ) * (Real.pi / 2)) = 0 ∧
      Real.sin ((2 * k + 1 : ℕ) * (Real.pi / 2)) = (-1) ^ k := by
  constructor
  · rw [show ((2 * k : ℕ) : ℝ) * (Real.pi / 2) = k * Real.pi by
      push_cast; ring]
    exact Real.sin_nat_mul_pi k
  · rw [show ((2 * k + 1 : ℕ) : ℝ) * (Real.pi / 2) =
      k * Real.pi + Real.pi / 2 by push_cast; ring,
      Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

private theorem sin_sum (h : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 3),
      h ^ k / k ! * Real.sin (k * (Real.pi / 2)) =
    ∑ k ∈ Finset.range (n + 1),
      (-1) ^ k * h ^ (2 * k + 1) / (2 * k + 1)! := by
  induction n with
  | zero =>
    have h1 := (sin_quarter 1).1
    norm_num at h1
    simp [Finset.sum_range_succ, h1]
  | succ n ih =>
    rw [show 2 * (n + 1) + 3 = 2 * n + 3 + 1 + 1 by ring,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ _ (n + 1)]
    have h1 := (sin_quarter (n + 2)).1
    have h2 := (sin_quarter (n + 1)).2
    rw [show 2 * n + 3 + 1 = 2 * (n + 2) by ring, h1,
      show 2 * n + 3 = 2 * (n + 1) + 1 by ring, h2]
    ring

/-- `sin h = ∑ (-1)ᵏ h²ᵏ⁺¹/(2k+1)! + o(h²ⁿ⁺²)`, the sum over `k ≤ n`. -/
theorem expand_sin (n : ℕ) :
    (fun h => Real.sin h - ∑ k ∈ Finset.range (n + 1),
      (-1) ^ k * h ^ (2 * k + 1) / (2 * k + 1)!)
      =o[𝓝 0] fun h => h ^ (2 * n + 2) := by
  have h1 := taylor_peano (n := 2 * n + 1)
    (F := fun k x => Real.sin (x + k * (Real.pi / 2))) (a := 0)
    (fun k _ => Eventually.of_forall (sin_quarter_turn k))
    (sin_quarter_turn (2 * n + 1) 0)
  refine h1.congr_left fun h => ?_
  simp only [zero_add, Nat.cast_zero, zero_mul, add_zero, smul_eq_mul]
  rw [← sin_sum h n]

/-- `cos h = ∑ (-1)ᵏ h²ᵏ/(2k)! + o(h²ⁿ⁺¹)`, the sum over `k ≤ n`. -/
theorem expand_cos (n : ℕ) :
    (fun h => Real.cos h - ∑ k ∈ Finset.range (n + 1),
      (-1) ^ k * h ^ (2 * k) / (2 * k)!)
      =o[𝓝 0] fun h => h ^ (2 * n + 1) := by
  have hsum : ∀ h : ℝ, ∑ k ∈ Finset.range (2 * n + 2),
      h ^ k / k ! * Real.sin ((k + 1 : ℕ) * (Real.pi / 2)) =
      ∑ k ∈ Finset.range (n + 1), (-1) ^ k * h ^ (2 * k) / (2 * k)! := by
    intro h
    induction n with
    | zero =>
      have h1 := (sin_quarter 1).1
      norm_num at h1
      simp [Finset.sum_range_succ, one_add_one_eq_two, h1]
    | succ n ih =>
      rw [show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ _ (n + 1)]
      have h1 := (sin_quarter (n + 2)).1
      have h2 := (sin_quarter (n + 1)).2
      rw [show 2 * n + 2 + 1 + 1 = 2 * (n + 2) by ring, h1,
        show 2 * n + 2 + 1 = 2 * (n + 1) + 1 by ring, h2,
        show 2 * n + 2 = 2 * (n + 1) by ring]
      ring
  have h1 := taylor_peano (n := 2 * n)
    (F := fun k x => Real.sin (x + (k + 1 : ℕ) * (Real.pi / 2))) (a := 0)
    (fun k _ => Eventually.of_forall (sin_quarter_turn (k + 1)))
    (sin_quarter_turn (2 * n + 1) 0)
  refine h1.congr_left fun h => ?_
  simp only [zero_add, smul_eq_mul]
  rw [← hsum h, Nat.cast_one, one_mul, Real.sin_add_pi_div_two]

/-- `ln(1 + h) = ∑ (-1)ᵏ hᵏ⁺¹/(k+1) + o(hⁿ⁺¹)`, the sum over `k ≤ n`. -/
theorem expand_log (n : ℕ) :
    (fun h : ℝ => Real.log (1 + h) - ∑ k ∈ Finset.range (n + 1),
      (-1) ^ k * h ^ (k + 1) / (k + 1))
      =o[𝓝 0] fun h => h ^ (n + 1) := by
  let F : ℕ → ℝ → ℝ := fun k x => match k with
    | 0 => Real.log (1 + x)
    | k + 1 => (-1) ^ k * k ! * ((1 + x) ^ (k + 1))⁻¹
  have hF : ∀ k, ∀ x : ℝ, -1 < x → HasDerivAt (F k) (F (k + 1) x) x := by
    intro k x hx
    have h0 : (1 : ℝ) + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
      simpa using (hasDerivAt_id' x).const_add 1
    cases k with
    | zero =>
      refine (h1.log h0).congr_deriv ?_
      simp [F]
    | succ k =>
      have h2 := ((h1.fun_pow (k + 1)).fun_inv
        (pow_ne_zero (k + 1) h0)).const_mul ((-1 : ℝ) ^ k * k !)
      refine h2.congr_deriv ?_
      simp only [F, Nat.factorial_succ, add_tsub_cancel_right]
      push_cast
      field_simp
      ring
  have h1 := taylor_peano (n := n) (F := F) (a := 0)
    (fun k _ => by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)]
        with x hx
      exact hF k x hx)
    (hF n 0 (by norm_num))
  refine h1.congr_left fun h => ?_
  rw [Finset.sum_range_succ']
  simp only [F, zero_add, add_zero, Real.log_one, mul_zero, one_pow,
    inv_one, mul_one, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.factorial_succ]
  push_cast
  have : ((k ! : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((k : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- The derivatives of `(1 + x)^α`: of order `k` it is
`α (α - 1) ⋯ (α - k + 1) (1 + x)^(α - k)`. -/
private theorem power_family (α : ℝ) (k : ℕ) {x : ℝ} (hx : -1 < x) :
    HasDerivAt
      (fun x => (∏ j ∈ Finset.range k, (α - j)) * (1 + x) ^ (α - k))
      ((∏ j ∈ Finset.range (k + 1), (α - j)) *
        (1 + x) ^ (α - (k + 1 : ℕ))) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := by
    simpa using (hasDerivAt_id' x).const_add 1
  have h2 := (h1.rpow_const (p := α - k)
    (Or.inl (by linarith : (1 : ℝ) + x ≠ 0))).const_mul
    (∏ j ∈ Finset.range k, (α - j))
  refine h2.congr_deriv ?_
  rw [Finset.prod_range_succ]
  push_cast
  rw [show α - ((k : ℝ) + 1) = α - k - 1 by ring]
  ring

/-- **Newton's binomial expansion** for a real exponent:
`(1 + h)^α = ∑ C(α,k) hᵏ + o(hⁿ)`, the sum over `k ≤ n` (here `n + 1` for
`n`), with `C(α,k) = α (α - 1) ⋯ (α - k + 1)/k!`. -/
theorem expand_power (α : ℝ) (n : ℕ) :
    (fun h : ℝ => (1 + h) ^ α - ∑ k ∈ Finset.range (n + 2),
      (∏ j ∈ Finset.range k, (α - j)) / k ! * h ^ k)
      =o[𝓝 0] fun h => h ^ (n + 1) := by
  have h1 := taylor_peano (n := n) (F := fun k x =>
    (∏ j ∈ Finset.range k, (α - j)) * (1 + x) ^ (α - k)) (a := 0)
    (fun k _ => by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)]
        with x hx
      exact power_family α k hx)
    (power_family α n (by norm_num))
  refine h1.congr_left fun h => ?_
  simp only [zero_add, Finset.range_zero, Finset.prod_empty, one_mul,
    Nat.cast_zero, sub_zero, add_zero, Real.one_rpow, mul_one, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The error of `x - x³/6`** is at most `|x|⁵/120`, for every `x`. -/
theorem sin_bound (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  rcases eq_or_ne 0 x with rfl | hx
  · simp
  obtain ⟨c, _, h1⟩ := taylor_lagrange (n := 4)
    (F := fun k x => Real.sin (x + k * (Real.pi / 2))) hx
    (fun k _ t _ => (sin_quarter_turn k t).continuousAt.continuousWithinAt)
    (fun k _ t _ => sin_quarter_turn k t)
  have h2 := sin_sum x 1
  rw [show 2 * 1 + 3 = 4 + 1 by rfl] at h2
  simp only [Nat.cast_zero, zero_mul, add_zero, zero_add, sub_zero] at h1
  rw [h2] at h1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1
  rw [h1]
  have h3 := Real.abs_sin_le_one (c + 5 * (Real.pi / 2))
  rw [show x + -x ^ 3 / 6 + x ^ 5 / 120 * Real.sin (c + 5 * (Real.pi / 2)) -
    (x - x ^ 3 / 6) = x ^ 5 / 120 * Real.sin (c + 5 * (Real.pi / 2)) by ring,
    abs_mul, abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
  exact mul_le_of_le_one_right (by positivity) h3

/-- `sin 0.1 = 0.0998333…`: the two terms give `0.1 - 0.001/6`, with an error
of at most `8.34 · 10⁻⁸`. -/
theorem sin_tenth : |Real.sin 0.1 - (0.1 - 0.001 / 6)| ≤ 0.0000000834 ∧
    (0.09983333 : ℝ) < 0.1 - 0.001 / 6 ∧
    (0.1 : ℝ) - 0.001 / 6 < 0.09983334 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  have h := sin_bound 0.1
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.1)] at h
  norm_num at h ⊢
  linarith

/-- **Small angles.** At `10° = π/18` the sine is smaller than the angle by
about half a per cent: between `0.50 %` and `0.51 %`. -/
theorem small_angle :
    0.0050 * (Real.pi / 18) < Real.pi / 18 - Real.sin (Real.pi / 18) ∧
      Real.pi / 18 - Real.sin (Real.pi / 18) < 0.0051 * (Real.pi / 18) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  set θ := Real.pi / 18 with hθ
  have h3 : 0.17453 < θ := by rw [hθ]; linarith
  have h4 : θ < 0.17454 := by rw [hθ]; linarith
  have h0 : 0 < θ := by linarith
  have h := abs_le.1 (sin_bound θ)
  rw [abs_of_pos h0] at h
  have h5 : θ ^ 2 < 0.030465 := by nlinarith
  have h6 : 0.030460 < θ ^ 2 := by nlinarith
  have h7 : θ ^ 5 ≤ θ * 0.000929 := by
    have h : (θ ^ 2) ^ 2 < 0.000929 := by nlinarith
    calc θ ^ 5 = θ * (θ ^ 2) ^ 2 := by ring
      _ ≤ θ * 0.000929 := mul_le_mul_of_nonneg_left h.le h0.le
  have h8 : θ * 0.030460 < θ ^ 3 := by nlinarith
  have h9 : θ ^ 3 < θ * 0.030465 := by nlinarith
  constructor <;> nlinarith

/-- **The energy of a fast body.** `1/√(1 - β²) = 1 + β²/2 + 3β⁴/8 + o(β⁴)`.
Times `m c²` the second term is Newton's kinetic energy, and the third is the
first correction of relativity. At `β = 0.1` the correction is `0.75 %` of
Newton's term; the three terms give `1.0050375`, and the exact value is
`1.0050378…`. -/
theorem gamma_expansion :
    ((fun β : ℝ => (1 - β ^ 2) ^ (-(1 / 2) : ℝ) -
      (1 + β ^ 2 / 2 + 3 * β ^ 4 / 8)) =o[𝓝 0] fun β => β ^ 4) ∧
      (3 * 0.1 ^ 4 / 8 : ℝ) = 0.0075 * (0.1 ^ 2 / 2) ∧
      (1 + 0.1 ^ 2 / 2 + 3 * 0.1 ^ 4 / 8 : ℝ) = 1.0050375 ∧
      (1.0050378 : ℝ) < 1 / √(1 - 0.1 ^ 2) ∧
      1 / √(1 - 0.1 ^ 2) < (1.0050379 : ℝ) := by
  have h0 : (0 : ℝ) < √(1 - 0.1 ^ 2) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, by norm_num, by norm_num, ?_, ?_⟩
  rotate_left
  · rw [lt_div_iff₀ h0, ← lt_div_iff₀' (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  · rw [div_lt_iff₀ h0, ← div_lt_iff₀' (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have h1 := expand_power (-(1 / 2)) 1
  have h2 : Tendsto (fun β : ℝ => -β ^ 2) (𝓝 0) (𝓝 0) := by
    have : Continuous fun β : ℝ => -β ^ 2 := by fun_prop
    simpa using this.tendsto 0
  have h3 := h1.comp_tendsto h2
  refine (h3.congr_left fun β => ?_).congr_right fun β => ?_
  · simp only [Function.comp_apply, Finset.sum_range_succ,
      Finset.prod_range_succ, Finset.range_zero, Finset.sum_empty,
      Finset.prod_empty]
    norm_num [Nat.factorial]
    rw [← sub_eq_add_neg]
    ring
  · simp only [Function.comp_apply]
    ring

/-! ## Convexity -/

/-- Between two points of an open interval, `f y - f x = f' c (y - x)`, with
`c` between them, in either order. -/
private theorem lagrange_between {f f' : ℝ → ℝ} {a b x y : ℝ}
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hx : x ∈ Ioo a b)
    (hy : y ∈ Ioo a b) (hxy : x ≠ y) :
    ∃ c ∈ Ioo a b, (x < c ∧ c < y ∨ y < c ∧ c < x) ∧
      f y - f x = f' c * (y - x) := by
  have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x < y →
      ∃ c ∈ Ioo x y, f y - f x = f' c * (y - x) := by
    intro x hx y hy h
    have hsub : Icc x y ⊆ Ioo a b := ordConnected_Ioo.out hx hy
    exact lagrange h
      (fun t ht => (hf t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => hf t (hsub (Ioo_subset_Icc_self ht)))
  rcases lt_or_gt_of_ne hxy with h | h
  · obtain ⟨c, h1, h2⟩ := key x hx y hy h
    exact ⟨c, ⟨hx.1.trans h1.1, h1.2.trans hy.2⟩, Or.inl h1, h2⟩
  · obtain ⟨c, h1, h2⟩ := key y hy x hx h
    exact ⟨c, ⟨hy.1.trans h1.1, h1.2.trans hx.2⟩, Or.inr h1, by linarith⟩

/-- **Convex functions.** Let `f` have the derivative `f'` on an open
interval. These say the same: `f` is convex (the chords lie above the graph);
the graph lies above each of its tangents; `f'` does not decrease. If `f'`
has the derivative `f''`, they say that `f'' ≥ 0`. -/
theorem convexity {f f' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) :
    (ConvexOn ℝ (Ioo a b) f ↔
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x + f' x * (y - x) ≤ f y) ∧
    (ConvexOn ℝ (Ioo a b) f ↔ MonotoneOn f' (Ioo a b)) ∧
    ∀ f'' : ℝ → ℝ, (∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x) →
      (ConvexOn ℝ (Ioo a b) f ↔ ∀ x ∈ Ioo a b, 0 ≤ f'' x) := by
  have h12 : ConvexOn ℝ (Ioo a b) f →
      ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, f x + f' x * (y - x) ≤ f y := by
    intro h x hx y hy
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · have h1 := h.le_slope_of_hasDerivAt hx hy hxy (hf x hx)
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h1
      linarith
    · simp [hxy]
    · have h1 := h.slope_le_of_hasDerivAt hy hx hxy (hf x hx)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 hxy)] at h1
      linarith
  have h21 : (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      f x + f' x * (y - x) ≤ f y) → ConvexOn ℝ (Ioo a b) f := by
    intro h
    refine ⟨convex_Ioo a b, fun x hx y hy s t hs ht hst => ?_⟩
    have hz := convex_Ioo a b hx hy hs ht hst
    simp only [smul_eq_mul] at hz ⊢
    have h1 := mul_le_mul_of_nonneg_left (h _ hz x hx) hs
    have h2 := mul_le_mul_of_nonneg_left (h _ hz y hy) ht
    obtain rfl : t = 1 - s := by linarith
    nlinarith
  have h23 : (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      f x + f' x * (y - x) ≤ f y) → MonotoneOn f' (Ioo a b) := by
    intro h x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hxy
    · exact le_rfl
    · have h1 := h x hx y hy
      have h2 := h y hy x hx
      by_contra hlt
      nlinarith [mul_pos (sub_pos.2 (not_le.1 hlt)) (sub_pos.2 hxy)]
  have h32 : MonotoneOn f' (Ioo a b) → ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b,
      f x + f' x * (y - x) ≤ f y := by
    intro h x hx y hy
    rcases eq_or_ne x y with rfl | hxy
    · simp
    obtain ⟨c, hc, h1, h2⟩ := lagrange_between hf hx hy hxy
    rcases h1 with h1 | h1
    · have := h hx hc h1.1.le
      nlinarith [h1.1.trans h1.2]
    · have := h hc hx h1.2.le
      nlinarith [h1.1.trans h1.2]
  have e13 : ConvexOn ℝ (Ioo a b) f ↔ MonotoneOn f' (Ioo a b) :=
    ⟨fun h => h23 (h12 h), fun h => h21 (h32 h)⟩
  exact ⟨⟨h12, h21⟩, e13, fun f'' hf' => e13.trans (increasing hf').1.symm⟩

/-- **The strict version.** If `f'' > 0` on the interval, the graph lies
strictly above each tangent, except at the point of contact, and `f` is
strictly convex. The converse fails: `x⁴` is strictly convex. -/
theorem strict_convexity {f f' f'' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Ioo a b, HasDerivAt f' (f'' x) x)
    (h : ∀ x ∈ Ioo a b, 0 < f'' x) :
    (∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≠ y →
      f x + f' x * (y - x) < f y) ∧ StrictConvexOn ℝ (Ioo a b) f := by
  have hm := (increasing hf').2 h
  have h1 : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, x ≠ y →
      f x + f' x * (y - x) < f y := by
    intro x hx y hy hxy
    obtain ⟨c, hc, h1, h2⟩ := lagrange_between hf hx hy hxy
    rcases h1 with h1 | h1
    · have := hm hx hc h1.1
      nlinarith [h1.1.trans h1.2]
    · have := hm hc hx h1.2
      nlinarith [h1.1.trans h1.2]
  refine ⟨h1, convex_Ioo a b, fun x hx y hy hxy s t hs ht hst => ?_⟩
  have hz := convex_Ioo a b hx hy hs.le ht.le hst
  simp only [smul_eq_mul] at hz ⊢
  obtain rfl : t = 1 - s := by linarith
  have hzx : s * x + (1 - s) * y ≠ x := by
    intro e
    exact hxy (mul_left_cancel₀ ht.ne' (by linarith)).symm
  have hzy : s * x + (1 - s) * y ≠ y := by
    intro e
    exact hxy (mul_left_cancel₀ hs.ne' (by linarith))
  have h2 := mul_lt_mul_of_pos_left (h1 _ hz x hx hzx) hs
  have h3 := mul_lt_mul_of_pos_left (h1 _ hz y hy hzy) ht
  nlinarith

/-- The exponential lies above its tangent at `0`, strictly except at `0`:
`1 + x < eˣ` for `x ≠ 0`. -/
theorem exp_above_tangent {x : ℝ} (hx : x ≠ 0) : 1 + x < Real.exp x := by
  obtain ⟨b, hb⟩ : ∃ b, |x| < b := exists_gt _
  have hb' := abs_lt.1 hb
  have h := (strict_convexity (a := -b) (b := b) (f := Real.exp)
    (fun x _ => Real.hasDerivAt_exp x) (fun x _ => Real.hasDerivAt_exp x)
    (fun x _ => Real.exp_pos x)).1 0
    ⟨by linarith [abs_nonneg x], by linarith [abs_nonneg x]⟩ x hb' hx.symm
  simpa using h

/-! ## Extrema -/

/-- The sign of `f (a + h) - f a` is the sign of `hⁿ f⁽ⁿ⁾(a)`. -/
private theorem sign_near {n : ℕ} {F : ℕ → ℝ → ℝ} {a : ℝ}
    (hF : ∀ k < n, ∀ᶠ t in 𝓝 a, HasDerivAt (F k) (F (k + 1) t) t)
    (hn : HasDerivAt (F n) (F (n + 1) a) a)
    (h0 : ∀ k, 1 ≤ k → k ≤ n → F k a = 0) (hne : F (n + 1) a ≠ 0) :
    ∀ᶠ h in 𝓝[≠] 0,
      0 < (F 0 (a + h) - F 0 a) * (h ^ (n + 1) * F (n + 1) a) := by
  have h1 := taylor_peano hF hn
  set c := F (n + 1) a with hc
  have hfac : (0 : ℝ) < ((n + 1)! : ℕ) := by positivity
  have hs : ∀ h : ℝ, ∑ k ∈ Finset.range (n + 2), (h ^ k / k !) • F k a =
      F 0 a + h ^ (n + 1) / (n + 1)! * c := by
    intro h
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have : ∑ k ∈ Finset.range n, (h ^ (k + 1) / (k + 1)!) • F (k + 1) a =
        0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have := Finset.mem_range.1 hk
      rw [h0 (k + 1) (by omega) (by omega), smul_zero]
    rw [this]
    simp [hc]
  have h2 := h1.def (c := |c| / (2 * (n + 1)!))
    (div_pos (abs_pos.2 hne) (by positivity))
  filter_upwards [h2.filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ)),
    self_mem_nhdsWithin] with h hh hne0
  have hne0' : h ≠ 0 := hne0
  rw [hs, Real.norm_eq_abs, Real.norm_eq_abs] at hh
  have hp : 0 < |h ^ (n + 1)| := abs_pos.2 (pow_ne_zero _ hne0')
  set p := h ^ (n + 1) with hpdef
  set r := F 0 (a + h) - (F 0 a + p / (n + 1)! * c) with hr
  have e : F 0 (a + h) - F 0 a = p / (n + 1)! * c + r := by
    rw [hr]; ring
  rw [e]
  have h3 : |r * (p * c)| ≤ (p * c) ^ 2 / (2 * (n + 1)!) := by
    rw [abs_mul]
    calc |r| * |p * c| ≤ |c| / (2 * (n + 1)!) * |p| * |p * c| := by gcongr
      _ = (|p * c| * |p * c|) / (2 * (n + 1)!) := by
          rw [abs_mul]; ring
      _ = (p * c) ^ 2 / (2 * (n + 1)!) := by rw [abs_mul_abs_self]; ring
  have h4 : 0 < (p * c) ^ 2 := by
    have : p * c ≠ 0 := mul_ne_zero (abs_pos.1 hp) hne
    positivity
  have h5 := (abs_le.1 h3).1
  have h6 : (p / (n + 1)! * c + r) * (p * c) =
      (p * c) ^ 2 / (n + 1)! + r * (p * c) := by ring
  have h7 : (p * c) ^ 2 / (n + 1)! = 2 * ((p * c) ^ 2 / (2 * (n + 1)!)) := by
    field_simp
  have h8 : 0 < (p * c) ^ 2 / (2 * (n + 1)!) := by positivity
  rw [h6, h7]
  linarith

/-- **The first derivative that does not vanish decides.** Let `F 0 = f` with
its successive derivatives `F 1, F 2, …`, all zero at `a` up to the order
`n`, while the one of order `n + 1` is not. If `n + 1` is even, `f` has a
strict minimum at `a` when this derivative is positive and a strict maximum
when it is negative. If `n + 1` is odd, there is no extremum. -/
theorem first_nonzero_derivative {n : ℕ} {F : ℕ → ℝ → ℝ} {a : ℝ}
    (hF : ∀ k < n, ∀ᶠ t in 𝓝 a, HasDerivAt (F k) (F (k + 1) t) t)
    (hn : HasDerivAt (F n) (F (n + 1) a) a)
    (h0 : ∀ k, 1 ≤ k → k ≤ n → F k a = 0) :
    (Even (n + 1) → 0 < F (n + 1) a → ∀ᶠ t in 𝓝[≠] a, F 0 a < F 0 t) ∧
    (Even (n + 1) → F (n + 1) a < 0 → ∀ᶠ t in 𝓝[≠] a, F 0 t < F 0 a) ∧
    (Odd (n + 1) → F (n + 1) a ≠ 0 → ¬ IsLocalExtr (F 0) a) := by
  have hback : Tendsto (fun t => t - a) (𝓝[≠] a) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun t : ℝ => t - a := by fun_prop
      simpa using (h.tendsto a).mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_ne_zero.2 ht
  refine ⟨fun he hp => ?_, fun he hp => ?_, fun ho hne hext => ?_⟩
  · filter_upwards [hback.eventually (sign_near hF hn h0 hp.ne'),
      self_mem_nhdsWithin] with t ht hta
    rw [add_sub_cancel] at ht
    have h1 : 0 < (t - a) ^ (n + 1) := he.pow_pos (sub_ne_zero.2 hta)
    have h2 := pos_of_mul_pos_left ht (mul_pos h1 hp).le
    linarith
  · filter_upwards [hback.eventually (sign_near hF hn h0 hp.ne),
      self_mem_nhdsWithin] with t ht hta
    rw [add_sub_cancel] at ht
    have h1 : 0 < (t - a) ^ (n + 1) := he.pow_pos (sub_ne_zero.2 hta)
    have h2 := mul_neg_of_pos_of_neg h1 hp
    by_contra hlt
    nlinarith [not_lt.1 hlt]
  · have hs := sign_near hF hn h0 hne
    have hfwd : Tendsto (fun h => a + h) (𝓝 0) (𝓝 a) := by
      have h : Continuous fun h : ℝ => a + h := by fun_prop
      simpa using h.tendsto 0
    have hR := hs.filter_mono (nhdsWithin_mono (0 : ℝ)
      (fun t (ht : t ∈ Ioi (0 : ℝ)) => (ne_of_gt ht : t ≠ 0)))
    have hL := hs.filter_mono (nhdsWithin_mono (0 : ℝ)
      (fun t (ht : t ∈ Iio (0 : ℝ)) => (ne_of_lt ht : t ≠ 0)))
    -- one point on the right and one on the left
    have hex : ∀ Q : ℝ → Prop, (∀ᶠ t in 𝓝 a, Q (F 0 t - F 0 a)) →
        (∃ y, 0 < y * F (n + 1) a ∧ Q y) ∧
          ∃ y, y * F (n + 1) a < 0 ∧ Q y := by
      intro Q hQ
      have hQ' := hfwd.eventually hQ
      obtain ⟨u, hu, hu1, hu2⟩ := ((hR.and
        ((hQ'.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
          self_mem_nhdsWithin))).exists
      obtain ⟨w, hw, hw1, hw2⟩ := ((hL.and
        ((hQ'.filter_mono (nhdsWithin_le_nhds (s := Iio 0))).and
          self_mem_nhdsWithin))).exists
      have hu3 : 0 < u ^ (n + 1) := pow_pos hu2 _
      have hw3 : w ^ (n + 1) < 0 := ho.pow_neg hw2
      refine ⟨⟨_, ?_, hu1⟩, ⟨_, ?_, hw1⟩⟩
      · by_contra hlt
        nlinarith [not_lt.1 hlt]
      · by_contra hlt
        nlinarith [not_lt.1 hlt]
    rcases hext with h | h
    · obtain ⟨⟨y, h1, h2⟩, ⟨z, h3, h4⟩⟩ := hex (fun y => 0 ≤ y)
        (h.mono fun t ht => sub_nonneg.2 ht)
      rcases lt_or_gt_of_ne hne with h5 | h5 <;> nlinarith
    · obtain ⟨⟨y, h1, h2⟩, ⟨z, h3, h4⟩⟩ := hex (fun y => y ≤ 0)
        (h.mono fun t ht => sub_nonpos.2 ht)
      rcases lt_or_gt_of_ne hne with h5 | h5 <;> nlinarith

/-- `x⁴` has its strict minimum at `0`, where the first three derivatives
vanish and the fourth is `24`; it is strictly convex although the second
derivative is `0` at `0`. And `x³` has no extremum at `0`. -/
theorem fourth_power :
    (∀ᶠ t in 𝓝[≠] (0 : ℝ), (0 : ℝ) ^ 4 < t ^ 4) ∧
      StrictConvexOn ℝ univ (fun t : ℝ => t ^ 4) ∧
      ¬ IsLocalExtr (fun t : ℝ => t ^ 3) 0 := by
  refine ⟨?_, Even.strictConvexOn_pow (by decide) (by norm_num), ?_⟩
  · refine (first_nonzero_derivative (n := 3) (a := 0) (F := fun k x =>
      match k with
      | 0 => x ^ 4
      | 1 => 4 * x ^ 3
      | 2 => 12 * x ^ 2
      | 3 => 24 * x
      | _ => 24) (fun k hk => Eventually.of_forall fun x => ?_) ?_ ?_).1
      (by decide) (by norm_num)
    · interval_cases k
      · exact (hasDerivAt_pow 4 x).congr_deriv (by norm_num)
      · exact ((hasDerivAt_pow 3 x).const_mul 4).congr_deriv
          (by norm_num; ring)
      · exact ((hasDerivAt_pow 2 x).const_mul 12).congr_deriv
          (by norm_num; ring)
    · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 24
    · intro k h1 h2
      interval_cases k <;> norm_num
  · refine (first_nonzero_derivative (n := 2) (a := 0) (F := fun k x =>
      match k with
      | 0 => x ^ 3
      | 1 => 3 * x ^ 2
      | 2 => 6 * x
      | _ => 6) (fun k hk => Eventually.of_forall fun x => ?_) ?_ ?_).2.2
      (by decide) (by norm_num)
    · interval_cases k
      · exact (hasDerivAt_pow 3 x).congr_deriv (by norm_num)
      · exact ((hasDerivAt_pow 2 x).const_mul 3).congr_deriv
          (by norm_num; ring)
    · simpa using (hasDerivAt_id' (0 : ℝ)).const_mul 6
    · intro k h1 h2
      interval_cases k <;> norm_num

/-- **A minimum that no derivative sees.** `f(x) = exp(-1/x²)`, `f(0) = 0`:
it has derivatives of every order, all of them are `0` at `0`, and still
`f` has a strict minimum there. -/
theorem flat_function :
    let f : ℝ → ℝ := fun x => if x = 0 then 0 else Real.exp (-(1 / x ^ 2))
    (∀ n : ℕ, ContDiff ℝ n f) ∧ (∀ n, iteratedDeriv n f 0 = 0) ∧
      ∀ x ≠ 0, f 0 < f x := by
  intro f
  have hf : f = fun x => expNegInvGlue (x ^ 2) := by
    funext x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [f, expNegInvGlue.zero]
    · have h1 : ¬ x ^ 2 ≤ 0 := not_le.2 (by positivity)
      simp [f, hx, expNegInvGlue, h1]
  have hsm : ∀ n : ℕ, ContDiff ℝ n f := by
    intro n
    rw [hf]
    exact (expNegInvGlue.contDiff (n := n)).comp (contDiff_id.pow 2)
  refine ⟨hsm, fun n => ?_, fun x hx => ?_⟩
  · -- `f = o(hⁿ⁺¹)`, so by uniqueness all its Taylor coefficients vanish
    have hsmall : (fun h : ℝ => f (0 + h) -
        ∑ k ∈ Finset.range (n + 1 + 1), h ^ k • (0 : ℝ))
        =o[𝓝 0] fun h => h ^ (n + 1) := by
      have h1 := (expNegInvGlue.tendsto_polynomial_inv_mul_zero
        (Polynomial.X ^ (n + 1)))
      have h2 : Tendsto (fun h : ℝ => h ^ 2) (𝓝 0) (𝓝 0) := by
        have : Continuous fun h : ℝ => h ^ 2 := by fun_prop
        simpa using this.tendsto 0
      have h3 := h1.comp h2
      have h4 : Tendsto (fun h : ℝ => h ^ (n + 1)) (𝓝 0) (𝓝 0) := by
        have : Continuous fun h : ℝ => h ^ (n + 1) := by fun_prop
        simpa using this.tendsto 0
      have h5 := ((isLittleO_one_iff ℝ).2 h3).mul_isBigO
        (isBigO_refl (fun h : ℝ => h ^ (n + 1) * h ^ (n + 1)) (𝓝 0))
      have h6 := (h5.trans_isBigO (IsBigO.of_bound' (g := fun h : ℝ =>
        h ^ (n + 1)) ?_))
      · refine h6.congr_left fun h => ?_
        simp only [smul_zero, Finset.sum_const_zero, sub_zero, zero_add,
          Function.comp_apply, Polynomial.eval_pow, Polynomial.eval_X, hf]
        rcases eq_or_ne h 0 with rfl | hh
        · simp [expNegInvGlue.zero]
        · have e : ((h ^ 2)⁻¹) ^ (n + 1) * (h ^ (n + 1) * h ^ (n + 1)) =
              1 := by
            rw [← mul_pow, ← mul_pow, ← sq, inv_mul_cancel₀
              (pow_ne_zero 2 hh), one_pow]
          rw [mul_right_comm, e, one_mul]
      · have h7 : ∀ᶠ h : ℝ in 𝓝 0, |h ^ (n + 1)| < 1 := by
          have := h4.abs
          rw [abs_zero] at this
          exact this.eventually_lt_const one_pos
        filter_upwards [h7] with h hh
        rw [one_mul, norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) hh.le
    have hT := taylor_peano (n := n) (F := fun k => iteratedDeriv k f)
      (a := 0) (fun k _ => Eventually.of_forall fun t => by
        have h := ((hsm (k + 1)).differentiable_iteratedDeriv k
          (by exact_mod_cast Nat.lt_succ_self k)).differentiableAt (x := t)
        simpa [iteratedDeriv_succ] using h.hasDerivAt)
      (by
        have h := ((hsm (n + 1)).differentiable_iteratedDeriv n
          (by exact_mod_cast Nat.lt_succ_self n)).differentiableAt (x := 0)
        simpa [iteratedDeriv_succ] using h.hasDerivAt)
    have h1 := expansion_unique (n := n + 1) (f := f) (a := 0)
      (c := fun k => (1 / (k ! : ℝ)) • iteratedDeriv k f 0)
      (d := fun _ => 0) ?_ hsmall n (by omega)
    · have h2 : (0 : ℝ) < (n ! : ℕ) := by positivity
      rcases mul_eq_zero.1 h1 with h3 | h3
      · exact absurd h3 (by positivity)
      · exact h3
    · refine hT.congr_left fun h => ?_
      rw [iteratedDeriv_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [smul_eq_mul]
      ring
  · simp only [f, hx, ↓reduceIte]
    exact Real.exp_pos _

end Factorials

/-! ## Kinematics -/

/-- The plane with its scalar product. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- **Velocity by components**: a motion in `ℝⁿ` has the velocity `v` at the
moment `t` exactly when every coordinate has the derivative `v i`. -/
theorem velocity_components {n : ℕ} {r : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt r v t ↔ ∀ i, HasDerivAt (fun s => r s i) (v i) t := by
  constructor
  · intro h i
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t h)
  · intro h
    have h1 : HasDerivAt (fun s => WithLp.ofLp (r s)) (WithLp.ofLp v) t :=
      hasDerivAt_pi.2 h
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.hasFDerivAt.comp_hasDerivAt
      t h1

private theorem hasDerivAt_plane {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s => (!₂[x s, y s] : E2)) !₂[x', y'] t := by
  refine velocity_components.2 fun i => ?_
  fin_cases i
  · simpa using hx
  · simpa using hy

/-- The product rule for the vector product in space. The factors keep their
order, because `u × w = -w × u`. -/
theorem cross_rule {u w : ℝ → Fin 3 → ℝ} {u' w' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => crossProduct (u s) (w s))
      (crossProduct u' (w t) + crossProduct (u t) w') t := by
  have hu' := hasDerivAt_pi.1 hu
  have hw' := hasDerivAt_pi.1 hw
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine (((hu' 1).mul (hw' 2)).sub ((hu' 2).mul (hw' 1))).congr_deriv ?_
    simp [cross_apply]; ring
  · refine (((hu' 2).mul (hw' 0)).sub ((hu' 0).mul (hw' 2))).congr_deriv ?_
    simp [cross_apply]; ring
  · refine (((hu' 0).mul (hw' 1)).sub ((hu' 1).mul (hw' 0))).congr_deriv ?_
    simp [cross_apply]; ring

section Motion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The product rule for the scalar product. -/
theorem dot_rule {u w : ℝ → E} {u' w' : E} {t : ℝ} (hu : HasDerivAt u u' t)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => ⟪u s, w s⟫) (⟪u', w t⟫ + ⟪u t, w'⟫) t := by
  rw [add_comm]
  exact hu.inner ℝ hw

/-- **A motion to the second order**: `r(t + h) = r(t) + h v + (h²/2) a +
o(h²)`, with the velocity `v` and the acceleration `a` at the moment `t`. -/
theorem second_order_motion {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r v : ℝ → E} {a : E} {t : ℝ}
    (hr : ∀ᶠ s in 𝓝 t, HasDerivAt r (v s) s) (hv : HasDerivAt v a t) :
    (fun h => r (t + h) - (r t + h • v t + (h ^ 2 / 2) • a))
      =o[𝓝 0] fun h => h ^ 2 := by
  have h := taylor_peano (n := 1) (a := t) (F := fun k s => match k with
    | 0 => r s
    | 1 => v s
    | _ => a) (fun k hk => by
      obtain rfl : k = 0 := by omega
      exact hr) hv
  refine h.congr_left fun h => ?_
  simp [Finset.sum_range_succ]

/-- **Constant acceleration.** The formula of the second order is exact:
`r(t) = r(0) + t v(0) + (t²/2) a`. Nothing else has the acceleration `a`,
because a motion with the velocity zero does not move. -/
theorem constant_acceleration {r v : ℝ → E} {a : E}
    (hr : ∀ t, HasDerivAt r (v t) t) (hv : ∀ t, HasDerivAt v a t) (t : ℝ) :
    v t = v 0 + t • a ∧ r t = r 0 + t • v 0 + (t ^ 2 / 2) • a := by
  have h1 : ∀ t, v t = v 0 + t • a := by
    intro t
    have h := constant_of_zero (f := fun s => v s - s • a) convex_univ
      (fun s _ => by
        simpa using (hv s).fun_sub ((hasDerivAt_id' s).smul_const a))
      (mem_univ t) (mem_univ 0)
    simp only [zero_smul, sub_zero] at h
    rw [← h]; abel
  refine ⟨h1 t, ?_⟩
  have h := constant_of_zero
    (f := fun s => r s - (s • v 0 + (s ^ 2 / 2) • a)) convex_univ
    (fun s _ => by
      have h2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) s s := by
        refine ((hasDerivAt_pow 2 s).div_const 2).congr_deriv ?_
        norm_num
      have h3 := (hr s).fun_sub (((hasDerivAt_id' s).smul_const (v 0)).fun_add
        (h2.smul_const a))
      refine h3.congr_deriv ?_
      rw [h1 s, one_smul, sub_self]) (mem_univ t) (mem_univ 0)
  simp only [zero_smul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_div, add_zero, sub_zero] at h
  rw [← h]; abel

/-- **A vector of constant length** is, at every moment, perpendicular to its
derivative, and conversely. -/
theorem constant_length {u u' : ℝ → E} {a b : ℝ}
    (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t) :
    (∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ‖u s‖ = ‖u t‖) ↔
      ∀ t ∈ Ioo a b, ⟪u t, u' t⟫ = 0 := by
  have hd : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => ‖u s‖ ^ 2) (2 * ⟪u t, u' t⟫) t :=
    fun t ht => (hu t ht).norm_sq
  constructor
  · intro h t ht
    have h1 : HasDerivAt (fun s => ‖u s‖ ^ 2) 0 t := by
      refine (hasDerivAt_const t (‖u t‖ ^ 2)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [h s hs t ht]
    have h2 := (hd t ht).unique h1
    linarith
  · intro h s hs t ht
    have h1 := constant_of_zero (f := fun s => ‖u s‖ ^ 2) (convex_Ioo a b)
      (fun x hx => by simpa [h x hx] using hd x hx) hs ht
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

end Motion

/-- **The projectile**, thrown from the origin with the speed `v` at the
angle `α` between `0` and `π/2`. Its velocity and acceleration; its path is a
parabola; the greatest height; the moment and the place of the landing; and
the energy, which does not change. -/
theorem projectile {v g α : ℝ} (hv : 0 < v) (hg : 0 < g) (hα : 0 < α)
    (hα' : α < Real.pi / 2) :
    let r : ℝ → E2 := fun t =>
      !₂[v * Real.cos α * t, v * Real.sin α * t - g / 2 * t ^ 2]
    let u : ℝ → E2 := fun t => !₂[v * Real.cos α, v * Real.sin α - g * t]
    (∀ t, HasDerivAt r (u t) t ∧ HasDerivAt u !₂[0, -g] t) ∧
    (∀ t, r t 1 = Real.tan α * r t 0 -
      g / (2 * v ^ 2 * Real.cos α ^ 2) * r t 0 ^ 2) ∧
    ((∀ t, r t 1 ≤ v ^ 2 * Real.sin α ^ 2 / (2 * g)) ∧
      r (v * Real.sin α / g) 1 = v ^ 2 * Real.sin α ^ 2 / (2 * g)) ∧
    ((∀ t, r t 1 = 0 ↔ t = 0 ∨ t = 2 * v * Real.sin α / g) ∧
      r (2 * v * Real.sin α / g) 0 = v ^ 2 * Real.sin (2 * α) / g) ∧
    ∀ t, ‖u t‖ ^ 2 / 2 + g * r t 1 = v ^ 2 / 2 := by
  intro r u
  have hc : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα'⟩
  have hs : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  refine ⟨fun t => ⟨?_, ?_⟩, fun t => ?_, ⟨fun t => ?_, ?_⟩,
    ⟨fun t => ?_, ?_⟩, fun t => ?_⟩
  · refine hasDerivAt_plane ?_ ?_
    · simpa using (hasDerivAt_id' t).const_mul (v * Real.cos α)
    · refine (((hasDerivAt_id' t).const_mul (v * Real.sin α)).sub
        ((hasDerivAt_pow 2 t).const_mul (g / 2))).congr_deriv ?_
      norm_num; ring
  · refine hasDerivAt_plane (hasDerivAt_const t _) ?_
    simpa using ((hasDerivAt_id' t).const_mul g).const_sub (v * Real.sin α)
  · simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [Real.tan_eq_sin_div_cos]
    field_simp
  · simp only [r, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (v * Real.sin α - g * t)]
  · simp only [r, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp
    ring
  · simp only [r, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [show v * Real.sin α * t - g / 2 * t ^ 2 =
      t * (v * Real.sin α - g / 2 * t) by ring, mul_eq_zero]
    refine or_congr_right ?_
    rw [eq_div_iff hg.ne']
    constructor <;> intro h <;> linarith
  · simp only [r, Matrix.cons_val_zero]
    rw [Real.sin_two_mul]
    field_simp
  · simp only [r, u, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have := Real.sin_sq_add_cos_sq α
    linear_combination (v ^ 2 / 2) * this

/-- With `v = 20`, `g = 9.81` and `α = 45°`: the range `40.77`, the height
`10.19`, the time `2.883`. The range is four times the height, for every
speed. -/
theorem projectile_numbers :
    (40.77 < 20 ^ 2 * Real.sin (2 * (Real.pi / 4)) / 9.81 ∧
      20 ^ 2 * Real.sin (2 * (Real.pi / 4)) / 9.81 < 40.78) ∧
    (10.19 < 20 ^ 2 * Real.sin (Real.pi / 4) ^ 2 / (2 * 9.81) ∧
      20 ^ 2 * Real.sin (Real.pi / 4) ^ 2 / (2 * 9.81) < 10.20) ∧
    (2.883 < 2 * 20 * Real.sin (Real.pi / 4) / 9.81 ∧
      2 * 20 * Real.sin (Real.pi / 4) / 9.81 < 2.884) ∧
    ∀ v g : ℝ, g ≠ 0 → v ^ 2 * Real.sin (2 * (Real.pi / 4)) / g =
      4 * (v ^ 2 * Real.sin (Real.pi / 4) ^ 2 / (2 * g)) := by
  have h1 : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have h2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h3 : 0 < Real.sin (Real.pi / 4) := by
    rw [Real.sin_pi_div_four]; positivity
  have h4 : 0.7071 < Real.sin (Real.pi / 4) := by nlinarith
  have h5 : Real.sin (Real.pi / 4) < 0.70711 := by nlinarith
  rw [h1, h2]
  refine ⟨by norm_num, by norm_num, ⟨?_, ?_⟩, fun v g hg => ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith
  · field_simp
    ring

/-- **The best angle is 45°**: the derivative of the range `v² sin 2α / g`
is `2 v² cos 2α / g`; between `0` and `π/2` it is zero only at `π/4`, and no
other angle throws as far. -/
theorem best_angle {v g : ℝ} (hv : 0 < v) (hg : 0 < g) {α : ℝ} (hα : 0 < α)
    (hα' : α < Real.pi / 2) :
    HasDerivAt (fun α => v ^ 2 * Real.sin (2 * α) / g)
      (2 * v ^ 2 * Real.cos (2 * α) / g) α ∧
    (2 * v ^ 2 * Real.cos (2 * α) / g = 0 ↔ α = Real.pi / 4) ∧
    (α ≠ Real.pi / 4 → v ^ 2 * Real.sin (2 * α) / g <
      v ^ 2 * Real.sin (2 * (Real.pi / 4)) / g) := by
  have hiff : Real.cos (2 * α) = 0 ↔ α = Real.pi / 4 := by
    constructor
    · intro h
      have h1 : Real.cos (2 * α) = Real.cos (Real.pi / 2) := by
        rw [h, Real.cos_pi_div_two]
      have h2 := Real.injOn_cos ⟨by linarith, by linarith⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
      linarith
    · rintro rfl
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
        Real.cos_pi_div_two]
  refine ⟨?_, ?_, fun hne => ?_⟩
  · have h1 : HasDerivAt (fun α : ℝ => 2 * α) 2 α := by
      simpa using (hasDerivAt_id' α).const_mul 2
    refine ((h1.sin.const_mul (v ^ 2)).div_const g).congr_deriv ?_
    ring
  · rw [← hiff, div_eq_zero_iff, mul_eq_zero]
    have h1 : 2 * v ^ 2 ≠ 0 := by positivity
    simp [h1, hg.ne']
  · rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have h1 : Real.sin (2 * α) < 1 := by
      refine lt_of_le_of_ne (Real.sin_le_one _) fun h => hne (hiff.1 ?_)
      have := Real.sin_sq_add_cos_sq (2 * α)
      rw [h] at this
      nlinarith
    have h2 : 0 < v ^ 2 := by positivity
    gcongr

/-- **Uniform motion on a circle** of radius `R` with the angular velocity
`ω`: the velocity is perpendicular to the radius, the acceleration
`-ω² r` points to the centre, and its size is `v²/R`. -/
theorem circle_motion {R : ℝ} (hR : 0 < R) (ω : ℝ) :
    let r : ℝ → E2 := fun t => !₂[R * Real.cos (ω * t), R * Real.sin (ω * t)]
    let u : ℝ → E2 := fun t =>
      !₂[-(R * ω * Real.sin (ω * t)), R * ω * Real.cos (ω * t)]
    ∀ t, HasDerivAt r (u t) t ∧ HasDerivAt u (-(ω ^ 2) • r t) t ∧
      ⟪r t, u t⟫ = 0 ∧ ‖r t‖ = R ∧ ‖u t‖ = R * |ω| ∧
      ‖-(ω ^ 2) • r t‖ = ‖u t‖ ^ 2 / R := by
  intro r u t
  have h1 : HasDerivAt (fun t : ℝ => ω * t) ω t := by
    simpa using (hasDerivAt_id' t).const_mul ω
  have hcs := Real.sin_sq_add_cos_sq (ω * t)
  have hr : ‖r t‖ = R := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.real_norm_sq_eq]
    simp only [r, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination R ^ 2 * hcs
  have hu : ‖u t‖ = R * |ω| := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),
      EuclideanSpace.real_norm_sq_eq, mul_pow, sq_abs]
    simp only [u, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination R ^ 2 * ω ^ 2 * hcs
  refine ⟨?_, ?_, ?_, hr, hu, ?_⟩
  · refine hasDerivAt_plane ?_ ?_
    · exact (h1.cos.const_mul R).congr_deriv (by ring)
    · exact (h1.sin.const_mul R).congr_deriv (by ring)
  · have h2 := hasDerivAt_plane ((h1.sin.const_mul (R * ω)).fun_neg)
      (h1.cos.const_mul (R * ω))
    refine h2.congr_deriv ?_
    ext i
    fin_cases i <;> simp [r] <;> ring
  · simp only [r, u, PiLp.inner_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, conj_trivial]
    ring
  · rw [norm_smul, hr, hu, norm_neg, norm_pow, Real.norm_eq_abs, mul_pow]
    field_simp

/-- **The Moon and the stone.** The Moon runs on a circle of `384 400` km in
`27.3217` days; the acceleration `ω² r` is about `0.00272`. The stone falls
with `9.81`, which is about `3602` times more, while the square of the
distance in radii of the Earth, `6371` km, is about `3640`. -/
theorem moon_test {ω : ℝ} (hω : ω = 2 * Real.pi / (27.3217 * 86400)) :
    (0.00272 < ω ^ 2 * 384400000 ∧ ω ^ 2 * 384400000 < 0.00273) ∧
    (3602 < 9.81 / (ω ^ 2 * 384400000) ∧
      9.81 / (ω ^ 2 * 384400000) < 3603) ∧
    (3640 < ((384400 : ℝ) / 6371) ^ 2 ∧
      ((384400 : ℝ) / 6371) ^ 2 < 3641) := by
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  have h3 : ω ^ 2 * 384400000 =
      Real.pi ^ 2 * (4 * 384400000 / (27.3217 * 86400) ^ 2) := by
    rw [hω]; ring
  have h4 : 9.869600 < Real.pi ^ 2 := by nlinarith
  have h5 : Real.pi ^ 2 < 9.869607 := by nlinarith
  have h6 : 0.0027232 < ω ^ 2 * 384400000 := by
    rw [h3]
    norm_num at h4 ⊢
    linarith
  have h7 : ω ^ 2 * 384400000 < 0.0027234 := by
    rw [h3]
    norm_num at h5 ⊢
    linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_iff₀ (by linarith)]; linarith

open Matrix in
/-- **Equal areas.** Let the acceleration `c r` always point along the
position vector `r`. Then the vector `r × r'` never changes; the motion stays
in the plane through the centre perpendicular to it; and
`r(t) × r(t + h) = h (r × r') + o(h)`, so to the first order the triangle
between `r(t)` and `r(t + h)` has the area `h/2` times the length of
`r × r'`. -/
theorem equal_areas {r u : ℝ → Fin 3 → ℝ} {c : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (u t) t)
    (hu : ∀ t, HasDerivAt u (c t • r t) t) :
    (∀ s t, crossProduct (r s) (u s) = crossProduct (r t) (u t)) ∧
    (∀ s t, crossProduct (r s) (u s) ⬝ᵥ r t = 0) ∧
    ∀ t, (fun h => crossProduct (r t) (r (t + h)) -
      h • crossProduct (r t) (u t)) =o[𝓝 0] fun h => h := by
  have h1 : ∀ s t, crossProduct (r s) (u s) = crossProduct (r t) (u t) := by
    intro s t
    funext i
    refine constant_of_zero (s := univ) convex_univ
      (f := fun t => crossProduct (r t) (u t) i) (fun t _ => ?_)
      (mem_univ s) (mem_univ t)
    have h := hasDerivAt_pi.1 (cross_rule (hr t) (hu t)) i
    refine h.congr_deriv ?_
    rw [cross_self, map_smul, cross_self, smul_zero, add_zero]
    rfl
  refine ⟨h1, fun s t => ?_, fun t => ?_⟩
  · rw [h1 s t, dotProduct_comm]
    exact dot_self_cross _ _
  · have h : HasDerivAt (fun s => crossProduct (r t) (r s))
        (crossProduct (r t) (u t)) t := by
      refine (cross_rule (hasDerivAt_const t (r t)) (hr t)).congr_deriv ?_
      rw [map_zero, LinearMap.zero_apply, zero_add]
    have h2 := (derivative_definition
      (fun s => crossProduct (r t) (r s)) _ t).1.1 h
    refine h2.congr_left fun s => ?_
    simp only [cross_self, zero_add]

/-- **A turning unit vector.** If the angle `α` changes at the rate `α'`, the
vector `(cos α, sin α)` changes at the rate `α'` times the same vector turned
by a quarter turn to the left. -/
theorem turning_unit_vector {α : ℝ → ℝ} {α' t : ℝ}
    (hα : HasDerivAt α α' t) :
    HasDerivAt (fun s => (!₂[Real.cos (α s), Real.sin (α s)] : E2))
      (α' • !₂[-Real.sin (α t), Real.cos (α t)]) t := by
  refine (hasDerivAt_plane hα.cos hα.sin).congr_deriv ?_
  ext i
  fin_cases i <;> simp <;> ring

/-! ## Curvature -/

/-- The quarter turn to the left. -/
def turn (u : E2) : E2 := !₂[-u 1, u 0]

/-- The unit tangent of a motion with the velocity `u`. -/
noncomputable def tangent (u : E2) : E2 := (1 / ‖u‖) • u

/-- The unit normal: the unit tangent turned to the left. -/
noncomputable def normal (u : E2) : E2 := turn (tangent u)

/-- **The signed curvature** of a plane motion, computed from its velocity
`u` and its acceleration `w`: `det (u, w) / ‖u‖³`. -/
noncomputable def curvature (u w : E2) : ℝ :=
  (u 0 * w 1 - u 1 * w 0) / ‖u‖ ^ 3

private theorem inner2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem norm_sq2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The tangent and the normal are perpendicular unit vectors, and every
vector of the plane is the sum of its parts along them. -/
theorem tangent_normal {u : E2} (hu : u ≠ 0) (w : E2) :
    ‖tangent u‖ = 1 ∧ ‖normal u‖ = 1 ∧ ⟪tangent u, normal u⟫ = 0 ∧
      w = ⟪w, tangent u⟫ • tangent u + ⟪w, normal u⟫ • normal u := by
  have h0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have h1 := norm_sq2 u
  have hT : ‖tangent u‖ = 1 := by
    rw [tangent, norm_smul, norm_div, norm_one, norm_norm,
      one_div_mul_cancel h0.ne']
  have hN : ‖normal u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← one_pow 2, ← hT,
      norm_sq2, norm_sq2]
    simp only [normal, turn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  refine ⟨hT, hN, ?_, ?_⟩
  · rw [inner2]
    simp only [normal, turn, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  · ext i
    fin_cases i
    · simp only [normal, turn, tangent, inner2, Fin.zero_eta, Fin.isValue,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      rw [h1]
      ring
    · simp only [normal, turn, tangent, inner2, Fin.mk_one, Fin.isValue,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp
      rw [h1]
      ring

/-- The curvature is the normal part of the acceleration divided by the
square of the speed. -/
private theorem inner_normal {u : E2} (hu : u ≠ 0) (w : E2) :
    ⟪w, normal u⟫ = ‖u‖ ^ 2 * curvature u w := by
  have h0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  rw [inner2, curvature]
  simp only [normal, turn, tangent, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp
  ring

private theorem inner_tangent (u w : E2) :
    ⟪w, tangent u⟫ = ⟪u, w⟫ / ‖u‖ := by
  rw [tangent, inner_smul_right, real_inner_comm]
  ring

/-- **What the curvature measures.** Go along the tangent by `ξ` and look how
far the path has left it, `η` to the left: `2 η / ξ² → κ`. And `κ` is the part
of the acceleration along the normal, divided by the square of the speed. -/
theorem curvature_as_limit {r u : ℝ → E2} {w : E2} {t : ℝ}
    (hr : ∀ᶠ s in 𝓝 t, HasDerivAt r (u s) s) (hu : HasDerivAt u w t)
    (h0 : u t ≠ 0) :
    Tendsto (fun h => 2 * ⟪r (t + h) - r t, normal (u t)⟫ /
      ⟪r (t + h) - r t, tangent (u t)⟫ ^ 2) (𝓝[≠] 0)
      (𝓝 (curvature (u t) w)) ∧
    curvature (u t) w = ⟪w, normal (u t)⟫ / ‖u t‖ ^ 2 := by
  have hv : 0 < ‖u t‖ := norm_pos_iff.2 h0
  refine ⟨?_, by
    rw [inner_normal h0, mul_div_cancel_left₀ _ (pow_ne_zero 2 hv.ne')]⟩
  have hut : ⟪u t, tangent (u t)⟫ = ‖u t‖ := by
    rw [inner_tangent, real_inner_self_eq_norm_sq]
    field_simp
  have hun : ⟪u t, normal (u t)⟫ = 0 := by
    have h := (tangent_normal h0 (u t)).2.2.1
    rw [tangent, inner_smul_left] at h
    simpa [hv.ne'] using h
  -- the first order along the tangent
  have h1 : Tendsto (fun h : ℝ => ⟪r (t + h) - r t, tangent (u t)⟫ / h)
      (𝓝[≠] 0) (𝓝 ‖u t‖) := by
    have h2 := hasDerivAt_iff_tendsto_slope_zero.1 hr.self_of_nhds
    have h3 := h2.inner (tendsto_const_nhds (x := tangent (u t)))
      (𝕜 := ℝ)
    rw [hut] at h3
    refine h3.congr fun h => ?_
    rw [real_inner_smul_left]
    ring
  -- the second order across it
  have h4 : Tendsto (fun h : ℝ =>
      2 * ⟪r (t + h) - r t, normal (u t)⟫ / h ^ 2) (𝓝[≠] 0)
      (𝓝 (‖u t‖ ^ 2 * curvature (u t) w)) := by
    have h2 := (second_order_motion hr hu).mono
      (nhdsWithin_le_nhds (s := {0}ᶜ))
    have h3 : (fun h => ⟪r (t + h) - (r t + h • u t + (h ^ 2 / 2) • w),
        normal (u t)⟫) =o[𝓝[≠] 0] fun h : ℝ => h ^ 2 := by
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 ?_) h2
      refine Eventually.of_forall fun h => ?_
      have := norm_inner_le_norm (𝕜 := ℝ)
        (r (t + h) - (r t + h • u t + (h ^ 2 / 2) • w)) (normal (u t))
      rw [(tangent_normal h0 (u t)).2.1, mul_one] at this
      rwa [one_mul]
    have h5 := (h3.tendsto_div_nhds_zero).const_mul 2
    have h6 := h5.add_const (‖u t‖ ^ 2 * curvature (u t) w)
    rw [mul_zero, zero_add] at h6
    refine h6.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    rw [← inner_normal h0 w, sub_add_eq_sub_sub, sub_add_eq_sub_sub,
      inner_sub_left, inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, hun]
    field_simp
    ring
  have h7 := h4.div (h1.pow 2) (pow_ne_zero 2 hv.ne')
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hv.ne')] at h7
  refine h7.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : h ≠ 0 := hh
  simp only [Pi.div_apply]
  rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hh')]

/-- **The curvature belongs to the path, not to the timetable.** Run along
the same path with another clock, `t = φ(s)`. If `φ' > 0` the curvature is
the same; if `φ' < 0`, running backwards, it changes its sign. -/
theorem curvature_parameter {r u : ℝ → E2} {w : E2} {φ φ' : ℝ → ℝ}
    {q s : ℝ} (hr : ∀ t, HasDerivAt r (u t) t)
    (hu : HasDerivAt u w (φ s)) (hφ : ∀ s, HasDerivAt φ (φ' s) s)
    (hφ' : HasDerivAt φ' q s) (h0 : u (φ s) ≠ 0) :
    (∀ s, HasDerivAt (fun s => r (φ s)) (φ' s • u (φ s)) s) ∧
    HasDerivAt (fun s => φ' s • u (φ s))
      (φ' s ^ 2 • w + q • u (φ s)) s ∧
    (0 < φ' s → curvature (φ' s • u (φ s)) (φ' s ^ 2 • w + q • u (φ s)) =
      curvature (u (φ s)) w) ∧
    (φ' s < 0 → curvature (φ' s • u (φ s)) (φ' s ^ 2 • w + q • u (φ s)) =
      -curvature (u (φ s)) w) := by
  have hv : ‖u (φ s)‖ ≠ 0 := norm_ne_zero_iff.2 h0
  refine ⟨fun s => (hr (φ s)).scomp s (hφ s), ?_, fun hp => ?_,
    fun hp => ?_⟩
  · refine (hφ'.smul (hu.scomp s (hφ s))).congr_deriv ?_
    rw [smul_smul, ← sq]
    rfl
  · simp only [curvature, norm_smul, Real.norm_eq_abs, abs_of_pos hp,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have := hp.ne'
    field_simp
    ring
  · simp only [curvature, norm_smul, Real.norm_eq_abs, abs_of_neg hp,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have := hp.ne
    field_simp
    ring

private theorem curvature_slope (p q : ℝ) :
    curvature !₂[1, p] !₂[0, q] = q / √(1 + p ^ 2) ^ 3 := by
  have h : ‖(!₂[1, p] : E2)‖ = √(1 + p ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq2]
    simp
  rw [curvature, h]
  simp

/-- **The curvature of a graph** `y = f(x)`. The motion `(x, f(x))` has the
velocity `(1, f')` and the acceleration `(0, f'')`, and so
`κ = f''/(1 + f'²)^(3/2)`. -/
theorem curvature_graph {f f' : ℝ → ℝ} {x q : ℝ}
    (hf : ∀ᶠ t in 𝓝 x, HasDerivAt f (f' t) t) (hq : HasDerivAt f' q x) :
    (∀ᶠ t in 𝓝 x, HasDerivAt (fun t => (!₂[t, f t] : E2)) !₂[1, f' t] t) ∧
    HasDerivAt (fun t => (!₂[1, f' t] : E2)) !₂[0, q] x ∧
    curvature !₂[1, f' x] !₂[0, q] = q / √(1 + f' x ^ 2) ^ 3 :=
  ⟨hf.mono fun t ht => hasDerivAt_plane (hasDerivAt_id' t) ht,
    hasDerivAt_plane (hasDerivAt_const x 1) hq, curvature_slope _ _⟩

/-- The two conditions for a centre: `‖r - C‖²` is constant to the second
order exactly when its first two derivatives vanish. -/
private theorem contact_iff {r u : ℝ → E2} {w : E2} {t : ℝ}
    (hr : ∀ᶠ s in 𝓝 t, HasDerivAt r (u s) s) (hu : HasDerivAt u w t)
    (C : E2) :
    (fun h => ‖r (t + h) - C‖ ^ 2 - ‖r t - C‖ ^ 2) =o[𝓝 0]
        (fun h : ℝ => h ^ 2) ↔
      ⟪r t - C, u t⟫ = 0 ∧ ⟪r t - C, w⟫ + ‖u t‖ ^ 2 = 0 := by
  -- Taylor's formula of the squared distance
  have hT := taylor_peano (n := 1) (a := t) (F := fun k s => match k with
    | 0 => ‖r s - C‖ ^ 2
    | 1 => 2 * ⟪r s - C, u s⟫
    | _ => 2 * (⟪r t - C, w⟫ + ‖u t‖ ^ 2)) (fun k hk => by
      obtain rfl : k = 0 := by omega
      filter_upwards [hr] with s hs
      simpa using (hs.sub_const C).norm_sq) (by
      have h1 := ((hr.self_of_nhds.sub_const C).inner ℝ hu).const_mul 2
      exact h1.congr_deriv (by rw [real_inner_self_eq_norm_sq]; rfl))
  constructor
  · intro h
    have hU := expansion_unique (n := 2) (a := t)
      (f := fun s => ‖r s - C‖ ^ 2)
      (c := fun k => match k with
        | 0 => ‖r t - C‖ ^ 2
        | 1 => 2 * ⟪r t - C, u t⟫
        | _ => ⟪r t - C, w⟫ + ‖u t‖ ^ 2)
      (d := fun k => match k with
        | 0 => ‖r t - C‖ ^ 2
        | _ => 0)
      (hT.congr_left fun h => by
        simp only [Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, smul_eq_mul]
        norm_num [Nat.factorial]
        ring)
      (h.congr_left fun h => by
        simp [Finset.sum_range_succ])
    have h2 := hU 1 (by norm_num)
    have h3 := hU 2 le_rfl
    simp only at h2 h3
    exact ⟨by linarith, h3⟩
  · rintro ⟨h2, h3⟩
    refine hT.congr_left fun h => ?_
    simp [Finset.sum_range_succ, h2, h3]

/-- **The osculating circle.** Among all points `C` of the plane there is
exactly one from which the distance of the moving point is constant to the
second order, `‖r(t + h) - C‖² = ‖r(t) - C‖² + o(h²)`: the centre of
curvature `C = r + N/κ`. The curvature must not be `0`. -/
theorem osculating_circle {r u : ℝ → E2} {w : E2} {t : ℝ}
    (hr : ∀ᶠ s in 𝓝 t, HasDerivAt r (u s) s) (hu : HasDerivAt u w t)
    (h0 : u t ≠ 0) (hκ : curvature (u t) w ≠ 0) (C : E2) :
    (fun h => ‖r (t + h) - C‖ ^ 2 - ‖r t - C‖ ^ 2) =o[𝓝 0]
        (fun h : ℝ => h ^ 2) ↔
      C = r t + (1 / curvature (u t) w) • normal (u t) := by
  have hv : 0 < ‖u t‖ := norm_pos_iff.2 h0
  rw [contact_iff hr hu C]
  -- solve them in the frame of the tangent and the normal
  obtain ⟨hTn, hNn, hTN, -⟩ := tangent_normal h0 w
  have h4 := (tangent_normal h0 (r t - C)).2.2.2
  have h5 : ⟪r t - C, tangent (u t)⟫ = ⟪r t - C, u t⟫ / ‖u t‖ := by
    rw [inner_tangent, real_inner_comm]
  have hw := (tangent_normal h0 w).2.2.2
  constructor
  · rintro ⟨h2, h3⟩
    rw [h5, h2, zero_div, zero_smul, zero_add] at h4
    have h6 : ⟪r t - C, w⟫ =
        ⟪r t - C, normal (u t)⟫ * (‖u t‖ ^ 2 * curvature (u t) w) := by
      conv_lhs => rw [h4]
      rw [real_inner_smul_left, ← inner_normal h0 w, real_inner_comm w]
    rw [h6] at h3
    have h7 : ⟪r t - C, normal (u t)⟫ = -(1 / curvature (u t) w) := by
      have h8 : ‖u t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv.ne'
      field_simp
      have h9 : ‖u t‖ ^ 2 *
          (⟪r t - C, normal (u t)⟫ * curvature (u t) w + 1) = 0 := by
        linarith
      have h10 := (mul_eq_zero.1 h9).resolve_left h8
      linarith
    rw [h7, neg_smul] at h4
    rw [eq_comm, ← sub_eq_zero]
    rw [sub_eq_iff_eq_add] at h4
    rw [h4]
    abel
  · intro hC
    have h6 : r t - C = -(1 / curvature (u t) w) • normal (u t) := by
      rw [hC, neg_smul]; abel
    have h7 : ⟪normal (u t), u t⟫ = 0 := by
      have h := hTN
      rw [tangent, real_inner_smul_left, real_inner_comm] at h
      exact (mul_eq_zero.1 h).resolve_left (by positivity)
    rw [h6, real_inner_smul_left, real_inner_smul_left, h7, real_inner_comm,
      inner_normal h0]
    refine ⟨mul_zero _, ?_⟩
    field_simp
    ring

/-- **Where the curvature is `0` there is no such point**: for every `C` on
the normal the second derivative of `‖r - C‖²` is `2 ‖u‖²`, not `0`. -/
theorem no_osculating_circle {r u : ℝ → E2} {w : E2} {t : ℝ}
    (hr : ∀ᶠ s in 𝓝 t, HasDerivAt r (u s) s) (hu : HasDerivAt u w t)
    (h0 : u t ≠ 0) (hκ : curvature (u t) w = 0) (C : E2) :
    ¬ (fun h => ‖r (t + h) - C‖ ^ 2 - ‖r t - C‖ ^ 2) =o[𝓝 0]
      (fun h : ℝ => h ^ 2) := by
  rw [contact_iff hr hu C]
  rintro ⟨h2, h3⟩
  have hw := (tangent_normal h0 w).2.2.2
  rw [inner_normal h0 w, hκ, mul_zero, zero_smul, add_zero] at hw
  have h4 : ⟪r t - C, w⟫ = 0 := by
    rw [hw, real_inner_smul_right, tangent,
      real_inner_smul_right (r t - C), h2, mul_zero, mul_zero]
  rw [h4, zero_add] at h3
  exact (pow_pos (norm_pos_iff.2 h0) 2).ne' h3

private theorem parabola_slope (x : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x ∧
      HasDerivAt (fun x : ℝ => 2 * x) 2 x := by
  constructor
  · simpa using hasDerivAt_pow 2 x
  · simpa using (hasDerivAt_id' x).const_mul 2

/-- **The parabola `y = x²`**, as the motion `(x, x²)`: its velocity `(1, 2x)`
and its acceleration `(0, 2)`; its curvature; and the centre of its osculating
circle, `(-4x³, 3x² + 1/2)`. -/
theorem parabola_circles (x : ℝ) :
    (HasDerivAt (fun x => (!₂[x, x ^ 2] : E2)) !₂[1, 2 * x] x ∧
      HasDerivAt (fun x => (!₂[1, 2 * x] : E2)) !₂[0, 2] x) ∧
    curvature !₂[1, 2 * x] !₂[0, 2] = 2 / √(1 + 4 * x ^ 2) ^ 3 ∧
    (!₂[x, x ^ 2] : E2) + (1 / curvature !₂[1, 2 * x] !₂[0, 2]) •
      normal !₂[1, 2 * x] = !₂[-4 * x ^ 3, 3 * x ^ 2 + 1 / 2] := by
  obtain ⟨g1, g2, g3⟩ := curvature_graph (x := x)
    (Eventually.of_forall fun t => (parabola_slope t).1) (parabola_slope x).2
  have h1 : curvature !₂[1, 2 * x] !₂[0, 2] = 2 / √(1 + 4 * x ^ 2) ^ 3 := by
    rw [g3, mul_pow]
    norm_num
  refine ⟨⟨g1.self_of_nhds, g2⟩, h1, ?_⟩
  have h2 : ‖(!₂[1, 2 * x] : E2)‖ = √(1 + 4 * x ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    congr 1
    ring
  have h3 : (0 : ℝ) < 1 + 4 * x ^ 2 := by positivity
  have h4 : 0 < √(1 + 4 * x ^ 2) := Real.sqrt_pos.2 h3
  have h5 : √(1 + 4 * x ^ 2) ^ 2 = 1 + 4 * x ^ 2 := Real.sq_sqrt h3.le
  rw [h1]
  generalize √(1 + 4 * x ^ 2) = S at h2 h4 h5 ⊢
  ext i
  fin_cases i
  · simp only [normal, turn, tangent, h2, Fin.zero_eta, Fin.isValue,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    rw [h5]
    ring
  · simp only [normal, turn, tangent, h2, Fin.mk_one, Fin.isValue,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp
    rw [h5]
    ring

/-- The radii `1/κ` of the parabola: `0.5` at the vertex, and between `5.590`
and `5.591` at `x = 1`. -/
theorem parabola_radii :
    1 / curvature !₂[1, 2 * 0] !₂[0, 2] = 1 / 2 ∧
    5.590 < 1 / curvature !₂[1, 2 * 1] !₂[0, 2] ∧
      1 / curvature !₂[1, 2 * 1] !₂[0, 2] < 5.591 := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √5 := by positivity
  have h1 : 2.23606 < √5 := by nlinarith
  have h2 : √5 < 2.23607 := by nlinarith
  rw [(parabola_circles 0).2.1, (parabola_circles 1).2.1]
  have e : (1 : ℝ) / (2 / √(1 + 4 * 1 ^ 2) ^ 3) = 5 * √5 / 2 := by
    rw [show (1 : ℝ) + 4 * 1 ^ 2 = 5 by norm_num, one_div_div,
      show √5 ^ 3 = √5 ^ 2 * √5 by ring, h5]
  rw [e]
  refine ⟨by norm_num, by linarith, by linarith⟩

/-- **The acceleration splits** in every dimension. Let `v = ‖u‖` be the
speed and `T = u/v`. Then `v' = ⟨u, w⟩/v`, `w = v' T + v T'`, and `T'` is
perpendicular to `T`. -/
theorem acceleration_split {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : ℝ → E} {w : E} {t : ℝ}
    (hu : HasDerivAt u w t) (h0 : u t ≠ 0) :
    HasDerivAt (fun s => ‖u s‖) (⟪u t, w⟫ / ‖u t‖) t ∧
    ∃ T' : E, HasDerivAt (fun s => (1 / ‖u s‖) • u s) T' t ∧
      ⟪(1 / ‖u t‖) • u t, T'⟫ = 0 ∧
      w = (⟪u t, w⟫ / ‖u t‖) • (1 / ‖u t‖) • u t + ‖u t‖ • T' := by
  have hv : 0 < ‖u t‖ := norm_pos_iff.2 h0
  have h1 : HasDerivAt (fun s => ‖u s‖) (⟪u t, w⟫ / ‖u t‖) t := by
    have h2 := hu.norm_sq.sqrt (pow_ne_zero 2 hv.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    refine h2.congr_deriv ?_
    field_simp
  refine ⟨h1, _, ((hasDerivAt_const t (1 : ℝ)).fun_div h1 hv.ne').smul hu,
    ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    field_simp
    ring
  · rw [smul_add, smul_smul, smul_smul, smul_smul]
    have e1 : ‖u t‖ * (1 / ‖u t‖) = 1 := by field_simp
    have e2 : ⟪u t, w⟫ / ‖u t‖ * (1 / ‖u t‖) + ‖u t‖ *
        ((0 * ‖u t‖ - 1 * (⟪u t, w⟫ / ‖u t‖)) / ‖u t‖ ^ 2) = 0 := by
      field_simp
      ring
    rw [e1, one_smul, ← add_assoc, add_right_comm, ← add_smul, e2, zero_smul,
      zero_add]

/-- **The acceleration in the plane**: `w = v' T + v² κ N`, so by the theorem
of Pythagoras `‖w‖² = v'² + (v² κ)²`. -/
theorem acceleration_plane {u : ℝ → E2} {w : E2} {t v' : ℝ}
    (hu : HasDerivAt u w t) (h0 : u t ≠ 0)
    (hv : HasDerivAt (fun s => ‖u s‖) v' t) :
    w = v' • tangent (u t) +
      (‖u t‖ ^ 2 * curvature (u t) w) • normal (u t) ∧
    ‖w‖ ^ 2 = v' ^ 2 + (‖u t‖ ^ 2 * curvature (u t) w) ^ 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := tangent_normal h0 w
  have h5 : v' = ⟪w, tangent (u t)⟫ := by
    rw [inner_tangent]
    exact hv.unique (acceleration_split hu h0).1
  rw [inner_normal h0, ← h5] at h4
  refine ⟨h4, ?_⟩
  conv_lhs => rw [h4]
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, h3,
    norm_smul, norm_smul, h1, h2]
  simp [mul_pow, sq_abs]

/-- **The unit tangent turns at the rate `v κ`**: `T' = v κ N`, so along the
path, per unit of length, `dT/ds = κ N`. -/
theorem tangent_turns {u : ℝ → E2} {w : E2} {t : ℝ}
    (hu : HasDerivAt u w t) (h0 : u t ≠ 0) :
    HasDerivAt (fun s => tangent (u s))
      ((‖u t‖ * curvature (u t) w) • normal (u t)) t := by
  have hv : 0 < ‖u t‖ := norm_pos_iff.2 h0
  obtain ⟨h1, T', h2, h3, h4⟩ := acceleration_split hu h0
  refine h2.congr_deriv ?_
  have h5 := (acceleration_plane hu h0 h1).1
  have h6 : ‖u t‖ • T' = ‖u t‖ •
      ((‖u t‖ * curvature (u t) w) • normal (u t)) := by
    have h7 := h4.symm.trans h5
    rw [tangent] at h7
    rw [add_left_cancel h7, smul_smul]
    congr 1
    ring
  exact smul_right_injective E2 hv.ne' h6

/-- **The projectile again**: velocity `(p, q)`, acceleration `(0, -g)`. The
part along the path is `-g q/v`, the part across it `v² κ = -g p/v`, with the
speed `v`; and `κ = -g p/v³`. -/
theorem projectile_split (g p q : ℝ) (hp : p ≠ 0) :
    ⟪(!₂[p, q] : E2), !₂[0, -g]⟫ / ‖(!₂[p, q] : E2)‖ =
      -(g * q) / √(p ^ 2 + q ^ 2) ∧
    ‖(!₂[p, q] : E2)‖ ^ 2 * curvature !₂[p, q] !₂[0, -g] =
      -(g * p) / √(p ^ 2 + q ^ 2) ∧
    curvature !₂[p, q] !₂[0, -g] = -(g * p) / √(p ^ 2 + q ^ 2) ^ 3 := by
  have h2 : ‖(!₂[p, q] : E2)‖ = √(p ^ 2 + q ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  have h3 : 0 < √(p ^ 2 + q ^ 2) := by
    refine Real.sqrt_pos.2 ?_
    positivity
  have h4 : curvature !₂[p, q] !₂[0, -g] =
      -(g * p) / √(p ^ 2 + q ^ 2) ^ 3 := by
    rw [curvature, h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  refine ⟨?_, ?_, h4⟩
  · rw [inner2, h2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  · rw [h4, h2]
    field_simp

/-- In numbers, `20 m/s` at `45°`, `g = 9.81`: at the start both parts have
the size `6.94` and the radius is `57.7`; at the top the radius is `20.39`,
twice the height. -/
theorem projectile_radii {p : ℝ} (hp : p = 20 * Real.cos (Real.pi / 4)) :
    (6.936 < 9.81 * p / √(p ^ 2 + p ^ 2) ∧
      9.81 * p / √(p ^ 2 + p ^ 2) < 6.937) ∧
    (57.66 < 1 / |curvature !₂[p, p] !₂[0, -9.81]| ∧
      1 / |curvature !₂[p, p] !₂[0, -9.81]| < 57.67) ∧
    (20.38 < 1 / |curvature !₂[p, 0] !₂[0, -9.81]| ∧
      1 / |curvature !₂[p, 0] !₂[0, -9.81]| < 20.39) ∧
    1 / |curvature !₂[p, 0] !₂[0, -9.81]| =
      2 * (20 ^ 2 * Real.sin (Real.pi / 4) ^ 2 / (2 * 9.81)) := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : 0 < √2 := by positivity
  have h3 : 1.41421 < √2 := by nlinarith
  have h4 : √2 < 1.41422 := by nlinarith
  have hp1 : p = 10 * √2 := by rw [hp, Real.cos_pi_div_four]; ring
  have hp0 : 0 < p := by rw [hp1]; positivity
  have hp2 : p ^ 2 = 200 := by rw [hp1, mul_pow, h2]; norm_num
  have e1 : √(p ^ 2 + p ^ 2) = 20 := by
    rw [hp2, show (200 : ℝ) + 200 = 20 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have e2 : √(p ^ 2 + 0 ^ 2) = p := by
    rw [zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_sq hp0.le
  have e3 : 1 / |curvature !₂[p, p] !₂[0, -9.81]| = 8000 / (9.81 * p) := by
    rw [(projectile_split 9.81 p p hp0.ne').2.2, e1, abs_div, abs_neg,
      abs_of_pos (by positivity), abs_of_pos (by positivity), one_div_div]
    norm_num
  have e4 : 1 / |curvature !₂[p, 0] !₂[0, -9.81]| = 200 / 9.81 := by
    rw [(projectile_split 9.81 p 0 hp0.ne').2.2, e2, abs_div, abs_neg,
      abs_of_pos (by positivity), abs_of_pos (by positivity), one_div_div,
      ← hp2]
    field_simp
  rw [e1, e3, e4, Real.sin_pi_div_four, div_pow, h2, hp1]
  refine ⟨⟨by linarith, by linarith⟩, ⟨?_, ?_⟩, by norm_num, by norm_num⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-! ## The exercises -/

/-- Exercise 1: `1/(x + h) = 1/x - h/x² + h²/(x²(x + h))`, so the derivative
of `1/x` is `-1/x²`. -/
theorem ex_reciprocal {x : ℝ} (hx : x ≠ 0) :
    (∀ h : ℝ, x + h ≠ 0 →
      1 / (x + h) = 1 / x + -(1 / x ^ 2) * h + h ^ 2 / (x ^ 2 * (x + h))) ∧
    HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x := by
  refine ⟨fun h hh => ?_, ?_⟩
  · field_simp
    ring
  · simpa [one_div] using hasDerivAt_inv hx

/-- Exercise 2: `x⁵ + x = 1` has exactly one real solution, and it lies
between `0` and `1`. -/
theorem ex_one_root :
    ∃ x ∈ Ioo (0 : ℝ) 1, x ^ 5 + x = 1 ∧ ∀ y : ℝ, y ^ 5 + y = 1 → y = x := by
  have hd : ∀ x : ℝ,
      HasDerivAt (fun x : ℝ => x ^ 5 + x) (5 * x ^ 4 + 1) x := by
    intro x
    exact ((hasDerivAt_pow 5 x).add (hasDerivAt_id' x)).congr_deriv
      (by norm_num)
  have hc : Continuous fun x : ℝ => x ^ 5 + x := by fun_prop
  obtain ⟨x, hx, h1⟩ := intermediate_value_Ioo (zero_le_one' ℝ)
    hc.continuousOn (show (1 : ℝ) ∈ Ioo _ _ by norm_num)
  refine ⟨x, hx, h1, fun y hy => ?_⟩
  by_contra hne
  have key : ∀ s t : ℝ, s < t → s ^ 5 + s < t ^ 5 + t := by
    intro s t hst
    exact (increasing (a := s - 1) (b := t + 1) fun x _ => hd x).2
      (fun x _ => by positivity) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ hst
  rcases lt_or_gt_of_ne hne with h | h
  · have := key _ _ h
    simp only at h1; linarith
  · have := key _ _ h
    simp only at h1; linarith

/-- Exercise 3: `f(x) = x⁴ - 4x³`. The derivative `4x³ - 12x²` is zero at `0`
and `3` only. At `0` the first derivative that does not vanish is the third,
`-24`: no extremum. At `3` it is the second, `36`: a minimum, `-27`. -/
theorem ex_quartic :
    (∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 4 - 4 * x ^ 3)
      (4 * x ^ 3 - 12 * x ^ 2) x ∧
      (4 * x ^ 3 - 12 * x ^ 2 = 0 ↔ x = 0 ∨ x = 3)) ∧
    ¬ IsLocalExtr (fun x : ℝ => x ^ 4 - 4 * x ^ 3) 0 ∧
    (∀ x : ℝ, x ≠ 3 → -27 < x ^ 4 - 4 * x ^ 3) ∧
    (3 : ℝ) ^ 4 - 4 * 3 ^ 3 = -27 := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ 4 - 4 * x ^ 3)
      (4 * x ^ 3 - 12 * x ^ 2) x := by
    intro x
    refine ((hasDerivAt_pow 4 x).sub
      ((hasDerivAt_pow 3 x).const_mul 4)).congr_deriv ?_
    norm_num
    ring
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 4 * x ^ 3 - 12 * x ^ 2)
      (12 * x ^ 2 - 24 * x) x := by
    intro x
    refine (((hasDerivAt_pow 3 x).const_mul 4).sub
      ((hasDerivAt_pow 2 x).const_mul 12)).congr_deriv ?_
    norm_num
    ring
  have h3 : HasDerivAt (fun x : ℝ => 12 * x ^ 2 - 24 * x) (-24) 0 := by
    refine (((hasDerivAt_pow 2 (0 : ℝ)).const_mul 12).sub
      ((hasDerivAt_id' (0 : ℝ)).const_mul 24)).congr_deriv ?_
    norm_num
  refine ⟨fun x => ⟨h1 x, ?_⟩, ?_, fun x hx => ?_, by norm_num⟩
  · rw [show 4 * x ^ 3 - 12 * x ^ 2 = 4 * x ^ 2 * (x - 3) by ring,
      mul_eq_zero, sub_eq_zero]
    simp
  · refine (first_nonzero_derivative (n := 2) (a := 0) (F := fun k x =>
      match k with
      | 0 => x ^ 4 - 4 * x ^ 3
      | 1 => 4 * x ^ 3 - 12 * x ^ 2
      | 2 => 12 * x ^ 2 - 24 * x
      | _ => -24) (fun k hk => Eventually.of_forall fun x => ?_) h3
      ?_).2.2 (by decide) (by norm_num)
    · interval_cases k
      · exact h1 x
      · exact h2 x
    · intro k h1 h2
      interval_cases k <;> norm_num
  · have h : 0 < (x - 3) ^ 2 := by
      have := sub_ne_zero.2 hx
      positivity
    nlinarith [mul_pos h (show 0 < (x + 1) ^ 2 + 2 by positivity)]

/-- Exercise 4: `√(1 + x)` lies above `1 + x/2 - x²/8`, by at most `x³/16`,
for every `x > 0`; at `x = 0.1` this gives `1.04875`, with an error of at
most `0.0000625`. -/
theorem ex_square_root :
    (∀ x : ℝ, 0 < x → 0 < √(1 + x) - (1 + x / 2 - x ^ 2 / 8) ∧
      √(1 + x) - (1 + x / 2 - x ^ 2 / 8) ≤ x ^ 3 / 16) ∧
    (1.04875 < √1.1 ∧ √1.1 ≤ 1.04875 + 0.0000625) := by
  have key : ∀ x : ℝ, 0 < x →
      0 < √(1 + x) - (1 + x / 2 - x ^ 2 / 8) ∧
      √(1 + x) - (1 + x / 2 - x ^ 2 / 8) ≤ x ^ 3 / 16 := by
    intro x hx
    obtain ⟨c, hc, h1⟩ := taylor_lagrange (n := 2) (a := 0) (x := x)
      (F := fun k x => (∏ j ∈ Finset.range k, ((1 / 2 : ℝ) - j)) *
        (1 + x) ^ ((1 / 2 : ℝ) - k)) hx.ne
      (fun k _ t ht => by
        rw [uIcc_of_le hx.le] at ht
        exact (power_family (1 / 2) k
          (by linarith [ht.1])).continuousAt.continuousWithinAt)
      (fun k _ t ht => by
        rw [uIoo_of_le hx.le] at ht
        exact power_family (1 / 2) k (by linarith [ht.1]))
    rw [uIoo_of_le hx.le] at hc
    norm_num [Finset.sum_range_succ, Finset.prod_range_succ,
      Nat.factorial] at h1
    rw [← Real.sqrt_eq_rpow] at h1
    have hc1 : 1 < 1 + c := by linarith [hc.1]
    have h2 : 0 < (1 + c) ^ (-(5 / 2) : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    have h3 : (1 + c) ^ (-(5 / 2) : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hc1 (by norm_num)
    have h4 : 0 < x ^ 3 := by positivity
    rw [h1]
    constructor <;> nlinarith [mul_pos h4 h2,
      mul_lt_mul_of_pos_left h3 h4]
  refine ⟨key, ?_⟩
  have h := key 0.1 (by norm_num)
  rw [show (1 : ℝ) + 0.1 = 1.1 by norm_num] at h
  constructor <;> [have h1 := h.1; have h1 := h.2] <;> norm_num at h1 ⊢ <;>
    linarith

/-- Exercise 5: `90` km/h is `25` m/s; in a bend of the radius `125` m the
normal part is `5`, and with the braking `2` the whole acceleration has the
size `√29`, about `5.39`. -/
theorem ex_car : (90 : ℝ) * 1000 / 3600 = 25 ∧ (25 : ℝ) ^ 2 / 125 = 5 ∧
    √(2 ^ 2 + 5 ^ 2) = √29 ∧ 5.38 < √29 ∧ √29 < 5.39 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Exercise 6: the curve `y = eˣ`, as the motion `(x, eˣ)`, is most curved at
`x = -(ln 2)/2` alone, where the curvature is `2/(3√3)`, about `0.385`. -/
theorem ex_exponential :
    (∀ x : ℝ, HasDerivAt (fun x => (!₂[x, Real.exp x] : E2))
        !₂[1, Real.exp x] x ∧
      HasDerivAt (fun x => (!₂[1, Real.exp x] : E2)) !₂[0, Real.exp x] x) ∧
    (∀ x : ℝ, curvature !₂[1, Real.exp x] !₂[0, Real.exp x] ≤
      2 / (3 * √3)) ∧
    (∀ x : ℝ, curvature !₂[1, Real.exp x] !₂[0, Real.exp x] =
      2 / (3 * √3) ↔ x = -Real.log 2 / 2) ∧
    0.3849 < 2 / (3 * √3) ∧ 2 / (3 * √3) < 0.3850 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  -- the square of the curvature, with `s = e²ˣ`
  have hsq : ∀ x : ℝ, 0 < curvature !₂[1, Real.exp x] !₂[0, Real.exp x] ∧
      (2 / (3 * √3)) ^ 2 -
        curvature !₂[1, Real.exp x] !₂[0, Real.exp x] ^ 2 =
      (2 * Real.exp x ^ 2 - 1) ^ 2 * (Real.exp x ^ 2 + 4) /
        (27 * (1 + Real.exp x ^ 2) ^ 3) := by
    intro x
    have h1 := Real.exp_pos x
    have h2 : 0 < 1 + Real.exp x ^ 2 := by positivity
    have h4 : √(1 + Real.exp x ^ 2) ^ 2 = 1 + Real.exp x ^ 2 :=
      Real.sq_sqrt h2.le
    rw [curvature_slope]
    refine ⟨by positivity, ?_⟩
    rw [div_pow, div_pow, mul_pow, h3, ← pow_mul, mul_comm 3 2, pow_mul, h4]
    field_simp
    ring
  have hB : 0 < 2 / (3 * √3) := by positivity
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · obtain ⟨g1, g2, -⟩ := curvature_graph (x := x)
      (Eventually.of_forall Real.hasDerivAt_exp) (Real.hasDerivAt_exp x)
    exact ⟨g1.self_of_nhds, g2⟩
  · obtain ⟨h1, h2⟩ := hsq x
    refine le_of_sq_le_sq ?_ hB.le
    have : 0 ≤ (2 * Real.exp x ^ 2 - 1) ^ 2 * (Real.exp x ^ 2 + 4) /
      (27 * (1 + Real.exp x ^ 2) ^ 3) := by positivity
    linarith
  · obtain ⟨h1, h2⟩ := hsq x
    rw [← sq_eq_sq₀ h1.le hB.le, eq_comm, ← sub_eq_zero, h2]
    have h4 : 0 < Real.exp x ^ 2 + 4 := by positivity
    have h5 : 0 < 27 * (1 + Real.exp x ^ 2) ^ 3 := by positivity
    rw [div_eq_zero_iff, mul_eq_zero]
    simp only [h5.ne', h4.ne', or_false, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, pow_eq_zero_iff]
    rw [sub_eq_zero, ← Real.exp_natCast_mul, Nat.cast_ofNat]
    constructor
    · intro h
      have h6 : Real.exp (2 * x) = 2⁻¹ := by linarith
      have h7 := congrArg Real.log h6
      rw [Real.log_exp, Real.log_inv] at h7
      linarith
    · rintro rfl
      rw [show (2 : ℝ) * (-Real.log 2 / 2) = -Real.log 2 by ring,
        Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
  · rw [lt_div_iff₀ (by positivity)]
    have : √3 < 1.732051 := by nlinarith
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have : 1.73205 < √3 := by nlinarith
    linarith

end IntroDerivative
