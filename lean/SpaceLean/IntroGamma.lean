/-
Shortcuts: Gauss, Gamma and Beta
(lesson `integral_shortcuts_gauss_gamma_beta`).

* Symmetry: odd and even functions, the mirror in the middle of the interval
  (`mirror_integral`, `mirror_sum`), two mirrors that make a period
  (`two_mirrors`, `period_integral`), and the odd function `1/x`, which has no
  integral over `[-1, 1]`.
* A parameter: Lebesgue's theorem (`dominated_convergence`), the derivative
  under the integral sign with an integrable bound
  (`derivative_under_integral`), Dirichlet's integral with the error `2/R`
  (`dirichlet_error`), and an example where the rule is false
  (`leibniz_fails`, `leibniz_no_bound`).
* The Gaussian integral with one variable only: a sum that does not depend on
  `t` (`gauss_sum`), hence `√π` (`gauss_line`); completing the square, the
  moments, the normal density, a bell against a wave (`gauss_wave`), and the
  sum of `e^{-n²}` over the integers.
* Gamma and Beta: where they converge, the recursion, the factorials, the
  half integers, the shape of the graph, the theorem of Bohr and Mollerup;
  `Β(p, q) = Γ(p) Γ(q)/Γ(p + q)` and the other faces of `Β`.
* The table "by what do you recognize which one": every row as a theorem
  (`row_log`, `row_root`, …), exactly where the rows converge
  (`rows_converge`), and every example of the table.
* Three uses: Wallis's product and Stirling's formula with its error
  (`stirling_limit` by Laplace's method with a common bound, `stirling`,
  `stirling_error`), the volume of the unit ball in every dimension
  (`ball_volume`, `ball_largest`), and the pendulum let go from 90°
  (`pendulum_fall`, `pendulum_period`, `pendulum_ratio`).
* The answers of the six exercises (`ex_…`).

An integral over `(0, ∞)` is written over `Set.Ioi 0`. In Lean an integral
that does not converge has the value `0`; therefore the theorems say where the
integrals converge. Decimals are enclosed between two bounds.
-/
import Mathlib

namespace IntroGamma

open Real Set MeasureTheory Filter Topology
open scoped Nat

/-! ## Symmetry -/

/-- **An odd function.** If `f (-x) = -f x` for all `x`, then the integral of
`f` over `[-a, a]` is `0`. -/
theorem odd_integral {f : ℝ → ℝ} (hf : ∀ x, f (-x) = -f x) (a : ℝ) :
    ∫ x in (-a)..a, f x = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) f
  simp only [hf, intervalIntegral.integral_neg, neg_neg] at h
  linarith

/-- **An even function.** If `f (-x) = f x` for all `x`, then the integral
over `[-a, a]` is twice the integral over `[0, a]`. -/
theorem even_integral {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) {a : ℝ}
    (hi : IntervalIntegrable f volume 0 a) :
    ∫ x in (-a)..a, f x = 2 * ∫ x in 0..a, f x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := a) f
  simp only [hf, neg_zero] at h
  have hi' : IntervalIntegrable f volume (-a) 0 := by
    have := (IntervalIntegrable.iff_comp_neg (f := f)).1 hi.symm
    simpa [hf] using this
  rw [← intervalIntegral.integral_add_adjacent_intervals hi' hi, ← h]
  ring

/-- **The mirror in the middle of the interval.** The reflection
`x ↦ a + b - x` exchanges the ends of `[a, b]` and keeps the integral. -/
theorem mirror_integral (f : ℝ → ℝ) (a b : ℝ) :
    ∫ x in a..b, f (a + b - x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_comp_sub_left f (a + b)]
  congr 1 <;> ring

/-- **A sum that the mirror keeps constant.** If `f x + f (a + b - x) = c` on
the interval, then the integral is `c (b - a) / 2`. -/
theorem mirror_sum {f : ℝ → ℝ} {a b c : ℝ}
    (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ uIcc a b, f x + f (a + b - x) = c) :
    ∫ x in a..b, f x = c * (b - a) / 2 := by
  have h1 := mirror_integral f a b
  have hf' : IntervalIntegrable (fun x => f (a + b - x)) volume a b := by
    have := (hf.comp_sub_left (a + b)).symm
    simpa using this
  have h2 : ∫ x in a..b, (f x + f (a + b - x)) = ∫ _x in a..b, c :=
    intervalIntegral.integral_congr h
  rw [intervalIntegral.integral_add hf hf', h1,
    intervalIntegral.integral_const, smul_eq_mul] at h2
  linarith

/-- The denominator `sinⁿ x + cosⁿ x` does not vanish on `[0, π/2]`. -/
private theorem sin_cos_pow_pos (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) :
    0 < sin x ^ n + cos x ^ n := by
  have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx.1 (by
    linarith [hx.2, pi_pos])
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos],
    hx.2⟩
  rcases hs.eq_or_lt with h0 | h0
  · have : cos x ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq x]
    have hc' : cos x = 1 := by nlinarith
    rw [hc', one_pow]
    positivity
  · positivity

/-- **Worked example.** For every `n`, the integral of
`sinⁿ x / (sinⁿ x + cosⁿ x)` over `[0, π/2]` is `π/4`. -/
theorem sin_cos_quarter (n : ℕ) :
    ∫ x in 0..π / 2, sin x ^ n / (sin x ^ n + cos x ^ n) = π / 4 := by
  have hpi : (0 : ℝ) ≤ π / 2 := by positivity
  have hc : ContinuousOn
      (fun x => sin x ^ n / (sin x ^ n + cos x ^ n)) (uIcc 0 (π / 2)) := by
    rw [uIcc_of_le hpi]
    have h1 : Continuous fun x => sin x ^ n := by fun_prop
    have h2 : Continuous fun x => sin x ^ n + cos x ^ n := by fun_prop
    exact h1.continuousOn.div h2.continuousOn
      fun x hx => (sin_cos_pow_pos n hx).ne'
  rw [mirror_sum (c := 1) hc.intervalIntegrable]
  · ring
  · intro x hx
    rw [uIcc_of_le hpi] at hx
    have h1 := (sin_cos_pow_pos n hx).ne'
    have e : 0 + π / 2 - x = π / 2 - x := by ring
    simp only [e, sin_pi_div_two_sub, cos_pi_div_two_sub]
    rw [add_comm (cos x ^ n), ← add_div, div_self h1]

/-- **Worked example.** The integral of `ln (1 + tan x)` over `[0, π/4]` is
`(π/8) ln 2`: the mirror `x ↦ π/4 - x` turns `1 + tan x` into
`2/(1 + tan x)`. -/
theorem log_tan_quarter :
    (∀ x ∈ Icc 0 (π / 4), 1 + tan (π / 4 - x) = 2 / (1 + tan x)) ∧
      ∫ x in 0..π / 4, log (1 + tan x) = π / 8 * log 2 := by
  have hpi := pi_pos
  have hcos : ∀ x ∈ Icc 0 (π / 4), 0 < cos x := fun x hx =>
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsin : ∀ x ∈ Icc 0 (π / 4), 0 ≤ sin x := fun x hx =>
    sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2])
  have hmir : ∀ x ∈ Icc 0 (π / 4), 1 + tan (π / 4 - x) = 2 / (1 + tan x) := by
    intro x hx
    have h1 := hcos x hx
    have h2 := hsin x hx
    have h3 := hcos (π / 4 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hs : 0 < √(2 : ℝ) := by positivity
    have h4 : cos (π / 4 - x) = √2 / 2 * (cos x + sin x) := by
      rw [cos_sub, cos_pi_div_four, sin_pi_div_four]
      ring
    have h5 : sin (π / 4 - x) = √2 / 2 * (cos x - sin x) := by
      rw [sin_sub, cos_pi_div_four, sin_pi_div_four]
      ring
    have h6 : 0 < cos x + sin x := by linarith
    rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, h4, h5]
    field_simp
    ring
  refine ⟨hmir, ?_⟩
  have htan : ∀ x ∈ Icc 0 (π / 4), 0 ≤ tan x := fun x hx => by
    rw [tan_eq_sin_div_cos]
    exact div_nonneg (hsin x hx) (hcos x hx).le
  have hc : ContinuousOn (fun x => log (1 + tan x)) (Icc 0 (π / 4)) := by
    refine ContinuousOn.log ?_ fun x hx => by linarith [htan x hx]
    refine continuousOn_const.add ?_
    exact continuousOn_tan.mono fun x hx => (hcos x hx).ne'
  have hle : (0 : ℝ) ≤ π / 4 := by positivity
  have h := mirror_sum (a := 0) (b := π / 4) (c := log 2)
    (f := fun x => log (1 + tan x)) (by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [uIcc_of_le hle]) fun x hx => by
        rw [uIcc_of_le hle] at hx
        have h1 := htan x hx
        have h2 : (0 : ℝ) < 1 + tan x := by linarith
        simp only [zero_add]
        rw [hmir x hx, ← log_mul h2.ne' (by positivity)]
        congr 1
        field_simp
  rw [h]
  ring

/-- **Two mirrors make a period.** If the graph of `f` is symmetric about the
lines `x = a` and `x = b`, then `f` has the period `2(b - a)`. -/
theorem two_mirrors {f : ℝ → ℝ} {a b : ℝ} (ha : ∀ x, f (2 * a - x) = f x)
    (hb : ∀ x, f (2 * b - x) = f x) (x : ℝ) :
    f (x + 2 * (b - a)) = f x := by
  calc f (x + 2 * (b - a)) = f (2 * b - (2 * a - x)) := by congr 1; ring
    _ = f (2 * a - x) := hb _
    _ = f x := ha x

/-- **One period is as good as another.** If `f` has the period `T`, its
integral over every interval `[c, c + T]` is the one over `[0, T]`. -/
theorem period_integral {f : ℝ → ℝ} {T : ℝ} (h : ∀ x, f (x + T) = f x)
    (c : ℝ) : ∫ x in c..c + T, f x = ∫ x in 0..T, f x := by
  have hp : Function.Periodic f T := h
  simpa using hp.intervalIntegral_add_eq c 0

/-- **Worked example.** `sin²` has the period `π`, `cos²` is its shift by
`π/2`, and over a period both have the integral `π/2`. So the mean square of
`U sin` over a period is `U²/2`. For `U = 325` its root is `230`, to the
nearest integer. -/
theorem mean_square :
    (∀ x, sin (x + π) ^ 2 = sin x ^ 2) ∧
    (∀ x, cos x ^ 2 = sin (x + π / 2) ^ 2) ∧
    ∫ x in 0..π, sin x ^ 2 = π / 2 ∧ ∫ x in 0..π, cos x ^ 2 = π / 2 ∧
    (∀ U : ℝ, (∫ x in 0..π, (U * sin x) ^ 2) / π = U ^ 2 / 2) ∧
    |√((325 : ℝ) ^ 2 / 2) - 230| < 1 / 2 := by
  have hpi := pi_pos
  have h1 : ∀ x, sin (x + π) ^ 2 = sin x ^ 2 := fun x => by
    rw [sin_add_pi]; ring
  have h2 : ∀ x, cos x ^ 2 = sin (x + π / 2) ^ 2 := fun x => by
    rw [sin_add_pi_div_two]
  have h3 : ∫ x in 0..π, cos x ^ 2 = ∫ x in 0..π, sin x ^ 2 := by
    calc ∫ x in 0..π, cos x ^ 2 = ∫ x in 0..π, sin (x + π / 2) ^ 2 := by
          simp only [h2]
      _ = ∫ x in (0 + π / 2)..(π + π / 2), sin x ^ 2 :=
          intervalIntegral.integral_comp_add_right (fun x => sin x ^ 2) _
      _ = ∫ x in (π / 2)..(π / 2 + π), sin x ^ 2 := by
          rw [zero_add, add_comm π (π / 2)]
      _ = _ := period_integral (f := fun x => sin x ^ 2) h1 _
  have h4 : (∫ x in 0..π, sin x ^ 2) + ∫ x in 0..π, cos x ^ 2 = π := by
    have hs : Continuous fun x => sin x ^ 2 := by fun_prop
    have hc : Continuous fun x => cos x ^ 2 := by fun_prop
    rw [← intervalIntegral.integral_add (hs.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simp
  have h5 : ∫ x in 0..π, sin x ^ 2 = π / 2 := by linarith
  refine ⟨h1, h2, h5, by rw [h3, h5], fun U => ?_, ?_⟩
  · simp only [mul_pow]
    rw [intervalIntegral.integral_const_mul, h5]
    field_simp
  · have l : (229.5 : ℝ) < √((325 : ℝ) ^ 2 / 2) := by
      rw [lt_sqrt (by norm_num)]; norm_num
    have u : √((325 : ℝ) ^ 2 / 2) < 230.5 := by
      rw [sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]
    constructor <;> linarith

/-- **The mirror needs an integral.** `1/x` is odd, but it has no integral
over `[-1, 1]`. -/
theorem inv_not_integrable :
    (∀ x : ℝ, (-x)⁻¹ = -x⁻¹) ∧
      ¬ IntervalIntegrable (fun x : ℝ => x⁻¹) volume (-1) 1 := by
  refine ⟨fun x => inv_neg, ?_⟩
  rw [intervalIntegrable_inv_iff]
  norm_num

/-! ## A parameter -/

/-- **Lebesgue's theorem on dominated convergence.** Let `f n x → h x` at
every point `x` of `I`, and let one function `g`, integrable over `I`, bound
all `f n`. Then `h` is integrable, and the limit passes under the integral. -/
theorem dominated_convergence {f : ℕ → ℝ → ℝ} {h g : ℝ → ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hf : ∀ n, IntegrableOn (f n) I)
    (hl : ∀ x ∈ I, Tendsto (fun n => f n x) atTop (𝓝 (h x)))
    (hb : ∀ n, ∀ x ∈ I, |f n x| ≤ g x) (hg : IntegrableOn g I) :
    IntegrableOn h I ∧
      Tendsto (fun n => ∫ x in I, f n x) atTop (𝓝 (∫ x in I, h x)) := by
  have hm : ∀ n, AEStronglyMeasurable (f n) (volume.restrict I) :=
    fun n => (hf n).aestronglyMeasurable
  have hl' : ∀ᵐ x ∂volume.restrict I,
      Tendsto (fun n => f n x) atTop (𝓝 (h x)) :=
    (ae_restrict_mem hI).mono hl
  refine ⟨Integrable.mono' hg (aestronglyMeasurable_of_tendsto_ae _ hm hl')
    ((ae_restrict_mem hI).mono fun x hx => ?_),
    tendsto_integral_of_dominated_convergence g hm hg
      (fun n => (ae_restrict_mem hI).mono (hb n)) hl'⟩
  exact le_of_tendsto (hl x hx).abs (Eventually.of_forall fun n => hb n x hx)

/-- **Differentiation under the integral sign.** Let `I` be an interval (or
any measurable set). For all `t` with `|t - t₀| < δ` let `f t` be integrable
on `I`, let `f t x` have the derivative `f' t x` in `t` for every `x` in `I`,
and let `|f' t x| ≤ g x` with one function `g`, integrable on `I`, that does
not depend on `t`. Then the derivative goes under the integral sign. -/
theorem derivative_under_integral {f f' : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {I : Set ℝ} (hI : MeasurableSet I) {t₀ δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t, |t - t₀| < δ → IntegrableOn (f t) I)
    (hd : ∀ x ∈ I, ∀ t, |t - t₀| < δ →
      HasDerivAt (fun s => f s x) (f' t x) t)
    (hb : ∀ x ∈ I, ∀ t, |t - t₀| < δ → |f' t x| ≤ g x)
    (hg : IntegrableOn g I) :
    HasDerivAt (fun t => ∫ x in I, f t x) (∫ x in I, f' t₀ x) t₀ := by
  have hball : Metric.ball t₀ δ ∈ 𝓝 t₀ := Metric.ball_mem_nhds t₀ hδ
  have h0 : |t₀ - t₀| < δ := by simpa using hδ
  -- the derivative is a limit of difference quotients, so it is measurable
  have hm : AEStronglyMeasurable (f' t₀) (volume.restrict I) := by
    let u : ℕ → ℝ := fun n => δ / 2 * (1 / ((n : ℝ) + 1))
    have hu : Tendsto u atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (δ / 2)
      rwa [mul_zero] at this
    have hu0 : ∀ n, 0 < u n := fun n => by positivity
    have hu1 : ∀ n, u n < δ := fun n => by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      have : u n ≤ δ / 2 * 1 := by
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => (u n)⁻¹ • (f (t₀ + u n) x - f t₀ x)) (fun n => ?_) ?_
    · have h1 := hf (t₀ + u n) (by
        rw [add_sub_cancel_left, abs_of_pos (hu0 n)]
        exact hu1 n)
      exact (h1.sub (hf t₀ h0)).aestronglyMeasurable.const_smul (u n)⁻¹
    · filter_upwards [ae_restrict_mem hI] with x hx
      have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (hd x hx t₀ h0))
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨hu, ?_⟩)
      exact Eventually.of_forall fun n => (hu0 n).ne'
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := g)
    hball ?_ (hf t₀ h0) hm ?_ hg ?_).2
  · filter_upwards [hball] with t ht
    exact (hf t (by simpa [Real.dist_eq] using ht)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hI] with x hx t ht
    exact hb x hx t (by simpa [Real.dist_eq] using ht)
  · filter_upwards [ae_restrict_mem hI] with x hx t ht
    exact hd x hx t (by simpa [Real.dist_eq] using ht)

/-- **Leibniz's rule on a closed bounded interval.** For `|t - t₀| ≤ δ` and
`a ≤ x ≤ b` let the derivative `f' t x` in `t` be continuous in both
variables. Then a constant bounds it, and the derivative goes under the
integral sign. -/
theorem leibniz_closed_interval {f f' : ℝ → ℝ → ℝ} {a b t₀ δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ)
    (hf : ∀ t, |t - t₀| < δ → IntervalIntegrable (f t) volume a b)
    (hd : ∀ x ∈ Icc a b, ∀ t, |t - t₀| < δ →
      HasDerivAt (fun s => f s x) (f' t x) t)
    (hc : ContinuousOn (fun p : ℝ × ℝ => f' p.1 p.2)
      (Icc (t₀ - δ) (t₀ + δ) ×ˢ Icc a b)) :
    HasDerivAt (fun t => ∫ x in a..b, f t x) (∫ x in a..b, f' t₀ x) t₀ := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  simp only [intervalIntegral.integral_of_le hab]
  refine derivative_under_integral (g := fun _ => C) measurableSet_Ioc hδ
    (fun t ht => (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (hf t ht)) (fun x hx t ht => hd x (Ioc_subset_Icc_self hx) t ht)
    (fun x hx t ht => hC (t, x) ⟨?_, Ioc_subset_Icc_self hx⟩)
    (integrableOn_const (by simp))
  have := abs_lt.1 ht
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- `e^{-tx}` is integrable on `(0, ∞)` for `t > 0`. -/
private theorem exp_integrable {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => exp (-(t * x))) (Ioi 0) := by
  simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 ht

/-- A continuous function dominated by `e^{-tx}` is integrable there. -/
private theorem damped_integrable {t : ℝ} (ht : 0 < t) {h : ℝ → ℝ}
    (hm : Measurable h) (hb : ∀ x ∈ Ioi (0 : ℝ), |h x| ≤ 1) :
    IntegrableOn (fun x => exp (-(t * x)) * h x) (Ioi 0) := by
  refine (exp_integrable ht).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (hb x hx)

private theorem abs_sin_div_le (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
    |sin x / x| ≤ 1 := by
  have hx' : (0 : ℝ) < x := hx
  rw [abs_div, abs_of_pos hx', div_le_one hx']
  calc |sin x| ≤ |x| := abs_sin_le_abs
    _ = x := abs_of_pos hx'

/-- The integral of `e^{-tx} sin x` over `(0, ∞)` is `1/(1 + t²)`,
for `t > 0`. -/
theorem damped_sine {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi 0, exp (-(t * x)) * sin x = 1 / (1 + t ^ 2) := by
  have h1 : (1 + t ^ 2 : ℝ) ≠ 0 := by positivity
  have hG : ∀ x ∈ Ici (0 : ℝ), HasDerivAt
      (fun x => -(exp (-(t * x)) * (t * sin x + cos x)) / (1 + t ^ 2))
      (exp (-(t * x)) * sin x) x := by
    intro x _
    have he : HasDerivAt (fun x => exp (-(t * x)))
        (exp (-(t * x)) * -(t * 1)) x :=
      ((hasDerivAt_id' x).const_mul t).neg.exp
    have hs := ((hasDerivAt_sin x).const_mul t).add (hasDerivAt_cos x)
    refine ((he.mul hs).neg.div_const (1 + t ^ 2)).congr_deriv ?_
    simp only [Pi.add_apply]
    field_simp
    ring
  have hlim : Tendsto
      (fun x => -(exp (-(t * x)) * (t * sin x + cos x)) / (1 + t ^ 2))
      atTop (𝓝 0) := by
    have he : Tendsto (fun x => exp (-(t * x))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ht)
    have hb : ∀ x, |t * sin x + cos x| ≤ t + 1 := fun x => by
      refine (abs_add_le _ _).trans (add_le_add ?_ (abs_cos_le_one x))
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_of_le_one_right ht.le (abs_sin_le_one x)
    have h2 : Tendsto (fun x => exp (-(t * x)) * (t * sin x + cos x)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (a := fun x => exp (-(t * x)) * (t + 1))
        (fun x => ?_) (by simpa using he.mul_const (t + 1))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hb x) (exp_pos _).le
    simpa using h2.neg.div_const (1 + t ^ 2)
  have hi := damped_integrable ht measurable_sin
    fun x _ => abs_sin_le_one x
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hG hi hlim]
  simp
  field_simp

/-- **The derivative in the parameter.** `F(t) = ∫₀^∞ e^{-tx} (sin x)/x dx`
has the derivative `-1/(1 + t²)` at every `t > 0`: the factor `1/x` is
gone. The function that dominates is `e^{-(t/2) x}`. -/
theorem damped_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x in Ioi 0, exp (-(s * x)) * (sin x / x))
      (-(1 / (1 + t ^ 2))) t := by
  have hmeas : Measurable fun x : ℝ => sin x / x :=
    measurable_sin.div measurable_id
  have key := derivative_under_integral (I := Ioi (0 : ℝ)) (t₀ := t)
    (f := fun s x => exp (-(s * x)) * (sin x / x))
    (f' := fun s x => -(exp (-(s * x)) * sin x))
    (g := fun x => exp (-(t / 2 * x))) measurableSet_Ioi (half_pos ht)
    (fun s hs => damped_integrable (by
      have := (abs_lt.1 hs).1
      linarith) hmeas abs_sin_div_le)
    (fun x hx s _ => ?_) (fun x hx s hs => ?_) (exp_integrable (half_pos ht))
  · rw [integral_neg, damped_sine ht] at key
    exact key
  · have hx' : x ≠ 0 := (show (0 : ℝ) < x from hx).ne'
    have h1 : HasDerivAt (fun s => exp (-(s * x)))
        (exp (-(s * x)) * -(1 * x)) s :=
      ((hasDerivAt_id' s).mul_const x).neg.exp
    refine (h1.mul_const (sin x / x)).congr_deriv ?_
    field_simp
  · have hx' : (0 : ℝ) < x := hx
    rw [abs_neg, abs_mul, abs_of_pos (exp_pos _)]
    calc exp (-(s * x)) * |sin x| ≤ exp (-(s * x)) * 1 :=
          mul_le_mul_of_nonneg_left (abs_sin_le_one x) (exp_pos _).le
      _ ≤ exp (-(t / 2 * x)) := by
          rw [mul_one, exp_le_exp, neg_le_neg_iff]
          exact mul_le_mul_of_nonneg_right (by
            have := (abs_lt.1 hs).1
            linarith) hx'.le

/-- `|F(t)| ≤ 1/t`. -/
theorem damped_bound {t : ℝ} (ht : 0 < t) :
    |∫ x in Ioi 0, exp (-(t * x)) * (sin x / x)| ≤ 1 / t := by
  have h1 : ∫ x in Ioi (0 : ℝ), exp (-(t * x)) = 1 / t := by
    have := integral_exp_mul_Ioi (neg_lt_zero.2 ht) 0
    simp only [neg_mul, mul_zero, exp_zero] at this
    rw [this]
    field_simp
  rw [← h1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (exp_integrable ht) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_div_le x hx)

/-- **The damped integral.** For every `t > 0` the integral of
`e^{-tx} (sin x)/x` over `(0, ∞)` is `π/2 - arctan t`. -/
theorem damped_sinc {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi 0, exp (-(t * x)) * (sin x / x) = π / 2 - arctan t := by
  set F : ℝ → ℝ := fun s => ∫ x in Ioi 0, exp (-(s * x)) * (sin x / x)
    with hF
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s => F s + arctan s) 0 s := by
    intro s hs
    refine ((damped_deriv hs).add (hasDerivAt_arctan s)).congr_deriv ?_
    ring
  have hconst : ∀ s ∈ Ioi (0 : ℝ), F s + arctan s = F t + arctan t := by
    intro s hs
    refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s => F s + arctan s)
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => ?_) hs ht
    have := (hd y hy).hasFDerivAt.hasFDerivWithinAt (s := Ioi (0 : ℝ))
    rw [this.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hy)]
    ext
    simp
  have hF0 : Tendsto F atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s => 1 / s) ?_ (by
      simpa using tendsto_inv_atTop_zero)
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact damped_bound hs
  have h1 : Tendsto (fun s => F s + arctan s) atTop (𝓝 (0 + π / 2)) :=
    hF0.add (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have h2 : Tendsto (fun s => F s + arctan s) atTop
      (𝓝 (F t + arctan t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    exact (hconst s hs).symm
  have := tendsto_nhds_unique h1 h2
  linarith

/-- The integrand is integrable over every bounded interval `[0, M]`, also
for `t = 0`. -/
private theorem damped_intervalIntegrable (t : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    IntervalIntegrable (fun x => exp (-(t * x)) * (sin x / x)) volume
      0 M := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hM]
  have h1 : IntegrableOn (fun x : ℝ => exp (-(t * x))) (Ioc 0 M) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have h2 : Measurable fun x : ℝ => exp (-(t * x)) := by fun_prop
  refine h1.mono'
    (h2.mul (measurable_sin.div measurable_id)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (abs_sin_div_le x hx.1)

/-- **The tail**, by parts: for `0 < R ≤ M` and every `t ≥ 0` the integral of
`e^{-tx} (sin x)/x` over `[R, M]` is at most `2/R` in absolute value. -/
theorem damped_tail {t R M : ℝ} (ht : 0 ≤ t) (hR : 0 < R) (hM : R ≤ M) :
    |∫ x in R..M, exp (-(t * x)) * (sin x / x)| ≤ 2 / R := by
  have hpos : ∀ x ∈ uIcc R M, 0 < x := fun x hx => by
    rw [uIcc_of_le hM] at hx
    exact hR.trans_le hx.1
  set p : ℝ → ℝ := fun x => exp (-(t * x)) / x with hp
  set p' : ℝ → ℝ := fun x => -(exp (-(t * x)) * (t / x + 1 / x ^ 2))
    with hp'
  have hd : ∀ x ∈ uIcc R M, HasDerivAt p (p' x) x := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have h1 : HasDerivAt (fun x => exp (-(t * x)))
        (exp (-(t * x)) * -(t * 1)) x :=
      ((hasDerivAt_id' x).const_mul t).neg.exp
    refine (h1.div (hasDerivAt_id' x) hx0).congr_deriv ?_
    simp only [hp']
    field_simp
    ring
  have hc : ContinuousOn p' (uIcc R M) := by
    refine ContinuousOn.neg (ContinuousOn.mul (by fun_prop) ?_)
    exact (continuousOn_const.div continuousOn_id
      fun x hx => (hpos x hx).ne').add (continuousOn_const.div
      (continuousOn_id.pow 2) fun x hx => pow_ne_zero 2 (hpos x hx).ne')
  have hneg : ∀ x ∈ uIcc R M, p' x ≤ 0 := fun x hx => by
    have := hpos x hx
    simp only [hp']
    have : 0 ≤ exp (-(t * x)) * (t / x + 1 / x ^ 2) := by positivity
    linarith
  have hppos : ∀ x ∈ uIcc R M, 0 ≤ p x := fun x hx =>
    div_nonneg (exp_pos _).le (hpos x hx).le
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := p) (v := fun x => -cos x) (u' := p') (v' := sin) hd
    (fun x _ => (hasDerivAt_cos x).fun_neg.congr_deriv (neg_neg _))
    hc.intervalIntegrable continuous_sin.continuousOn.intervalIntegrable
  have hsame : ∫ x in R..M, exp (-(t * x)) * (sin x / x) =
      ∫ x in R..M, p x * sin x :=
    intervalIntegral.integral_congr fun x _ => by
      simp only [hp]
      ring
  have hFTC : ∫ x in R..M, p' x = p M - p R :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  have hrest : |∫ x in R..M, p' x * -cos x| ≤ p R - p M := by
    have h1 : ∀ x ∈ uIoc R M, ‖p' x * -cos x‖ ≤ -p' x := fun x hx => by
      have hn := hneg x (uIoc_subset_uIcc hx)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos hn,
        abs_neg]
      exact mul_le_of_le_one_right (by linarith) (abs_cos_le_one x)
    have hi : IntervalIntegrable (fun x => -p' x) volume R M :=
      hc.neg.intervalIntegrable
    have h2 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hM
      (Eventually.of_forall fun x hx => h1 x (by rwa [uIoc_of_le hM])) hi
    rw [Real.norm_eq_abs, intervalIntegral.integral_neg, hFTC] at h2
    linarith
  have hRm : R ∈ uIcc R M := left_mem_uIcc
  have hMm : M ∈ uIcc R M := right_mem_uIcc
  have hpR : p R ≤ 1 / R := by
    simp only [hp]
    refine div_le_div_of_nonneg_right ?_ hR.le
    rw [exp_le_one_iff, neg_nonpos]
    positivity
  have b1 : |p M * -cos M| ≤ p M := by
    rw [abs_mul, abs_neg, abs_of_nonneg (hppos M hMm)]
    exact mul_le_of_le_one_right (hppos M hMm) (abs_cos_le_one M)
  have b2 : |p R * -cos R| ≤ p R := by
    rw [abs_mul, abs_neg, abs_of_nonneg (hppos R hRm)]
    exact mul_le_of_le_one_right (hppos R hRm) (abs_cos_le_one R)
  rw [hsame, hparts]
  have h3 : |p M * -cos M - p R * -cos R - ∫ x in R..M, p' x * -cos x| ≤
      p M + p R + (p R - p M) :=
    (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add b1 b2)) hrest)
  have : 2 / R = 1 / R + 1 / R := by ring
  linarith

/-- **Dirichlet's integral with an error bound.** For `R > 0` the integral of
`(sin x)/x` from `0` to `R` differs from `π/2` by at most `2/R`. -/
theorem dirichlet_error {R : ℝ} (hR : 0 < R) :
    |(∫ x in 0..R, sin x / x) - π / 2| ≤ 2 / R := by
  -- the same bound for every `t > 0`, from the tail
  have h1 : ∀ t : ℝ, 0 < t →
      |(∫ x in 0..R, exp (-(t * x)) * (sin x / x)) -
        (π / 2 - arctan t)| ≤ 2 / R := by
    intro t ht
    have hi : IntegrableOn (fun x => exp (-(t * x)) * (sin x / x))
        (Ioi 0) :=
      damped_integrable ht (measurable_sin.div measurable_id) abs_sin_div_le
    have hl := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
    rw [damped_sinc ht] at hl
    have hl' := (hl.const_sub
      (∫ x in 0..R, exp (-(t * x)) * (sin x / x))).abs
    refine le_of_tendsto hl' ?_
    filter_upwards [eventually_ge_atTop R] with M hM
    have hs := intervalIntegral.integral_add_adjacent_intervals
      (damped_intervalIntegrable t hR.le)
      ((damped_intervalIntegrable t hR.le).symm.trans
        (damped_intervalIntegrable t (hR.le.trans hM)))
    have ht' := damped_tail ht.le hR hM
    rw [id, ← hs, abs_sub_comm]
    simpa using ht'
  -- the limit `t → 0` over the bounded interval
  have h2 : Tendsto (fun t => ∫ x in 0..R, exp (-(t * x)) * (sin x / x))
      (𝓝[>] 0) (𝓝 (∫ x in 0..R, sin x / x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => 1) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards with t
      exact ((by fun_prop : Measurable fun x : ℝ => exp (-(t * x))).mul
        (measurable_sin.div measurable_id)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards with x hx
      rw [uIoc_of_le hR.le] at hx
      have ht' : (0 : ℝ) < t := ht
      have hx0 : 0 < x := hx.1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (exp_pos _)]
      have h4 : exp (-(t * x)) ≤ 1 := by
        rw [exp_le_one_iff, neg_nonpos]
        positivity
      calc exp (-(t * x)) * |sin x / x| ≤ 1 * 1 :=
            mul_le_mul h4 (abs_sin_div_le x hx.1) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · filter_upwards with x _
      have : Tendsto (fun t : ℝ => exp (-(t * x)) * (sin x / x)) (𝓝 0)
          (𝓝 (exp (-(0 * x)) * (sin x / x))) :=
        Continuous.tendsto (by fun_prop) 0
      rw [zero_mul, neg_zero, exp_zero, one_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun t => π / 2 - arctan t) (𝓝[>] 0) (𝓝 (π / 2)) := by
    have : Tendsto (fun t => π / 2 - arctan t) (𝓝 0)
        (𝓝 (π / 2 - arctan 0)) :=
      Continuous.tendsto (by fun_prop) 0
    rw [arctan_zero, sub_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (h2.sub h3).abs ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h1 t ht

/-- **Dirichlet's integral.** The integral of `(sin x)/x` from `0` to `R`
tends to `π/2` as `R → ∞`. -/
theorem dirichlet_integral :
    Tendsto (fun R => ∫ x in 0..R, sin x / x) atTop (𝓝 (π / 2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun R => 2 / R) ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact dirichlet_error hR

/-- The numbers `10^{2n+1}/((2n + 1)(2n + 1)!)`. -/
private noncomputable def siTerm (n : ℕ) : ℝ :=
  10 ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 1)!)

/-- `sin x/x` is a power series, and it is integrated term by term. -/
private theorem sine_integral_series :
    HasSum (fun n : ℕ => (-1) ^ n * siTerm n)
      (∫ x in (0 : ℝ)..10, sin x / x) := by
  have hs : Summable fun n : ℕ => (10 : ℝ) ^ (2 * n) / (2 * n + 1)! := by
    have h := ((summable_pow_div_factorial 10).comp_injective
      (i := fun n : ℕ => 2 * n + 1) fun a b h => by simpa using h).mul_left
      (1 / 10)
    refine h.congr fun n => ?_
    simp only [Function.comp, pow_succ]
    ring
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := (0 : ℝ)) (b := 10) (μ := volume) (f := fun x => sin x / x)
    (F := fun n x => (-1) ^ n / (2 * n + 1)! * x ^ (2 * n))
    (fun n _ => 10 ^ (2 * n) / (2 * n + 1)!)
    (fun n => (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun n => Eventually.of_forall fun x hx => ?_)
    (Eventually.of_forall fun x _ => hs) intervalIntegrable_const
    (Eventually.of_forall fun x hx => ?_)
  · refine h.congr_fun fun n => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, siTerm]
    push_cast
    field_simp
    simp
  · rw [uIoc_of_le (by norm_num)] at hx
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow,
      norm_natCast, norm_of_nonneg hx.1.le, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1.le hx.2 _)
      (by positivity)
  · rw [uIoc_of_le (by norm_num)] at hx
    refine ((hasSum_sin x).div_const x).congr_fun fun n => ?_
    have := hx.1.ne'
    rw [pow_succ]
    field_simp

private theorem siTerm_anti (n : ℕ) :
    siTerm (n + 1 + 18) ≤ siTerm (n + 18) := by
  have hf : (2 * (n + 1 + 18) + 1)! =
      (2 * (n + 18) + 3) * ((2 * (n + 18) + 2) * (2 * (n + 18) + 1)!) := by
    rw [show 2 * (n + 1 + 18) + 1 = 2 * (n + 18) + 2 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ]
  have hp : (10 : ℝ) ^ (2 * (n + 1 + 18) + 1) =
      100 * 10 ^ (2 * (n + 18) + 1) := by ring
  have h1 : (0 : ℝ) ≤ 10 ^ (2 * (n + 18) + 1) * (2 * (n + 18) + 1)! := by
    positivity
  rw [siTerm, siTerm, div_le_div_iff₀ (by positivity) (by positivity), hf, hp]
  push_cast
  generalize (10 : ℝ) ^ (2 * (n + 18) + 1) = P at h1 ⊢
  generalize ((2 * (n + 18) + 1)! : ℝ) = F at h1 ⊢
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 : (0 : ℝ) ≤ (2 * (n + 1 + 18) + 1) * ((2 * (n + 18) + 3) *
      (2 * (n + 18) + 2)) - 100 * (2 * (n + 18) + 1) := by
    ring_nf
    positivity
  have h3 := mul_nonneg h1 h2
  ring_nf at h3 ⊢
  linarith

private theorem siTerm_sum :
    |∑ i ∈ Finset.range 18, (-1) ^ i * siTerm i - 1.6583476| < 1e-7 ∧
      siTerm 18 < 1e-7 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, siTerm]
  norm_num [Nat.factorial]

/-- **Worked example.** The integral of `sin x/x` from `0` to `10` is
`1.65835`, and this exceeds `π/2` by `0.08755`. -/
theorem sine_integral_ten :
    |(∫ x in (0 : ℝ)..10, sin x / x) - 1.65835| < 5e-6 ∧
      |(∫ x in (0 : ℝ)..10, sin x / x) - π / 2 - 0.08755| < 5e-6 := by
  have h := (hasSum_nat_add_iff' 18).2 sine_integral_series
  have ht := h.tendsto_sum_nat
  simp only [pow_add, show (-1 : ℝ) ^ 18 = 1 by norm_num, mul_one] at ht
  have ha : Antitone fun n => siTerm (n + 18) :=
    antitone_nat_of_succ_le siTerm_anti
  have h1 := ha.alternating_series_le_tendsto ht 0
  have h2 := ha.tendsto_le_alternating_series ht 0
  rw [mul_zero, Finset.sum_range_zero] at h1
  rw [mul_zero, zero_add, Finset.sum_range_one, pow_zero, one_mul,
    zero_add] at h2
  have h3 := abs_lt.1 siTerm_sum.1
  have h4 := siTerm_sum.2
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  norm_num at h3 h4 p1 p2
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num <;> linarith

/-- **A jump.** The integral of `sin (tx)/x` over `(0, ∞)` is `π/2` for every
`t > 0`, `0` for `t = 0` and `-π/2` for every `t < 0`: a smooth integrand,
but a function of the parameter that is not continuous. -/
theorem dirichlet_jump (t : ℝ) :
    Tendsto (fun R => ∫ x in 0..R, sin (t * x) / x) atTop
      (𝓝 (if 0 < t then π / 2 else if t = 0 then 0 else -(π / 2))) := by
  have hpos : ∀ s : ℝ, 0 < s →
      Tendsto (fun R => ∫ x in 0..R, sin (s * x) / x) atTop
        (𝓝 (π / 2)) := by
    intro s hs
    have h1 := dirichlet_integral.comp (tendsto_id.const_mul_atTop hs)
    refine h1.congr fun R => ?_
    have h2 := intervalIntegral.smul_integral_comp_mul_left
      (a := 0) (b := R) (fun y => sin y / y) s
    simp only [mul_zero, smul_eq_mul] at h2
    simp only [Function.comp, id]
    rw [← h2, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have hs' := hs.ne'
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 := (hpos (-t) (neg_pos.2 h)).neg
    rw [ite_eq_right h.not_gt, ite_eq_right h.ne]
    refine h1.congr fun R => ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp [neg_div]
  · subst h
    simp
  · rw [ite_eq_left h]
    exact hpos t h

/-- **Without a dominating function.** For `f(t, x) = t³ e^{-t² x}` on
`(0, ∞)` the integral is `F(t) = t` for every `t`, so `F'(0) = 1`. The
derivative of `f` in `t` is `(3t² - 2t⁴x) e^{-t² x}`; at `t = 0` it is `0` for
every `x`, and so is its integral. -/
theorem leibniz_fails :
    (∀ t : ℝ, ∫ x in Ioi 0, t ^ 3 * exp (-(t ^ 2 * x)) = t) ∧
    HasDerivAt (fun t : ℝ => ∫ x in Ioi 0, t ^ 3 * exp (-(t ^ 2 * x))) 1 0 ∧
    (∀ x t : ℝ, HasDerivAt (fun s => s ^ 3 * exp (-(s ^ 2 * x)))
      ((3 * t ^ 2 - 2 * t ^ 4 * x) * exp (-(t ^ 2 * x))) t) ∧
    ∫ x : ℝ in Ioi 0,
      (3 * 0 ^ 2 - 2 * 0 ^ 4 * x) * exp (-(0 ^ 2 * x)) = 0 := by
  have h : ∀ t : ℝ, ∫ x in Ioi 0, t ^ 3 * exp (-(t ^ 2 * x)) = t := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have h2 : -t ^ 2 < 0 := by
        have : 0 < t ^ 2 := by positivity
        linarith
      have := integral_exp_mul_Ioi h2 0
      simp only [neg_mul, mul_zero, exp_zero] at this
      rw [integral_const_mul, this]
      field_simp
  refine ⟨h, ?_, fun x t => ?_, by simp⟩
  · simp only [h]
    exact hasDerivAt_id' 0
  · have h1 : HasDerivAt (fun s : ℝ => exp (-(s ^ 2 * x)))
        (exp (-(t ^ 2 * x)) * -(2 * t * x)) t := by
      have := (((hasDerivAt_pow 2 t).mul_const x).neg).exp
      simpa using this
    have h2 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    refine (h2.mul h1).congr_deriv ?_
    ring

/-- **The bound that is missing** in `leibniz_fails`. If `g` dominates the
derivative for all `|t| < δ`, then `g x ≥ 1/(e x)` for `x > 1/δ²`: take
`t = 1/√x`. So no such `g` is integrable on `(0, ∞)`. -/
theorem leibniz_no_bound {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ∀ x ∈ Ioi (0 : ℝ), ∀ t, |t| < δ →
      |(3 * t ^ 2 - 2 * t ^ 4 * x) * exp (-(t ^ 2 * x))| ≤ g x) :
    (∀ x, 1 / δ ^ 2 < x → 1 / (exp 1 * x) ≤ g x) ∧
      ¬ IntegrableOn g (Ioi 0) := by
  have key : ∀ x, 1 / δ ^ 2 < x → 1 / (exp 1 * x) ≤ g x := by
    intro x hx
    have hx0 : 0 < x := lt_trans (by positivity) hx
    have hs : 0 < √x := sqrt_pos.2 hx0
    have ht : |1 / √x| < δ := by
      rw [abs_of_pos (by positivity), div_lt_iff₀ hs]
      rw [div_lt_iff₀ (by positivity)] at hx
      refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
      rw [mul_pow, sq_sqrt hx0.le]
      linarith
    refine le_trans (le_of_eq ?_) (hg x hx0 _ ht)
    have h1 : (1 / √x) ^ 2 = 1 / x := by
      rw [div_pow, one_pow, sq_sqrt hx0.le]
    have h2 : (1 / √x) ^ 4 = 1 / x ^ 2 := by
      rw [show 4 = 2 * 2 by norm_num, pow_mul, h1, div_pow, one_pow]
    have h3 : (3 * (1 / √x) ^ 2 - 2 * (1 / √x) ^ 4 * x) *
        exp (-((1 / √x) ^ 2 * x)) = 1 / (exp 1 * x) := by
      rw [h1, h2, one_div_mul_cancel hx0.ne', exp_neg]
      field_simp
      ring
    rw [h3, abs_of_pos (by positivity)]
  refine ⟨key, fun hi => ?_⟩
  have h0 : (0 : ℝ) < 1 / δ ^ 2 := by positivity
  have h1 : IntegrableOn (fun x : ℝ => exp 1 * g x) (Ioi (1 / δ ^ 2)) :=
    (hi.mono_set (Ioi_subset_Ioi h0.le)).const_mul _
  refine not_integrableOn_Ioi_inv (a := 1 / δ ^ 2) ?_
  refine Integrable.mono' h1
    (measurable_inv.aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ?_)
  intro x hx
  have hx' : 1 / δ ^ 2 < x := hx
  have hx0 : 0 < x := h0.trans hx'
  have h2 := key x hx'
  rw [norm_eq_abs, abs_of_pos (inv_pos.2 hx0)]
  calc x⁻¹ = exp 1 * (1 / (exp 1 * x)) := by
        field_simp
    _ ≤ exp 1 * g x := by gcongr

/-! ## The Gaussian integral -/

private theorem gauss_second_continuous (s : ℝ) : Continuous
    fun x : ℝ => exp (-(s ^ 2 * (1 + x ^ 2))) / (1 + x ^ 2) := by
  have h1 : Continuous fun x : ℝ => exp (-(s ^ 2 * (1 + x ^ 2))) := by
    fun_prop
  have h2 : Continuous fun x : ℝ => 1 + x ^ 2 := by fun_prop
  exact h1.div h2 fun x => by positivity

/-- The derivative of the second integral of `gauss_sum`. -/
private theorem gauss_second_deriv (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => ∫ x in 0..1, exp (-(s ^ 2 * (1 + x ^ 2))) / (1 + x ^ 2))
      (∫ x in 0..1, -(2 * t) * exp (-(t ^ 2 * (1 + x ^ 2)))) t := by
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have hcont := gauss_second_continuous
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s x => -(2 * s) * exp (-(s ^ 2 * (1 + x ^ 2))))
    (bound := fun _ => 2 * (|t| + 1)) (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun s => (hcont s).aestronglyMeasurable)
    ((hcont t).intervalIntegrable 0 1)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    intervalIntegrable_const ?_).2
  · filter_upwards with x _ s hs
    have hs' : |s| ≤ |t| + 1 := by
      have h1 : |s - t| < 1 := by simpa [Real.dist_eq] using hs
      have h2 := abs_sub_abs_le_abs_sub s t
      linarith
    have h3 : exp (-(s ^ 2 * (1 + x ^ 2))) ≤ 1 := by
      rw [exp_le_one_iff, neg_nonpos]
      positivity
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_two, abs_of_pos (exp_pos _)]
    calc 2 * |s| * exp (-(s ^ 2 * (1 + x ^ 2))) ≤ 2 * |s| * 1 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 2 * (|t| + 1) := by linarith
  · filter_upwards with x _ s _
    have h1 : HasDerivAt (fun s : ℝ => exp (-(s ^ 2 * (1 + x ^ 2))))
        (exp (-(s ^ 2 * (1 + x ^ 2))) * -(2 * s * (1 + x ^ 2))) s := by
      have := ((hasDerivAt_pow 2 s).mul_const (1 + x ^ 2)).fun_neg.exp
      simpa using this
    refine (h1.div_const (1 + x ^ 2)).congr_deriv ?_
    have := (hpos x).ne'
    field_simp

/-- **One constant sum.** For every real `t`, the square of the integral of
`e^{-x²}` over `[0, t]` and the integral of `e^{-t²(1 + x²)}/(1 + x²)` over
`[0, 1]` add up to `π/4`: the derivative in `t` is zero, and at `t = 0` the
sum is `arctan 1`. -/
theorem gauss_sum (t : ℝ) :
    (∫ x in 0..t, exp (-x ^ 2)) ^ 2 +
      ∫ x in 0..1, exp (-(t ^ 2 * (1 + x ^ 2))) / (1 + x ^ 2) = π / 4 := by
  set G : ℝ → ℝ := fun t => (∫ x in 0..t, exp (-x ^ 2)) ^ 2 +
    ∫ x in 0..1, exp (-(t ^ 2 * (1 + x ^ 2))) / (1 + x ^ 2) with hG
  have hd : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have hc : Continuous fun x : ℝ => exp (-x ^ 2) := by fun_prop
    have h1 := (hc.integral_hasStrictDerivAt 0 s).hasDerivAt.pow 2
    -- the substitution `u = s x`
    have h2 : ∫ x in (0 : ℝ)..1, -(2 * s) * exp (-(s ^ 2 * (1 + x ^ 2))) =
        -(2 * exp (-s ^ 2) * ∫ x in 0..s, exp (-x ^ 2)) := by
      have h3 := intervalIntegral.smul_integral_comp_mul_left (a := 0)
        (b := 1) (fun u : ℝ => exp (-u ^ 2)) s
      simp only [mul_zero, mul_one, smul_eq_mul] at h3
      rw [← h3, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have : exp (-(s ^ 2 * (1 + x ^ 2))) =
          exp (-s ^ 2) * exp (-(s * x) ^ 2) := by
        rw [← exp_add]
        congr 1
        ring
      simp only [this]
      ring
    have h4 := gauss_second_deriv s
    rw [h2] at h4
    refine (h1.add h4).congr_deriv ?_
    simp
    ring
  have h0 : G t = G 0 := is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  have h1 : G 0 = π / 4 := by
    simp only [hG]
    have : ∀ x : ℝ, exp (-((0 : ℝ) ^ 2 * (1 + x ^ 2))) / (1 + x ^ 2) =
        (1 + x ^ 2)⁻¹ := fun x => by simp
    simp only [this, integral_inv_one_add_sq]
    simp
  rw [← h1, ← h0]

/-- The second integral of `gauss_sum` lies between `0` and `e^{-t²}`. -/
theorem gauss_second_bound (t : ℝ) :
    0 ≤ ∫ x in 0..1, exp (-(t ^ 2 * (1 + x ^ 2))) / (1 + x ^ 2) ∧
      ∫ x in 0..1, exp (-(t ^ 2 * (1 + x ^ 2))) / (1 + x ^ 2) ≤
        exp (-t ^ 2) := by
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x => by positivity
  have hcont := gauss_second_continuous t
  constructor
  · exact intervalIntegral.integral_nonneg zero_le_one
      fun x _ => div_nonneg (exp_pos _).le (hpos x).le
  · have h := intervalIntegral.integral_mono_on (μ := volume)
      (zero_le_one (α := ℝ)) (hcont.intervalIntegrable 0 1)
      (intervalIntegrable_const (c := exp (-t ^ 2))) fun x _ => by
        have h1 : exp (-(t ^ 2 * (1 + x ^ 2))) ≤ exp (-t ^ 2) := by
          rw [exp_le_exp]
          nlinarith [sq_nonneg (t * x)]
        rw [div_le_iff₀ (hpos x)]
        have h2 : exp (-t ^ 2) * 1 ≤ exp (-t ^ 2) * (1 + x ^ 2) :=
          mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x])
            (exp_pos _).le
        linarith
    simpa using h

/-- **The Gaussian integral over a half-line**, from `gauss_sum`: the
integral of `e^{-x²}` over `[0, t]` tends to `√π/2` as `t → ∞`. -/
theorem gauss_half_line :
    Tendsto (fun t => ∫ x in 0..t, exp (-x ^ 2)) atTop (𝓝 (√π / 2)) := by
  have h1 : Tendsto
      (fun t : ℝ => ∫ x in 0..1, exp (-(t ^ 2 * (1 + x ^ 2))) / (1 + x ^ 2))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun t => (gauss_second_bound t).1)
      (fun t => (gauss_second_bound t).2) ?_
    exact tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_pow_atTop (two_ne_zero))
  have h2 : Tendsto (fun t => (∫ x in 0..t, exp (-x ^ 2)) ^ 2) atTop
      (𝓝 (π / 4)) := by
    have := h1.const_sub (π / 4)
    rw [sub_zero] at this
    exact this.congr fun t => by linarith [gauss_sum t]
  have h3 := h2.sqrt
  have h4 : √(π / 4) = √π / 2 := by
    rw [sqrt_div' π (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  rw [h4] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact sqrt_sq (intervalIntegral.integral_nonneg ht
    fun x _ => (exp_pos _).le)

/-- **The Gaussian integral**: the integral of `e^{-x²}` over the line is
`√π`. Proved from `gauss_half_line`, with one variable only. -/
theorem gauss_line : ∫ x : ℝ, exp (-x ^ 2) = √π := by
  have hi : Integrable fun x : ℝ => exp (-x ^ 2) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have h1 := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn
    tendsto_id
  have h2 := tendsto_nhds_unique h1 gauss_half_line
  have h3 := integral_comp_abs (f := fun x : ℝ => exp (-x ^ 2))
  simp only [sq_abs] at h3
  rw [h3, h2]
  ring

/-- **The scale.** For `a > 0` the integral of `e^{-ax²}` is `√(π/a)`. -/
theorem gauss_scaled {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, exp (-(a * x ^ 2)) = √(π / a) := by
  have h1 := Measure.integral_comp_mul_left (fun x : ℝ => exp (-x ^ 2)) (√a)
  rw [gauss_line] at h1
  have h2 : ∀ x : ℝ, exp (-(√a * x) ^ 2) = exp (-(a * x ^ 2)) := fun x => by
    rw [mul_pow, sq_sqrt ha.le]
  simp only [h2] at h1
  rw [h1, abs_of_pos (by positivity), smul_eq_mul, sqrt_div pi_pos.le]
  ring

/-- **Completing the square.** For `a > 0` and all `b`, `c` the integral of
`e^{-ax² + bx + c}` is `√(π/a) e^{b²/(4a) + c}`. -/
theorem gauss_square {a : ℝ} (ha : 0 < a) (b c : ℝ) :
    (∀ x : ℝ, -(a * x ^ 2) + b * x + c =
      -(a * (x - b / (2 * a)) ^ 2) + (b ^ 2 / (4 * a) + c)) ∧
    ∫ x : ℝ, exp (-(a * x ^ 2) + b * x + c) =
      √(π / a) * exp (b ^ 2 / (4 * a) + c) := by
  have h : ∀ x : ℝ, -(a * x ^ 2) + b * x + c =
      -(a * (x - b / (2 * a)) ^ 2) + (b ^ 2 / (4 * a) + c) := fun x => by
    field_simp
    ring
  refine ⟨h, ?_⟩
  simp only [h, exp_add]
  rw [integral_mul_const, integral_sub_right_eq_self
    (fun x : ℝ => exp (-(a * x ^ 2))) (b / (2 * a)), gauss_scaled ha]

/-! ### Moments -/

/-- `xⁿ e^{-ax²}` is integrable over the line for `a > 0`. -/
theorem gauss_power_integrable {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable fun x : ℝ => x ^ n * exp (-(a * x ^ 2)) := by
  have := integrable_rpow_mul_exp_neg_mul_sq ha
    (s := n) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  simpa only [rpow_natCast, neg_mul] using this

/-- **The moments by a parameter.** For `a > 0` the derivative in `a` goes
under the integral of `x^{2n} e^{-ax²}` and brings down the factor `-x²`. -/
theorem gauss_moment_step {a : ℝ} (ha : 0 < a) (n : ℕ) :
    HasDerivAt (fun s : ℝ => ∫ x : ℝ, x ^ (2 * n) * exp (-(s * x ^ 2)))
      (-∫ x : ℝ, x ^ (2 * (n + 1)) * exp (-(a * x ^ 2))) a := by
  have key := derivative_under_integral (I := univ) (t₀ := a)
    (f := fun s x => x ^ (2 * n) * exp (-(s * x ^ 2)))
    (f' := fun s x => -(x ^ (2 * (n + 1)) * exp (-(s * x ^ 2))))
    (g := fun x => x ^ (2 * (n + 1)) * exp (-(a / 2 * x ^ 2)))
    MeasurableSet.univ (half_pos ha) (fun s hs => ?_) (fun x _ s _ => ?_)
    (fun x _ s hs => ?_)
    (gauss_power_integrable (half_pos ha) _).integrableOn
  · simpa only [setIntegral_univ, integral_neg] using key
  · have : 0 < s := by linarith [(abs_lt.1 hs).1]
    exact (gauss_power_integrable this _).integrableOn
  · have h1 : HasDerivAt (fun s : ℝ => exp (-(s * x ^ 2)))
        (exp (-(s * x ^ 2)) * -(1 * x ^ 2)) s :=
      ((hasDerivAt_id' s).mul_const (x ^ 2)).fun_neg.exp
    refine (h1.const_mul (x ^ (2 * n))).congr_deriv ?_
    ring
  · have h1 : 0 ≤ x ^ (2 * (n + 1)) := by
      rw [pow_mul]
      positivity
    rw [abs_neg, abs_mul, abs_of_nonneg h1, abs_of_pos (exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ h1
    rw [exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_lt.1 hs).1])
      (sq_nonneg x)

private theorem inv_pow_deriv (n : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun s : ℝ => ((2 * s) ^ n)⁻¹)
      (-(n / a) * ((2 * a) ^ n)⁻¹) a := by
  have h0 : (2 * a) ^ n ≠ 0 := by positivity
  have h1 := (((hasDerivAt_id' a).const_mul 2).fun_pow n).fun_inv h0
  refine h1.congr_deriv ?_
  cases n with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    field_simp
    ring

private theorem sqrt_div_deriv {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun s : ℝ => √(π / s)) (-(1 / (2 * a)) * √(π / a)) a := by
  have hpos : 0 < π / a := by positivity
  have h1 : HasDerivAt (fun s : ℝ => π / s) (-(π / a) / a) a := by
    refine ((hasDerivAt_inv ha.ne').const_mul π).congr_deriv ?_
    field_simp
  refine (h1.sqrt hpos.ne').congr_deriv ?_
  have hr : 0 < √(π / a) := sqrt_pos.2 hpos
  rw [div_eq_iff (by positivity)]
  have h2 : √(π / a) * √(π / a) = π / a := mul_self_sqrt hpos.le
  calc -(π / a) / a = -(√(π / a) * √(π / a)) / a := by rw [h2]
    _ = _ := by
      field_simp

/-- The right side of `gauss_moment_even`, differentiated in `a`. -/
private theorem moment_value_deriv (n : ℕ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt
      (fun s : ℝ => ((2 * n - 1)‼ / (2 * s) ^ n * √(π / s) : ℝ))
      (-((2 * n + 1 : ℕ)‼ / (2 * a) ^ (n + 1) * √(π / a))) a := by
  have h1 := (((inv_pow_deriv n ha).const_mul ((2 * n - 1)‼ : ℝ)).mul
    (sqrt_div_deriv ha))
  have h2 : ((2 * n + 1 : ℕ)‼ : ℝ) = (2 * n + 1) * ((2 * n - 1)‼ : ℝ) := by
    cases n with
    | zero => simp
    | succ k =>
      have e : 2 * (k + 1) + 1 = 2 * k + 1 + 2 := by ring
      have e' : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [e, e', Nat.doubleFactorial_add_two]
      push_cast
      ring
  refine h1.congr_deriv ?_
  rw [h2, pow_succ]
  field_simp
  ring

/-- **Even moments.** For `a > 0`, the integral of `x^{2n} e^{-ax²}` over the
line is `(2n - 1)‼ / (2a)ⁿ · √(π/a)`, where
`(2n - 1)‼ = 1 · 3 · 5 ⋯ (2n - 1)`. -/
theorem gauss_moment_even (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ (2 * n) * exp (-(a * x ^ 2)) =
      (2 * n - 1)‼ / (2 * a) ^ n * √(π / a) := by
  induction n generalizing a with
  | zero => simpa using gauss_scaled ha
  | succ n ih =>
    have h1 := gauss_moment_step ha n
    have h2 := moment_value_deriv n ha
    have h3 : (fun s : ℝ => ∫ x : ℝ, x ^ (2 * n) * exp (-(s * x ^ 2)))
        =ᶠ[𝓝 a] fun s => ((2 * n - 1)‼ / (2 * s) ^ n * √(π / s) : ℝ) := by
      filter_upwards [lt_mem_nhds ha] with s hs
      exact ih hs
    have h4 := h1.unique (h2.congr_of_eventuallyEq h3)
    have h5 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
    rw [h5]
    linarith

/-- **Odd moments.** For `a > 0` the integral of `x^{2n+1} e^{-ax²}` over the
line converges, and it is `0`. -/
theorem gauss_moment_odd {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ (2 * n + 1) * exp (-(a * x ^ 2))) ∧
      ∫ x : ℝ, x ^ (2 * n + 1) * exp (-(a * x ^ 2)) = 0 := by
  refine ⟨gauss_power_integrable ha _, ?_⟩
  have h := integral_neg_eq_self
    (fun x : ℝ => x ^ (2 * n + 1) * exp (-(a * x ^ 2))) volume
  have h1 : ∀ x : ℝ, (-x) ^ (2 * n + 1) * exp (-(a * (-x) ^ 2)) =
      -(x ^ (2 * n + 1) * exp (-(a * x ^ 2))) := fun x => by
    rw [Odd.neg_pow ⟨n, rfl⟩, neg_sq]
    ring
  simp only [h1, integral_neg] at h
  linarith

/-- **The second moment** of `gauss_moment_even`: for `a > 0` the integral of
`x² e^{-ax²}` is `√(π/a)/(2a)`, and the one of `x⁴ e^{-ax²}` is
`3 √(π/a)/(4a²)`. -/
theorem gauss_second_fourth {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * exp (-(a * x ^ 2)) = √(π / a) / (2 * a) ∧
      ∫ x : ℝ, x ^ 4 * exp (-(a * x ^ 2)) = 3 * √(π / a) / (4 * a ^ 2) := by
  constructor
  · have := gauss_moment_even 1 ha
    norm_num at this
    rw [this]
    ring
  · have := gauss_moment_even 2 ha
    norm_num [Nat.doubleFactorial] at this
    rw [this]
    ring

/-- **The normal density** `e^{-(x - m)²/(2σ²)}/(σ√(2π))`, `σ > 0`: its
integral is `1`, the mean of `(x - m)²` is `σ²`, the one of `(x - m)⁴` is
`3σ⁴`, and the odd powers have the mean `0`. -/
theorem normal_density (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, exp (-((x - m) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * π)) = 1 ∧
    ∫ x : ℝ, (x - m) *
      (exp (-((x - m) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * π))) = 0 ∧
    ∫ x : ℝ, (x - m) ^ 2 *
      (exp (-((x - m) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * π))) = σ ^ 2 ∧
    ∫ x : ℝ, (x - m) ^ 4 *
      (exp (-((x - m) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * π))) =
        3 * σ ^ 4 := by
  set a : ℝ := 1 / (2 * σ ^ 2) with ha
  have ha0 : 0 < a := by positivity
  have h1 : √(π / a) = σ * √(2 * π) := by
    rw [ha, div_div_eq_mul_div, div_one,
      show π * (2 * σ ^ 2) = σ ^ 2 * (2 * π) by ring,
      sqrt_mul (by positivity), sqrt_sq hσ.le]
  have h2 : 0 < σ * √(2 * π) := by positivity
  have key : ∀ k : ℕ, ∫ x : ℝ, (x - m) ^ k *
      (exp (-((x - m) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * π))) =
      (∫ x : ℝ, x ^ k * exp (-(a * x ^ 2))) / (σ * √(2 * π)) := by
    intro k
    rw [← integral_sub_right_eq_self
      (fun x : ℝ => x ^ k * exp (-(a * x ^ 2))) m, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have e : (x - m) ^ 2 / (2 * σ ^ 2) = a * (x - m) ^ 2 := by
      rw [ha]
      ring
    simp only [e]
    ring
  have e2 : 1 / (2 * a) = σ ^ 2 := by
    rw [ha]
    field_simp
  have e4 : 3 / (4 * a ^ 2) = 3 * σ ^ 4 := by
    rw [ha]
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key 0
    simp only [pow_zero, one_mul] at this
    rw [this, gauss_scaled ha0, h1, div_self h2.ne']
  · have := key 1
    simp only [pow_one] at this
    have h0 := (gauss_moment_odd ha0 0).2
    simp only [mul_zero, zero_add, pow_one] at h0
    rw [this, h0, zero_div]
  · rw [key 2, (gauss_second_fourth ha0).1, h1, ← e2]
    field_simp
  · rw [key 4, (gauss_second_fourth ha0).2, h1, ← e4]
    field_simp

/-- **A sum instead of an integral.** The sum of `e^{-n²}` over all integers
is `√π` times the sum of `e^{-π² n²}`. -/
theorem gauss_lattice :
    ∑' n : ℤ, exp (-(n : ℝ) ^ 2) =
      √π * ∑' n : ℤ, exp (-(π ^ 2 * (n : ℝ) ^ 2)) := by
  have h := Real.tsum_exp_neg_mul_int_sq (a := 1 / π) (by positivity)
  have h1 : ∀ n : ℤ, -π * (1 / π) * (n : ℝ) ^ 2 = -(n : ℝ) ^ 2 := fun n => by
    field_simp
  have h2 : ∀ n : ℤ, -π / (1 / π) * (n : ℝ) ^ 2 = -(π ^ 2 * (n : ℝ) ^ 2) :=
    fun n => by
      field_simp
  simp only [h1, h2] at h
  rw [h, ← sqrt_eq_rpow, sqrt_div zero_le_one, sqrt_one, one_div_one_div]

/-- **A bell against a wave**, the equation for `W(b)`, the integral of
`e^{-ax²} cos bx` over the line, `a > 0`. The derivative in `b` goes under
the integral, and one integration by parts gives `W'(b) = -b/(2a) W(b)`. -/
theorem gauss_wave_deriv {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x : ℝ, exp (-(a * x ^ 2)) * cos (s * x))
      (-∫ x : ℝ, x * exp (-(a * x ^ 2)) * sin (b * x)) b ∧
    ∫ x : ℝ, x * exp (-(a * x ^ 2)) * sin (b * x) =
      b / (2 * a) * ∫ x : ℝ, exp (-(a * x ^ 2)) * cos (b * x) := by
  have i0 : Integrable fun x : ℝ => exp (-(a * x ^ 2)) := by
    simpa using gauss_power_integrable ha 0
  have i1 : Integrable fun x : ℝ => x * exp (-(a * x ^ 2)) := by
    simpa using gauss_power_integrable ha 1
  have ic : ∀ s : ℝ, Integrable fun x : ℝ =>
      exp (-(a * x ^ 2)) * cos (s * x) := fun s =>
    i0.mul_bdd (c := 1) (by fun_prop)
      (Eventually.of_forall fun x => by simpa using abs_cos_le_one (s * x))
  have is : ∀ s : ℝ, Integrable fun x : ℝ =>
      x * exp (-(a * x ^ 2)) * sin (s * x) := fun s =>
    i1.mul_bdd (c := 1) (by fun_prop)
      (Eventually.of_forall fun x => by simpa using abs_sin_le_one (s * x))
  constructor
  · have h := derivative_under_integral (I := univ) (t₀ := b) (δ := 1)
      (f := fun s x => exp (-(a * x ^ 2)) * cos (s * x))
      (f' := fun s x => -(x * exp (-(a * x ^ 2)) * sin (s * x)))
      (g := fun x => |x * exp (-(a * x ^ 2))|) MeasurableSet.univ one_pos
      (fun t _ => (ic t).integrableOn)
      (fun x _ t _ => by
        have := ((hasDerivAt_mul_const (x := t) x).cos).const_mul
          (exp (-(a * x ^ 2)))
        convert this using 1
        ring)
      (fun x _ t _ => by
        rw [abs_neg, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
      i1.abs.integrableOn
    simpa only [Measure.restrict_univ, integral_neg] using h
  · have hu : ∀ x : ℝ,
        HasDerivAt (fun x => sin (b * x)) (b * cos (b * x)) x := fun x => by
        have := ((hasDerivAt_const_mul (x := x) b).sin)
        convert this using 1
        ring
    have hv : ∀ x : ℝ, HasDerivAt (fun x => -(exp (-(a * x ^ 2)) / (2 * a)))
        (x * exp (-(a * x ^ 2))) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => -(a * x ^ 2))
          (-(a * (2 * x))) x := by
        simpa using ((hasDerivAt_pow 2 x).const_mul a).fun_neg
      have h2 := (h1.exp.div_const (2 * a)).fun_neg
      refine h2.congr_deriv ?_
      field_simp
    have i2 : Integrable fun x : ℝ => exp (-(a * x ^ 2)) * sin (b * x) :=
      i0.mul_bdd (c := 1) (by fun_prop)
        (Eventually.of_forall fun x => by simpa using abs_sin_le_one (b * x))
    have h := integral_mul_deriv_eq_deriv_mul_of_integrable
      (u := fun x : ℝ => sin (b * x)) (u' := fun x => b * cos (b * x))
      (v := fun x => -(exp (-(a * x ^ 2)) / (2 * a)))
      (v' := fun x => x * exp (-(a * x ^ 2)))
      (fun x _ => hu x) (fun x _ => hv x)
      ((is b).congr (Eventually.of_forall fun x => by
        simp only [Pi.mul_apply]
        ring))
      (((ic b).const_mul (-(b / (2 * a)))).congr
        (Eventually.of_forall fun x => by
          simp only [Pi.mul_apply]
          ring))
      ((i2.const_mul (-(1 / (2 * a)))).congr
        (Eventually.of_forall fun x => by
          simp only [Pi.mul_apply]
          ring))
    have e1 : (fun x : ℝ => x * exp (-(a * x ^ 2)) * sin (b * x)) =
        fun x => sin (b * x) * (x * exp (-(a * x ^ 2))) := by
      ext x; ring
    have e2 : (fun x : ℝ => b * cos (b * x) *
        -(exp (-(a * x ^ 2)) / (2 * a))) =
        fun x => -(b / (2 * a)) * (exp (-(a * x ^ 2)) * cos (b * x)) := by
      ext x; ring
    rw [e1, h, e2, integral_const_mul]
    ring

/-- **A bell against a wave.** For `a > 0` and every `b` the integral of
`e^{-ax²} cos bx` over the line is `√(π/a) e^{-b²/(4a)}`. -/
theorem gauss_wave {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∫ x : ℝ, exp (-(a * x ^ 2)) * cos (b * x) =
      √(π / a) * exp (-(b ^ 2 / (4 * a))) := by
  set W : ℝ → ℝ := fun s => ∫ x : ℝ, exp (-(a * x ^ 2)) * cos (s * x)
    with hW
  have hd : ∀ s, HasDerivAt W (-(s / (2 * a) * W s)) s := fun s => by
    have h := gauss_wave_deriv ha s
    rw [h.2] at h
    exact h.1
  have he : ∀ s, HasDerivAt (fun s => W s * exp (s ^ 2 / (4 * a))) 0 s := by
    intro s
    have h := (hd s).mul (((hasDerivAt_pow 2 s).div_const (4 * a)).exp)
    convert h using 1
    field_simp
    ring
  have hc := is_const_of_deriv_eq_zero
    (fun s => (he s).differentiableAt) (fun s => (he s).deriv) b 0
  have h0 : W 0 = √(π / a) := by
    simp only [hW, zero_mul, cos_zero, mul_one]
    exact gauss_scaled ha
  simp only [h0] at hc
  have : W b = √(π / a) * exp (-(b ^ 2 / (4 * a))) := by
    rw [exp_neg, ← div_eq_mul_inv, eq_div_iff (exp_pos _).ne', hc]
    simp
  exact this

private theorem bell_bound {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {n : ℕ}
    (hn : 0 < n) :
    |(∫ u in (0 : ℝ)..1, exp (-(c * u ^ 2))) -
      ∑ k ∈ Finset.range n, (-c) ^ k / (k ! * (2 * k + 1))| ≤
      c ^ n * ((n + 1) / (n ! * n)) / (2 * n + 1) := by
  have hS : ∑ k ∈ Finset.range n, (-c) ^ k / (k ! * (2 * k + 1)) =
      ∫ u in (0 : ℝ)..1, ∑ k ∈ Finset.range n,
        (-(c * u ^ 2)) ^ k / (k ! : ℝ) := by
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have : (fun u : ℝ => (-(c * u ^ 2)) ^ k / (k ! : ℝ)) =
          fun u => (-c) ^ k / (k ! : ℝ) * u ^ (2 * k) := by
        ext u
        rw [neg_mul_eq_neg_mul, mul_pow, ← pow_mul]
        ring
      rw [this, intervalIntegral.integral_const_mul, integral_pow]
      push_cast
      field_simp
      simp
    · intro k _
      exact (by fun_prop : Continuous fun u : ℝ =>
        (-(c * u ^ 2)) ^ k / (k ! : ℝ)).intervalIntegrable _ _
  have hE : c ^ n * ((n + 1) / (n ! * n)) / (2 * n + 1) =
      ∫ u in (0 : ℝ)..1, c ^ n * ((n + 1) / (n ! * n)) * u ^ (2 * n) := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    simp
    ring
  have i1 : IntervalIntegrable (fun u : ℝ => exp (-(c * u ^ 2)))
      volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ =>
      exp (-(c * u ^ 2))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun u : ℝ => ∑ k ∈ Finset.range n,
      (-(c * u ^ 2)) ^ k / (k ! : ℝ)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ => ∑ k ∈ Finset.range n,
      (-(c * u ^ 2)) ^ k / (k ! : ℝ)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun u : ℝ =>
      c ^ n * ((n + 1) / (n ! * n)) * u ^ (2 * n)) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ =>
      c ^ n * ((n + 1) / (n ! * n)) * u ^ (2 * n)).intervalIntegrable _ _
  rw [hS, hE, ← intervalIntegral.integral_sub i1 i2, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ i3
  refine Eventually.of_forall fun u hu => ?_
  have hu1 : u ^ 2 ≤ 1 := pow_le_one₀ hu.1.le hu.2
  have hx : |-(c * u ^ 2)| ≤ 1 := by
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_left (sq_nonneg _) h1).trans hu1
  have h := Real.exp_bound hx hn
  rw [Real.norm_eq_abs]
  refine h.trans_eq ?_
  rw [abs_neg, abs_of_nonneg (by positivity), mul_pow, ← pow_mul]
  push_cast
  ring

/-- **Worked example** of `gauss_sum` at `t = 1`: the summands are
`0.746824² = 0.557746` and `0.227652`. -/
theorem gauss_sum_one :
    |(∫ x in 0..1, exp (-x ^ 2)) - 0.746824| < 5e-7 ∧
    |(∫ x in 0..1, exp (-x ^ 2)) ^ 2 - 0.557746| < 1e-6 ∧
    |(∫ x in 0..1, exp (-(1 ^ 2 * (1 + x ^ 2))) / (1 + x ^ 2)) - 0.227652|
      < 1e-6 := by
  have h := bell_bound (c := 1) zero_le_one le_rfl (n := 10) (by norm_num)
  simp only [one_mul] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hs := gauss_sum 1
  set A := ∫ x in (0 : ℝ)..1, exp (-x ^ 2)
  rw [abs_le] at h
  have l : 0.746824 < A := by linarith [h.1]
  have u : A < 0.7468243 := by linarith [h.2]
  have l2 : 0.746824 ^ 2 < A ^ 2 :=
    pow_lt_pow_left₀ l (by norm_num) two_ne_zero
  have u2 : A ^ 2 < 0.7468243 ^ 2 :=
    pow_lt_pow_left₀ u (by linarith) two_ne_zero
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  norm_num at l2 u2 p1 p2
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

private theorem sigma_half :
    0.855618 < ∫ x in (0 : ℝ)..1, exp (-(1 / 2 * x ^ 2)) ∧
      ∫ x in (0 : ℝ)..1, exp (-(1 / 2 * x ^ 2)) < 0.855675 := by
  have h := bell_bound (c := 1 / 2) (by norm_num) (by norm_num) (n := 5)
    (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_le] at h
  constructor
  · norm_num
    linarith [h.1]
  · norm_num
    linarith [h.2]

private theorem sigma_even :
    ∫ x in (-1 : ℝ)..1, exp (-(1 / 2 * x ^ 2)) =
      2 * ∫ x in (0 : ℝ)..1, exp (-(1 / 2 * x ^ 2)) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable
      (fun x : ℝ => exp (-(1 / 2 * x ^ 2))) volume a b := fun a b =>
    (by fun_prop : Continuous fun x : ℝ =>
      exp (-(1 / 2 * x ^ 2))).intervalIntegrable _ _
  have hn := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
    (fun x : ℝ => exp (-(1 / 2 * x ^ 2)))
  simp only [neg_sq, neg_zero] at hn
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) 0)
    (hi 0 1), ← hn]
  ring

private theorem sigma_shift (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x in (m - σ)..(m + σ),
      exp (-((x - m) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * π)) =
        (∫ x in (-1 : ℝ)..1, exp (-(1 / 2 * x ^ 2))) / √(2 * π) := by
  have h1 := intervalIntegral.integral_comp_div_sub (a := m - σ)
    (b := m + σ) (fun u : ℝ => exp (-(1 / 2 * u ^ 2))) hσ.ne' (m / σ)
  have e1 : (m - σ) / σ - m / σ = -1 := by field_simp; ring
  have e2 : (m + σ) / σ - m / σ = 1 := by field_simp; ring
  rw [e1, e2, smul_eq_mul] at h1
  have r0 : √(2 * π) ≠ 0 := by positivity
  have e3 : ∀ x : ℝ,
      exp (-((x - m) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * π)) =
        (σ * √(2 * π))⁻¹ * exp (-(1 / 2 * (x / σ - m / σ) ^ 2)) := by
    intro x
    have : (x - m) ^ 2 / (2 * σ ^ 2) = 1 / 2 * (x / σ - m / σ) ^ 2 := by
      field_simp
    rw [this, div_eq_inv_mul]
  simp only [e3]
  rw [intervalIntegral.integral_const_mul, h1, mul_inv, div_eq_inv_mul]
  field_simp

/-- **Between finite limits there is only a number.** Of the normal density
with the mean `m` and the deviation `σ`, the part `0.6827` lies between
`m - σ` and `m + σ`. -/
theorem within_sigma (m : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    |(∫ x in (m - σ)..(m + σ),
      exp (-((x - m) ^ 2 / (2 * σ ^ 2))) / (σ * √(2 * π))) - 0.6827|
        < 5e-5 := by
  have hA := sigma_half
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have r1 : (2.506627 : ℝ) < √(2 * π) := by
    rw [lt_sqrt (by norm_num)]
    norm_num at p1 ⊢
    linarith
  have r2 : √(2 * π) < 2.506629 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num at p2 ⊢
    linarith
  have r0 : 0 < √(2 * π) := by linarith
  rw [sigma_shift m hσ, sigma_even, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ r0]
    norm_num at hA r1 r2 ⊢
    linarith [hA.1, hA.2]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ r0]
    norm_num at hA r1 r2 ⊢
    linarith [hA.1, hA.2]

/-- The sum of `q^{n²}`, `n ≥ 1`, between its first three terms and the same
with a geometric tail. -/
private theorem theta_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) ∧
      q + q ^ 4 + q ^ 9 ≤ ∑' n : ℕ, q ^ ((n + 1) ^ 2) ∧
      ∑' n : ℕ, q ^ ((n + 1) ^ 2) ≤
        q + q ^ 4 + q ^ 9 + q ^ 16 * (1 - q)⁻¹ := by
  have hg := summable_geometric_of_lt_one hq0.le hq1
  have hs : Summable fun n : ℕ => q ^ ((n + 1) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hg
    exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
  have h2 := hs.sum_add_tsum_nat_add 3
  have h3 : ∑ i ∈ Finset.range 3, q ^ ((i + 1) ^ 2) =
      q + q ^ 4 + q ^ 9 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  have h4 : ∑' n : ℕ, q ^ ((n + 3 + 1) ^ 2) ≤ q ^ 16 * (1 - q)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hq0.le hq1, ← tsum_mul_left]
    refine ((summable_nat_add_iff 3).2 hs).tsum_le_tsum (fun n => ?_)
      (hg.mul_left _)
    rw [← pow_add]
    exact pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
  have h5 : 0 ≤ ∑' n : ℕ, q ^ ((n + 3 + 1) ^ 2) :=
    tsum_nonneg fun n => by positivity
  rw [h3] at h2
  exact ⟨hs, by linarith, by linarith⟩

/-- The numbers of `gauss_lattice`: the sum is `1.772637`, the integral
`√π = 1.772454`, each to six decimals. -/
theorem gauss_lattice_numbers :
    |∑' n : ℤ, exp (-(n : ℝ) ^ 2) - 1.772637| < 1e-6 ∧
      |√π - 1.772454| < 1e-6 := by
  constructor
  · have hq1 := exp_neg_one_lt_d9
    have hq2 := exp_neg_one_gt_d9
    have hq0 : 0 < exp (-1) := exp_pos _
    have hq3 : exp (-1) < 1 := by linarith
    obtain ⟨hs, hlo, hup⟩ := theta_bounds hq0 hq3
    have hpow : ∀ n : ℕ, exp (-(((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) =
        exp (-1) ^ ((n + 1) ^ 2) := fun n => by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    have hpow' : ∀ n : ℕ, exp (-((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
        exp (-1) ^ ((n + 1) ^ 2) := fun n => by
      rw [← exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h1 : ∑' n : ℤ, exp (-(n : ℝ) ^ 2) =
        1 + 2 * ∑' n : ℕ, exp (-1) ^ ((n + 1) ^ 2) := by
      rw [tsum_of_add_one_of_neg_add_one
        (f := fun n : ℤ => exp (-(n : ℝ) ^ 2))
        (by simpa only [hpow] using hs) (by simpa only [hpow'] using hs)]
      simp only [hpow, hpow', Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, neg_zero, exp_zero]
      ring
    rw [h1]
    generalize ∑' n : ℕ, exp (-1) ^ ((n + 1) ^ 2) = S at *
    generalize exp (-1) = q at *
    have h6 : q ^ 16 * (1 - q)⁻¹ < 2e-7 := by
      have a1 : q ^ 16 < 0.3678794412 ^ 16 :=
        pow_lt_pow_left₀ hq1 hq0.le (by norm_num)
      have a2 : (1 - q)⁻¹ ≤ (0.632 : ℝ)⁻¹ :=
        inv_anti₀ (by norm_num) (by linarith)
      calc q ^ 16 * (1 - q)⁻¹ ≤ 0.3678794412 ^ 16 * (0.632 : ℝ)⁻¹ :=
            mul_le_mul a1.le a2 (inv_nonneg.2 (by linarith)) (by norm_num)
        _ < 2e-7 := by norm_num
    have b1 : q ^ 4 < 0.3678794412 ^ 4 :=
      pow_lt_pow_left₀ hq1 hq0.le (by norm_num)
    have b2 : q ^ 9 < 0.3678794412 ^ 9 :=
      pow_lt_pow_left₀ hq1 hq0.le (by norm_num)
    have b3 : 0.36787944116 ^ 4 < q ^ 4 :=
      pow_lt_pow_left₀ hq2 (by norm_num) (by norm_num)
    have b4 : 0.36787944116 ^ 9 < q ^ 9 :=
      pow_lt_pow_left₀ hq2 (by norm_num) (by norm_num)
    rw [abs_lt]
    norm_num at b1 b2 b3 b4 h6 hq1 hq2 ⊢
    constructor <;> linarith
  · have h1 := pi_gt_d6
    have h2 := pi_lt_d6
    have h3 : 1.7724533 < √π := lt_sqrt_of_sq_lt (by
      norm_num at h1 ⊢
      linarith)
    have h4 : √π < 1.7724545 := (sqrt_lt' (by norm_num)).2 (by
      norm_num at h2 ⊢
      linarith)
    rw [abs_lt]
    norm_num at h3 h4 ⊢
    constructor <;> linarith

/-! ## Gamma -/

/-- **Where Euler's integral converges.** The integral of `x^{p-1} e^{-x}`
over `(0, ∞)` converges if and only if `p > 0`. -/
theorem gamma_converges (p : ℝ) :
    IntegrableOn (fun x => x ^ (p - 1) * exp (-x)) (Ioi 0) ↔ 0 < p := by
  constructor
  · intro h
    have h1 : IntegrableOn (fun x => x ^ (p - 1) * exp (-x)) (Ioo 0 1) :=
      h.mono_set Ioo_subset_Ioi_self
    have h2 : IntegrableOn (fun x : ℝ => x ^ (p - 1)) (Ioo 0 1) := by
      refine (h1.const_mul (exp 1)).mono'
        (measurable_id.pow_const _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 ≤ x ^ (p - 1) := rpow_nonneg hx.1.le _
      rw [Real.norm_eq_abs, abs_of_nonneg hx0]
      have h3 : 1 ≤ exp 1 * exp (-x) := by
        rw [← exp_add]
        exact one_le_exp (by linarith [hx.2])
      calc x ^ (p - 1) = x ^ (p - 1) * 1 := (mul_one _).symm
        _ ≤ x ^ (p - 1) * (exp 1 * exp (-x)) :=
            mul_le_mul_of_nonneg_left h3 hx0
        _ = exp 1 * (x ^ (p - 1) * exp (-x)) := by ring
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 h2
    linarith
  · intro hp
    simpa only [mul_comm] using GammaIntegral_convergent hp

/-- **Definition.** For `p > 0`, `Γ(p)` is the integral of `x^{p-1} e^{-x}`
over `(0, ∞)` (Mathlib's `Real.Gamma`), and it is positive. -/
theorem gamma_def {p : ℝ} (hp : 0 < p) :
    Gamma p = ∫ x in Ioi 0, x ^ (p - 1) * exp (-x) ∧ 0 < Gamma p := by
  refine ⟨?_, Gamma_pos_of_pos hp⟩
  rw [Gamma_eq_integral hp]
  simp only [mul_comm]

/-- **The rule of the factorial** `Γ(p + 1) = p Γ(p)`, for `p > 0`, and
`Γ(1) = 1`. -/
theorem gamma_rec {p : ℝ} (hp : 0 < p) :
    Gamma (p + 1) = p * Gamma p ∧ Gamma 1 = 1 :=
  ⟨Gamma_add_one hp.ne', Gamma_one⟩

/-- **Factorials**: `Γ(n + 1) = n!`, so `n!` is the integral of
`xⁿ e^{-x}` over `(0, ∞)`. -/
theorem gamma_factorial (n : ℕ) :
    Gamma (n + 1) = n ! ∧ ∫ x in Ioi (0 : ℝ), x ^ n * exp (-x) = n ! := by
  refine ⟨Gamma_nat_eq_factorial n, ?_⟩
  rw [← Gamma_nat_eq_factorial n, (gamma_def (by positivity)).1]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [add_sub_cancel_right, rpow_natCast]

/-- **The hill.** For `n ≥ 1` the function `xⁿ e^{-x}` on `x ≥ 0` has its
largest value at `x = n`. -/
theorem hill_top {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    x ^ n * exp (-x) ≤ (n : ℝ) ^ n * exp (-n) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h1 : x / n ≤ exp (x / n - 1) := by
    have := add_one_le_exp (x / n - 1)
    linarith
  have h2 : (x / n) ^ n ≤ exp (x - n) := by
    refine (pow_le_pow_left₀ (by positivity) h1 n).trans_eq ?_
    rw [← exp_natCast_mul]
    congr 1
    field_simp
  rw [div_pow, div_le_iff₀ (by positivity)] at h2
  calc x ^ n * exp (-x) ≤ exp (x - n) * (n : ℝ) ^ n * exp (-x) :=
        mul_le_mul_of_nonneg_right h2 (exp_pos _).le
    _ = (n : ℝ) ^ n * exp (-n) := by
        rw [mul_comm (exp _), mul_assoc, ← exp_add]
        congr 2
        ring

/-- **Gauss is a value of Gamma**: `x = u²` turns `Γ(1/2)` into twice the
half-line integral of `e^{-u²}`, that is, into the integral of `e^{-u²}`
over the line, `√π`. -/
theorem gamma_half :
    Gamma (1 / 2) = ∫ u : ℝ, exp (-u ^ 2) ∧ Gamma (1 / 2) = √π := by
  have h : Gamma (1 / 2) = ∫ u : ℝ, exp (-u ^ 2) := by
    have h3 := integral_comp_abs (f := fun x : ℝ => exp (-x ^ 2))
    simp only [sq_abs] at h3
    rw [h3, (gamma_def one_half_pos).1,
      ← integral_comp_rpow_Ioi_of_pos zero_lt_two, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    have h1 : (x ^ (2 : ℝ)) ^ ((1 : ℝ) / 2 - 1) = x⁻¹ := by
      rw [← rpow_mul hx0.le]
      norm_num
      exact rpow_neg_one x
    simp only [smul_eq_mul]
    rw [h1, rpow_two]
    have h2 : (x : ℝ) ^ ((2 : ℝ) - 1) = x := by norm_num
    rw [h2]
    field_simp
  exact ⟨h, h.trans gauss_line⟩

/-- **Half-integers**: `Γ(n + 1/2) = (2n - 1)‼ √π / 2ⁿ`; in particular
`Γ(3/2) = √π/2` and `Γ(5/2) = 3√π/4`. -/
theorem gamma_half_integer :
    (∀ n : ℕ, Gamma (n + 1 / 2) = (2 * n - 1 : ℕ)‼ * √π / 2 ^ n) ∧
      Gamma (3 / 2) = √π / 2 ∧ Gamma (5 / 2) = 3 * √π / 4 := by
  refine ⟨Gamma_nat_add_half, ?_, ?_⟩
  · have := Gamma_nat_add_half 1
    norm_num at this
    rw [this]
  · have := Gamma_nat_add_half 2
    norm_num [Nat.doubleFactorial] at this
    rw [this]

/-- **The shape.** On `(0, ∞)` the function `Γ` is convex, even `ln Γ` is;
`Γ` takes its least value at a point between `1` and `2`, decreases on
`(0, 1]` and increases on `[2, ∞)`. -/
theorem gamma_shape :
    ConvexOn ℝ (Ioi 0) (log ∘ Gamma) ∧ ConvexOn ℝ (Ioi 0) Gamma ∧
      (∃ x ∈ Ioo (1 : ℝ) 2, IsMinOn Gamma (Ioi 0) x) ∧
      StrictAntiOn Gamma (Ioc 0 1) ∧ StrictMonoOn Gamma (Ici 2) :=
  ⟨convexOn_log_Gamma, convexOn_Gamma, exists_isMinOn_Gamma_Ioi,
    Gamma_strictAntiOn_Ioc, Gamma_strictMonoOn_Ici⟩

/-- **Worked example.** `Γ(9/2) = 105 √π/16`, and because the logarithm of
`Γ` is convex, this is at most the geometric mean `12` of `Γ(4) = 6` and
`Γ(5) = 24`. -/
theorem gamma_nine_halves :
    Gamma (9 / 2) = 105 * √π / 16 ∧ Gamma 4 = 6 ∧ Gamma 5 = 24 ∧
      Gamma (9 / 2) ≤ √(Gamma 4 * Gamma 5) ∧ √(Gamma 4 * Gamma 5) = 12 := by
  have h4 : Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, (gamma_factorial 3).1]
    norm_num [Nat.factorial]
  have h5 : Gamma 5 = 24 := by
    rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, (gamma_factorial 4).1]
    norm_num [Nat.factorial]
  have h12 : √(Gamma 4 * Gamma 5) = 12 := by
    rw [h4, h5, show (6 * 24 : ℝ) = 12 ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  refine ⟨?_, h4, h5, ?_, h12⟩
  · have := gamma_half_integer.1 4
    norm_num [Nat.doubleFactorial] at this
    exact this
  · have h := convexOn_log_Gamma.2 (show (4 : ℝ) ∈ Ioi (0 : ℝ) by
      rw [mem_Ioi]; norm_num) (show (5 : ℝ) ∈ Ioi (0 : ℝ) by
      rw [mem_Ioi]; norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [Function.comp, smul_eq_mul] at h
    norm_num at h
    have hp : 0 < Gamma (9 / 2) := Gamma_pos_of_pos (by norm_num)
    have hq : 0 < Gamma 4 * Gamma 5 := by
      rw [h4, h5]
      norm_num
    rw [← log_le_log_iff hp (sqrt_pos.2 hq), log_sqrt hq.le,
      log_mul (by rw [h4]; norm_num) (by rw [h5]; norm_num), h4, h5]
    linarith

/-- **The theorem of Bohr and Mollerup.** `Γ` is the only positive function
on `(0, ∞)` with `f 1 = 1` and `f (x + 1) = x f x` whose logarithm is
convex. -/
theorem gamma_unique {f : ℝ → ℝ} (h1 : f 1 = 1)
    (hrec : ∀ x : ℝ, 0 < x → f (x + 1) = x * f x)
    (hpos : ∀ x : ℝ, 0 < x → 0 < f x)
    (hconv : ConvexOn ℝ (Ioi 0) (log ∘ f)) : EqOn f Gamma (Ioi 0) :=
  eq_Gamma_of_log_convex hconv (fun {x} hx => hrec x hx)
    (fun {x} hx => hpos x hx) h1

/-- **The scale.** For `a, p > 0` the integral of `x^{p-1} e^{-ax}` over
`(0, ∞)` is `Γ(p)/a^p`. -/
theorem gamma_scaled {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    ∫ x in Ioi 0, x ^ (p - 1) * exp (-(a * x)) = Gamma p / a ^ p := by
  rw [integral_rpow_mul_exp_neg_mul_Ioi hp ha, one_div, inv_rpow ha.le]
  field_simp

/-- **A power in the exponent.** For `a, m > 0` and `s > -1` the integral of
`x^s e^{-a x^m}` over `(0, ∞)` is `Γ((s + 1)/m) / (m a^{(s + 1)/m})`. -/
theorem gamma_power {a m s : ℝ} (ha : 0 < a) (hm : 0 < m) (hs : -1 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ s * exp (-(a * x ^ m)) =
      Gamma ((s + 1) / m) / (m * a ^ ((s + 1) / m)) := by
  have := integral_rpow_mul_exp_neg_mul_rpow hm hs ha
  simp only [neg_mul] at this
  rw [this, neg_div, rpow_neg ha.le]
  field_simp

/-- **Worked example.** The integral of `√x e^{-x³}` over `(0, ∞)` is
`Γ(1/2)/3 = √π/3`. -/
theorem root_and_cube :
    ∫ x in Ioi (0 : ℝ), √x * exp (-x ^ 3) = √π / 3 := by
  have h := gamma_power (a := 1) (m := 3) (s := 1 / 2) one_pos
    (by norm_num) (by norm_num)
  have h1 : ∀ x : ℝ, x ^ (1 / 2 : ℝ) * exp (-(1 * x ^ (3 : ℝ))) =
      √x * exp (-x ^ 3) := fun x => by
    rw [one_mul, sqrt_eq_rpow, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      rpow_natCast]
  simp only [h1] at h
  rw [h, one_rpow, mul_one, show ((1 : ℝ) / 2 + 1) / 3 = 1 / 2 by norm_num,
    gamma_half.2]

private theorem gas_moment {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ∫ v in Ioi (0 : ℝ), v ^ n * exp (-(v ^ 2 / (2 * σ ^ 2))) =
      Gamma ((n + 1) / 2) * (√2 * σ) ^ (n + 1) / 2 := by
  have ha : 0 < 1 / (2 * σ ^ 2) := by positivity
  have h := gamma_power ha two_pos (s := n)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have e1 : ∫ v in Ioi (0 : ℝ), v ^ n * exp (-(v ^ 2 / (2 * σ ^ 2))) =
      ∫ x in Ioi (0 : ℝ), x ^ (n : ℝ) *
        exp (-(1 / (2 * σ ^ 2) * x ^ (2 : ℝ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [rpow_natCast, rpow_two]
    congr 2
    ring
  have h2 : 1 / (2 * σ ^ 2) = ((√2 * σ)⁻¹) ^ (2 : ℝ) := by
    rw [rpow_two, inv_pow, mul_pow, sq_sqrt zero_le_two, one_div]
  have hp : 0 < √2 * σ := by positivity
  have e2 : (1 / (2 * σ ^ 2)) ^ (((n : ℝ) + 1) / 2) =
      ((√2 * σ) ^ (n + 1))⁻¹ := by
    rw [h2, ← rpow_mul (by positivity), mul_div_cancel₀ _ two_ne_zero,
      ← Nat.cast_add_one, rpow_natCast, inv_pow]
  rw [e1, h, e2]
  field_simp

/-- **Worked example: the speed of a molecule.** The density
`√(2/π) v² e^{-v²/(2σ²)}/σ³` of the speeds `v > 0` in a gas has the integral
`1`, the mean `√(8/π) σ` and the mean square `3σ²`. -/
theorem gas_speed {σ : ℝ} (hσ : 0 < σ) :
    ∫ v in Ioi (0 : ℝ), √(2 / π) / σ ^ 3 *
      (v ^ 2 * exp (-(v ^ 2 / (2 * σ ^ 2)))) = 1 ∧
    ∫ v in Ioi (0 : ℝ), √(2 / π) / σ ^ 3 *
      (v ^ 3 * exp (-(v ^ 2 / (2 * σ ^ 2)))) = √(8 / π) * σ ∧
    ∫ v in Ioi (0 : ℝ), √(2 / π) / σ ^ 3 *
      (v ^ 4 * exp (-(v ^ 2 / (2 * σ ^ 2)))) = 3 * σ ^ 2 := by
  have hpi := pi_pos
  have hs : √(2 / π) * √π = √2 := by
    rw [← sqrt_mul (by positivity)]
    congr 1
    field_simp
  have h22 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have h8 : √(8 / π) = 2 * √(2 / π) := by
    have : (8 / π : ℝ) = 2 ^ 2 * (2 / π) := by ring
    rw [this, sqrt_mul (by positivity), sqrt_sq zero_le_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [integral_const_mul, gas_moment hσ 2]
    have : (((2 : ℕ) : ℝ) + 1) / 2 = 3 / 2 := by norm_num
    rw [this, gamma_half_integer.2.1]
    calc √(2 / π) / σ ^ 3 * (√π / 2 * (√2 * σ) ^ (2 + 1) / 2)
        = (√(2 / π) * √π) * √2 * (√2 * √2) / 4 * (σ ^ 3 / σ ^ 3) := by ring
      _ = 1 := by
          rw [hs, h22, div_self (by positivity)]
          norm_num
  · rw [integral_const_mul, gas_moment hσ 3]
    have : (((3 : ℕ) : ℝ) + 1) / 2 = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Gamma_nat_eq_factorial, h8]
    calc √(2 / π) / σ ^ 3 * (((1 ! : ℕ) : ℝ) * (√2 * σ) ^ (3 + 1) / 2)
        = √(2 / π) * ((√2 * √2) * (√2 * √2)) / 2 * σ *
            (σ ^ 3 / σ ^ 3) := by
          simp only [Nat.factorial_one, Nat.cast_one]
          ring
      _ = 2 * √(2 / π) * σ := by
          rw [h22, div_self (by positivity)]
          ring
  · rw [integral_const_mul, gas_moment hσ 4]
    have : (((4 : ℕ) : ℝ) + 1) / 2 = 5 / 2 := by norm_num
    rw [this, gamma_half_integer.2.2]
    calc √(2 / π) / σ ^ 3 * (3 * √π / 4 * (√2 * σ) ^ (4 + 1) / 2)
        = 3 * (√(2 / π) * √π) * √2 * ((√2 * √2) * (√2 * √2)) / 8 * σ ^ 2 *
            (σ ^ 3 / σ ^ 3) := by ring
      _ = 3 * σ ^ 2 := by
          rw [hs, h22, div_self (by positivity)]
          have : 3 * √2 * √2 * (2 * 2) / 8 * σ ^ 2 * 1 =
              3 * (√2 * √2) / 2 * σ ^ 2 := by ring
          rw [this, h22]
          ring

/-- **Numbers for nitrogen at 300 K.** With `k = 1.380649 · 10⁻²³ J/K` and a
molecule of `28.014 u`, `u = 1.66053907 · 10⁻²⁷ kg`, the width
`σ = √(kT/m)` is `298 m/s`, the mean speed `√(8/π) σ` is `476 m/s` and the
root `√3 σ` of the mean square is `517 m/s`, to the nearest integer. -/
theorem gas_numbers {σ : ℝ} (hσ : 0 < σ)
    (h : σ ^ 2 = 1.380649e-23 * 300 / (28.014 * 1.66053907e-27)) :
    |σ - 298| < 1 / 2 ∧ |√(8 / π) * σ - 476| < 1 / 2 ∧
      |√3 * σ - 517| < 1 / 2 := by
  have hpi := pi_pos
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have l : 298.3 < σ := by
    refine lt_of_pow_lt_pow_left₀ 2 hσ.le ?_
    rw [h]; norm_num
  have u : σ < 298.5 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [h]; norm_num
  have a1 : (1.5957 : ℝ) < √(8 / π) := by
    rw [lt_sqrt (by norm_num), lt_div_iff₀ hpi]
    norm_num at p2 ⊢
    linarith
  have a2 : √(8 / π) < 1.5959 := by
    rw [sqrt_lt' (by norm_num), div_lt_iff₀ hpi]
    norm_num at p1 ⊢
    linarith
  have b1 : (1.732 : ℝ) < √3 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have b2 : √3 < 1.7321 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have c1 : 475.9 < √(8 / π) * σ := lt_trans (by norm_num)
    (mul_lt_mul'' a1 l (by norm_num) (by norm_num))
  have c2 : √(8 / π) * σ < 476.4 :=
    (mul_lt_mul'' a2 u (by positivity) hσ.le).trans (by norm_num)
  have d1 : 516.6 < √3 * σ := lt_trans (by norm_num)
    (mul_lt_mul'' b1 l (by norm_num) (by norm_num))
  have d2 : √3 * σ < 517.1 :=
    (mul_lt_mul'' b2 u (by positivity) hσ.le).trans (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

/-! ## Beta -/

/-- **Euler's Beta integral** `Β(p, q)`: the integral of
`x^{p-1} (1 - x)^{q-1}` over `[0, 1]`. -/
noncomputable def Beta (p q : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q - 1)

/-- **The mirror of Beta**: `x ↦ 1 - x` gives `Β(p, q) = Β(q, p)`. -/
theorem beta_symm (p q : ℝ) : Beta p q = Beta q p := by
  have h := mirror_integral
    (fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1)) 0 1
  rw [Beta, ← h, Beta]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [zero_add, sub_sub_cancel]
  ring

/-- If the Beta integral converges, then `p > 0`: near `0` the second factor
is not small. -/
private theorem beta_left {p q : ℝ}
    (h : IntegrableOn (fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1))
      (Ioo 0 1)) : 0 < p := by
  have h1 : IntegrableOn (fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1))
      (Ioo 0 (1 / 2)) :=
    h.mono_set (Ioo_subset_Ioo_right (by norm_num))
  -- on `(0, 1/2)` the factor `(1 - x)^{q-1}` is at least `c > 0`
  obtain ⟨c, hc, hle⟩ : ∃ c : ℝ, 0 < c ∧
      ∀ x ∈ Ioo (0 : ℝ) (1 / 2), c ≤ (1 - x) ^ (q - 1) := by
    rcases le_total 0 (q - 1) with hq | hq
    · refine ⟨(1 / 2) ^ (q - 1), by positivity, fun x hx => ?_⟩
      exact rpow_le_rpow (by norm_num) (by linarith [hx.2]) hq
    · refine ⟨1, one_pos, fun x hx => ?_⟩
      exact one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hx.2])
        (by linarith [hx.1]) hq
  have h2 : IntegrableOn (fun x : ℝ => x ^ (p - 1)) (Ioo 0 (1 / 2)) := by
    refine (h1.const_mul c⁻¹).mono'
      (measurable_id.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 ≤ x ^ (p - 1) := rpow_nonneg hx.1.le _
    rw [Real.norm_eq_abs, abs_of_nonneg hx0]
    calc x ^ (p - 1) = c⁻¹ * (x ^ (p - 1) * c) := by field_simp
      _ ≤ c⁻¹ * (x ^ (p - 1) * (1 - x) ^ (q - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hc.le)
          exact mul_le_mul_of_nonneg_left (hle x hx) hx0
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_half_pos).1 h2
  linarith

/-- The integrand of the complex Beta integral is the real one. -/
private theorem beta_integrand (p q : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ((x ^ (p - 1) * (1 - x) ^ (q - 1) : ℝ) : ℂ) =
      (x : ℂ) ^ ((p : ℂ) - 1) * (1 - (x : ℂ)) ^ ((q : ℂ) - 1) := by
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1,
    Complex.ofReal_cpow (by linarith [hx.2])]
  push_cast
  ring

/-- **Where Beta converges.** The integral of `x^{p-1} (1 - x)^{q-1}` over
`[0, 1]` converges if and only if `p > 0` and `q > 0`. -/
theorem beta_converges (p q : ℝ) :
    IntervalIntegrable (fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1))
      volume 0 1 ↔ 0 < p ∧ 0 < q := by
  constructor
  · intro h
    have h1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le
      zero_le_one).1 h
    refine ⟨beta_left h1, ?_⟩
    have h2 := (h.comp_sub_left 1).symm
    simp only [sub_self, sub_zero, sub_sub_cancel] at h2
    have h3 := (intervalIntegrable_iff_integrableOn_Ioo_of_le
      zero_le_one).1 h2
    simp only [mul_comm] at h3
    exact beta_left h3
  · rintro ⟨hp, hq⟩
    have h1 := Complex.betaIntegral_convergent (u := p) (v := q)
      (by simpa using hp) (by simpa using hq)
    have h2 := h1.norm
    refine h2.congr fun x hx => ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    rw [← beta_integrand p q hx', Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (rpow_nonneg hx'.1 _)
      (rpow_nonneg (by linarith [hx'.2]) _))

/-- **Beta from Gamma.** For `p, q > 0`,
`Β(p, q) = Γ(p) Γ(q)/Γ(p + q)`. The proof is Mathlib's: `Γ(p) Γ(q)` is a
double integral, and one changes the variables in it. -/
theorem beta_gamma {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Beta p q = Gamma p * Gamma q / Gamma (p + q) := by
  have h1 : ((Beta p q : ℝ) : ℂ) = Complex.betaIntegral p q := by
    rw [Beta, Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    exact beta_integrand p q hx
  have h2 := Complex.betaIntegral_eq_Gamma_mul_div p q (by simpa using hp)
    (by simpa using hq)
  rw [← h1, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h2
  exact_mod_cast h2

/-- **Natural exponents**: the integral of `x^m (1 - x)^n` over `[0, 1]` is
`m! n!/(m + n + 1)!`. -/
theorem beta_factorial (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m * (1 - x) ^ n =
      m ! * n ! / (m + n + 1)! := by
  have h := beta_gamma (p := m + 1) (q := n + 1) (by positivity)
    (by positivity)
  rw [Gamma_nat_eq_factorial, Gamma_nat_eq_factorial,
    show (m : ℝ) + 1 + (n + 1) = ((m + n + 1 : ℕ) : ℝ) + 1 by
      push_cast; ring, Gamma_nat_eq_factorial] at h
  rw [← h, Beta]
  simp only [add_sub_cancel_right, rpow_natCast]

/-- Beta as an integral over the open interval. -/
private theorem beta_Ioo (p q : ℝ) :
    Beta p q = ∫ x in Ioo 0 1, x ^ (p - 1) * (1 - x) ^ (q - 1) := by
  rw [Beta, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

/-- The substitution `x = sin² θ` carries `(0, π/2)` onto `(0, 1)`. -/
private theorem sin_sq_map :
    (fun θ => sin θ ^ 2) '' Ioo 0 (π / 2) = Ioo 0 1 ∧
    InjOn (fun θ => sin θ ^ 2) (Ioo 0 (π / 2)) ∧
    ∀ θ ∈ Ioo 0 (π / 2), HasDerivWithinAt (fun θ => sin θ ^ 2)
      (2 * sin θ * cos θ) (Ioo 0 (π / 2)) θ := by
  have hs : ∀ θ ∈ Ioo 0 (π / 2), 0 < sin θ := fun θ hθ =>
    sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hc : ∀ θ ∈ Ioo 0 (π / 2), 0 < cos θ := fun θ hθ =>
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hsin : ∀ θ ∈ Ioo 0 (π / 2), θ ∈ Icc (-(π / 2)) (π / 2) :=
    fun θ hθ => ⟨by linarith [hθ.1, hθ.2], hθ.2.le⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      have h1 := hs θ hθ
      have h2 := hc θ hθ
      exact ⟨by positivity, by nlinarith [sin_sq_add_cos_sq θ]⟩
    · intro hx
      have h0 : 0 < √x := sqrt_pos.2 hx.1
      have h1 : √x < 1 := by
        rw [sqrt_lt' one_pos]
        simpa using hx.2
      refine ⟨arcsin √x, ⟨arcsin_pos.2 h0, ?_⟩, ?_⟩
      · exact arcsin_lt_pi_div_two.2 h1
      · simp only
        rw [sin_arcsin (by linarith) h1.le, sq_sqrt hx.1.le]
  · intro x hx y hy hxy
    have h1 : sin x = sin y :=
      (pow_left_inj₀ (hs x hx).le (hs y hy).le two_ne_zero).1 hxy
    exact injOn_sin (hsin x hx) (hsin y hy) h1
  · intro θ _
    have := (hasDerivAt_sin θ).fun_pow 2
    refine (this.congr_deriv ?_).hasDerivWithinAt
    norm_num

private theorem sin_sq_integrand (p q : ℝ) :
    EqOn (fun θ => |2 * sin θ * cos θ| •
        ((sin θ ^ 2) ^ (p - 1) * (1 - sin θ ^ 2) ^ (q - 1)))
      (fun θ => 2 * (sin θ ^ (2 * p - 1) * cos θ ^ (2 * q - 1)))
      (Ioo 0 (π / 2)) := by
  intro θ hθ
  have h1 : 0 < sin θ :=
    sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have h2 : 0 < cos θ :=
    cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have e1 : (sin θ ^ 2) ^ (p - 1) = sin θ ^ (2 * p - 1) / sin θ := by
    rw [← rpow_natCast, ← rpow_mul h1.le, ← rpow_sub_one h1.ne']
    congr 1
    push_cast
    ring
  have e2 : (1 - sin θ ^ 2) ^ (q - 1) = cos θ ^ (2 * q - 1) / cos θ := by
    rw [← cos_sq', ← rpow_natCast, ← rpow_mul h2.le, ← rpow_sub_one h2.ne']
    congr 1
    push_cast
    ring
  simp only [smul_eq_mul]
  rw [e1, e2, abs_of_pos (by positivity)]
  field_simp

/-- **The face with sines.** For all `p`, `q` the substitution `x = sin² θ`
gives: the integral of `sin^{2p-1} θ cos^{2q-1} θ` over `[0, π/2]` is
`Β(p, q)/2`. -/
theorem beta_trig (p q : ℝ) :
    ∫ θ in 0..π / 2, sin θ ^ (2 * p - 1) * cos θ ^ (2 * q - 1) =
      Beta p q / 2 := by
  obtain ⟨himg, hinj, hd⟩ := sin_sq_map
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hd hinj (fun x => x ^ (p - 1) * (1 - x) ^ (q - 1))
  rw [himg, ← beta_Ioo, setIntegral_congr_fun measurableSet_Ioo
    (sin_sq_integrand p q), integral_const_mul] at key
  rw [key, intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo]
  ring

/-- The substitution `x = y/(1 + y)` carries `(0, ∞)` onto `(0, 1)`. -/
private theorem share_map :
    (fun y : ℝ => y / (1 + y)) '' Ioi 0 = Ioo 0 1 ∧
    InjOn (fun y : ℝ => y / (1 + y)) (Ioi 0) ∧
    ∀ y ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ => y / (1 + y))
      (1 / (1 + y) ^ 2) (Ioi 0) y := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (0 : ℝ) < y := hy
      refine ⟨by positivity, ?_⟩
      simp only
      rw [div_lt_one (by positivity)]
      linarith
    · intro hx
      have h1 : 0 < 1 - x := by linarith [hx.2]
      refine ⟨x / (1 - x), div_pos hx.1 h1, ?_⟩
      simp only
      field_simp
      ring
  · intro x hx y hy hxy
    have hx' : (0 : ℝ) < x := hx
    have hy' : (0 : ℝ) < y := hy
    simp only at hxy
    rw [div_eq_div_iff (by positivity) (by positivity)] at hxy
    linarith
  · intro y hy
    have hy' : (0 : ℝ) < y := hy
    have h1 := (hasDerivAt_id' y).fun_div ((hasDerivAt_id' y).const_add 1)
      (by positivity)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    congr 1
    ring

private theorem share_integrand (p q : ℝ) :
    EqOn (fun y : ℝ => |1 / (1 + y) ^ 2| •
        ((y / (1 + y)) ^ (p - 1) * (1 - y / (1 + y)) ^ (q - 1)))
      (fun y => y ^ (p - 1) / (1 + y) ^ (p + q)) (Ioi 0) := by
  intro y hy
  have hy' : (0 : ℝ) < y := hy
  have h1 : 0 < 1 + y := by positivity
  have e1 : 1 - y / (1 + y) = (1 + y)⁻¹ := by
    field_simp
    ring
  have e2 : (1 + y) ^ (p + q) =
      (1 + y) ^ (p - 1) * (1 + y) ^ (q - 1) * (1 + y) ^ 2 := by
    rw [← rpow_natCast, ← rpow_add h1, ← rpow_add h1]
    congr 1
    push_cast
    ring
  simp only [smul_eq_mul]
  rw [e1, div_rpow hy'.le h1.le, inv_rpow h1.le,
    abs_of_pos (by positivity), e2]
  field_simp

/-- **The face on the half-line.** For all `p`, `q` the substitution
`x = y/(1 + y)` gives: the integral of `y^{p-1}/(1 + y)^{p+q}` over `(0, ∞)`
is `Β(p, q)`. -/
theorem beta_half_line (p q : ℝ) :
    ∫ y in Ioi 0, y ^ (p - 1) / (1 + y) ^ (p + q) = Beta p q := by
  obtain ⟨himg, hinj, hd⟩ := share_map
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hd hinj (fun x => x ^ (p - 1) * (1 - x) ^ (q - 1))
  rw [himg, ← beta_Ioo, setIntegral_congr_fun measurableSet_Ioi
    (share_integrand p q)] at key
  exact key.symm

/-! ## The table: by what do you recognize which one -/

/-- **Powers of sine and cosine** with natural exponents: over `[0, π/2]`
the integral of `sin^a θ cos^b θ` is `Β((a + 1)/2, (b + 1)/2)/2`. -/
theorem row_trig (a b : ℕ) :
    ∫ θ in 0..π / 2, sin θ ^ a * cos θ ^ b =
      Beta ((a + 1) / 2) ((b + 1) / 2) / 2 := by
  rw [← beta_trig]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [show 2 * (((a : ℝ) + 1) / 2) - 1 = a by ring,
    show 2 * (((b : ℝ) + 1) / 2) - 1 = b by ring, rpow_natCast, rpow_natCast]

/-- **Worked example.** The integral of `sin⁴ θ cos² θ` over `[0, π/2]` is
`Β(5/2, 3/2)/2 = π/32`. -/
theorem sin_four_cos_two :
    ∫ θ in 0..π / 2, sin θ ^ 4 * cos θ ^ 2 = Beta (5 / 2) (3 / 2) / 2 ∧
      ∫ θ in 0..π / 2, sin θ ^ 4 * cos θ ^ 2 = π / 32 := by
  have h := row_trig 4 2
  norm_num at h
  refine ⟨h, ?_⟩
  rw [h, beta_gamma (by norm_num) (by norm_num), gamma_half_integer.2.1,
    gamma_half_integer.2.2]
  have h4 : Gamma ((5 : ℝ) / 2 + 3 / 2) = 6 := by
    rw [show (5 : ℝ) / 2 + 3 / 2 = ((3 : ℕ) : ℝ) + 1 by norm_num,
      Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [h4]
  have : √π * √π = π := mul_self_sqrt pi_pos.le
  linear_combination (1 / 32) * this

/-- **Gauss is also a value of Beta**: `Β(1/2, 1/2) = π`, because the face
with sines is the integral of `1` over `[0, π/2]`; and
`Β(1/2, 1/2) = Γ(1/2)²`. -/
theorem beta_half_half :
    Beta (1 / 2) (1 / 2) = π ∧ Beta (1 / 2) (1 / 2) = Gamma (1 / 2) ^ 2 := by
  constructor
  · have h := beta_trig (1 / 2) (1 / 2)
    norm_num at h
    linarith
  · rw [beta_gamma one_half_pos one_half_pos, add_halves, Gamma_one]
    ring

/-- The substitution `x = e^{-u}` carries `(0, ∞)` onto `(0, 1)`. -/
private theorem exp_neg_map :
    (fun u : ℝ => exp (-u)) '' Ioi 0 = Ioo 0 1 ∧
    InjOn (fun u : ℝ => exp (-u)) (Ioi 0) ∧
    ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => exp (-u))
      (-exp (-u)) (Ioi 0) u := by
  refine ⟨?_, fun x _ y _ h => by simpa using h, fun u _ => ?_⟩
  · ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : (0 : ℝ) < u := hu
      exact ⟨exp_pos _, by simpa using hu'⟩
    · intro hx
      refine ⟨-log x, ?_, by simp [exp_log hx.1]⟩
      have := log_neg hx.1 hx.2
      exact neg_pos.2 this
  · have := (hasDerivAt_id' u).fun_neg.exp
    refine (this.congr_deriv ?_).hasDerivWithinAt
    ring

private theorem exp_neg_integrand (p s : ℝ) :
    EqOn (fun u : ℝ => |-exp (-u)| •
        (exp (-u) ^ (s - 1) * log (1 / exp (-u)) ^ (p - 1)))
      (fun u => u ^ (p - 1) * exp (-(s * u))) (Ioi 0) := by
  intro u _
  simp only [smul_eq_mul]
  rw [abs_neg, abs_of_pos (exp_pos _), one_div, ← exp_neg, neg_neg, log_exp,
    ← exp_mul, ← mul_assoc, ← exp_add, mul_comm]
  congr 2
  ring

/-- **A logarithm.** For `p, s > 0` the substitution `x = e^{-u}` gives: the
integral of `x^{s-1} (ln (1/x))^{p-1}` over `[0, 1]` is `Γ(p)/s^p`. -/
theorem row_log {p s : ℝ} (hp : 0 < p) (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, x ^ (s - 1) * log (1 / x) ^ (p - 1) =
      Gamma p / s ^ p := by
  obtain ⟨himg, hinj, hd⟩ := exp_neg_map
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hd hinj (fun x => x ^ (s - 1) * log (1 / x) ^ (p - 1))
  rw [himg, setIntegral_congr_fun measurableSet_Ioi (exp_neg_integrand p s),
    gamma_scaled hs hp] at key
  rw [intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, key]

/-- Example: the integral of `(ln x)²` over `[0, 1]` is `Γ(3) = 2`. -/
theorem log_square : ∫ x in (0 : ℝ)..1, log x ^ 2 = 2 := by
  have h := row_log (p := 3) (s := 1) (by norm_num) one_pos
  have h3 : Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num,
      Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [h3, one_rpow, div_one] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [sub_self, rpow_zero, one_mul, one_div, log_inv]
  rw [show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  ring

/-- The substitution `u = x^m`, `m > 0`, carries `(0, 1)` onto itself. -/
private theorem power_map {m : ℝ} (hm : 0 < m) :
    (fun x : ℝ => x ^ m) '' Ioo 0 1 = Ioo 0 1 ∧
    InjOn (fun x : ℝ => x ^ m) (Ioo 0 1) ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun x : ℝ => x ^ m)
      (m * x ^ (m - 1)) (Ioo 0 1) x := by
  refine ⟨?_, fun x hx y hy h => (rpow_left_inj hx.1.le hy.1.le hm.ne').1 h,
    fun x hx => (hasDerivAt_rpow_const (Or.inl hx.1.ne')).hasDerivWithinAt⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rpow_pos_of_pos hy.1 _, rpow_lt_one hy.1.le hy.2 hm⟩
  · intro hx
    refine ⟨x ^ (1 / m), ⟨rpow_pos_of_pos hx.1 _,
      rpow_lt_one hx.1.le hx.2 (by positivity)⟩, ?_⟩
    simp only
    rw [← rpow_mul hx.1.le, one_div_mul_cancel hm.ne', rpow_one]

private theorem power_step {m : ℝ} (hm : 0 < m) (s : ℝ) {x : ℝ}
    (hx : 0 < x) : (x ^ m) ^ (s / m - 1) = x ^ (s - 1) / x ^ (m - 1) := by
  rw [← rpow_mul hx.le, ← rpow_sub hx]
  congr 1
  field_simp
  ring

private theorem power_integrand {m : ℝ} (hm : 0 < m) (r s : ℝ) :
    EqOn (fun x : ℝ => |m * x ^ (m - 1)| •
        ((x ^ m) ^ (s / m - 1) * (1 - x ^ m) ^ (r + 1 - 1)))
      (fun x => m * (x ^ (s - 1) * (1 - x ^ m) ^ r)) (Ioo 0 1) := by
  intro x hx
  have h2 : 0 < x ^ (m - 1) := rpow_pos_of_pos hx.1 _
  simp only [smul_eq_mul, add_sub_cancel_right]
  rw [power_step hm s hx.1, abs_of_pos (by positivity)]
  field_simp

/-- **A root of `1 - x^m`.** For `m > 0` and all `r`, `s` the substitution
`u = x^m` gives: the integral of `x^{s-1} (1 - x^m)^r` over `[0, 1]` is
`Β(s/m, r + 1)/m`. -/
theorem row_root {m : ℝ} (hm : 0 < m) (r s : ℝ) :
    ∫ x in (0 : ℝ)..1, x ^ (s - 1) * (1 - x ^ m) ^ r =
      Beta (s / m) (r + 1) / m := by
  obtain ⟨himg, hinj, hd⟩ := power_map hm
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hd hinj (fun x => x ^ (s / m - 1) * (1 - x) ^ (r + 1 - 1))
  rw [himg, ← beta_Ioo, setIntegral_congr_fun measurableSet_Ioo
    (power_integrand hm r s), integral_const_mul] at key
  rw [key, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  field_simp

private theorem denominator_integrand {m : ℝ} (hm : 0 < m) (r s : ℝ) :
    EqOn (fun x : ℝ => (m * x ^ (m - 1)) •
        ((x ^ m) ^ (s / m - 1) / (1 + x ^ m) ^ (s / m + (r - s / m))))
      (fun x => m * (x ^ (s - 1) / (1 + x ^ m) ^ r)) (Ioi 0) := by
  intro x hx
  have h2 : 0 < x ^ (m - 1) := rpow_pos_of_pos hx _
  simp only [smul_eq_mul]
  rw [power_step hm s hx, add_sub_cancel]
  field_simp

/-- **A denominator `1 + x^m`.** For `m > 0` and all `r`, `s` the
substitution `u = x^m` gives: the integral of `x^{s-1}/(1 + x^m)^r` over
`(0, ∞)` is `Β(s/m, r - s/m)/m`. -/
theorem row_denominator {m : ℝ} (hm : 0 < m) (r s : ℝ) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (1 + x ^ m) ^ r =
      Beta (s / m) (r - s / m) / m := by
  rw [← beta_half_line, ← integral_comp_rpow_Ioi_of_pos
    (g := fun y => y ^ (s / m - 1) / (1 + y) ^ (s / m + (r - s / m))) hm,
    setIntegral_congr_fun measurableSet_Ioi (denominator_integrand hm r s),
    integral_const_mul]
  field_simp

/-- For `0 < s < m`, `r = 1` in `row_denominator` gives
`(π/m)/sin (π s/m)`, by the reflection formula. -/
theorem row_reflection {m s : ℝ} (hs : 0 < s) (hsm : s < m) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (1 + x ^ m) =
      π / m / sin (π * (s / m)) := by
  have hm : 0 < m := hs.trans hsm
  have h := row_denominator hm 1 s
  simp only [rpow_one] at h
  have h1 : s / m < 1 := (div_lt_one hm).2 hsm
  rw [h, beta_gamma (by positivity) (by linarith), add_sub_cancel, Gamma_one,
    div_one, Gamma_mul_Gamma_one_sub]
  ring

/-- Example: the integral of `1/(1 + x⁴)` over `(0, ∞)` is `π/(2√2)`. -/
theorem quartic_denominator :
    ∫ x in Ioi (0 : ℝ), 1 / (1 + x ^ 4) = π / (2 * √2) := by
  have h := row_reflection (m := 4) (s := 1) one_pos (by norm_num)
  have h1 : ∀ x : ℝ, x ^ ((1 : ℝ) - 1) / (1 + x ^ (4 : ℝ)) =
      1 / (1 + x ^ 4) := fun x => by
    rw [sub_self, rpow_zero, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      rpow_natCast]
  simp only [h1] at h
  rw [h, show π * (1 / 4) = π / 4 by ring, sin_pi_div_four]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- Four examples of the table: an odd integrand, a completed square, a
fourth moment, and `x³ e^{-2x}`. -/
theorem table_examples :
    ∫ x in (-1 : ℝ)..1, x ^ 3 * cos x = 0 ∧
    ∫ x : ℝ, exp (-x ^ 2 + x) = √π * exp (1 / 4) ∧
    ∫ x : ℝ, x ^ 4 * exp (-x ^ 2) = 3 * √π / 4 ∧
    ∫ x in Ioi (0 : ℝ), x ^ 3 * exp (-(2 * x)) = 3 / 8 := by
  refine ⟨odd_integral (fun x => ?_) 1, ?_, ?_, ?_⟩
  · rw [cos_neg]
    ring
  · have := (gauss_square one_pos 1 0).2
    simpa using this
  · have := (gauss_second_fourth one_pos).2
    simpa using this
  · have h := gamma_scaled (a := 2) (p := 4) two_pos (by norm_num)
    have h4 : Gamma 4 = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num,
        Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have h5 : ∀ x : ℝ, x ^ ((4 : ℝ) - 1) = x ^ 3 := fun x => by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    simp only [h5] at h
    rw [h, h4, show (2 : ℝ) ^ (4 : ℝ) = 16 by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      norm_num]
    norm_num

/-- Example: the integral of `e^{-x⁴}` over `(0, ∞)` is `Γ(5/4)`. -/
theorem quartic_exponent :
    ∫ x in Ioi (0 : ℝ), exp (-x ^ 4) = Gamma (5 / 4) := by
  have h := gamma_power (a := 1) (m := 4) (s := 0) one_pos (by norm_num)
    (by norm_num)
  have h1 : ∀ x : ℝ, x ^ (0 : ℝ) * exp (-(1 * x ^ (4 : ℝ))) =
      exp (-x ^ 4) := fun x => by
    rw [rpow_zero, one_mul, one_mul,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
  simp only [h1] at h
  rw [h, one_rpow, mul_one, show (5 : ℝ) / 4 = (0 + 1) / 4 + 1 by norm_num,
    Gamma_add_one (by norm_num)]
  ring

/-- Example: the integral of `√(x (1 - x))` over `[0, 1]` is
`Β(3/2, 3/2) = π/8`, the area of half a disc of radius `1/2`. -/
theorem half_disc :
    ∫ x in (0 : ℝ)..1, √(x * (1 - x)) = Beta (3 / 2) (3 / 2) ∧
      Beta (3 / 2) (3 / 2) = π / 8 := by
  constructor
  · refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [sqrt_mul hx.1, sqrt_eq_rpow, sqrt_eq_rpow]
    norm_num
  · rw [beta_gamma (by norm_num) (by norm_num), gamma_half_integer.2.1]
    have h4 : Gamma ((3 : ℝ) / 2 + 3 / 2) = 2 := by
      rw [show (3 : ℝ) / 2 + 3 / 2 = ((2 : ℕ) : ℝ) + 1 by norm_num,
        Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    rw [h4]
    have : √π * √π = π := mul_self_sqrt pi_pos.le
    linear_combination (1 / 8) * this

/-- Example: the integral of `1/√(1 - x⁴)` over `[0, 1]` is
`Β(1/4, 1/2)/4`. -/
theorem quartic_root :
    ∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 4) = Beta (1 / 4) (1 / 2) / 4 := by
  have h := row_root (m := 4) (by norm_num) (-(1 / 2)) 1
  rw [show -(1 / 2) + 1 = (1 / 2 : ℝ) by norm_num] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le zero_le_one] at hx
  have h1 : 0 ≤ 1 - x ^ 4 := by
    have := pow_le_one₀ (n := 4) hx.1 hx.2
    linarith
  rw [sub_self, rpow_zero, one_mul,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, rpow_neg h1,
    ← sqrt_eq_rpow, one_div]

/-- `(e^{-ax} - e^{-sx})/x` is integrable over `(0, ∞)` for `a, s > 0`. -/
private theorem two_exp_integrable {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    IntegrableOn (fun x => (exp (-(a * x)) - exp (-(s * x))) / x)
      (Ioi 0) := by
  -- it is enough to treat `a ≤ s`
  have main : ∀ a s : ℝ, 0 < a → a ≤ s →
      IntegrableOn (fun x => (exp (-(a * x)) - exp (-(s * x))) / x)
        (Ioi 0) := by
    intro a s ha has
    have hm : Measurable
        fun x : ℝ => (exp (-(a * x)) - exp (-(s * x))) / x := by
      fun_prop
    refine ((exp_integrable ha).const_mul (s - a)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : exp (-(s * x)) = exp (-(a * x)) * exp (-((s - a) * x)) := by
      rw [← exp_add]
      congr 1
      ring
    have h2 : 1 - (s - a) * x ≤ exp (-((s - a) * x)) := by
      have := add_one_le_exp (-((s - a) * x))
      linarith
    have h3 : exp (-(s * x)) ≤ exp (-(a * x)) := by
      rw [exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right has hx0.le
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hx0.le),
      div_le_iff₀ hx0, h1]
    nlinarith [exp_pos (-(a * x))]
  rcases le_total a s with h | h
  · exact main a s ha h
  · refine (main s a hs h).neg.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply]
    ring

/-- **When no row fits: put in a parameter.** For `a, b > 0` the integral of
`(e^{-ax} - e^{-bx})/x` over `(0, ∞)` is `ln (b/a)`: its derivative in `b` is
the integral of `e^{-bx}`, that is, `1/b`. -/
theorem two_exponentials {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ x in Ioi 0, (exp (-(a * x)) - exp (-(b * x))) / x = log (b / a) := by
  set F : ℝ → ℝ := fun s =>
    ∫ x in Ioi 0, (exp (-(a * x)) - exp (-(s * x))) / x with hF
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s => F s - log s) 0 s := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have key := derivative_under_integral (I := Ioi (0 : ℝ)) (t₀ := s)
      (f := fun s x => (exp (-(a * x)) - exp (-(s * x))) / x)
      (f' := fun s x => exp (-(s * x)))
      (g := fun x => exp (-(s / 2 * x))) measurableSet_Ioi (half_pos hs0)
      (fun r hr => two_exp_integrable ha (by linarith [(abs_lt.1 hr).1]))
      (fun x hx r _ => ?_) (fun x hx r hr => ?_)
      (exp_integrable (half_pos hs0))
    · have h1 : ∫ x in Ioi (0 : ℝ), exp (-(s * x)) = 1 / s := by
        have := integral_exp_mul_Ioi (neg_lt_zero.2 hs0) 0
        simp only [neg_mul, mul_zero, exp_zero] at this
        rw [this]
        field_simp
      rw [h1] at key
      refine (key.sub (hasDerivAt_log hs0.ne')).congr_deriv ?_
      rw [one_div, sub_self]
    · have hx0 : x ≠ 0 := (show (0 : ℝ) < x from hx).ne'
      have h1 : HasDerivAt (fun s => exp (-(s * x)))
          (exp (-(r * x)) * -(1 * x)) r :=
        ((hasDerivAt_id' r).mul_const x).fun_neg.exp
      refine ((h1.const_sub (exp (-(a * x)))).div_const x).congr_deriv ?_
      field_simp
    · have hx0 : (0 : ℝ) < x := hx
      rw [abs_of_pos (exp_pos _), exp_le_exp, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right (by linarith [(abs_lt.1 hr).1])
        hx0.le
  have hconst : F b - log b = F a - log a := by
    refine (convex_Ioi (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun s => F s - log s)
      (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => ?_) hb ha
    have := (hd y hy).hasFDerivAt.hasFDerivWithinAt (s := Ioi (0 : ℝ))
    rw [this.fderivWithin (isOpen_Ioi.uniqueDiffWithinAt hy)]
    ext
    simp
  have hFa : F a = 0 := by simp [hF]
  rw [log_div hb.ne' ha.ne']
  linarith

/-- **When no row fits: expand in a series.** For `s > 1` the geometric
series `1/(e^x - 1) = e^{-x} + e^{-2x} + …` gives: the integral of
`x^{s-1}/(e^x - 1)` over `(0, ∞)` is `Γ(s)` times the sum of `1/n^s`,
`n ≥ 1`. -/
theorem row_planck {s : ℝ} (hs : 1 < s) :
    ∫ x in Ioi (0 : ℝ), x ^ (s - 1) / (exp x - 1) =
      Gamma s * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ s := by
  have hs0 : 0 < s := by linarith
  have hn : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have hint : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ),
      x ^ (s - 1) * exp (-(((n : ℝ) + 1) * x)) =
        Gamma s * (1 / ((n : ℝ) + 1) ^ s) := fun n => by
    rw [gamma_scaled (hn n) hs0]
    ring
  have hI : ∀ n : ℕ, Integrable
      (fun x : ℝ => x ^ (s - 1) * exp (-(((n : ℝ) + 1) * x)))
      (volume.restrict (Ioi 0)) := fun n => by
    refine (not_imp_comm.1 integral_undef) ?_
    rw [hint n]
    have := Gamma_pos_of_pos hs0
    have := rpow_pos_of_pos (hn n) s
    positivity
  have hsum : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ s := by
    have := (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_rpow.2 hs)
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have hnorm : ∀ n : ℕ, ∫ x in Ioi (0 : ℝ),
      ‖x ^ (s - 1) * exp (-(((n : ℝ) + 1) * x))‖ =
        Gamma s * (1 / ((n : ℝ) + 1) ^ s) := fun n => by
    rw [← hint n]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    rw [Real.norm_eq_abs]
    exact abs_of_pos (mul_pos (rpow_pos_of_pos hx0 _) (exp_pos _))
  have key := integral_tsum_of_summable_integral_norm hI (by
    simp only [hnorm]
    exact hsum.mul_left _)
  simp only [hint, tsum_mul_left] at key
  rw [key]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : (0 : ℝ) < x := hx
  have h1 : exp (-x) < 1 := by simpa using hx0
  have h2 : ∀ n : ℕ, exp (-(((n : ℝ) + 1) * x)) =
      exp (-x) * exp (-x) ^ n := fun n => by
    rw [← exp_natCast_mul, ← exp_add]
    congr 1
    ring
  simp only [h2, tsum_mul_left]
  rw [tsum_geometric_of_lt_one (exp_pos _).le h1, exp_neg, div_eq_mul_inv]
  have h3 : exp x - 1 ≠ 0 := by
    have := add_one_lt_exp hx0.ne'
    linarith
  congr 1
  field_simp

/-- Example: the integral of `x³/(e^x - 1)` over `(0, ∞)`, the one of
black-body radiation, is `6 · π⁴/90 = π⁴/15`. -/
theorem planck_integral :
    ∫ x in Ioi (0 : ℝ), x ^ 3 / (exp x - 1) = π ^ 4 / 15 := by
  have h := row_planck (s := 4) (by norm_num)
  have h4 : Gamma 4 = 6 := by
    rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num,
      Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h5 : ∀ x : ℝ, x ^ ((4 : ℝ) - 1) = x ^ 3 := fun x => by
    rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have h6 : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (4 : ℝ) = π ^ 4 / 90 := by
    have h7 := hasSum_zeta_four
    have h8 := h7.summable.sum_add_tsum_nat_add 1
    rw [h7.tsum_eq] at h8
    simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add,
      Nat.cast_one] at h8
    norm_num at h8
    rw [← h8]
    refine tsum_congr fun n => ?_
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast, one_div]
  simp only [h5] at h
  rw [h, h4, h6]
  ring

/-- **Where the rows of the table converge.** For `a, m > 0`, in the order of
the rows 4, 5, 6, 8, 9, 10: exactly for `p > 0`; `s > 0`; `p, s > 0`;
`α, β > -1`; `s > 0` and `r > -1`; `s > 0` and `r > s/m`. (Row 7 is
`beta_converges`.) -/
theorem rows_converge {a m : ℝ} (ha : 0 < a) (hm : 0 < m)
    (p r s α β : ℝ) :
    (IntegrableOn (fun x => x ^ (p - 1) * exp (-(a * x))) (Ioi 0) ↔
      0 < p) ∧
    (IntegrableOn (fun x => x ^ (s - 1) * exp (-x ^ m)) (Ioi 0) ↔ 0 < s) ∧
    (IntegrableOn (fun x : ℝ => x ^ (s - 1) * log (1 / x) ^ (p - 1))
      (Ioo 0 1) ↔ 0 < p ∧ 0 < s) ∧
    (IntegrableOn (fun θ => sin θ ^ α * cos θ ^ β) (Ioo 0 (π / 2)) ↔
      -1 < α ∧ -1 < β) ∧
    (IntegrableOn (fun x : ℝ => x ^ (s - 1) * (1 - x ^ m) ^ r) (Ioo 0 1) ↔
      0 < s ∧ -1 < r) ∧
    (IntegrableOn (fun x : ℝ => x ^ (s - 1) / (1 + x ^ m) ^ r) (Ioi 0) ↔
      0 < s ∧ s / m < r) := by
  have hc : ∀ {S : Set ℝ} {c : ℝ} {f : ℝ → ℝ}, c ≠ 0 →
      (IntegrableOn (fun x => c * f x) S ↔ IntegrableOn f S) :=
    fun hc => integrable_const_mul_iff hc.isUnit _
  have hB : ∀ p q : ℝ, IntegrableOn
      (fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1)) (Ioo 0 1) ↔
        0 < p ∧ 0 < q := fun p q =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le
      (f := fun x : ℝ => x ^ (p - 1) * (1 - x) ^ (q - 1))
      zero_le_one).symm.trans (beta_converges p q)
  have h4 : ∀ {a : ℝ}, 0 < a →
      (IntegrableOn (fun x => x ^ (p - 1) * exp (-(a * x))) (Ioi 0) ↔
        0 < p) := by
    intro a ha
    have h := integrableOn_Ioi_comp_mul_left_iff
      (fun x => x ^ (p - 1) * exp (-x)) 0 ha
    rw [mul_zero, gamma_converges] at h
    rw [← h, ← hc (rpow_pos_of_pos ha (p - 1)).ne']
    refine integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx' : (0 : ℝ) < x := hx
    rw [mul_rpow ha.le hx'.le]
    ring
  refine ⟨h4 ha, ?_, ?_, ?_, ?_, ?_⟩
  · have h := integrableOn_Ioi_comp_rpow_iff'
      (fun u => u ^ (s / m - 1) * exp (-u)) hm.ne'
    rw [gamma_converges] at h
    have e : 0 < s / m ↔ 0 < s := by
      rw [div_pos_iff_of_pos_right hm]
    rw [← e, ← h]
    refine integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi
    have h2 : 0 < x ^ (m - 1) := rpow_pos_of_pos hx _
    simp only [smul_eq_mul]
    rw [power_step hm s hx]
    field_simp
  · obtain ⟨himg, hinj, hd⟩ := exp_neg_map
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hd hinj
      (fun x => x ^ (s - 1) * log (1 / x) ^ (p - 1))
    rw [himg, integrableOn_congr_fun (exp_neg_integrand p s)
      measurableSet_Ioi] at h
    rw [h]
    constructor
    · intro hi
      have hs : 0 < s := by
        by_contra hs
        refine not_integrableOn_Ioi_rpow (p - 1) (hi.mono'
          (measurable_id.pow_const _).aestronglyMeasurable ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx' : (0 : ℝ) < x := hx
        have hx0 : 0 ≤ x ^ (p - 1) := rpow_nonneg hx'.le _
        rw [Real.norm_eq_abs, abs_of_nonneg hx0]
        refine le_mul_of_one_le_right hx0 (one_le_exp ?_)
        nlinarith
      exact ⟨(h4 hs).1 hi, hs⟩
    · exact fun hi => (h4 hi.2).2 hi.1
  · obtain ⟨himg, hinj, hd⟩ := sin_sq_map
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hd hinj
      (fun x => x ^ ((α + 1) / 2 - 1) * (1 - x) ^ ((β + 1) / 2 - 1))
    rw [himg, hB, integrableOn_congr_fun (sin_sq_integrand _ _)
      measurableSet_Ioo, hc two_ne_zero] at h
    have e1 : 2 * ((α + 1) / 2) - 1 = α := by ring
    have e2 : 2 * ((β + 1) / 2) - 1 = β := by ring
    rw [e1, e2] at h
    rw [← h]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · obtain ⟨himg, hinj, hd⟩ := power_map hm
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo hd hinj
      (fun x => x ^ (s / m - 1) * (1 - x) ^ (r + 1 - 1))
    rw [himg, hB, integrableOn_congr_fun (power_integrand hm r s)
      measurableSet_Ioo, hc hm.ne', div_pos_iff_of_pos_right hm] at h
    rw [← h]
    exact and_congr_right fun _ => neg_lt_iff_pos_add.symm
  · obtain ⟨himg, hinj, hd⟩ := share_map
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hd hinj
      (fun x => x ^ (s / m - 1) * (1 - x) ^ (r - s / m - 1))
    rw [himg, hB, integrableOn_congr_fun (share_integrand _ _)
      measurableSet_Ioi, ← integrableOn_Ioi_comp_rpow_iff _ hm.ne',
      abs_of_pos hm, integrableOn_congr_fun (denominator_integrand hm r s)
        measurableSet_Ioi, hc hm.ne', div_pos_iff_of_pos_right hm,
      sub_pos] at h
    exact h.symm

/-- **Real exponents** in the row with sine and cosine: for all real `α`, `β`
the integral of `sin^α θ cos^β θ` over `[0, π/2]` is
`Β((α + 1)/2, (β + 1)/2)/2`. -/
theorem row_trig_real (α β : ℝ) :
    ∫ θ in 0..π / 2, sin θ ^ α * cos θ ^ β =
      Beta ((α + 1) / 2) ((β + 1) / 2) / 2 := by
  have h := beta_trig ((α + 1) / 2) ((β + 1) / 2)
  have e1 : 2 * ((α + 1) / 2) - 1 = α := by ring
  have e2 : 2 * ((β + 1) / 2) - 1 = β := by ring
  rwa [e1, e2] at h

/-- **One number in four costumes.** Where the exponents are `1/2`, the rows
7 to 10 of the table all give `Β(1/2, 1/2) = π`. -/
theorem pi_costumes :
    ∫ x in (0 : ℝ)..1, 1 / √(x * (1 - x)) = Beta (1 / 2) (1 / 2) ∧
    2 * ∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 2) = Beta (1 / 2) (1 / 2) ∧
    2 * ∫ x in Ioi (0 : ℝ), 1 / (1 + x ^ 2) = Beta (1 / 2) (1 / 2) ∧
    2 * ∫ _θ in (0 : ℝ)..π / 2, (1 : ℝ) = Beta (1 / 2) (1 / 2) ∧
    Beta (1 / 2) (1 / 2) = π := by
  refine ⟨?_, ?_, ?_, ?_, beta_half_half.1⟩
  · unfold Beta
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall ?_)
    intro x hx
    rw [uIoc_of_le zero_le_one] at hx
    have h0 : 0 ≤ x := hx.1.le
    have h1 : 0 ≤ 1 - x := by linarith [hx.2]
    have e : (1 / 2 - 1 : ℝ) = -(1 / 2) := by norm_num
    rw [e, rpow_neg h0, rpow_neg h1, ← sqrt_eq_rpow, ← sqrt_eq_rpow,
      sqrt_mul h0, one_div, mul_inv]
  · have h := row_root two_pos (-(1 / 2)) 1
    have e1 : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
    rw [e1] at h
    have : ∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 2) =
        ∫ x in (0 : ℝ)..1, x ^ ((1 : ℝ) - 1) *
          (1 - x ^ (2 : ℝ)) ^ (-(1 / 2) : ℝ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le zero_le_one] at hx
      have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      simp only [sub_self, rpow_zero, one_mul, rpow_two]
      rw [rpow_neg h1, ← sqrt_eq_rpow, one_div]
    rw [this, h]
    ring
  · have h := row_denominator two_pos 1 1
    have e1 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [e1] at h
    have : ∫ x in Ioi (0 : ℝ), 1 / (1 + x ^ 2) =
        ∫ x in Ioi (0 : ℝ), x ^ ((1 : ℝ) - 1) /
          (1 + x ^ (2 : ℝ)) ^ (1 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [sub_self, rpow_zero, rpow_one, rpow_two]
    rw [this, h]
    ring
  · rw [beta_half_half.1]
    simp
    ring

/-! ## Wallis and Stirling -/

/-- **The recursion of the sines**: the integral `Sₙ` of `sinⁿ x` over
`[0, π/2]` satisfies `S_{n+2} = (n + 1)/(n + 2) Sₙ`, with `S₀ = π/2` and
`S₁ = 1`. -/
theorem sine_powers (n : ℕ) :
    ∫ x in 0..π / 2, sin x ^ (n + 2) =
      (n + 1) / (n + 2) * ∫ x in 0..π / 2, sin x ^ n ∧
    ∫ x in 0..π / 2, sin x ^ 0 = π / 2 ∧
    ∫ x in 0..π / 2, sin x ^ 1 = 1 := by
  refine ⟨?_, by simp, by simp⟩
  rw [integral_sin_pow]
  simp

/-- **Wallis's product**: the product of `(2i/(2i - 1)) (2i/(2i + 1))` for
`i = 1, …, k` tends to `π/2`; it stays between `(2k + 1)/(2k + 2) · π/2` and
`π/2`. -/
theorem wallis :
    Tendsto (fun k : ℕ => ∏ i ∈ Finset.range k,
      ((2 * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3)) : ℝ))
      atTop (𝓝 (π / 2)) ∧
    ∀ k : ℕ, (2 * k + 1) / (2 * k + 2) * (π / 2) ≤ ∏ i ∈ Finset.range k,
        ((2 * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3)) : ℝ) ∧
      ∏ i ∈ Finset.range k,
        ((2 * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3)) : ℝ) ≤
          π / 2 :=
  ⟨tendsto_prod_pi_div_two, fun k => ⟨Wallis.le_W k, Wallis.W_le k⟩⟩

/-- **Stirling, the substitution** `x = n + √n y` in the integral of `n!`,
for `n ≥ 1`: a constant, and the integral of
`(1 + y/√n)ⁿ e^{-√n y}` over `y > -√n`. -/
theorem stirling_substitution {n : ℕ} (hn : 0 < n) :
    (n ! : ℝ) = n ^ n * exp (-n) * √n *
      ∫ y in Ioi (-√n), (1 + y / √n) ^ n * exp (-(√n * y)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hr : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hrr : √(n : ℝ) * √(n : ℝ) = n := mul_self_sqrt hn'.le
  have himg : (fun y : ℝ => n + √n * y) '' Ioi (-√n) = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : -√(n : ℝ) < y := hy
      have := mul_lt_mul_of_pos_left hy' hr
      simp only [mem_Ioi]
      linarith
    · intro hx
      have hx' : (0 : ℝ) < x := hx
      refine ⟨(x - n) / √n, ?_, ?_⟩
      · simp only [mem_Ioi]
        rw [lt_div_iff₀ hr]
        linarith
      · simp only
        field_simp
        ring
  have hinj : InjOn (fun y : ℝ => n + √n * y) (Ioi (-√n)) :=
    fun x _ y _ h => by
      have := add_left_cancel h
      exact mul_left_cancel₀ hr.ne' this
  have hd : ∀ y ∈ Ioi (-√(n : ℝ)), HasDerivWithinAt
      (fun y : ℝ => n + √n * y) (√n) (Ioi (-√n)) y := fun y _ => by
    have := ((hasDerivAt_id' y).const_mul √(n : ℝ)).const_add (n : ℝ)
    rw [mul_one] at this
    exact this.hasDerivWithinAt
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hd hinj (fun x => x ^ n * exp (-x))
  rw [himg, (gamma_factorial n).2] at key
  rw [key, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  simp only [smul_eq_mul]
  have h1 : (n : ℝ) + √n * y = n * (1 + y / √n) := by
    rw [mul_add, mul_one, ← mul_div_assoc]
    congr 1
    rw [eq_div_iff hr.ne']
    linear_combination y * hrr
  have h2 : exp (-((n : ℝ) + √n * y)) = exp (-n) * exp (-(√n * y)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [h2, h1, mul_pow, abs_of_pos hr]
  ring

/-- **Stirling, the limit under the integral sign**: for every `y`,
`(1 + y/√n)ⁿ e^{-√n y}` tends to `e^{-y²/2}`. -/
theorem stirling_integrand (y : ℝ) :
    Tendsto (fun n : ℕ => (1 + y / √n) ^ n * exp (-(√n * y))) atTop
      (𝓝 (exp (-(y ^ 2 / 2)))) := by
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  -- the exponent `n ln (1 + y/√n) - √n y + y²/2` is `O(1/√n)`
  have hE : Tendsto (fun n : ℕ => n * log (1 + y / √n) - √n * y) atTop
      (𝓝 (-(y ^ 2 / 2))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun n : ℕ => 2 * |y| ^ 3 / √(n : ℝ)) ?_
      (tendsto_const_nhds.div_atTop hsq)
    filter_upwards [hsq.eventually_ge_atTop (2 * |y| + 1)] with n hn
    have hr : 0 < √(n : ℝ) := by linarith [abs_nonneg y]
    have hrr : √(n : ℝ) ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
    set r := √(n : ℝ)
    have hu : |-(y / r)| ≤ 1 / 2 := by
      rw [abs_neg, abs_div, abs_of_pos hr, div_le_iff₀ hr]
      linarith
    have h1 := abs_log_sub_add_sum_range_le (x := -(y / r))
      (by linarith) 2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
    norm_num at h1
    have h2 : |y / r| ^ 3 / (1 - |y / r|) ≤ 2 * |y / r| ^ 3 := by
      rw [abs_neg] at hu
      rw [div_le_iff₀ (by linarith)]
      have : 0 ≤ |y / r| ^ 3 := by positivity
      nlinarith
    have h3 := h1.trans h2
    have h4 : n * log (1 + y / r) - r * y - -(y ^ 2 / 2) =
        r ^ 2 * (-(y / r) + (y / r) ^ 2 / 2 + log (1 + y / r)) := by
      rw [← hrr]
      field_simp
      ring
    rw [h4, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg r)]
    calc r ^ 2 * |-(y / r) + (y / r) ^ 2 / 2 + log (1 + y / r)| ≤
          r ^ 2 * (2 * |y / r| ^ 3) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg r)
      _ = 2 * |y| ^ 3 / r := by
          rw [abs_div, abs_of_pos hr]
          field_simp
  refine ((continuous_exp.tendsto _).comp hE).congr' ?_
  filter_upwards [hsq.eventually_ge_atTop (2 * |y| + 1)] with n hn
  have hr : 0 < √(n : ℝ) := by linarith [abs_nonneg y]
  have hpos : 0 < 1 + y / √(n : ℝ) := by
    have h1 : |y / √(n : ℝ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
      linarith
    linarith [(abs_le.1 h1).1]
  simp only [Function.comp]
  rw [sub_eq_add_neg, exp_add, exp_natCast_mul, exp_log hpos]

/-- For `-1 < u ≤ 0`, `ln (1 + u) ≤ u - u²/2`. -/
private theorem log_le_left {u : ℝ} (h1 : -1 < u) (h2 : u ≤ 0) :
    log (1 + u) ≤ u - u ^ 2 / 2 := by
  have hd : ∀ x ∈ Ioc (-1 : ℝ) 0,
      HasDerivAt (fun x => x - x ^ 2 / 2 - log (1 + x))
        (1 - x - 1 / (1 + x)) x := by
    intro x hx
    have hx' : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have a1 := (hasDerivAt_id' x).const_add 1
    have a2 := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).sub
      (a1.log hx')
    refine a2.congr_deriv ?_
    norm_num
  have hanti : AntitoneOn (fun x : ℝ => x - x ^ 2 / 2 - log (1 + x))
      (Ioc (-1) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ioc] at hx
      exact (hd x ⟨hx.1, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc] at hx
      rw [(hd x ⟨hx.1, hx.2.le⟩).deriv]
      have hx' : (0 : ℝ) < 1 + x := by linarith [hx.1]
      have : 1 - x - 1 / (1 + x) = -(x ^ 2 / (1 + x)) := by
        field_simp
        ring
      rw [this]
      have : 0 ≤ x ^ 2 / (1 + x) := by positivity
      linarith
  have h := hanti ⟨h1, h2⟩ (right_mem_Ioc.2 (by norm_num)) h2
  norm_num at h
  linarith

/-- For `u ≥ 0`, `ln (1 + u) ≤ u - u²/(2(1 + u))`. -/
private theorem log_le_right {u : ℝ} (hu : 0 ≤ u) :
    log (1 + u) ≤ u - u ^ 2 / (2 * (1 + u)) := by
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => x - x ^ 2 / (2 * (1 + x)) - log (1 + x))
        (x ^ 2 / (2 * (1 + x) ^ 2)) x := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have hx' : (1 + x : ℝ) ≠ 0 := by linarith
    have a1 := (hasDerivAt_id' x).const_add 1
    have a2 := ((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).fun_div
      (a1.const_mul 2) (mul_ne_zero two_ne_zero hx'))).sub (a1.log hx')
    refine a2.congr_deriv ?_
    norm_num
    field_simp
    ring
  have hmono : MonotoneOn (fun x : ℝ => x - x ^ 2 / (2 * (1 + x)) -
      log (1 + x)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => ?_) fun x hx => ?_
    · rw [interior_Ici] at hx
      exact (hd x (Ioi_subset_Ici_self hx)).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ici] at hx
      rw [(hd x (Ioi_subset_Ici_self hx)).deriv]
      positivity
  have h := hmono self_mem_Ici hu hu
  norm_num at h
  linarith

/-- **Stirling, the bound.** For `n ≥ 1` and `y > -√n` the integrand
`(1 + y/√n)ⁿ e^{-√n y}` is at most `e^{-y²/2}` if `y ≤ 0`, and at most
`e^{(1 - y)/2}` if `y ≥ 0`: bounds that do not depend on `n`. -/
theorem stirling_bound {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : -√n < y) :
    0 ≤ (1 + y / √n) ^ n * exp (-(√n * y)) ∧
    (y ≤ 0 → (1 + y / √n) ^ n * exp (-(√n * y)) ≤ exp (-(y ^ 2 / 2))) ∧
    (0 ≤ y → (1 + y / √n) ^ n * exp (-(√n * y)) ≤ exp ((1 - y) / 2)) := by
  have hr1 : 1 ≤ √(n : ℝ) := one_le_sqrt.2 (Nat.one_le_cast.2 hn)
  have hr : 0 < √(n : ℝ) := by linarith
  have hrr : √(n : ℝ) ^ 2 = n := sq_sqrt (Nat.cast_nonneg n)
  have hu : -1 < y / √(n : ℝ) := by
    rw [lt_div_iff₀ hr]
    linarith
  have hpos : 0 < 1 + y / √(n : ℝ) := by linarith
  have hexp : (1 + y / √(n : ℝ)) ^ n * exp (-(√n * y)) =
      exp (n * log (1 + y / √n) - √n * y) := by
    rw [sub_eq_add_neg, exp_add, exp_natCast_mul, exp_log hpos]
  refine ⟨by positivity, fun h => ?_, fun h => ?_⟩
  · rw [hexp, exp_le_exp]
    have h1 := log_le_left hu (div_nonpos_of_nonpos_of_nonneg h hr.le)
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    have h3 : (n : ℝ) * (y / √n - (y / √n) ^ 2 / 2) =
        √n * y - y ^ 2 / 2 := by
      nth_rw 1 [← hrr]
      field_simp
    linarith
  · rw [hexp, exp_le_exp]
    have hu0 : 0 ≤ y / √(n : ℝ) := by positivity
    have h1 := log_le_right hu0
    have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)
    have h3 : (n : ℝ) * (y / √n - (y / √n) ^ 2 / (2 * (1 + y / √n))) =
        √n * y - y ^ 2 / (2 * (1 + y / √n)) := by
      nth_rw 1 [← hrr]
      field_simp
    have h4 : y / √(n : ℝ) ≤ y := div_le_self h hr1
    have h5 : (y - 1) / 2 ≤ y ^ 2 / (2 * (1 + y / √n)) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      nlinarith
    linarith

/-- **Stirling, the limit of the integral**: by the common bound the limit
goes under the integral sign, and the Gaussian integral gives `√(2π)`. With
`stirling_substitution` this is a proof of Stirling's formula. -/
theorem stirling_limit :
    Tendsto (fun n : ℕ => ∫ y in Ioi (-√(n : ℝ)),
      (1 + y / √n) ^ n * exp (-(√n * y))) atTop (𝓝 √(2 * π)) := by
  have hG : ∫ y : ℝ, exp (-(y ^ 2 / 2)) = √(2 * π) := by
    have h := gauss_scaled (a := 1 / 2) (by norm_num)
    rw [show π / (1 / 2) = 2 * π by ring] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    ring_nf
  rw [← hG]
  simp_rw [← integral_indicator (measurableSet_Ioi)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => exp (-(y ^ 2 / 2)) +
      (Ioi (0 : ℝ)).indicator (fun y => exp ((1 - y) / 2)) y)
    (Eventually.of_forall fun n => ?_) ?_ ?_ ?_
  · refine AEStronglyMeasurable.indicator ?_ measurableSet_Ioi
    have : Continuous fun y : ℝ =>
        (1 + y / √(n : ℝ)) ^ n * exp (-(√n * y)) := by fun_prop
    exact this.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with n hn
    refine Eventually.of_forall fun y => ?_
    by_cases hy : -√(n : ℝ) < y
    · obtain ⟨h1, h2, h3⟩ := stirling_bound hn hy
      rw [indicator_of_mem (show y ∈ Ioi (-√(n : ℝ)) from hy),
        Real.norm_eq_abs, abs_of_nonneg h1]
      by_cases h0 : y ≤ 0
      · rw [indicator_of_notMem (by simpa using h0), add_zero]
        exact h2 h0
      · push Not at h0
        rw [indicator_of_mem (show y ∈ Ioi (0 : ℝ) from h0)]
        have := h3 h0.le
        have h4 := exp_pos (-(y ^ 2 / 2))
        linarith
    · rw [indicator_of_notMem (by simpa using hy), norm_zero]
      refine add_nonneg (exp_pos _).le (indicator_nonneg
        (fun _ _ => (exp_pos _).le) _)
  · refine Integrable.add ?_ ?_
    · refine (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).congr
        (Eventually.of_forall fun y => ?_)
      exact congrArg exp (by ring)
    · refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioi
      have h := (exp_neg_integrableOn_Ioi 0 (b := 1 / 2)
        (by norm_num)).const_mul (exp (1 / 2))
      refine h.congr (Eventually.of_forall fun y => ?_)
      simp only
      rw [← exp_add]
      ring_nf
  · refine Eventually.of_forall fun y => ?_
    refine (stirling_integrand y).congr' ?_
    have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hsq.eventually_gt_atTop (-y)] with n hn
    rw [indicator_of_mem (show y ∈ Ioi (-√(n : ℝ)) by
      rw [mem_Ioi]; linarith)]

/-- **Stirling's formula**: `n!/(√(2πn) (n/e)ⁿ)` tends to `1`, and the
approximation is never too large. -/
theorem stirling :
    Tendsto (fun n : ℕ => (n ! : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n))
      atTop (𝓝 1) ∧
    ∀ n : ℕ, √(2 * π * n) * (n / exp 1) ^ n ≤ n ! := by
  refine ⟨?_, Stirling.le_factorial_stirling⟩
  have h := Stirling.factorial_isEquivalent_stirling
  have h1 : (fun n : ℕ => √(2 * n * π) * (n / exp 1) ^ n) =
      fun n : ℕ => √(2 * π * n) * (n / exp 1) ^ n := by
    funext n
    rw [show 2 * (n : ℝ) * π = 2 * π * n by ring]
  rw [h1] at h
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).1 h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : 0 < √(2 * π * n) * (n / exp 1) ^ n := by positivity
  exact this.ne'

/-- **The error of Stirling's formula.** For `n ≥ 1` the quotient of `n!` and
`√(2πn) (n/e)ⁿ` lies between `1` and `e^{1/(12n)}`. -/
theorem stirling_error {n : ℕ} (hn : 0 < n) :
    1 ≤ (n ! : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n) ∧
      (n ! : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n) ≤ exp (1 / (12 * n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpos : 0 < √(2 * π * n) * (n / exp 1) ^ n := by positivity
  refine ⟨(one_le_div hpos).2 (Stirling.le_factorial_stirling n), ?_⟩
  -- the steps of the logarithm add up to at most `1/(12n)`
  have hstep : ∀ m : ℕ, log (Stirling.stirlingSeq n) -
      log (Stirling.stirlingSeq (n + m)) ≤ 1 / (12 * n) := by
    have hsharp : ∀ m : ℕ, log (Stirling.stirlingSeq n) -
        log (Stirling.stirlingSeq (n + m)) ≤
          1 / (12 * n) - 1 / (12 * ((n : ℝ) + m)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 := Stirling.log_stirlingSeq_sdiff_le (n + m)
        push_cast at h1 ⊢
        rw [← add_assoc]
        have h2 : 1 / (12 * ((n : ℝ) + m) * (n + m + 1)) =
            1 / (12 * ((n : ℝ) + m)) - 1 / (12 * ((n : ℝ) + m + 1)) := by
          field_simp
          ring
        rw [h2] at h1
        rw [← add_assoc]
        linarith
    intro m
    refine (hsharp m).trans ?_
    have : 0 ≤ 1 / (12 * ((n : ℝ) + m)) := by positivity
    linarith
  have hlim : Tendsto (fun m : ℕ => log (Stirling.stirlingSeq n) -
      log (Stirling.stirlingSeq (n + m))) atTop
      (𝓝 (log (Stirling.stirlingSeq n) - log √π)) := by
    have h1 : Tendsto (fun m : ℕ => Stirling.stirlingSeq (n + m)) atTop
        (𝓝 √π) := by
      have := (tendsto_add_atTop_iff_nat n).2
        Stirling.tendsto_stirlingSeq_sqrt_pi
      simpa only [add_comm] using this
    exact (h1.log (sqrt_pos.2 pi_pos).ne').const_sub _
  have h2 := le_of_tendsto hlim (Eventually.of_forall hstep)
  have hs : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact Stirling.stirlingSeq'_pos m
  have h3 : (n ! : ℝ) / (√(2 * π * n) * (n / exp 1) ^ n) =
      Stirling.stirlingSeq n / √π := by
    rw [Stirling.stirlingSeq, show 2 * π * (n : ℝ) = 2 * n * π by ring,
      sqrt_mul (by positivity)]
    field_simp
  rw [h3, ← log_le_iff_le_exp (by positivity),
    log_div hs.ne' (sqrt_pos.2 pi_pos).ne']
  exact h2

/-- **Worked example**: `10! = 3628800`; the approximation is between
`3598695` and `3598696`. -/
theorem stirling_ten :
    10 ! = 3628800 ∧ 3598695 < √(2 * π * 10) * (10 / exp 1) ^ 10 ∧
      √(2 * π * 10) * (10 / exp 1) ^ 10 < 3598696 := by
  refine ⟨by norm_num [Nat.factorial], ?_, ?_⟩
  · have h1 : (7.9266545 : ℝ) < √(2 * π * 10) := by
      refine lt_sqrt_of_sq_lt ?_
      have := pi_gt_d20
      norm_num at this ⊢
      linarith
    have h2 : (453999.297 : ℝ) < (10 / exp 1) ^ 10 := by
      have h3 : (10 / 2.7182818286 : ℝ) < 10 / exp 1 :=
        div_lt_div_of_pos_left (by norm_num) (exp_pos 1) exp_one_lt_d9
      have h4 := pow_lt_pow_left₀ h3 (by norm_num) (n := 10) (by norm_num)
      refine lt_trans ?_ h4
      norm_num
    calc (3598695 : ℝ) < 7.9266545 * 453999.297 := by norm_num
      _ < √(2 * π * 10) * (10 / exp 1) ^ 10 :=
          mul_lt_mul h1 h2.le (by norm_num) (by positivity)
  · have h1 : √(2 * π * 10) < (7.926655 : ℝ) := by
      refine (sqrt_lt' (by norm_num)).2 ?_
      have := pi_lt_d20
      norm_num at this ⊢
      linarith
    have h2 : (10 / exp 1) ^ 10 < (453999.302 : ℝ) := by
      have h3 : 10 / exp 1 < (10 / 2.7182818283 : ℝ) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) exp_one_gt_d9
      have h4 := pow_lt_pow_left₀ h3 (by positivity) (n := 10) (by norm_num)
      refine h4.trans ?_
      norm_num
    calc √(2 * π * 10) * (10 / exp 1) ^ 10 < 7.926655 * 453999.302 :=
          mul_lt_mul h1 h2.le (by positivity) (by norm_num)
      _ < 3598696 := by norm_num

/-- **A coin.** The probability `C(2n, n)/4ⁿ` of exactly `n` heads in `2n`
tosses, divided by `1/√(πn)`, tends to `1`: by Stirling's formula. -/
theorem coin_half :
    Tendsto (fun n : ℕ => (Nat.centralBinom n : ℝ) / 4 ^ n /
      (1 / √(π * n))) atTop (𝓝 1) := by
  have h1 := stirling.1
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  have h3 := (h1.comp h2).div (h1.pow 2) (by norm_num)
  simp only [one_pow, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hfac : (n ! : ℝ) ≠ 0 := by positivity
  have hcb : (Nat.centralBinom n : ℝ) = ((2 * n)! : ℝ) / (n ! : ℝ) ^ 2 := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.cast_choose ℝ (by omega),
      show 2 * n - n = n by omega, sq]
  have hs1 : √(2 * π * ((2 * n : ℕ) : ℝ)) = 2 * √(π * n) := by
    rw [show 2 * π * ((2 * n : ℕ) : ℝ) = 2 ^ 2 * (π * n) by
      push_cast; ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  have hs2 : √(2 * π * n) ^ 2 = 2 * (π * n) := by
    rw [sq_sqrt (by positivity)]
    ring
  have hs3 : √(π * n) ^ 2 = π * n := sq_sqrt (by positivity)
  have hs0 : 0 < √(π * n) := sqrt_pos.2 (by positivity)
  have he : (((2 * n : ℕ) : ℝ) / exp 1) ^ (2 * n) =
      4 ^ n * ((n / exp 1) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm n 2, pow_mul, pow_mul, ← mul_pow]
    congr 1
    push_cast
    ring
  simp only [Function.comp, Pi.div_apply]
  rw [hcb, hs1, he, div_pow (n ! : ℝ) (√(2 * π * n) * (n / exp 1) ^ n) 2,
    mul_pow (√(2 * π * n)), hs2]
  have hb : 0 < (n / exp 1) ^ n := by positivity
  generalize (n / exp 1) ^ n = B at hb ⊢
  field_simp
  exact hs3.symm

/-- **Numbers**: for `100` tosses the probability is `0.0796`, and
`1/√(50π) = 1/(5 √(2π))`, the height of the normal density with `σ = 5`, is
`0.0798`, each within `0.00005`. -/
theorem coin_hundred :
    |(Nat.centralBinom 50 : ℝ) / 4 ^ 50 - 0.0796| < 5e-5 ∧
      1 / √(π * 50) = 1 / (5 * √(2 * π)) ∧
      |1 / √(π * 50) - 0.0798| < 5e-5 := by
  refine ⟨?_, ?_, ?_⟩
  · have : Nat.centralBinom 50 = 100891344545564193334812497256 := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      decide +kernel
    rw [this, abs_lt]
    norm_num
  · rw [show π * 50 = 5 ^ 2 * (2 * π) by ring, sqrt_mul (by norm_num),
      sqrt_sq (by norm_num)]
  · have h1 : (12.53 : ℝ) < √(π * 50) := by
      refine lt_sqrt_of_sq_lt ?_
      have := pi_gt_d6
      norm_num at this ⊢
      linarith
    have h2 : √(π * 50) < (12.536 : ℝ) := by
      refine (sqrt_lt' (by norm_num)).2 ?_
      have := pi_lt_d6
      norm_num at this ⊢
      linarith
    have h0 : 0 < √(π * 50) := by linarith
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ h0]
      norm_num at h2 ⊢
      linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ h0]
      norm_num at h1 ⊢
      linarith

/-! ## The unit ball -/

/-- `ω n = π^{n/2}/Γ(n/2 + 1)`: the volume of the unit ball in dimension
`n`, by `ball_volume`. -/
noncomputable def ω (n : ℕ) : ℝ := π ^ ((n : ℝ) / 2) / Gamma ((n : ℝ) / 2 + 1)

/-- **The step by two dimensions**: `ω (n + 2) = 2π/(n + 2) · ω n`. -/
theorem ball_step (n : ℕ) : ω (n + 2) = 2 * π / (n + 2) * ω n := by
  have h1 : ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 := by
    push_cast
    ring
  have h2 : 0 < Gamma ((n : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
  rw [ω, ω, h1, Gamma_add_one (by positivity), rpow_add_one pi_pos.ne']
  field_simp

/-- **The product and the shells.** For `n ≥ 1` the integral of `e^{-‖x‖²}`
over `ℝⁿ` is `(√π)ⁿ`, a product of `n` Gaussian integrals; and by shells it
is the volume of the unit ball times the integral of `n r^{n-1} e^{-r²}`,
which is `Γ(n/2 + 1)`. -/
theorem ball_shells {n : ℕ} (hn : 0 < n) :
    ∫ x : EuclideanSpace ℝ (Fin n), exp (-‖x‖ ^ 2) = √π ^ n ∧
    ∫ x : EuclideanSpace ℝ (Fin n), exp (-‖x‖ ^ 2) =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
        ∫ r in Ioi (0 : ℝ), n * r ^ (n - 1) * exp (-r ^ 2) ∧
    ∫ r in Ioi (0 : ℝ), n * r ^ (n - 1) * exp (-r ^ 2) =
      Gamma ((n : ℝ) / 2 + 1) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  refine ⟨?_, ?_, ?_⟩
  · rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
    have h1 : ∀ x : Fin n → ℝ, exp (-‖WithLp.toLp 2 x‖ ^ 2) =
        ∏ i, exp (-x i ^ 2) := fun x => by
      rw [EuclideanSpace.real_norm_sq_eq, ← exp_sum, Finset.sum_neg_distrib]
    simp only [h1]
    rw [integral_fintype_prod_volume_eq_prod
      (f := fun (_ : Fin n) (t : ℝ) => exp (-t ^ 2))]
    simp [gauss_line]
  · have h := integral_fun_norm_addHaar
      (volume : Measure (EuclideanSpace ℝ (Fin n))) fun r => exp (-r ^ 2)
    rw [h, finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
    simp only [mul_assoc, smul_eq_mul]
    rw [integral_const_mul]
    ring
  · have h := gamma_power (a := 1) (m := 2) (s := n - 1) one_pos two_pos
      (by linarith)
    have h1 : ∀ r ∈ Ioi (0 : ℝ), r ^ ((n : ℝ) - 1) *
        exp (-(1 * r ^ (2 : ℝ))) = r ^ (n - 1) * exp (-r ^ 2) := by
      intro r _
      rw [one_mul, rpow_two, ← rpow_natCast r (n - 1), Nat.cast_sub hn,
        Nat.cast_one]
    rw [setIntegral_congr_fun measurableSet_Ioi h1] at h
    simp only [mul_assoc]
    rw [integral_const_mul, h, one_rpow, sub_add_cancel,
      Gamma_add_one (by positivity)]
    ring

/-- **The volume of the unit ball** of `ℝⁿ`, `n ≥ 1`, is
`π^{n/2}/Γ(n/2 + 1)`. -/
theorem ball_volume {n : ℕ} (hn : 0 < n) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ω n := by
  obtain ⟨h1, h2, h3⟩ := ball_shells hn
  have h4 : 0 < Gamma ((n : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
  rw [h2, h3] at h1
  rw [ω, eq_div_iff h4.ne', h1, sqrt_eq_rpow, ← rpow_natCast,
    ← rpow_mul pi_pos.le]
  congr 1
  ring

/-- **Eight values**: `2, π, 4π/3, π²/2, 8π²/15, π³/6, 16π³/105, π⁴/24`. -/
theorem ball_values :
    ω 0 = 1 ∧ ω 1 = 2 ∧ ω 2 = π ∧ ω 3 = 4 * π / 3 ∧ ω 4 = π ^ 2 / 2 ∧
      ω 5 = 8 * π ^ 2 / 15 ∧ ω 6 = π ^ 3 / 6 ∧ ω 7 = 16 * π ^ 3 / 105 ∧
      ω 8 = π ^ 4 / 24 := by
  have h0 : ω 0 = 1 := by simp [ω]
  have h1 : ω 1 = 2 := by
    have h : Gamma (((1 : ℕ) : ℝ) / 2 + 1) = √π / 2 := by
      rw [← gamma_half_integer.2.1]
      norm_num
    have hp : 0 < √π := sqrt_pos.2 pi_pos
    rw [ω, h, Nat.cast_one, ← sqrt_eq_rpow]
    field_simp
  have h2 : ω 2 = π := by
    have := ball_step 0
    norm_num [h0] at this
    exact this
  have h3 : ω 3 = 4 * π / 3 := by
    have := ball_step 1
    norm_num [h1] at this
    rw [this]
    ring
  have h4 : ω 4 = π ^ 2 / 2 := by
    have := ball_step 2
    norm_num [h2] at this
    rw [this]
    ring
  have h5 : ω 5 = 8 * π ^ 2 / 15 := by
    have := ball_step 3
    norm_num [h3] at this
    rw [this]
    ring
  have h6 : ω 6 = π ^ 3 / 6 := by
    have := ball_step 4
    norm_num [h4] at this
    rw [this]
    ring
  have h7 : ω 7 = 16 * π ^ 3 / 105 := by
    have := ball_step 5
    norm_num [h5] at this
    rw [this]
    ring
  have h8 : ω 8 = π ^ 4 / 24 := by
    have := ball_step 6
    norm_num [h6] at this
    rw [this]
    ring
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **The same in decimals**: `3.14159`, `4.18879`, `4.93480`, `5.26379`,
`5.16771`, `4.72477`, `4.05871` for `n = 2, …, 8`, each within `10⁻⁵`. -/
theorem ball_decimals :
    |ω 2 - 3.14159| < 1e-5 ∧ |ω 3 - 4.18879| < 1e-5 ∧
      |ω 4 - 4.93480| < 1e-5 ∧ |ω 5 - 5.26379| < 1e-5 ∧
      |ω 6 - 5.16771| < 1e-5 ∧ |ω 7 - 4.72477| < 1e-5 ∧
      |ω 8 - 4.05871| < 1e-5 := by
  obtain ⟨-, -, h2, h3, h4, h5, h6, h7, h8⟩ := ball_values
  have a1 : (3.14159265 : ℝ) < π := lt_trans (by norm_num) pi_gt_d20
  have a2 : π < (3.14159266 : ℝ) := lt_trans pi_lt_d20 (by norm_num)
  have p2 := pow_lt_pow_left₀ a1 (by norm_num) (n := 2) (by norm_num)
  have q2 := pow_lt_pow_left₀ a2 pi_pos.le (n := 2) (by norm_num)
  have p3 := pow_lt_pow_left₀ a1 (by norm_num) (n := 3) (by norm_num)
  have q3 := pow_lt_pow_left₀ a2 pi_pos.le (n := 3) (by norm_num)
  have p4 := pow_lt_pow_left₀ a1 (by norm_num) (n := 4) (by norm_num)
  have q4 := pow_lt_pow_left₀ a2 pi_pos.le (n := 4) (by norm_num)
  rw [h2, h3, h4, h5, h6, h7, h8]
  simp only [abs_lt]
  norm_num at p2 q2 p3 q3 p4 q4 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩⟩ <;> linarith

private theorem ball_pos (n : ℕ) : 0 < ω n :=
  div_pos (rpow_pos_of_pos pi_pos _) (Gamma_pos_of_pos (by positivity))

/-- **The largest ball is in dimension `5`**: `ω n < ω 5` for every other
`n`. From `n = 5` on, each step by two dimensions multiplies by
`2π/(n + 2) < 1`. -/
theorem ball_largest (n : ℕ) (hn : n ≠ 5) : ω n < ω 5 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -, -⟩ := ball_values
  have hp1 := pi_gt_d2
  have hp2 := pi_lt_d2
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 7 with h | h
    · interval_cases n
      · rw [h0, h5]
        nlinarith
      · rw [h1, h5]
        nlinarith
      · rw [h2, h5]
        nlinarith
      · rw [h3, h5]
        nlinarith
      · rw [h4, h5]
        nlinarith
      · exact absurd rfl hn
      · rw [h6, h5]
        nlinarith [mul_pos (mul_pos pi_pos pi_pos) (sub_pos.2 hp2)]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : ω m ≤ ω 5 := by
        rcases eq_or_ne m 5 with rfl | hm5
        · exact le_rfl
        · exact (ih m (by omega) hm5).le
      have hm5 : (5 : ℝ) ≤ m := by exact_mod_cast (by omega : 5 ≤ m)
      have hs : 2 * π / ((m : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      rw [ball_step]
      calc 2 * π / ((m : ℝ) + 2) * ω m < 1 * ω m :=
            mul_lt_mul_of_pos_right hs (ball_pos m)
        _ ≤ ω 5 := by rwa [one_mul]

/-- `ω n ≤ 2 π^k/k!` with `k = ⌊n/2⌋`. -/
private theorem ball_le (k : ℕ) :
    ω (2 * k) ≤ 2 * (π ^ k / k !) ∧ ω (2 * k + 1) ≤ 2 * (π ^ k / k !) := by
  induction k with
  | zero =>
    obtain ⟨h0, h1, -⟩ := ball_values
    simp [h0, h1]
  | succ k ih =>
    have e : (2 : ℝ) * (π ^ (k + 1) / (k + 1)!) =
        π / (k + 1) * (2 * (π ^ k / k !)) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      field_simp
    have hk : (0 : ℝ) < π / (k + 1) := by positivity
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, ball_step, e]
      have : 2 * π / (((2 * k : ℕ) : ℝ) + 2) = π / (k + 1) := by
        push_cast
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left ih.1 hk.le
    · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, ball_step, e]
      have : 2 * π / (((2 * k + 1 : ℕ) : ℝ) + 2) ≤ π / (k + 1) := by
        push_cast
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pi_pos]
      exact mul_le_mul this ih.2 (ball_pos _).le hk.le

/-- **The volume disappears**: `ω n` tends to `0` as `n → ∞`. -/
theorem ball_vanishes : Tendsto ω atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => 2 * (π ^ k / k !)) atTop (𝓝 0) := by
    have := (FloorSemiring.tendsto_pow_div_factorial_atTop π).const_mul 2
    rwa [mul_zero] at this
  refine squeeze_zero (fun n => (ball_pos n).le) (fun n => ?_)
    (h1.comp (Nat.tendsto_div_const_atTop two_ne_zero))
  simp only [Function.comp]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega]
    exact (ball_le k).1
  · rw [show (2 * k + 1) / 2 = k by omega]
    exact (ball_le k).2

/-- **The rind of a ball.** For `n ≥ 1` a ball of the radius `r ≥ 0` has the
volume `ω n rⁿ`. So the outer tenth of the radius of the unit ball holds the
part `1 - 0.9ⁿ` of the volume: `0.271` for `n = 3`, and between `0.651` and
`0.652` for `n = 10`. -/
theorem ball_rind {n : ℕ} (hn : 0 < n) :
    (∀ r : ℝ, 0 ≤ r → volume.real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) = ω n * r ^ n) ∧
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) -
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (9 / 10)) =
        (1 - (9 / 10) ^ n) * ω n ∧
    1 - (9 / 10 : ℝ) ^ 3 = 0.271 ∧
    (0.651 : ℝ) < 1 - (9 / 10) ^ 10 ∧ 1 - (9 / 10 : ℝ) ^ 10 < 0.652 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hr : ∀ r : ℝ, 0 ≤ r → volume.real
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) = ω n * r ^ n := by
    intro r hr
    have h := Measure.addHaar_ball (volume :
      Measure (EuclideanSpace ℝ (Fin n))) (0 : EuclideanSpace ℝ (Fin n)) hr
    rw [finrank_euclideanSpace_fin] at h
    rw [measureReal_def, h, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def,
      ball_volume hn, mul_comm]
  refine ⟨hr, ?_, by norm_num, by norm_num, by norm_num⟩
  rw [hr 1 zero_le_one, hr (9 / 10) (by norm_num)]
  ring

/-! ## The pendulum from 90° -/

/-- **The energy.** Let `θ' = v` and `v' = -k sin θ` (`k = g/l`), and let the
pendulum be let go at `θ = π/2` with the velocity `0`. Then
`v² = 2k cos θ` at every time. -/
theorem pendulum_energy {θ v : ℝ → ℝ} {k : ℝ}
    (hθ : ∀ t, HasDerivAt θ (v t) t)
    (hv : ∀ t, HasDerivAt v (-(k * sin (θ t))) t)
    (h0 : θ 0 = π / 2) (h1 : v 0 = 0) (t : ℝ) :
    v t ^ 2 = 2 * k * cos (θ t) := by
  have hd : ∀ s, HasDerivAt (fun s => v s ^ 2 - 2 * k * cos (θ s)) 0 s := by
    intro s
    refine (((hv s).fun_pow 2).sub
      (((hθ s).cos).const_mul (2 * k))).congr_deriv ?_
    norm_num
    ring
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [h0, h1, cos_pi_div_two] at h
  linarith

/-- As long as the angle is positive, the velocity and the angle decrease. -/
private theorem pendulum_down {θ v : ℝ → ℝ} {k τ : ℝ} (hk : 0 < k)
    (hτ : 0 < τ) (hθ : ∀ t, HasDerivAt θ (v t) t)
    (hv : ∀ t, HasDerivAt v (-(k * sin (θ t))) t)
    (h0 : θ 0 = π / 2) (h1 : v 0 = 0) (hpos : ∀ t ∈ Ioo 0 τ, 0 < θ t) :
    StrictAntiOn v (Icc 0 τ) ∧ (∀ t ∈ Ioc 0 τ, v t < 0) ∧
      StrictAntiOn θ (Icc 0 τ) := by
  have hE := pendulum_energy hθ hv h0 h1
  have hθc : Continuous θ :=
    continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  have hcos : ∀ t, 0 ≤ cos (θ t) := fun t => by
    have h2 := hE t
    by_contra hneg
    push Not at hneg
    nlinarith [sq_nonneg (v t), mul_pos hk (neg_pos.2 hneg)]
  -- the angle never exceeds `π/2`
  have hle : ∀ t ∈ Ico 0 τ, θ t ≤ π / 2 := by
    intro t ht
    by_contra hgt
    push Not at hgt
    have hmid : ∃ y, π / 2 < y ∧ y < θ t ∧ y < π :=
      ⟨min ((π / 2 + θ t) / 2) (3 * π / 4), lt_min (by linarith)
        (by linarith [pi_pos]), (min_le_left _ _).trans_lt (by linarith),
        (min_le_right _ _).trans_lt (by linarith [pi_pos])⟩
    obtain ⟨y, hy1, hy2, hy3⟩ := hmid
    have := intermediate_value_Icc ht.1 hθc.continuousOn
      (show y ∈ Icc (θ 0) (θ t) from ⟨by rw [h0]; exact hy1.le, hy2.le⟩)
    obtain ⟨s, -, hs⟩ := this
    have h2 := hcos s
    rw [hs] at h2
    have h3 := cos_neg_of_pi_div_two_lt_of_lt hy1 (by linarith [pi_pos])
    linarith
  have hsin : ∀ t ∈ Ioo 0 τ, 0 < sin (θ t) := fun t ht =>
    sin_pos_of_pos_of_lt_pi (hpos t ht)
      (by linarith [hle t ⟨ht.1.le, ht.2⟩, pi_pos])
  have hvanti : StrictAntiOn v (Icc 0 τ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 τ)
      (continuous_iff_continuousAt.2
        fun t => (hv t).continuousAt).continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hv t).deriv]
    have := mul_pos hk (hsin t ht)
    linarith
  have hvneg : ∀ t ∈ Ioc 0 τ, v t < 0 := fun t ht => by
    have := hvanti (left_mem_Icc.2 hτ.le) ⟨ht.1.le, ht.2⟩ ht.1
    rwa [h1] at this
  refine ⟨hvanti, hvneg, ?_⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 τ) hθc.continuousOn
    fun t ht => ?_
  rw [interior_Icc] at ht
  rw [(hθ t).deriv]
  exact hvneg t ⟨ht.1, ht.2.le⟩

/-- **The time of the fall.** If the pendulum of `pendulum_energy` reaches
the lowest point `θ = 0` for the first time at the time `τ`, then `τ` is the
integral of `1/√(2k cos α)` over `[0, π/2]`. -/
theorem pendulum_fall {θ v : ℝ → ℝ} {k τ : ℝ} (hk : 0 < k) (hτ : 0 < τ)
    (hθ : ∀ t, HasDerivAt θ (v t) t)
    (hv : ∀ t, HasDerivAt v (-(k * sin (θ t))) t)
    (h0 : θ 0 = π / 2) (h1 : v 0 = 0) (hend : θ τ = 0)
    (hpos : ∀ t ∈ Ioo 0 τ, 0 < θ t) :
    τ = ∫ α in 0..π / 2, 1 / √(2 * k * cos α) := by
  have hE := pendulum_energy hθ hv h0 h1
  have hθc : Continuous θ :=
    continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  obtain ⟨-, hvneg, hθanti⟩ := pendulum_down hk hτ hθ hv h0 h1 hpos
  have himg : θ '' Ioo 0 τ = Ioo 0 (π / 2) := by
    ext α
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨hpos t ht, ?_⟩
      have := hθanti (left_mem_Icc.2 hτ.le) ⟨ht.1.le, ht.2.le⟩ ht.1
      rwa [h0] at this
    · intro hα
      have := intermediate_value_Icc' hτ.le hθc.continuousOn
        (show α ∈ Icc (θ τ) (θ 0) by
          rw [h0, hend]
          exact ⟨hα.1.le, hα.2.le⟩)
      obtain ⟨t, ht, rfl⟩ := this
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
      · rintro rfl
        rw [h0] at hα
        exact lt_irrefl _ hα.2
      · rintro rfl
        rw [hend] at hα
        exact lt_irrefl _ hα.1
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ => (hθ t).hasDerivWithinAt)
    (hθanti.injOn.mono Ioo_subset_Icc_self)
    (fun α => 1 / √(2 * k * cos α))
  rw [himg] at key
  rw [intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, key]
  have hone : ∀ t ∈ Ioo 0 τ,
      |v t| • (1 / √(2 * k * cos (θ t))) = (1 : ℝ) := fun t ht => by
    have h2 := hvneg t ⟨ht.1, ht.2.le⟩
    rw [← hE t, sqrt_sq_eq_abs, smul_eq_mul]
    exact mul_one_div_cancel (abs_pos.2 h2.ne).ne'
  rw [setIntegral_congr_fun measurableSet_Ioo hone]
  simp [hτ.le]

/-- The pendulum does reach the lowest point, and there is a first time. -/
private theorem pendulum_reaches {θ v : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hθ : ∀ t, HasDerivAt θ (v t) t)
    (hv : ∀ t, HasDerivAt v (-(k * sin (θ t))) t)
    (h0 : θ 0 = π / 2) (h1 : v 0 = 0) :
    ∃ τ, 0 < τ ∧ θ τ = 0 ∧ ∀ t ∈ Ioo 0 τ, 0 < θ t := by
  have hθc : Continuous θ :=
    continuous_iff_continuousAt.2 fun t => (hθ t).continuousAt
  have hex : ∃ t, 0 < t ∧ θ t ≤ 0 := by
    by_contra hno
    push Not at hno
    have hd := fun τ (hτ : 0 < τ) =>
      pendulum_down hk hτ hθ hv h0 h1 fun t ht => hno t ht.1
    have hv1 : v 1 < 0 := (hd 1 one_pos).2.1 1 ⟨one_pos, le_rfl⟩
    have hT : 1 < 1 + θ 1 / -v 1 :=
      lt_add_of_pos_right 1 (div_pos (hno 1 one_pos) (neg_pos.2 hv1))
    obtain ⟨c, hc, hs⟩ := exists_hasDerivAt_eq_slope θ v hT
      hθc.continuousOn fun s _ => hθ s
    have hc1 : v c < v 1 := (hd c (by linarith [hc.1])).1
      ⟨zero_le_one, hc.1.le⟩ ⟨by linarith [hc.1], le_rfl⟩ hc.1
    have hpos := hno _ (zero_lt_one.trans hT)
    rw [eq_div_iff (by linarith)] at hs
    have h2 : v c * (θ 1 / -v 1) < v 1 * (θ 1 / -v 1) :=
      mul_lt_mul_of_pos_right hc1 (by linarith)
    have h3 : v 1 * (θ 1 / -v 1) = -θ 1 := by
      have := hv1.ne
      field_simp
    rw [add_sub_cancel_left] at hs
    linarith
  obtain ⟨b, hb, hb0⟩ := hex
  have hA : IsClosed {t | 0 ≤ t ∧ θ t ≤ 0} :=
    isClosed_Ici.inter (isClosed_Iic.preimage hθc)
  have hbdd : BddBelow {t | 0 ≤ t ∧ θ t ≤ 0} := ⟨0, fun t ht => ht.1⟩
  obtain ⟨hτ0, hτ1⟩ := hA.csInf_mem ⟨b, hb.le, hb0⟩ hbdd
  set τ := sInf {t | 0 ≤ t ∧ θ t ≤ 0} with hτdef
  have hτ : 0 < τ := by
    refine lt_of_le_of_ne hτ0 fun h => ?_
    rw [← h, h0] at hτ1
    linarith [pi_pos]
  have hpos : ∀ t ∈ Ico 0 τ, 0 < θ t := fun t ht => by
    by_contra hneg
    exact absurd (csInf_le hbdd ⟨ht.1, not_lt.1 hneg⟩) (not_le.2 ht.2)
  refine ⟨τ, hτ, ?_, fun t ht => hpos t ⟨ht.1.le, ht.2⟩⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hτ.le hθc.continuousOn
    (show (0 : ℝ) ∈ Icc (θ τ) (θ 0) from ⟨hτ1, by rw [h0]; positivity⟩)
  rcases hs.2.eq_or_lt with h | h
  · rwa [h] at hs0
  · exact absurd hs0 (hpos s ⟨hs.1, h⟩).ne'

/-- One state, angle and velocity, decides the whole motion. -/
private theorem pendulum_unique {θ v η w : ℝ → ℝ} {k s : ℝ}
    (hθ : ∀ t, HasDerivAt θ (v t) t)
    (hv : ∀ t, HasDerivAt v (-(k * sin (θ t))) t)
    (hη : ∀ t, HasDerivAt η (w t) t)
    (hw : ∀ t, HasDerivAt w (-(k * sin (η t))) t)
    (h1 : θ s = η s) (h2 : v s = w s) (t : ℝ) : θ t = η t := by
  have hF : LipschitzWith ‖k‖₊ fun p : ℝ × ℝ => -(k * sin p.1) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [dist_neg_neg, dist_eq, ← mul_sub, abs_mul, coe_nnNorm, norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg k)
    refine (abs_sin_sub_sin_le _ _).trans ?_
    rw [← dist_eq]
    exact le_max_left _ _
  have h := ODE_solution_unique_univ (t₀ := s) (s := fun _ => univ)
    (v := fun _ p => (p.2, -(k * sin p.1)))
    (f := fun t => (θ t, v t)) (g := fun t => (η t, w t))
    (fun _ => (LipschitzWith.prod_snd.prodMk hF).lipschitzOnWith)
    (fun t => ⟨(hθ t).prodMk (hv t), mem_univ _⟩)
    (fun t => ⟨(hη t).prodMk (hw t), mem_univ _⟩) (by simp [h1, h2])
  exact congrArg Prod.fst (congrFun h t)

/-- **The mirrors of a swing.** If a pendulum is at rest at the time `0`, its
motion before `0` is the mirror image of the motion after `0`. If it passes
the lowest point at the time `τ`, the motion goes on as before `τ`, but on the
other side. The two mirrors together make the period `4τ`. -/
theorem pendulum_mirrors {θ v : ℝ → ℝ} {k τ : ℝ}
    (hθ : ∀ t, HasDerivAt θ (v t) t)
    (hv : ∀ t, HasDerivAt v (-(k * sin (θ t))) t)
    (h1 : v 0 = 0) (hend : θ τ = 0) (t : ℝ) :
    θ (-t) = θ t ∧ θ (2 * τ - t) = -θ t ∧ θ (t + 4 * τ) = θ t := by
  have hA : ∀ t, θ (-t) = θ t := fun t => by
    refine (pendulum_unique (η := fun t => θ (-t)) (w := fun t => -v (-t))
      hθ hv (fun t => ?_) (fun t => ?_) (s := 0) (by simp) (by simp [h1])
      t).symm
    · exact ((hθ (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    · exact ((hv (-t)).comp t (hasDerivAt_neg t)).fun_neg.congr_deriv
        (by ring)
  have hB : ∀ t, θ (2 * τ - t) = -θ t := fun t => by
    have hd : ∀ t, HasDerivAt (fun t => 2 * τ - t) (-1) t := fun t => by
      simpa using (hasDerivAt_id t).const_sub (2 * τ)
    have := pendulum_unique (η := fun t => -θ (2 * τ - t))
      (w := fun t => v (2 * τ - t)) hθ hv (fun t => ?_) (fun t => ?_)
      (s := τ) (by simp [two_mul, hend]) (by simp [two_mul]) t
    · rw [this, neg_neg]
    · exact ((hθ (2 * τ - t)).comp t (hd t)).fun_neg.congr_deriv (by ring)
    · exact ((hv (2 * τ - t)).comp t (hd t)).congr_deriv
        (by rw [sin_neg]; ring)
  refine ⟨hA t, hB t, ?_⟩
  have h2 := hB (-(t + 2 * τ))
  have h3 := hB (-t)
  rw [hA, show 2 * τ - -(t + 2 * τ) = t + 4 * τ by ring] at h2
  rw [hA, show 2 * τ - -t = t + 2 * τ by ring] at h3
  rw [h2, h3, neg_neg]

/-- **The period.** A pendulum that is let go at rest from `θ = π/2` has the
period `T = 4τ`, where `τ` is the time of the first fall to the lowest point:
`T/4` is the integral of `1/√(2k cos α)` over `[0, π/2]`. Before the time `T`
the angle does not come back to `π/2`, so no shorter period exists. -/
theorem pendulum_period {θ v : ℝ → ℝ} {k : ℝ} (hk : 0 < k)
    (hθ : ∀ t, HasDerivAt θ (v t) t)
    (hv : ∀ t, HasDerivAt v (-(k * sin (θ t))) t)
    (h0 : θ 0 = π / 2) (h1 : v 0 = 0) :
    ∃ T, 0 < T ∧ T / 4 = ∫ α in 0..π / 2, 1 / √(2 * k * cos α) ∧
      (∀ t, θ (t + T) = θ t) ∧ ∀ t ∈ Ioo 0 T, θ t < π / 2 := by
  obtain ⟨τ, hτ, hend, hpos⟩ := pendulum_reaches hk hθ hv h0 h1
  have hm := pendulum_mirrors hθ hv h1 hend
  have hd := (pendulum_down hk hτ hθ hv h0 h1 hpos).2.2
  have hA : ∀ s ∈ Ioc 0 τ, θ s < π / 2 := fun s hs => by
    have := hd (left_mem_Icc.2 hτ.le) ⟨hs.1.le, hs.2⟩ hs.1
    rwa [h0] at this
  have hB : ∀ s ∈ Icc 0 τ, 0 ≤ θ s := fun s hs => by
    have := hd.antitoneOn hs (right_mem_Icc.2 hτ.le) hs.2
    rwa [hend] at this
  refine ⟨4 * τ, by positivity, ?_, fun t => (hm t).2.2, fun t ht => ?_⟩
  · rw [mul_div_cancel_left₀ τ four_ne_zero]
    exact pendulum_fall hk hτ hθ hv h0 h1 hend hpos
  rcases le_or_gt t τ with h | h
  · exact hA t ⟨ht.1, h⟩
  rcases le_or_gt t (3 * τ) with h' | h'
  · have h2 : 0 ≤ θ (2 * τ - t) := by
      rcases le_or_gt 0 (2 * τ - t) with h3 | h3
      · exact hB _ ⟨h3, by linarith⟩
      · rw [← (hm (2 * τ - t)).1]
        exact hB _ ⟨by linarith, by linarith⟩
    rw [(hm t).2.1] at h2
    linarith [pi_pos]
  · have h2 : θ (4 * τ - t) = θ t := by
      rw [← (hm t).1, ← (hm (-t)).2.2, neg_add_eq_sub]
    rw [← h2]
    exact hA _ ⟨by linarith [ht.2], by linarith⟩

/-- **The ratio of the periods.** With `k = g/l`, four times the time of the
fall from 90°, divided by the period `2π/√k` of small swings, is
`Β(1/4, 1/2)/(π√2)`, whatever `k` is. -/
theorem pendulum_ratio {k : ℝ} (hk : 0 < k) :
    4 * (∫ α in 0..π / 2, 1 / √(2 * k * cos α)) / (2 * π / √k) =
      Beta (1 / 4) (1 / 2) / (π * √2) := by
  have h1 := beta_trig (1 / 2) (1 / 4)
  have h2 : ∫ α in 0..π / 2, 1 / √(2 * k * cos α) =
      1 / (√2 * √k) * (Beta (1 / 4) (1 / 2) / 2) := by
    rw [beta_symm (1 / 4), ← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α hα => ?_
    rw [uIcc_of_le (by positivity)] at hα
    have hc : 0 ≤ cos α :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hα.1, pi_pos], hα.2⟩
    norm_num
    rw [mul_comm (√k)⁻¹, rpow_neg hc, ← sqrt_eq_rpow,
      sqrt_mul (by positivity), sqrt_mul zero_le_two, mul_inv, mul_inv]
  have hk' : 0 < √k := sqrt_pos.2 hk
  have h3 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have h4 : 0 < √(2 : ℝ) := by positivity
  rw [h2]
  field_simp
  linarith

/-- `C(2k, k)/4^k`, the coefficients `1, 1/2, 3/8, 5/16, …`. -/
private noncomputable def cb (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4 ^ k

private theorem cb_succ (k : ℕ) :
    cb (k + 1) = (2 * k + 1) / (2 * k + 2) * cb k := by
  have h : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * k + 1) * (Nat.centralBinom k : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have h2 : (Nat.centralBinom (k + 1) : ℝ) =
      2 * (2 * k + 1) * (Nat.centralBinom k : ℝ) / (k + 1) := by
    rw [eq_div_iff (by positivity)]
    linarith
  rw [cb, cb, h2, pow_succ]
  field_simp
  ring

private theorem cb_bounds (k : ℕ) : 0 < cb k ∧ cb k ≤ 1 := by
  induction k with
  | zero => simp [cb]
  | succ k ih =>
    rw [cb_succ]
    refine ⟨mul_pos (by positivity) ih.1, ?_⟩
    have h : (2 * (k : ℝ) + 1) / (2 * k + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact (mul_le_mul h ih.2 ih.1.le zero_le_one).trans_eq (one_mul 1)

/-- The binomial series `1/√(1 - u) = ∑ C(2k, k)/4^k u^k`, `|u| < 1`. -/
private theorem hasSum_inv_sqrt {u : ℝ} (hu : |u| < 1) :
    HasSum (fun k => cb k * u ^ k) (1 / √(1 - u)) := by
  have hcoef : ∀ k : ℕ, Ring.choose ((1 / 2 : ℝ) + k - 1) k = cb k := by
    intro k
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer
      (1 / 2 : ℝ) k
    rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval,
      nsmul_eq_mul] at h1
    have h2 : (ascPochhammer ℝ k).eval (1 / 2) = k ! * cb k := by
      clear h1
      induction k with
      | zero => simp [cb]
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ih, cb_succ, Nat.factorial_succ]
        push_cast
        field_simp
        ring
    rw [h2] at h1
    exact mul_left_cancel₀ (by positivity) h1
  have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero
    (1 / 2)).hasSum (y := u) (by
      simpa [eNorm_eq_nnNorm, ← NNReal.coe_lt_coe] using hu)
  simp only [zero_add, ← sqrt_eq_rpow] at h
  refine h.congr_fun fun k => ?_
  have h1 := hcoef k
  simp only [one_div] at h1
  simp [h1, mul_comm]

private theorem even_sines (k : ℕ) :
    ∫ α in 0..π / 2, sin α ^ (2 * k) = π / 2 * cb k := by
  induction k with
  | zero => simp [cb]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, (sine_powers (2 * k)).1, ih,
      cb_succ]
    push_cast
    ring

/-- `x = cos α` in the integral of `1/√(1 - x⁴)`. -/
private theorem quartic_cos :
    ∫ x in (0 : ℝ)..1, 1 / √(1 - x ^ 4) =
      1 / √2 * ∫ α in 0..π / 2, 1 / √(1 - sin α ^ 2 / 2) := by
  have hpi : (0 : ℝ) < π / 2 := by positivity
  have hs : ∀ α ∈ Ioo 0 (π / 2), 0 < sin α := fun α hα =>
    sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, pi_pos])
  have himg : cos '' Ioo 0 (π / 2) = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨α, hα, rfl⟩
      refine ⟨cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], hα.2⟩, ?_⟩
      have h1 := hs α hα
      have h2 := sin_sq_add_cos_sq α
      nlinarith [mul_pos h1 h1, cos_le_one α]
    · intro hx
      exact ⟨arccos x, ⟨arccos_pos.2 hx.2, arccos_lt_pi_div_two.2 hx.1⟩,
        cos_arccos (by linarith [hx.1]) hx.2.le⟩
  have hsub : Ioo 0 (π / 2) ⊆ Icc 0 π := fun α hα =>
    ⟨hα.1.le, by linarith [hα.2, pi_pos]⟩
  have hinj : InjOn cos (Ioo 0 (π / 2)) := injOn_cos.mono hsub
  have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun α _ => (hasDerivAt_cos α).hasDerivWithinAt) hinj
    (fun x => 1 / √(1 - x ^ 4))
  rw [himg] at key
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, key, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
  have h1 := hs α hα
  have h2 : 1 - cos α ^ 4 = sin α ^ 2 * (2 * (1 - sin α ^ 2 / 2)) := by
    have h3 : cos α ^ 2 = 1 - sin α ^ 2 := cos_sq' α
    calc 1 - cos α ^ 4 = 1 - (cos α ^ 2) ^ 2 := by ring
      _ = _ := by
        rw [h3]
        ring
  simp only [smul_eq_mul]
  rw [h2, sqrt_mul (sq_nonneg _), sqrt_sq h1.le, sqrt_mul zero_le_two,
    abs_neg, abs_of_pos h1]
  field_simp

/-- **The series of the pendulum.** The ratio of `pendulum_ratio` is the sum
of `(C(2k, k)/4^k)²/2^k = 1 + 1/8 + 9/256 + 25/2048 + …`. -/
theorem pendulum_series :
    HasSum (fun k : ℕ => ((Nat.centralBinom k : ℝ) / 4 ^ k) ^ 2 / 2 ^ k)
      (Beta (1 / 4) (1 / 2) / (π * √2)) := by
  have hpi : (0 : ℝ) < π / 2 := by positivity
  set F : ℕ → ℝ → ℝ := fun k α => cb k * (sin α ^ 2 / 2) ^ k with hF
  have hval : ∀ k, ∫ α in Ioc 0 (π / 2), F k α =
      π / 2 * (cb k ^ 2 / 2 ^ k) := fun k => by
    rw [← intervalIntegral.integral_of_le hpi.le]
    simp only [hF, div_pow, ← pow_mul]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      even_sines]
    ring
  have hnonneg : ∀ k α, 0 ≤ F k α := fun k α =>
    mul_nonneg (cb_bounds k).1.le (by positivity)
  have hsum : Summable fun k => cb k ^ 2 / 2 ^ k := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (summable_geometric_of_lt_one (r := 1 / 2) (by norm_num)
        (by norm_num))
    rw [one_div_pow]
    exact div_le_div_of_nonneg_right
      (pow_le_one₀ (cb_bounds k).1.le (cb_bounds k).2) (by positivity)
  have key := hasSum_integral_of_summable_integral_norm
    (μ := volume.restrict (Ioc 0 (π / 2))) (F := F)
    (fun k => (Continuous.integrableOn_Icc (by fun_prop)).mono_set
      Ioc_subset_Icc_self) (by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _ _), hval]
      exact hsum.mul_left _)
  simp only [hval] at key
  have hpt : ∀ α : ℝ, ∑' k, F k α = 1 / √(1 - sin α ^ 2 / 2) := fun α => by
    refine (hasSum_inv_sqrt ?_).tsum_eq
    rw [abs_of_nonneg (by positivity)]
    linarith [sin_sq_le_one α]
  simp only [hpt] at key
  rw [← intervalIntegral.integral_of_le hpi.le] at key
  have h1 := quartic_cos
  rw [quartic_root] at h1
  have h2 := key.mul_left (2 / π)
  have h3 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have h4 : 0 < √(2 : ℝ) := by positivity
  generalize ∫ α in 0..π / 2, 1 / √(1 - sin α ^ 2 / 2) = J at h1 h2
  have h5 : 2 / π * J = Beta (1 / 4) (1 / 2) / (π * √2) := by
    have h6 : Beta (1 / 4) (1 / 2) = 4 * (1 / √2 * J) := by linarith
    rw [h6]
    field_simp
    linear_combination (2 * J) * h3
  rw [h5] at h2
  refine h2.congr_fun fun k => ?_
  simp only [cb]
  field_simp

/-- **Numbers**: `Β(1/4, 1/2) = 5.244115` and the ratio of the periods is
`1.180341`, each within `10⁻⁶`. -/
theorem pendulum_numbers :
    |Beta (1 / 4) (1 / 2) / (π * √2) - 1.180341| < 1e-6 ∧
      |Beta (1 / 4) (1 / 2) - 5.244115| < 1e-6 := by
  have h := pendulum_series
  set S := Beta (1 / 4) (1 / 2) / (π * √2) with hS
  -- the first 26 terms and a geometric tail
  have h1 := h.summable.sum_add_tsum_nat_add 26
  rw [h.tsum_eq] at h1
  have h2 : 0 ≤ ∑' k : ℕ,
      ((Nat.centralBinom (k + 26) : ℝ) / 4 ^ (k + 26)) ^ 2 / 2 ^ (k + 26) :=
    tsum_nonneg fun k => by positivity
  have h3 : ∑' k : ℕ,
      ((Nat.centralBinom (k + 26) : ℝ) / 4 ^ (k + 26)) ^ 2 / 2 ^ (k + 26) ≤
        1 / 2 ^ 25 := by
    have hg := (summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_left (1 / 2 ^ 26)
    have hg2 : ∑' k : ℕ, 1 / 2 ^ 26 * (1 / 2 : ℝ) ^ k = 1 / 2 ^ 25 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num)
        (by norm_num)]
      norm_num
    rw [← hg2]
    refine ((summable_nat_add_iff 26).2 h.summable).tsum_le_tsum
      (fun k => ?_) hg
    have hc := cb_bounds (k + 26)
    rw [cb] at hc
    have e : 1 / 2 ^ 26 * (1 / 2 : ℝ) ^ k = 1 / 2 ^ (k + 26) := by
      rw [one_div_pow, pow_add]
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (pow_le_one₀ hc.1.le hc.2)
      (by positivity)
  have h4 : 1.18034057 < ∑ k ∈ Finset.range 26,
      ((Nat.centralBinom k : ℝ) / 4 ^ k) ^ 2 / 2 ^ k := by
    norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  have h5 : ∑ k ∈ Finset.range 26,
      ((Nat.centralBinom k : ℝ) / 4 ^ k) ^ 2 / 2 ^ k < 1.18034060 := by
    norm_num [Finset.sum_range_succ, Nat.centralBinom, Nat.choose]
  have h6 : (1.18034057 : ℝ) < S := by linarith
  have h7 : S < (1.18034064 : ℝ) := by
    have : (1 : ℝ) / 2 ^ 25 < 0.00000003 := by norm_num
    linarith
  have hr1 : (1.41421356 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have hr2 : √2 < (1.41421357 : ℝ) :=
    (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hB : Beta (1 / 4) (1 / 2) = S * (π * √2) := by
    rw [hS]
    field_simp
  have hp1 := pi_gt_d20
  have hp2 := pi_lt_d20
  have h8 : (4.4428829 : ℝ) < π * √2 := by
    calc (4.4428829 : ℝ) < 3.14159265 * 1.41421356 := by norm_num
      _ < π * √2 := mul_lt_mul (lt_trans (by norm_num) hp1) hr1.le
          (by norm_num) pi_pos.le
  have h9 : π * √2 < (4.442883 : ℝ) := by
    calc π * √2 < 3.1415926536 * 1.41421357 :=
          mul_lt_mul (lt_trans hp2 (by norm_num)) hr2.le (by positivity)
            (by norm_num)
      _ < 4.442883 := by norm_num
  constructor
  · rw [abs_lt]
    norm_num at h6 h7 ⊢
    constructor <;> linarith
  · have h10 : (5.2441147 : ℝ) < Beta (1 / 4) (1 / 2) := by
      rw [hB]
      calc (5.2441147 : ℝ) < 1.18034057 * 4.4428829 := by norm_num
        _ < S * (π * √2) := mul_lt_mul h6 h8.le (by norm_num) (by linarith)
    have h11 : Beta (1 / 4) (1 / 2) < (5.2441155 : ℝ) := by
      rw [hB]
      calc S * (π * √2) < 1.18034064 * 4.442883 :=
            mul_lt_mul h7 h9.le (by positivity) (by norm_num)
        _ < 5.2441155 := by norm_num
    rw [abs_lt]
    norm_num at h10 h11 ⊢
    constructor <;> linarith

private theorem sqrt_two_bounds :
    (1.41421356 : ℝ) < √2 ∧ √2 < (1.41421357 : ℝ) :=
  ⟨lt_sqrt_of_sq_lt (by norm_num),
    (sqrt_lt' (by norm_num)).2 (by norm_num)⟩

private theorem sqrt_pi_bounds :
    (1.77245385 : ℝ) < √π ∧ √π < (1.77245386 : ℝ) := by
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  refine ⟨lt_sqrt_of_sq_lt ?_, (sqrt_lt' (by norm_num)).2 ?_⟩
  · norm_num at h1 ⊢
    linarith
  · norm_num at h2 ⊢
    linarith

/-- `Γ(1/4)² = Β(1/4, 1/2) √2 √π`, from `beta_gamma` and the reflection
formula. -/
theorem gamma_quarter :
    Gamma (1 / 4) ^ 2 = Beta (1 / 4) (1 / 2) * (√2 * √π) := by
  have h := Gamma_mul_Gamma_one_sub (1 / 4)
  rw [show π * (1 / 4) = π / 4 by ring, sin_pi_div_four,
    show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num] at h
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  have h3 : √π * √π = π := mul_self_sqrt pi_pos.le
  have hg : 0 < Gamma (3 / 4) := Gamma_pos_of_pos (by norm_num)
  rw [beta_gamma (by norm_num) (by norm_num),
    show (1 / 4 : ℝ) + 1 / 2 = 3 / 4 by norm_num, Gamma_one_half_eq]
  have h4 : Gamma (1 / 4) = π * √2 / Gamma (3 / 4) := by
    rw [eq_div_iff hg.ne', h]
    field_simp
    linarith
  rw [h4]
  field_simp
  linear_combination (-(1 : ℝ)) * h3

/-- **Numbers of the table**: `Β(1/4, 1/2)/4 = 1.311029`,
`Γ(5/4) = 0.906402`, `π/(2√2) = 1.110721` and `√π e^{1/4} = 2.275876`, each
within `10⁻⁶`. -/
theorem table_numbers :
    |Beta (1 / 4) (1 / 2) / 4 - 1.311029| < 1e-6 ∧
      |Gamma (5 / 4) - 0.906402| < 1e-6 ∧
      |π / (2 * √2) - 1.110721| < 1e-6 ∧
      |√π * exp (1 / 4) - 2.275876| < 1e-6 := by
  have hB := abs_lt.1 pendulum_numbers.2
  norm_num at hB
  obtain ⟨hB1, hB2⟩ := hB
  obtain ⟨r1, r2⟩ := sqrt_two_bounds
  obtain ⟨s1, s2⟩ := sqrt_pi_bounds
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_lt]
    norm_num
    constructor <;> linarith
  · have hg : 0 < Gamma (1 / 4) := Gamma_pos_of_pos (by norm_num)
    have h5 : Gamma (5 / 4) = Gamma (1 / 4) / 4 := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num,
        Gamma_add_one (by norm_num)]
      ring
    have h1 : (2.50662824 : ℝ) < √2 * √π := by
      calc (2.50662824 : ℝ) < 1.41421356 * 1.77245385 := by norm_num
        _ < √2 * √π := mul_lt_mul r1 s1.le (by norm_num) (by positivity)
    have h2 : √2 * √π < (2.50662831 : ℝ) := by
      calc √2 * √π < 1.41421357 * 1.77245386 :=
            mul_lt_mul r2 s2.le (by positivity) (by norm_num)
        _ < 2.50662831 := by norm_num
    have h3 : (13.14504 : ℝ) < Gamma (1 / 4) ^ 2 := by
      rw [gamma_quarter]
      calc (13.14504 : ℝ) < 5.244114 * 2.50662824 := by norm_num
        _ < _ := mul_lt_mul (by linarith) h1.le (by norm_num) (by linarith)
    have h4 : Gamma (1 / 4) ^ 2 < (13.14505 : ℝ) := by
      rw [gamma_quarter]
      calc _ < 5.244116 * 2.50662831 :=
            mul_lt_mul (by linarith) h2.le (by positivity) (by norm_num)
        _ < (13.14505 : ℝ) := by norm_num
    have h6 : (3.625604 : ℝ) < Gamma (1 / 4) := by
      refine lt_of_pow_lt_pow_left₀ 2 hg.le (lt_trans ?_ h3)
      norm_num
    have h7 : Gamma (1 / 4) < (3.625612 : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) (lt_trans h4 ?_)
      norm_num
    rw [h5, abs_lt]
    norm_num
    constructor <;> linarith
  · have h1 := pi_gt_d6
    have h2 := pi_lt_d6
    have h3 : (1.1107202 : ℝ) < π / (2 * √2) := by
      rw [lt_div_iff₀ (by positivity)]
      calc (1.1107202 : ℝ) * (2 * √2) < 1.1107202 * (2 * 1.41421357) := by
            gcongr
        _ < 3.141592 := by norm_num
        _ < π := h1
    have h4 : π / (2 * √2) < (1.1107212 : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      calc π < 3.141593 := h2
        _ < 1.1107212 * (2 * 1.41421356) := by norm_num
        _ < 1.1107212 * (2 * √2) := by gcongr
    rw [abs_lt]
    norm_num at h3 h4 ⊢
    constructor <;> linarith
  · have e1 : exp (1 / 4) ^ 4 = exp 1 := by
      rw [← exp_natCast_mul]
      norm_num
    have h1 : (1.2840254 : ℝ) < exp (1 / 4) := by
      refine lt_of_pow_lt_pow_left₀ 4 (exp_pos _).le ?_
      rw [e1]
      refine lt_trans ?_ exp_one_gt_d9
      norm_num
    have h2 : exp (1 / 4) < (1.2840255 : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
      rw [e1]
      refine lt_trans exp_one_lt_d9 ?_
      norm_num
    have h3 : (2.2758757 : ℝ) < √π * exp (1 / 4) := by
      calc (2.2758757 : ℝ) < 1.77245385 * 1.2840254 := by norm_num
        _ < _ := mul_lt_mul s1 h1.le (by norm_num) (by positivity)
    have h4 : √π * exp (1 / 4) < (2.2758761 : ℝ) := by
      calc √π * exp (1 / 4) < 1.77245386 * 1.2840255 :=
            mul_lt_mul s2 h2.le (exp_pos _) (by norm_num)
        _ < 2.2758761 := by norm_num
    rw [abs_lt]
    norm_num at h3 h4 ⊢
    constructor <;> linarith

/-- **Decimals of the closed forms**, to the digits of the lesson. The mirror
of §1.B: `(π/8) ln 2 = 0.2722` and `(π/4) ln 2 = 0.5444`; Gamma and the
recipe: `105 √π/16 = 11.63`, `√π/3 = 0.5908`; the exercises: `ln 3 = 1.0986`,
`e² √(π/2) = 9.2608`, `π/√2 = 2.2214`, `π/4 = 0.785`, `π/6 = 0.524`,
`π⁵/122880 = 0.0025`. -/
theorem closed_decimals :
    |π / 8 * log 2 - 0.2722| < 5e-5 ∧ |π / 4 * log 2 - 0.5444| < 5e-5 ∧
    |105 * √π / 16 - 11.63| < 5e-3 ∧ |√π / 3 - 0.5908| < 5e-5 ∧
    |log 3 - 1.0986| < 5e-5 ∧ |exp 2 * √(π / 2) - 9.2608| < 5e-5 ∧
    |π / √2 - 2.2214| < 5e-5 ∧ |π / 4 - 0.785| < 5e-4 ∧
    |π / 6 - 0.524| < 5e-4 ∧ |π ^ 5 / 122880 - 0.0025| < 5e-5 := by
  have hpi := pi_pos
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have l1 := log_two_gt_d9
  have l2 := log_two_lt_d9
  have s := abs_lt.1 gauss_lattice_numbers.2
  have hl : 0 < log 2 := log_pos one_lt_two
  norm_num at p1 p2 l1 l2 s
  have q1 : 2.17758 < π * log 2 := lt_trans (by norm_num)
    (mul_lt_mul'' p1 l1 (by norm_num) (by norm_num))
  have q2 : π * log 2 < 2.17759 :=
    (mul_lt_mul'' p2 l2 hpi.le hl.le).trans (by norm_num)
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  have hexp : exp 2 = exp 1 ^ 2 := by rw [← exp_natCast_mul]; norm_num
  have f1 : 7.38905 < exp 2 := by
    rw [hexp]
    exact lt_trans (by norm_num)
      (pow_lt_pow_left₀ e1 (by norm_num) two_ne_zero)
  have f2 : exp 2 < 7.389057 := by
    rw [hexp]
    exact (pow_lt_pow_left₀ e2 (exp_pos 1).le two_ne_zero).trans
      (by norm_num)
  have g1 : 1.253313 < √(π / 2) := by
    rw [lt_sqrt (by norm_num)]; norm_num; linarith
  have g2 : √(π / 2) < 1.253315 := by
    rw [sqrt_lt' (by norm_num)]; norm_num; linarith
  have h1 : 9.26079 < exp 2 * √(π / 2) := lt_trans (by norm_num)
    (mul_lt_mul'' f1 g1 (by norm_num) (by norm_num))
  have h2 : exp 2 * √(π / 2) < 9.26082 :=
    (mul_lt_mul'' f2 g2 (exp_pos 2).le (sqrt_nonneg _)).trans (by norm_num)
  have r1 : 1.414213 < √2 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have r2 : √2 < 1.414214 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have r0 : 0 < √2 := by positivity
  have t1 : 306.018 < π ^ 5 := lt_trans (by norm_num)
    (pow_lt_pow_left₀ p1 (by norm_num) (n := 5) (by norm_num))
  have t2 : π ^ 5 < 306.021 :=
    (pow_lt_pow_left₀ p2 hpi.le (n := 5) (by norm_num)).trans (by norm_num)
  have u1 := log_three_gt_d9
  have u2 := log_three_lt_d9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_lt]
  · constructor <;> norm_num at * <;> linarith
  · constructor <;> norm_num at * <;> linarith
  · constructor <;> norm_num at * <;> linarith
  · constructor <;> norm_num at * <;> linarith
  · constructor <;> norm_num at * <;> linarith
  · constructor <;> linarith
  · constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ r0]; norm_num at *; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ r0]; norm_num at *; linarith
  · constructor <;> norm_num at * <;> linarith
  · constructor <;> norm_num at * <;> linarith
  · constructor <;> norm_num at * <;> linarith

/-- **Decimals of the Gaussian integral and of Stirling's formula**: the
first correction `2 e^{-π²} = 0.000103` of the lattice sum; for `n = 10`,
Stirling's formula is `0.83` per cent too small, the quotient is `1.008365`
and its bound `e^{1/120}` is `1.008368`. -/
theorem small_decimals :
    |2 * exp (-π ^ 2) - 0.000103| < 5e-7 ∧
    |100 * (1 - √(2 * π * 10) * (10 / exp 1) ^ 10 / 10 !) - 0.83| < 5e-3 ∧
    |10 ! / (√(2 * π * 10) * (10 / exp 1) ^ 10) - 1.008365| < 1e-6 ∧
    |exp (1 / 120) - 1.008368| < 5e-7 := by
  obtain ⟨h0, h1, h2⟩ := stirling_ten
  have hc : ((10 ! : ℕ) : ℝ) = 3628800 := by rw [h0]; norm_num
  set S := √(2 * π * 10) * (10 / exp 1) ^ 10
  have hS : 0 < S := lt_trans (by norm_num) h1
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have e1 := exp_one_gt_d9
  have e2 := exp_one_lt_d9
  refine ⟨?_, ?_, ?_, ?_⟩
  · have s1 : 9.8696 < π ^ 2 := lt_trans (by norm_num)
      (pow_lt_pow_left₀ p1 (by norm_num) two_ne_zero)
    have s2 : π ^ 2 < 9.8697 :=
      (pow_lt_pow_left₀ p2 pi_pos.le two_ne_zero).trans (by norm_num)
    -- `e^{-π²} = e^{-10} e^{10 - π²}`
    have b0 : exp (-π ^ 2) = exp (10 - π ^ 2) / exp 1 ^ 10 := by
      rw [← exp_natCast_mul, ← exp_sub]
      congr 1
      push_cast
      ring
    have b1 : exp (10 - π ^ 2) < 1.1394 := by
      have b := Real.exp_bound' (x := 0.1304) (by norm_num) (by norm_num)
        (n := 4) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at b
      refine (exp_lt_exp.2 (show 10 - π ^ 2 < 0.1304 by linarith)).trans ?_
      norm_num
      linarith
    have b2 : 1.1391 < exp (10 - π ^ 2) := by
      have b := Real.sum_le_exp_of_nonneg (x := 0.1303) (by norm_num) 4
      norm_num [Finset.sum_range_succ, Nat.factorial] at b
      refine lt_trans ?_
        (exp_lt_exp.2 (show 0.1303 < 10 - π ^ 2 by linarith))
      norm_num
      linarith
    have c1 : 22026 < exp 1 ^ 10 := lt_trans (by norm_num)
      (pow_lt_pow_left₀ e1 (by norm_num) (n := 10) (by norm_num))
    have c2 : exp 1 ^ 10 < 22027 :=
      (pow_lt_pow_left₀ e2 (exp_pos 1).le (n := 10) (by norm_num)).trans
        (by norm_num)
    have c0 : 0 < exp 1 ^ 10 := by positivity
    rw [b0, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, ← mul_div_assoc, lt_div_iff₀ c0]
      norm_num at *
      linarith
    · rw [sub_lt_iff_lt_add, ← mul_div_assoc, div_lt_iff₀ c0]
      norm_num at *
      linarith
  · rw [hc, abs_lt]
    constructor <;> linarith
  · rw [hc, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hS]
      linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hS]
      linarith
  · have b := Real.exp_bound' (x := 1 / 120) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    have b' := Real.sum_le_exp_of_nonneg (x := 1 / 120) (by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at b b'
    rw [abs_lt]
    constructor <;> norm_num <;> linarith

/-- **Decimals of the pendulum.** For `l = 1` and `g = 9.81` a small swing
takes `2.006` and the swing from 90° `2.368` (seconds); `π√2 = 4.442883`; the
first four terms of `pendulum_series` add up to `1.1724`. -/
theorem pendulum_decimals :
    |2 * π * √(1 / 9.81) - 2.006| < 5e-4 ∧
    |2 * π * √(1 / 9.81) * (Beta (1 / 4) (1 / 2) / (π * √2)) - 2.368| <
      5e-4 ∧
    |π * √2 - 4.442883| < 1e-6 ∧
    |(1 + 1 / 8 + 9 / 256 + 25 / 2048 : ℝ) - 1.1724| < 5e-5 := by
  have h := abs_lt.1 pendulum_numbers.1
  set R := Beta (1 / 4) (1 / 2) / (π * √2)
  have p1 := pi_gt_d6
  have p2 := pi_lt_d6
  have r1 : 0.319275 < √(1 / 9.81) := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have r2 : √(1 / 9.81) < 0.319276 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have q1 : 1.41421356 < √2 := by
    rw [lt_sqrt (by norm_num)]; norm_num
  have q2 : √2 < 1.41421357 := by
    rw [sqrt_lt' (by norm_num)]; norm_num
  have t1 : 2.00606 < 2 * π * √(1 / 9.81) := lt_trans (by norm_num)
    (mul_lt_mul'' (mul_lt_mul_of_pos_left p1 two_pos) r1 (by norm_num)
      (by norm_num))
  have t2 : 2 * π * √(1 / 9.81) < 2.00608 :=
    (mul_lt_mul'' (mul_lt_mul_of_pos_left p2 two_pos) r2 (by positivity)
      (sqrt_nonneg _)).trans (by norm_num)
  have R1 : 1.18034 < R := by linarith [h.1]
  have R2 : R < 1.180342 := by linarith [h.2]
  have u1 : 2.3678 < 2 * π * √(1 / 9.81) * R := lt_trans (by norm_num)
    (mul_lt_mul'' t1 R1 (by norm_num) (by norm_num))
  have u2 : 2 * π * √(1 / 9.81) * R < 2.3679 :=
    (mul_lt_mul'' t2 R2 (by positivity) (by linarith)).trans (by norm_num)
  have v1 : 4.442882 < π * √2 := lt_trans (by norm_num)
    (mul_lt_mul'' p1 q1 (by norm_num) (by norm_num))
  have v2 : π * √2 < 4.4428839 :=
    (mul_lt_mul'' p2 q2 pi_pos.le (sqrt_nonneg _)).trans (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

/-! ## The exercises -/

/-- Exercise 1. The integral of `x²/(1 + e^x)` over `[-1, 1]` is `1/3`. -/
theorem ex_mirror : ∫ x in (-1 : ℝ)..1, x ^ 2 / (1 + exp x) = 1 / 3 := by
  have hc : Continuous fun x : ℝ => x ^ 2 / (1 + exp x) := by
    have h1 : Continuous fun x : ℝ => x ^ 2 := by fun_prop
    have h2 : Continuous fun x : ℝ => 1 + exp x := by fun_prop
    exact h1.div h2 fun x => by positivity
  have h1 : ∫ x in (-1 : ℝ)..1, x ^ 2 / (1 + exp x) =
      ∫ x in (-1 : ℝ)..1, (-x) ^ 2 / (1 + exp (-x)) := by
    have := intervalIntegral.integral_comp_neg (a := -1) (b := 1)
      fun x : ℝ => x ^ 2 / (1 + exp x)
    rw [neg_neg] at this
    exact this.symm
  have hc' : Continuous fun x : ℝ => (-x) ^ 2 / (1 + exp (-x)) :=
    hc.comp continuous_neg
  have h2 : ∀ x : ℝ, x ^ 2 / (1 + exp x) + (-x) ^ 2 / (1 + exp (-x)) =
      x ^ 2 := fun x => by
    rw [exp_neg]
    have := exp_pos x
    field_simp
    ring
  have h3 : ∫ x in (-1 : ℝ)..1, x ^ 2 / (1 + exp x) +
      (-x) ^ 2 / (1 + exp (-x)) = 2 / 3 := by
    simp only [h2, integral_pow]
    norm_num
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    (hc'.intervalIntegrable _ _), ← h1] at h3
  linarith

/-- Exercise 2, by a parameter. For `t > -1` the integral of
`(x^t - 1)/ln x` over `[0, 1]` is `ln (1 + t)`; for `t = 2` it is `ln 3`. -/
theorem ex_parameter :
    (∀ t : ℝ, -1 < t →
      ∫ x in (0 : ℝ)..1, (x ^ t - 1) / log x = log (1 + t)) ∧
    ∫ x in (0 : ℝ)..1, (x ^ 2 - 1) / log x = log 3 := by
  have himg : (fun u : ℝ => exp (-u)) '' Ioi 0 = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : (0 : ℝ) < u := hu
      exact ⟨exp_pos _, by simpa using hu'⟩
    · intro hx
      refine ⟨-log x, ?_, by simp [exp_log hx.1]⟩
      exact neg_pos.2 (log_neg hx.1 hx.2)
  have hinj : InjOn (fun u : ℝ => exp (-u)) (Ioi 0) := fun x _ y _ h => by
    simpa using h
  have hd : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun u : ℝ => exp (-u))
      (-exp (-u)) (Ioi 0) u := fun u _ => by
    have := (hasDerivAt_id' u).fun_neg.exp
    refine (this.congr_deriv ?_).hasDerivWithinAt
    ring
  have main : ∀ t : ℝ, -1 < t →
      ∫ x in (0 : ℝ)..1, (x ^ t - 1) / log x = log (1 + t) := by
    intro t ht
    have key := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      hd hinj (fun x => (x ^ t - 1) / log x)
    rw [himg] at key
    have h := two_exponentials one_pos (b := 1 + t) (by linarith)
    rw [div_one] at h
    rw [intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, key, ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : (0 : ℝ) < u := hu
    have h1 : exp (-((1 + t) * u)) = exp (-u) * exp (-u) ^ t := by
      rw [← exp_mul, ← exp_add]
      congr 1
      ring
    simp only [smul_eq_mul]
    rw [abs_neg, abs_of_pos (exp_pos _), log_exp, h1, one_mul]
    field_simp
    ring
  refine ⟨main, ?_⟩
  have h := main 2 (by norm_num)
  norm_num at h
  exact h

/-- Exercise 3. The integral of `e^{-2x² + 4x}` over the line is
`e² √(π/2)`. -/
theorem ex_square :
    ∫ x : ℝ, exp (-(2 * x ^ 2) + 4 * x) = exp 2 * √(π / 2) := by
  have h := (gauss_square two_pos 4 0).2
  simp only [add_zero] at h
  rw [h, mul_comm]
  norm_num

/-- Exercise 4. The integral of `x⁵ e^{-x²}` over `(0, ∞)` is
`Γ(3)/2 = 1`. -/
theorem ex_fifth :
    ∫ x in Ioi (0 : ℝ), x ^ 5 * exp (-x ^ 2) = 1 := by
  have h := gamma_power (a := 1) (m := 2) (s := 5) one_pos two_pos
    (by norm_num)
  have h1 : ∀ x : ℝ, x ^ (5 : ℝ) * exp (-(1 * x ^ (2 : ℝ))) =
      x ^ 5 * exp (-x ^ 2) := fun x => by
    rw [one_mul, rpow_two, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      rpow_natCast]
  simp only [h1] at h
  rw [h, one_rpow, show ((5 : ℝ) + 1) / 2 = ((2 : ℕ) : ℝ) + 1 by norm_num,
    Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- Exercise 5. The integral of `√(tan x)` over `[0, π/2]` is
`Β(3/4, 1/4)/2 = π/√2`. -/
theorem ex_tangent :
    ∫ x in 0..π / 2, √(tan x) = Beta (3 / 4) (1 / 4) / 2 ∧
      Beta (3 / 4) (1 / 4) / 2 = π / √2 := by
  constructor
  · rw [← beta_trig]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by positivity)] at hx
    have hs : 0 ≤ sin x :=
      sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, pi_pos])
    have hc : 0 ≤ cos x :=
      cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩
    rw [tan_eq_sin_div_cos, sqrt_div hs, sqrt_eq_rpow, sqrt_eq_rpow,
      show 2 * (3 / 4 : ℝ) - 1 = 1 / 2 by norm_num,
      show 2 * (1 / 4 : ℝ) - 1 = -(1 / 2) by norm_num, rpow_neg hc]
    rfl
  · have h := Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show π * (1 / 4) = π / 4 by ring, sin_pi_div_four,
      show 1 - (1 / 4 : ℝ) = 3 / 4 by norm_num] at h
    rw [beta_gamma (by norm_num) (by norm_num),
      show (3 / 4 : ℝ) + 1 / 4 = 1 by norm_num, Gamma_one, div_one, mul_comm,
      h]
    field_simp

/-- Exercise 6. The unit ball fills the part `ω n/2ⁿ` of the cube
`[-1, 1]ⁿ`: `π/4` for `n = 2`, `π/6` for `n = 3`, and `π⁵/122880 < 1/400`
for `n = 10`. -/
theorem ex_cube :
    ω 2 / 2 ^ 2 = π / 4 ∧ ω 3 / 2 ^ 3 = π / 6 ∧
      ω 10 / 2 ^ 10 = π ^ 5 / 122880 ∧ ω 10 / 2 ^ 10 < 1 / 400 := by
  obtain ⟨-, -, h2, h3, -, -, -, -, h8⟩ := ball_values
  have h10 : ω 10 = π ^ 5 / 120 := by
    have := ball_step 8
    norm_num [h8] at this
    rw [this]
    ring
  have h : ω 10 / 2 ^ 10 = π ^ 5 / 122880 := by
    rw [h10]
    ring
  refine ⟨?_, ?_, h, ?_⟩
  · rw [h2]
    norm_num
  · rw [h3]
    ring
  · rw [h, div_lt_div_iff₀ (by norm_num) (by norm_num)]
    have h1 : π ^ 5 < 3.1416 ^ 5 :=
      pow_lt_pow_left₀ pi_lt_d4 pi_pos.le (by norm_num)
    norm_num at h1 ⊢
    linarith

end IntroGamma
