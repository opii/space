/-
The Laplace transform and the Z-transform (lesson `laplace_z_transforms`).

* `laplace f s = ∫₀^∞ e^{-st} f(t) dt` for a real `s`, and `HasLaplace f s F`: the integral
  converges absolutely and equals `F`. The table (`hasLaplace_one`, `hasLaplace_exp`,
  `hasLaplace_pow`, `hasLaplace_sin`, `hasLaplace_cos`, `hasLaplace_mul_exp`,
  `hasLaplace_mul_sin`), linearity, the shift, and the rules `laplace_deriv`, `laplace_deriv2`.
* `ztransform x z = ∑ xₙ / zⁿ` for a real `z`, its table (`ztransform_one`, `ztransform_geometric`,
  `ztransform_mul_geometric`) and the rules `ztransform_shift`, `ztransform_shift2`.
* Every worked example of the lesson, checked without the transform: the proposed solution
  satisfies the equation and the initial values; the partial fractions used.
* Fibonacci (`ztransform_fib`, Binet's formula from Mathlib), a loan, exponential smoothing.
* Poles and stability: `exp_tendsto_zero_iff`, `pow_tendsto_zero_iff`, the map `z = e^{sT}`
  (`norm_exp_lt_one_iff`), Euler's forward and backward steps.

Mathlib has neither transform; the definitions here are ours.
-/
import Mathlib
import SpaceLean.MatrixExp
import SpaceLean.Stability

open MeasureTheory Set Filter Topology

namespace Transforms

/-! ## The Laplace transform: definition and rules -/

/-- The Laplace transform of `f` at a real `s`: `∫₀^∞ e^{-st} f(t) dt`. -/
noncomputable def laplace (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioi 0, Real.exp (-s * t) * f t

/-- `f` has the Laplace transform `F` at `s`: the integral converges absolutely and equals `F`. -/
def HasLaplace (f : ℝ → ℝ) (s F : ℝ) : Prop :=
  IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ioi 0) ∧ laplace f s = F

variable {f g : ℝ → ℝ} {s F G : ℝ}

/-- The value of a transform that exists. -/
theorem HasLaplace.eq (h : HasLaplace f s F) : laplace f s = F := h.2

/-- A function has at most one transform at `s`. -/
theorem HasLaplace.unique (h1 : HasLaplace f s F) (h2 : HasLaplace f s G) : F = G :=
  h1.2.symm.trans h2.2

/-- Linearity, the sum: `L[f + g] = L[f] + L[g]`. -/
theorem HasLaplace.add (hf : HasLaplace f s F) (hg : HasLaplace g s G) :
    HasLaplace (fun t => f t + g t) s (F + G) := by
  have e : (fun t => Real.exp (-s * t) * (f t + g t)) =
      fun t => Real.exp (-s * t) * f t + Real.exp (-s * t) * g t := by
    ext t; ring
  refine ⟨?_, ?_⟩
  · rw [e]; exact hf.1.add hg.1
  · unfold laplace
    rw [e, integral_add hf.1 hg.1]
    exact congrArg₂ (· + ·) hf.2 hg.2

/-- Linearity, the multiple: `L[c f] = c L[f]`. -/
theorem HasLaplace.const_mul (hf : HasLaplace f s F) (c : ℝ) :
    HasLaplace (fun t => c * f t) s (c * F) := by
  have e : (fun t => Real.exp (-s * t) * (c * f t)) =
      fun t => c * (Real.exp (-s * t) * f t) := by
    ext t; ring
  refine ⟨?_, ?_⟩
  · rw [e]; exact hf.1.const_mul c
  · unfold laplace
    rw [e, integral_const_mul, ← hf.2]; rfl

/-- The shift: multiplying by `e^{at}` moves the transform, `L[e^{at} f](s) = F(s - a)`. -/
theorem HasLaplace.shift (a : ℝ) (hf : HasLaplace f (s - a) F) :
    HasLaplace (fun t => Real.exp (a * t) * f t) s F := by
  have e : (fun t => Real.exp (-s * t) * (Real.exp (a * t) * f t)) =
      fun t => Real.exp (-(s - a) * t) * f t := by
    ext t; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  refine ⟨?_, ?_⟩
  · rw [e]; exact hf.1
  · unfold laplace; rw [e]; exact hf.2

/-- The shift as an equation between transforms; no hypothesis is needed. -/
theorem laplace_shift (f : ℝ → ℝ) (a s : ℝ) :
    laplace (fun t => Real.exp (a * t) * f t) s = laplace f (s - a) := by
  unfold laplace
  congr 1; ext t; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- An antiderivative of `e^{-st} f(t)` with a limit `m` at infinity gives the transform
`m - G(0)`, when the integral converges absolutely. -/
theorem hasLaplace_of_antideriv (f G : ℝ → ℝ) (s m : ℝ)
    (hG : ∀ t, HasDerivAt G (Real.exp (-s * t) * f t) t)
    (hint : IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ioi 0))
    (hlim : Tendsto G atTop (𝓝 m)) : HasLaplace f s (m - G 0) :=
  ⟨hint, integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hG t) hint hlim⟩

/-- For `f ≥ 0` the convergence is automatic. -/
theorem hasLaplace_of_antideriv_nonneg (f G : ℝ → ℝ) (s m : ℝ)
    (hG : ∀ t, HasDerivAt G (Real.exp (-s * t) * f t) t) (hpos : ∀ t, 0 < t → 0 ≤ f t)
    (hlim : Tendsto G atTop (𝓝 m)) : HasLaplace f s (m - G 0) :=
  hasLaplace_of_antideriv f G s m hG
    (integrableOn_Ioi_deriv_of_nonneg' (fun t _ => hG t)
      (fun t ht => mul_nonneg (Real.exp_pos _).le (hpos t ht)) hlim) hlim

/-- A power is beaten by a decaying exponential: `tⁿ e^{-st} → 0` for `s > 0`. -/
theorem tendsto_pow_mul_exp (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ => t ^ n * Real.exp (-s * t)) atTop (𝓝 0) := by
  simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) s hs

/-- A function of at most linear growth, times `e^{-st}` with `s > 0`, tends to zero. -/
theorem tendsto_exp_mul_of_linear_growth (f : ℝ → ℝ) (c0 c1 : ℝ) {s : ℝ} (hs : 0 < s)
    (h : ∀ t, 0 < t → |f t| ≤ c0 + c1 * t) :
    Tendsto (fun t => Real.exp (-s * t) * f t) atTop (𝓝 0) := by
  have h0 := tendsto_pow_mul_exp 0 hs
  have h1 := tendsto_pow_mul_exp 1 hs
  have hb : Tendsto (fun t : ℝ => c0 * (t ^ 0 * Real.exp (-s * t)) +
      c1 * (t ^ 1 * Real.exp (-s * t))) atTop (𝓝 0) := by
    simpa using (h0.const_mul c0).add (h1.const_mul c1)
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h2 := mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos (-s * t)).le
  simp only [pow_zero, pow_one, one_mul]
  nlinarith

/-- A continuous function dominated by one with a convergent transform has a convergent one. -/
theorem integrableOn_of_abs_le (f g : ℝ → ℝ) (s : ℝ) (hf : Continuous f)
    (hg : IntegrableOn (fun t => Real.exp (-s * t) * g t) (Ioi 0))
    (h : ∀ t, 0 < t → |f t| ≤ g t) :
    IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ioi 0) := by
  have hc : Continuous fun t => Real.exp (-s * t) * f t := by fun_prop
  refine Integrable.mono' hg hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (h t ht) (Real.exp_pos _).le

/-- **The derivative rule**: `L[f'](s) = s L[f](s) - f(0)`, by integration by parts on the
half-line; the hypotheses are the two convergences and `e^{-st} f(t) → 0`. -/
theorem laplace_deriv (f f' : ℝ → ℝ) (s : ℝ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hint : IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ioi 0))
    (hint' : IntegrableOn (fun t => Real.exp (-s * t) * f' t) (Ioi 0))
    (hlim : Tendsto (fun t => Real.exp (-s * t) * f t) atTop (𝓝 0)) :
    laplace f' s = s * laplace f s - f 0 := by
  have hG : ∀ t, HasDerivAt (fun t => Real.exp (-s * t) * f t)
      (Real.exp (-s * t) * f' t - s * (Real.exp (-s * t) * f t)) t := by
    intro t
    exact ((MatrixExp.hasDerivAt_exp_mul (-s) t).mul (hf t)).congr_deriv (by ring)
  have hi : IntegrableOn (fun t => Real.exp (-s * t) * f' t - s * (Real.exp (-s * t) * f t))
      (Ioi 0) := hint'.sub (hint.const_mul s)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hG t) hi hlim
  rw [integral_sub hint' (hint.const_mul s), integral_const_mul] at h
  unfold laplace
  simp only [neg_mul, mul_zero, Real.exp_zero, one_mul] at h ⊢
  linarith

/-- **The rule for the second derivative**: `L[f''](s) = s² L[f](s) - s f(0) - f'(0)`. -/
theorem laplace_deriv2 (f f' f'' : ℝ → ℝ) (s : ℝ) (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hint : IntegrableOn (fun t => Real.exp (-s * t) * f t) (Ioi 0))
    (hint' : IntegrableOn (fun t => Real.exp (-s * t) * f' t) (Ioi 0))
    (hint'' : IntegrableOn (fun t => Real.exp (-s * t) * f'' t) (Ioi 0))
    (hlim : Tendsto (fun t => Real.exp (-s * t) * f t) atTop (𝓝 0))
    (hlim' : Tendsto (fun t => Real.exp (-s * t) * f' t) atTop (𝓝 0)) :
    laplace f'' s = s ^ 2 * laplace f s - s * f 0 - f' 0 := by
  rw [laplace_deriv f' f'' s hf' hint' hint'' hlim', laplace_deriv f f' s hf hint hint' hlim]
  ring

/-! ## The table -/

/-- An antiderivative of `e^{-st} tⁿ` that vanishes at infinity; its value at `0` is
`-n!/s^{n+1}`. -/
theorem pow_antideriv (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ G : ℝ → ℝ, (∀ t, HasDerivAt G (Real.exp (-s * t) * t ^ n) t) ∧
      Tendsto G atTop (𝓝 0) ∧ G 0 = -(n.factorial / s ^ (n + 1)) := by
  have hs0 : s ≠ 0 := hs.ne'
  induction n with
  | zero =>
    refine ⟨fun t => -(Real.exp (-s * t) / s), fun t => ?_, ?_, by simp⟩
    · exact (((MatrixExp.hasDerivAt_exp_mul (-s) t).div_const s).neg).congr_deriv (by
        field_simp)
    · have := ((tendsto_pow_mul_exp 0 hs).div_const s).neg
      simpa using this
  | succ n ih =>
    obtain ⟨G, hG, hlim, h0⟩ := ih
    refine ⟨fun t => -(t ^ (n + 1) * Real.exp (-s * t) / s) + (n + 1) / s * G t,
      fun t => ?_, ?_, ?_⟩
    · have hp : HasDerivAt (fun t : ℝ => t ^ (n + 1)) ((n + 1 : ℝ) * t ^ n) t := by
        simpa using hasDerivAt_pow (n + 1) t
      exact (((hp.mul (MatrixExp.hasDerivAt_exp_mul (-s) t)).div_const s).neg.add
        ((hG t).const_mul ((n + 1 : ℝ) / s))).congr_deriv (by field_simp; ring)
    · have := ((tendsto_pow_mul_exp (n + 1) hs).div_const s).neg.add
        (hlim.const_mul ((n + 1 : ℝ) / s))
      simpa using this
    · simp only [h0, Nat.factorial_succ]
      push_cast
      field_simp
      ring

/-- `L[tⁿ](s) = n!/s^{n+1}` for `s > 0`. -/
theorem hasLaplace_pow (n : ℕ) {s : ℝ} (hs : 0 < s) :
    HasLaplace (fun t => t ^ n) s (n.factorial / s ^ (n + 1)) := by
  obtain ⟨G, hG, hlim, h0⟩ := pow_antideriv n hs
  have h := hasLaplace_of_antideriv_nonneg (fun t => t ^ n) G s 0 hG
    (fun t ht => pow_nonneg ht.le n) hlim
  rwa [h0, zero_sub, neg_neg] at h

/-- `L[1](s) = 1/s` for `s > 0`. -/
theorem hasLaplace_one {s : ℝ} (hs : 0 < s) : HasLaplace (fun _ => 1) s (1 / s) := by
  simpa using hasLaplace_pow 0 hs

/-- `L[t](s) = 1/s²` for `s > 0`. -/
theorem hasLaplace_id {s : ℝ} (hs : 0 < s) : HasLaplace (fun t => t) s (1 / s ^ 2) := by
  simpa using hasLaplace_pow 1 hs

/-- `L[e^{at}](s) = 1/(s - a)` for `s > a`: one pole, at `s = a`. -/
theorem hasLaplace_exp (a : ℝ) {s : ℝ} (hs : a < s) :
    HasLaplace (fun t => Real.exp (a * t)) s (1 / (s - a)) := by
  simpa using (hasLaplace_one (sub_pos.mpr hs)).shift a

/-- `L[tⁿ e^{at}](s) = n!/(s - a)^{n+1}` for `s > a`: a pole of the order `n + 1`. -/
theorem hasLaplace_pow_mul_exp (n : ℕ) (a : ℝ) {s : ℝ} (hs : a < s) :
    HasLaplace (fun t => Real.exp (a * t) * t ^ n) s (n.factorial / (s - a) ^ (n + 1)) :=
  (hasLaplace_pow n (sub_pos.mpr hs)).shift a

/-- `L[t e^{at}](s) = 1/(s - a)²` for `s > a`: a double pole. -/
theorem hasLaplace_mul_exp (a : ℝ) {s : ℝ} (hs : a < s) :
    HasLaplace (fun t => Real.exp (a * t) * t) s (1 / (s - a) ^ 2) := by
  simpa using hasLaplace_pow_mul_exp 1 a hs

/-- The derivative of `sin ωt`. -/
theorem hasDerivAt_sin_mul (ω t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sin (ω * u)) (ω * Real.cos (ω * t)) t := by
  have hl : HasDerivAt (fun u : ℝ => ω * u) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  exact hl.sin.congr_deriv (by ring)

/-- The derivative of `cos ωt`. -/
theorem hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun u : ℝ => Real.cos (ω * u)) (-(ω * Real.sin (ω * t))) t := by
  have hl : HasDerivAt (fun u : ℝ => ω * u) ω t := by simpa using (hasDerivAt_id t).const_mul ω
  exact hl.cos.congr_deriv (by ring)

/-- `L[sin ωt](s) = ω/(s² + ω²)` for `s > 0`. -/
theorem hasLaplace_sin (ω : ℝ) {s : ℝ} (hs : 0 < s) :
    HasLaplace (fun t => Real.sin (ω * t)) s (ω / (s ^ 2 + ω ^ 2)) := by
  have hd : s ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have h := hasLaplace_of_antideriv (fun t => Real.sin (ω * t))
    (fun t => -(Real.exp (-s * t) * (s * Real.sin (ω * t) + ω * Real.cos (ω * t))) /
      (s ^ 2 + ω ^ 2)) s 0
    (fun t => ((((MatrixExp.hasDerivAt_exp_mul (-s) t).mul
      (((hasDerivAt_sin_mul ω t).const_mul s).add ((hasDerivAt_cos_mul ω t).const_mul ω))).neg).div_const
        (s ^ 2 + ω ^ 2)).congr_deriv (by
          simp only [Pi.add_apply]; field_simp; ring))
    (integrableOn_of_abs_le _ (fun _ => 1) s (by fun_prop) (hasLaplace_one hs).1
      (fun t _ => Real.abs_sin_le_one _))
    (by
      have := (tendsto_exp_mul_of_linear_growth
        (fun t => s * Real.sin (ω * t) + ω * Real.cos (ω * t)) (|s| + |ω|) 0 hs (fun t _ => by
          have h1 := Real.abs_sin_le_one (ω * t)
          have h2 := Real.abs_cos_le_one (ω * t)
          calc |s * Real.sin (ω * t) + ω * Real.cos (ω * t)|
              ≤ |s * Real.sin (ω * t)| + |ω * Real.cos (ω * t)| := abs_add_le _ _
            _ = |s| * |Real.sin (ω * t)| + |ω| * |Real.cos (ω * t)| := by rw [abs_mul, abs_mul]
            _ ≤ |s| + |ω| + 0 * t := by nlinarith [abs_nonneg s, abs_nonneg ω])).neg.div_const
              (s ^ 2 + ω ^ 2)
      simpa using this)
  convert h using 1
  simp; field_simp

/-- `L[cos ωt](s) = s/(s² + ω²)` for `s > 0`. -/
theorem hasLaplace_cos (ω : ℝ) {s : ℝ} (hs : 0 < s) :
    HasLaplace (fun t => Real.cos (ω * t)) s (s / (s ^ 2 + ω ^ 2)) := by
  have hd : s ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have h := hasLaplace_of_antideriv (fun t => Real.cos (ω * t))
    (fun t => -(Real.exp (-s * t) * (s * Real.cos (ω * t) - ω * Real.sin (ω * t))) /
      (s ^ 2 + ω ^ 2)) s 0
    (fun t => ((((MatrixExp.hasDerivAt_exp_mul (-s) t).mul
      (((hasDerivAt_cos_mul ω t).const_mul s).sub ((hasDerivAt_sin_mul ω t).const_mul ω))).neg).div_const
        (s ^ 2 + ω ^ 2)).congr_deriv (by
          simp only [Pi.sub_apply]; field_simp; ring))
    (integrableOn_of_abs_le _ (fun _ => 1) s (by fun_prop) (hasLaplace_one hs).1
      (fun t _ => Real.abs_cos_le_one _))
    (by
      have := (tendsto_exp_mul_of_linear_growth
        (fun t => s * Real.cos (ω * t) - ω * Real.sin (ω * t)) (|s| + |ω|) 0 hs (fun t _ => by
          have h1 := Real.abs_sin_le_one (ω * t)
          have h2 := Real.abs_cos_le_one (ω * t)
          calc |s * Real.cos (ω * t) - ω * Real.sin (ω * t)|
              ≤ |s * Real.cos (ω * t)| + |ω * Real.sin (ω * t)| := abs_sub _ _
            _ = |s| * |Real.cos (ω * t)| + |ω| * |Real.sin (ω * t)| := by rw [abs_mul, abs_mul]
            _ ≤ |s| + |ω| + 0 * t := by nlinarith [abs_nonneg s, abs_nonneg ω])).neg.div_const
              (s ^ 2 + ω ^ 2)
      simpa using this)
  convert h using 1
  simp; field_simp

/-- A pointwise bound: `|t sin x| ≤ t` for `t > 0`. -/
theorem abs_mul_sin_le (t x : ℝ) (ht : 0 < t) : |t * Real.sin x| ≤ t := by
  rw [abs_mul, abs_of_pos ht]; exact mul_le_of_le_one_right ht.le (Real.abs_sin_le_one x)

/-- A pointwise bound: `|t cos x| ≤ t` for `t > 0`. -/
theorem abs_mul_cos_le (t x : ℝ) (ht : 0 < t) : |t * Real.cos x| ≤ t := by
  rw [abs_mul, abs_of_pos ht]; exact mul_le_of_le_one_right ht.le (Real.abs_cos_le_one x)

/-- `L[t sin ωt](s) = 2ωs/(s² + ω²)²` for `s > 0`: a double pair of poles, found from the rule
for the second derivative, because `(t sin ωt)'' = 2ω cos ωt - ω² t sin ωt`. -/
theorem hasLaplace_mul_sin (ω : ℝ) {s : ℝ} (hs : 0 < s) :
    HasLaplace (fun t => t * Real.sin (ω * t)) s (2 * ω * s / (s ^ 2 + ω ^ 2) ^ 2) := by
  have hd : s ^ 2 + ω ^ 2 ≠ 0 := by positivity
  have hlin : ∀ c0 c1 : ℝ, IntegrableOn (fun t => Real.exp (-s * t) * (c0 * 1 + c1 * t)) (Ioi 0) :=
    fun c0 c1 => (((hasLaplace_one hs).const_mul c0).add ((hasLaplace_id hs).const_mul c1)).1
  have hf : ∀ t, HasDerivAt (fun t => t * Real.sin (ω * t))
      (Real.sin (ω * t) + ω * (t * Real.cos (ω * t))) t := fun t =>
    ((hasDerivAt_id t).mul (hasDerivAt_sin_mul ω t)).congr_deriv (by simp only [id]; ring)
  have hf' : ∀ t, HasDerivAt (fun t => Real.sin (ω * t) + ω * (t * Real.cos (ω * t)))
      (2 * ω * Real.cos (ω * t) + -ω ^ 2 * (t * Real.sin (ω * t))) t := fun t =>
    ((hasDerivAt_sin_mul ω t).add
      (((hasDerivAt_id t).mul (hasDerivAt_cos_mul ω t)).const_mul ω)).congr_deriv (by
        simp only [id]; ring)
  have b0 : ∀ t : ℝ, 0 < t → |t * Real.sin (ω * t)| ≤ 0 * 1 + 1 * t := fun t ht => by
    have := abs_mul_sin_le t (ω * t) ht; linarith
  have b1 : ∀ t : ℝ, 0 < t → |Real.sin (ω * t) + ω * (t * Real.cos (ω * t))| ≤ 1 * 1 + |ω| * t :=
    fun t ht => by
      have h1 := Real.abs_sin_le_one (ω * t)
      have h2 := mul_le_mul_of_nonneg_left (abs_mul_cos_le t (ω * t) ht) (abs_nonneg ω)
      have h3 := abs_add_le (Real.sin (ω * t)) (ω * (t * Real.cos (ω * t)))
      rw [abs_mul ω] at h3
      linarith
  have b2 : ∀ t : ℝ, 0 < t →
      |2 * ω * Real.cos (ω * t) + -ω ^ 2 * (t * Real.sin (ω * t))| ≤ 2 * |ω| * 1 + ω ^ 2 * t :=
    fun t ht => by
      have h1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (ω * t)) (abs_nonneg (2 * ω))
      have h2 := mul_le_mul_of_nonneg_left (abs_mul_sin_le t (ω * t) ht) (sq_nonneg ω)
      have h3 := abs_add_le (2 * ω * Real.cos (ω * t)) (-ω ^ 2 * (t * Real.sin (ω * t)))
      rw [abs_mul (2 * ω), abs_mul (-ω ^ 2), abs_neg, abs_of_nonneg (sq_nonneg ω), abs_mul 2,
        abs_of_pos (by norm_num : (0:ℝ) < 2)] at h3
      rw [abs_mul 2, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h1
      linarith
  have i0 := integrableOn_of_abs_le _ _ s (by fun_prop) (hlin 0 1) b0
  have i1 := integrableOn_of_abs_le _ _ s (by fun_prop) (hlin 1 |ω|) b1
  have i2 := integrableOn_of_abs_le _ _ s (by fun_prop) (hlin (2 * |ω|) (ω ^ 2)) b2
  have l0 := tendsto_exp_mul_of_linear_growth (fun t => t * Real.sin (ω * t)) 0 1 hs
    (fun t ht => by have := b0 t ht; linarith)
  have l1 := tendsto_exp_mul_of_linear_growth
    (fun t => Real.sin (ω * t) + ω * (t * Real.cos (ω * t))) 1 |ω| hs
    (fun t ht => by have := b1 t ht; linarith)
  have key := laplace_deriv2 _ _ _ s hf hf' i0 i1 i2 l0 l1
  have hF : HasLaplace (fun t => t * Real.sin (ω * t)) s
      (laplace (fun t => t * Real.sin (ω * t)) s) := ⟨i0, rfl⟩
  have hL := (((hasLaplace_cos ω hs).const_mul (2 * ω)).add (hF.const_mul (-ω ^ 2))).2
  rw [hL] at key
  simp only [zero_mul, mul_zero, Real.sin_zero, sub_zero, add_zero] at key
  refine ⟨i0, ?_⟩
  have e : laplace (fun t => t * Real.sin (ω * t)) s * (s ^ 2 + ω ^ 2) =
      2 * ω * (s / (s ^ 2 + ω ^ 2)) := by linarith
  rw [eq_div_iff (by positivity), sq, ← mul_assoc, e]
  field_simp

/-- The scalar resolvent: the transform of `e^{at}` is `(s - a)⁻¹`. -/
theorem resolvent_scalar (a : ℝ) {s : ℝ} (hs : a < s) :
    laplace (fun t => Real.exp (a * t)) s = (s - a)⁻¹ := by
  rw [(hasLaplace_exp a hs).eq, one_div]

/-- The resolvent of a rotation: the transforms of the entries of `e^{tJ}` form the inverse of
`s - J`, for `J = !![0, -1; 1, 0]` and `s > 0`. -/
theorem resolvent_rotation {s : ℝ} (hs : 0 < s) :
    (s • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![0, -1; 1, 0]) *
      Matrix.of (fun i j => laplace (fun t => (NormedSpace.exp (t • !![(0:ℝ), -1; 1, 0])) i j) s)
      = 1 := by
  have hd : s ^ 2 + 1 ≠ 0 := by positivity
  have hc : laplace (fun t => Real.cos t) s = s / (s ^ 2 + 1) := by
    simpa using (hasLaplace_cos 1 hs).eq
  have hsn : laplace (fun t => Real.sin t) s = 1 / (s ^ 2 + 1) := by
    simpa using (hasLaplace_sin 1 hs).eq
  have hns : laplace (fun t => -Real.sin t) s = -(1 / (s ^ 2 + 1)) := by
    simpa using ((hasLaplace_sin 1 hs).const_mul (-1)).eq
  simp only [MatrixExp.exp_rotation]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hsn, hns] <;> field_simp <;> ring

/-! ## The resolvent of every matrix and of every bounded operator -/

section Resolvent
open NormedSpace

/-- **The resolvent is the Laplace transform of the propagator**, in every complex Banach algebra: matrices, or the
bounded operators on a Banach space. If `‖e^{ta}‖ ≤ M e^{ωt}` for `t ≥ 0` and `Re s > ω`, then `s` is not in the
spectrum of `a`, the integral converges absolutely, and it is the inverse of `s - a`. -/
theorem resolvent_banach {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (a : 𝔸) {M ω : ℝ} (hM : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • a)‖ ≤ M * Real.exp (ω * t))
    {s : ℂ} (hs : ω < s.re) :
    s ∉ spectrum ℂ a ∧
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) • exp ((t : ℂ) • a)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) • exp ((t : ℂ) • a) = resolvent a s := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ 𝔸
  set F : ℝ → 𝔸 := fun t => Complex.exp (-s * t) • exp ((t : ℂ) • a) with hF
  set c : 𝔸 := algebraMap ℂ 𝔸 s - a with hc
  have hcont : Continuous F := by
    have h1 : Continuous fun t : ℝ => exp ((t : ℂ) • a) := exp_continuous.comp (by fun_prop)
    exact (by fun_prop : Continuous fun t : ℝ => Complex.exp (-s * t)).smul h1
  have hM0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (hM 0 le_rfl)
    simpa using this
  have hbound : ∀ t : ℝ, 0 ≤ t → ‖F t‖ ≤ M * Real.exp (-(s.re - ω) * t) := by
    intro t ht
    have h1 : ‖Complex.exp (-s * t)‖ = Real.exp (-s.re * t) := by
      rw [Complex.norm_exp]; simp
    calc ‖F t‖ ≤ ‖Complex.exp (-s * t)‖ * ‖exp ((t : ℂ) • a)‖ := norm_smul_le _ _
      _ ≤ Real.exp (-s.re * t) * (M * Real.exp (ω * t)) := by
          rw [h1]; gcongr; exact hM t ht
      _ = M * Real.exp (-(s.re - ω) * t) := by
          rw [show -(s.re - ω) * t = -s.re * t + ω * t by ring, Real.exp_add]; ring
  have hint : IntegrableOn F (Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => M * Real.exp (-(s.re - ω) * t)) (Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < s.re - ω)).const_mul M
    refine h1.mono' hcont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hbound t (le_of_lt ht)
  have hderiv : ∀ t : ℝ, HasDerivAt F (-(c * F t)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => exp ((t : ℂ) • a)) (a * exp ((t : ℂ) • a)) t := by
      have h5 := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) a (t : ℂ)).scomp t
        Complex.ofRealCLM.hasDerivAt
      simpa [Function.comp_def] using h5
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-s * t)) (-s * Complex.exp (-s * t)) t := by
      have h3 : HasDerivAt (fun z : ℂ => Complex.exp (-s * z)) (Complex.exp (-s * t) * (-s)) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_mul (-s)).cexp
      have := h3.comp_ofReal
      rwa [mul_comm] at this
    have h4 := h2.smul h1
    convert h4 using 1
    simp only [hF, hc, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      mul_smul_comm]
    module
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => M * Real.exp (-(s.re - ω) * t)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun t : ℝ => (s.re - ω) * t) atTop atTop :=
        tendsto_id.const_mul_atTop (by linarith)
      have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul M
      rw [mul_zero] at h3
      refine h3.congr fun t => ?_
      rw [Function.comp_apply, neg_mul]
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht using hbound t ht
  have hF0 : F 0 = 1 := by simp [hF]
  have hmain : c * ∫ t in Ioi (0 : ℝ), F t = 1 := by
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hderiv t)
      ((hint.const_mul c).neg) hlim
    rw [hF0, integral_neg, integral_const_mul_of_integrable hint] at h1
    simpa using h1
  have hmain' : (∫ t in Ioi (0 : ℝ), F t) * c = 1 := by
    have hcomm : ∀ t, c * F t = F t * c := by
      intro t
      have h1 : Commute c (exp ((t : ℂ) • a)) :=
        ((Commute.sub_left (Algebra.commutes s a) (Commute.refl a)).smul_right _).exp_right
      rw [hF]
      simp only [mul_smul_comm, smul_mul_assoc]
      rw [h1.eq]
    rw [← integral_mul_const_of_integrable hint, ← hmain,
      ← integral_const_mul_of_integrable hint]
    exact integral_congr_ae (Eventually.of_forall fun t => (hcomm t).symm)
  let u : 𝔸ˣ := ⟨c, ∫ t in Ioi (0 : ℝ), F t, hmain, hmain'⟩
  have hu : IsUnit c := ⟨u, rfl⟩
  refine ⟨fun h => (spectrum.mem_iff.mp h) hu, hint, ?_⟩
  rw [resolvent, show algebraMap ℂ 𝔸 s - a = (u : 𝔸) from rfl, Ring.inverse_unit]
  rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.Operator in
/-- **The resolvent of a matrix, entry by entry.** For every complex square
matrix `A` and every `s` to the right of all its eigenvalues the transforms of
the entries of `e^{tA}` are the entries of `(s - A)⁻¹`. -/
theorem resolvent_matrix (A : Matrix n n ℂ) {s : ℂ}
    (hs : ∀ l ∈ spectrum ℂ A, l.re < s.re) (i j : n) :
    IntegrableOn (fun t : ℝ =>
      Complex.exp (-s * t) * exp ((t : ℂ) • A) i j) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * exp ((t : ℂ) • A) i j =
      (s • (1 : Matrix n n ℂ) - A)⁻¹ i j := by
  obtain ⟨ω, hω, h⟩ := MatrixExp.exists_rate A hs
  obtain ⟨M, -, hM⟩ := MatrixExp.growth_bound A h
  obtain ⟨-, hi, he⟩ := resolvent_banach A hM hω
  let e : Matrix n n ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  refine ⟨e.integrable_comp hi, ?_⟩
  have h1 := e.integral_comp_comm hi
  rw [he, resolvent, ← Matrix.nonsing_inv_eq_ringInverse] at h1
  rw [← Algebra.algebraMap_eq_smul_one]
  exact h1

end Resolvent

/-! ## The worked examples of the lesson, checked without the transform -/

/-- A first-order equation `y' + a y = b`, `y(0) = y₀`: the solution in closed form. -/
theorem first_order_solves (a b y0 t : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun u => b / a + (y0 - b / a) * Real.exp (-a * u))
      (b - a * (b / a + (y0 - b / a) * Real.exp (-a * t))) t ∧
    b / a + (y0 - b / a) * Real.exp (-a * 0) = y0 := by
  refine ⟨?_, by simp⟩
  exact (((MatrixExp.hasDerivAt_exp_mul (-a) t).const_mul (y0 - b / a)).const_add (b / a)).congr_deriv
    (by field_simp; ring)

/-- The charging capacitor of the lesson: `y = 3 - 2e^{-2t}` solves `y' + 2y = 6`, `y(0) = 1`. -/
theorem rc_solves (t : ℝ) :
    HasDerivAt (fun u => 3 - 2 * Real.exp (-2 * u)) (6 - 2 * (3 - 2 * Real.exp (-2 * t))) t ∧
    3 - 2 * Real.exp (-2 * 0) = (1 : ℝ) := by
  refine ⟨?_, by norm_num⟩
  exact (((MatrixExp.hasDerivAt_exp_mul (-2) t).const_mul 2).const_sub 3).congr_deriv (by ring)

/-- Its partial fractions: `(s + 6)/(s(s + 2)) = 3/s - 2/(s + 2)`. -/
theorem rc_partial_fractions (s : ℝ) (h0 : s ≠ 0) (h2 : s + 2 ≠ 0) :
    (s + 6) / (s * (s + 2)) = 3 / s - 2 / (s + 2) := by
  field_simp; ring

/-- Its transform, from the table: `L[3 - 2e^{-2t}](s) = (s + 6)/(s(s + 2))` for `s > 0`. -/
theorem rc_transform {s : ℝ} (hs : 0 < s) :
    HasLaplace (fun t => 3 - 2 * Real.exp (-2 * t)) s ((s + 6) / (s * (s + 2))) := by
  have h := ((hasLaplace_one hs).const_mul 3).add
    ((hasLaplace_exp (-2) (by linarith : (-2:ℝ) < s)).const_mul (-2))
  have hs2 : s + 2 ≠ 0 := by positivity
  have hs0 : s ≠ 0 := hs.ne'
  convert h using 1
  · ext t; ring
  · rw [show s - -2 = s + 2 by ring]; field_simp; ring

/-- The response of the oscillator `y'' + 2y' + 5y = 5` to a unit step, from rest. -/
noncomputable def stepResponse (t : ℝ) : ℝ :=
  1 - Real.exp (-1 * t) * (Real.cos (2 * t) + Real.sin (2 * t) / 2)

/-- Its derivative, the response to a unit impulse of the size `5`. -/
noncomputable def impulseResponse (t : ℝ) : ℝ := 5 / 2 * (Real.exp (-1 * t) * Real.sin (2 * t))

/-- The step response solves `y'' + 2y' + 5y = 5`: `y' = h` and `h' = 5 - 2h - 5y`. -/
theorem step_solves (t : ℝ) :
    HasDerivAt stepResponse (impulseResponse t) t ∧
    HasDerivAt impulseResponse (5 - 2 * impulseResponse t - 5 * stepResponse t) t := by
  constructor
  · exact (((MatrixExp.hasDerivAt_exp_mul (-1) t).mul
      ((hasDerivAt_cos_mul 2 t).add ((hasDerivAt_sin_mul 2 t).div_const 2))).const_sub 1).congr_deriv
        (by unfold impulseResponse; simp only [Pi.add_apply]; ring)
  · exact (((MatrixExp.hasDerivAt_exp_mul (-1) t).mul (hasDerivAt_sin_mul 2 t)).const_mul
      (5 / 2)).congr_deriv (by unfold impulseResponse stepResponse; ring)

/-- It starts from rest: `y(0) = 0`, `y'(0) = 0`. -/
theorem step_initial : stepResponse 0 = 0 ∧ impulseResponse 0 = 0 := by
  simp [stepResponse, impulseResponse]

/-- The first peak is at `t = π/2`, where `y' = 0` and `y = 1 + e^{-π/2}`. -/
theorem step_peak :
    impulseResponse (Real.pi / 2) = 0 ∧
    stepResponse (Real.pi / 2) = 1 + Real.exp (-1 * (Real.pi / 2)) := by
  have e : 2 * (Real.pi / 2) = Real.pi := by ring
  simp [stepResponse, impulseResponse, e]

/-- The envelope: `|y(t) - 1| ≤ (3/2) e^{-t}`. -/
theorem step_envelope (t : ℝ) : |stepResponse t - 1| ≤ 3 / 2 * Real.exp (-1 * t) := by
  have h1 := Real.abs_cos_le_one (2 * t)
  have h2 := Real.abs_sin_le_one (2 * t)
  have h3 : |Real.cos (2 * t) + Real.sin (2 * t) / 2| ≤ 3 / 2 := by
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have he := Real.exp_pos (-1 * t)
  unfold stepResponse
  rw [show 1 - Real.exp (-1 * t) * (Real.cos (2 * t) + Real.sin (2 * t) / 2) - 1 =
    -(Real.exp (-1 * t) * (Real.cos (2 * t) + Real.sin (2 * t) / 2)) by ring, abs_neg, abs_mul,
    abs_of_pos he]
  nlinarith

/-- The final value: the step response tends to `1`. -/
theorem step_tendsto : Tendsto stepResponse atTop (𝓝 1) := by
  have h0 : Tendsto (fun t : ℝ => 3 / 2 * Real.exp (-1 * t)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_mul_exp 0 one_pos).const_mul (3 / 2)
  have h1 : Tendsto (fun t => stepResponse t - 1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by simpa [Real.norm_eq_abs] using step_envelope t) h0
  simpa using h1.add_const 1

/-- Its partial fractions: `5/(s(s² + 2s + 5)) = 1/s - (s + 2)/((s + 1)² + 4)`. -/
theorem step_partial_fractions (s : ℝ) (h0 : s ≠ 0) :
    5 / (s * (s ^ 2 + 2 * s + 5)) = 1 / s - (s + 2) / ((s + 1) ^ 2 + 4) := by
  have h1 : s ^ 2 + 2 * s + 5 ≠ 0 := by nlinarith [sq_nonneg (s + 1)]
  rw [show (s + 1) ^ 2 + 4 = s ^ 2 + 2 * s + 5 by ring, div_sub_div _ _ h0 h1,
    div_eq_div_iff (mul_ne_zero h0 h1) (mul_ne_zero h0 h1)]
  ring

/-- The transfer function is the transform of the impulse response:
`L[(5/2) e^{-t} sin 2t](s) = 5/(s² + 2s + 5)` for `s > -1`. -/
theorem impulse_transform {s : ℝ} (hs : -1 < s) :
    HasLaplace impulseResponse s (5 / (s ^ 2 + 2 * s + 5)) := by
  have h := (((hasLaplace_sin 2 (by linarith : (0:ℝ) < s - -1)).shift (-1))).const_mul (5 / 2)
  have h1 : s ^ 2 + 2 * s + 5 ≠ 0 := by nlinarith [sq_nonneg (s + 1)]
  convert h using 1
  · rfl
  · rw [show (s - -1) ^ 2 + 2 ^ 2 = s ^ 2 + 2 * s + 5 by ring]; field_simp

/-- The transform of the step response: `5/(s(s² + 2s + 5))` for `s > 0`. -/
theorem step_transform {s : ℝ} (hs : 0 < s) :
    HasLaplace stepResponse s (5 / (s * (s ^ 2 + 2 * s + 5))) := by
  have hs1 : (0:ℝ) < s - -1 := by linarith
  have h := (hasLaplace_one hs).add
    ((((hasLaplace_cos 2 hs1).add ((hasLaplace_sin 2 hs1).const_mul (1 / 2))).shift (-1)).const_mul
      (-1))
  have h1 : s ^ 2 + 2 * s + 5 ≠ 0 := by nlinarith [sq_nonneg (s + 1)]
  have h2 : (s - -1) ^ 2 + 2 ^ 2 ≠ 0 := by positivity
  convert h using 1
  · ext t; unfold stepResponse; ring
  · field_simp; ring

/-- The poles of the oscillator: `-1 ± 2i` are the roots of `s² + 2s + 5`, in the left
half-plane. -/
theorem oscillator_poles :
    (-1 + 2 * Complex.I) ^ 2 + 2 * (-1 + 2 * Complex.I) + 5 = 0 ∧
    (-1 - 2 * Complex.I) ^ 2 + 2 * (-1 - 2 * Complex.I) + 5 = 0 ∧
    (-1 + 2 * Complex.I).re < 0 := by
  refine ⟨?_, ?_, by simp⟩
  · linear_combination (4 : ℂ) * Complex.I_sq
  · linear_combination (4 : ℂ) * Complex.I_sq

/-- Resonance: `y = t sin 2t / 4` solves `y'' + 4y = cos 2t` from rest. -/
theorem resonance_solves (t : ℝ) :
    HasDerivAt (fun u => u * Real.sin (2 * u) / 4)
      (Real.sin (2 * t) / 4 + t * Real.cos (2 * t) / 2) t ∧
    HasDerivAt (fun u => Real.sin (2 * u) / 4 + u * Real.cos (2 * u) / 2)
      (Real.cos (2 * t) - 4 * (t * Real.sin (2 * t) / 4)) t := by
  constructor
  · exact (((hasDerivAt_id t).mul (hasDerivAt_sin_mul 2 t)).div_const 4).congr_deriv (by
      simp only [id]; ring)
  · exact (((hasDerivAt_sin_mul 2 t).div_const 4).add
      (((hasDerivAt_id t).mul (hasDerivAt_cos_mul 2 t)).div_const 2)).congr_deriv (by
        simp only [id]; ring)

/-- Its transform has a double pair of poles: `L[t sin 2t / 4](s) = s/(s² + 4)²`. -/
theorem resonance_transform {s : ℝ} (hs : 0 < s) :
    HasLaplace (fun t => t * Real.sin (2 * t) / 4) s (s / (s ^ 2 + 4) ^ 2) := by
  have h := (hasLaplace_mul_sin 2 hs).const_mul (1 / 4)
  have h1 : s ^ 2 + 4 ≠ 0 := by positivity
  have h2 : s ^ 2 + 2 ^ 2 ≠ 0 := by positivity
  convert h using 1
  · ext t; ring
  · field_simp; ring

/-- A convolution computed: `∫₀ᵗ e^{a(t-u)} e^{bu} du = (e^{at} - e^{bt})/(a - b)`. -/
theorem convolution_exp (a b t : ℝ) (hab : a ≠ b) :
    ∫ u in (0:ℝ)..t, Real.exp (a * (t - u)) * Real.exp (b * u) =
      (Real.exp (a * t) - Real.exp (b * t)) / (a - b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hd : ∀ u ∈ Set.uIcc 0 t, HasDerivAt
      (fun u => Real.exp (a * t) * Real.exp ((b - a) * u) / (b - a))
      (Real.exp (a * (t - u)) * Real.exp (b * u)) u := fun u _ =>
    (((MatrixExp.hasDerivAt_exp_mul (b - a) u).const_mul (Real.exp (a * t))).div_const
      (b - a)).congr_deriv (by
        rw [← Real.exp_add, mul_div_assoc, mul_div_cancel_left₀ _ hba, ← Real.exp_add]
        congr 1; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have e : Real.exp (a * t) * Real.exp ((b - a) * t) = Real.exp (b * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [e]; simp
  field_simp; ring

/-- The convolution rule in this case: the transform of `e^{at} * e^{bt}` is the product
`1/(s - a) · 1/(s - b)`. -/
theorem convolution_rule_exp (a b : ℝ) (hab : a ≠ b) {s : ℝ} (ha : a < s) (hb : b < s) :
    HasLaplace (fun t => (Real.exp (a * t) - Real.exp (b * t)) / (a - b)) s
      (1 / (s - a) * (1 / (s - b))) := by
  have h := ((hasLaplace_exp a ha).add ((hasLaplace_exp b hb).const_mul (-1))).const_mul (1 / (a - b))
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h1 : s - a ≠ 0 := (sub_pos.mpr ha).ne'
  have h2 : s - b ≠ 0 := (sub_pos.mpr hb).ne'
  convert h using 1
  · ext t; field_simp; ring
  · field_simp; ring

/-! ## The Z-transform -/

/-- The Z-transform of a sequence at a real `z`: `∑ xₙ / zⁿ`. -/
noncomputable def ztransform (x : ℕ → ℝ) (z : ℝ) : ℝ := ∑' n, x n / z ^ n

/-- The series of `aⁿ/zⁿ` converges for `|z| > |a|`. -/
theorem summable_geometric_div (a z : ℝ) (h : |a| < |z|) :
    Summable (fun n : ℕ => a ^ n / z ^ n) := by
  have hz : 0 < |z| := lt_of_le_of_lt (abs_nonneg a) h
  have hr : |a / z| < 1 := by rw [abs_div]; exact (div_lt_one hz).mpr h
  simpa [div_pow] using summable_geometric_of_abs_lt_one hr

/-- `Z[aⁿ](z) = z/(z - a)` for `|z| > |a|`: one pole, at `z = a`. -/
theorem ztransform_geometric (a z : ℝ) (h : |a| < |z|) :
    ztransform (fun n => a ^ n) z = z / (z - a) := by
  have hz : 0 < |z| := lt_of_le_of_lt (abs_nonneg a) h
  have hz0 : z ≠ 0 := abs_pos.mp hz
  have hr : |a / z| < 1 := by rw [abs_div]; exact (div_lt_one hz).mpr h
  have hza : z - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ h)
  unfold ztransform
  simp_rw [← div_pow]
  rw [tsum_geometric_of_abs_lt_one hr, show 1 - a / z = (z - a) / z by field_simp, inv_div]

/-- The unit step: `Z[1](z) = z/(z - 1)` for `|z| > 1`. -/
theorem ztransform_one (z : ℝ) (h : 1 < |z|) : ztransform (fun _ => 1) z = z / (z - 1) := by
  simpa using ztransform_geometric 1 z (by simpa using h)

/-- `Z[n aⁿ](z) = az/(z - a)²` for `|z| > |a|`: a double pole. -/
theorem ztransform_mul_geometric (a z : ℝ) (h : |a| < |z|) :
    ztransform (fun n => n * a ^ n) z = a * z / (z - a) ^ 2 := by
  have hz : 0 < |z| := lt_of_le_of_lt (abs_nonneg a) h
  have hz0 : z ≠ 0 := abs_pos.mp hz
  have hr : ‖a / z‖ < 1 := by rw [Real.norm_eq_abs, abs_div]; exact (div_lt_one hz).mpr h
  have hza : z - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ h)
  unfold ztransform
  have e : ∀ n : ℕ, (n : ℝ) * a ^ n / z ^ n = n * (a / z) ^ n := fun n => by rw [div_pow]; ring
  simp_rw [e]
  rw [tsum_coe_mul_geometric_of_norm_lt_one hr]
  field_simp

/-- The shifted series converges when the series does. -/
theorem summable_shift (x : ℕ → ℝ) (z : ℝ) (hz : z ≠ 0) (hx : Summable fun n => x n / z ^ n) :
    Summable fun n => x (n + 1) / z ^ n := by
  have h := ((summable_nat_add_iff 1).mpr hx).mul_left z
  refine h.congr (fun n => ?_)
  rw [pow_succ]; field_simp

/-- **The advance rule**: `Z[x_{n+1}](z) = z X(z) - z x₀`. -/
theorem ztransform_shift (x : ℕ → ℝ) (z : ℝ) (hz : z ≠ 0)
    (hx : Summable fun n => x n / z ^ n) :
    ztransform (fun n => x (n + 1)) z = z * ztransform x z - z * x 0 := by
  unfold ztransform
  rw [hx.tsum_eq_zero_add]
  have e : ∀ n, x (n + 1) / z ^ (n + 1) = z⁻¹ * (x (n + 1) / z ^ n) := fun n => by
    rw [pow_succ]; field_simp
  simp_rw [e, tsum_mul_left]
  simp only [pow_zero, div_one]
  field_simp; ring

/-- **The rule for two steps**: `Z[x_{n+2}](z) = z² X(z) - z² x₀ - z x₁`. -/
theorem ztransform_shift2 (x : ℕ → ℝ) (z : ℝ) (hz : z ≠ 0) (hx : Summable fun n => x n / z ^ n) :
    ztransform (fun n => x (n + 2)) z = z ^ 2 * ztransform x z - z ^ 2 * x 0 - z * x 1 := by
  have h := ztransform_shift (fun n => x (n + 1)) z hz (summable_shift x z hz hx)
  rw [ztransform_shift x z hz hx] at h
  simp only [zero_add] at h
  rw [show (fun n => x (n + 2)) = fun n => x (n + 1 + 1) from rfl, h]; ring

/-! ## Fibonacci -/

/-- The recurrence: `F_{n+2} = F_{n+1} + F_n`, with `F₀ = 0`, `F₁ = 1`. -/
theorem fib_recurrence (n : ℕ) :
    Nat.fib (n + 2) = Nat.fib (n + 1) + Nat.fib n ∧ Nat.fib 0 = 0 ∧ Nat.fib 1 = 1 := by
  refine ⟨by rw [Nat.fib_add_two, add_comm], rfl, rfl⟩

/-- **Binet's formula** (Mathlib's `Real.coe_fib_eq`): `Fₙ = (φⁿ - ψⁿ)/√5`. -/
theorem fib_binet (n : ℕ) :
    (Nat.fib n : ℝ) = (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 :=
  Real.coe_fib_eq n

/-- The second root is inside the unit disc: `|ψ| < 1`. -/
theorem goldenConj_abs_lt_one : |Real.goldenConj| < 1 :=
  abs_lt.mpr ⟨Real.neg_one_lt_goldenConj, by linarith [Real.goldenConj_neg]⟩

/-- The poles of the transform: `φ` and `ψ` are the roots of `z² - z - 1`, and `φ > 1`. -/
theorem fib_poles :
    Real.goldenRatio ^ 2 - Real.goldenRatio - 1 = 0 ∧
    Real.goldenConj ^ 2 - Real.goldenConj - 1 = 0 ∧ 1 < Real.goldenRatio := by
  refine ⟨by rw [Real.goldenRatio_sq]; ring, by rw [Real.goldenConj_sq]; ring,
    Real.one_lt_goldenRatio⟩

/-- The algebra behind the transform of the Fibonacci numbers: two simple fractions with the
sum `1` and the product `-1` of the roots. -/
theorem binet_algebra (p q r z : ℝ) (h1 : p + q = 1) (h2 : p * q = -1) (h3 : p - q = r)
    (hr : r ≠ 0) (hp : z - p ≠ 0) (hq : z - q ≠ 0) :
    r⁻¹ * (z / (z - p) - z / (z - q)) = z / (z ^ 2 - z - 1) := by
  subst h3
  have e : z ^ 2 - z - 1 = (z - p) * (z - q) := by linear_combination z * h1 - h2
  rw [e]; field_simp; ring

/-- `Z[Fₙ](z) = z/(z² - z - 1)` for `|z| > φ`. -/
theorem ztransform_fib (z : ℝ) (hz : Real.goldenRatio < |z|) :
    ztransform (fun n => (Nat.fib n : ℝ)) z = z / (z ^ 2 - z - 1) := by
  have hφ : |Real.goldenRatio| < |z| := by rwa [abs_of_pos Real.goldenRatio_pos]
  have hψ : |Real.goldenConj| < |z| :=
    goldenConj_abs_lt_one.trans (Real.one_lt_goldenRatio.trans hz)
  have S1 := summable_geometric_div _ z hφ
  have S2 := summable_geometric_div _ z hψ
  have h5 : Real.sqrt 5 ≠ 0 := by positivity
  have e : ∀ n : ℕ, (Nat.fib n : ℝ) / z ^ n =
      (Real.sqrt 5)⁻¹ * (Real.goldenRatio ^ n / z ^ n - Real.goldenConj ^ n / z ^ n) := fun n => by
    rw [fib_binet]; field_simp
  have g1 := ztransform_geometric _ z hφ
  have g2 := ztransform_geometric _ z hψ
  unfold ztransform at g1 g2 ⊢
  simp_rw [e]
  rw [tsum_mul_left, S1.tsum_sub S2, g1, g2]
  exact binet_algebra _ _ _ z Real.goldenRatio_add_goldenConj Real.goldenRatio_mul_goldenConj
    Real.goldenRatio_sub_goldenConj h5
    (sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ hφ))
    (sub_ne_zero.mpr (by rintro rfl; exact lt_irrefl _ hψ))

/-- `Fₙ` is the integer nearest to `φⁿ/√5`. -/
theorem fib_nearest (n : ℕ) : |(Nat.fib n : ℝ) - Real.goldenRatio ^ n / Real.sqrt 5| < 1 / 2 := by
  have h5 : (2:ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h5' : (0:ℝ) < Real.sqrt 5 := by linarith
  have hp : |Real.goldenConj| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) goldenConj_abs_lt_one.le
  rw [fib_binet, show (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 -
    Real.goldenRatio ^ n / Real.sqrt 5 = -(Real.goldenConj ^ n / Real.sqrt 5) by ring, abs_neg,
    abs_div, abs_pow, abs_of_pos h5', div_lt_iff₀ h5']
  linarith

/-! ## A loan, a smoothing filter, a recurrence with two roots -/

/-- A loan: `x_{n+1} = (1 + r) xₙ - p` has the closed form
`xₙ = (1 + r)ⁿ x₀ - p ((1 + r)ⁿ - 1)/r`. -/
theorem loan_closed (r p x0 : ℝ) (hr : r ≠ 0) (x : ℕ → ℝ) (h0 : x 0 = x0)
    (hstep : ∀ n, x (n + 1) = (1 + r) * x n - p) :
    ∀ n, x n = (1 + r) ^ n * x0 - p * ((1 + r) ^ n - 1) / r := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [hstep, ih]; field_simp; ring

/-- The payment that clears the debt in `N` steps: `p = r x₀ (1 + r)ᴺ / ((1 + r)ᴺ - 1)`. -/
theorem loan_payment (r p x0 : ℝ) (N : ℕ) (hr : r ≠ 0) (hN : (1 + r) ^ N - 1 ≠ 0) :
    (1 + r) ^ N * x0 - p * ((1 + r) ^ N - 1) / r = 0 ↔
      p = r * x0 * (1 + r) ^ N / ((1 + r) ^ N - 1) := by
  rw [eq_div_iff hN, sub_eq_zero, eq_div_iff hr]
  constructor <;> intro h <;> linarith

/-- The numbers of the lesson: `100 000` at `0.5 %` a month over `240` months. The payment
`716.43` leaves less than one unit of debt, and `716.44` overpays. -/
theorem loan_numbers :
    0 < (201 / 200 : ℝ) ^ 240 * 100000 - 71643 / 100 * ((201 / 200) ^ 240 - 1) / (1 / 200) ∧
    (201 / 200 : ℝ) ^ 240 * 100000 - 71643 / 100 * ((201 / 200) ^ 240 - 1) / (1 / 200) < 1 ∧
    (201 / 200 : ℝ) ^ 240 * 100000 - 71644 / 100 * ((201 / 200) ^ 240 - 1) / (1 / 200) < 0 := by
  norm_num

/-- The partial fractions of the loan: `z/((z - 1)(z - q)) = (z/(z - q) - z/(z - 1))/(q - 1)`. -/
theorem loan_partial_fractions (z q : ℝ) (h1 : z - 1 ≠ 0) (hq : z - q ≠ 0) (hq1 : q - 1 ≠ 0) :
    z / ((z - 1) * (z - q)) = (z / (z - q) - z / (z - 1)) / (q - 1) := by
  field_simp; ring

/-- Exponential smoothing of a unit step: `y_{n+1} = a yₙ + (1 - a)`, `y₀ = 1 - a`, has the
closed form `yₙ = 1 - a^{n+1}`. -/
theorem smoothing_closed (a : ℝ) (y : ℕ → ℝ) (h0 : y 0 = 1 - a)
    (hstep : ∀ n, y (n + 1) = a * y n + (1 - a)) : ∀ n, y n = 1 - a ^ (n + 1) := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [hstep, ih]; ring

/-- With the pole inside the unit disc the smoothed step tends to `1`. -/
theorem smoothing_tendsto (a : ℝ) (ha : |a| < 1) :
    Tendsto (fun n : ℕ => 1 - a ^ (n + 1)) atTop (𝓝 1) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).comp (tendsto_add_atTop_nat 1)
  simpa using h.const_sub 1

/-- The numbers of the lesson: with `a = 0.8` the output after the eleventh sample is `0.914`. -/
theorem smoothing_numbers : (0.914 : ℝ) < 1 - (0.8 : ℝ) ^ 11 ∧ 1 - (0.8 : ℝ) ^ 11 < 0.915 := by
  norm_num

/-- A recurrence with the roots `2` and `3`: `x_{n+2} = 5x_{n+1} - 6xₙ`, `x₀ = 0`, `x₁ = 1`
gives `xₙ = 3ⁿ - 2ⁿ`. -/
theorem two_roots_recurrence (x : ℕ → ℝ) (h0 : x 0 = 0) (h1 : x 1 = 1)
    (hstep : ∀ n, x (n + 2) = 5 * x (n + 1) - 6 * x n) : ∀ n, x n = 3 ^ n - 2 ^ n := by
  have h : ∀ n, x n = 3 ^ n - 2 ^ n ∧ x (n + 1) = 3 ^ (n + 1) - 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp [h0, h1]; norm_num
    | succ n ih => exact ⟨ih.2, by rw [hstep, ih.1, ih.2]; ring⟩
  exact fun n => (h n).1

/-- Its partial fractions: `z/((z - 2)(z - 3)) = z/(z - 3) - z/(z - 2)`. -/
theorem two_roots_partial_fractions (z : ℝ) (h2 : z - 2 ≠ 0) (h3 : z - 3 ≠ 0) :
    z / ((z - 2) * (z - 3)) = z / (z - 3) - z / (z - 2) := by
  field_simp; ring

/-! ## Poles and stability; the map `z = e^{sT}` -/

/-- The pole of `1/(s - a)` decides: `e^{at} → 0` exactly when `a < 0`. -/
theorem exp_tendsto_zero_iff (a : ℝ) :
    Tendsto (fun t : ℝ => Real.exp (a * t)) atTop (𝓝 0) ↔ a < 0 := by
  constructor
  · intro h
    by_contra hna
    push Not at hna
    have h1 : (1:ℝ) ≤ 0 := ge_of_tendsto h (by
      filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact Real.one_le_exp (mul_nonneg hna ht))
    linarith
  · intro ha
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)

/-- The pole of `z/(z - a)` decides: `aⁿ → 0` exactly when `|a| < 1`. -/
theorem pow_tendsto_zero_iff (a : ℝ) :
    Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0) ↔ |a| < 1 :=
  tendsto_pow_atTop_nhds_zero_iff

/-- The scalar flow `e^{at} x` with `a < 0` is asymptotically stable in the sense of Lyapunov. -/
theorem scalar_flow_stable (a : ℝ) (ha : a < 0) :
    Stability.IsAsymptoticallyStable (fun (t : ℝ) (x : ℝ) => Real.exp (a * t) * x) :=
  Stability.asymptoticallyStable_of_decay _ 1 (-a) one_pos (by linarith) (fun x t _ => by
    rw [norm_mul, Real.norm_eq_abs, Real.abs_exp, one_mul]
    apply le_of_eq; congr 2; ring)

/-- Sampling: `e^{a(nT)} = (e^{aT})ⁿ`, an exponential becomes a geometric sequence. -/
theorem sampled_exp (a T : ℝ) (n : ℕ) : Real.exp (a * (n * T)) = Real.exp (a * T) ^ n := by
  rw [← Real.exp_natCast_mul]; congr 1; ring

/-- The transform of a sampled exponential: the pole `s = a` moves to `z = e^{aT}`. -/
theorem ztransform_sampled_exp (a T z : ℝ) (h : Real.exp (a * T) < |z|) :
    ztransform (fun n => Real.exp (a * (n * T))) z = z / (z - Real.exp (a * T)) := by
  simp_rw [sampled_exp]
  exact ztransform_geometric _ z (by rwa [abs_of_pos (Real.exp_pos _)])

/-- The map `z = e^{sT}` sends the left half-plane to the unit disc:
`|e^{sT}| < 1` exactly when `Re s < 0`. -/
theorem norm_exp_lt_one_iff (s : ℂ) (T : ℝ) (hT : 0 < T) :
    ‖Complex.exp (s * T)‖ < 1 ↔ s.re < 0 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  constructor
  · intro h; by_contra hn; push Not at hn; nlinarith
  · intro h; nlinarith

/-- The map is not one-to-one: `s` and `s + 2πik/T` have the same image. -/
theorem exp_alias (s : ℂ) (T : ℝ) (hT : T ≠ 0) (k : ℤ) :
    Complex.exp ((s + k * (2 * Real.pi * Complex.I) / T) * T) = Complex.exp (s * T) := by
  have hT' : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [add_mul, Complex.exp_add, div_mul_cancel₀ _ hT', Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Euler's forward step for `y' = -λy`: `yₙ = (1 - λh)ⁿ y₀`. -/
theorem euler_forward_closed (lam h y0 : ℝ) (y : ℕ → ℝ) (h0 : y 0 = y0)
    (hstep : ∀ n, y (n + 1) = y n + h * (-(lam * y n))) : ∀ n, y n = (1 - lam * h) ^ n * y0 := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [hstep, ih]; ring

/-- The recurrence of Euler's forward step is stable exactly for `0 < h < 2/λ`. -/
theorem euler_forward_stable_iff (lam h : ℝ) (hl : 0 < lam) :
    |1 - lam * h| < 1 ↔ 0 < h ∧ h < 2 / lam := by
  rw [abs_lt, lt_div_iff₀ hl]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩

/-- The numbers of the lesson: for `λ = 10` the step `h = 0.25` gives the factor `-1.5`, and
`h = 0.15` the factor `-0.5`. -/
theorem euler_forward_numbers :
    (1 - 10 * 0.25 : ℝ) = -1.5 ∧ (1 - 10 * 0.15 : ℝ) = -0.5 ∧ (2 / 10 : ℝ) = 0.2 := by
  norm_num

/-- Euler's backward step, `z = 1/(1 - sh)`, sends the whole left half-plane into the unit
disc, for every step `h > 0`. -/
theorem euler_backward_stable (s : ℂ) (h : ℝ) (hh : 0 < h) (hs : s.re < 0) :
    ‖(1 - s * h)⁻¹‖ < 1 := by
  have hre : (1 - s * h).re = 1 - s.re * h := by simp
  have h1 : 1 < ‖1 - s * (h : ℂ)‖ := by
    have := Complex.abs_re_le_norm (1 - s * h)
    rw [hre] at this
    have h2 : 1 < 1 - s.re * h := by nlinarith
    exact lt_of_lt_of_le (lt_of_lt_of_le h2 (le_abs_self _)) this
  rw [norm_inv]
  exact inv_lt_one_of_one_lt₀ h1

end Transforms
