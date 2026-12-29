import Mathlib

/-!
# Lagrangian mechanics: action, symmetry, the double pendulum and the top (lesson `lagrangian_mechanics_inertia`)

* **The action.** The first variation of the action of `L = m v² / 2 - V(q)` is, after one
  integration by parts, the integral of `-(m q'' + V'(q)) η` (`first_variation`); so a solution of
  Newton's equation makes the action stationary (`stationary_of_newton`). For the oscillator on
  `[0, τ]` the second variation along `sin (k π t / τ)` is `(τ / 4) ((k π / τ)² - 1)`
  (`oscillator_second_variation`); for `k = 1` it is positive exactly for `τ < π`
  (`oscillator_window`).
* **Symmetry.** Along a solution the energy is constant (`energy_conserved`), in a central field
  the angular momentum is (`areal_velocity`), and in general the charge `∑ pᵢ ξᵢ` of a symmetry
  with the generator `ξ` is (`noether_charge`).
* **The double pendulum.** The speed of the lower bob (`lower_bob_speed`), the determinant of the
  kinetic energy as a metric on the torus of the two angles (`kinetic_det`), and the two normal
  modes for equal masses and lengths (`mode_equation`, `normal_modes`).
* **The inertia tensor.** Lagrange's identity (`cross_norm_sq`), the quadratic form of the
  tensor (`inertia_form`), the inequality between the moments (`moments_triangle`), the moment of
  a block (`block_moment`) and the parallel-axis theorem (`parallel_axis`).
* **The top.** The equatorial part of the angular velocity in Euler's angles
  (`euler_angles_equator`), the momenta of the two cyclic angles (`top_p_psi`, `top_p_phi`), the
  kinetic term of the effective potential (`top_effective`), the slope of that potential and the
  quadratic equation of steady precession (`top_potential_slope`, `steady_precession`), the
  condition for a sleeping top (`sleeping_top`), and the stability of the rotation about the
  three principal axes (`tennis_racket`).

The theorem that a path is stationary exactly when it solves the Euler–Lagrange equation is cited
in lesson `qm_math_toolbox` (RP `euler-lagrange`); its last step is Mathlib's `ae_eq_zero_of_integral_contDiff_smul_eq_zero`.
-/

open Real intervalIntegral

namespace Lagrange

/-! ## The action and its first variation -/

/-- **The first variation.** For `L = m v² / 2 - V(q)` the derivative of the action along a
variation `η` that vanishes at both ends is `∫ (m q' η' - V'(q) η)`. One integration by parts
turns it into `-∫ (m q'' + V'(q)) η`: the Euler–Lagrange expression tested against `η`. -/
theorem first_variation {m a b : ℝ} {q q' q'' η η' V' : ℝ → ℝ}
    (hq' : ∀ t ∈ Set.uIcc a b, HasDerivAt q' (q'' t) t)
    (hη : ∀ t ∈ Set.uIcc a b, HasDerivAt η (η' t) t)
    (hq'' : ContinuousOn q'' (Set.uIcc a b))
    (hη' : ContinuousOn η' (Set.uIcc a b))
    (hV : ContinuousOn (fun t => V' (q t)) (Set.uIcc a b)) (ha : η a = 0)
    (hb : η b = 0) :
    ∫ t in a..b, (m * q' t * η' t - V' (q t) * η t)
      = -∫ t in a..b, (m * q'' t + V' (q t)) * η t := by
  have hq'c : ContinuousOn q' (Set.uIcc a b) :=
    fun t ht => (hq' t ht).continuousAt.continuousWithinAt
  have hηc : ContinuousOn η (Set.uIcc a b) :=
    fun t ht => (hη t ht).continuousAt.continuousWithinAt
  have parts := integral_mul_deriv_eq_deriv_mul hq' hη hq''.intervalIntegrable
    hη'.intervalIntegrable
  have i1 : IntervalIntegrable (fun t => q' t * η' t) MeasureTheory.volume a b :=
    (hq'c.mul hη').intervalIntegrable
  have i2 : IntervalIntegrable (fun t => V' (q t) * η t) MeasureTheory.volume a b :=
    (hV.mul hηc).intervalIntegrable
  have i3 : IntervalIntegrable (fun t => q'' t * η t) MeasureTheory.volume a b :=
    (hq''.mul hηc).intervalIntegrable
  have e1 : ∫ t in a..b, (m * q' t * η' t - V' (q t) * η t)
      = m * (∫ t in a..b, q' t * η' t) - ∫ t in a..b, V' (q t) * η t := by
    rw [← integral_const_mul, ← integral_sub (i1.const_mul m) i2]
    refine integral_congr (fun t _ => ?_)
    ring
  have e2 : ∫ t in a..b, (m * q'' t + V' (q t)) * η t
      = m * (∫ t in a..b, q'' t * η t) + ∫ t in a..b, V' (q t) * η t := by
    rw [← integral_const_mul, ← integral_add (i3.const_mul m) i2]
    refine integral_congr (fun t _ => ?_)
    ring
  rw [e1, e2, parts, ha, hb]
  ring

/-- A solution of Newton's equation `m q'' = -V'(q)` makes the action stationary: its first
variation vanishes along every `η` that vanishes at both ends. -/
theorem stationary_of_newton {m a b : ℝ} {q q' q'' η η' V' : ℝ → ℝ}
    (hq' : ∀ t ∈ Set.uIcc a b, HasDerivAt q' (q'' t) t)
    (hη : ∀ t ∈ Set.uIcc a b, HasDerivAt η (η' t) t)
    (hq'' : ContinuousOn q'' (Set.uIcc a b)) (hη' : ContinuousOn η' (Set.uIcc a b))
    (hV : ContinuousOn (fun t => V' (q t)) (Set.uIcc a b)) (ha : η a = 0) (hb : η b = 0)
    (newton : ∀ t, m * q'' t + V' (q t) = 0) :
    ∫ t in a..b, (m * q' t * η' t - V' (q t) * η t) = 0 := by
  rw [first_variation hq' hη hq'' hη' hV ha hb]
  simp [newton]

/-- **The second variation of the oscillator.** For `L = (v² - q²) / 2` on `[0, τ]` the action of
`q + ε η` exceeds that of a true path `q` by `ε²` times the action of `η`. For
`η = sin (k π t / τ)`, which vanishes at both ends, that action is `(τ / 4) ((k π / τ)² - 1)`. -/
theorem oscillator_second_variation {τ : ℝ} (hτ : τ ≠ 0) {k : ℕ}
    (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..τ,
        ((k * π / τ * cos (k * π / τ * t)) ^ 2 - sin (k * π / τ * t) ^ 2) / 2
      = τ / 4 * ((k * π / τ) ^ 2 - 1) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hw : (k : ℝ) * π / τ ≠ 0 := div_ne_zero (mul_ne_zero hk' pi_ne_zero) hτ
  set w : ℝ := k * π / τ with hwdef
  have key : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt
      (fun s => (w ^ 2 - 1) / 4 * s + (w ^ 2 + 1) / (8 * w) * sin (2 * w * s))
      (((w * cos (w * t)) ^ 2 - sin (w * t) ^ 2) / 2) t := by
    intro t _
    have h1 : HasDerivAt (fun s => 2 * w * s) (2 * w) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * w)
    have h2 : HasDerivAt (fun s => (w ^ 2 + 1) / (8 * w) * sin (2 * w * s))
        ((w ^ 2 + 1) / 4 * cos (2 * w * t)) t := by
      have := ((hasDerivAt_sin (2 * w * t)).comp t h1).const_mul ((w ^ 2 + 1) / (8 * w))
      convert this using 1
      · rfl
      · field_simp
        ring
    have h3 := ((hasDerivAt_id t).const_mul ((w ^ 2 - 1) / 4)).add h2
    convert h3 using 1
    · ext s
      simp
    · have e : 2 * w * t = 2 * (w * t) := by ring
      rw [e, cos_two_mul]
      have hs := sin_sq_add_cos_sq (w * t)
      linear_combination (-1 / 2 : ℝ) * hs
  have hint : IntervalIntegrable (fun t => ((w * cos (w * t)) ^ 2 - sin (w * t) ^ 2) / 2)
      MeasureTheory.volume 0 τ := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt key hint]
  have e : 2 * w * τ = (2 * k : ℕ) * π := by
    rw [hwdef]
    push_cast
    field_simp
  rw [e, sin_nat_mul_pi]
  simp
  ring

/-- **Stationary is not least.** The second variation of the oscillator along `sin (π t / τ)` is
positive, so that the true path is a minimum in this direction, exactly when `τ < π`. -/
theorem oscillator_window {τ : ℝ} (hτ : 0 < τ) :
    0 < τ / 4 * ((π / τ) ^ 2 - 1) ↔ τ < π := by
  have hπ := pi_pos
  constructor
  · intro h
    have h1 : 0 < (π / τ) ^ 2 - 1 := by
      by_contra hc
      rw [not_lt] at hc
      nlinarith
    have h2 : 1 < π / τ := by
      by_contra hc
      rw [not_lt] at hc
      have : 0 ≤ π / τ := by positivity
      nlinarith
    rwa [lt_div_iff₀ hτ, one_mul] at h2
  · intro h
    have h2 : 1 < π / τ := by rwa [lt_div_iff₀ hτ, one_mul]
    have h1 : 0 < (π / τ) ^ 2 - 1 := by nlinarith
    positivity

/-! ## Symmetry and conservation -/

/-- **Energy.** Along a solution of `m q'' = -V'(q)` the energy `m q'² / 2 + V(q)` is constant:
its derivative vanishes. -/
theorem energy_conserved {m t : ℝ} {q q' q'' V V' : ℝ → ℝ}
    (hq : HasDerivAt q (q' t) t) (hq' : HasDerivAt q' (q'' t) t)
    (hV : HasDerivAt V (V' (q t)) (q t)) (newton : m * q'' t = -V' (q t)) :
    HasDerivAt (fun s => m * (q' s * q' s) / 2 + V (q s)) 0 t := by
  have h1 : HasDerivAt (fun s => m * (q' s * q' s) / 2)
      (m * (q'' t * q' t + q' t * q'' t) / 2) t := ((hq'.mul hq').const_mul m).div_const 2
  have h2 : HasDerivAt (fun s => V (q s)) (V' (q t) * q' t) t := hV.comp t hq
  have h := h1.add h2
  convert h using 1
  have e : m * (q'' t * q' t + q' t * q'' t) / 2 = m * q'' t * q' t := by ring
  rw [e, newton]
  ring

/-- **Kepler's second law.** In a central field, where the acceleration `(x'', y'')` is a multiple
`f` of the position `(x, y)`, the angular momentum `x y' - y x'` is constant. -/
theorem areal_velocity {t f : ℝ} {x y x' y' x'' y'' : ℝ → ℝ}
    (hx : HasDerivAt x (x' t) t) (hy : HasDerivAt y (y' t) t)
    (hx' : HasDerivAt x' (x'' t) t) (hy' : HasDerivAt y' (y'' t) t)
    (cx : x'' t = f * x t) (cy : y'' t = f * y t) :
    HasDerivAt (fun s => x s * y' s - y s * x' s) 0 t := by
  have h := (hx.mul hy').sub (hy.mul hx')
  convert h using 1
  rw [cx, cy]
  ring

/-- **Noether's theorem**, the computation. Let `p i` be the momenta along a solution, with
`p i' = F i` (the Euler–Lagrange equations, `F i = ∂L/∂qᵢ`), and let `ξ i` be the components of
the generator of a one-parameter family of maps along that solution. If the family leaves the
Lagrangian unchanged, `∑ (F i ξ i + p i ξ i') = 0`, the charge `∑ p i ξ i` is constant. -/
theorem noether_charge {ι : Type*} (s : Finset ι) {t : ℝ} {p ξ : ι → ℝ → ℝ}
    {F ξ' : ι → ℝ} (hp : ∀ i ∈ s, HasDerivAt (p i) (F i) t)
    (hξ : ∀ i ∈ s, HasDerivAt (ξ i) (ξ' i) t)
    (invariant : ∑ i ∈ s, (F i * ξ i t + p i t * ξ' i) = 0) :
    HasDerivAt (fun u => ∑ i ∈ s, p i u * ξ i u) 0 t := by
  have h := HasDerivAt.fun_sum (fun i hi => (hp i hi).mul (hξ i hi))
  rw [invariant] at h
  exact h

/-! ## The double pendulum -/

/-- The square of the speed of the lower bob, at the angles `θ₁`, `θ₂` with the angular
velocities `ω₁`, `ω₂`. -/
theorem lower_bob_speed (l₁ l₂ θ₁ θ₂ ω₁ ω₂ : ℝ) :
    (l₁ * ω₁ * cos θ₁ + l₂ * ω₂ * cos θ₂) ^ 2 + (l₁ * ω₁ * sin θ₁ + l₂ * ω₂ * sin θ₂) ^ 2
      = l₁ ^ 2 * ω₁ ^ 2 + l₂ ^ 2 * ω₂ ^ 2 + 2 * l₁ * l₂ * ω₁ * ω₂ * cos (θ₁ - θ₂) := by
  rw [cos_sub]
  have h1 := sin_sq_add_cos_sq θ₁
  have h2 := sin_sq_add_cos_sq θ₂
  linear_combination (l₁ ^ 2 * ω₁ ^ 2) * h1 + (l₂ ^ 2 * ω₂ ^ 2) * h2

/-- **The kinetic energy is a metric.** The matrix of the kinetic energy of the double pendulum,
with the entries `(m₁ + m₂) l₁²`, `m₂ l₁ l₂ cos Δ`, `m₂ l₂²`, has the determinant
`m₂ l₁² l₂² (m₁ + m₂ sin² Δ)`, which is positive for positive masses and lengths. -/
theorem kinetic_det (m₁ m₂ l₁ l₂ Δ : ℝ) :
    (m₁ + m₂) * l₁ ^ 2 * (m₂ * l₂ ^ 2) - (m₂ * l₁ * l₂ * cos Δ) ^ 2
      = m₂ * l₁ ^ 2 * l₂ ^ 2 * (m₁ + m₂ * sin Δ ^ 2) := by
  have h := sin_sq_add_cos_sq Δ
  linear_combination (-(m₂ ^ 2 * l₁ ^ 2 * l₂ ^ 2)) * h

/-- Small oscillations of two equal masses on two equal rods: with `x = ω² l / g` the condition
`det (K - x M) = 0` for `M = [[2, 1], [1, 1]]` and `K = [[2, 0], [0, 1]]` is `x² - 4x + 2 = 0`. -/
theorem mode_equation (x : ℝ) : (2 - 2 * x) * (1 - x) - x ^ 2 = x ^ 2 - 4 * x + 2 := by
  ring

/-- **The two normal modes**: `x = 2 - √2` with `θ₂ = √2 θ₁` (the bobs swing together) and
`x = 2 + √2` with `θ₂ = -√2 θ₁` (they swing against each other). -/
theorem normal_modes :
    (2 - √2) ^ 2 - 4 * (2 - √2) + 2 = 0 ∧ (2 + √2) ^ 2 - 4 * (2 + √2) + 2 = 0
      ∧ (2 - 2 * (2 - √2)) - (2 - √2) * √2 = 0
      ∧ (2 - 2 * (2 + √2)) - (2 + √2) * (-√2) = 0 := by
  have h : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ## The inertia tensor -/

/-- **Lagrange's identity**: `|ω × r|² = |ω|² |r|² - (ω · r)²`. -/
theorem cross_norm_sq (ω₁ ω₂ ω₃ x y z : ℝ) :
    (ω₂ * z - ω₃ * y) ^ 2 + (ω₃ * x - ω₁ * z) ^ 2 + (ω₁ * y - ω₂ * x) ^ 2
      = (ω₁ ^ 2 + ω₂ ^ 2 + ω₃ ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) - (ω₁ * x + ω₂ * y + ω₃ * z) ^ 2 := by
  ring

/-- The square of the speed `|ω × r|²` of a point of a turning body is the quadratic form of the
inertia tensor of a unit mass at `r = (x, y, z)`. -/
theorem inertia_form (ω₁ ω₂ ω₃ x y z : ℝ) :
    (ω₂ * z - ω₃ * y) ^ 2 + (ω₃ * x - ω₁ * z) ^ 2 + (ω₁ * y - ω₂ * x) ^ 2
      = (y ^ 2 + z ^ 2) * ω₁ ^ 2 + (x ^ 2 + z ^ 2) * ω₂ ^ 2 + (x ^ 2 + y ^ 2) * ω₃ ^ 2
        - 2 * (x * y) * (ω₁ * ω₂) - 2 * (x * z) * (ω₁ * ω₃) - 2 * (y * z) * (ω₂ * ω₃) := by
  ring

/-- No moment of inertia exceeds the sum of the other two: for every point mass the three
integrands satisfy `(y² + z²) + (x² + z²) - (x² + y²) = 2 z² ≥ 0`. -/
theorem moments_triangle (x y z : ℝ) :
    (y ^ 2 + z ^ 2) + (x ^ 2 + z ^ 2) - (x ^ 2 + y ^ 2) = 2 * z ^ 2 ∧ 0 ≤ 2 * z ^ 2 := by
  constructor
  · ring
  · positivity

/-- **A block.** The integral of `y² + z²` over the cross-section `b × c` of a block centred at
the origin is `b c (b² + c²) / 12`; times the length `a` and the density `M / (a b c)` it gives
the moment `M (b² + c²) / 12`. -/
theorem block_moment (b c : ℝ) :
    ∫ y in (-(b / 2))..(b / 2), ∫ z in (-(c / 2))..(c / 2), (y ^ 2 + z ^ 2)
      = b * c * (b ^ 2 + c ^ 2) / 12 := by
  have inner : ∀ y : ℝ, ∫ z in (-(c / 2))..(c / 2), (y ^ 2 + z ^ 2) = c * y ^ 2 + c ^ 3 / 12 := by
    intro y
    rw [integral_add (continuous_const.intervalIntegrable _ _)
      ((continuous_pow 2).intervalIntegrable _ _), integral_const, integral_pow]
    simp
    ring
  simp only [inner]
  have i1 : IntervalIntegrable (fun y : ℝ => c * y ^ 2) MeasureTheory.volume (-(b / 2)) (b / 2) :=
    (by fun_prop : Continuous fun y : ℝ => c * y ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun _ : ℝ => c ^ 3 / 12) MeasureTheory.volume (-(b / 2)) (b / 2) :=
    continuous_const.intervalIntegrable _ _
  rw [integral_add i1 i2, integral_const_mul, integral_const, integral_pow]
  simp
  ring

/-- **The parallel-axis theorem** (Steiner), in one coordinate: if the masses `m k` at `x k` have
their centre of mass at the origin, moving the axis by `d` adds `M d²` to the moment. -/
theorem parallel_axis {ι : Type*} (s : Finset ι) (m x : ι → ℝ) (d : ℝ)
    (hcm : ∑ k ∈ s, m k * x k = 0) :
    ∑ k ∈ s, m k * (x k + d) ^ 2
      = ∑ k ∈ s, m k * x k ^ 2 + (∑ k ∈ s, m k) * d ^ 2 := by
  have e : ∀ k ∈ s, m k * (x k + d) ^ 2 = m k * x k ^ 2 + 2 * d * (m k * x k) + m k * d ^ 2 := by
    intro k _
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    hcm, ← Finset.sum_mul]
  ring

/-! ## The heavy symmetric top -/

/-- In Euler's angles the two equatorial components of the angular velocity of a body satisfy
`ω₁² + ω₂² = θ'² + φ'² sin² θ`: the spin angle `ψ` drops out. -/
theorem euler_angles_equator (φ' θ' θ ψ : ℝ) :
    (φ' * sin θ * sin ψ + θ' * cos ψ) ^ 2 + (φ' * sin θ * cos ψ - θ' * sin ψ) ^ 2
      = θ' ^ 2 + φ' ^ 2 * sin θ ^ 2 := by
  have h := sin_sq_add_cos_sq ψ
  linear_combination (φ' ^ 2 * sin θ ^ 2 + θ' ^ 2) * h

/-- The Lagrangian of the heavy symmetric top with the moments `I₁ = I₂`, `I₃` about its fixed
tip, as a function of the tilt `θ` and of the three angular velocities; `G = M g h`. -/
noncomputable def topL (I₁ I₃ G θ θ' φ' ψ' : ℝ) : ℝ :=
  I₁ / 2 * (θ' ^ 2 + φ' ^ 2 * sin θ ^ 2) + I₃ / 2 * (φ' * cos θ + ψ') ^ 2 - G * cos θ

/-- The momentum of the spin angle `ψ` is `I₃ ω₃` with `ω₃ = φ' cos θ + ψ'`. -/
theorem top_p_psi (I₁ I₃ G θ θ' φ' ψ' : ℝ) :
    HasDerivAt (fun u => topL I₁ I₃ G θ θ' φ' u) (I₃ * (φ' * cos θ + ψ')) ψ' := by
  have h1 : HasDerivAt (fun u : ℝ => φ' * cos θ + u) 1 ψ' := (hasDerivAt_id ψ').const_add _
  have h2 := (h1.mul h1).const_mul (I₃ / 2)
  have h3 := (h2.const_add (I₁ / 2 * (θ' ^ 2 + φ' ^ 2 * sin θ ^ 2))).sub_const (G * cos θ)
  convert h3 using 1
  · ext u
    simp only [topL, Pi.mul_apply]
    ring
  · ring

/-- The momentum of the precession angle `φ` is `I₁ φ' sin² θ + I₃ ω₃ cos θ`. -/
theorem top_p_phi (I₁ I₃ G θ θ' φ' ψ' : ℝ) :
    HasDerivAt (fun u => topL I₁ I₃ G θ θ' u ψ')
      (I₁ * φ' * sin θ ^ 2 + I₃ * (φ' * cos θ + ψ') * cos θ) φ' := by
  have h1 : HasDerivAt (fun u : ℝ => u * cos θ + ψ') (cos θ) φ' := by
    simpa using ((hasDerivAt_id φ').mul_const (cos θ)).add_const ψ'
  have h2 := (h1.mul h1).const_mul (I₃ / 2)
  have h0 : HasDerivAt (fun u : ℝ => u * u) (1 * φ' + φ' * 1) φ' :=
    (hasDerivAt_id φ').mul (hasDerivAt_id φ')
  have h4 := ((h0.mul_const (sin θ ^ 2)).const_add (θ' ^ 2)).const_mul (I₁ / 2)
  have h5 := (h4.add h2).sub_const (G * cos θ)
  convert h5 using 1
  · ext u
    simp only [topL, Pi.mul_apply, Pi.add_apply]
    ring
  · ring

/-- With the two conserved momenta `p_φ = I₁ φ' sin² θ + p_ψ cos θ` and `p_ψ`, the kinetic energy
of the precession is the first term of the effective potential,
`(p_φ - p_ψ cos θ)² / (2 I₁ sin² θ)`. -/
theorem top_effective {I₁ φ' θ pφ pψ : ℝ} (hI : I₁ ≠ 0) (hs : sin θ ≠ 0)
    (h : pφ = I₁ * φ' * sin θ ^ 2 + pψ * cos θ) :
    I₁ / 2 * (φ' ^ 2 * sin θ ^ 2) = (pφ - pψ * cos θ) ^ 2 / (2 * I₁ * sin θ ^ 2) := by
  rw [h]
  field_simp
  ring

/-- **The slope of the effective potential** `U(θ) = (p_φ - p_ψ cos θ)² / (2 I₁ sin² θ) + G cos θ`
is `sin θ (p_ψ Ω - I₁ Ω² cos θ - G)`, where `Ω = (p_φ - p_ψ cos θ) / (I₁ sin² θ)` is the rate of
precession at the tilt `θ`. -/
theorem top_potential_slope {I₁ G pφ pψ θ : ℝ} (hI : I₁ ≠ 0) (hs : sin θ ≠ 0) :
    HasDerivAt (fun x => (pφ - pψ * cos x) ^ 2 / (2 * I₁ * sin x ^ 2) + G * cos x)
      (sin θ * (pψ * ((pφ - pψ * cos θ) / (I₁ * sin θ ^ 2))
        - I₁ * ((pφ - pψ * cos θ) / (I₁ * sin θ ^ 2)) ^ 2 * cos θ - G)) θ := by
  have h1 : HasDerivAt (fun x => pφ - pψ * cos x) (pψ * sin θ) θ := by
    have := ((hasDerivAt_cos θ).const_mul pψ).const_sub pφ
    convert this using 1
    ring
  have h2 := ((hasDerivAt_sin θ).pow 2).const_mul (2 * I₁)
  have hden : 2 * I₁ * sin θ ^ 2 ≠ 0 := by positivity
  have h3 := ((h1.pow 2).div h2 hden).add ((hasDerivAt_cos θ).const_mul G)
  convert h3 using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- **Steady precession.** The slope vanishes, so that the axis keeps its tilt `θ`, exactly when
the rate of precession solves `I₁ cos θ Ω² - p_ψ Ω + M g h = 0`. -/
theorem steady_precession {I₁ G pψ θ Ω : ℝ} (hs : sin θ ≠ 0) :
    sin θ * (pψ * Ω - I₁ * Ω ^ 2 * cos θ - G) = 0 ↔
      I₁ * cos θ * Ω ^ 2 - pψ * Ω + G = 0 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hs
    · linarith
  · intro h
    have : pψ * Ω - I₁ * Ω ^ 2 * cos θ - G = 0 := by linarith
    rw [this, mul_zero]

/-- **The sleeping top.** The upright top is stable when `(I₃ ω₃)² > 4 I₁ M g h`, that is when
the spin `ω₃` exceeds `2 √(I₁ M g h) / I₃`. -/
theorem sleeping_top {I₁ I₃ G ω₃ : ℝ} (hI₁ : 0 < I₁) (hI₃ : 0 < I₃)
    (hG : 0 < G) (hω : 0 < ω₃) :
    4 * I₁ * G < (I₃ * ω₃) ^ 2 ↔ 2 * √(I₁ * G) / I₃ < ω₃ := by
  have hpos : 0 ≤ I₁ * G := by positivity
  have hs : √(I₁ * G) * √(I₁ * G) = I₁ * G := mul_self_sqrt hpos
  have hs0 : 0 ≤ √(I₁ * G) := sqrt_nonneg _
  rw [div_lt_iff₀ hI₃]
  constructor
  · intro h
    by_contra hc
    rw [not_lt] at hc
    have : (ω₃ * I₃) ^ 2 ≤ (2 * √(I₁ * G)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hc
    nlinarith
  · intro h
    have : (2 * √(I₁ * G)) ^ 2 < (ω₃ * I₃) ^ 2 := by
      apply pow_lt_pow_left₀ h (by positivity) (by norm_num)
    nlinarith

/-- **The intermediate axis.** For a free body with `I₁ < I₂ < I₃`, a small deviation from the
rotation about the axis `2` grows like `e^{λ t}` with `λ² = (I₂ - I₁)(I₃ - I₂) Ω² / (I₁ I₃) > 0`,
while about the axes `1` and `3` the corresponding numbers are negative: those rotations are
stable. -/
theorem tennis_racket {I₁ I₂ I₃ Ω : ℝ} (h0 : 0 < I₁) (h12 : I₁ < I₂)
    (h23 : I₂ < I₃) (hΩ : Ω ≠ 0) :
    0 < (I₂ - I₁) * (I₃ - I₂) * Ω ^ 2 / (I₁ * I₃)
      ∧ (I₁ - I₂) * (I₃ - I₁) * Ω ^ 2 / (I₂ * I₃) < 0
      ∧ (I₃ - I₁) * (I₂ - I₃) * Ω ^ 2 / (I₁ * I₂) < 0 := by
  have hΩ2 : 0 < Ω ^ 2 := by positivity
  have h2 : 0 < I₂ := lt_trans h0 h12
  have h3 : 0 < I₃ := lt_trans h2 h23
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < (I₂ - I₁) * (I₃ - I₂) * Ω ^ 2 := by
      have a : 0 < I₂ - I₁ := by linarith
      have b : 0 < I₃ - I₂ := by linarith
      positivity
    positivity
  · apply div_neg_of_neg_of_pos _ (by positivity)
    have a : I₁ - I₂ < 0 := by linarith
    have b : 0 < I₃ - I₁ := by linarith
    nlinarith [mul_pos b hΩ2]
  · apply div_neg_of_neg_of_pos _ (by positivity)
    have a : I₂ - I₃ < 0 := by linarith
    have b : 0 < I₃ - I₁ := by linarith
    nlinarith [mul_pos b hΩ2]

end Lagrange
