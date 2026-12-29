import Mathlib

/-!
# The Kerr black hole: the innermost stable orbit, the horizons and the dragging of frames (lessons `pulsars_kerr_observables` and `schwarzschild_kerr_relativity`)

Bardeen, Press and Teukolsky (1972) give the radius of the innermost stable circular orbit in the equatorial
plane of a Kerr black hole with spin `a` (`-1 ≤ a ≤ 1`), in units of `GM/c²`. We check the three values every
textbook quotes: `6` without spin, and `1` (prograde) and `9` (retrograde) at maximal spin.

The second part, for lesson `schwarzschild_kerr_relativity`, is the algebra of the metric in the coordinates of Boyer and Lindquist, with
`r_s = 2GM/c²` and the spin `a = J/(Mc)` as a length: the function `Δ = r² - r_s r + a²` factors at the two
horizons (`horizons`); the surface `g_tt = 0` lies outside the outer horizon and touches it at the poles
(`ergosurface`); on a horizon the rate at which frames are dragged is the same at every latitude
(`horizon_rigid`); and the real and the imaginary part of `1/(r - i u)³` are the two parts of the Weyl scalar
`Ψ₂ = -(r_s/2)/(r - i a cos θ)³` (`psi2_parts`).

The third part, for lesson `pulsars_kerr_observables`, is about the circular orbits of the equatorial plane, in units `G = M = c = 1` and
with `x = √r`: the angular velocity `1/(x³ + a)` solves their equation (`circular_orbit`); the clock of the
orbiting matter gives the ratio of energies seen along the axis (`clock_rate`); on the last stable orbit the
energy satisfies `E² = 1 - 2/(3r)` (`isco_energy`), which gives the shares 5.7 %, 42.3 % and 3.8 % of the rest
energy (`isco_quartic`, `efficiency_bounds`); and a gyroscope on a circular orbit of Schwarzschild's metric
turns against the stars by `2π(1 - √(1 - 3GM/(c²r)))` per orbit (`gyroscope_frequency`, `geodetic_first_order`).
-/

open Real

namespace Kerr

/-- `Z₁ = 1 + (1 - a²)^{1/3} ((1 + a)^{1/3} + (1 - a)^{1/3})`. -/
noncomputable def Z₁ (a : ℝ) : ℝ :=
  1 + (1 - a ^ 2) ^ (1 / 3 : ℝ)
    * ((1 + a) ^ (1 / 3 : ℝ) + (1 - a) ^ (1 / 3 : ℝ))

/-- `Z₂ = √(3a² + Z₁²)`. -/
noncomputable def Z₂ (a : ℝ) : ℝ := √(3 * a ^ 2 + Z₁ a ^ 2)

/-- The prograde orbit (it turns with the hole): the minus sign. -/
noncomputable def iscoPro (a : ℝ) : ℝ :=
  3 + Z₂ a - √((3 - Z₁ a) * (3 + Z₁ a + 2 * Z₂ a))

/-- The retrograde orbit (it turns against the hole): the plus sign. -/
noncomputable def iscoRetro (a : ℝ) : ℝ := 3 + Z₂ a + √((3 - Z₁ a) * (3 + Z₁ a + 2 * Z₂ a))

/-- The formula sees the spin only through `a²` and the symmetric sum `(1 + a)^{1/3} + (1 - a)^{1/3}`, so
flipping the spin changes nothing: "retrograde" may be written as the plus sign or as a negative spin. -/
theorem Z₁_neg (a : ℝ) : Z₁ (-a) = Z₁ a := by
  simp only [Z₁, neg_sq, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem Z₂_neg (a : ℝ) : Z₂ (-a) = Z₂ a := by
  simp only [Z₂, Z₁_neg, neg_sq]

theorem isco_neg (a : ℝ) : iscoPro (-a) = iscoPro a ∧ iscoRetro (-a) = iscoRetro a := by
  simp only [iscoPro, iscoRetro, Z₁_neg, Z₂_neg, and_self]

theorem Z₁_zero : Z₁ 0 = 3 := by norm_num [Z₁]

theorem Z₂_zero : Z₂ 0 = 3 := by
  rw [Z₂, Z₁_zero, show (3 * (0 : ℝ) ^ 2 + 3 ^ 2) = 3 ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

/-- Without spin both orbits sit at `6 GM/c²`, the Schwarzschild value. -/
theorem isco_schwarzschild : iscoPro 0 = 6 ∧ iscoRetro 0 = 6 := by
  constructor <;> simp [iscoPro, iscoRetro, Z₁_zero, Z₂_zero] <;> norm_num

theorem Z₁_one : Z₁ 1 = 1 := by norm_num [Z₁]

theorem Z₂_one : Z₂ 1 = 2 := by
  rw [Z₂, Z₁_one, show (3 * (1 : ℝ) ^ 2 + 1 ^ 2) = 2 ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

/-- At maximal spin the prograde orbit reaches `1 GM/c²` and the retrograde one moves out to `9 GM/c²`. -/
theorem isco_extremal : iscoPro 1 = 1 ∧ iscoRetro 1 = 9 := by
  have h : √((3 - Z₁ 1) * (3 + Z₁ 1 + 2 * Z₂ 1)) = 4 := by
    rw [Z₁_one, Z₂_one,
      show ((3 - 1 : ℝ) * (3 + 1 + 2 * 2)) = 4 ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  constructor
  · rw [iscoPro, h, Z₂_one]; norm_num
  · rw [iscoRetro, h, Z₂_one]; norm_num

/-! ## The metric of Boyer and Lindquist: horizons, the ergosurface, the dragging of frames (lesson `schwarzschild_kerr_relativity`) -/

/-- **The horizons.** For `2 |a| ≤ r_s` the function `Δ = r² - r_s r + a²` vanishes at
`r± = (r_s ± √(r_s² - 4a²)) / 2`. -/
theorem horizons {rs a : ℝ} (h : 4 * a ^ 2 ≤ rs ^ 2) (r : ℝ) :
    r ^ 2 - rs * r + a ^ 2
      = (r - (rs + √(rs ^ 2 - 4 * a ^ 2)) / 2)
        * (r - (rs - √(rs ^ 2 - 4 * a ^ 2)) / 2) := by
  have hs : √(rs ^ 2 - 4 * a ^ 2) ^ 2 = rs ^ 2 - 4 * a ^ 2 := sq_sqrt (by linarith)
  linear_combination (1 / 4 : ℝ) * hs

/-- **The ergosurface.** On `r_E(θ) = (r_s + √(r_s² - 4a² cos² θ)) / 2` the coefficient of `dt²`
vanishes, `r² - r_s r + a² cos² θ = 0`; the surface lies outside the outer horizon and inside
`r = r_s`. -/
theorem ergosurface {rs a : ℝ} (hrs : 0 ≤ rs) (h : 4 * a ^ 2 ≤ rs ^ 2)
    (θ : ℝ) :
    ((rs + √(rs ^ 2 - 4 * a ^ 2 * cos θ ^ 2)) / 2) ^ 2
        - rs * ((rs + √(rs ^ 2 - 4 * a ^ 2 * cos θ ^ 2)) / 2)
        + a ^ 2 * cos θ ^ 2 = 0
      ∧ (rs + √(rs ^ 2 - 4 * a ^ 2)) / 2
        ≤ (rs + √(rs ^ 2 - 4 * a ^ 2 * cos θ ^ 2)) / 2
      ∧ (rs + √(rs ^ 2 - 4 * a ^ 2 * cos θ ^ 2)) / 2 ≤ rs := by
  have hc : cos θ ^ 2 ≤ 1 := by
    have := sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (sin θ)]
  have hc0 : 0 ≤ cos θ ^ 2 := sq_nonneg _
  have ha : 0 ≤ a ^ 2 := sq_nonneg _
  have hmono : rs ^ 2 - 4 * a ^ 2 ≤ rs ^ 2 - 4 * a ^ 2 * cos θ ^ 2 := by nlinarith
  have hnn : 0 ≤ rs ^ 2 - 4 * a ^ 2 * cos θ ^ 2 := by linarith
  have hs : √(rs ^ 2 - 4 * a ^ 2 * cos θ ^ 2) ^ 2 = rs ^ 2 - 4 * a ^ 2 * cos θ ^ 2 := sq_sqrt hnn
  refine ⟨by linear_combination (1 / 4 : ℝ) * hs, ?_, ?_⟩
  · have := sqrt_le_sqrt hmono
    linarith
  · have h2 : √(rs ^ 2 - 4 * a ^ 2 * cos θ ^ 2) ≤ rs := by
      rw [sqrt_le_left hrs]
      nlinarith [mul_nonneg ha hc0]
    linarith

/-- **The horizon turns rigidly.** The rate at which frames are dragged is
`ω = r_s r a c / ((r² + a²)² - a² Δ sin² θ)`. Where `Δ = 0` it does not depend on the latitude:
`ω = a c / (r_s r)`. -/
theorem horizon_rigid {rs a c r : ℝ} (hΔ : r ^ 2 - rs * r + a ^ 2 = 0)
    (hr : r ≠ 0) (hrs : rs ≠ 0) (θ : ℝ) :
    rs * r * a * c / ((r ^ 2 + a ^ 2) ^ 2
        - a ^ 2 * (r ^ 2 - rs * r + a ^ 2) * sin θ ^ 2)
      = a * c / (rs * r) := by
  have h1 : r ^ 2 + a ^ 2 = rs * r := by linarith
  rw [hΔ, h1, mul_zero, zero_mul, sub_zero]
  field_simp

/-- **The two parts of the Weyl scalar.** With `u = a cos θ`,
`1 / (r - i u)³ = (r (r² - 3u²) + i u (3r² - u²)) / (r² + u²)³`: the real part is the tide of a
mass, the imaginary part appears only with rotation. -/
theorem psi2_parts {r u : ℝ} (h : r ≠ 0 ∨ u ≠ 0) :
    1 / ((r : ℂ) - u * Complex.I) ^ 3
      = ((r * (r ^ 2 - 3 * u ^ 2) : ℝ)
            + (u * (3 * r ^ 2 - u ^ 2) : ℝ) * Complex.I)
          / ((r ^ 2 + u ^ 2 : ℝ) : ℂ) ^ 3 := by
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI]; ring
  have hpos : 0 < r ^ 2 + u ^ 2 := by
    rcases h with h | h
    · have := sq_pos_of_pos (abs_pos.mpr h)
      rw [sq_abs] at this
      nlinarith [sq_nonneg u]
    · have := sq_pos_of_pos (abs_pos.mpr h)
      rw [sq_abs] at this
      nlinarith [sq_nonneg r]
  have hne : ((r ^ 2 + u ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hprod : ((r : ℂ) - u * Complex.I) * ((r : ℂ) + u * Complex.I) = ((r ^ 2 + u ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(u : ℂ) ^ 2) * hI
  have hz : ((r : ℂ) - u * Complex.I) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    exact hne hprod.symm
  have hcube : ((r : ℂ) + u * Complex.I) ^ 3
      = ((r * (r ^ 2 - 3 * u ^ 2) : ℝ) + (u * (3 * r ^ 2 - u ^ 2) : ℝ) * Complex.I) := by
    push_cast
    linear_combination (3 * (r : ℂ) * u ^ 2) * hI + (u : ℂ) ^ 3 * hI3
  rw [← hcube, ← hprod, mul_pow, div_eq_div_iff (pow_ne_zero 3 hz) (mul_ne_zero (pow_ne_zero 3 hz)
    (pow_ne_zero 3 (by
      intro h0
      rw [h0, mul_zero] at hprod
      exact hne hprod.symm)))]
  ring

/-! ## Circular orbits of the equatorial plane: the frequency, the clock, the energy, the gyroscope (lesson `pulsars_kerr_observables`)

Units `G = M = c = 1`; `x = √r`, and the spin `a` is positive when the orbit turns with the hole. -/

/-- The angular velocity `Ω = 1/(x³ + a)` solves the equation of the circular geodesics,
`(r³ - a²) Ω² + 2aΩ - 1 = 0`. -/
theorem circular_orbit {x a : ℝ} (h : x ^ 3 + a ≠ 0) :
    (x ^ 6 - a ^ 2) * (1 / (x ^ 3 + a)) ^ 2 + 2 * a * (1 / (x ^ 3 + a)) - 1
      = 0 := by
  field_simp
  ring

/-- The clock of the orbiting matter: `-g(u, u)/(u^t)²` for `u = u^t (∂_t + Ω ∂_φ)` in Kerr's metric
(`g_tt = -(1 - 2/r)`, `g_tφ = -2a/r`, `g_φφ = r² + a² + 2a²/r`). Its square root is the ratio of the observed
and the emitted energy of a photon that leaves along the axis. -/
theorem clock_rate {x a : ℝ} (hx : x ≠ 0) (h : x ^ 3 + a ≠ 0) :
    (1 - 2 / x ^ 2) + 2 * (1 / (x ^ 3 + a)) * (2 * a / x ^ 2)
        - (1 / (x ^ 3 + a)) ^ 2 * (x ^ 4 + a ^ 2 + 2 * a ^ 2 / x ^ 2)
      = x ^ 3 * (x ^ 3 - 3 * x + 2 * a) / (x ^ 3 + a) ^ 2 := by
  field_simp
  ring

/-- On the last stable orbit, where `x⁴ - 6x² + 8ax - 3a² = 0`, the energy per unit of rest energy
satisfies `E² = 1 - 2/(3r)`. -/
theorem isco_energy {x a : ℝ} (hx : x ≠ 0) (hD : x ^ 3 - 3 * x + 2 * a ≠ 0)
    (h : x ^ 4 - 6 * x ^ 2 + 8 * a * x - 3 * a ^ 2 = 0) :
    (x ^ 3 - 2 * x + a) ^ 2 / (x ^ 3 * (x ^ 3 - 3 * x + 2 * a))
      = 1 - 2 / (3 * x ^ 2) := by
  have hden : x ^ 3 * (x ^ 3 - 3 * x + 2 * a) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hx) hD
  have hrhs : (1 - 2 / (3 * x ^ 2)) * (x ^ 3 * (x ^ 3 - 3 * x + 2 * a))
      = (3 * x ^ 2 - 2) * x * (x ^ 3 - 3 * x + 2 * a) / 3 := by
    field_simp
  rw [div_eq_iff hden, hrhs]
  linear_combination (-1 / 3 : ℝ) * h

/-- The quartic of the last stable orbit holds at the three orbits that every textbook quotes:
`r = 6` without spin, `r = 1` at the greatest spin and `r = 9` against it. -/
theorem isco_quartic :
    (∀ x : ℝ, x ^ 2 = 6 → x ^ 4 - 6 * x ^ 2 + 8 * 0 * x - 3 * (0 : ℝ) ^ 2 = 0)
      ∧ ((1 : ℝ) ^ 4 - 6 * 1 ^ 2 + 8 * 1 * 1 - 3 * 1 ^ 2 = 0)
      ∧ ((3 : ℝ) ^ 4 - 6 * 3 ^ 2 + 8 * (-1) * 3 - 3 * (-1) ^ 2 = 0) := by
  refine ⟨fun x hx => ?_, by norm_num, by norm_num⟩
  have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [h4, hx]
  norm_num

/-- The share `1 - E` of the rest energy given up on the way to the last stable orbit: 5.7 % without spin
(`E² = 8/9`), 42.3 % at the greatest spin (`E² = 1/3`), 3.8 % against it (`E² = 25/27`). -/
theorem efficiency_bounds {E : ℝ} (hE : 0 < E) :
    (E ^ 2 = 8 / 9 → 0.057 < 1 - E ∧ 1 - E < 0.058)
      ∧ (E ^ 2 = 1 / 3 → 0.422 < 1 - E ∧ 1 - E < 0.423)
      ∧ (E ^ 2 = 25 / 27 → 0.037 < 1 - E ∧ 1 - E < 0.038) := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Parallel transport of a vector along the circular orbit `r` of Schwarzschild's metric: its radial
component obeys `S'' = -(1/r³) S` in the proper time of the orbit, because
`(u^t)² (1/r⁴ - (1 - 2/r)/r³) = -1/r³` with `(u^t)² = 1/(1 - 3/r)`. -/
theorem gyroscope_frequency {r : ℝ} (hr : r ≠ 0) (h3 : r ≠ 3) :
    1 / (1 - 3 / r) * (1 / r ^ 4 - (1 - 2 / r) / r ^ 3) = -(1 / r ^ 3) := by
  have h : r - 3 ≠ 0 := sub_ne_zero.mpr h3
  field_simp
  ring

/-- The turn of a gyroscope per orbit is `2π (1 - √(1 - 3u))` with `u = GM/(c² r)`: more than the first
order `3πu`, by at most `(9/2)πu²` while `u ≤ 1/6`. -/
theorem geodetic_first_order {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 6) :
    3 * u / 2 ≤ 1 - √(1 - 3 * u) ∧
    1 - √(1 - 3 * u) ≤ 3 * u / 2 + 9 * u ^ 2 / 4 := by
  have hu : 0 ≤ u * (1 / 6 - u) := mul_nonneg h0 (sub_nonneg.mpr h1)
  constructor
  · have : √(1 - 3 * u) ≤ 1 - 3 * u / 2 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg u]⟩
    linarith
  · have hp : 0 ≤ 1 - 3 * u / 2 - 9 * u ^ 2 / 4 := by nlinarith
    have hq : 0 ≤ 9 / 4 - 27 * u / 4 - 81 * u ^ 2 / 16 := by nlinarith
    have : 1 - 3 * u / 2 - 9 * u ^ 2 / 4 ≤ √(1 - 3 * u) := by
      calc 1 - 3 * u / 2 - 9 * u ^ 2 / 4 = √((1 - 3 * u / 2 - 9 * u ^ 2 / 4) ^ 2) := (Real.sqrt_sq hp).symm
        _ ≤ √(1 - 3 * u) := Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sq_nonneg u) hq])
    linarith

end Kerr
