import Mathlib

/-!
# The Riemann zeta function (lesson `riemann_zeta`)

Mathlib defines `riemannZeta` on the whole complex plane (with the value at `s = 1` fixed by a
convention) and proves its classical values and its functional equation. The Riemann hypothesis is
a *definition* in Mathlib: a statement that nobody has proved yet.
-/

/-- The Basel problem: `ζ(2) = π² / 6`. -/
example : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two

/-- The Riemann hypothesis, as Mathlib states it. -/
example : RiemannHypothesis ↔
    ∀ s : ℂ, riemannZeta s = 0 →
      (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2 :=
  Iff.rfl

/-! ## Computed examples of lesson `riemann_zeta` -/

/-- Euler's product at `s = 2` over the primes `2, 3, 5, 7`. -/
theorem euler_product_seven :
    (1 / (1 - 1 / 2 ^ 2) : ℚ) * (1 / (1 - 1 / 3 ^ 2)) * (1 / (1 - 1 / 5 ^ 2)) * (1 / (1 - 1 / 7 ^ 2))
      = 1225 / 768 := by norm_num

/-- The partial product stays below `ζ(2) = π²/6`: every missing factor is larger than one. -/
theorem euler_product_below : (1225 / 768 : ℝ) < Real.pi ^ 2 / 6 := by
  have h := Real.pi_gt_d2
  nlinarith

/-- The factor that continues the zeta function: `1 - 2^{1-s}` vanishes at `s = 1`, where the
zeta function has its pole. -/
theorem eta_factor_one : (1 : ℝ) - 2 ^ ((1 : ℝ) - 1) = 0 := by norm_num
