import Mathlib

/-!
# One exponential, many faces (pages 39 and 42)

Mathlib has one exponential for every complete normed algebra, `NormedSpace.exp`, defined by the
power series `∑ xⁿ / n!`. Complex numbers, matrices and quaternions are all such algebras, so they
share one definition and every theorem proved about it.
-/

open Complex

/-- Euler's identity, `e^{iπ} = -1`. -/
example : exp (Real.pi * I) = -1 := exp_pi_mul_I

/-- The complex exponential is the exponential of the normed algebra `ℂ`. -/
example : Complex.exp = NormedSpace.exp := Complex.exp_eq_exp_ℂ

/-- A pure quaternion `q` (real part `0`) exponentiates to `cos ‖q‖ + (sin ‖q‖ / ‖q‖) q`:
a unit quaternion, which rotates space by the angle `2‖q‖` about the axis `q` (page 42). -/
example (q : Quaternion ℝ) (hq : q.re = 0) :
    NormedSpace.exp q = ↑(Real.cos ‖q‖) + (Real.sin ‖q‖ / ‖q‖) • q :=
  Quaternion.exp_of_re_eq_zero q hq
