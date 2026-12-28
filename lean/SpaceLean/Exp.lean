import Mathlib

/-!
# One exponential, many faces (lessons `residues_contours` and `quaternions_octonions`)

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
a unit quaternion, which rotates space by the angle `2‖q‖` about the axis `q` (lesson `quaternions_octonions`). -/
example (q : Quaternion ℝ) (hq : q.re = 0) :
    NormedSpace.exp q = ↑(Real.cos ‖q‖) + (Real.sin ‖q‖ / ‖q‖) • q :=
  Quaternion.exp_of_re_eq_zero q hq

/-! ## Computed examples of lesson `quaternions_octonions` -/

/-- The product of two vectors as quaternions: `(i + 2j)(3i - k) = -3 - 2i + j - 6k`, minus the
dot product `3` plus the cross product `(-2, 1, -6)`. -/
theorem quaternion_vector_product :
    (⟨0, 1, 2, 0⟩ : Quaternion ℝ) * ⟨0, 3, 0, -1⟩ = ⟨-3, -2, 1, -6⟩ := by
  ext <;> simp ; norm_num

/-- The norms multiply: `(1 + 4)(9 + 1) = 9 + 4 + 1 + 36`. -/
theorem quaternion_vector_norms : ((1 : ℝ) ^ 2 + 2 ^ 2) * (3 ^ 2 + 1 ^ 2) = 3 ^ 2 + 2 ^ 2 + 1 ^ 2 + 6 ^ 2 := by
  norm_num

/-- A quarter turn about `z` followed by a quarter turn about `x`: `(1 + i)(1 + k) = 1 + i - j + k`,
twice the unit quaternion of the turn by a third about the axis `(1, -1, 1)`. -/
theorem quarter_turns_compose :
    (⟨1, 1, 0, 0⟩ : Quaternion ℝ) * ⟨1, 0, 0, 1⟩ = ⟨1, 1, -1, 1⟩ := by
  ext <;> simp

/-- Three thirds of a turn give `-1`, not `1`: `(1 + i - j + k)³ = -8 = 2³ · (-1)`. -/
theorem third_turn_cubed : (⟨1, 1, -1, 1⟩ : Quaternion ℝ) ^ 3 = -8 := by
  rw [pow_succ, pow_two]
  ext <;> simp ; norm_num
