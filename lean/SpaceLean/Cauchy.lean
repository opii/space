import Mathlib

/-!
# Integrals around a circle (pages 33 and 39)

The integral of `1 / (z - w)` once around a circle that contains `w` is `2πi`. This single fact is
the seed of winding numbers, of the Cauchy integral formula and of residues.
-/

open Complex Metric

/-- `∮ dz / (z - w) = 2πi` for every point `w` inside the circle `C(c, R)`. -/
example (c w : ℂ) (R : ℝ) (hw : w ∈ ball c R) : (∮ z in C(c, R), (z - w)⁻¹) = 2 * Real.pi * I :=
  circleIntegral.integral_sub_inv_of_mem_ball hw

/-- The Cauchy integral formula: the values of a holomorphic function inside a disc are determined
by its values on the boundary circle. -/
example (f : ℂ → ℂ) (c w : ℂ) (R : ℝ) (hf : DiffContOnCl ℂ f (ball c R)) (hw : w ∈ ball c R) :
    (∮ z in C(c, R), (z - w)⁻¹ • f z) = (2 * Real.pi * I) • f w :=
  hf.circleIntegral_sub_inv_smul hw
