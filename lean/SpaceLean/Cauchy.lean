import Mathlib

/-!
# Integrals around a circle (lessons `dg_plane_curves` and `residues_contours`)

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

/-! ## Computed examples of lesson `residues_contours` -/

/-- Partial fractions of `1 / (1 + z²)`: the two coefficients are the residues at `i` and `-i`. -/
theorem partial_fractions_one_add_sq {z : ℂ} (h1 : z - I ≠ 0) (h2 : z + I ≠ 0) :
    1 / (1 + z ^ 2) = 1 / (2 * I) * (z - I)⁻¹ + (-(1 / (2 * I))) * (z + I)⁻¹ := by
  have h3 : (1 : ℂ) + z ^ 2 = (z - I) * (z + I) := by linear_combination I_sq
  rw [h3]
  field_simp
  ring

/-- The two residues of `1 / (1 + z²)` add up to zero. -/
theorem residues_one_add_sq : 1 / (2 * I) + -(1 / (2 * I)) = 0 := by ring

/-- So a circle that contains both poles gives nothing: `2πi · (1/(2i) - 1/(2i)) = 0`. -/
theorem circle_one_add_sq :
    1 / (2 * I) * (∮ z in C(0, 2), (z - I)⁻¹) + -(1 / (2 * I)) * (∮ z in C(0, 2), (z - -I)⁻¹) = 0 := by
  have hI : I ∈ ball (0 : ℂ) 2 := by simp
  have hI' : -I ∈ ball (0 : ℂ) 2 := by simp
  rw [circleIntegral.integral_sub_inv_of_mem_ball hI, circleIntegral.integral_sub_inv_of_mem_ball hI']
  ring

/-- The upper half alone: the residue `1/(2i)` at `i` gives `2πi / (2i) = π`. -/
theorem upper_residue_gives_pi : 2 * Real.pi * I * (1 / (2 * I)) = Real.pi := by
  field_simp
