import Mathlib

/-!
# Information geometry (pages 02 and 47)

The Fisher information of one coin flip, and a distance in Poincaré's half-plane `ℍ`.
-/

/-- The Fisher information of one flip of a coin with probability `p` of heads: the average squared
score, `p · (1/p)² + (1 - p) · (-1/(1 - p))²`. -/
noncomputable def coinFisher (p : ℝ) : ℝ := p * (1 / p) ^ 2 + (1 - p) * (-1 / (1 - p)) ^ 2

theorem coinFisher_eq (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : coinFisher p = 1 / (p * (1 - p)) := by
  have hp : p ≠ 0 := h0.ne'
  have hq : 1 - p ≠ 0 := by linarith
  unfold coinFisher
  field_simp
  ring

/-- A fair coin carries Fisher information `4`. -/
example : coinFisher (1 / 2) = 4 := by
  rw [coinFisher_eq _ (by norm_num) (by norm_num)]
  norm_num

/-- Mathlib's distance in the upper half-plane `ℍ` (curvature `-1`). -/
example (z w : UpperHalfPlane) :
    dist z w = 2 * Real.arsinh (dist (z : ℂ) w / (2 * Real.sqrt (z.im * w.im))) :=
  UpperHalfPlane.dist_eq z w
