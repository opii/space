import Mathlib

/-!
# Soap films: Steiner networks and Plateau's angle (lesson `dg_variations_willmore`)
-/

/-- A soap film joining the four corners of a unit square (the Steiner network, length `1 + √3`)
is shorter than the two diagonals (length `2√2`). -/
theorem steiner_shorter : 1 + Real.sqrt 3 < 2 * Real.sqrt 2 := by
  have h8 : 2 * Real.sqrt 2 = Real.sqrt 8 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h8, Real.lt_sqrt (by positivity)]
  have h3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- Plateau's angle: the edges from the centre of a regular tetrahedron to two of its corners,
`(1, 1, 1)` and `(1, -1, -1)`, have `cos θ = (u · v) / (u · u) = -1/3`, so `θ ≈ 109.47°`. -/
example :
    (![1, 1, 1] : Fin 3 → ℝ) ⬝ᵥ ![1, -1, -1]
      / ((![1, 1, 1] : Fin 3 → ℝ) ⬝ᵥ ![1, 1, 1])
    = -1 / 3 := by
  simp [dotProduct, Fin.sum_univ_three]
  norm_num
