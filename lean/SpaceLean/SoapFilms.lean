import Mathlib

/-!
# Soap films: Steiner networks and Plateau's angle (lesson `dg_variations_willmore`)

The second half is the inequality of the means for the two principal curvatures, `K ≤ H²` (lesson
`dg_surfaces_curvature`), and its relatives, Minkowski's inequalities between the volume, the area and
the total mean curvature of a convex surface, which give the isoperimetric constant `36π`.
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

/-- The inequality of the means for the principal curvatures `κ₁`, `κ₂`, as an identity:
`H² - K = ((κ₁ - κ₂)/2)²`. -/
theorem curvature_am_gm (κ₁ κ₂ : ℝ) :
    ((κ₁ + κ₂) / 2) ^ 2 - κ₁ * κ₂ = ((κ₁ - κ₂) / 2) ^ 2 := by
  ring

/-- `K ≤ H²` at every point of a surface in space, also on a saddle. -/
theorem gauss_le_mean_sq (κ₁ κ₂ : ℝ) :
    κ₁ * κ₂ ≤ ((κ₁ + κ₂) / 2) ^ 2 := by
  linarith [curvature_am_gm κ₁ κ₂, sq_nonneg ((κ₁ - κ₂) / 2)]

/-- `H² = K` exactly at the umbilic points `κ₁ = κ₂`. -/
theorem mean_sq_eq_gauss_iff (κ₁ κ₂ : ℝ) :
    ((κ₁ + κ₂) / 2) ^ 2 = κ₁ * κ₂ ↔ κ₁ = κ₂ := by
  rw [← sub_eq_zero, curvature_am_gm, sq_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- Minkowski's two inequalities `3VM ≤ A²` and `4πA ≤ M²`, read as inequalities of the means: in the
sequence `V, A/3, M/3, 4π/3` each inner number is at least the geometric mean of its neighbours. -/
theorem minkowski_means {V A M : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) :
    (3 * V * M ≤ A ^ 2 ↔ √(V * (M / 3)) ≤ A / 3) ∧
    (4 * Real.pi * A ≤ M ^ 2 ↔ √(A / 3 * (4 * Real.pi / 3)) ≤ M / 3) := by
  constructor <;> rw [Real.sqrt_le_iff] <;> constructor <;> intro h
  · exact ⟨by positivity, by linarith⟩
  · linarith [h.2]
  · exact ⟨by positivity, by linarith⟩
  · linarith [h.2]

/-- Eliminating the total mean curvature `M` between Minkowski's inequalities `4πA ≤ M²` and
`3VM ≤ A²` gives the isoperimetric inequality `36πV² ≤ A³`. -/
theorem isoperimetric_from_minkowski {A V M : ℝ}
    (hA : 0 < A) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (h1 : 4 * Real.pi * A ≤ M ^ 2) (h2 : 3 * V * M ≤ A ^ 2) :
    36 * Real.pi * V ^ 2 ≤ A ^ 3 := by
  have h3 : (3 * V * M) ^ 2 ≤ (A ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h2 2
  have h4 : 9 * V ^ 2 * (4 * Real.pi * A) ≤ 9 * V ^ 2 * M ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : 36 * Real.pi * V ^ 2 * A ≤ A ^ 3 * A := by linarith
  exact le_of_mul_le_mul_right h5 hA

/-- On the sphere of radius `r` the inequalities of Minkowski and the isoperimetric one are
equalities: `M = 4πr`, `A = 4πr²`, `V = 4πr³/3`. -/
theorem sphere_minkowski_equalities (r : ℝ) :
    (4 * Real.pi * r) ^ 2 = 4 * Real.pi * (4 * Real.pi * r ^ 2) ∧
    (4 * Real.pi * r ^ 2) ^ 2
      = 3 * (4 / 3 * Real.pi * r ^ 3) * (4 * Real.pi * r) ∧
    (4 * Real.pi * r ^ 2) ^ 3
      = 36 * Real.pi * (4 / 3 * Real.pi * r ^ 3) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> ring
