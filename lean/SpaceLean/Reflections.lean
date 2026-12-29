import Mathlib

/-!
# Reflections, spin and quantum jumps (lesson `reflections_spin_quantum_jumps`)

Two mirrors make a motion: reflections in two lines through `0` compose to a rotation, reflections
in two parallel lines to a translation, and inversions in two concentric circles to a dilation.
The Pauli matrices turn mirrors into spin: `(a·σ)(b·σ) = (a ⬝ b) + i (a × b)·σ`, the sandwich
`-(n·σ)(v·σ)(n·σ)` reflects `v` in the plane perpendicular to a unit vector `n`, and the mirror
pair `(a, -a)` gives `-1`, the rotation by `2π`. Grover's search is two reflections in a plane, and
Mathlib's classification of `2 × 2` matrices by the discriminant `tr² - 4 det` sorts the motions
into elliptic, parabolic and hyperbolic ones; an exceptional point is a parabolic matrix.
-/

open Complex Matrix ComplexConjugate

namespace Reflections

/-! ## Two mirrors make a motion -/

/-- The reflection in the line through `0` at angle `a`: `z ↦ e^{2ia} z̄`. -/
noncomputable def lineRefl (a : ℝ) (z : ℂ) : ℂ := exp (2 * a * I) * conj z

/-- Two mirrors through `0` at angles `a` and `b`: the rotation by `2(b - a)`. -/
theorem lineRefl_lineRefl (a b : ℝ) (z : ℂ) :
    lineRefl b (lineRefl a z) = exp (2 * (b - a) * I) * z := by
  simp only [lineRefl, map_mul, conj_conj,
    ← exp_conj, map_ofNat, conj_ofReal, conj_I]
  rw [← mul_assoc, ← exp_add]
  ring_nf

/-- The reflection in the vertical line `Re z = a`: `z ↦ 2a - z̄`. -/
noncomputable def vertRefl (a : ℝ) (z : ℂ) : ℂ := 2 * a - conj z

/-- Two parallel mirrors `Re z = a` and `Re z = b`: the translation by `2(b - a)`. -/
theorem vertRefl_vertRefl (a b : ℝ) (z : ℂ) :
    vertRefl b (vertRefl a z) = z + 2 * (b - a) := by
  simp only [vertRefl, map_sub, map_mul, map_ofNat, conj_ofReal, conj_conj]
  ring

/-- The inversion in the circle `|z| = r`: `z ↦ r² / z̄`. -/
noncomputable def circleInv (r : ℝ) (z : ℂ) : ℂ := r ^ 2 / conj z

/-- Two concentric mirrors (circles of radii `r` and `s`): the dilation by `(s / r)²`. -/
theorem circleInv_circleInv (r s : ℝ) (z : ℂ) (hr : r ≠ 0) (hz : z ≠ 0) :
    circleInv s (circleInv r z) = ((s / r) ^ 2 : ℝ) * z := by
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr
  simp only [circleInv, map_div₀, map_pow, conj_ofReal, conj_conj]
  push_cast
  field_simp

/-! ## Pauli matrices: spin is a pair of mirrors -/

/-- The Pauli matrices. -/
def σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]
def σz : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauli_sq : σx * σx = 1 ∧ σy * σy = 1 ∧ σz * σz = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [σx, σy, σz, one_fin_two]

theorem pauli_anticomm :
    σx * σy + σy * σx = 0 ∧ σy * σz + σz * σy = 0 ∧ σz * σx + σx * σz = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [σx, σy, σz] <;> ext i j <;> fin_cases i <;>
    fin_cases j <;> simp

theorem pauli_xy : σx * σy = I • σz := by
  simp [σx, σy, σz]

/-- `a·σ = a₁ σx + a₂ σy + a₃ σz` for a real vector `a`. -/
noncomputable def dotσ (a : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (a 0 : ℂ) • σx + (a 1 : ℂ) • σy + (a 2 : ℂ) • σz

/-- The product of two mirrors: `(a·σ)(b·σ) = (a ⬝ b) 1 + i (a × b)·σ`. -/
theorem dotσ_mul (a b : Fin 3 → ℝ) :
    dotσ a * dotσ b = ((a ⬝ᵥ b : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      + I • dotσ (a ⨯₃ b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dotσ, σx, σy, σz, dotProduct, Fin.sum_univ_three, cross_apply] <;>
    apply Complex.ext <;> simp <;> ring

/-- The mirror sandwich: `(n·σ)(v·σ)(n·σ) = (2 (n ⬝ v) n - (n ⬝ n) v)·σ`.  For a unit vector `n`
the matrix `-(n·σ)(v·σ)(n·σ)` is therefore `(v - 2 (n ⬝ v) n)·σ`, the reflection of `v` in the
plane perpendicular to `n`. -/
theorem dotσ_sandwich (n v : Fin 3 → ℝ) :
    dotσ n * dotσ v * dotσ n = dotσ ((2 * (n ⬝ᵥ v)) • n - (n ⬝ᵥ n) • v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dotσ, σx, σy, σz, dotProduct, Fin.sum_univ_three] <;>
    apply Complex.ext <;> simp <;> ring

/-- Mirrors at angle `t` (normals `(1, 0, 0)` and `(cos t, sin t, 0)`) give
`cos t - i sin t σz`, the spin rotation by `2t` about the `z`-axis: spin sees half angles. -/
theorem mirrors_half_angle (t : ℝ) :
    dotσ ![Real.cos t, Real.sin t, 0] * dotσ ![1, 0, 0]
      = (Real.cos t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (I * Real.sin t) • σz := by
  rw [dotσ_mul]
  simp [dotσ, dotProduct, Fin.sum_univ_three, cross_apply, sub_eq_add_neg, smul_smul]

/-- The mirror pair `(a, -a)` for a unit vector `a`: the product is `-1`, the rotation by `2π`. -/
theorem mirror_pair_neg (a : Fin 3 → ℝ) (ha : a ⬝ᵥ a = 1) :
    dotσ (-a) * dotσ a = -1 := by
  have h : dotσ (-a) = -dotσ a := by
    simp [dotσ]
    abel
  rw [h, neg_mul, dotσ_mul, ha, cross_self]
  simp [dotσ]

/-! ## Reflections in the plane: Grover's search -/

/-- The reflection of `ℝ²` in the line at angle `α`. -/
noncomputable def reflMat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos (2 * α), Real.sin (2 * α); Real.sin (2 * α), -Real.cos (2 * α)]

/-- The rotation of `ℝ²` by the angle `t`. -/
noncomputable def rotMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, -Real.sin t; Real.sin t, Real.cos t]

/-- Two mirrors at angles `α` and `β`: the rotation by `2(β - α)`. -/
theorem reflMat_mul (α β : ℝ) :
    reflMat β * reflMat α = rotMat (2 * (β - α)) := by
  rw [show 2 * (β - α) = 2 * β - 2 * α by ring]
  simp only [reflMat, rotMat, Real.cos_sub, Real.sin_sub, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- One Grover step (oracle = mirror at angle `0`, diffusion = mirror at angle `θ`) is the
rotation by `2θ`. -/
theorem grover_step (θ : ℝ) : reflMat θ * reflMat 0 = rotMat (2 * θ) := by
  simpa using reflMat_mul 0 θ

theorem rotMat_mulVec (t θ : ℝ) :
    (rotMat t).mulVec ![Real.cos θ, Real.sin θ] = ![Real.cos (t + θ), Real.sin (t + θ)] := by
  ext i
  fin_cases i <;> simp [rotMat, Real.cos_add, Real.sin_add] <;> ring

/-- Grover with `N = 4`: `sin θ = 1/2`, so `θ = π/6`, and one step turns the uniform state into
the marked state `(0, 1)`. -/
theorem grover_four :
    (rotMat (2 * (Real.pi / 6))).mulVec ![Real.cos (Real.pi / 6), Real.sin (Real.pi / 6)]
      = ![0, 1] := by
  rw [rotMat_mulVec, show 2 * (Real.pi / 6) + Real.pi / 6 = Real.pi / 2 by ring]
  simp

/-! ## Elliptic, parabolic, hyperbolic -/

/-- A rotation by an angle `t` with `sin t ≠ 0` (not a multiple of `π`) is elliptic. -/
theorem rotMat_isElliptic (t : ℝ) (h : Real.sin t ≠ 0) : (rotMat t).IsElliptic := by
  rw [IsElliptic, discr_fin_two, trace_fin_two, det_fin_two]
  simp [rotMat]
  nlinarith [Real.sin_sq_add_cos_sq t, sq_pos_of_ne_zero h]

/-- A filter `diag(1, l)` with `l ≠ 1` (the dilation `z ↦ l z`) is hyperbolic. -/
theorem filter_isHyperbolic (l : ℝ) (h : l ≠ 1) :
    (!![1, 0; 0, l] : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
  rw [IsHyperbolic, discr_fin_two, trace_fin_two, det_fin_two]
  simp
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h)]

/-- The no-jump evolution `diag(1, e^{-Γt/2})` of a decaying qubit, for `Γ t > 0`, is hyperbolic. -/
theorem noJump_isHyperbolic (Γ t : ℝ) (h : 0 < Γ * t) :
    (!![1, 0; 0, Real.exp (-(Γ * t) / 2)] : Matrix (Fin 2) (Fin 2) ℝ).IsHyperbolic := by
  apply filter_isHyperbolic
  rw [Ne, Real.exp_eq_one_iff]
  linarith

/-- The Jordan block (the translation `z ↦ z + 1`) is parabolic. -/
theorem jordan_isParabolic : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsParabolic := by
  rw [isParabolic_iff_of_upperTriangular (by simp)]
  simp

/-- An exceptional point: the non-Hermitian matrix `!![i, 1; 1, -i]` is parabolic, and its
square is `0` (its two eigenvalues and eigenvectors have merged). -/
theorem exceptionalPoint_isParabolic :
    (!![I, 1; 1, -I] : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  constructor
  · rintro ⟨c, hc⟩
    have := congrFun (congrFun hc 0) 1
    simp at this
  · rw [discr_fin_two, trace_fin_two, det_fin_two]
    simp

theorem exceptionalPoint_sq :
    (!![I, 1; 1, -I] : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 0 := by
  rw [sq, mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Reflections
