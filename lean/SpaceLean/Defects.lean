import Mathlib

/-!
# Torsion: crystal defects, spacetime and strong sources (lesson `torsion_defects_strong_sources`)

Volterra (1907) made every line defect of an elastic body in the same way: cut the body, move one
lip of the cut by a rigid motion and glue it back. The rotational part of that motion is a
disclination (curvature), the translational part a dislocation (torsion). This file checks the
elementary geometry behind it, with points of space written as `(w, z) ∈ ℂ × ℝ` and points of the
plane as complex numbers:

* `screw_four_reflections`: reflections in two vertical planes through the `z`-axis (at the angles
  `α`, then `β`) and in the two horizontal planes `z = 0`, then `z = h`, compose to the screw motion
  `(w, z) ↦ (e^{2i(β - α)} w, z + 2h)`: four mirrors make the motion of a screw dislocation.
* `disclination_dipole`: the rotation by `Ω` about `c₁` followed by the rotation by `-Ω` about `c₂`
  is the translation by `b = (c₂ - c₁)(1 - e^{-iΩ})`: two opposite disclinations make a dislocation.
* `dipole_burgers_norm`: `‖b‖ = 2 |sin (Ω / 2)| ‖c₂ - c₁‖`, and `dipole_burgers_sixty`: for the
  `60°` pentagon–heptagon pair of graphene, `‖b‖ = ‖c₂ - c₁‖`.
* `screw_burgers`: `(b / 2πi) ∮ dz / (z - w) = b` on every circle around the line `w`: the displacement
  `b φ / 2π` of a screw dislocation jumps by `b` once around the line (Cauchy's integral, lesson `residues_contours`).
-/

open Complex ComplexConjugate

namespace Defects

/-! ## Four mirrors make a screw motion -/

/-- The reflection in the vertical plane through the `z`-axis at the angle `a`:
`(w, z) ↦ (e^{2ia} w̄, z)`. -/
noncomputable def vertPlaneRefl (a : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := (exp (2 * a * I) * conj p.1, p.2)

/-- The reflection in the horizontal plane `z = c`: `(w, z) ↦ (w, 2c - z)`. -/
def horPlaneRefl (c : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := (p.1, 2 * c - p.2)

/-- Four plane reflections (planes through the axis at the angles `α`, `β`; then `z = 0`, `z = h`)
make the screw motion that turns by `2(β - α)` about the `z`-axis and advances by `2h` along it. -/
theorem screw_four_reflections (α β h : ℝ) (p : ℂ × ℝ) :
    horPlaneRefl h (horPlaneRefl 0 (vertPlaneRefl β (vertPlaneRefl α p))) =
      (exp (2 * (β - α) * I) * p.1, p.2 + 2 * h) := by
  simp only [vertPlaneRefl, horPlaneRefl, map_mul, conj_conj, ← exp_conj, map_ofNat, conj_ofReal,
    conj_I, Prod.mk.injEq]
  constructor
  · rw [← mul_assoc, ← exp_add]
    ring_nf
  · ring

/-! ## Two opposite disclinations make a dislocation -/

/-- The rotation of the plane by the angle `Ω` about the point `c`. -/
noncomputable def rot (c : ℂ) (Ω : ℝ) (z : ℂ) : ℂ := c + exp (Ω * I) * (z - c)

/-- A disclination dipole: turning by `Ω` about `c₁` and then by `-Ω` about `c₂` is the translation
by the Burgers vector `b = (c₂ - c₁)(1 - e^{-iΩ})`. -/
theorem disclination_dipole (Ω : ℝ) (c₁ c₂ z : ℂ) :
    rot c₂ (-Ω) (rot c₁ Ω z) = z + (c₂ - c₁) * (1 - exp (-Ω * I)) := by
  have h : exp (-Ω * I) * exp (Ω * I) = 1 := by
    rw [← exp_add]
    ring_nf
    exact exp_zero
  simp only [rot, ofReal_neg]
  linear_combination (z - c₁) * h

/-- `‖1 - e^{-iΩ}‖ = 2 |sin (Ω / 2)|`: the chord of the unit circle that spans the angle `Ω`. -/
theorem norm_one_sub_exp (Ω : ℝ) : ‖1 - exp (-Ω * I)‖ = 2 * |Real.sin (Ω / 2)| := by
  have h1 : exp (-((Ω / 2 : ℝ) : ℂ) * I) * exp (((Ω / 2 : ℝ) : ℂ) * I) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have h2 : exp (-((Ω / 2 : ℝ) : ℂ) * I) * exp (-((Ω / 2 : ℝ) : ℂ) * I) = exp (-Ω * I) := by
    rw [← exp_add]
    push_cast
    ring_nf
  -- `1 - e^{-iΩ} = e^{-iΩ/2} (e^{iΩ/2} - e^{-iΩ/2}) = e^{-iΩ/2} · 2i sin (Ω/2)`
  have key : 1 - exp (-Ω * I) =
      exp (-((Ω / 2 : ℝ) : ℂ) * I) * (2 * I * (Real.sin (Ω / 2) : ℂ)) := by
    rw [ofReal_sin, Complex.sin]
    linear_combination (-1 : ℂ) * h1 + h2 +
      (exp (-((Ω / 2 : ℝ) : ℂ) * I) * exp (((Ω / 2 : ℝ) : ℂ) * I) -
        exp (-((Ω / 2 : ℝ) : ℂ) * I) * exp (-((Ω / 2 : ℝ) : ℂ) * I)) * I_sq
  rw [key, norm_mul, norm_mul, norm_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, norm_I, norm_real,
    Real.norm_eq_abs]
  norm_num

/-- The length of the Burgers vector of a disclination dipole: `2 |sin (Ω / 2)|` times the distance
between the two disclinations. -/
theorem dipole_burgers_norm (Ω : ℝ) (c₁ c₂ : ℂ) :
    ‖(c₂ - c₁) * (1 - exp (-Ω * I))‖ = 2 * |Real.sin (Ω / 2)| * ‖c₂ - c₁‖ := by
  rw [norm_mul, norm_one_sub_exp]
  ring

/-- A pentagon–heptagon pair (`Ω = 60°`): the Burgers vector is exactly as long as the distance
between the centres of the two rings. -/
theorem dipole_burgers_sixty (c₁ c₂ : ℂ) :
    ‖(c₂ - c₁) * (1 - exp (-(Real.pi / 3 : ℝ) * I))‖ = ‖c₂ - c₁‖ := by
  rw [dipole_burgers_norm,
    show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]
  norm_num

/-! ## The Burgers vector of a screw dislocation is a winding number -/

/-- The displacement `u_z = b φ / 2π` of a screw dislocation along the line `w` jumps by `b` once
around any circle that encloses the line: `(b / 2πi) ∮ dz / (z - w) = b`. -/
theorem screw_burgers (b c w : ℂ) {R : ℝ} (hw : w ∈ Metric.ball c R) :
    b / (2 * Real.pi * I) * (∮ z in C(c, R), (z - w)⁻¹) = b := by
  rw [circleIntegral.integral_sub_inv_of_mem_ball hw]
  have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  field_simp

end Defects
