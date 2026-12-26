import Mathlib

/-!
# The innermost stable circular orbit of a Kerr black hole (page 12)

Bardeen, Press and Teukolsky (1972) give the radius of the innermost stable circular orbit in the equatorial
plane of a Kerr black hole with spin `a` (`-1 ≤ a ≤ 1`), in units of `GM/c²`. We check the three values every
textbook quotes: `6` without spin, and `1` (prograde) and `9` (retrograde) at maximal spin.
-/

open Real

namespace Kerr

/-- `Z₁ = 1 + (1 - a²)^{1/3} ((1 + a)^{1/3} + (1 - a)^{1/3})`. -/
noncomputable def Z₁ (a : ℝ) : ℝ :=
  1 + (1 - a ^ 2) ^ (1 / 3 : ℝ) * ((1 + a) ^ (1 / 3 : ℝ) + (1 - a) ^ (1 / 3 : ℝ))

/-- `Z₂ = √(3a² + Z₁²)`. -/
noncomputable def Z₂ (a : ℝ) : ℝ := √(3 * a ^ 2 + Z₁ a ^ 2)

/-- The prograde orbit (it turns with the hole): the minus sign. -/
noncomputable def iscoPro (a : ℝ) : ℝ := 3 + Z₂ a - √((3 - Z₁ a) * (3 + Z₁ a + 2 * Z₂ a))

/-- The retrograde orbit (it turns against the hole): the plus sign. -/
noncomputable def iscoRetro (a : ℝ) : ℝ := 3 + Z₂ a + √((3 - Z₁ a) * (3 + Z₁ a + 2 * Z₂ a))

/-- The formula sees the spin only through `a²` and the symmetric sum `(1 + a)^{1/3} + (1 - a)^{1/3}`, so
flipping the spin changes nothing: "retrograde" may be written as the plus sign or as a negative spin. -/
theorem Z₁_neg (a : ℝ) : Z₁ (-a) = Z₁ a := by
  simp only [Z₁, neg_sq, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

theorem Z₂_neg (a : ℝ) : Z₂ (-a) = Z₂ a := by
  simp only [Z₂, Z₁_neg, neg_sq]

theorem isco_neg (a : ℝ) : iscoPro (-a) = iscoPro a ∧ iscoRetro (-a) = iscoRetro a := by
  simp only [iscoPro, iscoRetro, Z₁_neg, Z₂_neg, and_self]

theorem Z₁_zero : Z₁ 0 = 3 := by norm_num [Z₁]

theorem Z₂_zero : Z₂ 0 = 3 := by
  rw [Z₂, Z₁_zero, show (3 * (0 : ℝ) ^ 2 + 3 ^ 2) = 3 ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

/-- Without spin both orbits sit at `6 GM/c²`, the Schwarzschild value. -/
theorem isco_schwarzschild : iscoPro 0 = 6 ∧ iscoRetro 0 = 6 := by
  constructor <;> simp [iscoPro, iscoRetro, Z₁_zero, Z₂_zero] <;> norm_num

theorem Z₁_one : Z₁ 1 = 1 := by norm_num [Z₁]

theorem Z₂_one : Z₂ 1 = 2 := by
  rw [Z₂, Z₁_one, show (3 * (1 : ℝ) ^ 2 + 1 ^ 2) = 2 ^ 2 by norm_num]
  exact sqrt_sq (by norm_num)

/-- At maximal spin the prograde orbit reaches `1 GM/c²` and the retrograde one moves out to `9 GM/c²`. -/
theorem isco_extremal : iscoPro 1 = 1 ∧ iscoRetro 1 = 9 := by
  have h : √((3 - Z₁ 1) * (3 + Z₁ 1 + 2 * Z₂ 1)) = 4 := by
    rw [Z₁_one, Z₂_one, show ((3 - 1 : ℝ) * (3 + 1 + 2 * 2)) = 4 ^ 2 by norm_num]
    exact sqrt_sq (by norm_num)
  constructor
  · rw [iscoPro, h, Z₂_one]; norm_num
  · rw [iscoRetro, h, Z₂_one]; norm_num

end Kerr
