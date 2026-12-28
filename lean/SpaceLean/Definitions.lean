import Mathlib
import SpaceLean.Pentagons
import SpaceLean.Information

/-!
# Behind the definitions, and Lean's conventions (lesson `lean_concept_map`)
-/

/-- Squares and hexagons, three at every corner: exactly six squares (the truncated octahedron). -/
example (V E F s h : ℕ) (euler : V + F = E + 2) (faces : F = s + h)
    (edges : 2 * E = 4 * s + 6 * h) (corners : 3 * V = 2 * E) : s = 6 := by
  omega

/-! In Mathlib, `π` is twice the zero of the cosine in `[1, 2]`, and the real cosine and exponential are
real parts of complex functions. These equalities hold by definition (`rfl`). -/

example : Real.pi = 2 * Classical.choose Real.exists_cos_eq_zero := rfl

example (x : ℝ) : Real.cos x = (Complex.cos x).re := rfl

example (x : ℝ) : Real.exp x = (Complex.exp x).re := rfl

example : Real.cos 1 > 0 := Real.cos_one_pos

example : Real.cos 2 < 0 := Real.cos_two_neg

/-! Lean's conventions: subtraction of natural numbers stops at `0`, and division by `0` gives `0`.
This is why `coinFisher_eq` assumes `0 < p < 1`. -/

example : (3 - 5 : ℕ) = 0 := by decide

example : (1 : ℝ) / 0 = 0 := by norm_num

example : coinFisher 0 = 1 := by norm_num [coinFisher]

/-- Mathlib gives `ζ` a value at its pole `s = 1` by convention, and that value is not `0`. -/
example : riemannZeta 1 ≠ 0 := riemannZeta_one_ne_zero
