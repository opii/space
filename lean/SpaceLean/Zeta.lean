import Mathlib

/-!
# The Riemann zeta function (page 40)

Mathlib defines `riemannZeta` on the whole complex plane (with the value at `s = 1` fixed by a
convention) and proves its classical values and its functional equation. The Riemann hypothesis is
a *definition* in Mathlib: a statement that nobody has proved yet.
-/

/-- The Basel problem: `ζ(2) = π² / 6`. -/
example : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := riemannZeta_two

/-- The Riemann hypothesis, as Mathlib states it. -/
example : RiemannHypothesis ↔
    ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2 :=
  Iff.rfl
