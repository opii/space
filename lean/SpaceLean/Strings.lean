/-
Strings and dimensions (lesson `string_theory_dimensions`).

* The string: its modes (`string_mode`, `mode_fixed_ends`).
* The count of dimensions: `ζ(-1) = -1/12` (`zeta_neg_one`, from Mathlib), the regulated sum
  `∑ n e^{-εn}` in closed form (`abel_sum`, `regulated_sum`), the zero-point energies and the
  critical dimensions `26` and `10` (`critical_bosonic`, `half_integer_sum`, `critical_super`,
  `central_bosonic`, `central_super`), the states of the first level (`closed_level_one`).
* A circle: the masses with momentum and winding, the duality `R ↔ α'/R` (`t_duality`), the
  self-dual radius and its massless states (`self_dual`, `enhanced_massless`, `mass_floor`), the
  winding as the integer of RP `winding-integral` (`winding_number`).
* The vacuum: a Ricci-flat metric is a fixed point of the Ricci flow (`ricci_flat_fixed`); the
  Euler characteristics of the quartic surface and of the quintic threefold (`quartic_chern`,
  `quintic_chern`, `quintic_euler`).
-/
import Mathlib
import SpaceLean.RicciFlow
import SpaceLean.Logarithm

namespace Strings

open Real

/-! ## The classical string -/

/-- A mode `sin (k x)` of the string: two derivatives give back `-k²` times the mode. -/
theorem string_mode (k x : ℝ) :
    HasDerivAt (fun x => sin (k * x)) (k * cos (k * x)) x ∧
    HasDerivAt (fun x => k * cos (k * x)) (-(k ^ 2) * sin (k * x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => k * x) k x := by simpa using (hasDerivAt_id x).const_mul k
  refine ⟨?_, ?_⟩
  · simpa [mul_comm] using h1.sin
  · have h2 := (h1.cos).const_mul k
    refine h2.congr_deriv ?_
    ring

/-- With `k = nπ/L` the mode vanishes at both ends of a string of the length `L`. -/
theorem mode_fixed_ends (n : ℕ) (L : ℝ) (hL : L ≠ 0) :
    sin (n * π / L * 0) = 0 ∧ sin (n * π / L * L) = 0 := by
  refine ⟨by simp, ?_⟩
  rw [div_mul_cancel₀ _ hL]
  exact sin_nat_mul_pi n

/-! ## The count of dimensions -/

/-- The value of the zeta function at `-1` (from Mathlib's formula with Bernoulli numbers). -/
theorem zeta_neg_one : riemannZeta (-1) = -1 / 12 := by
  have h := riemannZeta_neg_nat_eq_bernoulli 1
  rw [show (1 + 1 : ℕ) = 2 from rfl, bernoulli_two] at h
  norm_num at h
  rw [h]; norm_num

/-- Abel's sum: `∑ n xⁿ = x / (1 - x)²` for `|x| < 1` (Mathlib). -/
theorem abel_sum {x : ℝ} (hx : |x| < 1) : HasSum (fun n : ℕ => n * x ^ n) (x / (1 - x) ^ 2) :=
  hasSum_coe_mul_geometric_of_norm_lt_one (by simpa using hx)

/-- The regulated sum `∑ n e^{-εn}` in closed form: `1 / (4 sinh²(ε/2))`, which is
`1/ε² - 1/12 + ε²/240 - …`. -/
theorem regulated_sum {ε : ℝ} (hε : ε ≠ 0) :
    exp (-ε) / (1 - exp (-ε)) ^ 2 = 1 / (4 * sinh (ε / 2) ^ 2) := by
  have h1 : exp (-ε) = exp (-(ε / 2)) ^ 2 := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
  have h2 : exp (ε / 2) * exp (-(ε / 2)) = 1 := by rw [← exp_add]; simp
  have hs : sinh (ε / 2) ≠ 0 := by
    rw [Ne, sinh_eq_zero]; intro h; exact hε (by linarith)
  have h3 : 1 - exp (-ε) = 2 * exp (-(ε / 2)) * sinh (ε / 2) := by
    rw [h1, sinh_eq]; nlinarith [h2]
  rw [h3, h1]
  have he : exp (-(ε / 2)) ≠ 0 := (exp_pos _).ne'
  field_simp
  norm_num

/-- The zero-point energy of `D - 2` transverse oscillators with `∑ n → -1/12` is `-1` exactly
for `D = 26`. -/
theorem critical_bosonic {D : ℝ} : (D - 2) / 2 * (-1 / 12) = -1 ↔ D = 26 := by
  constructor <;> intro h <;> linarith

/-- The sum over the half-integers from the sum over the integers:
`∑ (n - 1/2) = (1 - 2)·ζ(-1)/2 = 1/24`. -/
theorem half_integer_sum : (1 - 2) * (-1 / 12 : ℚ) / 2 = 1 / 24 := by norm_num

/-- With a fermion next to every boson the zero-point energy per transverse direction is
`-1/24 - 1/48 = -1/16`, and the total is `-1/2` exactly for `D = 10`. -/
theorem critical_super {D : ℝ} :
    (D - 2) * (1 / 2 * (-1 / 12) - 1 / 2 * (1 / 24)) = -1 / 2 ↔ D = 10 := by
  constructor <;> intro h <;> linarith

/-- The count by central charges: `D - 26 = 0` for the bosonic string. -/
theorem central_bosonic {D : ℝ} : D * 1 - 26 = 0 ↔ D = 26 := by
  constructor <;> intro h <;> linarith

/-- The count by central charges for the superstring: `D + D/2 - 26 + 11 = 0`. -/
theorem central_super {D : ℝ} : D + D / 2 - 26 + 11 = 0 ↔ D = 10 := by
  constructor <;> intro h <;> linarith

/-- The first level of the closed string in 26 dimensions: `24² = 299 + 276 + 1` states, a
symmetric traceless tensor, an antisymmetric tensor and a scalar. -/
theorem closed_level_one :
    (26 - 2) ^ 2 = (24 * 25 / 2 - 1) + 24 * 23 / 2 + 1 ∧ 24 * 25 / 2 - 1 = 299 ∧
      24 * 23 / 2 = 276 := by norm_num

/-- The massless level of the closed superstring in 10 dimensions: `8² = 35 + 28 + 1`. -/
theorem closed_level_one_super : (10 - 2) ^ 2 = (8 * 9 / 2 - 1) + 8 * 7 / 2 + 1 := by norm_num

/-- The second level of the open string in 26 dimensions: `24 + 300 = 324` states, exactly a
symmetric traceless tensor of the rotations of 25 dimensions, as a massive state must be. -/
theorem open_level_two : 24 + 24 * 25 / 2 = 25 * 26 / 2 - 1 := by norm_num

/-- A massless graviton in four dimensions has two states of polarization. -/
theorem graviton_four : (4 - 2) * (4 - 1) / 2 - 1 = 2 := by norm_num

/-! ## One dimension rolled into a circle -/

/-- The squared mass of a closed string on a circle of the radius `R`, with the momentum `n`, the
winding `w`, the levels `N`, `N'` and the constant `α`. -/
noncomputable def massSq (n w : ℤ) (R α N N' : ℝ) : ℝ :=
  (n : ℝ) ^ 2 / R ^ 2 + (w : ℝ) ^ 2 * R ^ 2 / α ^ 2 + 2 / α * (N + N' - 2)

/-- **T-duality**: the spectrum does not change when `R` becomes `α/R` and momentum and winding
change places. -/
theorem t_duality (n w : ℤ) (R α N N' : ℝ) (hR : R ≠ 0) (hα : α ≠ 0) :
    massSq n w R α N N' = massSq w n (α / R) α N N' := by
  unfold massSq
  field_simp
  ring

/-- The radius that the duality fixes. -/
theorem self_dual {R α : ℝ} (hR : 0 < R) : R = α / R ↔ R = √α := by
  constructor
  · intro h
    have h2 : R ^ 2 = α := by field_simp at h; nlinarith
    rw [← h2, sqrt_sq hR.le]
  · intro h
    rw [h, div_sqrt]

/-- At the self-dual radius the states with `n = w = 1`, `N = 1`, `N' = 0` are massless. -/
theorem enhanced_massless {α : ℝ} (hα : 0 < α) : massSq 1 1 (√α) α 1 0 = 0 := by
  unfold massSq
  rw [sq_sqrt hα.le]
  field_simp
  ring

/-- The part of the mass that depends on the radius is at least `2|nw|/α`: no radius makes both
the momentum and the winding light. -/
theorem mass_floor (n w : ℤ) {R α : ℝ} (hR : 0 < R) (hα : 0 < α) :
    2 * ((n : ℝ) * w) / α ≤ (n : ℝ) ^ 2 / R ^ 2 + (w : ℝ) ^ 2 * R ^ 2 / α ^ 2 := by
  have h : (n : ℝ) ^ 2 / R ^ 2 + (w : ℝ) ^ 2 * R ^ 2 / α ^ 2 - 2 * ((n : ℝ) * w) / α =
      ((n : ℝ) / R - w * R / α) ^ 2 := by
    field_simp
    ring
  nlinarith [sq_nonneg ((n : ℝ) / R - w * R / α)]

/-- The worked example: at `R = 2√α` the states `(1, 0)` and `(0, 1)` weigh `1/(4α)` and `4/α`
above their level, and at the dual radius `√α/2` they change places. -/
theorem duality_example {α : ℝ} (hα : 0 < α) :
    massSq 1 0 (2 * √α) α 1 1 = 1 / (4 * α) ∧ massSq 0 1 (2 * √α) α 1 1 = 4 / α ∧
    massSq 1 0 (√α / 2) α 1 1 = 4 / α ∧ massSq 0 1 (√α / 2) α 1 1 = 1 / (4 * α) := by
  have h := sq_sqrt hα.le
  unfold massSq
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [mul_pow, div_pow, h]
    field_simp
    ring

/-- The winding of a closed string around the circle is the integer of RP `winding-integral`: the string that
goes `w` times around gives the integral `2πi·w`. -/
theorem winding_number {R : ℝ} (hR : R ≠ 0) (w : ℤ) :
    ∫ θ in (0:ℝ)..2 * π * w,
        (R * Complex.exp (θ * Complex.I) * Complex.I) / (0 + R * Complex.exp (θ * Complex.I) - 0)
      = w * (2 * π * Complex.I) :=
  Logarithm.winding_circle 0 hR w

/-! ## The vacuum: Ricci-flat spaces -/

/-- A Ricci-flat metric (`λ = 0`) is a fixed point of the Ricci flow: its scale does not move. -/
theorem ricci_flat_fixed (t : ℝ) : HasDerivAt (fun s : ℝ => 1 - 2 * 0 * s) 0 t := by
  simpa using RicciFlow.einstein_scale 0 t

/-- The Chern classes of the quartic surface in `ℂP³`: `(1 + h)⁴ = (1 + 4h)(1 + 6h²)` up to
`h³`, so `c₁ = 0` and `c₂ = 6h²`; the Euler characteristic is `6 · 4 = 24`. -/
theorem quartic_chern (h : ℤ) :
    (1 + h) ^ 4 - (1 + 4 * h) * (1 + 6 * h ^ 2) = h ^ 3 * (h - 20) ∧ (6 * 4 : ℤ) = 24 := by
  constructor
  · ring
  · norm_num

/-- The Chern classes of the quintic threefold in `ℂP⁴`:
`(1 + h)⁵ = (1 + 5h)(1 + 10h² - 40h³)` up to `h⁴`, so `c₁ = 0` and `c₃ = -40h³`. -/
theorem quintic_chern (h : ℤ) :
    (1 + h) ^ 5 - (1 + 5 * h) * (1 + 10 * h ^ 2 - 40 * h ^ 3)
      = h ^ 4 * (h + 205) := by ring

/-- The Euler characteristic of the quintic: `-40 · 5 = -200 = 2 (1 - 101)`; half of its size is
the number of generations, `100`, and three generations need `|χ| = 6`. -/
theorem quintic_euler :
    (-40 * 5 : ℤ) = -200 ∧ (2 * (1 - 101) : ℤ) = -200 ∧ (200 / 2 : ℤ) = 100 ∧ (6 / 2 : ℤ) = 3 := by
  norm_num

end Strings
