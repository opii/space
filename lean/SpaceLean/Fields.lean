/-
The arithmetic of lesson `fields_medal_laureates` (Fields Medal laureates): the count of the medals, the theorem of
Archimedes on the reverse of the medal, and one small computation for each of the laureates'
theorems that the page meets.
-/
import Mathlib
import SpaceLean.Primes
import SpaceLean.Strings

open Real Asymptotics

namespace Fields

/-! ## The medal -/

/-- Twenty-one congresses from 1936 to 2026 gave sixty-eight medals. -/
theorem laureate_count :
    2 + 2 + 2 + 2 + 2 + 4 + 4 + 2 + 4 + 3 + 3 + 4 + 4 + 4 + 2 + 4 + 4 + 4 + 4 + 4 + 4 = 68 := by
  norm_num

/-- Archimedes, on the reverse of the medal: a sphere has two thirds of the volume and two thirds
of the whole surface of the cylinder drawn around it. -/
theorem sphere_cylinder (r : ℝ) :
    4 / 3 * π * r ^ 3 = 2 / 3 * (π * r ^ 2 * (2 * r)) ∧
    4 * π * r ^ 2 = 2 / 3 * (2 * (π * r ^ 2) + 2 * π * r * (2 * r)) := by
  constructor <;> ring

/-! ## Packings of spheres (Viazovska, 2022) -/

/-- The hexagonal packing of the plane: a disc of radius `1/2` in a cell of area `√3/2`. -/
theorem hexagonal_density : π * (1 / 2) ^ 2 / (√3 / 2) = π / (2 * √3) := by
  have h : (√3 : ℝ) ≠ 0 := by positivity
  field_simp

/-- The lattice `E₈`: one ball of radius `1/√2` in a cell of volume one; the ball of dimension
eight has the volume `π⁴r⁸/24`. -/
theorem e8_density : π ^ 4 / 24 * (1 / √2) ^ 8 = π ^ 4 / 384 := by
  have h : (√2 : ℝ) ^ 8 = 16 := by
    have h2 : (√2 : ℝ) ^ 2 = 2 := sq_sqrt (by norm_num)
    calc (√2 : ℝ) ^ 8 = ((√2) ^ 2) ^ 4 := by ring
      _ = 16 := by rw [h2]; norm_num
  rw [one_div, inv_pow, h]
  ring

/-- The Leech lattice: one ball of radius one in a cell of volume one; the ball of dimension
twenty-four has the volume `π¹²r²⁴/12!`. -/
theorem leech_density : π ^ 12 / (Nat.factorial 12 : ℝ) * 1 ^ 24 = π ^ 12 / 479001600 := by
  norm_num [Nat.factorial]

/-! ## Primes (Selberg 1950, Tao 2006, Maynard 2022) -/

/-- Five primes in an arithmetic progression of difference six: 5, 11, 17, 23, 29. -/
theorem prime_progression_five : ∀ k < 5, (5 + 6 * k).Prime := by decide +kernel

/-- Six primes in an arithmetic progression of difference thirty: 7, 37, 67, 97, 127, 157. -/
theorem prime_progression_six : ∀ k < 6, (7 + 30 * k).Prime := by decide +kernel

/-- The progression of difference six cannot go on: the next term is `35`. -/
theorem progression_stops : ¬ (5 + 6 * 5).Prime := by decide +kernel

/-- The prime number theorem, which Selberg and Erdős proved without complex analysis, as
Mathlib has it. -/
theorem prime_number_theorem :
    (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) ~[Filter.atTop] (fun x => x / Real.log x) :=
  Primes.prime_number_theorem

/-- Fermat's last theorem for the exponents three and four, the cases Mathlib proves. -/
theorem fermat_three_four : FermatLastTheoremFor 3 ∧ FermatLastTheoremFor 4 :=
  ⟨fermatLastTheoremThree, fermatLastTheoremFour⟩

/-! ## Knots, surfaces and their moduli (Jones 1990, Mirzakhani 2014, Yau 1982) -/

/-- The Jones polynomial of the trefoil, `t + t³ - t⁴`, is `1` at `t = 1` and `-3` at `t = -1`:
the absolute value `3` is the determinant of the knot. -/
theorem trefoil_jones :
    ((1 : ℤ) + 1 ^ 3 - 1 ^ 4 = 1) ∧ ((-1 : ℤ) + (-1) ^ 3 - (-1) ^ 4 = -3) := by norm_num

/-- The polynomial of the trefoil is not that of its mirror image: at `t = 2` the two
values `2 + 8 - 16` and `1/2 + 1/8 - 1/16` differ. -/
theorem trefoil_chiral : ((2 : ℚ) + 2 ^ 3 - 2 ^ 4) ≠ (2⁻¹ + 2⁻¹ ^ 3 - 2⁻¹ ^ 4) := by norm_num

/-- The dimension `6g - 6 + 2n` of the space of hyperbolic surfaces of genus `g` with `n`
cusps: `6` for the closed surface of genus two, `2` for the torus with one cusp. -/
theorem moduli_dimension : 6 * 2 - 6 + 2 * 0 = 6 ∧ 6 * 1 - 6 + 2 * 1 = 2 := by norm_num

/-- Mirzakhani's volume of the space of tori with one geodesic boundary of length `L` is
`(L² + 4π²)/48`; for a cusp, `L = 0`, it is `π²/12`. -/
theorem mirzakhani_torus : ((0 : ℝ) ^ 2 + 4 * π ^ 2) / 48 = π ^ 2 / 12 := by ring

/-- The index of `d + d*` from even to odd forms, counted by harmonic forms: `2` on the
sphere and `0` on the torus, the Euler characteristics. -/
theorem index_examples : (1 + 1 - 0 : ℤ) = 2 - 2 * 0 ∧ (1 + 1 - 2 : ℤ) = 2 - 2 * 1 := by norm_num

/-- The Euler characteristic `-200` of the quintic, the Calabi–Yau space of lesson `string_theory_dimensions`. -/
theorem yau_quintic : (-40 * 5 : ℤ) = -200 := Strings.quintic_euler.1

end Fields
