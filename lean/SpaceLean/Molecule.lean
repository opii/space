import Mathlib

/-!
# Many particles and Born–Oppenheimer: a molecule in numbers (lesson `many_particle_born_oppenheimer`)

* **A swap is a mirror.** Slater's determinant of two orbitals changes sign when the two particles
  are swapped (`slater_swap`), vanishes where the particles meet (`slater_same_point`) and
  vanishes when the two orbitals are equal (`slater_same_orbital`, Pauli's principle). Two swaps
  with a common particle make the cycle `0 → 1 → 2 → 0`, an even permutation of order three
  (`two_swaps_cycle`); that their mirrors meet at `60°` is `QuantumFirst.simple_roots_angle`.
  For two particles every state is symmetric plus antisymmetric (`count_two`); for three
  particles a third kind appears (`count_three`). The mean squares of the separation of two
  particles in the antisymmetric and in the symmetric state differ by the exchange term, and
  their mean is the value for distinguishable particles (`exchange_gap`).
* **Two orbitals.** The secular equation of the Ritz method in the plane of two equal orbitals has
  the two roots `(h ± b)/(1 ± S)` (`lcao_roots`); with `h = -1/2 - J` and `b = -S/2 - K` they are
  `-1/2 - (J ± K)/(1 ± S)` (`lcao_energy`).
* **Why the fourth root.** If the mass of the nuclei is `1/ε⁴`, the quantum of the oscillator at
  the bottom of the curve is `ε² √k` (`vib_quantum`), the rotational constant is `ε⁴/(2R²)`, the
  mean square width of the lowest state is `ε²/(2√k)` and the mean square speed is `ε⁶ √k/2`
  (`rotor_width_speed`). For the hydrogen molecular ion `0.1816 < ε < 0.1817`
  (`eps_hydrogen_ion`). On one curve the squares of the vibrational quanta and the rotational
  constants of two isotopes are in the inverse ratio of the masses (`isotope`).
* **The atom as the smallest molecule.** With `x = m/M` the exact energy `-1/(2(1+x))` of the
  hydrogen atom is the clamped value `-1/2`, plus the diagonal term `x/2`, plus a remainder
  `-x²/(2(1+x))` of second order (`hydrogen_bo`, `hydrogen_bo_bound`); the diagonal term is
  `7.41 meV` (`hydrogen_diagonal`).
-/

namespace Molecule

/-! ## A swap is a mirror -/

/-- Swapping the two particles (the two rows) changes the sign of Slater's determinant. -/
theorem slater_swap (a b c d : ℝ) :
    Matrix.det !![a, b; c, d] = -Matrix.det !![c, d; a, b] := by
  rw [Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  ring

/-- Where the two particles meet (two equal rows) the determinant vanishes. -/
theorem slater_same_point (a b : ℝ) : Matrix.det !![a, b; a, b] = 0 := by
  rw [Matrix.det_fin_two_of]
  ring

/-- Pauli's principle: two equal orbitals (two equal columns) give the zero function. -/
theorem slater_same_orbital (a b : ℝ) : Matrix.det !![a, a; b, b] = 0 := by
  rw [Matrix.det_fin_two_of]
  ring

/-- The product of two swaps with a common particle. -/
def swapCycle : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

/-- Two swaps with a common particle make the cycle `0 → 1 → 2 → 0`: its cube is the identity and
it is an even permutation, a rotation and not a mirror. -/
theorem two_swaps_cycle :
    swapCycle 0 = 1 ∧ swapCycle 1 = 2 ∧ swapCycle 2 = 0 ∧ swapCycle ^ 3 = 1 ∧
    Equiv.Perm.sign swapCycle = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Two particles in `d` orbitals: `d²` states are `d(d+1)/2` symmetric and `d(d-1)/2`
antisymmetric ones. -/
theorem count_two (d : ℚ) : d ^ 2 = d * (d + 1) / 2 + d * (d - 1) / 2 := by ring

/-- Three particles in `d` orbitals: besides the symmetric and the antisymmetric states there are
`2 d (d² - 1)/3` states of mixed symmetry. -/
theorem count_three (d : ℚ) :
    d ^ 3 = d * (d + 1) * (d + 2) / 6
      + d * (d - 1) * (d - 2) / 6 + 2 * (d * (d ^ 2 - 1) / 3) := by
  ring

/-- The exchange term `2c²`, `c = ⟨1|x|2⟩`: it separates the antisymmetric from the symmetric
state, and the mean of the two is the value for distinguishable particles. -/
theorem exchange_gap (a b m₁ m₂ c : ℝ) :
    (a + b - 2 * m₁ * m₂ + 2 * c ^ 2) - (a + b - 2 * m₁ * m₂ - 2 * c ^ 2)
      = 4 * c ^ 2 ∧
    ((a + b - 2 * m₁ * m₂ + 2 * c ^ 2)
        + (a + b - 2 * m₁ * m₂ - 2 * c ^ 2)) / 2
      = a + b - 2 * m₁ * m₂ := by
  constructor <;> ring

/-! ## Two orbitals -/

/-- The Ritz method in the plane of two equal orbitals: diagonal entries `h`, off-diagonal entry
`b`, overlap `S`. The secular equation has exactly the roots `(h + b)/(1 + S)`, `(h - b)/(1 - S)`. -/
theorem lcao_roots (h b S E : ℝ) (h1 : 1 + S ≠ 0) (h2 : 1 - S ≠ 0) :
    (h - E) ^ 2 - (b - E * S) ^ 2 = 0 ↔
      E = (h + b) / (1 + S) ∨ E = (h - b) / (1 - S) := by
  have key : (h - E) ^ 2 - (b - E * S) ^ 2
      = ((h + b) - E * (1 + S)) * ((h - b) - E * (1 - S)) := by ring
  rw [key, mul_eq_zero, eq_div_iff h1, eq_div_iff h2]
  constructor
  · rintro (H | H)
    · left; linarith
    · right; linarith
  · rintro (H | H)
    · left; linarith
    · right; linarith

/-- The two energies of the electron of the hydrogen molecular ion in the plane of two `1s`
orbitals: `h = -1/2 - J`, `b = -S/2 - K`. -/
theorem lcao_energy (J K S : ℝ) (h1 : 1 + S ≠ 0) (h2 : 1 - S ≠ 0) :
    ((-1 / 2 - J) + (-S / 2 - K)) / (1 + S) = -1 / 2 - (J + K) / (1 + S) ∧
    ((-1 / 2 - J) - (-S / 2 - K)) / (1 - S) = -1 / 2 - (J - K) / (1 - S) := by
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-! ## Why the fourth root -/

/-- If the mass is `1/ε⁴`, the frequency `√(k/μ) = √(k ε⁴)` of the oscillator is `ε² √k`. -/
theorem vib_quantum (k ε : ℝ) : Real.sqrt (k * ε ^ 4) = ε ^ 2 * Real.sqrt k := by
  have h : k * ε ^ 4 = (ε ^ 2) ^ 2 * k := by ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (sq_nonneg ε)]

/-- With the mass `1/ε⁴`, the distance `R` and `s = √k`: the rotational constant `1/(2μR²)`, the
mean square width `1/(2μω)` and the mean square speed `ω/(2μ)`, where `ω = ε² s`. -/
theorem rotor_width_speed (ε R s : ℝ) (hε : ε ≠ 0) (hR : R ≠ 0) (hs : s ≠ 0) :
    1 / (2 * (1 / ε ^ 4) * R ^ 2) = ε ^ 4 / (2 * R ^ 2) ∧
    1 / (2 * (1 / ε ^ 4) * (ε ^ 2 * s)) = ε ^ 2 / (2 * s) ∧
    ε ^ 2 * s / (2 * (1 / ε ^ 4)) = ε ^ 6 * s / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The hydrogen molecular ion: the reduced mass of two protons is `1836.15…/2` electron masses,
so `ε⁴ = 2/1836.15…` and `0.1816 < ε < 0.1817`. -/
theorem eps_hydrogen_ion :
    (0.1816 : ℝ) ^ 4 < 2 / 1836.152673426 ∧ (2 : ℝ) / 1836.152673426 < 0.1817 ^ 4 := by
  constructor <;> norm_num

/-- Isotopes on one curve: the squares of the vibrational quanta `k/μ` and the rotational
constants `1/(2μR²)` are in the inverse ratio of the masses. -/
theorem isotope (k R μ₁ μ₂ : ℝ) (hk : k ≠ 0) (hR : R ≠ 0) (h1 : μ₁ ≠ 0)
    (h2 : μ₂ ≠ 0) :
    (k / μ₂) / (k / μ₁) = μ₁ / μ₂ ∧
    (1 / (2 * μ₂ * R ^ 2)) / (1 / (2 * μ₁ * R ^ 2)) = μ₁ / μ₂ := by
  constructor <;> field_simp

/-! ## The atom as the smallest molecule -/

/-- With `x = m/M`: exact energy, minus the clamped value and the diagonal term, is of second
order in `x`. -/
theorem hydrogen_bo (x : ℝ) (hx : 0 < x) :
    -1 / (2 * (1 + x)) - (-1 / 2 + x / 2) = -x ^ 2 / (2 * (1 + x)) := by
  have h : 1 + x ≠ 0 := by positivity
  field_simp
  ring

/-- The remainder is negative and smaller than `x²/2`. -/
theorem hydrogen_bo_bound (x : ℝ) (hx : 0 < x) :
    -(x ^ 2 / 2) ≤ -1 / (2 * (1 + x)) - (-1 / 2 + x / 2) ∧
    -1 / (2 * (1 + x)) - (-1 / 2 + x / 2) ≤ 0 := by
  rw [hydrogen_bo x hx, neg_div]
  have h : 0 ≤ x ^ 2 / (2 * (1 + x)) := by positivity
  have h' : x ^ 2 / (2 * (1 + x)) ≤ x ^ 2 / (2 * 1) := by gcongr; linarith
  norm_num at h'
  constructor <;> linarith

/-- The diagonal term of the hydrogen atom in meV: half a hartree (`27211.386… / 2` meV) times
`m/M = 1/1836.15…`. -/
theorem hydrogen_diagonal :
    (7.40 : ℝ) < 27211.386246 / (2 * 1836.152673426) ∧
    (27211.386246 : ℝ) / (2 * 1836.152673426) < 7.42 := by
  constructor <;> norm_num

end Molecule
