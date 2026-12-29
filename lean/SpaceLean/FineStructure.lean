import Mathlib

/-!
# Spin–orbit coupling and the fine structure of hydrogen (lesson `spin_orbit_coupling`)

* **The values of `L · S`.** On the states of total angular momentum `j` the product `L · S`, in
  units of `ħ²`, is `(j(j+1) - l(l+1) - 3/4)/2` (`ls`): `l/2` for `j = l + 1/2` (`ls_plus`) and
  `-(l+1)/2` for `j = l - 1/2` (`ls_minus`). The interval is `l + 1/2` (`ls_interval`), and the
  `2j + 1` states of the two levels, weighted by their shifts, sum to zero (`centre_of_gravity`).
  For `l = 1` the block of the states `|0, ↑⟩`, `|1, ↓⟩` has the eigenvectors `(√2, 1)` and
  `(1, -√2)` with the eigenvalues `1/2` and `-1` (`block_eigen`).
* **Three corrections, one formula.** In units of `α⁴mc²` the kinetic correction (`kinetic`), the
  spin–orbit term (`spinOrbit`) and Darwin's term (`darwin`) add up to a number that depends on
  `n` and `j` only (`fine`): `fine_plus`, `fine_minus`, `fine_s_state`. The values of the level
  `n = 2` are in `level_two`, the interval of a level `l` in `interval`, and the interval of `2p`
  in micro-electronvolts in `interval_2p`.
* **The Thomas half.** With `γ²(1 - β²) = 1` the exact rate of the turn, `γ²β²/(γ + 1)`, is
  `γ - 1` (`thomas_rate`), which lies between `β²/2` and `γ²β²/2` (`thomas_half`). Magnetism
  gives `g/2`, the turning frame takes away `1/2` (`thomas_factor`).
* **Nuclei.** The oscillator in space closes its shells at `(M+1)(M+2)(M+3)/3` states
  (`oscillator_closure`): 2, 8, 20, 40, 70, 112; the levels that the spin–orbit term pulls down
  turn the last four into the magic numbers 28, 50, 82, 126 (`magic_numbers`).

The geometric theorem behind the half, the rotation left by three boosts, is `RP_triangle_defect` of
`ReferencePoints.lean` (from `HyperbolicQuantum.wigner_decomposition`).
-/

open Real

namespace FineStructure

/-! ## The values of `L · S` -/

/-- `L · S` in units of `ħ²` on the states of total angular momentum `j`, for spin `1/2`. -/
noncomputable def ls (j l : ℝ) : ℝ := (j * (j + 1) - l * (l + 1) - 3 / 4) / 2

theorem ls_plus (l : ℝ) : ls (l + 1 / 2) l = l / 2 := by
  unfold ls
  ring

theorem ls_minus (l : ℝ) : ls (l - 1 / 2) l = -(l + 1) / 2 := by
  unfold ls
  ring

/-- Landé's interval rule: the two levels are `l + 1/2` apart. -/
theorem ls_interval (l : ℝ) : ls (l + 1 / 2) l - ls (l - 1 / 2) l = l + 1 / 2 := by
  unfold ls
  ring

/-- The centre of gravity stays: `2j + 1` states on each level, weighted by the shifts. -/
theorem centre_of_gravity (l : ℝ) :
    (2 * (l + 1 / 2) + 1) * ls (l + 1 / 2) l
      + (2 * (l - 1 / 2) + 1) * ls (l - 1 / 2) l = 0 := by
  unfold ls
  ring

/-- The block of `L · S / ħ²` on `|m_l = 0, ↑⟩`, `|m_l = 1, ↓⟩` for `l = 1` has the rows
`(0, √2/2)` and `(√2/2, -1/2)`; `(√2, 1)` and `(1, -√2)` are its eigenvectors, with the
eigenvalues `1/2` and `-1`. -/
theorem block_eigen :
    (0 * √2 + √2 / 2 * 1 = 1 / 2 * √2 ∧ √2 / 2 * √2 + -1 / 2 * 1 = 1 / 2 * 1)
      ∧ (0 * 1 + √2 / 2 * (-√2) = -1 * 1 ∧ √2 / 2 * 1 + -1 / 2 * (-√2) = -1 * (-√2)) := by
  have h : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨by ring, ?_⟩, ?_, by ring⟩
  · linear_combination (1 / 2 : ℝ) * h
  · linear_combination (-1 / 2 : ℝ) * h

/-! ## Three corrections of order `α⁴mc²`, in units of `α⁴mc²` -/

/-- The correction from the relativistic kinetic energy, `-p⁴/(8m³c²)`. -/
noncomputable def kinetic (n l : ℝ) : ℝ := -(1 / (2 * n ^ 4)) * (n / (l + 1 / 2) - 3 / 4)

/-- The spin–orbit term, for `l > 0`. -/
noncomputable def spinOrbit (n l j : ℝ) : ℝ := 1 / (2 * n ^ 3) * ls j l / (l * (l + 1 / 2) * (l + 1))

/-- Darwin's term, for `l = 0`. -/
noncomputable def darwin (n : ℝ) : ℝ := 1 / (2 * n ^ 3)

/-- The fine structure: it depends on `n` and `j` only. -/
noncomputable def fine (n j : ℝ) : ℝ := -(1 / (2 * n ^ 4)) * (n / (j + 1 / 2) - 3 / 4)

theorem fine_plus {n l : ℝ} (hn : n ≠ 0) (hl : 0 < l) :
    kinetic n l + spinOrbit n l (l + 1 / 2) = fine n (l + 1 / 2) := by
  unfold kinetic spinOrbit fine
  rw [ls_plus]
  have h1 : l ≠ 0 := hl.ne'
  have h2 : l + 1 / 2 ≠ 0 := by positivity
  have h3 : l + 1 ≠ 0 := by positivity
  have h4 : l + 1 / 2 + 1 / 2 ≠ 0 := by positivity
  field_simp
  ring

theorem fine_minus {n l : ℝ} (hn : n ≠ 0) (hl : 0 < l) :
    kinetic n l + spinOrbit n l (l - 1 / 2) = fine n (l - 1 / 2) := by
  unfold kinetic spinOrbit fine
  rw [ls_minus]
  have h1 : l ≠ 0 := hl.ne'
  have h2 : l + 1 / 2 ≠ 0 := by positivity
  have h3 : l + 1 ≠ 0 := by positivity
  have h4 : l - 1 / 2 + 1 / 2 ≠ 0 := by rw [sub_add_cancel]; exact h1
  field_simp
  ring

theorem fine_s_state {n : ℝ} (hn : n ≠ 0) :
    kinetic n 0 + darwin n = fine n (1 / 2) := by
  unfold kinetic darwin fine
  field_simp
  ring

/-- The level `n = 2`: the three corrections of `2s`, `2p` and their sums. -/
theorem level_two :
    kinetic 2 0 = -13 / 128 ∧ darwin 2 = 1 / 16 ∧ kinetic 2 1 = -7 / 384
      ∧ spinOrbit 2 1 (3 / 2) = 1 / 96 ∧ spinOrbit 2 1 (1 / 2) = -1 / 48
      ∧ fine 2 (1 / 2) = -5 / 128 ∧ fine 2 (3 / 2) = -1 / 128
      ∧ fine 2 (3 / 2) - fine 2 (1 / 2) = 1 / 32 := by
  unfold kinetic darwin spinOrbit fine ls
  norm_num

/-- The interval between `j = l + 1/2` and `j = l - 1/2`. -/
theorem interval {n l : ℝ} (hn : n ≠ 0) (hl : 0 < l) :
    fine n (l + 1 / 2) - fine n (l - 1 / 2) = 1 / (2 * n ^ 3 * l * (l + 1)) := by
  unfold fine
  have h1 : l ≠ 0 := hl.ne'
  have h3 : l + 1 ≠ 0 := by positivity
  have h4 : l + 1 / 2 + 1 / 2 ≠ 0 := by positivity
  have h5 : l - 1 / 2 + 1 / 2 ≠ 0 := by rw [sub_add_cancel]; exact h1
  field_simp
  ring

/-- The interval of the level `2p` of hydrogen, `α⁴mc²/32` with `mc² = 510 998.95` eV, in
micro-electronvolts. -/
theorem interval_2p {α : ℝ} (h1 : 1 / 137.036 < α) (h2 : α < 1 / 137.035) :
    45.28 < α ^ 4 * 510998.95 * 1000000 / 32 ∧
    α ^ 4 * 510998.95 * 1000000 / 32 < 45.29 := by
  have hα : 0 < α := lt_trans (by norm_num) h1
  have l4 : (1 / 137.036 : ℝ) ^ 4 < α ^ 4 := by gcongr
  have u4 : α ^ 4 < (1 / 137.035 : ℝ) ^ 4 := by gcongr
  have lo : (45.28 : ℝ) < (1 / 137.036) ^ 4 * 510998.95 * 1000000 / 32 := by norm_num
  have hi : (1 / 137.035 : ℝ) ^ 4 * 510998.95 * 1000000 / 32 < 45.29 := by norm_num
  constructor <;> linarith

/-! ## The Thomas half -/

/-- The exact rate of the Thomas turn on a circle, in units of the orbital rate. -/
theorem thomas_rate {β γ : ℝ} (hγ : 0 < γ) (h : γ ^ 2 * (1 - β ^ 2) = 1) :
    γ ^ 2 * β ^ 2 / (γ + 1) = γ - 1 := by
  have h1 : γ + 1 ≠ 0 := by positivity
  rw [div_eq_iff h1]
  linear_combination (-1 : ℝ) * h

/-- The half: `γ - 1` lies between `β²/2` and `γ²β²/2`. -/
theorem thomas_half {β γ : ℝ} (hγ : 1 ≤ γ) (h : γ ^ 2 * (1 - β ^ 2) = 1) :
    β ^ 2 / 2 ≤ γ - 1 ∧ γ - 1 ≤ γ ^ 2 * β ^ 2 / 2 := by
  have hb : γ ^ 2 * β ^ 2 = γ ^ 2 - 1 := by linear_combination (-1 : ℝ) * h
  have h0 : 0 < γ := by linarith
  have h2 : 0 < γ ^ 2 := by positivity
  constructor
  · have key : γ ^ 2 * β ^ 2 ≤ γ ^ 2 * (2 * (γ - 1)) := by
      rw [hb]
      nlinarith [mul_nonneg (sq_nonneg (γ - 1)) (by linarith : (0 : ℝ) ≤ 2 * γ + 1)]
    have := le_of_mul_le_mul_left key h2
    linarith
  · rw [hb]
    nlinarith [sq_nonneg (γ - 1)]

/-- Magnetism gives `g/2`, the turning frame takes away `1/2`: a half is left for `g = 2`, and
nothing for `g = 1`. -/
theorem thomas_factor : ((2 : ℝ) / 2 - 1 / 2 = 1 / 2) ∧ ∀ g : ℝ, g / 2 - 1 / 2 = 0 ↔ g = 1 := by
  refine ⟨by norm_num, fun g => ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩⟩

/-! ## Nuclei: the closures of the oscillator and the magic numbers -/

/-- Shell `N` of the oscillator in space holds `(N + 1)(N + 2)` states with spin. -/
theorem oscillator_closure (M : ℕ) :
    3 * ∑ N ∈ Finset.range (M + 1), (N + 1) * (N + 2)
      = (M + 1) * (M + 2) * (M + 3) := by
  induction M with
  | zero => norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- The levels `j = 7/2, 9/2, 11/2, 13/2` hold `2j + 1 = 8, 10, 12, 14` states. -/
theorem magic_numbers : 20 + 8 = 28 ∧ 40 + 10 = 50 ∧ 70 + 12 = 82 ∧ 112 + 14 = 126 := by
  decide

end FineStructure
