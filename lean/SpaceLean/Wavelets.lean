/-
Wavelets: time and scale (lesson `wavelets_time_scale`).

* The Haar step on sequences: `avg x k = (x₂ₖ + x₂ₖ₊₁)/√2`, `diff x k = (x₂ₖ - x₂ₖ₊₁)/√2`.
  It keeps the energy for every length (`haar_step_energy`), it keeps inner products
  (`haar_step_inner`), it is inverted by `synth` (`synth_avg_diff`, `avg_synth`, `diff_synth`),
  and the whole pyramid keeps the energy for every depth (`pyramid_energy`).
* The worked example with eight numbers `x8 = (4, 6, 10, 12, 8, 6, 5, 5)`: the three levels of
  averages and differences and the energy `446` (`x8_level1` … `x8_energy_coefficients`).
* The Haar functions on the line: `phi` (the indicator of `[0, 1)`), `psi` (the mother wavelet),
  `haar j k x = √(2ʲ) ψ(2ʲ x - k)` for integers `j`, `k`. The scaling equations
  (`phi_scaling`, `psi_scaling`), the integrals (`integral_phi`, `integral_psi`,
  `integral_psi_sq`, `integral_phi_mul_psi`), and orthonormality in general:
  `haar_orthonormal`. The coefficient of a linear function (`haar_coeff_linear`), of a jump
  (`haar_coeff_jump`) and the bound for a Hölder function (`haar_coeff_holder`).
* The two filters read as Z-transforms: `haar_power_complementary`,
  `haar_perfect_reconstruction`.
* Daubechies' four coefficients `h0 … h3` (with `√3`): the sum, the energy, orthogonality to
  the shift by two, two vanishing moments (`daubechies_sum` … `daubechies_moment_one`), the
  autocorrelations (`daubechies_autocorr`), the values of the scaling function at the integers
  and half-integers (`daubechies_integer_values`, `daubechies_half_values`), the polynomial identity behind them
  (`daubechies_bezout`), and the converse `daubechies_unique`: the four linear and quadratic
  conditions leave exactly these coefficients and their mirror image.
* The Mexican hat `(1 - x²) e^{-x²/2}`: minus the second derivative of the Gaussian
  (`mexicanHat_eq_neg_deriv2`), with zero integral (`integral_mexicanHat`).
* The group `x ↦ ax + b`: composition, and the invariance of `da db / a²` and of the
  hyperbolic metric of the upper half-plane under it (`affine_comp`, `affine_measure_invariant`,
  `affine_metric_invariant`); every dyadic cell has the invariant area one (`dyadic_cell_area`).

Mathlib has no wavelets and no multiresolution analysis (its "Haar" is the Haar measure of a
group, another subject); the definitions here are ours. Not proved here: that the Haar
functions are complete in `L²`, the existence and regularity of Daubechies' scaling function,
the reconstruction formula of the continuous transform, the theorem that the decay of the
coefficients measures the Hölder exponent.
-/
import Mathlib

open MeasureTheory Set Filter Topology Finset

namespace Wavelets

/-! ## The Haar step on sequences -/

/-- The scaled average of the pair `(x₂ₖ, x₂ₖ₊₁)`. -/
noncomputable def avg (x : ℕ → ℝ) (k : ℕ) : ℝ := (x (2 * k) + x (2 * k + 1)) / √2

/-- The scaled difference of the pair `(x₂ₖ, x₂ₖ₊₁)`. -/
noncomputable def diff (x : ℕ → ℝ) (k : ℕ) : ℝ := (x (2 * k) - x (2 * k + 1)) / √2

/-- The inverse step: from averages `s` and differences `d` back to the sequence. -/
noncomputable def synth (s d : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i % 2 = 0 then (s (i / 2) + d (i / 2)) / √2 else (s (i / 2) - d (i / 2)) / √2

theorem sqrt_two_sq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem sqrt_two_ne : (√2 : ℝ) ≠ 0 := by positivity

/-- One pair: the rotation by 45° keeps the sum of squares. -/
theorem haar_pair_energy (a b : ℝ) :
    ((a + b) / √2) ^ 2 + ((a - b) / √2) ^ 2 = a ^ 2 + b ^ 2 := by
  rw [div_pow, div_pow, sqrt_two_sq]; ring

/-- One pair against another: the step keeps the inner product. -/
theorem haar_pair_inner (a b c d : ℝ) :
    (a + b) / √2 * ((c + d) / √2) + (a - b) / √2 * ((c - d) / √2) = a * c + b * d := by
  have h := sqrt_two_sq
  field_simp
  simp only [h]
  ring

/-- **The Haar step keeps the energy**, for every length `2n`. -/
theorem haar_step_energy (x : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, avg x k ^ 2 + ∑ k ∈ range n, diff x k ^ 2
      = ∑ i ∈ range (2 * n), x i ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      sum_range_succ, sum_range_succ, ← ih]
    have h := haar_pair_energy (x (2 * n)) (x (2 * n + 1))
    unfold avg diff
    linarith

/-- The Haar step keeps inner products (it is an orthogonal map), for every length `2n`. -/
theorem haar_step_inner (x y : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range n, avg x k * avg y k + ∑ k ∈ range n, diff x k * diff y k
      = ∑ i ∈ range (2 * n), x i * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, show 2 * (n + 1) = 2 * n + 1 + 1 by ring,
      sum_range_succ, sum_range_succ, ← ih]
    have h := haar_pair_inner (x (2 * n)) (x (2 * n + 1)) (y (2 * n)) (y (2 * n + 1))
    unfold avg diff
    linarith

/-- The even entry comes back from the average and the difference. -/
theorem haar_inverse_even (x : ℕ → ℝ) (k : ℕ) : (avg x k + diff x k) / √2 = x (2 * k) := by
  unfold avg diff
  have h := sqrt_two_sq
  field_simp
  simp only [h]
  ring

/-- The odd entry comes back from the average and the difference. -/
theorem haar_inverse_odd (x : ℕ → ℝ) (k : ℕ) : (avg x k - diff x k) / √2 = x (2 * k + 1) := by
  unfold avg diff
  have h := sqrt_two_sq
  field_simp
  simp only [h]
  ring

/-- **The Haar step is invertible**: synthesis after analysis is the identity. -/
theorem synth_avg_diff (x : ℕ → ℝ) : synth (avg x) (diff x) = x := by
  funext i
  unfold synth
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · have h1 : 2 * k % 2 = 0 := by omega
    have h2 : 2 * k / 2 = k := by omega
    simp only [h1, h2, ↓reduceIte]; exact haar_inverse_even x k
  · have h1 : ¬ (2 * k + 1) % 2 = 0 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp only [h1, h2, ↓reduceIte]; exact haar_inverse_odd x k

/-- Analysis after synthesis gives back the averages. -/
theorem avg_synth (s d : ℕ → ℝ) : avg (synth s d) = s := by
  funext k
  unfold avg synth
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  have h3 : ¬ (2 * k + 1) % 2 = 0 := by omega
  have h4 : (2 * k + 1) / 2 = k := by omega
  simp only [h1, h3, h2, h4, ↓reduceIte]
  have h := sqrt_two_sq
  field_simp
  simp only [h]
  ring

/-- Analysis after synthesis gives back the differences. -/
theorem diff_synth (s d : ℕ → ℝ) : diff (synth s d) = d := by
  funext k
  unfold diff synth
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  have h3 : ¬ (2 * k + 1) % 2 = 0 := by omega
  have h4 : (2 * k + 1) / 2 = k := by omega
  simp only [h1, h3, h2, h4, ↓reduceIte]
  have h := sqrt_two_sq
  field_simp
  simp only [h]
  ring

/-- **The pyramid keeps the energy**, for every depth `J`: a signal of length `2ᴶ` has the
energy of its last average plus the energies of the differences of all levels. -/
theorem pyramid_energy (J : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range (2 ^ J), x i ^ 2
      = (avg^[J] x 0) ^ 2 + ∑ j ∈ range J, ∑ k ∈ range (2 ^ (J - 1 - j)), diff (avg^[j] x) k ^ 2 := by
  induction J generalizing x with
  | zero => simp
  | succ J ih =>
    rw [pow_succ, mul_comm, ← haar_step_energy, ih (avg x), sum_range_succ', Function.iterate_succ_apply]
    have e : ∀ j ∈ range J, ∑ k ∈ range (2 ^ (J + 1 - 1 - (j + 1))), diff (avg^[j + 1] x) k ^ 2
        = ∑ k ∈ range (2 ^ (J - 1 - j)), diff (avg^[j] (avg x)) k ^ 2 := by
      intro j _
      rw [show J + 1 - 1 - (j + 1) = J - 1 - j by omega, Function.iterate_succ_apply]
    rw [sum_congr rfl e]
    simp only [Function.iterate_zero, id_eq, Nat.add_sub_cancel, Nat.sub_zero]
    ring

/-- The number of operations of the pyramid: `N/2 + N/4 + … + 1 = N - 1` pairs for `N = 2ᴶ`. -/
theorem pyramid_count (J : ℕ) : ∑ j ∈ range J, 2 ^ j = 2 ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ, ih, pow_succ]
    have : 1 ≤ 2 ^ J := Nat.one_le_two_pow
    omega

/-! ## The example with eight numbers -/

/-- The signal `(4, 6, 10, 12, 8, 6, 5, 5)`, continued by zeros. -/
def x8 : ℕ → ℝ
  | 0 => 4 | 1 => 6 | 2 => 10 | 3 => 12 | 4 => 8 | 5 => 6 | 6 => 5 | 7 => 5 | _ => 0

theorem div_sqrt_two (a : ℝ) : 2 * a / √2 = a * √2 := by
  have h := sqrt_two_sq
  field_simp
  simp only [h]
  ring

/-- Level one: the averages `(5√2, 11√2, 7√2, 5√2)` and the differences `(-√2, -√2, √2, 0)`. -/
theorem x8_level1 :
    (avg x8 0 = 5 * √2 ∧ avg x8 1 = 11 * √2 ∧ avg x8 2 = 7 * √2 ∧ avg x8 3 = 5 * √2) ∧
    (diff x8 0 = -√2 ∧ diff x8 1 = -√2 ∧ diff x8 2 = √2 ∧ diff x8 3 = 0) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp only [avg, diff, x8] <;>
    first
      | (rw [← div_sqrt_two]; norm_num)
      | (rw [show (-√2 : ℝ) = (-1) * √2 by ring, ← div_sqrt_two]; norm_num)
      | (rw [show (√2 : ℝ) = 1 * √2 by ring, ← div_sqrt_two]; norm_num)

/-- Level two: the averages `(16, 12)` and the differences `(-6, 2)`. -/
theorem x8_level2 :
    (avg (avg x8) 0 = 16 ∧ avg (avg x8) 1 = 12) ∧
    (diff (avg x8) 0 = -6 ∧ diff (avg x8) 1 = 2) := by
  obtain ⟨⟨a0, a1, a2, a3⟩, -⟩ := x8_level1
  have h := sqrt_two_sq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [avg, diff, Nat.mul_zero, Nat.mul_one, Nat.zero_add] at * <;>
    (try rw [a0, a1]) <;> (try rw [a2, a3]) <;> field_simp <;> nlinarith [h]

/-- Level three: the average `14√2` and the difference `2√2`. -/
theorem x8_level3 : avg (avg (avg x8)) 0 = 14 * √2 ∧ diff (avg (avg x8)) 0 = 2 * √2 := by
  obtain ⟨⟨a0, a1⟩, -⟩ := x8_level2
  constructor
  · rw [← div_sqrt_two]
    show (avg (avg x8) (2 * 0) + avg (avg x8) (2 * 0 + 1)) / √2 = _
    rw [a0, a1]; norm_num
  · rw [← div_sqrt_two]
    show (avg (avg x8) (2 * 0) - avg (avg x8) (2 * 0 + 1)) / √2 = _
    rw [a0, a1]; norm_num

/-- The energy of the signal: `446`. -/
theorem x8_energy : ∑ i ∈ range 8, x8 i ^ 2 = 446 := by
  simp only [sum_range_succ, sum_range_zero, x8]; norm_num

/-- The energy of the eight coefficients, level by level: `392 + 8 + 40 + 6 = 446`. -/
theorem x8_energy_coefficients :
    (14 * √2) ^ 2 = 392 ∧ (2 * √2) ^ 2 = 8 ∧ ((-6 : ℝ)) ^ 2 + 2 ^ 2 = 40 ∧
    (-√2) ^ 2 + (-√2) ^ 2 + (√2) ^ 2 + (0 : ℝ) ^ 2 = 6 ∧ (392 : ℝ) + 8 + 40 + 6 = 446 := by
  have h := sqrt_two_sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [h]

/-! ## The two filters as Z-transforms -/

/-- The low-pass filter `H(z) = (1 + z⁻¹)/√2` and the high-pass filter `G(z) = (1 - z⁻¹)/√2`
share the power: `H(z)H(z⁻¹) + G(z)G(z⁻¹) = 2`. -/
theorem haar_power_complementary (z : ℝ) (hz : z ≠ 0) :
    (1 + z⁻¹) / √2 * ((1 + z) / √2) + (1 - z⁻¹) / √2 * ((1 - z) / √2) = 2 := by
  have h := sqrt_two_sq
  field_simp
  simp only [h]
  ring

/-- Perfect reconstruction in the language of polynomials: the even part and the odd part of a
signal are recovered from the two filtered copies, `H(z)·H(z⁻¹) + G(z)·G(z⁻¹) = 2` and
`H(z)·H(-z⁻¹) + G(z)·G(-z⁻¹) = 0` (no aliasing). -/
theorem haar_perfect_reconstruction (z : ℝ) (hz : z ≠ 0) :
    (1 + z⁻¹) / √2 * ((1 - z) / √2) + (1 - z⁻¹) / √2 * ((1 + z) / √2) = 0 := by
  have h := sqrt_two_sq
  field_simp
  ring

/-! ## Daubechies' four coefficients -/

noncomputable def h0 : ℝ := (1 + √3) / (4 * √2)
noncomputable def h1 : ℝ := (3 + √3) / (4 * √2)
noncomputable def h2 : ℝ := (3 - √3) / (4 * √2)
noncomputable def h3 : ℝ := (1 - √3) / (4 * √2)

theorem sqrt_three_sq : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

/-- The sum is `√2`: constants pass the low-pass filter. -/
theorem daubechies_sum : h0 + h1 + h2 + h3 = √2 := by
  unfold h0 h1 h2 h3
  have h := sqrt_two_sq
  field_simp
  simp only [h]
  ring

/-- The energy is one. -/
theorem daubechies_energy : h0 ^ 2 + h1 ^ 2 + h2 ^ 2 + h3 ^ 2 = 1 := by
  unfold h0 h1 h2 h3
  have h := sqrt_two_sq
  have h' := sqrt_three_sq
  field_simp
  nlinarith [h, h']

/-- The filter is orthogonal to its shift by two. -/
theorem daubechies_shift_orthogonal : h0 * h2 + h1 * h3 = 0 := by
  unfold h0 h1 h2 h3
  have h' := sqrt_three_sq
  field_simp
  nlinarith [h']

/-- The moment of order zero of the wavelet filter `(h₃, -h₂, h₁, -h₀)` vanishes. -/
theorem daubechies_moment_zero : h3 - h2 + h1 - h0 = 0 := by
  unfold h0 h1 h2 h3
  field_simp
  ring

/-- The moment of order one of the wavelet filter vanishes: `0·h₃ - 1·h₂ + 2·h₁ - 3·h₀ = 0`. -/
theorem daubechies_moment_one : 0 * h3 - 1 * h2 + 2 * h1 - 3 * h0 = 0 := by
  unfold h0 h1 h2 h3
  field_simp
  ring

/-- The wavelet filter is orthogonal to the scaling filter and to its shift by two. -/
theorem daubechies_cross_orthogonal :
    h0 * h3 - h1 * h2 + h2 * h1 - h3 * h0 = 0 ∧ h2 * h3 - h3 * h2 = 0 ∧ h0 * h1 - h1 * h0 = 0 := by
  refine ⟨by ring, by ring, by ring⟩

/-- The autocorrelations of the filter: `1`, `9/16`, `0`, `-1/16`, so that
`|H(ω)|² = 1 + (9/8) cos ω - (1/8) cos 3ω`. -/
theorem daubechies_autocorr :
    h0 * h1 + h1 * h2 + h2 * h3 = 9 / 16 ∧ h0 * h2 + h1 * h3 = 0 ∧ h0 * h3 = -(1 / 16) := by
  refine ⟨?_, daubechies_shift_orthogonal, ?_⟩ <;> simp only [h0, h1, h2, h3] <;>
    (have h := sqrt_two_sq; have h' := sqrt_three_sq; field_simp; nlinarith [h, h'])

/-- The polynomial `P(y) = (1 - y)²(1 + 2y)` in `y = sin²(ω/2)` satisfies `P(y) + P(1 - y) = 1`:
the identity behind Daubechies' construction for two vanishing moments. -/
theorem daubechies_bezout (y : ℝ) :
    (1 - y) ^ 2 * (1 + 2 * y) + (1 - (1 - y)) ^ 2 * (1 + 2 * (1 - y)) = 1 := by
  ring

/-- The trigonometric side: `1 + (9/8) cos ω - (1/8) cos 3ω = 2 (1 - y)² (1 + 2y)` with
`y = (1 - cos ω)/2`. -/
theorem daubechies_power (ω : ℝ) :
    1 + 9 / 8 * Real.cos ω - 1 / 8 * Real.cos (3 * ω)
      = 2 * (1 - (1 - Real.cos ω) / 2) ^ 2 * (1 + 2 * ((1 - Real.cos ω) / 2)) := by
  rw [Real.cos_three_mul]; ring

/-- **The conditions determine the coefficients.** Write `cₖ = √2 hₖ`. The sum `2`, the two
vanishing moments and the energy `2` leave exactly Daubechies' four numbers or their mirror
image. -/
theorem daubechies_unique (c0 c1 c2 c3 : ℝ) (hsum : c0 + c1 + c2 + c3 = 2)
    (hm0 : c0 - c1 + c2 - c3 = 0) (hm1 : -c1 + 2 * c2 - 3 * c3 = 0)
    (hen : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 2) :
    (c0 = (1 + √3) / 4 ∧ c1 = (3 + √3) / 4 ∧
      c2 = (3 - √3) / 4 ∧ c3 = (1 - √3) / 4) ∨
    (c0 = (1 - √3) / 4 ∧ c1 = (3 - √3) / 4 ∧
      c2 = (3 + √3) / 4 ∧ c3 = (1 + √3) / 4) := by
  have e0 : c0 = 1 / 2 - c3 := by linarith
  have e1 : c1 = 1 - c3 := by linarith
  have e2 : c2 = c3 + 1 / 2 := by linarith
  have q : (c3 - (1 - √3) / 4) * (c3 - (1 + √3) / 4) = 0 := by
    have h' := sqrt_three_sq
    rw [e0, e1, e2] at hen
    nlinarith [h', hen]
  rcases mul_eq_zero.mp q with h | h
  · left
    have e3 : c3 = (1 - √3) / 4 := by linarith
    refine ⟨?_, ?_, ?_, e3⟩ <;> linarith
  · right
    have e3 : c3 = (1 + √3) / 4 := by linarith
    refine ⟨?_, ?_, ?_, e3⟩ <;> linarith

/-- The orthogonality to the shift by two is then automatic. -/
theorem daubechies_shift_of_conditions (c0 c1 c2 c3 : ℝ)
    (hsum : c0 + c1 + c2 + c3 = 2) (hm0 : c0 - c1 + c2 - c3 = 0)
    (hm1 : -c1 + 2 * c2 - 3 * c3 = 0) (hen : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 = 2) :
    c0 * c2 + c1 * c3 = 0 := by
  have h' := sqrt_three_sq
  rcases daubechies_unique c0 c1 c2 c3 hsum hm0 hm1 hen with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
    (rw [a, b, c, d]; nlinarith [h'])

/-! ## The Haar functions on the line -/

/-- The Haar scaling function: the indicator of `[0, 1)`. -/
noncomputable def phi (x : ℝ) : ℝ := if x < 0 then 0 else if x < 1 then 1 else 0

/-- The Haar mother wavelet: `1` on `[0, 1/2)`, `-1` on `[1/2, 1)`, zero elsewhere. -/
noncomputable def psi (x : ℝ) : ℝ :=
  if x < 0 then 0 else if x < 1 / 2 then 1 else if x < 1 then -1 else 0

/-- The Haar function of scale `2⁻ʲ` at the place `k 2⁻ʲ`: `√(2ʲ) ψ(2ʲ x - k)`. -/
noncomputable def haar (j k : ℤ) (x : ℝ) : ℝ := √((2 : ℝ) ^ j) * psi ((2 : ℝ) ^ j * x - k)

/-- **The scaling equation** of the Haar function: `φ(x) = φ(2x) + φ(2x - 1)`. -/
theorem phi_scaling (x : ℝ) : phi x = phi (2 * x) + phi (2 * x - 1) := by
  unfold phi
  split_ifs <;> first | (exfalso; linarith) | norm_num

/-- The wavelet from the scaling function: `ψ(x) = φ(2x) - φ(2x - 1)`. -/
theorem psi_scaling (x : ℝ) : psi x = phi (2 * x) - phi (2 * x - 1) := by
  unfold phi psi
  split_ifs <;> first | (exfalso; linarith) | norm_num

theorem psi_sq (x : ℝ) : psi x * psi x = phi x := by
  unfold phi psi
  split_ifs <;> first | (exfalso; linarith) | norm_num

theorem phi_mul_psi (x : ℝ) : phi x * psi x = psi x := by
  unfold phi psi
  split_ifs <;> first | (exfalso; linarith) | norm_num

/-- Outside `[0, 1)` the wavelet vanishes. -/
theorem psi_eq_zero {x : ℝ} (h : x < 0 ∨ 1 ≤ x) : psi x = 0 := by
  unfold psi
  rcases h with h | h <;> split_ifs <;> first | (exfalso; linarith) | rfl

/-- The value of `ψ` depends only on the position against `0`, `1/2` and `1`. -/
theorem psi_congr {x y : ℝ} (h0 : x < 0 ↔ y < 0) (h1 : x < 1 / 2 ↔ y < 1 / 2) (h2 : x < 1 ↔ y < 1) :
    psi x = psi y := by
  unfold psi
  simp only [h0, h1, h2]

theorem phi_eq_indicator : phi = (Ico (0 : ℝ) 1).indicator 1 := by
  funext x
  unfold phi
  by_cases h0 : x < 0
  · have : x ∉ Ico (0 : ℝ) 1 := fun h => absurd h.1 (not_le.mpr h0)
    simp [h0, this]
  · by_cases h1 : x < 1
    · have : x ∈ Ico (0 : ℝ) 1 := ⟨not_lt.mp h0, h1⟩
      simp [h0, h1, this]
    · have : x ∉ Ico (0 : ℝ) 1 := fun h => h1 h.2
      simp [h0, h1, this]

theorem integrable_phi : Integrable phi := by
  rw [phi_eq_indicator]
  show Integrable ((Ico (0 : ℝ) 1).indicator fun _ => (1 : ℝ))
  exact (integrableOn_const (C := (1 : ℝ)) (s := Ico (0 : ℝ) 1) (by simp)
    (by simp)).integrable_indicator measurableSet_Ico

/-- The scaling function has integral one. -/
theorem integral_phi : ∫ x, phi x = 1 := by
  rw [phi_eq_indicator, integral_indicator_one measurableSet_Ico]
  simp

/-- The integral of a function along `x ↦ ax - b`. -/
theorem integral_comp_affine (g : ℝ → ℝ) (a b : ℝ) :
    ∫ x, g (a * x - b) = |a⁻¹| * ∫ y, g y := by
  have h := Measure.integral_comp_mul_left (fun y => g (y - b)) a
  rw [h, integral_sub_right_eq_self g b, smul_eq_mul]

theorem integrable_comp_affine {g : ℝ → ℝ} (hg : Integrable g) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    Integrable fun x => g (a * x - b) :=
  (hg.comp_sub_right b).comp_mul_left' ha

theorem integrable_psi : Integrable psi := by
  have e : psi = fun x => phi (2 * x - 0) - phi (2 * x - 1) := by
    funext x; rw [psi_scaling, sub_zero]
  rw [e]
  exact (integrable_comp_affine integrable_phi (by norm_num) 0).sub
    (integrable_comp_affine integrable_phi (by norm_num) 1)

/-- **The wavelet has integral zero.** -/
theorem integral_psi : ∫ x, psi x = 0 := by
  have e : psi = fun x => phi (2 * x - 0) - phi (2 * x - 1) := by
    funext x; rw [psi_scaling, sub_zero]
  rw [e, integral_sub (integrable_comp_affine integrable_phi (by norm_num) 0)
    (integrable_comp_affine integrable_phi (by norm_num) 1),
    integral_comp_affine, integral_comp_affine]
  ring

/-- The wavelet has norm one. -/
theorem integral_psi_sq : ∫ x, psi x * psi x = 1 := by
  simp_rw [psi_sq]; exact integral_phi

/-- The wavelet is orthogonal to the scaling function. -/
theorem integral_phi_mul_psi : ∫ x, phi x * psi x = 0 := by
  simp_rw [phi_mul_psi]; exact integral_psi

/-- A dyadic cell `[m/P, (m+1)/P)` lies on one side of every point `t` with `tP` an integer. -/
theorem dyadic_cell (P : ℝ) (hP : 0 < P) (m T : ℤ) (y t : ℝ) (ht : t * P = T)
    (h1 : (m : ℝ) ≤ P * y) (h2 : P * y < m + 1) : y < t ↔ (m : ℝ) / P < t := by
  rw [div_lt_iff₀ hP, ht]
  constructor
  · intro h
    have h3 : P * y < t * P := by nlinarith
    rw [ht] at h3; linarith
  · intro h
    have h' : m + 1 ≤ T := by exact_mod_cast h
    have h'' : (m : ℝ) + 1 ≤ T := by exact_mod_cast h'
    have h3 : P * y < P * t := by rw [mul_comm P t, ht]; linarith
    exact lt_of_mul_lt_mul_left h3 hP.le

/-- On the support of a finer wavelet a coarser one is constant. -/
theorem psi_mul_psi_dilate (n : ℕ) (m : ℤ) (y : ℝ) :
    psi y * psi (2 ^ (n + 1) * y - m) = psi (m / 2 ^ (n + 1)) * psi (2 ^ (n + 1) * y - m) := by
  by_cases hs : 2 ^ (n + 1) * y - (m : ℝ) < 0 ∨ 1 ≤ 2 ^ (n + 1) * y - (m : ℝ)
  · rw [psi_eq_zero hs]; simp
  · rw [not_or, not_lt, not_le] at hs
    have hP : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    have c := fun (T : ℤ) (t : ℝ) (ht : t * 2 ^ (n + 1) = T) =>
      dyadic_cell (2 ^ (n + 1)) hP m T y t ht (by linarith [hs.1]) (by linarith [hs.2])
    rw [psi_congr (c 0 0 (by simp)) (c (2 ^ n) (1 / 2) (by push_cast; ring))
      (c (2 ^ (n + 1)) 1 (by push_cast; ring))]

/-- A wavelet against a finer one: the integral vanishes. -/
theorem integral_psi_mul_dilate (n : ℕ) (m : ℤ) :
    ∫ y, psi y * psi (2 ^ (n + 1) * y - m) = 0 := by
  simp_rw [psi_mul_psi_dilate, integral_const_mul]
  rw [integral_comp_affine, integral_psi]; simp

/-- Two wavelets of the same scale at different places have disjoint supports. -/
theorem psi_mul_psi_shift (m : ℤ) (hm : m ≠ 0) (y : ℝ) : psi y * psi (y - m) = 0 := by
  have h : (m : ℝ) ≤ -1 ∨ 1 ≤ (m : ℝ) := by
    rcases lt_or_gt_of_ne hm with h | h
    · left; have : m ≤ -1 := by omega
      exact_mod_cast this
    · right; have : 1 ≤ m := by omega
      exact_mod_cast this
  unfold psi
  rcases h with h | h <;> split_ifs <;> first | (exfalso; linarith) | simp

theorem two_zpow_pos (j : ℤ) : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j

/-- Every Haar function has norm one. -/
theorem haar_norm (j k : ℤ) : ∫ x, haar j k x * haar j k x = 1 := by
  have hp := two_zpow_pos j
  have e : (fun x => haar j k x * haar j k x)
      = fun x => (2 : ℝ) ^ j * (fun y => psi y * psi y) ((2 : ℝ) ^ j * x - k) := by
    funext x
    unfold haar
    have := Real.mul_self_sqrt hp.le
    simp only
    linear_combination (psi ((2 : ℝ) ^ j * x - k) * psi ((2 : ℝ) ^ j * x - k)) * this
  rw [e, integral_const_mul, integral_comp_affine (fun y => psi y * psi y), integral_psi_sq,
    abs_of_pos (inv_pos.mpr hp)]
  field_simp

/-- Same scale, different places: orthogonal. -/
theorem haar_orth_place (j k k' : ℤ) (h : k ≠ k') : ∫ x, haar j k x * haar j k' x = 0 := by
  have e : (fun x => haar j k x * haar j k' x) = fun _ => 0 := by
    funext x
    unfold haar
    have h0 := psi_mul_psi_shift (k' - k) (sub_ne_zero.mpr (Ne.symm h)) ((2 : ℝ) ^ j * x - k)
    have h1 : (2 : ℝ) ^ j * x - k - ((k' - k : ℤ) : ℝ) = (2 : ℝ) ^ j * x - k' := by
      push_cast; ring
    rw [h1] at h0
    linear_combination (√((2 : ℝ) ^ j) * √((2 : ℝ) ^ j)) * h0
  rw [e]; simp

/-- Different scales: orthogonal. -/
theorem haar_orth_scale (j j' k k' : ℤ) (h : j < j') : ∫ x, haar j k x * haar j' k' x = 0 := by
  obtain ⟨n, hn'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j' - (j + 1) by omega)
  have hn : j' = j + 1 + (n : ℤ) := by omega
  have hpow : (2 : ℝ) ^ j' = 2 ^ (n + 1) * (2 : ℝ) ^ j := by
    rw [hn, show j + 1 + (n : ℤ) = ((n + 1 : ℕ) : ℤ) + j by push_cast; ring,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  have e : (fun x => haar j k x * haar j' k' x)
      = fun x => (√((2 : ℝ) ^ j) * √((2 : ℝ) ^ j')) *
          (fun y => psi y * psi (2 ^ (n + 1) * y - ((k' - 2 ^ (n + 1) * k : ℤ) : ℝ)))
            ((2 : ℝ) ^ j * x - k) := by
    funext x
    unfold haar
    have h1 : (2 : ℝ) ^ (n + 1) * ((2 : ℝ) ^ j * x - k) - ((k' - 2 ^ (n + 1) * k : ℤ) : ℝ)
        = (2 : ℝ) ^ j' * x - k' := by
      rw [hpow]; push_cast; ring
    simp only [h1]
    ring
  rw [e, integral_const_mul,
    integral_comp_affine (fun y => psi y * psi (2 ^ (n + 1) * y - ((k' - 2 ^ (n + 1) * k : ℤ) : ℝ))),
    integral_psi_mul_dilate]
  simp

/-- **The Haar functions are orthonormal**: for all integers `j`, `k`, `j'`, `k'`,
`∫ ψ_{j,k} ψ_{j',k'} = 1` if `(j, k) = (j', k')` and `0` otherwise. -/
theorem haar_orthonormal (j k j' k' : ℤ) :
    ∫ x, haar j k x * haar j' k' x = if j = j' ∧ k = k' then 1 else 0 := by
  rcases lt_trichotomy j j' with h | h | h
  · have hne : ¬(j = j' ∧ k = k') := fun hh => absurd hh.1 (ne_of_lt h)
    simp only [haar_orth_scale j j' k k' h, hne, ↓reduceIte]
  · subst h
    by_cases hk : k = k'
    · subst hk; simp [haar_norm]
    · rw [haar_orth_place j k k' hk]; simp [hk]
  · simp_rw [mul_comm (haar j k _)]
    have hne : ¬(j = j' ∧ k = k') := fun hh => absurd hh.1 (ne_of_gt h)
    simp only [haar_orth_scale j' j k' k h, hne, ↓reduceIte]

/-- The Haar coefficient of the function `x` on a cell of length `h`: the first half minus the
second half is `-h²/4`; with the factor `2^{j/2}`, `h = 2⁻ʲ`, the coefficient is `-2^{-3j/2}/4`. -/
theorem haar_coeff_linear (a h : ℝ) :
    (∫ x in a..(a + h / 2), x) - (∫ x in (a + h / 2)..(a + h), x) = -(h ^ 2 / 4) := by
  simp only [integral_id]; ring

/-- The Haar coefficient of a jump of height `c` at the middle of a cell of length `h`:
`-ch/2`; with the factor `2^{j/2}` the coefficient is `-c 2^{-j/2}/2`. -/
theorem haar_coeff_jump (a h c : ℝ) :
    (∫ _ in a..(a + h / 2), (0 : ℝ)) - (∫ _ in (a + h / 2)..(a + h), c) = -(c * h / 2) := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

/-- **Smoothness makes the coefficients small.** If `|f(x) - f(y)| ≤ C |x - y|^α` (a Hölder
condition), the Haar coefficient on a cell of length `h` is at most `C (h/2)^α · h/2`; with the
factor `2^{j/2}` and `h = 2⁻ʲ` this is `C 2^{-α-1} · 2^{-j(α + 1/2)}`. -/
theorem haar_coeff_holder (f : ℝ → ℝ) (hf : Continuous f) (C α a h : ℝ) (hh : 0 ≤ h)
    (hC : ∀ x y, |f x - f y| ≤ C * |x - y| ^ α) :
    |(∫ x in a..(a + h / 2), f x) - (∫ x in (a + h / 2)..(a + h), f x)|
      ≤ C * (h / 2) ^ α * (h / 2) := by
  have e : (∫ x in (a + h / 2)..(a + h), f x) = ∫ x in a..(a + h / 2), f (x + h / 2) := by
    rw [intervalIntegral.integral_comp_add_right]
    congr 1; ring
  have hc : Continuous fun x => f (x + h / 2) := by fun_prop
  rw [e, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hb : ∀ x ∈ Set.uIoc a (a + h / 2), ‖f x - f (x + h / 2)‖ ≤ C * (h / 2) ^ α := by
    intro x _
    have := hC x (x + h / 2)
    rwa [show x - (x + h / 2) = -(h / 2) by ring, abs_neg,
      abs_of_nonneg (show (0 : ℝ) ≤ h / 2 by linarith)] at this
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rwa [Real.norm_eq_abs, show a + h / 2 - a = h / 2 by ring,
    abs_of_nonneg (show (0 : ℝ) ≤ h / 2 by linarith)] at this

/-! ## The Mexican hat -/

/-- The Gaussian `e^{-x²/2}`. -/
noncomputable def gauss (x : ℝ) : ℝ := Real.exp (-(x ^ 2 / 2))

/-- The Mexican hat `(1 - x²) e^{-x²/2}`. -/
noncomputable def mexicanHat (x : ℝ) : ℝ := (1 - x ^ 2) * Real.exp (-(x ^ 2 / 2))

theorem hasDerivAt_gauss (x : ℝ) : HasDerivAt gauss (-x * gauss x) x := by
  unfold gauss
  have h : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert this using 1; ring
  have := h.exp
  convert this using 1; ring

/-- The Mexican hat is the derivative of `x e^{-x²/2}`. -/
theorem hasDerivAt_mul_gauss (x : ℝ) : HasDerivAt (fun x => x * gauss x) (mexicanHat x) x := by
  have h : HasDerivAt (fun y => y * gauss y) (1 * gauss x + x * (-x * gauss x)) x :=
    (hasDerivAt_id' x).mul (hasDerivAt_gauss x)
  convert h using 1
  unfold mexicanHat gauss; ring

/-- **The Mexican hat is minus the second derivative of the Gaussian.** -/
theorem mexicanHat_eq_neg_deriv2 (x : ℝ) : deriv (deriv gauss) x = -mexicanHat x := by
  have e : deriv gauss = fun x => -(x * gauss x) := by
    funext y; rw [(hasDerivAt_gauss y).deriv]; ring
  rw [e]
  exact (hasDerivAt_mul_gauss x).neg.deriv

theorem integrable_mul_gauss : Integrable fun x : ℝ => x * gauss x := by
  have := integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  convert this using 2
  unfold gauss; congr 2; ring

theorem integrable_mexicanHat : Integrable mexicanHat := by
  have h0 := integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
  have h2 := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  have := h0.sub h2
  convert this using 1
  funext x
  unfold mexicanHat
  simp only [Pi.sub_apply, Real.rpow_two]
  rw [show -(x ^ 2 / 2) = -(1 / 2) * x ^ 2 by ring]; ring

/-- **The Mexican hat has integral zero** (the first condition on a wavelet). -/
theorem integral_mexicanHat : ∫ x, mexicanHat x = 0 :=
  integral_eq_zero_of_hasDerivAt_of_integrable hasDerivAt_mul_gauss integrable_mexicanHat
    integrable_mul_gauss

/-- The values of Daubechies' scaling function at the integers: `φ(1) = (1 + √3)/2` and
`φ(2) = (1 - √3)/2` solve the scaling equation `φ(n) = Σ cₖ φ(2n - k)` there, and add up to one. -/
theorem daubechies_integer_values :
    (3 + √3) / 4 * ((1 + √3) / 2) + (1 + √3) / 4 * ((1 - √3) / 2) = (1 + √3) / 2 ∧
    (1 - √3) / 4 * ((1 + √3) / 2) + (3 - √3) / 4 * ((1 - √3) / 2) = (1 - √3) / 2 ∧
    (1 + √3) / 2 + (1 - √3) / 2 = 1 := by
  have h' := sqrt_three_sq
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [h']

/-- One step of the scaling equation gives the values at the half-integers:
`φ(1/2) = (2 + √3)/4`, `φ(3/2) = 0`, `φ(5/2) = (2 - √3)/4`. -/
theorem daubechies_half_values :
    (1 + √3) / 4 * ((1 + √3) / 2) = (2 + √3) / 4 ∧
    (3 + √3) / 4 * ((1 - √3) / 2) + (3 - √3) / 4 * ((1 + √3) / 2) = 0 ∧
    (1 - √3) / 4 * ((1 - √3) / 2) = (2 - √3) / 4 := by
  have h' := sqrt_three_sq
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [h']

/-- A straight line gives no differences: the wavelet filter kills `p + q·m`. -/
theorem daubechies_kills_lines (p q : ℝ) :
    h3 * p - h2 * (p + q) + h1 * (p + 2 * q) - h0 * (p + 3 * q) = 0 := by
  have e0 := daubechies_moment_zero
  have e1 := daubechies_moment_one
  linear_combination p * e0 + q * e1

/-! ## The group `x ↦ ax + b` -/

/-- Composition of two affine maps: `(a, b)·(a', b') = (aa', ab' + b)`. -/
theorem affine_comp (a b a' b' x : ℝ) : a * (a' * x + b') + b = (a * a') * x + (a * b' + b) := by
  ring

/-- Left translation by `(s, t)`, `(a, b) ↦ (sa, sb + t)`, has Jacobian `s²`, and `a²` grows by
the same factor: the measure `da db / a²` is invariant. -/
theorem affine_measure_invariant (s a : ℝ) (hs : s ≠ 0) (ha : a ≠ 0) :
    s ^ 2 / (s * a) ^ 2 = 1 / a ^ 2 := by
  field_simp

/-- The same translation keeps the hyperbolic metric `(da² + db²)/a²` of the half-plane. -/
theorem affine_metric_invariant (s a da db : ℝ) (hs : s ≠ 0) (ha : a ≠ 0) :
    ((s * da) ^ 2 + (s * db) ^ 2) / (s * a) ^ 2 = (da ^ 2 + db ^ 2) / a ^ 2 := by
  field_simp

/-- A dyadic cell of the half-plane, `h/2 ≤ a ≤ h` over a step `h` in `b`, has the invariant
area `∫∫ da db / a² = 1`, whatever the scale `h`. -/
theorem dyadic_cell_area (h : ℝ) (hh : 0 < h) : h * ∫ a in (h / 2)..h, a ^ (-2 : ℤ) = 1 := by
  have h0 : (0 : ℝ) ∉ Set.uIcc (h / 2) h := by
    rw [Set.uIcc_of_le (by linarith)]
    intro hmem
    linarith [hmem.1]
  rw [integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
  have e : (-2 : ℤ) + 1 = -1 := by norm_num
  rw [e, zpow_neg_one, zpow_neg_one]
  push_cast
  field_simp
  ring

end Wavelets
