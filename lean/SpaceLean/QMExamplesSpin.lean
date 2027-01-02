/-
  Quantum mechanics by examples: spin, angular momentum and scattering.

  The file of the lesson `qm_examples_spin_scattering`: ten solved
  examples after chapters 5, 7, 10 and 11 of Zettili's book. Each theorem
  is named in the text right after the statement it checks.

  1. A tilted analyser: `tilted_eigenvector`, `tilted_probability`,
     `sixty_degrees`, `sg_deflection`.
  2. Spin one: `H_cube`, `rotation_generator`, `spin_one_sum`,
     `spin_one_first`, `spin_one_right_angle`.
  3. The cones of the vector model: `never_on_axis`, `cone_values`,
     `cones_complementary`.
  4. Two spins and the 21 cm line: `swap_square`, `swap_trace`,
     `casimir_values`, `triplet_angle`, `line_21cm`.
  5. Landé's factor: `projection_cosine`, `lande`, `lande_values`,
     `d1_lines`, `d2_lines`.
  6. The dipole rule: `dipole_allowed`, `dipole_parity`,
     `dipole_cube`, `dipole_two_zero`.
  7. The sudden approximation: `overlap_sq`, `tritium_1s`, `tritium_2s`.
  8. Born and Rutherford: `chord`, `born_antiderivative`, `rutherford`,
     `rutherford_example`.
  9. Partial waves: `unitarity_circle`, `optical_theorem`,
     `hard_sphere_bound`, `hard_sphere_example`.
  10. Identical particles: `identical_ninety`, `unpolarized_half`,
      `right_angle_lab`, `carbon_example`.
-/
import Mathlib

open Real MeasureTheory intervalIntegral Finset

namespace QMExamplesSpin

/-! ## 1. A tilted analyser -/

/-- The spinor `(cos θ/2, sin θ/2)` is the eigenvector with the value `+1` of the spin
along the direction at the angle `θ` from the axis: the matrix
`[[cos θ, sin θ], [sin θ, −cos θ]]` fixes it. -/
theorem tilted_eigenvector (θ : ℝ) :
    cos θ * cos (θ / 2) + sin θ * sin (θ / 2) = cos (θ / 2) ∧
    sin θ * cos (θ / 2) - cos θ * sin (θ / 2) = sin (θ / 2) := by
  constructor
  · have := cos_sub θ (θ / 2)
    rw [show θ - θ / 2 = θ / 2 by ring] at this
    linarith
  · have := sin_sub θ (θ / 2)
    rw [show θ - θ / 2 = θ / 2 by ring] at this
    linarith

/-- **Half the angle.** The probability to pass is `cos² (θ/2) = (1 + cos θ)/2`, and the
two probabilities add up to one. -/
theorem tilted_probability (θ : ℝ) :
    cos (θ / 2) ^ 2 = (1 + cos θ) / 2 ∧ cos (θ / 2) ^ 2 + sin (θ / 2) ^ 2 = 1 := by
  refine ⟨?_, cos_sq_add_sin_sq _⟩
  have := cos_sq (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at this
  linarith

/-- At `60°`: three quarters and one quarter. -/
theorem sixty_degrees : cos (π / 3 / 2) ^ 2 = 3 / 4 ∧ sin (π / 3 / 2) ^ 2 = 1 / 4 := by
  have h := (tilted_probability (π / 3)).1
  have h2 := (tilted_probability (π / 3)).2
  rw [cos_pi_div_three] at h
  constructor
  · rw [h]; norm_num
  · have : sin (π / 3 / 2) ^ 2 = 1 - cos (π / 3 / 2) ^ 2 := by linarith
    rw [this, h]; norm_num

/-- The deflection of a silver atom: `½ (μ_B B′/m) (L/v)²` with the numbers of the
example is between `0.105` and `0.106` mm. -/
theorem sg_deflection :
    (1.05e-4 : ℝ) < 1 / 2 * (9.2740100783e-24 * 1000 / 1.7912e-25) * (0.035 / 548.3) ^ 2 ∧
    1 / 2 * (9.2740100783e-24 * 1000 / 1.7912e-25) * (0.035 / 548.3) ^ 2 < (1.06e-4 : ℝ) := by
  constructor <;> norm_num

/-! ## 2. Spin one -/

/-- `√2` times the real generator of the rotation of a spin one about the axis `y`. -/
def H : Matrix (Fin 3) (Fin 3) ℤ := !![0, -1, 0; 1, 0, -1; 0, 1, 0]

/-- `H³ = −2H`: for the generator `G = H/√2` this is `G³ = −G`. -/
theorem H_cube : H ^ 3 = -2 • H := by
  decide

/-- **The rotation from the generator.** If `G³ = −G`, the matrix
`1 + sin β · G + (1 − cos β) · G²` has the derivative `G` times itself: it is the
exponential of `β G`. Here the statement of the derivative, as algebra. -/
theorem rotation_generator {A : Type*} [Ring A] [Algebra ℝ A] (G : A) (h : G ^ 3 = -G)
    (s c : ℝ) :
    G * (1 + s • G + (1 - c) • G ^ 2) = c • G + s • G ^ 2 := by
  have h3 : G * G ^ 2 = -G := by rw [← pow_succ']; exact h
  rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, h3, ← pow_two]
  module

/-- **The three probabilities of a spin one** add up to one. -/
theorem spin_one_sum (β : ℝ) :
    cos (β / 2) ^ 4 + sin β ^ 2 / 2 + sin (β / 2) ^ 4 = 1 := by
  have h1 := cos_sq_add_sin_sq (β / 2)
  have h2 : sin β = 2 * sin (β / 2) * cos (β / 2) := by
    have := sin_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at this
    exact this
  rw [h2]
  have : cos (β / 2) ^ 4 + (2 * sin (β / 2) * cos (β / 2)) ^ 2 / 2 + sin (β / 2) ^ 4
      = (cos (β / 2) ^ 2 + sin (β / 2) ^ 2) ^ 2 := by ring
  rw [this, h1]; norm_num

/-- The first of them is the square of the entry `(1 + cos β)/2` of the matrix. -/
theorem spin_one_first (β : ℝ) : ((1 + cos β) / 2) ^ 2 = cos (β / 2) ^ 4 := by
  rw [← (tilted_probability β).1]; ring

/-- At a right angle: a quarter, a half, a quarter. -/
theorem spin_one_right_angle :
    ((1 + cos (π / 2)) / 2) ^ 2 = 1 / 4 ∧ sin (π / 2) ^ 2 / 2 = 1 / 2 ∧
    ((1 - cos (π / 2)) / 2) ^ 2 = 1 / 4 := by
  rw [cos_pi_div_two, sin_pi_div_two]; norm_num

/-! ## 3. The cones of the vector model -/

/-- **The axis is never reached**: `m² < j(j+1)` for `|m| ≤ j`, `j > 0`. -/
theorem never_on_axis {j m : ℝ} (hj : 0 < j) (hm : |m| ≤ j) : m ^ 2 < j * (j + 1) := by
  have h := abs_le.mp hm
  nlinarith

/-- `cos² θ = m²/(j(j+1))`: one third for a spin one half, two thirds for `j = m = 2`. -/
theorem cone_values :
    ((1:ℝ) / 2) ^ 2 / (1 / 2 * (1 / 2 + 1)) = 1 / 3 ∧ (2:ℝ) ^ 2 / (2 * (2 + 1)) = 2 / 3 := by
  constructor <;> norm_num

/-- The two cones are complementary: if `cos² a = 1/3` then `sin² a = 2/3`. -/
theorem cones_complementary {a : ℝ} (h : cos a ^ 2 = 1 / 3) : sin a ^ 2 = 2 / 3 := by
  have := cos_sq_add_sin_sq a
  linarith

/-! ## 4. Two spins and the 21 cm line -/

/-- The matrix of `σ₁·σ₂` in the basis `↑↑, ↑↓, ↓↑, ↓↓`: twice the swap, less one. -/
def M : Matrix (Fin 4) (Fin 4) ℤ := !![1, 0, 0, 0; 0, -1, 2, 0; 0, 2, -1, 0; 0, 0, 0, 1]

/-- `M² = 3 − 2M`: the values of `σ₁·σ₂` are `1` and `−3`. -/
theorem swap_square : M ^ 2 = 3 - 2 • M := by
  decide

/-- The trace is zero: the value `1` three times, the value `−3` once. -/
theorem swap_trace : Matrix.trace M = 0 ∧ (3:ℤ) * 1 + 1 * (-3) = 0 := by
  constructor
  · decide
  · norm_num

/-- `S₁·S₂ = (F(F+1) − 3/2)/2`: a quarter in the triplet, minus three quarters in the
singlet; the gap is one. -/
theorem casimir_values :
    ((1:ℝ) * (1 + 1) - 3 / 2) / 2 = 1 / 4 ∧ ((0:ℝ) * (0 + 1) - 3 / 2) / 2 = -3 / 4 ∧
    (1:ℝ) / 4 - (-3 / 4) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- The angle between the two spins of the triplet is twice the angle of the cone with
`cos² = 2/3`: its cosine is one third. -/
theorem triplet_angle {x : ℝ} (h : cos x ^ 2 = 2 / 3) : cos (2 * x) = 1 / 3 := by
  rw [cos_two_mul, h]; norm_num

/-- The line of hydrogen: `c/ν` is between `21.106` and `21.107` cm, and `hν` between
`5.874` and `5.875` millionths of an electronvolt. -/
theorem line_21cm :
    (0.21106 : ℝ) < 299792458 / 1420405751.768 ∧ (299792458 : ℝ) / 1420405751.768 < 0.21107 ∧
    (5.874e-6 : ℝ) < 4.135667696e-15 * 1420405751.768 ∧
    (4.135667696e-15 : ℝ) * 1420405751.768 < 5.875e-6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## 5. Landé's factor -/

/-- **The projection of `S` on `J`** by the law of cosines in the triangle
`L = J − S`. -/
theorem projection_cosine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J S : E) :
    inner ℝ S J = (‖J‖ ^ 2 + ‖S‖ ^ 2 - ‖J - S‖ ^ 2) / 2 := by
  have := norm_sub_sq_real J S
  rw [real_inner_comm] at this
  linarith

/-- Landé's factor. -/
noncomputable def lande (j l s : ℝ) : ℝ :=
  1 + (j * (j + 1) - l * (l + 1) + s * (s + 1)) / (2 * j * (j + 1))

/-- Its values for the three levels of the D lines: `2`, `2/3`, `4/3`. -/
theorem lande_values :
    lande (1 / 2) 0 (1 / 2) = 2 ∧ lande (1 / 2) 1 (1 / 2) = 2 / 3 ∧
    lande (3 / 2) 1 (1 / 2) = 4 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [lande]

/-- The four lines of D₁, in units of `μ_B B`: `±2/3`, `±4/3`. -/
theorem d1_lines :
    (2:ℝ) / 3 * (1 / 2) - 2 * (1 / 2) = -2 / 3 ∧ (2:ℝ) / 3 * (1 / 2) - 2 * (-1 / 2) = 4 / 3 ∧
    (2:ℝ) / 3 * (-1 / 2) - 2 * (1 / 2) = -4 / 3 ∧ (2:ℝ) / 3 * (-1 / 2) - 2 * (-1 / 2) = 2 / 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The six lines of D₂: `±1/3`, `±1`, `±5/3`. -/
theorem d2_lines :
    (4:ℝ) / 3 * (3 / 2) - 2 * (1 / 2) = 1 ∧ (4:ℝ) / 3 * (1 / 2) - 2 * (1 / 2) = -1 / 3 ∧
    (4:ℝ) / 3 * (1 / 2) - 2 * (-1 / 2) = 5 / 3 ∧ (4:ℝ) / 3 * (-1 / 2) - 2 * (1 / 2) = -5 / 3 ∧
    (4:ℝ) / 3 * (-1 / 2) - 2 * (-1 / 2) = 1 / 3 ∧ (4:ℝ) / 3 * (-3 / 2) - 2 * (-1 / 2) = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## 6. The dipole rule -/

private theorem cos_pow_sin (n : ℕ) :
    ∫ x in (0:ℝ)..π, cos x ^ n * sin x = (1 - (-1) ^ (n + 1)) / (n + 1) := by
  have h : ∀ x ∈ Set.uIcc (0:ℝ) π,
      HasDerivAt (fun t : ℝ => -(cos t ^ (n + 1)) / (n + 1)) (cos x ^ n * sin x) x := by
    intro x _
    have := (((hasDerivAt_cos x).pow (n + 1)).neg).div_const ((n:ℝ) + 1)
    convert this using 1
    have hn : ((n:ℝ) + 1) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have hc : Continuous fun x : ℝ => cos x ^ n * sin x := by fun_prop
  rw [integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  simp
  ring

/-- **Allowed**: the mean of `cos² θ` over the sphere is one third. -/
theorem dipole_allowed : (∫ x in (0:ℝ)..π, cos x ^ 2 * sin x) / 2 = 1 / 3 := by
  rw [cos_pow_sin]; norm_num

/-- **Forbidden by parity**: `cos θ` has the mean zero. -/
theorem dipole_parity : ∫ x in (0:ℝ)..π, cos x ^ 1 * sin x = 0 := by
  rw [cos_pow_sin]; norm_num

/-- The odd power `cos³ θ` too. -/
theorem dipole_cube : ∫ x in (0:ℝ)..π, cos x ^ 3 * sin x = 0 := by
  rw [cos_pow_sin]; norm_num

/-- **Forbidden by the triangle**: from `l = 0` the dipole does not reach `l = 2`. -/
theorem dipole_two_zero :
    (3 * ∫ x in (0:ℝ)..π, cos x ^ 3 * sin x) - ∫ x in (0:ℝ)..π, cos x ^ 1 * sin x = 0 := by
  rw [dipole_cube, dipole_parity]; norm_num

/-! ## 7. The sudden approximation -/

/-- **The overlap of two ground states** of charges `Z` and `Z'`: with
`∫ r² e^{−pr} dr = 2/p³` the amplitude is `4 (ZZ')^{3/2} · 2/(Z+Z')³`, and its square is
`(4ZZ'/(Z+Z')²)³`. -/
theorem overlap_sq {Z Z' : ℝ} (hZ : 0 < Z) (hZ' : 0 < Z') :
    (4 * (Z * Z') ^ 3 * (2 / (Z + Z') ^ 3) ^ 2) * 4 = (4 * Z * Z' / (Z + Z') ^ 2) ^ 3 := by
  have : (Z + Z') ≠ 0 := by positivity
  field_simp
  ring

/-- Tritium: the electron stays in the ground state with the probability `512/729`. -/
theorem tritium_1s :
    (4 * (1:ℝ) * 2 / (1 + 2) ^ 2) ^ 3 = 512 / 729 ∧ (0.702 : ℝ) < 512 / 729 ∧
    (512 : ℝ) / 729 < 0.703 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- and goes to the state `2s` of the new ion with the probability one quarter: the
amplitude is `4 (2/2³ − 6/2⁴) = −1/2`. -/
theorem tritium_2s : (4 * ((2:ℝ) / 2 ^ 3 - 6 / 2 ^ 4)) ^ 2 = 1 / 4 := by
  norm_num

/-! ## 8. Born and Rutherford -/

/-- **The chord of the sphere of momenta.** Two vectors of the length `k` at the angle
`θ` differ by a vector of the length `2k sin(θ/2)`. -/
theorem chord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p p' : E)
    {k θ : ℝ} (hp : ‖p‖ = k) (hp' : ‖p'‖ = k) (hθ : inner ℝ p p' = k ^ 2 * cos θ) :
    ‖p - p'‖ ^ 2 = (2 * k * sin (θ / 2)) ^ 2 := by
  rw [norm_sub_sq_real, hp, hp', hθ]
  have h := (tilted_probability θ).1
  have h2 := cos_sq_add_sin_sq (θ / 2)
  have hs : sin (θ / 2) ^ 2 = (1 - cos θ) / 2 := by linarith
  rw [mul_pow, mul_pow, hs]; ring

/-- **The radial integral of Born's amplitude** for a screened potential: a primitive of
`e^{−ar} sin qr`, whose value at `0` is `−q/(a² + q²)`. -/
theorem born_antiderivative {a q : ℝ} (h : a ^ 2 + q ^ 2 ≠ 0) (r : ℝ) :
    HasDerivAt (fun r : ℝ => -(exp (-a * r) * (a * sin (q * r) + q * cos (q * r))) / (a ^ 2 + q ^ 2))
      (exp (-a * r) * sin (q * r)) r ∧
    -(exp (-a * 0) * (a * sin (q * 0) + q * cos (q * 0))) / (a ^ 2 + q ^ 2) = -q / (a ^ 2 + q ^ 2) := by
  constructor
  · have he : HasDerivAt (fun r : ℝ => exp (-a * r)) (exp (-a * r) * -a) r := by
      simpa using ((hasDerivAt_id r).const_mul (-a)).exp
    have hs : HasDerivAt (fun r : ℝ => sin (q * r)) (cos (q * r) * q) r := by
      simpa using ((hasDerivAt_id r).const_mul q).sin
    have hc : HasDerivAt (fun r : ℝ => cos (q * r)) (-sin (q * r) * q) r := by
      simpa using ((hasDerivAt_id r).const_mul q).cos
    have := ((he.mul ((hs.const_mul a).add (hc.const_mul q))).neg).div_const (a ^ 2 + q ^ 2)
    convert this using 1
    simp only [Pi.add_apply]
    field_simp
    ring
  · simp

/-- **Rutherford's formula** from Born's amplitude without screening: with
`q = 2k sin(θ/2)` and `E = ħ²k²/(2μ)` the square of `(2μ/ħ²) C/q²` is
`(C/(4E))²/sin⁴(θ/2)`. -/
theorem rutherford {μ ħ k C s : ℝ} (hμ : μ ≠ 0) (hħ : ħ ≠ 0) (hk : k ≠ 0) (hs : s ≠ 0) :
    (2 * μ / ħ ^ 2 * C / (2 * k * s) ^ 2) ^ 2 = (C / (4 * (ħ ^ 2 * k ^ 2 / (2 * μ)))) ^ 2 / s ^ 4 := by
  field_simp
  ring

/-- Alpha particles of `5.30` MeV on gold at `60°`: between `18.42` and `18.44` barns per
steradian (one barn is `100` fm²). -/
theorem rutherford_example :
    (1842 : ℝ) < (2 * 79 * 1.43996448 / (4 * 5.30)) ^ 2 / (1 / 2) ^ 4 ∧
    (2 * 79 * 1.43996448 / (4 * 5.30)) ^ 2 / (1 / 2) ^ 4 < (1844 : ℝ) := by
  constructor <;> norm_num

/-! ## 9. Partial waves -/

/-- **The circle of unitarity.** The point `k f_l = e^{iδ} sin δ`, with the coordinates
`(sin δ cos δ, sin² δ)`, lies on the circle of centre `(0, 1/2)` and radius `1/2`; its
distance from the origin is `|sin δ|`, and its height is the square of that distance. -/
theorem unitarity_circle (δ : ℝ) :
    (sin δ * cos δ) ^ 2 + (sin δ ^ 2 - 1 / 2) ^ 2 = (1 / 2) ^ 2 ∧
    (sin δ * cos δ) ^ 2 + (sin δ ^ 2) ^ 2 = sin δ ^ 2 := by
  have h := cos_sq_add_sin_sq δ
  have hc : cos δ ^ 2 = 1 - sin δ ^ 2 := by linarith
  constructor
  · rw [mul_pow, hc]; ring
  · rw [mul_pow, hc]; ring

/-- **The optical theorem** for a finite sum of partial waves:
`Im f(0) = (1/k) ∑ (2l+1) sin² δ_l` is `k σ/(4π)`. -/
theorem optical_theorem {k : ℝ} (hk : k ≠ 0) (δ : ℕ → ℝ) (N : ℕ) :
    1 / k * ∑ l ∈ range N, (2 * l + 1) * sin (δ l) ^ 2
      = k / (4 * π) * (4 * π / k ^ 2 * ∑ l ∈ range N, (2 * l + 1) * sin (δ l) ^ 2) := by
  have hp := pi_ne_zero
  field_simp

/-- **A slow particle sees four times the disc**: `(4π/k²) sin²(ka) ≤ 4πa²`. -/
theorem hard_sphere_bound {k : ℝ} (hk : 0 < k) (a : ℝ) :
    4 * π / k ^ 2 * sin (k * a) ^ 2 ≤ 4 * π * a ^ 2 := by
  have hp := pi_pos
  have h1 : sin (k * a) ^ 2 ≤ (k * a) ^ 2 := by
    have := abs_sin_le_abs (x := k * a)   -- |sin x| ≤ |x|
    calc sin (k * a) ^ 2 = |sin (k * a)| ^ 2 := (sq_abs _).symm
      _ ≤ |k * a| ^ 2 := by gcongr
      _ = (k * a) ^ 2 := sq_abs _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- With `ka = 0.0932`: the factor `(sin ka/ka)²` is above `0.997`, by
`sin x ≥ x − x³/6`. -/
theorem hard_sphere_example :
    (0.997 : ℝ) < (1 - 0.0932 ^ 2 / 6) ^ 2 ∧ (4.5 : ℝ) < 0.997 * (4 * 3.14 * 36) / 100 := by
  constructor <;> norm_num

/-! ## 10. Identical particles -/

/-- **At a right angle** the two amplitudes are equal: the symmetric combination has four
times the square, the antisymmetric one nothing, and two different particles twice. -/
theorem identical_ninety (f : ℂ) :
    ‖f + f‖ ^ 2 = 4 * ‖f‖ ^ 2 ∧ ‖f - f‖ ^ 2 = 0 ∧ ‖f‖ ^ 2 + ‖f‖ ^ 2 = 2 * ‖f‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← two_mul, norm_mul]; norm_num; ring
  · simp
  · ring

/-- Two fermions of spin one half without polarization: a quarter of the pairs are in
the singlet, three quarters in the triplet. -/
theorem unpolarized_half (x : ℝ) : 1 / 4 * (4 * x) + 3 / 4 * 0 = x := by ring

/-- **Thales in the laboratory.** Two equal masses, one at rest: after the collision
their velocities `u + w` and `u − w`, with `‖w‖ = ‖u‖`, are at a right angle. -/
theorem right_angle_lab {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : E) (h : ‖w‖ = ‖u‖) : inner ℝ (u + w) (u - w) = 0 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, h, real_inner_comm w u]
  ring

/-- Carbon on carbon at `3` MeV and `90°`: between `2.98` and `2.99` barns per steradian
for two nuclei of carbon 12. -/
theorem carbon_example :
    (298 : ℝ) < 4 * ((36 * 1.43996448 / (4 * 3)) ^ 2 / (1 / 2) ^ 2) ∧
    4 * ((36 * 1.43996448 / (4 * 3)) ^ 2 / (1 / 2) ^ 2) < (299 : ℝ) := by
  constructor <;> norm_num

end QMExamplesSpin
