import Mathlib

/-!
# Integrals around a circle (lessons `dg_plane_curves` and `residues_contours`)

The integral of `1 / (z - w)` once around a circle that contains `w` is `2πi`. This single fact is
the seed of winding numbers, of the Cauchy integral formula and of residues.
-/

open Complex Metric

/-- `∮ dz / (z - w) = 2πi` for every point `w` inside the circle `C(c, R)`. -/
example (c w : ℂ) (R : ℝ) (hw : w ∈ ball c R) :
    (∮ z in C(c, R), (z - w)⁻¹) = 2 * Real.pi * I :=
  circleIntegral.integral_sub_inv_of_mem_ball hw

/-- The Cauchy integral formula: the values of a holomorphic function inside a disc are determined
by its values on the boundary circle. -/
example (f : ℂ → ℂ) (c w : ℂ) (R : ℝ) (hf : DiffContOnCl ℂ f (ball c R))
    (hw : w ∈ ball c R) :
    (∮ z in C(c, R), (z - w)⁻¹ • f z) = (2 * Real.pi * I) • f w :=
  hf.circleIntegral_sub_inv_smul hw

/-! ## Computed examples of lesson `residues_contours` -/

/-- Partial fractions of `1 / (1 + z²)`: the two coefficients are the residues at `i` and `-i`. -/
theorem partial_fractions_one_add_sq {z : ℂ} (h1 : z - I ≠ 0) (h2 : z + I ≠ 0) :
    1 / (1 + z ^ 2) = 1 / (2 * I) * (z - I)⁻¹ + (-(1 / (2 * I))) * (z + I)⁻¹ := by
  have h3 : (1 : ℂ) + z ^ 2 = (z - I) * (z + I) := by linear_combination I_sq
  rw [h3]
  field_simp
  ring

/-- The two residues of `1 / (1 + z²)` add up to zero. -/
theorem residues_one_add_sq : 1 / (2 * I) + -(1 / (2 * I)) = 0 := by ring

/-- So a circle that contains both poles gives nothing: `2πi · (1/(2i) - 1/(2i)) = 0`. -/
theorem circle_one_add_sq :
    1 / (2 * I) * (∮ z in C(0, 2), (z - I)⁻¹) + -(1 / (2 * I)) * (∮ z in C(0, 2), (z - -I)⁻¹) = 0 := by
  have hI : I ∈ ball (0 : ℂ) 2 := by simp
  have hI' : -I ∈ ball (0 : ℂ) 2 := by simp
  rw [circleIntegral.integral_sub_inv_of_mem_ball hI, circleIntegral.integral_sub_inv_of_mem_ball hI']
  ring

/-- The upper half alone: the residue `1/(2i)` at `i` gives `2πi / (2i) = π`. -/
theorem upper_residue_gives_pi : 2 * Real.pi * I * (1 / (2 * I)) = Real.pi := by
  field_simp

/-! ## The branch `L` of the logarithm and the keyhole contour (lesson `residues_contours`, §4)

`L z = ln |z| + i φ` with `0 < φ < 2π`: the cut runs along the positive real axis. In terms of the
principal logarithm it is `log (-z) + π i`. -/

/-- The branch `L` of the logarithm with its cut along the positive real axis. -/
noncomputable def keyholeLog (z : ℂ) : ℂ := Complex.log (-z) + Real.pi * I

/-- `L` is a logarithm: `exp (L z) = z`. -/
theorem exp_keyholeLog {z : ℂ} (hz : z ≠ 0) : Complex.exp (keyholeLog z) = z := by
  unfold keyholeLog
  rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hz), Complex.exp_pi_mul_I]
  ring

/-- `L(-1) = iπ`. -/
theorem keyholeLog_neg_one : keyholeLog (-1) = Real.pi * I := by
  simp [keyholeLog]

/-- `L(i) = iπ/2`. -/
theorem keyholeLog_I : keyholeLog I = Real.pi / 2 * I := by
  unfold keyholeLog
  rw [Complex.log_neg_I]
  ring

/-- `L(-i) = 3πi/2`, not `-πi/2`: the argument is measured from the cut, counter-clockwise. -/
theorem keyholeLog_neg_I : keyholeLog (-I) = 3 * Real.pi / 2 * I := by
  unfold keyholeLog
  rw [neg_neg, Complex.log_I]
  ring

/-- At the pole `ia` of `1/(z² + a²)`: `L(ia) = ln a + iπ/2`. -/
theorem keyholeLog_mul_I {a : ℝ} (ha : 0 < a) :
    keyholeLog (a * I) = Real.log a + Real.pi / 2 * I := by
  unfold keyholeLog
  have h : -((a : ℂ) * I) = (a : ℂ) * (-I) := by ring
  rw [h, Complex.log_ofReal_mul ha (neg_ne_zero.mpr I_ne_zero), Complex.log_neg_I]
  ring

/-- At the pole `-ia`: `L(-ia) = ln a + 3πi/2`. -/
theorem keyholeLog_neg_mul_I {a : ℝ} (ha : 0 < a) :
    keyholeLog (-(a * I)) = Real.log a + 3 * Real.pi / 2 * I := by
  unfold keyholeLog
  rw [neg_neg, Complex.log_ofReal_mul ha I_ne_zero, Complex.log_I]
  ring

/-- The two banks of the cut, first power: `l - (l + 2πi) = -2πi`. The logarithm cancels. -/
theorem keyhole_jump_one (l : ℂ) : l - (l + 2 * Real.pi * I) = -(2 * Real.pi * I) := by ring

/-- The two banks, second power: `l² - (l + 2πi)² = -4πi l + 4π²`. The logarithm survives. -/
theorem keyhole_jump_sq (l : ℂ) :
    l ^ 2 - (l + 2 * Real.pi * I) ^ 2 = -(4 * Real.pi * I) * l + 4 * Real.pi ^ 2 := by
  linear_combination (-4 * (Real.pi : ℂ) ^ 2) * I_sq

/-- The two banks, third power: `l³ - (l + 2πi)³ = -6πi l² + 12π² l + 8π³ i`. -/
theorem keyhole_jump_cube (l : ℂ) :
    l ^ 3 - (l + 2 * Real.pi * I) ^ 3
      = -(6 * Real.pi * I) * l ^ 2 + 12 * Real.pi ^ 2 * l + 8 * Real.pi ^ 3 * I := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  linear_combination (-12 * (Real.pi : ℂ) ^ 2 * l) * I_sq - (8 * (Real.pi : ℂ) ^ 3) * h3

/-- The residues of `L(z)/(z² + a²)` at `±ia` add up to `-π/(2a)`: so `∫₀^∞ dx/(x² + a²) = π/(2a)`. -/
theorem keyhole_residues_one {a : ℝ} (ha : a ≠ 0) (l : ℝ) :
    1 / (2 * I * a) * ((l : ℂ) + Real.pi / 2 * I) + -(1 / (2 * I * a)) * (l + 3 * Real.pi / 2 * I)
      = -(Real.pi / (2 * a)) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  field_simp
  ring

/-- The residues of `L(z)²/(z² + a²)` at `±ia` add up to `-π l/a - i π²/a`, with `l = ln a`. -/
theorem keyhole_residues_sq {a : ℝ} (ha : a ≠ 0) (l : ℝ) :
    1 / (2 * I * a) * ((l : ℂ) + Real.pi / 2 * I) ^ 2
        + -(1 / (2 * I * a)) * (l + 3 * Real.pi / 2 * I) ^ 2
      = -(Real.pi * l / a) - Real.pi ^ 2 / a * I := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  field_simp
  ring

/-- Real and imaginary part of the `L²` relation `-2 J₁ - 2πi J₀ = Σ Res` give both integrals at
once: `J₁ = ∫₀^∞ ln x dx/(x² + a²) = π ln a/(2a)` and `J₀ = ∫₀^∞ dx/(x² + a²) = π/(2a)`. -/
theorem keyhole_log_integral {a : ℝ} (ha : a ≠ 0) (l J₁ J₀ : ℝ)
    (h : -(2 * (J₁ : ℂ)) - 2 * Real.pi * I * J₀ = -(Real.pi * l / a) - Real.pi ^ 2 / a * I) :
    J₁ = Real.pi * l / (2 * a) ∧ J₀ = Real.pi / (2 * a) := by
  have h' : ((-(2 * J₁) + Real.pi * l / a : ℝ) : ℂ)
      + ((-(2 * Real.pi * J₀) + Real.pi ^ 2 / a : ℝ) : ℂ) * I = 0 := by
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := Complex.ext_iff.mp h'
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add] at h1 h2
  have hp := Real.pi_ne_zero
  constructor
  · have e : Real.pi * l / (2 * a) = (Real.pi * l / a) / 2 := by field_simp
    rw [e]; linarith
  · apply mul_left_cancel₀ hp
    have e : Real.pi * (Real.pi / (2 * a)) = (Real.pi ^ 2 / a) / 2 := by field_simp
    rw [e]; linarith

/-- With the wrong value `L(-ia) = ln a - iπ/2` the sum of residues is real, which would give
`∫₀^∞ dx/(x² + a²) = 0`: the check that catches the mistake. -/
theorem keyhole_wrong_branch {a : ℝ} (ha : a ≠ 0) (l : ℝ) :
    1 / (2 * I * a) * ((l : ℂ) + Real.pi / 2 * I) ^ 2
        + -(1 / (2 * I * a)) * (l - Real.pi / 2 * I) ^ 2
      = Real.pi * l / a := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  field_simp
  ring

/-- The pole `e^{iπ/3} = 1/2 + i√3/2` of `1/(1 + z³)` is a cube root of `-1`. -/
theorem cube_root_neg_one : ((1 : ℂ) / 2 + Real.sqrt 3 / 2 * I) ^ 3 = -1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 3 = 3 * (Real.sqrt 3 : ℝ) := by
    linear_combination ((Real.sqrt 3 : ℝ) : ℂ) * h3
  linear_combination (3 * ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 / 8) * I_sq
    + (((Real.sqrt 3 : ℝ) : ℂ) ^ 3 / 8) * hI3 - (3 / 8 : ℂ) * h3 - (I / 8) * hs3

/-- The residues of `L(z)/(1 + z³)`: each is `-z_k L(z_k)/3`, and the three add up to
`-2π√3/9`. So `∫₀^∞ dx/(1 + x³) = 2π√3/9 = 2π/(3√3)`. -/
theorem keyhole_residues_cubic :
    -(1 / 3 : ℂ) * ((1 / 2 + Real.sqrt 3 / 2 * I) * (Real.pi / 3 * I)
        + (-1) * (Real.pi * I)
        + (1 / 2 - Real.sqrt 3 / 2 * I) * (5 * Real.pi / 3 * I))
      = -(2 * Real.pi * Real.sqrt 3 / 9) := by
  linear_combination (2 * (Real.pi : ℂ) * Real.sqrt 3 / 9) * I_sq

/-- The `L³` relation at `a = 1`, where `J₁ = 0` and `J₀ = π/2`: the residues give `13π³/8`, and
`-6π J₂ + 4π⁴ = 13π⁴/4` gives `∫₀^∞ ln² x dx/(1 + x²) = π³/8`. -/
theorem keyhole_residues_cube :
    1 / (2 * I) * ((Real.pi : ℂ) / 2 * I) ^ 3 + -(1 / (2 * I)) * (3 * Real.pi / 2 * I) ^ 3
      = 13 * Real.pi ^ 3 / 8 := by
  have h3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  field_simp
  linear_combination (-208 : ℂ) * I_sq

/-- The `L³` relation solved for the integral of `ln² x`. -/
theorem keyhole_log_sq_integral (J₂ : ℝ)
    (h : -(6 * Real.pi) * J₂ + 8 * Real.pi ^ 3 * (Real.pi / 2) = 2 * Real.pi * (13 * Real.pi ^ 3 / 8)) :
    J₂ = Real.pi ^ 3 / 8 := by
  have hpi := Real.pi_pos
  have : Real.pi * (6 * J₂ - 3 * Real.pi ^ 3 / 4) = 0 := by nlinarith
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · linarith

/-- The power instead of the logarithm: for `f = z^{α-1}/(1 + z)` the keyhole gives
`(1 - e^{2πiα}) J = -2πi e^{iπα}`, that is `J = π / sin(πα)`. -/
theorem keyhole_power (α : ℂ) (h : Complex.sin (Real.pi * α) ≠ 0) :
    -(2 * Real.pi * I) * Complex.exp (I * Real.pi * α) / (1 - Complex.exp (2 * Real.pi * I * α))
      = Real.pi / Complex.sin (Real.pi * α) := by
  have hs : Complex.sin (Real.pi * α)
      = (Complex.exp (-(I * Real.pi * α)) - Complex.exp (I * Real.pi * α)) * I / 2 := by
    rw [Complex.sin]; ring_nf
  have he : Complex.exp (2 * Real.pi * I * α) = Complex.exp (I * Real.pi * α) ^ 2 := by
    rw [← Complex.exp_natCast_mul]; ring_nf
  have hn : Complex.exp (-(I * Real.pi * α)) = (Complex.exp (I * Real.pi * α))⁻¹ := Complex.exp_neg _
  have hE : Complex.exp (I * Real.pi * α) ≠ 0 := Complex.exp_ne_zero _
  rw [hs, hn] at h
  rw [hs, hn, he]
  set E := Complex.exp (I * Real.pi * α) with hEdef
  have hd : 1 - E ^ 2 ≠ 0 := by
    intro h0
    apply h
    have : E⁻¹ - E = (1 - E ^ 2) / E := by field_simp
    rw [this, h0]; simp
  have hd' : (E⁻¹ - E) ≠ 0 := by
    intro h0; apply h; rw [h0]; simp
  field_simp
  linear_combination (-1 : ℂ) * I_sq

/-- Mathlib has the first integral itself: `∫₀^∞ dx/(1 + x²) = π/2`. -/
theorem integral_Ioi_one_add_sq : ∫ x : ℝ in Set.Ioi 0, (1 + x ^ 2)⁻¹ = Real.pi / 2 := by
  rw [integral_Ioi_inv_one_add_sq]; simp
