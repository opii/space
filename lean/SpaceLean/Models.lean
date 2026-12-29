import SpaceLean.Epicycles
import SpaceLean.ForceCurvature

/-!
# Four maps of the hyperbolic plane (lesson `poincare_curves`)

The hyperbolic plane of the earlier files is the upper sheet of the hyperboloid `⟪x, x⟫ = -1` of
`ℝ^{1,2}` (the Minkowski product `HyperbolicQuantum.mink`). This file draws it on three flat
maps and checks that the maps agree:

* **Poincaré's disc** `z = (x₁ + i x₂)/(1 + x₀)`, **Klein's disc** `k = (x₁, x₂)/x₀` and
  **Poincaré's half-plane** `w = (x₁ + i)/(x₀ - x₂)`. The half-plane is the Cayley image of the
  disc, `w = (z + i)/(iz + 1)`, and Klein's disc is `k = 2z/(1 + |z|²)`.
* **One distance.** `-⟪x, y⟫` equals `1 + 2|z - z'|²/((1 - |z|²)(1 - |z'|²))`,
  `(1 - k·k')/√((1 - |k|²)(1 - |k'|²))` and `1 + |w - w'|²/(2 Im w Im w')`. The last one is the
  hyperbolic cosine of the distance of Mathlib's `UpperHalfPlane`.
* **A mirror is an inversion.** The mirror `HyperbolicQuantum.lineMirror u` of the hyperboloid is,
  on Poincaré's disc, the inversion in the circle of centre `c = (u₁ + i u₂)/u₀` orthogonal to
  the unit circle; it multiplies `1 - |z|²` by `(|c|² - 1)/|z - c|²`.
* **A matrix of determinant one is a motion.** With `X = !![x₀ + x₂, x₁; x₁, x₀ - x₂]`, whose
  determinant is `-⟪x, x⟫`, the map `X ↦ A X Aᵀ` keeps the product and the sheet; on the
  half-plane it is the Möbius map `w ↦ (a w + b)/(c w + d)`, the action of `SL(2, ℝ)` of Mathlib.
  The matrices `A` and `-A` give the same motion, `diag (e^{η/2}, e^{-η/2})` is the translation by
  `η`, and the rotation matrix of the angle `θ/2` is the rotation by `θ`.
* **Epicycles on the maps.** The plane section `x₂ = -κ (x₀ - 1)` of the hyperboloid (the curve of
  curvature `κ` of `Epicycles.section_tangent_chord`) is a circle on the disc and on the
  half-plane, and an ellipse on Klein's disc.

That the disc with these mirrors is a model of the hyperbolic plane is Lučić, Theorem 34.5.
-/

open Real Matrix
open HyperbolicQuantum

namespace Models

/-! ## The sheet and its three flat maps -/

/-- The upper sheet of the hyperboloid `⟪x, x⟫ = -1`, `x₀ > 0`: the hyperbolic plane. -/
def OnSheet (x : Fin 3 → ℝ) : Prop := mink x x = -1 ∧ 0 < x 0

/-- Poincaré's disc: the projection of the sheet from the point `(-1, 0, 0)` to the plane
`x₀ = 0`. -/
noncomputable def disc (x : Fin 3 → ℝ) : ℂ :=
  ⟨x 1 / (1 + x 0), x 2 / (1 + x 0)⟩

/-- Klein's disc: the projection of the sheet from the origin to the plane `x₀ = 1`. -/
noncomputable def klein (x : Fin 3 → ℝ) : ℂ := ⟨x 1 / x 0, x 2 / x 0⟩

/-- Poincaré's half-plane. -/
noncomputable def half (x : Fin 3 → ℝ) : ℂ :=
  ⟨x 1 / (x 0 - x 2), 1 / (x 0 - x 2)⟩

theorem OnSheet.eq {x : Fin 3 → ℝ} (h : OnSheet x) : x 0 ^ 2 = 1 + x 1 ^ 2 + x 2 ^ 2 := by
  have h1 := h.1
  simp only [mink] at h1
  linear_combination (-1 : ℝ) * h1

theorem OnSheet.one_le {x : Fin 3 → ℝ} (h : OnSheet x) : 1 ≤ x 0 := by
  by_contra hlt
  push Not at hlt
  nlinarith [h.eq, h.2, sq_nonneg (x 1), sq_nonneg (x 2),
    mul_pos (sub_pos.mpr hlt) (by linarith [h.2] : (0 : ℝ) < 1 + x 0)]

/-- On the sheet `x₀ > x₂`: the half-plane map is defined. -/
theorem OnSheet.sub_pos {x : Fin 3 → ℝ} (h : OnSheet x) : 0 < x 0 - x 2 := by
  by_contra hle
  push Not at hle
  nlinarith [h.eq, h.2, sq_nonneg (x 1),
    mul_nonneg (by linarith : (0 : ℝ) ≤ x 2 - x 0) (by linarith [h.2] : (0 : ℝ) ≤ x 2 + x 0)]

/-- The conformal factor of the disc: `1 - |z|² = 2/(1 + x₀)`. -/
theorem disc_factor {x : Fin 3 → ℝ} (h : OnSheet x) :
    1 - Complex.normSq (disc x) = 2 / (1 + x 0) := by
  have h0 : (1 + x 0) ≠ 0 := by linarith [h.2]
  have he := h.eq
  simp only [disc, Complex.normSq_mk]
  field_simp
  linear_combination he

/-- `1 + |z|² = 2 x₀/(1 + x₀)`. -/
theorem disc_factor' {x : Fin 3 → ℝ} (h : OnSheet x) :
    1 + Complex.normSq (disc x) = 2 * x 0 / (1 + x 0) := by
  have h0 : (1 + x 0) ≠ 0 := by linarith [h.2]
  have he := h.eq
  simp only [disc, Complex.normSq_mk]
  field_simp
  linear_combination (-1 : ℝ) * he

/-- The factor of Klein's disc: `1 - |k|² = 1/x₀²`. -/
theorem klein_factor {x : Fin 3 → ℝ} (h : OnSheet x) :
    1 - Complex.normSq (klein x) = 1 / x 0 ^ 2 := by
  have h0 : x 0 ≠ 0 := h.2.ne'
  have he := h.eq
  simp only [klein, Complex.normSq_mk]
  field_simp
  linear_combination he

/-! ## Four maps, one distance -/

/-- **Poincaré's disc.** `1 + 2|z - z'|²/((1 - |z|²)(1 - |z'|²)) = -⟪x, y⟫`. -/
theorem disc_dist {x y : Fin 3 → ℝ} (hx : OnSheet x) (hy : OnSheet y) :
    1 + 2 * Complex.normSq (disc x - disc y)
          / ((1 - Complex.normSq (disc x)) * (1 - Complex.normSq (disc y)))
      = -mink x y := by
  have hx0 : (1 + x 0) ≠ 0 := by linarith [hx.2]
  have hy0 : (1 + y 0) ≠ 0 := by linarith [hy.2]
  have hex := hx.eq
  have hey := hy.eq
  rw [disc_factor hx, disc_factor hy]
  simp only [disc, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, mink]
  field_simp
  linear_combination (-(1 + y 0) ^ 2) * hex + (-(1 + x 0) ^ 2) * hey

/-- **Klein's disc.** `(1 - k·k')/√((1 - |k|²)(1 - |k'|²)) = -⟪x, y⟫`. -/
theorem klein_dist {x y : Fin 3 → ℝ} (hx : OnSheet x) (hy : OnSheet y) :
    (1 - ((klein x).re * (klein y).re + (klein x).im * (klein y).im))
          / √((1 - Complex.normSq (klein x)) * (1 - Complex.normSq (klein y)))
      = -mink x y := by
  have hx0 : x 0 ≠ 0 := hx.2.ne'
  have hy0 : y 0 ≠ 0 := hy.2.ne'
  have hsq : 1 / x 0 ^ 2 * (1 / y 0 ^ 2) = (1 / (x 0 * y 0)) ^ 2 := by
    field_simp
  rw [klein_factor hx, klein_factor hy, hsq,
    Real.sqrt_sq (div_pos one_pos (mul_pos hx.2 hy.2)).le]
  simp only [klein, mink]
  field_simp
  ring

/-- **Poincaré's half-plane.** `1 + |w - w'|²/(2 Im w Im w') = -⟪x, y⟫`. -/
theorem half_dist {x y : Fin 3 → ℝ} (hx : OnSheet x) (hy : OnSheet y) :
    1 + Complex.normSq (half x - half y) / (2 * (half x).im * (half y).im)
      = -mink x y := by
  have hx0 : (x 0 - x 2) ≠ 0 := hx.sub_pos.ne'
  have hy0 : (y 0 - y 2) ≠ 0 := hy.sub_pos.ne'
  have hex := hx.eq
  have hey := hy.eq
  simp only [half, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, mink]
  field_simp
  linear_combination (-(y 0 - y 2) ^ 2) * hex + (-(x 0 - x 2) ^ 2) * hey

/-- Klein's disc from Poincaré's: `k = 2z/(1 + |z|²)`. -/
theorem klein_disc {x : Fin 3 → ℝ} (h : OnSheet x) :
    klein x = ((2 / (1 + Complex.normSq (disc x)) : ℝ) : ℂ) * disc x := by
  have h0 : (1 + x 0) ≠ 0 := by linarith [h.2]
  have h1 : x 0 ≠ 0 := h.2.ne'
  rw [disc_factor' h]
  apply Complex.ext
  · simp only [klein, disc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  · simp only [klein, disc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring

/-- The half-plane is the Cayley image of the disc: `w = (z + i)/(iz + 1)`. -/
theorem half_disc {x : Fin 3 → ℝ} (h : OnSheet x) :
    half x = (disc x + Complex.I) / (Complex.I * disc x + 1) := by
  have h0 : (1 + x 0) ≠ 0 := by linarith [h.2]
  have h1 : (x 0 - x 2) ≠ 0 := h.sub_pos.ne'
  have he := h.eq
  have hden : Complex.I * disc x + 1 ≠ 0 := by
    intro h2
    have h3 := congrArg Complex.re h2
    simp only [disc, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.zero_re] at h3
    field_simp at h3
    linarith [h.sub_pos]
  rw [eq_div_iff hden]
  apply Complex.ext
  · simp only [half, disc, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    field_simp
    ring
  · simp only [half, disc, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    field_simp
    linear_combination (-1 : ℝ) * he

/-- A point at the distance `d` from the centre `(1, 0, 0)` sits at the radius `tanh (d/2)` of
Poincaré's disc ... -/
theorem disc_radius (d φ : ℝ) :
    Complex.normSq (disc (Epicycles.circlePt d φ)) = tanh (d / 2) ^ 2 := by
  have h0 : (1 + cosh d) ≠ 0 := by linarith [cosh_pos d]
  rw [tanh_half]
  simp only [disc, Epicycles.circlePt, Matrix.cons_val, Complex.normSq_mk]
  field_simp
  linear_combination (sinh d ^ 2) * (cos_sq_add_sin_sq φ)

/-- ... and at the radius `tanh d` of Klein's disc. -/
theorem klein_radius (d φ : ℝ) :
    Complex.normSq (klein (Epicycles.circlePt d φ)) = tanh d ^ 2 := by
  have h0 : cosh d ≠ 0 := (cosh_pos d).ne'
  rw [tanh_eq_sinh_div_cosh]
  simp only [klein, Epicycles.circlePt, Matrix.cons_val, Complex.normSq_mk]
  field_simp
  linear_combination (sinh d ^ 2) * (cos_sq_add_sin_sq φ)

/-! ## The half-plane of Mathlib -/

/-- The point of Mathlib's upper half-plane that belongs to a point of the sheet. -/
noncomputable def toHalf (x : Fin 3 → ℝ) (h : OnSheet x) : UpperHalfPlane :=
  UpperHalfPlane.mk (half x) (by
    show 0 < 1 / (x 0 - x 2)
    exact div_pos one_pos h.sub_pos)

/-- **Mathlib's distance.** The hyperbolic distance of `UpperHalfPlane` between the images of two
points of the sheet has the hyperbolic cosine `-⟪x, y⟫`. -/
theorem cosh_dist_toHalf {x y : Fin 3 → ℝ} (hx : OnSheet x) (hy : OnSheet y) :
    cosh (dist (toHalf x hx) (toHalf y hy)) = -mink x y := by
  rw [UpperHalfPlane.cosh_dist, ← half_dist hx hy]
  simp only [toHalf, UpperHalfPlane.coe_mk, UpperHalfPlane.mk_im, Complex.dist_eq,
    Complex.sq_norm]

/-- The same with the distance itself: `d = arcosh (-⟪x, y⟫)`. -/
theorem dist_toHalf {x y : Fin 3 → ℝ} (hx : OnSheet x) (hy : OnSheet y) :
    dist (toHalf x hx) (toHalf y hy) = arcosh (-mink x y) := by
  rw [← cosh_dist_toHalf hx hy, arcosh_cosh dist_nonneg]

/-! ## A mirror of the hyperboloid is an inversion of the disc -/

/-- The inversion in the circle of centre `c` orthogonal to the unit circle (its radius has
`ρ² = |c|² - 1`): the *h-reflection* of Poincaré's disc. In complex notation it is
`σ_c(z) = c + (|c|² - 1)/(conj z - conj c)`. -/
noncomputable def discMirror (c z : ℂ) : ℂ :=
  c + (((Complex.normSq c - 1) / Complex.normSq (z - c) : ℝ) : ℂ) * (z - c)

/-- The complex form of the inversion. -/
theorem discMirror_eq (c z : ℂ) :
    discMirror c z
      = c + ((Complex.normSq c - 1 : ℝ) : ℂ) / ((starRingEnd ℂ) z - (starRingEnd ℂ) c) := by
  unfold discMirror
  rw [← map_sub]
  rcases eq_or_ne (z - c) 0 with h | h
  · simp [h]
  · have h2 : (starRingEnd ℂ) (z - c) ≠ 0 := (map_ne_zero _).mpr h
    rw [Complex.ofReal_div, ← Complex.mul_conj]
    field_simp

/-- The mirror swaps the centre `0` of the disc with the point `c/|c|² = 1/conj c`. -/
theorem discMirror_zero (c : ℂ) (hc : c ≠ 0) :
    discMirror c 0 = ((1 / Complex.normSq c : ℝ) : ℂ) * c := by
  have h : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  unfold discMirror
  rw [zero_sub, Complex.normSq_neg]
  push_cast
  field_simp
  ring

/-- **The mirror rescales the ruler.** `1 - |σ_c(z)|² = ((|c|² - 1)/|z - c|²) (1 - |z|²)`. The
same factor multiplies `|dz|`, so the mirror keeps the length `2|dz|/(1 - |z|²)`. -/
theorem discMirror_factor (c z : ℂ) (hz : z ≠ c) :
    1 - Complex.normSq (discMirror c z)
      = (Complex.normSq c - 1) / Complex.normSq (z - c) * (1 - Complex.normSq z) := by
  have h : Complex.normSq (z - c) ≠ 0 := (Complex.normSq_pos.mpr (sub_ne_zero.mpr hz)).ne'
  have e1 : Complex.normSq (discMirror c z)
      = Complex.normSq c
        + 2 * ((Complex.normSq c - 1) / Complex.normSq (z - c))
            * (c.re * (z.re - c.re) + c.im * (z.im - c.im))
        + ((Complex.normSq c - 1) / Complex.normSq (z - c)) ^ 2 * Complex.normSq (z - c) := by
    simp only [discMirror, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
    ring
  have e2 : Complex.normSq z
      = Complex.normSq c + 2 * (c.re * (z.re - c.re) + c.im * (z.im - c.im))
        + Complex.normSq (z - c) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [e1, e2]
  field_simp
  ring

/-- The identity behind the next two theorems: with `y = S_u x`,
`(1 + x₀)(1 + y₀) = |x⃗ u₀ - u⃗ (1 + x₀)|²`. -/
theorem mirror_sheet_aux (u x : Fin 3 → ℝ) (hu : mink u u = 1) (hx : mink x x = -1) :
    (1 + x 0) * (1 + lineMirror u x 0)
      = (x 1 * u 0 - u 1 * (1 + x 0)) ^ 2 + (x 2 * u 0 - u 2 * (1 + x 0)) ^ 2 := by
  simp only [mink, lineMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hu hx ⊢
  linear_combination (-(u 0) ^ 2) * hx - (1 + x 0) ^ 2 * hu

/-- A line mirror keeps the upper sheet. -/
theorem lineMirror_sheet {u x : Fin 3 → ℝ} (hu : mink u u = 1) (hx : OnSheet x) :
    OnSheet (lineMirror u x) := by
  have hm : mink (lineMirror u x) (lineMirror u x) = -1 := by
    rw [mink_lineMirror u x x hu, hx.1]
  have hQ := mirror_sheet_aux u x hu hx.1
  have hs : 0 < 1 + x 0 := by linarith [hx.2]
  have hu' := hu
  have hx' := hx.1
  simp only [mink] at hu' hx'
  have hpos : 0 < 1 + lineMirror u x 0 := by
    by_contra hneg
    push Not at hneg
    have hA : (x 1 * u 0 - u 1 * (1 + x 0)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 1 * u 0 - u 1 * (1 + x 0)), sq_nonneg (x 2 * u 0 - u 2 * (1 + x 0)),
        mul_nonpos_of_nonneg_of_nonpos hs.le hneg]
    have hB : (x 2 * u 0 - u 2 * (1 + x 0)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 1 * u 0 - u 1 * (1 + x 0)), sq_nonneg (x 2 * u 0 - u 2 * (1 + x 0)),
        mul_nonpos_of_nonneg_of_nonpos hs.le hneg]
    have hA' : x 1 * u 0 - u 1 * (1 + x 0) = 0 := by simpa using hA
    have hB' : x 2 * u 0 - u 2 * (1 + x 0) = 0 := by simpa using hB
    have key : (1 + x 0) * (2 * u 0 ^ 2 + 1 + x 0) = 0 := by
      linear_combination (-(x 1 * u 0 + u 1 * (1 + x 0))) * hA'
        + (-(x 2 * u 0 + u 2 * (1 + x 0))) * hB' + (u 0) ^ 2 * hx' - (1 + x 0) ^ 2 * hu'
    have : 0 < (1 + x 0) * (2 * u 0 ^ 2 + 1 + x 0) :=
      mul_pos hs (by nlinarith [sq_nonneg (u 0), hx.2])
    linarith
  refine ⟨hm, ?_⟩
  have hm' := hm
  simp only [mink] at hm'
  by_contra h0
  push Not at h0
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hpos.le, mul_self_nonneg (lineMirror u x 1),
    mul_self_nonneg (lineMirror u x 2)]

/-- **A mirror is an inversion.** On Poincaré's disc the mirror in the line `u^⊥` (`⟪u, u⟫ = 1`,
`u₀ ≠ 0`) is the inversion in the circle of centre `c = (u₁ + i u₂)/u₀`, which is orthogonal to
the unit circle. (For `u₀ = 0` the line is a diameter and the mirror is the Euclidean reflection
in it.) -/
theorem disc_lineMirror {u x : Fin 3 → ℝ} (hu : mink u u = 1) (hu0 : u 0 ≠ 0)
    (hx : OnSheet x) :
    disc (lineMirror u x) = discMirror ⟨u 1 / u 0, u 2 / u 0⟩ (disc x) := by
  have hs : (1 + x 0) ≠ 0 := by linarith [hx.2]
  have ht : (1 + lineMirror u x 0) ≠ 0 := by linarith [(lineMirror_sheet hu hx).2]
  have hQ := mirror_sheet_aux u x hu hx.1
  have hu' := hu
  simp only [mink] at hu'
  have hN : Complex.normSq (disc x - ⟨u 1 / u 0, u 2 / u 0⟩)
      = (1 + lineMirror u x 0) / ((1 + x 0) * u 0 ^ 2) := by
    simp only [disc, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    field_simp
    linear_combination (-1 : ℝ) * hQ
  have hc : Complex.normSq (⟨u 1 / u 0, u 2 / u 0⟩ : ℂ) - 1 = 1 / u 0 ^ 2 := by
    simp only [Complex.normSq_mk]
    field_simp
    linear_combination hu'
  have hr : (Complex.normSq (⟨u 1 / u 0, u 2 / u 0⟩ : ℂ) - 1)
      / Complex.normSq (disc x - ⟨u 1 / u 0, u 2 / u 0⟩) = (1 + x 0) / (1 + lineMirror u x 0) := by
    rw [hN, hc]
    field_simp
  unfold discMirror
  rw [hr]
  apply Complex.ext
  · simp only [disc, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im]
    field_simp
    simp only [lineMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [disc, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im]
    field_simp
    simp only [lineMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-! ## Poincaré's observation: a matrix of determinant one is a motion -/

/-- The symmetric matrix of a vector of `ℝ^{1,2}`. -/
def symMat (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x 0 + x 2, x 1; x 1, x 0 - x 2]

/-- Its determinant is `-⟪x, x⟫`: the sheet is the set of the positive symmetric matrices of
determinant one. -/
theorem det_symMat (x : Fin 3 → ℝ) : (symMat x).det = -mink x x := by
  simp only [symMat, Matrix.det_fin_two_of, mink]
  ring

/-- It is the matrix of lesson `hyperbolic_reflections_born_oppenheimer`, with the Bloch vector `(x₂, x₁)`. -/
theorem symMat_eq_blochMat (x : Fin 3 → ℝ) : symMat x = blochMat ![x 0, x 2, x 1] := by
  simp [symMat, blochMat]

/-- The action of a `2 × 2` matrix on `ℝ^{1,2}`: the vector of the matrix `A X Aᵀ`. -/
noncomputable def sl2Act (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![((A * symMat x * Aᵀ) 0 0 + (A * symMat x * Aᵀ) 1 1) / 2, (A * symMat x * Aᵀ) 0 1,
    ((A * symMat x * Aᵀ) 0 0 - (A * symMat x * Aᵀ) 1 1) / 2]

theorem symMat_sl2Act (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 3 → ℝ) :
    symMat (sl2Act A x) = A * symMat x * Aᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [symMat, sl2Act, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The action in coordinates. -/
theorem sl2Act_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 3 → ℝ) :
    sl2Act A x
      = ![((A 0 0 ^ 2 + A 1 0 ^ 2) * (x 0 + x 2) + 2 * (A 0 0 * A 0 1 + A 1 0 * A 1 1) * x 1
            + (A 0 1 ^ 2 + A 1 1 ^ 2) * (x 0 - x 2)) / 2,
          A 0 0 * A 1 0 * (x 0 + x 2) + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * x 1
            + A 0 1 * A 1 1 * (x 0 - x 2),
          ((A 0 0 ^ 2 - A 1 0 ^ 2) * (x 0 + x 2) + 2 * (A 0 0 * A 0 1 - A 1 0 * A 1 1) * x 1
            + (A 0 1 ^ 2 - A 1 1 ^ 2) * (x 0 - x 2)) / 2] := by
  apply Epicycles.vec3_ext <;>
    simp [sl2Act, symMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **A matrix of determinant one keeps the product**: it is a Lorentz transformation. -/
theorem sl2Act_mink {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det = 1)
    (x y : Fin 3 → ℝ) :
    mink (sl2Act A x) (sl2Act A y) = mink x y := by
  rw [Matrix.det_fin_two] at hA
  simp only [sl2Act_eq, mink, Matrix.cons_val]
  linear_combination
    (-(x 0 * y 0) + x 1 * y 1 + x 2 * y 2) * (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) * hA

/-- The matrices `A` and `-A` give the same motion. -/
theorem sl2Act_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 3 → ℝ) :
    sl2Act (-A) x = sl2Act A x := by
  simp only [sl2Act_eq, Matrix.neg_apply]
  apply Epicycles.vec3_ext <;> simp only [Matrix.cons_val] <;> ring

/-- The action of a product is the composition of the actions. -/
theorem sl2Act_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 3 → ℝ) :
    sl2Act (A * B) x = sl2Act A (sl2Act B x) := by
  simp only [sl2Act_eq, Matrix.mul_apply, Fin.sum_univ_two]
  apply Epicycles.vec3_ext <;> simp only [Matrix.cons_val] <;> ring

/-- **Half the rapidity.** The matrix `diag (e^{η/2}, e^{-η/2})` is the boost of rapidity `η`:
the translation of the hyperbolic plane by `η` along the line `x₁ = 0`. -/
theorem sl2Act_filter (η : ℝ) (x : Fin 3 → ℝ) :
    sl2Act (filterMat η) x = (boostY η).mulVec x := by
  have h1 : exp (η / 2) ^ 2 = cosh η + sinh η := by
    rw [sq, ← exp_add, cosh_add_sinh]; congr 1; ring
  have h2 : exp (-(η / 2)) ^ 2 = cosh η - sinh η := by
    rw [sq, ← exp_add, cosh_sub_sinh]; congr 1; ring
  have h3 : exp (η / 2) * exp (-(η / 2)) = 1 := by
    rw [← exp_add]; simp
  have e00 : filterMat η 0 0 = exp (η / 2) := rfl
  have e01 : filterMat η 0 1 = 0 := rfl
  have e10 : filterMat η 1 0 = 0 := rfl
  have e11 : filterMat η 1 1 = exp (-(η / 2)) := rfl
  rw [boostY_mulVec, sl2Act_eq, e00, e01, e10, e11]
  apply Epicycles.vec3_ext <;> simp only [Matrix.cons_val]
  · linear_combination ((x 0 + x 2) / 2) * h1 + ((x 0 - x 2) / 2) * h2
  · linear_combination (x 1) * h3
  · linear_combination ((x 0 + x 2) / 2) * h1 - ((x 0 - x 2) / 2) * h2

/-- **Half the angle.** The rotation matrix of the angle `θ/2` is the rotation of the hyperbolic
plane by `θ` about the point `(1, 0, 0)`. -/
theorem sl2Act_rot (θ : ℝ) (x : Fin 3 → ℝ) :
    sl2Act !![cos (θ / 2), sin (θ / 2); -sin (θ / 2), cos (θ / 2)] x
      = (rotS θ).mulVec x := by
  have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]; congr 1; ring
  have hs : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]; congr 1; ring
  have h1 := cos_sq_add_sin_sq (θ / 2)
  have e00 : (!![cos (θ / 2), sin (θ / 2); -sin (θ / 2), cos (θ / 2)] : Matrix _ _ ℝ) 0 0
      = cos (θ / 2) := rfl
  have e01 : (!![cos (θ / 2), sin (θ / 2); -sin (θ / 2), cos (θ / 2)] : Matrix _ _ ℝ) 0 1
      = sin (θ / 2) := rfl
  have e10 : (!![cos (θ / 2), sin (θ / 2); -sin (θ / 2), cos (θ / 2)] : Matrix _ _ ℝ) 1 0
      = -sin (θ / 2) := rfl
  have e11 : (!![cos (θ / 2), sin (θ / 2); -sin (θ / 2), cos (θ / 2)] : Matrix _ _ ℝ) 1 1
      = cos (θ / 2) := rfl
  rw [Epicycles.rotS_mulVec, sl2Act_eq, e00, e01, e10, e11, hc, hs]
  apply Epicycles.vec3_ext <;> simp only [Matrix.cons_val]
  · linear_combination (x 0) * h1
  · linear_combination (-(x 1)) * h1
  · linear_combination (-(x 2)) * h1

/-- The first column of a matrix of determinant one is not zero. -/
theorem col_pos {a b c d : ℝ} (h : a * d - b * c = 1) : 0 < a ^ 2 + c ^ 2 := by
  rcases eq_or_ne a 0 with ha | ha
  · rcases eq_or_ne c 0 with hc | hc
    · rw [ha, hc] at h
      norm_num at h
    · positivity
  · positivity

/-- `(x₀ - x₂) (y₀ - y₂) = (c x₁ + d (x₀ - x₂))² + c²` for `y = A x`: the denominator of the
Möbius map. -/
theorem sl2Act_sub {A : Matrix (Fin 2) (Fin 2) ℝ} {x : Fin 3 → ℝ} (hx : OnSheet x) :
    (x 0 - x 2) * (sl2Act A x 0 - sl2Act A x 2)
      = (A 1 0 * x 1 + A 1 1 * (x 0 - x 2)) ^ 2 + A 1 0 ^ 2 := by
  have he := hx.eq
  simp only [sl2Act_eq, Matrix.cons_val]
  linear_combination (A 1 0 ^ 2) * he

/-- A matrix of determinant one keeps the upper sheet. -/
theorem sl2Act_sheet {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det = 1) {x : Fin 3 → ℝ}
    (hx : OnSheet x) : OnSheet (sl2Act A x) := by
  refine ⟨by rw [sl2Act_mink hA, hx.1], ?_⟩
  have hp := hx.sub_pos
  have he := hx.eq
  have hdet := hA
  rw [Matrix.det_fin_two] at hdet
  have hac := col_pos hdet
  have hsum : (x 0 - x 2) * (2 * sl2Act A x 0)
      = (A 0 0 * x 1 + A 0 1 * (x 0 - x 2)) ^ 2 + A 0 0 ^ 2
        + ((A 1 0 * x 1 + A 1 1 * (x 0 - x 2)) ^ 2 + A 1 0 ^ 2) := by
    simp only [sl2Act_eq, Matrix.cons_val]
    linear_combination (A 0 0 ^ 2 + A 1 0 ^ 2) * he
  by_contra hneg
  push Not at hneg
  nlinarith [mul_nonneg hp.le (neg_nonneg.mpr hneg), sq_nonneg (A 0 0 * x 1 + A 0 1 * (x 0 - x 2)),
    sq_nonneg (A 1 0 * x 1 + A 1 1 * (x 0 - x 2))]

/-- **On the half-plane the motion is a Möbius map**: `w ↦ (a w + b)/(c w + d)`. -/
theorem half_sl2Act {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det = 1)
    {x : Fin 3 → ℝ} (hx : OnSheet x) :
    half (sl2Act A x)
      = ((A 0 0 : ℂ) * half x + (A 0 1 : ℂ))
        / ((A 1 0 : ℂ) * half x + (A 1 1 : ℂ)) := by
  have hp : (x 0 - x 2) ≠ 0 := hx.sub_pos.ne'
  have hq : (sl2Act A x 0 - sl2Act A x 2) ≠ 0 := (sl2Act_sheet hA hx).sub_pos.ne'
  have he := hx.eq
  have hdet := hA
  rw [Matrix.det_fin_two] at hdet
  have hden : (A 1 0 : ℂ) * half x + (A 1 1 : ℂ) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [half, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] at h1 h2
    field_simp at h1 h2
    have hc : A 1 0 = 0 := by linarith
    have hd : A 1 1 = 0 := by
      rw [hc] at h1
      have : A 1 1 * (x 0 - x 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hp
    rw [hc, hd] at hdet
    norm_num at hdet
  have hM : sl2Act A x 0 - sl2Act A x 2
      = A 1 0 ^ 2 * (x 0 + x 2) + 2 * (A 1 0 * A 1 1) * x 1 + A 1 1 ^ 2 * (x 0 - x 2) := by
    simp only [sl2Act_eq, Matrix.cons_val]
    ring
  have hM1 : sl2Act A x 1
      = A 0 0 * A 1 0 * (x 0 + x 2) + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * x 1
        + A 0 1 * A 1 1 * (x 0 - x 2) := by
    simp only [sl2Act_eq, Matrix.cons_val]
  rw [eq_div_iff hden]
  generalize hD : sl2Act A x 0 - sl2Act A x 2 = D at hq hM
  generalize hN : sl2Act A x 1 = N at hM1
  apply Complex.ext
  · simp only [half, hD, hN, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    rw [hM, hM1]
    linear_combination
      (A 1 0 * ((x 0 + x 2) * (x 0 - x 2) - x 1 ^ 2)) * hdet + (A 1 0) * he
  · simp only [half, hD, hN, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    rw [hM, hM1]
    linear_combination (-(A 1 0 * x 1 + A 1 1 * (x 0 - x 2))) * hdet

/-- **Mathlib's action.** The map to the upper half-plane carries `X ↦ A X Aᵀ` to the action of
`SL(2, ℝ)` on `UpperHalfPlane`, which Mathlib proves to be isometric. -/
theorem toHalf_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {x : Fin 3 → ℝ}
    (hx : OnSheet x) :
    g • toHalf x hx = toHalf (sl2Act g x) (sl2Act_sheet g.det_coe hx) := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [toHalf, UpperHalfPlane.coe_mk, Algebra.algebraMap_self, RingHom.id_apply]
  exact (half_sl2Act g.det_coe hx).symm

/-! ## The epicycles on the three maps

The section `x₂ = -κ (x₀ - 1)` of the sheet passes through the centre `(1, 0, 0)` with the tangent
`(0, 1, 0)` and has the pole `(κ, 0, -1)` of `Epicycles.section_pole`: it is the curve of the
geodesic curvature `κ` (a line for `κ = 0`, an equidistant for `κ < 1`, a horocycle for `κ = 1`,
a circle for `κ > 1`). -/

/-- The condition `x₂ = -κ (x₀ - 1)` is the level of the pole `(κ, 0, -1)`. -/
theorem section_level (κ : ℝ) (x : Fin 3 → ℝ) :
    mink x ![κ, 0, -1] = mink ![1, 0, 0] ![κ, 0, -1] ↔ x 2 = -κ * (x 0 - 1) := by
  simp only [mink, Matrix.cons_val]
  constructor <;> intro h <;> linarith

/-- On Poincaré's disc the section is the circle `κ |z|² = -Im z`: it passes through `0`, and for
`κ ≠ 0` its centre is `-i/(2κ)` and its radius `1/(2κ)`. -/
theorem section_disc {κ : ℝ} {x : Fin 3 → ℝ} (hx : OnSheet x) (h : x 2 = -κ * (x 0 - 1)) :
    κ * Complex.normSq (disc x) = -(disc x).im := by
  have h0 : (1 + x 0) ≠ 0 := by linarith [hx.2]
  have he := hx.eq
  simp only [disc, Complex.normSq_mk]
  field_simp
  linear_combination (-κ) * he + (1 + x 0) * h

/-- On Klein's disc it is the ellipse `κ² k₁² + (κ² + 1) k₂² = -2κ k₂`. -/
theorem section_klein {κ : ℝ} {x : Fin 3 → ℝ} (hx : OnSheet x)
    (h : x 2 = -κ * (x 0 - 1)) :
    κ ^ 2 * (klein x).re ^ 2 + (κ ^ 2 + 1) * (klein x).im ^ 2
      = -2 * κ * (klein x).im := by
  have h0 : x 0 ≠ 0 := hx.2.ne'
  have he := hx.eq
  simp only [klein]
  field_simp
  linear_combination (-κ ^ 2) * he + (x 2 - κ * (x 0 - 1) + 2 * κ * x 0) * h

/-- On the half-plane it is the circle `(κ + 1)|w|² - 2κ Im w + κ - 1 = 0`: its centre is at the
height `h = κ/(κ + 1)` and its radius is `ρ = 1/(κ + 1)`, so `κ = h/ρ`. -/
theorem section_half {κ : ℝ} {x : Fin 3 → ℝ} (hx : OnSheet x) (h : x 2 = -κ * (x 0 - 1)) :
    (κ + 1) * Complex.normSq (half x) - 2 * κ * (half x).im + κ - 1 = 0 := by
  have h0 : (x 0 - x 2) ≠ 0 := hx.sub_pos.ne'
  have he := hx.eq
  simp only [half, Complex.normSq_mk]
  field_simp
  linear_combination (-(κ + 1)) * he + (2 * (x 0 - x 2)) * h

/-! ## The curvature of the disc -/

/-- Poincaré's disc, `F = 4/(1 - x² - y²)²`, has the curvature `-1` by Liouville's formula
(`ForceCurvature.gaussCurvConformal`; the partial derivatives of `F` are written out). -/
theorem disc_curvature {x y : ℝ} (h : 1 - x ^ 2 - y ^ 2 ≠ 0) :
    ForceCurvature.gaussCurvConformal (4 / (1 - x ^ 2 - y ^ 2) ^ 2)
        (16 * x / (1 - x ^ 2 - y ^ 2) ^ 3) (16 * y / (1 - x ^ 2 - y ^ 2) ^ 3)
        (16 / (1 - x ^ 2 - y ^ 2) ^ 3 + 96 * x ^ 2 / (1 - x ^ 2 - y ^ 2) ^ 4)
        (16 / (1 - x ^ 2 - y ^ 2) ^ 3 + 96 * y ^ 2 / (1 - x ^ 2 - y ^ 2) ^ 4) = -1 := by
  unfold ForceCurvature.gaussCurvConformal
  field_simp
  ring

/-- The partial derivative used above: `∂ₓ (4/(1 - x² - y²)²) = 16x/(1 - x² - y²)³`. -/
theorem disc_factor_deriv {x y : ℝ} (h : 1 - x ^ 2 - y ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => 4 / (1 - s ^ 2 - y ^ 2) ^ 2) (16 * x / (1 - x ^ 2 - y ^ 2) ^ 3) x := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 - y ^ 2) (-(2 * x)) x := by
    have := ((hasDerivAt_id x).pow 2).const_sub 1 |>.sub_const (y ^ 2)
    simpa using this
  have h2 := (h1.pow 2).inv (pow_ne_zero 2 h) |>.const_mul 4
  convert h2 using 1
  · ext s
    simp [div_eq_mul_inv]
  · simp only [Pi.pow_apply]
    field_simp
    ring

/-- The second partial derivative: `∂ₓ (16x/(1 - x² - y²)³) = 16/(1 - x² - y²)³
+ 96x²/(1 - x² - y²)⁴`. The derivatives in `y` are the same with the two letters exchanged. -/
theorem disc_factor_deriv2 {x y : ℝ} (h : 1 - x ^ 2 - y ^ 2 ≠ 0) :
    HasDerivAt (fun s : ℝ => 16 * s / (1 - s ^ 2 - y ^ 2) ^ 3)
      (16 / (1 - x ^ 2 - y ^ 2) ^ 3 + 96 * x ^ 2 / (1 - x ^ 2 - y ^ 2) ^ 4) x := by
  have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 - y ^ 2) (-(2 * x)) x := by
    have := ((hasDerivAt_id x).pow 2).const_sub 1 |>.sub_const (y ^ 2)
    simpa using this
  have h2 := ((hasDerivAt_id x).const_mul 16).div (h1.pow 3) (pow_ne_zero 3 h)
  convert h2 using 1
  · ext s
    simp
  · simp only [Pi.pow_apply, id, Nat.cast_ofNat, Nat.reduceSub]
    field_simp
    ring

/-! ## The angle with the absolute, and Escher's *Circle Limit III* -/

/-- **An equidistant meets the edge at the angle `ω` with `cos ω = κ`.** The equidistant at the
distance `d` from the line `x₁ = 0` (curvature `κ = tanh d`) is, on the half-plane, the ray from
`0` through the point `tanh d + i / cosh d` of the unit circle. -/
theorem half_equi_ray (d a : ℝ) :
    half ![cosh d * cosh a, sinh d, cosh d * sinh a]
      = ((exp a : ℝ) : ℂ) * ⟨tanh d, 1 / cosh d⟩ := by
  have hc : cosh d ≠ 0 := (cosh_pos d).ne'
  have he : exp (-a) ≠ 0 := (exp_pos _).ne'
  have hd : cosh d * cosh a - cosh d * sinh a = cosh d * exp (-a) := by
    rw [← cosh_sub_sinh a]; ring
  have hi : exp a * exp (-a) = 1 := by rw [← exp_add]; simp
  apply Complex.ext
  · simp only [half, Matrix.cons_val, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hd,
      tanh_eq_sinh_div_cosh]
    field_simp
    linear_combination (-sinh d) * hi
  · simp only [half, Matrix.cons_val, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hd]
    field_simp
    linear_combination (-1 : ℝ) * hi

/-- **The white curves of *Circle Limit III*.** Let a regular triangle with the angles `2a` and
a square with the angles `2(π/3 - a)` have equal sides `c`: `cosh (c/2) = 1/(2 sin a)
= 1/(√2 sin (π/3 - a))`. A curve that crosses a side at both ends under the angle `π/6 - a` has,
by the law of the tangent and the chord `sin β = κ tanh (c/2)`, the curvature
`κ² = (3√2 - 4)/8`; here `tanh² (c/2) = 1 - (2 sin a)²`. -/
theorem escher_curvature {a : ℝ} (h : 2 * sin a = √2 * sin (π / 3 - a)) :
    sin (π / 6 - a) ^ 2 = (3 * √2 - 4) / 8 * (1 - (2 * sin a) ^ 2) := by
  have hr2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hr3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h1 := sin_sq_add_cos_sq a
  rw [sin_sub, sin_pi_div_three, cos_pi_div_three] at h
  rw [sin_sub, sin_pi_div_six, cos_pi_div_six]
  have hS : (4 + √2) * sin a = √2 * √3 * cos a := by linear_combination 2 * h
  have hD : √2 * √3 * (1 / 2 * cos a - √3 / 2 * sin a) = (2 - √2) * sin a := by
    linear_combination (-1 / 2 : ℝ) * hS - (√2 * sin a / 2) * hr3
  have hT : (12 + 4 * √2) * sin a ^ 2 = 3 := by
    linear_combination 3 * h1 + (1 / 2 : ℝ) * (√3 ^ 2 * cos a ^ 2 - sin a ^ 2) * hr2
      + cos a ^ 2 * hr3 + (1 / 2 : ℝ) * ((4 + √2) * sin a + √2 * √3 * cos a) * hS
  have h6 : 6 * (1 / 2 * cos a - √3 / 2 * sin a) ^ 2 = (6 - 4 * √2) * sin a ^ 2 := by
    linear_combination
      (√2 * √3 * (1 / 2 * cos a - √3 / 2 * sin a) + (2 - √2) * sin a) * hD
        - (√3 ^ 2 * (1 / 2 * cos a - √3 / 2 * sin a) ^ 2 - sin a ^ 2) * hr2
        - 2 * (1 / 2 * cos a - √3 / 2 * sin a) ^ 2 * hr3
  linear_combination (1 / 6 : ℝ) * h6 + ((3 * √2 - 4) / 24) * hT - (sin a ^ 2 / 2) * hr2

/-- Coxeter's form of the same number: `κ = sinh (ln 2 / 4) = (2^{1/4} - 2^{-1/4})/2`. -/
theorem escher_sinh : sinh (log 2 / 4) ^ 2 = (3 * √2 - 4) / 8 := by
  have hr2 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hpos : (√2 : ℝ) ≠ 0 := by positivity
  have e1 : exp (log 2 / 2) = √2 := by rw [exp_half, exp_log (by norm_num)]
  have e2 : exp (-(log 2 / 2)) = (√2)⁻¹ := by rw [exp_neg, e1]
  have hc : cosh (log 2 / 2) = 3 * √2 / 4 := by
    rw [cosh_eq, e1, e2]
    field_simp
    linear_combination (-2 : ℝ) * hr2
  have h2 : cosh (log 2 / 2) = 2 * sinh (log 2 / 4) ^ 2 + 1 := by
    have h3 : log 2 / 2 = 2 * (log 2 / 4) := by ring
    rw [h3, cosh_two_mul, cosh_sq]
    ring
  linear_combination (1 / 2 : ℝ) * hc - (1 / 2 : ℝ) * h2

/-- The curvature itself: `κ = √((3√2 - 4)/8) = sinh (ln 2 / 4)`. -/
theorem escher_kappa : √((3 * √2 - 4) / 8) = sinh (log 2 / 4) := by
  rw [← escher_sinh]
  exact Real.sqrt_sq (sinh_nonneg_iff.mpr (div_nonneg (log_nonneg (by norm_num)) (by norm_num)))

/-! ## The cross-ratio (lesson `projective_geometry`) -/

/-- The cross-ratio of four numbers on a line. -/
noncomputable def crossRatio (a b c d : ℝ) : ℝ := (c - a) * (d - b) / ((c - b) * (d - a))

/-- A projective map `x ↦ (αx + β)/(γx + δ)` of the line keeps the cross-ratio. -/
theorem cross_ratio_invariant (α β γ δ a b c d : ℝ) (hdet : α * δ - β * γ ≠ 0)
    (ha : γ * a + δ ≠ 0) (hb : γ * b + δ ≠ 0) (hc : γ * c + δ ≠ 0) (hd : γ * d + δ ≠ 0)
    (hcb : c - b ≠ 0) (hda : d - a ≠ 0) :
    crossRatio ((α * a + β) / (γ * a + δ)) ((α * b + β) / (γ * b + δ))
        ((α * c + β) / (γ * c + δ)) ((α * d + β) / (γ * d + δ)) = crossRatio a b c d := by
  unfold crossRatio
  have e : ∀ x y : ℝ, γ * x + δ ≠ 0 → γ * y + δ ≠ 0 →
      (α * x + β) / (γ * x + δ) - (α * y + β) / (γ * y + δ)
        = (α * δ - β * γ) * (x - y) / ((γ * x + δ) * (γ * y + δ)) := by
    intro x y hx hy
    rw [div_sub_div _ _ hx hy]
    congr 1
    ring
  rw [e c a hc ha, e d b hd hb, e c b hc hb, e d a hd ha]
  field_simp

/-- Four equally spaced poles have the cross-ratio `4/3`, and so have their images
`1/3, 3/4, 1, 7/6` under `x ↦ (2x + 1)/(x + 3)`. -/
theorem cross_ratio_poles :
    crossRatio 0 1 2 3 = 4 / 3 ∧ crossRatio (1 / 3) (3 / 4) 1 (7 / 6) = 4 / 3 := by
  unfold crossRatio
  constructor <;> norm_num

/-- Klein's distance from the centre of the disc to the point `1/2` of a diameter with the ends
`-1` and `1`: the cross-ratio is `1/3`, the distance `(ln 3)/2`. -/
theorem klein_half :
    crossRatio (-1) 1 0 (1 / 2) = 1 / 3 ∧ 1 / 2 * |Real.log (1 / 3)| = Real.log 3 / 2 := by
  refine ⟨by unfold crossRatio; norm_num, ?_⟩
  have h : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
  rw [h, abs_neg, abs_of_pos (Real.log_pos (by norm_num))]
  ring

end Models
