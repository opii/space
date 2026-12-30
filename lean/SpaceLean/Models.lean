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
* **The length elements.** Near a point the distance over Euclid's distance on the map tends to
  `2/(1 - |z|²)` on the disc and to `1/Im w` on the half-plane (`disc_length_element`,
  `half_length_element`): both maps are conformal.
* **A mirror is an inversion.** The mirror `HyperbolicQuantum.lineMirror u` of the hyperboloid is,
  on Poincaré's disc, the inversion in the circle of centre `c = (u₁ + i u₂)/u₀` orthogonal to
  the unit circle; it multiplies `1 - |z|²` by `(|c|² - 1)/|z - c|²`. For `u₀ = 0` it is the
  reflection in a diameter (`disc_lineMirror_diameter`).
* **A matrix of determinant one is a motion.** With `X = !![x₀ + x₂, x₁; x₁, x₀ - x₂]`, whose
  determinant is `-⟪x, x⟫`, the map `X ↦ A X Aᵀ` keeps the product and the sheet; on the
  half-plane it is the Möbius map `w ↦ (a w + b)/(c w + d)`, the action of `SL(2, ℝ)` of Mathlib.
  The matrices `A` and `-A` give the same motion, `diag (e^{η/2}, e^{-η/2})` is the translation by
  `η`, and the rotation matrix of the angle `θ/2` is the rotation by `θ`.
* **Every motion is a matrix.** An isometry of Mathlib's half-plane is a matrix of determinant `1`
  or `-1` (`isometry_iff`), a mirror is a matrix of determinant `-1` and trace `0` (`mirror_iff`),
  and the products of two mirrors are the matrices of determinant `1` (`two_mirrors_iff`), each
  motion from exactly two of them (`same_motion_iff`).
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

/-! ## The lines through the centre, and the inversion of Mathlib -/

/-- **A diameter.** For `u₀ = 0` the line `u^⊥` goes through the centre of the disc, and its mirror
is the reflection `z ↦ -e² z̄` in the diameter perpendicular to `e = u₁ + i u₂`. -/
theorem disc_lineMirror_diameter {u x : Fin 3 → ℝ} (hu : mink u u = 1) (hu0 : u 0 = 0) :
    disc (lineMirror u x)
      = -(⟨u 1, u 2⟩ : ℂ) ^ 2 * (starRingEnd ℂ) (disc x) := by
  have hu' : u 1 * u 1 + u 2 * u 2 = 1 := by simpa [mink, hu0] using hu
  apply Complex.ext
  · simp only [disc, lineMirror, mink, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu0, pow_two,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, mul_zero, sub_zero]
    linear_combination (-(x 1 / (1 + x 0))) * hu'
  · simp only [disc, lineMirror, mink, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hu0, pow_two,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, mul_zero, sub_zero]
    linear_combination (-(x 2 / (1 + x 0))) * hu'

/-- The mirror of the disc is the inversion of Mathlib in the circle with the centre `c` and the
radius `√(|c|² - 1)`. -/
theorem discMirror_eq_inversion {c : ℂ} (hc : 1 ≤ Complex.normSq c) (z : ℂ) :
    discMirror c z = EuclideanGeometry.inversion c √(Complex.normSq c - 1) z := by
  rw [EuclideanGeometry.inversion, discMirror, div_pow, Real.sq_sqrt (by linarith),
    Complex.dist_eq, Complex.sq_norm]
  simp only [vadd_eq_add, vsub_eq_sub, Complex.real_smul]
  ring

/-- The centre `c = (u₁ + i u₂)/u₀` lies outside the unit disc: `|c|² - 1 = 1/u₀²`. -/
theorem normSq_centre {u : Fin 3 → ℝ} (hu : mink u u = 1) (hu0 : u 0 ≠ 0) :
    Complex.normSq ⟨u 1 / u 0, u 2 / u 0⟩ = 1 + 1 / u 0 ^ 2 := by
  have hu' := hu
  simp only [mink] at hu'
  simp only [Complex.normSq_mk]
  field_simp
  linear_combination hu'

/-- **Orthogonal to the absolute.** At a common point `p` of the unit circle and of the circle with
the centre `c` and the radius `√(|c|² - 1)` the two radii are perpendicular. -/
theorem absolute_orthogonal {c p : ℂ} (hp : Complex.normSq p = 1)
    (hc : Complex.normSq (p - c) = Complex.normSq c - 1) : inner ℝ p (p - c) = 0 := by
  rw [Complex.inner]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im] at *
  linear_combination (1 / 2 : ℝ) * hp + (1 / 2 : ℝ) * hc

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

/-! ## The length elements of Poincaré's two maps -/

section LengthElement
open Filter Topology

/-- The point of the sheet over a point `z` of Poincaré's disc. -/
noncomputable def ofDisc (z : ℂ) : Fin 3 → ℝ :=
  ![(1 + Complex.normSq z) / (1 - Complex.normSq z), 2 * z.re / (1 - Complex.normSq z),
    2 * z.im / (1 - Complex.normSq z)]

/-- `ofDisc` is the inverse of the map `disc`: Poincaré's disc is the whole sheet. -/
theorem ofDisc_spec {z : ℂ} (hz : ‖z‖ < 1) : OnSheet (ofDisc z) ∧ disc (ofDisc z) = z := by
  have h1 : 0 < 1 - Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
  have h0 := h1.ne'
  have h2 : 1 + (1 + Complex.normSq z) / (1 - Complex.normSq z) = 2 / (1 - Complex.normSq z) := by
    field_simp; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [mink, ofDisc, Matrix.cons_val]
    field_simp
    simp only [Complex.normSq_apply]
    ring
  · simp only [ofDisc, Matrix.cons_val]
    exact div_pos (by linarith [Complex.normSq_nonneg z]) h1
  · apply Complex.ext
    · simp only [disc, ofDisc, Matrix.cons_val, h2]
      field_simp
    · simp only [disc, ofDisc, Matrix.cons_val, h2]
      field_simp

/-- `arsinh s / s → 1` as `s → 0`. -/
private theorem tendsto_arsinh_div :
    Tendsto (fun s : ℝ => arsinh s / s) (𝓝[≠] 0) (𝓝 1) := by
  have h : HasDerivAt arsinh 1 0 := by simpa using hasDerivAt_arsinh 0
  refine (hasDerivAt_iff_tendsto_slope.mp h).congr fun s => ?_
  simp [slope_def_field]

/-- If `r → 0` and `m → a ≠ 0`, then `2 arsinh (r m) / r → 2 a`. -/
private theorem tendsto_length {α : Type*} {l : Filter α} {r m : α → ℝ} {a : ℝ}
    (hr : Tendsto r l (𝓝[≠] 0)) (hm : Tendsto m l (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun x => 2 * arsinh (r x * m x) / r x) l (𝓝 (2 * a)) := by
  have hr0 : ∀ᶠ x in l, r x ≠ 0 := hr.eventually self_mem_nhdsWithin
  have hm0 : ∀ᶠ x in l, m x ≠ 0 := hm.eventually_ne ha
  have h1 : Tendsto (fun x => r x * m x) l (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (hr.mono_right nhdsWithin_le_nhds).mul hm
    · filter_upwards [hr0, hm0] with x h h' using mul_ne_zero h h'
  have h2 := (tendsto_arsinh_div.comp h1).mul (hm.const_mul 2)
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [hr0, hm0] with x h h'
  simp only [Function.comp_apply]
  field_simp

/-- **`ds = |dw| / Im w` on the half-plane**: the hyperbolic distance over Euclid's distance on the
map tends to `1 / Im τ` when `w` comes to `τ`, from every side. -/
theorem half_length_element (τ : UpperHalfPlane) :
    Tendsto (fun w : UpperHalfPlane => dist w τ / ‖(w : ℂ) - τ‖) (𝓝[≠] τ) (𝓝 (1 / τ.im)) := by
  have hr : Tendsto (fun w : UpperHalfPlane => ‖(w : ℂ) - τ‖) (𝓝[≠] τ) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun w : UpperHalfPlane => ‖(w : ℂ) - τ‖) τ :=
        (UpperHalfPlane.continuous_coe.sub continuous_const).norm.continuousAt
      simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa [sub_eq_zero] using hw
  have hm : Tendsto (fun w : UpperHalfPlane => (2 * √(w.im * τ.im))⁻¹) (𝓝[≠] τ)
      (𝓝 (2 * √(τ.im * τ.im))⁻¹) := by
    have : ContinuousAt (fun w : UpperHalfPlane => (2 * √(w.im * τ.im))⁻¹) τ := by
      refine ContinuousAt.inv₀ ?_ ?_
      · exact (continuous_const.mul
          (UpperHalfPlane.continuous_im.mul continuous_const).sqrt).continuousAt
      · exact (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos τ.im_pos τ.im_pos))).ne'
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : (2 * √(τ.im * τ.im))⁻¹ ≠ 0 := by
    have := Real.sqrt_pos.mpr (mul_pos τ.im_pos τ.im_pos)
    positivity
  have h := tendsto_length hr hm h0
  rw [Real.sqrt_mul_self τ.im_pos.le] at h
  convert h using 2 with w
  · rw [UpperHalfPlane.dist_eq, Complex.dist_eq, div_eq_mul_inv (‖_‖)]
  · have := τ.im_pos.ne'
    field_simp

/-- **`ds = 2 |dz| / (1 - |z|²)` on Poincaré's disc**: the distance on the sheet over Euclid's
distance on the map tends to `2 / (1 - |z|²)` when `w` comes to `z`, from every side. -/
theorem disc_length_element {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun w => arcosh (-mink (ofDisc w) (ofDisc z)) / ‖w - z‖) (𝓝[≠] z)
      (𝓝 (2 / (1 - ‖z‖ ^ 2))) := by
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hr : Tendsto (fun w : ℂ => ‖w - z‖) (𝓝[≠] z) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : ContinuousAt (fun w : ℂ => ‖w - z‖) z := by fun_prop
      simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      simpa [sub_eq_zero] using hw
  have h0 : (√((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (mul_pos hz1 hz1)).ne'
  have hm : Tendsto (fun w : ℂ => (√((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)))⁻¹) (𝓝[≠] z)
      (𝓝 (√((1 - ‖z‖ ^ 2) * (1 - ‖z‖ ^ 2)))⁻¹) := by
    have : ContinuousAt (fun w : ℂ => (√((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2)))⁻¹) z :=
      ContinuousAt.inv₀ (by fun_prop) (Real.sqrt_pos.mpr (mul_pos hz1 hz1)).ne'
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  have h := tendsto_length hr hm h0
  rw [Real.sqrt_mul_self hz1.le, ← div_eq_mul_inv] at h
  refine h.congr' ?_
  have hw : ∀ᶠ w : ℂ in 𝓝[≠] z, ‖w‖ < 1 :=
    nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually_lt continuousAt_const hz)
  filter_upwards [hw] with w hw
  have hw1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hP := mul_pos hw1 hz1
  have hs := Real.sq_sqrt hP.le
  have hs0 := Real.sqrt_pos.mpr hP
  congr 1
  rw [← disc_dist (ofDisc_spec hw).1 (ofDisc_spec hz).1, (ofDisc_spec hw).2, (ofDisc_spec hz).2]
  set S := √((1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2))
  have hn : 0 ≤ ‖w - z‖ * S⁻¹ := mul_nonneg (norm_nonneg _) (inv_nonneg.mpr hs0.le)
  rw [show (1 : ℝ) + 2 * Complex.normSq (w - z)
      / ((1 - Complex.normSq w) * (1 - Complex.normSq z)) = cosh (2 * arsinh (‖w - z‖ * S⁻¹)) by
    rw [cosh_two_mul, cosh_sq, sinh_arsinh, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, ← hs]
    field_simp
    ring]
  exact (arcosh_cosh (mul_nonneg two_pos.le (arsinh_nonneg_iff.mpr hn))).symm

end LengthElement

/-! ## The two radii -/

private theorem tanh_nonneg_of {t : ℝ} (h : 0 ≤ t) : 0 ≤ tanh t := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_nonneg (sinh_nonneg_iff.mpr h) (cosh_pos t).le

/-- The centre `(1, 0, 0)` of the sheet. -/
theorem onSheet_base : OnSheet ![1, 0, 0] := by constructor <;> simp [mink]

/-- **The two radii.** A point of the sheet at the distance `d` from `(1, 0, 0)` lies at Euclid's
radius `tanh (d/2)` on Poincaré's disc and `tanh d` on Klein's. -/
theorem radii {x : Fin 3 → ℝ} (hx : OnSheet x) :
    ‖disc x‖ = tanh (dist (toHalf ![1, 0, 0] onSheet_base) (toHalf x hx) / 2) ∧
      ‖klein x‖ = tanh (dist (toHalf ![1, 0, 0] onSheet_base) (toHalf x hx)) := by
  have hd := cosh_dist_toHalf onSheet_base hx
  set d := dist (toHalf ![1, 0, 0] onSheet_base) (toHalf x hx)
  have hd0 : 0 ≤ d := dist_nonneg
  have hx0 : cosh d = x 0 := by rw [hd]; simp [mink]
  have hs := cosh_sq d
  have h1 : (1 + x 0) ≠ 0 := by linarith [hx.2]
  constructor
  · refine (sq_eq_sq₀ (norm_nonneg _) (tanh_nonneg_of (by linarith))).mp ?_
    rw [← Complex.normSq_eq_norm_sq, tanh_half, hx0]
    have h2 := disc_factor hx
    have h3 : Complex.normSq (disc x) = 1 - 2 / (1 + x 0) := by linarith
    rw [h3]
    field_simp
    rw [← hx0]
    linear_combination hs
  · refine (sq_eq_sq₀ (norm_nonneg _) (tanh_nonneg_of hd0)).mp ?_
    rw [← Complex.normSq_eq_norm_sq, tanh_eq_sinh_div_cosh, hx0]
    have h2 := klein_factor hx
    have h3 : Complex.normSq (klein x) = 1 - 1 / x 0 ^ 2 := by linarith
    have h4 : x 0 ≠ 0 := hx.2.ne'
    rw [h3]
    field_simp
    rw [← hx0]
    linear_combination hs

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

/-! ## Every motion is a matrix, and two mirrors

Mathlib's half-plane is a metric space on which `SL(2, ℝ)` acts by isometries. Here is the converse:
every isometry is a matrix of determinant `1` or `-1`; the mirrors, told by distances alone, are the
matrices of determinant `-1` and trace `0`; the products of two mirrors are exactly the matrices of
determinant `1`, and two of these are the same motion only if they are equal up to the sign. -/

/-- The point `t i` of the imaginary axis. -/
private noncomputable def axis (t : ℝ) (ht : 0 < t) : UpperHalfPlane := UpperHalfPlane.mk ⟨0, t⟩ ht

private lemma form (z w : UpperHalfPlane) :
    2 * z.im * w.im * (cosh (dist z w) - 1) =
      (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 := by
  have hz := z.im_pos
  have hw := w.im_pos
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  field_simp
  simp

private lemma axis_re (t : ℝ) (ht : 0 < t) : (axis t ht).re = 0 := rfl
private lemma axis_im (t : ℝ) (ht : 0 < t) : (axis t ht).im = t := rfl

/-- An isometry that keeps `i` and `2i` keeps the height of every point, and
its distance from the axis. -/
private lemma two_fixed {f : UpperHalfPlane → UpperHalfPlane} (hf : Isometry f)
    (h1 : f (axis 1 one_pos) = axis 1 one_pos)
    (h2 : f (axis 2 two_pos) = axis 2 two_pos) (z : UpperHalfPlane) :
    (f z).im = z.im ∧ (f z).re ^ 2 = z.re ^ 2 := by
  have hz := z.im_pos
  have hw := (f z).im_pos
  have a1 := form z (axis 1 one_pos)
  have b1 := form (f z) (axis 1 one_pos)
  have a2 := form z (axis 2 two_pos)
  have b2 := form (f z) (axis 2 two_pos)
  have d1 : dist (f z) (axis 1 one_pos) = dist z (axis 1 one_pos) := by
    conv_lhs => rw [← h1]
    exact hf.dist_eq _ _
  have d2 : dist (f z) (axis 2 two_pos) = dist z (axis 2 two_pos) := by
    conv_lhs => rw [← h2]
    exact hf.dist_eq _ _
  rw [d1] at b1
  rw [d2] at b2
  rw [axis_re, axis_im] at a1 b1 a2 b2
  set r := cosh (dist z (axis 1 one_pos)) - 1
  set s := cosh (dist z (axis 2 two_pos)) - 1
  set x := z.re
  set y := z.im
  set u := (f z).re
  set v := (f z).im
  have e1 : 3 = y * (4 * s + 4 - (2 * r + 2)) := by linarith
  have e2 : 3 = v * (4 * s + 4 - (2 * r + 2)) := by linarith
  have hne : 4 * s + 4 - (2 * r + 2) ≠ 0 := by
    rintro h
    rw [h, mul_zero] at e1
    norm_num at e1
  have hv : v = y := mul_right_cancel₀ hne (e2.symm.trans e1)
  refine ⟨hv, ?_⟩
  rw [hv] at b1
  linarith

/-- An isometry that keeps `i` and `2i` is the identity or the mirror in the
imaginary axis. -/
private theorem identity_or_mirror {f : UpperHalfPlane → UpperHalfPlane} (hf : Isometry f)
    (h1 : f (axis 1 one_pos) = axis 1 one_pos)
    (h2 : f (axis 2 two_pos) = axis 2 two_pos) :
    (∀ z, f z = z) ∨ ∀ z, f z = UpperHalfPlane.J • z := by
  have hJre : ∀ z : UpperHalfPlane, (UpperHalfPlane.J • z).re = -z.re := fun z => by
    have := congrArg Complex.re (UpperHalfPlane.coe_J_smul z)
    simpa using this
  have hJim : ∀ z : UpperHalfPlane, (UpperHalfPlane.J • z).im = z.im := fun z => by
    have := congrArg Complex.im (UpperHalfPlane.coe_J_smul z)
    simpa using this
  have key := two_fixed hf h1 h2
  -- the test point `1 + i`
  let p : UpperHalfPlane := UpperHalfPlane.mk ⟨1, 1⟩ one_pos
  have pre : p.re = 1 := rfl
  have pim : p.im = 1 := rfl
  have hp := key p
  have hsq : (f p).re = 1 ∨ (f p).re = -1 := by
    have := hp.2
    rw [pre, one_pow] at this
    exact sq_eq_one_iff.mp this
  -- the distance to `p` tells `z` from its mirror image
  have tell : ∀ z : UpperHalfPlane, ∀ e : ℝ, (f p).re = e → e ^ 2 = 1 →
      (f z).re = e * z.re := by
    intro z e he h1e
    have a := form z p
    have b := form (f z) (f p)
    rw [hf.dist_eq, (key z).1, (key p).1, he] at b
    rw [pre] at a
    have hz := (key z).2
    have : z.re * 1 = (f z).re * e := by nlinarith
    calc (f z).re = (f z).re * e ^ 2 := by rw [h1e, mul_one]
      _ = e * ((f z).re * e) := by ring
      _ = e * z.re := by rw [← this, mul_one]
  rcases hsq with h | h
  · left
    intro z
    exact UpperHalfPlane.ext (Complex.ext
      (by simpa using tell z 1 h (by norm_num)) (key z).1)
  · right
    intro z
    refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
    · change (f z).re = (UpperHalfPlane.J • z).re
      rw [tell z (-1) h (by norm_num), hJre z, neg_one_mul]
    · exact (key z).1.trans (hJim z).symm

/-- Every point at the distance of `2i` from `i` is the image of `2i` under a
rotation about `i`. -/
private lemma rotate (w : UpperHalfPlane) (h : dist w (axis 1 one_pos) =
    dist (axis 2 two_pos) (axis 1 one_pos)) :
    ∃ k : SpecialLinearGroup (Fin 2) ℝ, k • axis 1 one_pos = axis 1 one_pos ∧
      k • axis 2 two_pos = w := by
  have hw := w.im_pos
  have a := form w (axis 1 one_pos)
  have b := form (axis 2 two_pos) (axis 1 one_pos)
  rw [h] at a
  rw [axis_re, axis_im, axis_re, axis_im] at b
  rw [axis_re, axis_im] at a
  set u := w.re with hu
  set v := w.im with hv
  have hr : cosh (dist (axis 2 two_pos) (axis 1 one_pos)) - 1 = 1 / 4 := by
    linarith
  rw [hr] at a
  -- `u² + v² + 1 = 5v/2`
  have e : u ^ 2 + v ^ 2 + 1 = 5 / 2 * v := by linarith
  set α := 2 / 3 * ((u ^ 2 + v ^ 2) / v - 1 / 2) with hα
  set β := 2 / 3 * (1 / v - 1 / 2) with hβ
  set γ := 2 / 3 * (u / v) with hγ
  have hsum : α + β = 1 := by
    rw [hα, hβ]
    field_simp
    linarith
  have hprod : α * β = γ ^ 2 := by
    rw [hα, hβ, hγ]
    field_simp
    nlinarith
  have hαβ : 0 ≤ α ∧ 0 ≤ β := by
    constructor <;> nlinarith [sq_nonneg γ, sq_nonneg (α - β)]
  obtain ⟨c, s, hc, hs, hcs⟩ : ∃ c s : ℝ, c ^ 2 = α ∧ s ^ 2 = β ∧
      c * s = γ := by
    have hroot : √α * √β = |γ| := by
      rw [← Real.sqrt_mul hαβ.1, hprod, Real.sqrt_sq_eq_abs]
    rcases le_total 0 γ with hg | hg
    · exact ⟨√α, √β, Real.sq_sqrt hαβ.1, Real.sq_sqrt hαβ.2, by
        rw [hroot, abs_of_nonneg hg]⟩
    · exact ⟨√α, -√β, Real.sq_sqrt hαβ.1, by
        rw [neg_sq, Real.sq_sqrt hαβ.2], by
        rw [mul_neg, hroot, abs_of_nonpos hg, neg_neg]⟩
  let k : SpecialLinearGroup (Fin 2) ℝ := ⟨!![c, -s; s, c], by
    rw [Matrix.det_fin_two_of]; nlinarith⟩
  have k00 : k 0 0 = c := rfl
  have k01 : k 0 1 = -s := rfl
  have k10 : k 1 0 = s := rfl
  have k11 : k 1 1 = c := rfl
  have hcs1 : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs, hsum]
  have h1 : s ^ 2 * v = 2 / 3 - v / 3 := by
    rw [hs, hβ]; field_simp
  have h2 : c * s * v = 2 / 3 * u := by
    rw [hcs, hγ]; field_simp
  have h3 : c ^ 2 * v = 2 / 3 * (u ^ 2 + v ^ 2) - v / 3 := by
    rw [hc, hα]; field_simp
  refine ⟨k, UpperHalfPlane.ext ?_, UpperHalfPlane.ext ?_⟩
  · rw [UpperHalfPlane.coe_specialLinearGroup_apply, k00, k01, k10, k11]
    have hne : ((algebraMap ℝ ℝ s : ℝ) : ℂ) * (axis 1 one_pos : UpperHalfPlane) +
        ((algebraMap ℝ ℝ c : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have r0 := congrArg Complex.re h0
      have i0 := congrArg Complex.im h0
      simp [axis] at r0 i0
      rw [r0, i0] at hcs1
      norm_num at hcs1
    rw [div_eq_iff hne]
    apply Complex.ext <;> simp [axis]
  · rw [UpperHalfPlane.coe_specialLinearGroup_apply, k00, k01, k10, k11]
    have hne : ((algebraMap ℝ ℝ s : ℝ) : ℂ) * (axis 2 two_pos : UpperHalfPlane) +
        ((algebraMap ℝ ℝ c : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have r0 := congrArg Complex.re h0
      have i0 := congrArg Complex.im h0
      simp [axis] at r0 i0
      rw [r0, i0] at hcs1
      norm_num at hcs1
    rw [div_eq_iff hne]
    have hv0 : v ≠ 0 := hw.ne'
    have hu2 : u ^ 2 = 5 / 2 * v - 1 - v ^ 2 := by linarith
    have hc' : c ^ 2 = 4 / 3 - 2 / (3 * v) := by
      rw [hc, hα, hu2]; field_simp; ring
    have hs' : s ^ 2 = 2 / (3 * v) - 1 / 3 := by
      rw [hs, hβ]; field_simp
    have hcs' : c * s = 2 * u / (3 * v) := by
      rw [hcs, hγ]; field_simp
    have zero : ∀ X : ℝ, c * X = 0 → s * X = 0 → X = 0 := fun X p q => by
      have e' : (c ^ 2 + s ^ 2) * X = c * (c * X) + s * (s * X) := by ring
      rw [hcs1, p, q] at e'; linarith
    apply Complex.ext
    · simp only [axis]
      have h0 := zero (u * c - v * (s * 2) + s)
        (by
          have e' : c * (u * c - v * (s * 2) + s) =
              u * c ^ 2 - 2 * v * (c * s) + c * s := by ring
          rw [e', hc', hcs']; field_simp; ring)
        (by
          have e' : s * (u * c - v * (s * 2) + s) =
              u * (c * s) - 2 * v * s ^ 2 + s ^ 2 := by ring
          rw [e', hs', hcs']; field_simp; rw [hu2]; ring)
      simp
      rw [← hu, ← hv]; linarith
    · simp only [axis]
      have h0 := zero (u * (s * 2) + v * c - c * 2)
        (by
          have e' : c * (u * (s * 2) + v * c - c * 2) =
              2 * u * (c * s) + v * c ^ 2 - 2 * c ^ 2 := by ring
          rw [e', hc', hcs']; field_simp; rw [hu2]; ring)
        (by
          have e' : s * (u * (s * 2) + v * c - c * 2) =
              2 * u * s ^ 2 + v * (c * s) - 2 * (c * s) := by ring
          rw [e', hs', hcs']; field_simp; ring)
      simp
      rw [← hu, ← hv]; linarith

/-! ### Matrices of determinant `1` and `-1` -/

/-- The action of a matrix of determinant one. -/
private lemma coe_pos {g : GL (Fin 2) ℝ} (h : g.val.det = 1) (z : UpperHalfPlane) :
    (↑(g • z) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by change 0 < g.val.det; rw [h]; exact one_pos)]
  rfl

/-- The action of a matrix of determinant minus one: the conjugate number is put in. -/
private lemma coe_neg {g : GL (Fin 2) ℝ} (h : g.val.det = -1) (z : UpperHalfPlane) :
    (↑(g • z) : ℂ) = ((g 0 0 : ℂ) * (starRingEnd ℂ) z + g 0 1) /
      ((g 1 0 : ℂ) * (starRingEnd ℂ) z + g 1 1) := by
  have hn : ¬ 0 < g.det.val := by
    change ¬ 0 < g.val.det
    rw [h]; norm_num
  rw [UpperHalfPlane.coe_smul, UpperHalfPlane.σ, ite_eq_right hn]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom]

/-- Mathlib's mirror `UpperHalfPlane.J` keeps distances. -/
private lemma isometry_J : Isometry (fun z : UpperHalfPlane => UpperHalfPlane.J • z) := by
  refine Isometry.of_dist_eq fun z w => ?_
  have hz : (UpperHalfPlane.J • z).im = z.im := by
    have := congrArg Complex.im (UpperHalfPlane.coe_J_smul z)
    simpa using this
  have hw : (UpperHalfPlane.J • w).im = w.im := by
    have := congrArg Complex.im (UpperHalfPlane.coe_J_smul w)
    simpa using this
  rw [UpperHalfPlane.dist_eq, UpperHalfPlane.dist_eq, hz, hw, UpperHalfPlane.coe_J_smul,
    UpperHalfPlane.coe_J_smul, dist_neg_neg, Complex.dist_conj_conj]

/-- A matrix of determinant one as an element of `SL(2, ℝ)`. -/
private def sl (g : GL (Fin 2) ℝ) (h : g.val.det = 1) : SpecialLinearGroup (Fin 2) ℝ := ⟨g.val, h⟩

private lemma sl_smul {g : GL (Fin 2) ℝ} (h : g.val.det = 1) (z : UpperHalfPlane) :
    sl g h • z = g • z := by
  refine UpperHalfPlane.ext ?_
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_pos h]
  rfl

private lemma toGL_smul (g : SpecialLinearGroup (Fin 2) ℝ) (z : UpperHalfPlane) :
    (SpecialLinearGroup.toGL g) • z = g • z := by
  refine UpperHalfPlane.ext ?_
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_pos (g := SpecialLinearGroup.toGL g) g.2]
  rfl

private lemma isometry_pos {g : GL (Fin 2) ℝ} (h : g.val.det = 1) :
    Isometry (fun z : UpperHalfPlane => g • z) := by
  have := isometry_smul UpperHalfPlane (sl g h)
  simpa only [sl_smul h] using this

private lemma isometry_neg {g : GL (Fin 2) ℝ} (h : g.val.det = -1) :
    Isometry (fun z : UpperHalfPlane => g • z) := by
  have hd : (g * UpperHalfPlane.J).val.det = 1 := by
    rw [Units.val_mul, Matrix.det_mul, h, UpperHalfPlane.val_J, Matrix.det_fin_two_of]
    norm_num
  have hJ : UpperHalfPlane.J * UpperHalfPlane.J = 1 := by rw [← sq, UpperHalfPlane.J_sq]
  have : (fun z : UpperHalfPlane => g • z)
      = (fun z => (g * UpperHalfPlane.J) • z) ∘ fun z => UpperHalfPlane.J • z := by
    funext z
    change g • z = (g * UpperHalfPlane.J) • (UpperHalfPlane.J • z)
    rw [← mul_smul, mul_assoc, hJ, mul_one]
  rw [this]
  exact (isometry_pos hd).comp isometry_J

/-- **The isometries of the half-plane are matrices.** A map of the hyperbolic
plane keeps all distances exactly when it is the action of a real matrix of
determinant `1` or `-1`: `z ↦ (a z + b)/(c z + d)` in the first case, and the
same with the conjugate of `z` in the second. -/
theorem isometry_iff {f : UpperHalfPlane → UpperHalfPlane} : Isometry f ↔
    ∃ g : GL (Fin 2) ℝ, (g.val.det = 1 ∨ g.val.det = -1) ∧ ∀ z, f z = g • z := by
  constructor
  · intro hf
    -- bring the images of `i` and `2i` back
    set i := axis 1 one_pos with hi
    set j := axis 2 two_pos with hj
    set a := (f i).toSL2R with ha
    have hai : a • i = f i := by
      have h1 : i = UpperHalfPlane.I := UpperHalfPlane.ext rfl
      have := UpperHalfPlane.toSL2R_smul_I (f i)
      rw [← ha] at this
      rw [h1]
      rw [h1] at this
      exact this
    have d1 : dist (a⁻¹ • f j) i = dist j i := by
      rw [show i = a⁻¹ • f i from (inv_smul_eq_iff.mpr hai.symm).symm]
      rw [dist_smul, hf.dist_eq]
      rw [inv_smul_eq_iff.mpr hai.symm]
    obtain ⟨k, hk1, hk2⟩ := rotate _ d1
    have hF : Isometry (fun z => (a * k)⁻¹ • f z) :=
      (isometry_smul UpperHalfPlane (a * k)⁻¹).comp hf
    have F1 : (a * k)⁻¹ • f i = i := by
      rw [inv_smul_eq_iff, mul_smul, hk1, hai]
    have F2 : (a * k)⁻¹ • f j = j := by
      rw [inv_smul_eq_iff, mul_smul, hk2, smul_inv_smul]
    rcases identity_or_mirror hF F1 F2 with h | h
    · refine ⟨SpecialLinearGroup.toGL (a * k), Or.inl (a * k).2, fun z => ?_⟩
      rw [toGL_smul]
      exact inv_smul_eq_iff.mp (h z)
    · refine ⟨SpecialLinearGroup.toGL (a * k) * UpperHalfPlane.J, Or.inr ?_, fun z => ?_⟩
      · rw [Units.val_mul, Matrix.det_mul, UpperHalfPlane.val_J, Matrix.det_fin_two_of]
        have : (SpecialLinearGroup.toGL (a * k)).val.det = 1 := (a * k).2
        rw [this]; norm_num
      · rw [mul_smul, toGL_smul]
        exact inv_smul_eq_iff.mp (h z)
  · rintro ⟨g, h | h, hg⟩
    · exact (funext hg : f = fun z => g • z) ▸ isometry_pos h
    · exact (funext hg : f = fun z => g • z) ▸ isometry_neg h

/-! ### Mirrors, and motions as two mirrors -/

/-- A fixed point of a matrix of determinant one. -/
private lemma fixed_pos {g : GL (Fin 2) ℝ} (h : g.val.det = 1) (z : UpperHalfPlane) :
    g • z = z ↔ 2 * g 1 0 * z.re + (g 1 1 - g 0 0) = 0 ∧
      g 1 0 * (z.re ^ 2 + z.im ^ 2) + g 0 1 = 0 := by
  have hy := z.im_pos
  have hne : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := UpperHalfPlane.denom_ne_zero g z
  rw [UpperHalfPlane.ext_iff, coe_pos h, div_eq_iff hne, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  constructor
  · rintro ⟨h1, h2⟩
    have e : 2 * g 1 0 * z.re + (g 1 1 - g 0 0) = 0 := by
      have : z.im * (2 * g 1 0 * z.re + (g 1 1 - g 0 0)) = 0 := by
        linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left hy.ne'
    exact ⟨e, by linear_combination h1 + z.re * e⟩
  · rintro ⟨e, e'⟩
    constructor
    · linear_combination e' - z.re * e
    · linear_combination -z.im * e

/-- A fixed point of a matrix of determinant minus one: the trace is zero. -/
private lemma fixed_neg {g : GL (Fin 2) ℝ} (h : g.val.det = -1) (z : UpperHalfPlane) :
    g • z = z ↔ g 0 0 + g 1 1 = 0 ∧
      2 * g 0 0 * z.re + g 0 1 - g 1 0 * (z.re ^ 2 + z.im ^ 2) = 0 := by
  have hy := z.im_pos
  have hne : (g 1 0 : ℂ) * (starRingEnd ℂ) z + g 1 1 ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero g z
    intro h0
    apply this
    have h1 := congrArg (starRingEnd ℂ) h0
    simpa [UpperHalfPlane.denom] using h1
  rw [UpperHalfPlane.ext_iff, coe_neg h, div_eq_iff hne, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    Complex.conj_re, Complex.conj_im]
  constructor
  · rintro ⟨h1, h2⟩
    have e : g 0 0 + g 1 1 = 0 := by
      have : z.im * (g 0 0 + g 1 1) = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left hy.ne'
    exact ⟨e, by linear_combination h1 + z.re * e⟩
  · rintro ⟨e, e'⟩
    constructor
    · linear_combination e' - z.re * e
    · linear_combination -z.im * e

/-- A matrix of determinant one that keeps two different points keeps all. -/
private lemma fixed_all {g : GL (Fin 2) ℝ} (h : g.val.det = 1) {p q : UpperHalfPlane}
    (hpq : p ≠ q) (hp : g • p = p) (hq : g • q = q) (z : UpperHalfPlane) : g • z = z := by
  obtain ⟨p1, p2⟩ := (fixed_pos h p).mp hp
  obtain ⟨q1, q2⟩ := (fixed_pos h q).mp hq
  have hc : g 1 0 = 0 := by
    by_contra hc
    apply hpq
    have ex : p.re = q.re := by
      have : g 1 0 * (p.re - q.re) = 0 := by linear_combination (p1 - q1) / 2
      linarith [(mul_eq_zero.mp this).resolve_left hc]
    have ey : p.im ^ 2 = q.im ^ 2 := by
      have : g 1 0 * (p.im ^ 2 - q.im ^ 2) = 0 := by
        rw [ex] at p2
        linear_combination p2 - q2
      linarith [(mul_eq_zero.mp this).resolve_left hc]
    have ey' : p.im = q.im :=
      (pow_left_inj₀ p.im_pos.le q.im_pos.le two_ne_zero).mp ey
    exact UpperHalfPlane.ext (Complex.ext ex ey')
  rw [fixed_pos h]
  rw [hc] at p1 p2 ⊢
  exact ⟨by linarith, by linarith⟩

/-- **A mirror, told by distances alone**: an isometry of the hyperbolic plane
that is not the identity and keeps two different points. -/
def IsMirror (m : UpperHalfPlane → UpperHalfPlane) : Prop :=
  Isometry m ∧ (∃ z, m z ≠ z) ∧ ∃ p q : UpperHalfPlane, p ≠ q ∧ m p = p ∧ m q = q

/-- **Mirrors are the matrices of determinant `-1` and trace `0`.** -/
theorem mirror_iff {m : UpperHalfPlane → UpperHalfPlane} : IsMirror m ↔
    ∃ g : GL (Fin 2) ℝ, g.val.det = -1 ∧ g.val.trace = 0 ∧ ∀ z, m z = g • z := by
  constructor
  · rintro ⟨hm, ⟨z, hz⟩, p, q, hpq, hp, hq⟩
    obtain ⟨g, h | h, hg⟩ := isometry_iff.mp hm
    · rw [hg] at hp hq hz
      exact absurd (fixed_all h hpq hp hq z) hz
    · refine ⟨g, h, ?_, hg⟩
      rw [hg] at hp
      rw [Matrix.trace_fin_two]
      exact ((fixed_neg h p).mp hp).1
  · rintro ⟨g, h, ht, hg⟩
    rw [Matrix.trace_fin_two] at ht
    change g 0 0 + g 1 1 = 0 at ht
    have hd : g 0 0 ^ 2 + g 0 1 * g 1 0 = 1 := by
      have h' := h
      rw [Matrix.det_fin_two] at h'
      change g 0 0 * g 1 1 - g 0 1 * g 1 0 = -1 at h'
      linear_combination -h' + g 0 0 * ht
    refine ⟨isometry_iff.mpr ⟨g, Or.inr h, hg⟩, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      have at' : ∀ z : UpperHalfPlane,
          2 * g 0 0 * z.re + g 0 1 - g 1 0 * (z.re ^ 2 + z.im ^ 2) = 0 :=
        fun z => ((fixed_neg h z).mp ((hg z).symm.trans (hall z))).2
      have e1 := at' (UpperHalfPlane.mk ⟨0, 1⟩ one_pos)
      have e2 := at' (UpperHalfPlane.mk ⟨0, 2⟩ two_pos)
      have e3 := at' (UpperHalfPlane.mk ⟨1, 1⟩ one_pos)
      change 2 * g 0 0 * 0 + g 0 1 - g 1 0 * (0 ^ 2 + 1 ^ 2) = 0 at e1
      change 2 * g 0 0 * 0 + g 0 1 - g 1 0 * (0 ^ 2 + 2 ^ 2) = 0 at e2
      change 2 * g 0 0 * 1 + g 0 1 - g 1 0 * (1 ^ 2 + 1 ^ 2) = 0 at e3
      have c0 : g 1 0 = 0 := by linarith
      have b0 : g 0 1 = 0 := by linarith
      have a0 : g 0 0 = 0 := by linarith
      rw [a0, b0] at hd
      norm_num at hd
    · -- two points of the axis
      have fix : ∀ (x y : ℝ) (hy : 0 < y),
          2 * g 0 0 * x + g 0 1 - g 1 0 * (x ^ 2 + y ^ 2) = 0 →
          m (UpperHalfPlane.mk ⟨x, y⟩ hy) = UpperHalfPlane.mk ⟨x, y⟩ hy := by
        intro x y hy he
        rw [hg]
        exact (fixed_neg h _).mpr ⟨ht, he⟩
      by_cases hc : g 1 0 = 0
      · rw [hc, mul_zero, add_zero] at hd
        have hx : 2 * g 0 0 * (-(g 0 1 * g 0 0) / 2) + g 0 1 = 0 := by
          linear_combination -g 0 1 * hd
        refine ⟨_, _, ?_, fix (-(g 0 1 * g 0 0) / 2) 1 one_pos ?_,
          fix (-(g 0 1 * g 0 0) / 2) 2 two_pos ?_⟩
        · intro he
          have := congrArg UpperHalfPlane.im he
          change (1 : ℝ) = 2 at this
          norm_num at this
        · rw [hc]; linarith
        · rw [hc]; linarith
      · have hc' : 0 < |g 1 0| := abs_pos.mpr hc
        have hs : |g 1 0| ^ 2 = g 1 0 ^ 2 := sq_abs _
        refine ⟨_, _, ?_, fix (g 0 0 / g 1 0) (1 / |g 1 0|) (by positivity) ?_,
          fix (g 0 0 / g 1 0 + 3 / (5 * g 1 0)) (4 / (5 * |g 1 0|)) (by positivity) ?_⟩
        · intro he
          have := congrArg UpperHalfPlane.re he
          change g 0 0 / g 1 0 = g 0 0 / g 1 0 + 3 / (5 * g 1 0) at this
          have h3 : 3 / (5 * g 1 0) = 0 := by linarith
          rw [div_eq_zero_iff] at h3
          rcases h3 with h3 | h3
          · norm_num at h3
          · exact hc (by linarith)
        · rw [div_pow, div_pow, one_pow, hs]
          field_simp
          linear_combination hd
        · rw [div_pow, mul_pow, hs]
          field_simp
          linear_combination 25 * hd

/-- The product of two matrices of determinant minus one. -/
private lemma det_mul_neg {g h : GL (Fin 2) ℝ} (hg : g.val.det = -1)
    (hh : h.val.det = -1) : (g * h).val.det = 1 := by
  rw [Units.val_mul, Matrix.det_mul, hg, hh]; norm_num

/-- **Two mirrors are a matrix of determinant one, and every such matrix is two
mirrors.** The products of two mirrors of the hyperbolic plane are the maps
`z ↦ (a z + b)/(c z + d)` with `a d - b c = 1`. -/
theorem two_mirrors_iff {f : UpperHalfPlane → UpperHalfPlane} :
    (∃ m n, IsMirror m ∧ IsMirror n ∧ ∀ z, f z = n (m z)) ↔
      ∃ g : SpecialLinearGroup (Fin 2) ℝ, ∀ z, f z = g • z := by
  constructor
  · rintro ⟨m, n, hm, hn, hf⟩
    obtain ⟨g, hg, -, hm⟩ := mirror_iff.mp hm
    obtain ⟨h, hh, -, hn⟩ := mirror_iff.mp hn
    refine ⟨sl (h * g) (det_mul_neg hh hg), fun z => ?_⟩
    rw [sl_smul, mul_smul, hf, hn, hm]
  · rintro ⟨g, hg⟩
    -- a mirror `M` such that `M g` has the trace zero
    obtain ⟨p, q, r, hd, ht⟩ : ∃ p q r : ℝ, p ^ 2 + q * r = 1 ∧
        p * (g 0 0 - g 1 1) + q * g 1 0 + r * g 0 1 = 0 := by
      by_cases hc : g 1 0 = 0
      · by_cases hb : g 0 1 = 0
        · exact ⟨0, 1, 1, by norm_num, by rw [hb, hc]; ring⟩
        · exact ⟨1, 0, -(g 0 0 - g 1 1) / g 0 1, by norm_num, by
            field_simp; ring⟩
      · exact ⟨1, -(g 0 0 - g 1 1) / g 1 0, 0, by norm_num, by
          field_simp; ring⟩
    let M : GL (Fin 2) ℝ := .mkOfDetNeZero !![p, q; r, -p] (by
      rw [Matrix.det_fin_two_of]; intro h0; nlinarith)
    have hM : M.val = !![p, q; r, -p] := rfl
    have hMd : M.val.det = -1 := by
      rw [hM, Matrix.det_fin_two_of]; linear_combination -hd
    have hMM : M * M = 1 := by
      ext i j
      rw [Units.val_mul, hM]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination hd | ring
    let G := SpecialLinearGroup.toGL g
    have hG : G.val.det = 1 := g.2
    refine ⟨fun z => (M * G) • z, fun z => M • z, ?_, ?_, fun z => ?_⟩
    · refine mirror_iff.mpr ⟨M * G, ?_, ?_, fun _ => rfl⟩
      · rw [Units.val_mul, Matrix.det_mul, hMd, hG]; norm_num
      · rw [Units.val_mul, hM, Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]
        change p * g 0 0 + q * g 1 0 + (r * g 0 1 + -p * g 1 1) = 0
        linear_combination ht
    · refine mirror_iff.mpr ⟨M, hMd, ?_, fun _ => rfl⟩
      rw [hM, Matrix.trace_fin_two]
      simp
    · change f z = M • ((M * G) • z)
      rw [← mul_smul, ← mul_assoc, hMM, one_mul, hg, toGL_smul]

/-- **Exactly two matrices.** Two matrices of determinant one act as the same
motion exactly when they are equal up to the sign. -/
theorem same_motion_iff (g h : SpecialLinearGroup (Fin 2) ℝ) :
    (∀ z : UpperHalfPlane, g • z = h • z) ↔ h = g ∨ h = -g := by
  constructor
  · intro H
    have fix : ∀ z : UpperHalfPlane, SpecialLinearGroup.toGL (g⁻¹ * h) • z = z := by
      intro z
      rw [toGL_smul, mul_smul, ← H z, inv_smul_smul]
    set k := g⁻¹ * h with hk
    have e : ∀ z : UpperHalfPlane, 2 * k 1 0 * z.re + (k 1 1 - k 0 0) = 0 ∧
        k 1 0 * (z.re ^ 2 + z.im ^ 2) + k 0 1 = 0 :=
      fun z => (fixed_pos (g := SpecialLinearGroup.toGL k) k.2 z).mp (fix z)
    have e1 := e (UpperHalfPlane.mk ⟨0, 1⟩ one_pos)
    have e2 := e (UpperHalfPlane.mk ⟨0, 2⟩ two_pos)
    change 2 * k 1 0 * 0 + (k 1 1 - k 0 0) = 0 ∧ k 1 0 * (0 ^ 2 + 1 ^ 2) + k 0 1 = 0 at e1
    change 2 * k 1 0 * 0 + (k 1 1 - k 0 0) = 0 ∧ k 1 0 * (0 ^ 2 + 2 ^ 2) + k 0 1 = 0 at e2
    have c0 : k 1 0 = 0 := by linarith [e1.2, e2.2]
    have b0 : k 0 1 = 0 := by linarith [e1.2, e2.2]
    have ad : k 1 1 = k 0 0 := by linarith [e1.1]
    have hdet : k 0 0 ^ 2 = 1 := by
      have := k.2
      rw [Matrix.det_fin_two] at this
      change k 0 0 * k 1 1 - k 0 1 * k 1 0 = 1 at this
      rw [ad, b0] at this
      linarith
    have hh : h = g * k := by rw [hk, mul_inv_cancel_left]
    rcases sq_eq_one_iff.mp hdet with h1 | h1
    · left
      have : k = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h1, c0, b0, ad]
      rw [hh, this, mul_one]
    · right
      have : k = -1 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h1, c0, b0, ad]
      rw [hh, this, mul_neg, mul_one]
  · rintro (rfl | rfl) z
    · rfl
    · refine UpperHalfPlane.ext ?_
      rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
      simp only [SpecialLinearGroup.coe_neg, Matrix.neg_apply, map_neg,
        Complex.ofReal_neg]
      rw [neg_mul, neg_mul, ← neg_add, ← neg_add, neg_div_neg_eq]

/-- A motion turns nothing over: no matrix of determinant one is a mirror. -/
theorem mirror_ne_motion {m : UpperHalfPlane → UpperHalfPlane} (hm : IsMirror m)
    (g : SpecialLinearGroup (Fin 2) ℝ) :
    ∃ z, m z ≠ g • z := by
  obtain ⟨-, ⟨z, hz⟩, p, q, hpq, hp, hq⟩ := hm
  by_contra hall
  push Not at hall
  have h : (SpecialLinearGroup.toGL g).val.det = 1 := g.2
  rw [hall, ← toGL_smul] at hp hq hz
  exact hz (fixed_all h hpq hp hq z)

end Models
