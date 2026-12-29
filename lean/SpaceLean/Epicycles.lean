import SpaceLean.HyperbolicQuantum

/-!
# Epicycles and epispheres: the curves and surfaces that mirrors draw (lesson `ehg_epicycles_epispheres`)

Lučić (§17, §19) draws a curve with a pencil of lines and a surface with a bundle: the *epicycle*
`ℰ(𝒳, X)` is the set of the mirror images of a point `X` in the lines of a pencil `𝒳`, and the
*episphere* is the set of its images in the planes of a bundle. The hyperbolic plane has three
kinds of pencils, so three kinds of epicycles: circles, horocycles and equidistants.

This file checks the computations in the hyperboloid model `⟪x, x⟫ = -1` of `ℝ^{1,2}` (the
Minkowski product `HyperbolicQuantum.mink`), where a line is `u^⊥` for a unit spacelike `u` and
its mirror is `HyperbolicQuantum.lineMirror u`.

* A pencil is the set of the lines whose normals are orthogonal to one vector `w`, its *pole*:
  timelike for the lines through a point, lightlike for the lines parallel in one direction,
  spacelike for the perpendiculars of one line. Every mirror of the pencil keeps the level
  `⟪x, w⟫`, and two points of the hyperboloid on one level are mirror images of each other in a
  line of the pencil. So an epicycle is a plane section of the hyperboloid.
* The products of two mirrors of a pencil form a one-parameter group (rotations, horocyclic
  rotations, translations) that slides the epicycle along itself.
* The tangent–chord law: a chord of length `c` meets the tangent at its end under the angle `β`
  with `sin β = κ tanh (c/2)`, where `κ = coth r` for a circle of radius `r`, `κ = 1` for a
  horocycle and `κ = tanh d` for an equidistant of height `d`.
* The moving frame `(P, T, N)` of an epicycle turns at a constant rate: in the arc length
  `P' = T`, `T' = P - κ N`, `N' = κ T`, so `κ` is the geodesic curvature. It is the logarithmic
  derivative of the growth of the arcs (`sinh r`, `e^t`, `cosh d`), and `κ' = 1 - κ²`.
* In `ℝ^{1,3}` the epispheres are sections by hyperplanes. Their Minkowski chords are the chords
  of a Euclidean sphere of radius `sinh r`, of a Euclidean plane, and of a hyperbolic plane
  magnified by `cosh d`; Gauss's equation `K = -1 + κ²` gives the same curvatures
  `1/sinh² r`, `0`, `-1/cosh² d`.

The synthetic theorems are cited on the page from Lučić (§17, §19, §25, §32). The distance and
the angle of the model are the standard ones: `cosh c = -⟪P, Q⟫` for two points, and
`cos β = ⟪T, V⟫` for two unit tangent vectors at one point.
-/

open Real Matrix
open HyperbolicQuantum

namespace Epicycles

/-! ## The curves, their frames, and the surfaces -/

/-- The circle of radius `r` about the point `(1, 0, 0)`, by the angle `φ` at the centre. -/
noncomputable def circlePt (r φ : ℝ) : Fin 3 → ℝ := ![cosh r, sinh r * cos φ, sinh r * sin φ]

/-- Its unit tangent ... -/
noncomputable def circleTan (φ : ℝ) : Fin 3 → ℝ := ![0, -sin φ, cos φ]

/-- ... and its outward unit normal. -/
noncomputable def circleNor (r φ : ℝ) : Fin 3 → ℝ := ![sinh r, cosh r * cos φ, cosh r * sin φ]

/-- The horocycle through `(1, 0, 0)` whose centre is the end of the light ray `(1, 0, -1)`, by
its arc length `u`. -/
noncomputable def horoPt (u : ℝ) : Fin 3 → ℝ :=
  ![1 + u ^ 2 / 2, u, -(u ^ 2 / 2)]

/-- Its unit tangent ... -/
noncomputable def horoTan (u : ℝ) : Fin 3 → ℝ := ![u, 1, -u]

/-- ... and its unit normal that points away from the centre. -/
noncomputable def horoNor (u : ℝ) : Fin 3 → ℝ := ![u ^ 2 / 2, u, 1 - u ^ 2 / 2]

/-- The equidistant of height `d` over the line `x₂ = 0`, above the point of that line at the
distance `a` from `(1, 0, 0)`. -/
noncomputable def equiPt (d a : ℝ) : Fin 3 → ℝ := ![cosh d * cosh a, cosh d * sinh a, sinh d]

/-- Its unit tangent ... -/
noncomputable def equiTan (a : ℝ) : Fin 3 → ℝ := ![sinh a, cosh a, 0]

/-- ... and its unit normal that points away from the base. -/
noncomputable def equiNor (d a : ℝ) : Fin 3 → ℝ := ![sinh d * cosh a, sinh d * sinh a, cosh d]

/-- The horocyclic rotation (parabolic isometry) that fixes the light ray `(1, 0, -1)`. -/
noncomputable def horoRot (u : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + u ^ 2 / 2, u, u ^ 2 / 2; u, 1, u; -(u ^ 2 / 2), -u, 1 - u ^ 2 / 2]

/-- The matrix of the frame equations `P' = T`, `T' = P - κ N`, `N' = κ T` of a curve of
geodesic curvature `κ` in the hyperbolic plane. -/
def frenet (κ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 1, 0, -κ; 0, κ, 0]

/-- The sphere of radius `r` about `(1, 0, 0, 0)` in `H³`, by the unit direction `n`. -/
noncomputable def spherePt (r : ℝ) (n : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![cosh r, sinh r * n 0, sinh r * n 1, sinh r * n 2]

/-- The equidistant surface of height `d` over the plane `x₃ = 0` of `H³`, above the point `p`
of that plane. -/
noncomputable def equiSurfPt (d : ℝ) (p : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![cosh d * p 0, cosh d * p 1, cosh d * p 2, sinh d]

/-- The mirror of `H³` in the plane `u^⊥`, `⟪u, u⟫ = 1`. -/
def planeMirror (u x : Fin 4 → ℝ) : Fin 4 → ℝ := x - (2 * mink4 u x) • u

/-- The plane `x₂ = 0` of `H³` as a copy of the hyperbolic plane. -/
def slice (x : Fin 3 → ℝ) : Fin 4 → ℝ := ![x 0, x 1, 0, x 2]

/-- Unfold the coordinates of the vectors of this file. -/
local macro "coords" : tactic =>
  `(tactic| simp only [mink, mink4, lineMirror, planeMirror, circlePt, circleTan, circleNor,
      horoPt, horoTan, horoNor, equiPt, equiTan, equiNor, spherePt, equiSurfPt, slice, horo,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val])

/-- Two vectors of `ℝ³` with equal coordinates are equal. -/
theorem vec3_ext {x y : Fin 3 → ℝ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- A curve in `ℝ³` is differentiated coordinate by coordinate. -/
theorem hasDerivAt_vec3 {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (h0 : HasDerivAt (fun s => f s 0) (f' 0) t) (h1 : HasDerivAt (fun s => f s 1) (f' 1) t)
    (h2 : HasDerivAt (fun s => f s 2) (f' 2) t) : HasDerivAt f f' t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-! ## An epicycle is a plane section of the hyperboloid -/

/-- A mirror of the pencil with the pole `w` keeps the level `⟪x, w⟫`: if the normal `u` of the
mirror has `⟪u, w⟫ = 0`, then `⟪S_u x, w⟫ = ⟪x, w⟫`. All mirror images of a point in the lines of
the pencil lie in one plane. -/
theorem lineMirror_level (u w x : Fin 3 → ℝ) (hu : mink u w = 0) :
    mink (lineMirror u x) w = mink x w := by
  simp only [mink, lineMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination (-2 * (-(u 0 * x 0) + u 1 * x 1 + u 2 * x 2)) * hu

/-- Conversely, two different points of the hyperbolic plane on one level of `w` are mirror
images of each other in a line of the pencil: the line whose unit normal is their normalized
difference. With `lineMirror_level`: the epicycle of the pencil with the pole `w` through `x` is
the plane section `⟪y, w⟫ = ⟪x, w⟫` of the hyperboloid. -/
theorem level_mirror (w x y : Fin 3 → ℝ) (hx : mink x x = -1)
    (hy : mink y y = -1) (ex : 0 < x 0) (ey : 0 < y 0) (hne : x ≠ y)
    (h : mink x w = mink y w) :
    mink (unitNormal (y - x)) (unitNormal (y - x)) = 1 ∧
      mink (unitNormal (y - x)) w = 0 ∧
      lineMirror (unitNormal (y - x)) x = y := by
  have hx' : mink x x = -(1 : ℝ) ^ 2 := by rw [hx]; norm_num
  have hy' : mink y y = -(1 : ℝ) ^ 2 := by rw [hy]; norm_num
  obtain ⟨hu, hm, -⟩ := massShell_mirror_kick x y 1 one_ne_zero hx' hy' ex ey hne
  refine ⟨hu, ?_, hm⟩
  have e : mink (unitNormal (y - x)) w = (1 / √(mink (y - x) (y - x))) * mink (y - x) w := by
    simp only [mink, unitNormal, Pi.smul_apply, smul_eq_mul]
    ring
  have h0 : mink (y - x) w = 0 := by
    simp only [mink, Pi.sub_apply] at h ⊢
    linear_combination -h
  rw [e, h0, mul_zero]

/-- The circle lies on the hyperboloid, on the level `-cosh r` of the timelike pole `(1, 0, 0)`:
the pencil of the lines through the centre. -/
theorem circlePt_mem (r φ : ℝ) :
    mink (circlePt r φ) (circlePt r φ) = -1 ∧ mink (circlePt r φ) ![1, 0, 0] = -cosh r := by
  constructor
  · coords
    linear_combination (-1 : ℝ) * cosh_sq r + sinh r ^ 2 * sin_sq_add_cos_sq φ
  · coords
    ring

/-- The horocycle lies on the hyperboloid, on the level `-1` of the lightlike pole `(1, 0, -1)`:
the pencil of the lines parallel in one direction. -/
theorem horoPt_mem (u : ℝ) :
    mink (horoPt u) (horoPt u) = -1 ∧ mink (horoPt u) ![1, 0, -1] = -1 := by
  constructor <;> coords <;> ring

/-- The equidistant lies on the hyperboloid, on the level `sinh d` of the spacelike pole
`(0, 0, 1)`: the pencil of the perpendiculars of the line `x₂ = 0`. -/
theorem equiPt_mem (d a : ℝ) :
    mink (equiPt d a) (equiPt d a) = -1 ∧ mink (equiPt d a) ![0, 0, 1] = sinh d := by
  constructor
  · coords
    linear_combination (-(cosh d ^ 2)) * cosh_sq a - cosh_sq d
  · coords
    ring

/-- The lines of the three pencils: their normals are unit vectors orthogonal to the pole. -/
theorem pencil_normals (α t a : ℝ) :
    (mink ![0, -sin α, cos α] ![0, -sin α, cos α] = 1 ∧ mink ![0, -sin α, cos α] ![1, 0, 0] = 0) ∧
    (mink ![t, 1, -t] ![t, 1, -t] = 1 ∧ mink ![t, 1, -t] ![1, 0, -1] = 0) ∧
    (mink ![sinh a, cosh a, 0] ![sinh a, cosh a, 0] = 1 ∧
      mink ![sinh a, cosh a, 0] ![0, 0, 1] = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · coords
    linear_combination sin_sq_add_cos_sq α
  · coords
    ring
  · coords
    ring
  · coords
    ring
  · coords
    linear_combination cosh_sq a
  · coords
    ring

/-! ## The mirrors of a pencil move its epicycle along itself -/

/-- The mirror in the line through the centre at the angle `α` carries the point of the circle
at the angle `φ` to the point at the angle `2α - φ`. -/
theorem mirror_circle (r α φ : ℝ) :
    lineMirror ![0, -sin α, cos α] (circlePt r φ) = circlePt r (2 * α - φ) := by
  refine vec3_ext ?_ ?_ ?_
  · coords
    ring
  · coords
    rw [cos_sub, cos_two_mul, sin_two_mul]
    linear_combination (-2 * sinh r * cos φ) * sin_sq_add_cos_sq α
  · coords
    rw [sin_sub, cos_two_mul, sin_two_mul]
    ring

/-- The mirror of the parabolic pencil with the parameter `t` carries the point of the horocycle
at the arc length `u` to the point at `2t - u`. -/
theorem mirror_horo (t u : ℝ) :
    lineMirror ![t, 1, -t] (horoPt u) = horoPt (2 * t - u) := by
  refine vec3_ext ?_ ?_ ?_ <;> coords <;> ring

/-- The mirror in the perpendicular of the base at the distance `a` carries the point of the
equidistant above `b` to the point above `2a - b`. -/
theorem mirror_equi (d a b : ℝ) :
    lineMirror ![sinh a, cosh a, 0] (equiPt d b) = equiPt d (2 * a - b) := by
  refine vec3_ext ?_ ?_ ?_
  · coords
    rw [cosh_sub, cosh_two_mul, sinh_two_mul]
    linear_combination (-(cosh d * cosh b)) * cosh_sq a
  · coords
    rw [sinh_sub, cosh_two_mul, sinh_two_mul]
    linear_combination (-(cosh d * sinh b)) * cosh_sq a
  · coords
    ring

theorem rotS_mulVec (ω : ℝ) (x : Fin 3 → ℝ) :
    (rotS ω).mulVec x = ![x 0, cos ω * x 1 - sin ω * x 2, sin ω * x 1 + cos ω * x 2] := by
  ext i
  fin_cases i <;> simp [rotS, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

theorem horoRot_mulVec (u : ℝ) (x : Fin 3 → ℝ) :
    (horoRot u).mulVec x
      = ![(1 + u ^ 2 / 2) * x 0 + u * x 1 + u ^ 2 / 2 * x 2, u * x 0 + x 1 + u * x 2,
          -(u ^ 2 / 2) * x 0 - u * x 1 + (1 - u ^ 2 / 2) * x 2] := by
  ext i
  fin_cases i <;> simp [horoRot, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- Two mirrors through one point, under the angle `φ`: the rotation by `2φ`. -/
theorem mirrors_elliptic (φ : ℝ) (x : Fin 3 → ℝ) :
    lineMirror ![0, -sin φ, cos φ] (lineMirror ![0, 0, 1] x) = (rotS (2 * φ)).mulVec x := by
  rw [rotS_mulVec, cos_two_mul, sin_two_mul]
  refine vec3_ext ?_ ?_ ?_
  · coords
    ring
  · coords
    linear_combination (-2 * x 1) * sin_sq_add_cos_sq φ
  · coords
    ring

/-- Two parallel mirrors, with the parameters `0` and `t` of the parabolic pencil: the
horocyclic rotation by `2t`. (Two mirrors with a common perpendicular give the translation
`HyperbolicQuantum.lineMirror_lineMirror`.) -/
theorem mirrors_parabolic (t : ℝ) (x : Fin 3 → ℝ) :
    lineMirror ![t, 1, -t] (lineMirror ![0, 1, 0] x) = (horoRot (2 * t)).mulVec x := by
  rw [horoRot_mulVec]
  refine vec3_ext ?_ ?_ ?_ <;> coords <;> ring

/-- Horocyclic rotations compose as their parameters add ... -/
theorem horoRot_mul (u v : ℝ) : horoRot u * horoRot v = horoRot (u + v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [horoRot, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- ... and fix the light ray of their pencil. -/
theorem horoRot_ray (u : ℝ) : (horoRot u).mulVec ![1, 0, -1] = ![1, 0, -1] := by
  rw [horoRot_mulVec]
  refine vec3_ext ?_ ?_ ?_ <;> coords <;> ring

/-- A rotation about the centre slides the circle along itself ... -/
theorem rotS_circlePt (r ω φ : ℝ) : (rotS ω).mulVec (circlePt r φ) = circlePt r (φ + ω) := by
  rw [rotS_mulVec]
  refine vec3_ext ?_ ?_ ?_
  · coords
  · coords
    rw [cos_add]
    ring
  · coords
    rw [sin_add]
    ring

/-- ... a horocyclic rotation slides the horocycle by the arc length `v` ... -/
theorem horoRot_horoPt (u v : ℝ) : (horoRot v).mulVec (horoPt u) = horoPt (u + v) := by
  rw [horoRot_mulVec]
  refine vec3_ext ?_ ?_ ?_ <;> coords <;> ring

/-- ... and a translation along the base slides the equidistant. -/
theorem boostX_equiPt (d η a : ℝ) : (boostX η).mulVec (equiPt d a) = equiPt d (a + η) := by
  rw [boostX_mulVec]
  refine vec3_ext ?_ ?_ ?_
  · coords
    rw [cosh_add]
    ring
  · coords
    rw [sinh_add]
    ring
  · coords

/-! ## Chords

Two points of the hyperbolic plane at the distance `c` have the Minkowski chord
`⟪P - Q, P - Q⟫ = 2 cosh c - 2 = (2 sinh (c/2))²`. -/

/-- The chord of a circle: `sinh (c/2) = sinh r · sin (Δφ/2)`. -/
theorem circle_chord (r φ ψ : ℝ) :
    mink (circlePt r φ - circlePt r ψ) (circlePt r φ - circlePt r ψ)
      = (2 * sinh r * sin ((φ - ψ) / 2)) ^ 2 := by
  have h1 : cos (φ - ψ) = 1 - 2 * sin ((φ - ψ) / 2) ^ 2 := by
    have e : φ - ψ = 2 * ((φ - ψ) / 2) := by ring
    conv_lhs => rw [e]
    rw [cos_two_mul, cos_sq']
    ring
  rw [cos_sub] at h1
  coords
  linear_combination (sinh r ^ 2) * sin_sq_add_cos_sq φ + (sinh r ^ 2) * sin_sq_add_cos_sq ψ
    - (2 * sinh r ^ 2) * h1

/-- The chord of a horocycle: `2 sinh (c/2)` is the arc between its ends. -/
theorem horo_chord (u v : ℝ) :
    mink (horoPt u - horoPt v) (horoPt u - horoPt v) = (u - v) ^ 2 := by
  coords
  ring

/-- The chord of an equidistant: `sinh (c/2) = cosh d · sinh (Δa/2)`. -/
theorem equi_chord (d a b : ℝ) :
    mink (equiPt d a - equiPt d b) (equiPt d a - equiPt d b)
      = (2 * cosh d * sinh ((a - b) / 2)) ^ 2 := by
  have h1 : cosh (a - b) = 1 + 2 * sinh ((a - b) / 2) ^ 2 := by
    have e : a - b = 2 * ((a - b) / 2) := by ring
    conv_lhs => rw [e]
    rw [cosh_two_mul, cosh_sq]
    ring
  rw [cosh_sub] at h1
  coords
  linear_combination (-(cosh d ^ 2)) * cosh_sq a - (cosh d ^ 2) * cosh_sq b
    + (2 * cosh d ^ 2) * h1

/-! ## The tangent–chord law

Let `P`, `Q` be two points of a curve at the distance `c > 0`, and `T` the unit tangent at `P`.
The chord leaves `P` in the direction `V = (Q - cosh c · P) / sinh c`, so its angle `β` with the
tangent has `cos β = ⟪T, V⟫ = ⟪T, Q⟫ / sinh c`. -/

/-- From the polynomial identity `(⟪P, Q⟫² - 1) - ⟪T, Q⟫² = κ² (-⟪P, Q⟫ - 1)²` to the law
`sin β = κ tanh (c/2)`. Here `p = ⟪P, Q⟫` and `t = ⟪T, Q⟫`. -/
theorem tangent_chord_law {c β κ p t : ℝ} (hc : 0 < c) (hκ : 0 ≤ κ) (hβ₀ : 0 ≤ β) (hβπ : β ≤ π)
    (hp : -p = cosh c) (hcos : cos β = t / sinh c)
    (h : (p ^ 2 - 1) - t ^ 2 = κ ^ 2 * (-p - 1) ^ 2) :
    sin β = κ * tanh (c / 2) := by
  have hs : 0 < sinh c := sinh_pos_iff.mpr hc
  have hs0 : sinh c ≠ 0 := hs.ne'
  have hC : 0 < 1 + cosh c := by linarith [cosh_pos c]
  have hC0 : 1 + cosh c ≠ 0 := hC.ne'
  have hth : tanh (c / 2) = sinh c / (1 + cosh c) := tanh_half c
  have hpos : 0 ≤ κ * tanh (c / 2) := by
    rw [hth]
    exact mul_nonneg hκ (div_nonneg hs.le hC.le)
  have hsin : 0 ≤ sin β := sin_nonneg_of_nonneg_of_le_pi hβ₀ hβπ
  have hp' : p = -cosh c := by linarith
  rw [hp'] at h
  have h' : (cosh c ^ 2 - 1) - t ^ 2 = κ ^ 2 * (cosh c - 1) ^ 2 := by linear_combination h
  have hsh : sinh c ^ 2 = cosh c ^ 2 - 1 := sinh_sq c
  have a1 : (t / sinh c) ^ 2 * sinh c ^ 2 = t ^ 2 := by
    rw [div_pow]
    field_simp
  have a2 : (κ * (sinh c / (1 + cosh c))) ^ 2 * (1 + cosh c) ^ 2 = κ ^ 2 * sinh c ^ 2 := by
    rw [mul_pow, div_pow]
    field_simp
  have key : (1 - (t / sinh c) ^ 2) * (sinh c ^ 2 * (1 + cosh c) ^ 2)
      = (κ * (sinh c / (1 + cosh c))) ^ 2 * (sinh c ^ 2 * (1 + cosh c) ^ 2) := by
    linear_combination (-(1 + cosh c) ^ 2) * a1 - (sinh c ^ 2) * a2 + ((1 + cosh c) ^ 2) * h'
      + ((1 + cosh c) ^ 2 - κ ^ 2 * (sinh c ^ 2 + cosh c ^ 2 - 1)) * hsh
  have hne : sinh c ^ 2 * (1 + cosh c) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hs0) (pow_ne_zero 2 hC0)
  have hsq : sin β ^ 2 = (κ * tanh (c / 2)) ^ 2 := by
    rw [sin_sq, hcos, hth]
    exact mul_right_cancel₀ hne key
  exact (sq_eq_sq₀ hsin hpos).mp hsq

/-- The identity for a circle, from the point at the angle `0` (tangent `(0, 0, 1)`) to the
point at the angle `φ`, multiplied by `sinh² r`. -/
theorem circle_tangent_chord_id (r φ : ℝ) :
    sinh r ^ 2 * (((mink (circlePt r 0) (circlePt r φ)) ^ 2 - 1)
        - (mink (circleTan 0) (circlePt r φ)) ^ 2)
      = cosh r ^ 2 * (-mink (circlePt r 0) (circlePt r φ) - 1) ^ 2 := by
  coords
  rw [cos_zero, sin_zero]
  linear_combination
    (2 * sinh r ^ 2 - 2 * (sinh r ^ 2 * (1 - cos φ)) - (cosh r ^ 2 - sinh r ^ 2 - 1)
      - (sinh r ^ 2 * (1 - cos φ) + (cosh r ^ 2 - sinh r ^ 2 - 1)) ^ 2) * cosh_sq r
    + (-(sinh r ^ 4)) * sin_sq_add_cos_sq φ

/-- The identity for a horocycle, from the point at `0` to the point at the arc length `u`. -/
theorem horo_tangent_chord_id (u : ℝ) :
    ((mink (horoPt 0) (horoPt u)) ^ 2 - 1) - (mink (horoTan 0) (horoPt u)) ^ 2
      = (1 : ℝ) ^ 2 * (-mink (horoPt 0) (horoPt u) - 1) ^ 2 := by
  coords
  ring

/-- The identity for an equidistant, from the point above `0` to the point above `a`,
multiplied by `cosh² d`. -/
theorem equi_tangent_chord_id (d a : ℝ) :
    cosh d ^ 2 * (((mink (equiPt d 0) (equiPt d a)) ^ 2 - 1)
        - (mink (equiTan 0) (equiPt d a)) ^ 2)
      = sinh d ^ 2 * (-mink (equiPt d 0) (equiPt d a) - 1) ^ 2 := by
  coords
  rw [cosh_zero, sinh_zero]
  linear_combination
    (2 * cosh d ^ 2 + 2 * (cosh d ^ 2 * (cosh a - 1)) + (cosh d ^ 2 - sinh d ^ 2 - 1)
      + (cosh d ^ 2 * (cosh a - 1) + (cosh d ^ 2 - sinh d ^ 2 - 1)) ^ 2) * cosh_sq d
    + (cosh d ^ 4) * cosh_sq a

/-- **The tangent–chord law on a circle** of radius `r`: a chord of length `c` meets the tangent
at its end under the angle `β` with `sin β = coth r · tanh (c/2)`. -/
theorem circle_tangent_chord {r φ c β : ℝ} (hr : 0 < r) (hc : 0 < c) (hβ₀ : 0 ≤ β) (hβπ : β ≤ π)
    (hdist : -mink (circlePt r 0) (circlePt r φ) = cosh c)
    (hangle : cos β = mink (circleTan 0) (circlePt r φ) / sinh c) :
    sin β = cosh r / sinh r * tanh (c / 2) := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  have hκ : 0 ≤ cosh r / sinh r := div_nonneg (cosh_pos r).le hs.le
  refine tangent_chord_law hc hκ hβ₀ hβπ hdist hangle ?_
  have h := circle_tangent_chord_id r φ
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hs.ne')]
  linear_combination h

/-- **The tangent–chord law on a horocycle**: `sin β = tanh (c/2)`. -/
theorem horo_tangent_chord {u c β : ℝ} (hc : 0 < c) (hβ₀ : 0 ≤ β) (hβπ : β ≤ π)
    (hdist : -mink (horoPt 0) (horoPt u) = cosh c)
    (hangle : cos β = mink (horoTan 0) (horoPt u) / sinh c) :
    sin β = tanh (c / 2) := by
  have h := tangent_chord_law hc zero_le_one hβ₀ hβπ hdist hangle (horo_tangent_chord_id u)
  rwa [one_mul] at h

/-- **The tangent–chord law on an equidistant** of height `d`: `sin β = tanh d · tanh (c/2)`. -/
theorem equi_tangent_chord {d a c β : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hβ₀ : 0 ≤ β) (hβπ : β ≤ π)
    (hdist : -mink (equiPt d 0) (equiPt d a) = cosh c)
    (hangle : cos β = mink (equiTan 0) (equiPt d a) / sinh c) :
    sin β = tanh d * tanh (c / 2) := by
  have hch : 0 < cosh d := cosh_pos d
  have hκ : 0 ≤ tanh d := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr hd) hch.le
  refine tangent_chord_law hc hκ hβ₀ hβπ hdist hangle ?_
  have h := equi_tangent_chord_id d a
  rw [tanh_eq_sinh_div_cosh, div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hch.ne')]
  linear_combination h

/-- On a horocycle the angle is the complement of Lobachevsky's angle of parallelism of half the
chord: the axes at the two ends and the bisector of the chord are parallel. -/
theorem horo_chord_lobachevsky (c : ℝ) :
    sin (π / 2 - lobachevsky (c / 2)) = tanh (c / 2) := by
  rw [sin_pi_div_two_sub, cos_lobachevsky]

/-- All kinds at once. The plane section of the hyperboloid through `(1, 0, 0)` with the pole
`(κ, 0, -1)` has the tangent `(0, 1, 0)` there. The pole has `⟪w, w⟫ = 1 - κ²`: it is spacelike
for `κ < 1` (an equidistant; a line for `κ = 0`), lightlike for `κ = 1` (a horocycle) and
timelike for `κ > 1` (a circle). -/
theorem section_pole (κ : ℝ) :
    mink ![κ, 0, -1] ![κ, 0, -1] = 1 - κ ^ 2 ∧ mink ![0, 1, 0] ![κ, 0, -1] = 0 := by
  constructor <;> coords <;> ring

/-- Every point `Q` of that section satisfies the identity of the tangent–chord law ... -/
theorem section_tangent_chord_id (κ : ℝ) (Q : Fin 3 → ℝ) (hQ : mink Q Q = -1)
    (hlevel : mink Q ![κ, 0, -1] = mink ![1, 0, 0] ![κ, 0, -1]) :
    ((mink ![1, 0, 0] Q) ^ 2 - 1) - (mink ![0, 1, 0] Q) ^ 2
      = κ ^ 2 * (-mink ![1, 0, 0] Q - 1) ^ 2 := by
  simp only [mink, Matrix.cons_val] at hQ hlevel ⊢
  linear_combination (-1 : ℝ) * hQ - (Q 2 - κ * (Q 0 - 1)) * hlevel

/-- ... so the chord from `(1, 0, 0)` to `Q`, of length `c`, meets the tangent under the angle
`β` with `sin β = κ tanh (c/2)`. -/
theorem section_tangent_chord {κ c β : ℝ} {Q : Fin 3 → ℝ} (hκ : 0 ≤ κ)
    (hc : 0 < c) (hβ₀ : 0 ≤ β) (hβπ : β ≤ π) (hQ : mink Q Q = -1)
    (hlevel : mink Q ![κ, 0, -1] = mink ![1, 0, 0] ![κ, 0, -1])
    (hdist : -mink ![1, 0, 0] Q = cosh c)
    (hangle : cos β = mink ![0, 1, 0] Q / sinh c) :
    sin β = κ * tanh (c / 2) :=
  tangent_chord_law hc hκ hβ₀ hβπ hdist hangle
    (section_tangent_chord_id κ Q hQ hlevel)

/-! ## The moving frame: constant geodesic curvature

For a curve `P(s)` on the hyperboloid with the unit tangent `T` and the unit normal `N` in the
tangent plane, the covariant acceleration is `T' - P`. The three epicycles have
`T' - P = -κ N` with a constant `κ`. The derivatives below are in the natural parameter of the
group (`φ`, `u`, `a`); the arc length is `sinh r · φ`, `u`, `cosh d · a`. -/

/-- The frame of the circle is orthonormal and tangent to the hyperboloid. -/
theorem circle_frame (r φ : ℝ) :
    mink (circleTan φ) (circleTan φ) = 1 ∧ mink (circleNor r φ) (circleNor r φ) = 1 ∧
    mink (circleTan φ) (circleNor r φ) = 0 ∧ mink (circlePt r φ) (circleTan φ) = 0 ∧
    mink (circlePt r φ) (circleNor r φ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · coords
    linear_combination sin_sq_add_cos_sq φ
  · coords
    linear_combination (cosh r ^ 2) * sin_sq_add_cos_sq φ + cosh_sq r
  · coords
    ring
  · coords
    ring
  · coords
    linear_combination (cosh r * sinh r) * sin_sq_add_cos_sq φ

/-- The frame equations of the circle: `P' = sinh r · T`, `T' = sinh r · P - cosh r · N`,
`N' = cosh r · T`. In the arc length: `T' = P - coth r · N`, `N' = coth r · T`. -/
theorem circle_frenet (r φ : ℝ) :
    HasDerivAt (fun t => circlePt r t) (sinh r • circleTan φ) φ ∧
    HasDerivAt circleTan (sinh r • circlePt r φ - cosh r • circleNor r φ) φ ∧
    HasDerivAt (fun t => circleNor r t) (cosh r • circleTan φ) φ := by
  refine ⟨hasDerivAt_vec3 ?_ ?_ ?_, hasDerivAt_vec3 ?_ ?_ ?_, hasDerivAt_vec3 ?_ ?_ ?_⟩
  · show HasDerivAt (fun _ : ℝ => cosh r) (sinh r * 0) φ
    simpa using hasDerivAt_const φ (cosh r)
  · show HasDerivAt (fun s : ℝ => sinh r * cos s) (sinh r * -sin φ) φ
    exact (hasDerivAt_cos φ).const_mul (sinh r)
  · show HasDerivAt (fun s : ℝ => sinh r * sin s) (sinh r * cos φ) φ
    exact (hasDerivAt_sin φ).const_mul (sinh r)
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) (sinh r * cosh r - cosh r * sinh r) φ
    have e : sinh r * cosh r - cosh r * sinh r = 0 := by ring
    rw [e]
    exact hasDerivAt_const φ 0
  · show HasDerivAt (fun s : ℝ => -sin s)
      (sinh r * (sinh r * cos φ) - cosh r * (cosh r * cos φ)) φ
    have e : sinh r * (sinh r * cos φ) - cosh r * (cosh r * cos φ) = -cos φ := by
      linear_combination (-cos φ) * cosh_sq r
    rw [e]
    exact (hasDerivAt_sin φ).neg
  · show HasDerivAt (fun s : ℝ => cos s)
      (sinh r * (sinh r * sin φ) - cosh r * (cosh r * sin φ)) φ
    have e : sinh r * (sinh r * sin φ) - cosh r * (cosh r * sin φ) = -sin φ := by
      linear_combination (-sin φ) * cosh_sq r
    rw [e]
    exact hasDerivAt_cos φ
  · show HasDerivAt (fun _ : ℝ => sinh r) (cosh r * 0) φ
    simpa using hasDerivAt_const φ (sinh r)
  · show HasDerivAt (fun s : ℝ => cosh r * cos s) (cosh r * -sin φ) φ
    exact (hasDerivAt_cos φ).const_mul (cosh r)
  · show HasDerivAt (fun s : ℝ => cosh r * sin s) (cosh r * cos φ) φ
    exact (hasDerivAt_sin φ).const_mul (cosh r)

theorem hasDerivAt_half_sq (u : ℝ) : HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  have h2 := h1.div_const 2
  have e : 2 * u / 2 = u := by ring
  rwa [e] at h2

/-- The frame of the horocycle is orthonormal and tangent to the hyperboloid; its normal is
`P - (1, 0, -1)`: it points away from the centre. -/
theorem horo_frame (u : ℝ) :
    mink (horoTan u) (horoTan u) = 1 ∧ mink (horoNor u) (horoNor u) = 1 ∧
    mink (horoTan u) (horoNor u) = 0 ∧ mink (horoPt u) (horoTan u) = 0 ∧
    mink (horoPt u) (horoNor u) = 0 ∧ horoNor u = horoPt u - ![1, 0, -1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, vec3_ext ?_ ?_ ?_⟩ <;> coords <;> ring

/-- The frame equations of the horocycle, in its arc length: `P' = T`, `T' = P - N`, `N' = T`.
The geodesic curvature is `1`. -/
theorem horo_frenet (u : ℝ) :
    HasDerivAt horoPt (horoTan u) u ∧
    HasDerivAt horoTan (horoPt u - horoNor u) u ∧
    HasDerivAt horoNor (horoTan u) u := by
  refine ⟨hasDerivAt_vec3 ?_ ?_ ?_, hasDerivAt_vec3 ?_ ?_ ?_, hasDerivAt_vec3 ?_ ?_ ?_⟩
  · show HasDerivAt (fun s : ℝ => 1 + s ^ 2 / 2) u u
    exact (hasDerivAt_half_sq u).const_add 1
  · show HasDerivAt (fun s : ℝ => s) 1 u
    exact hasDerivAt_id' u
  · show HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-u) u
    exact (hasDerivAt_half_sq u).neg
  · show HasDerivAt (fun s : ℝ => s) (1 + u ^ 2 / 2 - u ^ 2 / 2) u
    have e : 1 + u ^ 2 / 2 - u ^ 2 / 2 = 1 := by ring
    rw [e]
    exact hasDerivAt_id' u
  · show HasDerivAt (fun _ : ℝ => (1 : ℝ)) (u - u) u
    rw [sub_self]
    exact hasDerivAt_const u 1
  · show HasDerivAt (fun s : ℝ => -s) (-(u ^ 2 / 2) - (1 - u ^ 2 / 2)) u
    have e : -(u ^ 2 / 2) - (1 - u ^ 2 / 2) = -1 := by ring
    rw [e]
    exact (hasDerivAt_id' u).neg
  · show HasDerivAt (fun s : ℝ => s ^ 2 / 2) u u
    exact hasDerivAt_half_sq u
  · show HasDerivAt (fun s : ℝ => s) 1 u
    exact hasDerivAt_id' u
  · show HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2) (-u) u
    exact (hasDerivAt_half_sq u).const_sub 1

/-- The frame of the equidistant is orthonormal and tangent to the hyperboloid. -/
theorem equi_frame (d a : ℝ) :
    mink (equiTan a) (equiTan a) = 1 ∧ mink (equiNor d a) (equiNor d a) = 1 ∧
    mink (equiTan a) (equiNor d a) = 0 ∧ mink (equiPt d a) (equiTan a) = 0 ∧
    mink (equiPt d a) (equiNor d a) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · coords
    linear_combination cosh_sq a
  · coords
    linear_combination (-(sinh d ^ 2)) * cosh_sq a + cosh_sq d
  · coords
    ring
  · coords
    ring
  · coords
    linear_combination (-(cosh d * sinh d)) * cosh_sq a

/-- The frame equations of the equidistant: `P' = cosh d · T`, `T' = cosh d · P - sinh d · N`,
`N' = sinh d · T`. In the arc length: `T' = P - tanh d · N`, `N' = tanh d · T`. -/
theorem equi_frenet (d a : ℝ) :
    HasDerivAt (fun t => equiPt d t) (cosh d • equiTan a) a ∧
    HasDerivAt equiTan (cosh d • equiPt d a - sinh d • equiNor d a) a ∧
    HasDerivAt (fun t => equiNor d t) (sinh d • equiTan a) a := by
  refine ⟨hasDerivAt_vec3 ?_ ?_ ?_, hasDerivAt_vec3 ?_ ?_ ?_, hasDerivAt_vec3 ?_ ?_ ?_⟩
  · show HasDerivAt (fun s : ℝ => cosh d * cosh s) (cosh d * sinh a) a
    exact (hasDerivAt_cosh a).const_mul (cosh d)
  · show HasDerivAt (fun s : ℝ => cosh d * sinh s) (cosh d * cosh a) a
    exact (hasDerivAt_sinh a).const_mul (cosh d)
  · show HasDerivAt (fun _ : ℝ => sinh d) (cosh d * 0) a
    simpa using hasDerivAt_const a (sinh d)
  · show HasDerivAt (fun s : ℝ => sinh s)
      (cosh d * (cosh d * cosh a) - sinh d * (sinh d * cosh a)) a
    have e : cosh d * (cosh d * cosh a) - sinh d * (sinh d * cosh a) = cosh a := by
      linear_combination (cosh a) * cosh_sq d
    rw [e]
    exact hasDerivAt_sinh a
  · show HasDerivAt (fun s : ℝ => cosh s)
      (cosh d * (cosh d * sinh a) - sinh d * (sinh d * sinh a)) a
    have e : cosh d * (cosh d * sinh a) - sinh d * (sinh d * sinh a) = sinh a := by
      linear_combination (sinh a) * cosh_sq d
    rw [e]
    exact hasDerivAt_cosh a
  · show HasDerivAt (fun _ : ℝ => (0 : ℝ)) (cosh d * sinh d - sinh d * cosh d) a
    have e : cosh d * sinh d - sinh d * cosh d = 0 := by ring
    rw [e]
    exact hasDerivAt_const a 0
  · show HasDerivAt (fun s : ℝ => sinh d * cosh s) (sinh d * sinh a) a
    exact (hasDerivAt_cosh a).const_mul (sinh d)
  · show HasDerivAt (fun s : ℝ => sinh d * sinh s) (sinh d * cosh a) a
    exact (hasDerivAt_sinh a).const_mul (sinh d)
  · show HasDerivAt (fun _ : ℝ => cosh d) (sinh d * 0) a
    simpa using hasDerivAt_const a (cosh d)

/-- The frame equations have constant coefficients, and their matrix satisfies
`A³ = (1 - κ²) A`. The sign of `1 - κ²` decides how the solution `e^{sA}` runs: hyperbolic
functions of `s √(1 - κ²)` (an equidistant), a polynomial of degree two (a horocycle), or
trigonometric functions of `s √(κ² - 1)` (a circle, closed after the length `2π / √(κ² - 1)`). -/
theorem frenet_cube (κ : ℝ) : frenet κ ^ 3 = (1 - κ ^ 2) • frenet κ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frenet, pow_succ, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | ring1 | (left; ring1)

/-! ## Curvature as the growth of arcs, and the horocycle as a limit -/

/-- The arcs of concentric circles between two fixed radii grow as `sinh r`: the geodesic
curvature of the circle is the logarithmic derivative `coth r` ... -/
theorem arc_circle {r : ℝ} (hr : sinh r ≠ 0) :
    HasDerivAt (fun t => log (sinh t)) (cosh r / sinh r) r :=
  (hasDerivAt_sinh r).log hr

/-- ... the arcs of horocycles with one centre grow as `e^t`: curvature `1` ... -/
theorem arc_horo (t : ℝ) : HasDerivAt (fun s => log (exp s)) 1 t := by
  simpa using hasDerivAt_id' t

/-- ... and the arcs of equidistants with one base grow as `cosh d`: curvature `tanh d`. -/
theorem arc_equi (d : ℝ) : HasDerivAt (fun t => log (cosh t)) (tanh d) d := by
  have h := (hasDerivAt_cosh d).log (cosh_pos d).ne'
  rwa [← tanh_eq_sinh_div_cosh] at h

/-- Riccati's equation `κ' = 1 - κ²` for the circles ... -/
theorem riccati_circle {r : ℝ} (hr : sinh r ≠ 0) :
    HasDerivAt (fun t => cosh t / sinh t) (1 - (cosh r / sinh r) ^ 2) r := by
  have h := (hasDerivAt_cosh r).div (hasDerivAt_sinh r) hr
  have e : (sinh r * sinh r - cosh r * cosh r) / sinh r ^ 2 = 1 - (cosh r / sinh r) ^ 2 := by
    field_simp
  rwa [e] at h

/-- ... and for the equidistants. -/
theorem riccati_equi (d : ℝ) : HasDerivAt (fun t => tanh t) (1 - tanh d ^ 2) d := by
  have hc : cosh d ≠ 0 := (cosh_pos d).ne'
  have h := (hasDerivAt_sinh d).div (hasDerivAt_cosh d) hc
  have e : (cosh d * cosh d - sinh d * sinh d) / cosh d ^ 2 = 1 - tanh d ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp
  rw [e] at h
  have hf : (fun t => tanh t) = fun t => sinh t / cosh t := by
    funext t
    exact tanh_eq_sinh_div_cosh t
  rw [hf]
  exact h

/-- A circle bends more than a horocycle ... -/
theorem one_lt_coth {r : ℝ} (hr : 0 < r) : 1 < cosh r / sinh r := by
  have hs : 0 < sinh r := sinh_pos_iff.mpr hr
  rw [lt_div_iff₀ hs]
  linarith [sinh_lt_cosh r]

/-- ... and an equidistant bends less (`tanh d < 1` is Mathlib's `Real.tanh_lt_one`); both
curvatures tend to `1` as the radius and the height grow: the horocycle is their common limit. -/
theorem tendsto_tanh_atTop : Filter.Tendsto tanh Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto (fun x : ℝ => exp (-(2 * x))) Filter.atTop (nhds 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have h2 : Filter.Tendsto (fun x : ℝ => (1 - exp (-(2 * x))) / (1 + exp (-(2 * x))))
      Filter.atTop (nhds ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub h1).div (tendsto_const_nhds.add h1) (by norm_num)
  have e : (fun x : ℝ => (1 - exp (-(2 * x))) / (1 + exp (-(2 * x)))) = tanh := by
    funext x
    have hp : 0 < exp x := exp_pos x
    have e2 : exp (-(2 * x)) = (exp x)⁻¹ * (exp x)⁻¹ := by
      rw [← exp_neg, ← exp_add]
      congr 1
      ring
    rw [tanh_eq, e2, exp_neg]
    field_simp
  rw [e] at h2
  simpa using h2

theorem tendsto_coth_atTop : Filter.Tendsto (fun r : ℝ => cosh r / sinh r) Filter.atTop (nhds 1) := by
  have h := tendsto_tanh_atTop.inv₀ one_ne_zero
  have e : (fun r : ℝ => (tanh r)⁻¹) = fun r : ℝ => cosh r / sinh r := by
    funext r
    rw [tanh_eq_sinh_div_cosh, inv_div]
  rw [e, inv_one] at h
  exact h

/-! ## Epispheres: sections of the hyperboloid of `ℝ^{1,3}` -/

/-- A mirror of the bundle with the pole `w` keeps the level `⟪x, w⟫`. -/
theorem planeMirror_level (u w x : Fin 4 → ℝ) (hu : mink4 u w = 0) :
    mink4 (planeMirror u x) w = mink4 x w := by
  simp only [mink4, planeMirror, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination (-2 * (-(u 0 * x 0) + u 1 * x 1 + u 2 * x 2 + u 3 * x 3)) * hu

/-- The sphere lies on the hyperboloid, on the level `-cosh r` of the pole `(1, 0, 0, 0)`. -/
theorem spherePt_mem (r : ℝ) (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    mink4 (spherePt r n) (spherePt r n) = -1 ∧ mink4 (spherePt r n) ![1, 0, 0, 0] = -cosh r := by
  constructor
  · coords
    linear_combination (sinh r ^ 2) * hn - cosh_sq r
  · coords
    ring

/-- The equidistant surface lies on the hyperboloid, on the level `sinh d` of the pole
`(0, 0, 0, 1)`. (The horosphere `HyperbolicQuantum.horo` is the level `-1` of the lightlike pole
`(1, 0, 0, -1)`: `horo_mem`, `horo_front`.) -/
theorem equiSurfPt_mem (d : ℝ) (p : Fin 3 → ℝ) (hp : mink p p = -1) :
    mink4 (equiSurfPt d p) (equiSurfPt d p) = -1 ∧
      mink4 (equiSurfPt d p) ![0, 0, 0, 1] = sinh d := by
  constructor
  · simp only [mink] at hp
    coords
    linear_combination (cosh d ^ 2) * hp - cosh_sq d
  · coords
    ring

/-- The section of each episphere by the plane `x₂ = 0`, which passes through a line of its
bundle, is the epicycle of the same kind and the same size (Lučić, Theorem 19.1). -/
theorem episphere_sections (r d φ a u : ℝ) :
    spherePt r ![cos φ, 0, sin φ] = slice (circlePt r φ) ∧ horo u 0 = slice (horoPt u) ∧
      equiSurfPt d ![cosh a, sinh a, 0] = slice (equiPt d a) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [spherePt, horo, equiSurfPt, slice,
    circlePt, horoPt, equiPt]

/-- The chords of the sphere of radius `r` are the chords of a Euclidean sphere of radius
`sinh r`: its intrinsic geometry is the round sphere of curvature `1 / sinh² r`. -/
theorem sphere_chord (r : ℝ) (n n' : Fin 3 → ℝ) :
    mink4 (spherePt r n - spherePt r n') (spherePt r n - spherePt r n')
      = sinh r ^ 2 * ((n 0 - n' 0) ^ 2 + (n 1 - n' 1) ^ 2 + (n 2 - n' 2) ^ 2) := by
  coords
  ring

/-- The chords of the equidistant surface of height `d` are the chords of the hyperbolic plane
multiplied by `cosh d`: its intrinsic geometry is the hyperbolic plane of curvature
`-1 / cosh² d` (Lučić, Theorem 32.14). The horosphere is `HyperbolicQuantum.horo_flat`. -/
theorem equiSurf_chord (d : ℝ) (p q : Fin 3 → ℝ) :
    mink4 (equiSurfPt d p - equiSurfPt d q) (equiSurfPt d p - equiSurfPt d q)
      = cosh d ^ 2 * mink (p - q) (p - q) := by
  coords
  ring

/-- Gauss's equation `K = -1 + κ²` with the normal curvatures `coth r`, `1`, `tanh d` of the
three epispheres gives the same curvatures `1 / sinh² r`, `0`, `-1 / cosh² d`. -/
theorem gauss_epispheres (r d : ℝ) (hr : sinh r ≠ 0) :
    -1 + (cosh r / sinh r) ^ 2 = 1 / sinh r ^ 2 ∧ -1 + (1 : ℝ) ^ 2 = 0 ∧
      -1 + tanh d ^ 2 = -(1 / cosh d ^ 2) := by
  have hc : cosh d ≠ 0 := (cosh_pos d).ne'
  refine ⟨?_, by norm_num, ?_⟩
  · rw [div_pow, eq_div_iff (pow_ne_zero 2 hr), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hr)]
    linear_combination cosh_sq r
  · have h : sinh d ^ 2 / cosh d ^ 2 = 1 - 1 / cosh d ^ 2 := by
      rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hc)]
      linear_combination -cosh_sq d
    rw [tanh_eq_sinh_div_cosh, div_pow, h]
    ring

end Epicycles
