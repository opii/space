import Mathlib
import SpaceLean.ForceCurvature
import SpaceLean.Surfaces

/-!
# Gauss–Bonnet at work: area is defect (lesson `gauss_bonnet`)

* **The half-plane.** The metric `(dx² + dy²) / y²` has the curvature `-1`
  (`halfplane_curvature`), a vertical strip above the height `c` has the area `dx / c`
  (`strip_area`), and the triangle with one vertex at infinity, above the unit half-circle between
  `x = -cos α` and `x = cos β`, has the area `π - α - β` (`area_one_ideal`); for `α = β = 0` it is
  the ideal triangle of the area `π` (`ideal_triangle_area`). A triangle with three ordinary
  vertices is a difference of two such triangles (`triangle_from_ideal`).
* **The ideal triangle** is thin: the top of one side lies at the distance `log (1 + √2)` from
  the other two (`ideal_thin`), and its inscribed circle has the radius `log 3 / 2`
  (`ideal_incircle`).
* **The sphere.** A lune of the angle `α` has the area `2 α R²` (`lune_area`); three pairs of lunes
  give Girard's theorem (`girard`).
* **Polygons.** The angle sum of a geodesic polygon (`polygon_angle_sum`), the areas of the
  right-angled pentagon and of the octagon with the angles `π/4` (`pentagon_area`,
  `octagon_area`), the size of that octagon (`octagon_radius`), the triangle `(2, 3, 7)` and
  Hurwitz's number `84 (g - 1)` (`triangle_237`, `hurwitz_count`), and the three discs of
  constant curvature (`disc_sphere`, `disc_plane`, `disc_hyperbolic`).
* **Closed surfaces.** The count that turns the formulas of the faces of a map into
  `2π (V - E + F)` (`triangulation_count`), the total curvature `4π` of the round sphere
  (`sphere_total`) and `0` of the torus of revolution, with `+4π` on its outer half and `-4π` on
  its inner half (`torus_total`, `torus_outer`, `torus_inner`).

* **Gauss's proof** in geodesic polar coordinates (lesson `ehg_exponential_map_curvatures`): Jacobi's equation turns the curvature
  inside a radius into the slope at the rim (`disc_by_jacobi`), the angle of a geodesic with the
  rays turns at the rate `-f_r` (`sector_angle_sum`), and together they give the angle sum of a
  triangle with a vertex at the pole (`polar_triangle`); the bigon (`bigon`, `bigon_sphere`) and
  the cap of a paraboloid (`paraboloid_cap_curvature`, `paraboloid_cap`).

The Gauss–Bonnet theorem itself is cited on the page: Mathlib has neither the curvature of a
surface nor the geodesic curvature of a curve yet.
-/

open Real MeasureTheory Set intervalIntegral

namespace GaussBonnet

/-! ## The half-plane: area is defect -/

/-- The metric `(dx² + dy²) / y²` of the half-plane has the curvature `-1`, by the formula of a
conformal metric of RP `conformal-curvature`. -/
theorem halfplane_curvature (y : ℝ) (hy : y ≠ 0) :
    ForceCurvature.gaussCurvConformal (1 / y ^ 2) 0 (-2 / y ^ 3) 0 (6 / y ^ 4)
      = -1 := by
  unfold ForceCurvature.gaussCurvConformal
  field_simp
  ring

/-- **A vertical strip.** With the area element `dx dy / y²`, the strip of the width `dx` above the
height `c` has the area `dx / c`. -/
theorem strip_area {c : ℝ} (hc : 0 < c) : ∫ y in Ioi c, 1 / y ^ 2 = 1 / c := by
  have h := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hc
  have e : ∀ y ∈ Ioi c, y ^ (-2 : ℝ) = 1 / y ^ 2 := by
    intro y hy
    have hy0 : 0 < y := lt_trans hc hy
    rw [rpow_neg hy0.le, one_div]
    norm_cast
  rw [← setIntegral_congr_fun measurableSet_Ioi e, h]
  have e2 : (-2 : ℝ) + 1 = -1 := by norm_num
  rw [e2, rpow_neg_one]
  field_simp

/-- **A triangle with a vertex at infinity.** The region above the unit half-circle between the
lines `x = -cos α` and `x = cos β` is a triangle with the angles `α`, `β` and `0`. Its area, the
integral of the strips `dx / √(1 - x²)`, is the defect `π - α - β`. -/
theorem area_one_ideal {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : α + β ≤ π) :
    ∫ x in (-cos α)..(cos β), 1 / √(1 - x ^ 2) = π - α - β := by
  have hab : -cos α ≤ cos β := by
    have := cos_le_cos_of_nonneg_of_le_pi hβ (by linarith : π - α ≤ π) (by linarith : β ≤ π - α)
    rwa [cos_pi_sub] at this
  have hne : ∀ x ∈ Ioo (-cos α) (cos β), x ≠ -1 ∧ x ≠ 1 := by
    intro x hx
    have h1 := neg_one_le_cos α
    have h2 := cos_le_one α
    have h3 := cos_le_one β
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hderiv : ∀ x ∈ Ioo (-cos α) (cos β), HasDerivAt arcsin (1 / √(1 - x ^ 2)) x :=
    fun x hx => hasDerivAt_arcsin (hne x hx).1 (hne x hx).2
  have hint : IntervalIntegrable (fun x : ℝ => 1 / √(1 - x ^ 2)) volume (-cos α) (cos β) := by
    apply intervalIntegrable_deriv_of_nonneg (g := arcsin) continuous_arcsin.continuousOn
    · intro x hx
      rw [min_eq_left hab, max_eq_right hab] at hx
      exact hderiv x hx
    · intro x _
      positivity
  rw [integral_eq_sub_of_hasDerivAt_of_le hab continuous_arcsin.continuousOn hderiv hint,
    arcsin_neg, arcsin_eq_pi_div_two_sub_arccos, arcsin_eq_pi_div_two_sub_arccos,
    arccos_cos hβ (by linarith), arccos_cos hα (by linarith)]
  ring

/-- **The ideal triangle** between the lines `x = -1`, `x = 1` and the unit half-circle has the
area `π`, although it reaches infinity at its three vertices. -/
theorem ideal_triangle_area : ∫ x in (-1 : ℝ)..1, 1 / √(1 - x ^ 2) = π := by
  have h := area_one_ideal (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) (by linarith [pi_pos])
  simpa using h

/-- **Any triangle is a difference.** Extend the side `AB` beyond `B` to its end `D` at infinity.
The triangles `ACD` and `BCD` have a vertex at infinity; with the angle `φ` of `BCD` at `C`, their
areas `π - α - (γ + φ)` and `π - (π - β) - φ` differ by `π - α - β - γ`. -/
theorem triangle_from_ideal (α β γ φ : ℝ) :
    (π - α - (γ + φ)) - (π - (π - β) - φ) = π - α - β - γ := by
  ring

/-- For the curvature `-1/k²` all lengths are multiplied by `k` and the areas by `k²`:
the triangle with the angles `α`, `β`, `γ` has the area `k² (π - α - β - γ)`, the total curvature
`-(π - α - β - γ)`. -/
theorem defect_scaling (k α β γ : ℝ) (hk : k ≠ 0) :
    -1 / k ^ 2 * (k ^ 2 * (π - α - β - γ)) = α + β + γ - π := by
  field_simp
  ring

/-! ## The ideal triangle is thin -/

/-- The top `(0, 1)` of the side on the unit half-circle is at the distance `arsinh 1` from the
side `x = 1`, and `arsinh 1 = log (1 + √2)`. -/
theorem ideal_thin : arsinh 1 = log (1 + √2) := by
  unfold arsinh
  norm_num

/-- **The inscribed circle.** The Euclidean circle with the centre `(0, 2)` and the radius `1`
touches the lines `x = ±1` and the unit half-circle. As a hyperbolic circle its centre is
`(0, √3)` and its radius `r = log 3 / 2`: the Euclidean centre is at the height `√3 cosh r = 2`
and the Euclidean radius is `√3 sinh r = 1`. -/
theorem ideal_incircle : √3 * cosh (log 3 / 2) = 2 ∧ √3 * sinh (log 3 / 2) = 1 := by
  have h3 : (0 : ℝ) ≤ 3 := by norm_num
  have hs : √3 * √3 = 3 := mul_self_sqrt h3
  have hpos : 0 < √3 := sqrt_pos.mpr (by norm_num)
  have e1 : exp (log 3 / 2) = √3 := by
    rw [exp_half, exp_log (by norm_num)]
  have e2 : exp (-(log 3 / 2)) = 1 / √3 := by
    rw [exp_neg, e1, one_div]
  constructor
  · rw [cosh_eq, e1, e2]
    field_simp
    nlinarith
  · rw [sinh_eq, e1, e2]
    field_simp
    nlinarith

/-! ## The sphere: area is excess -/

/-- **A lune** between two half great circles that meet under the angle `α` on the sphere of the
radius `R` has the area `2 α R²`. -/
theorem lune_area (R α : ℝ) :
    ∫ _φ in (0 : ℝ)..α, ∫ θ in (0 : ℝ)..π, R ^ 2 * sin θ = 2 * α * R ^ 2 := by
  have h : ∫ θ in (0 : ℝ)..π, R ^ 2 * sin θ = 2 * R ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_sin]
    simp
    ring
  rw [h, intervalIntegral.integral_const]
  simp
  ring

/-- **Girard's theorem.** The three pairs of lunes of a triangle cover the sphere, and they cover
the triangle and its antipodal triangle three times instead of once. Hence the area `A` of the
triangle is `R²` times the excess of its angles. -/
theorem girard {R A α β γ : ℝ}
    (h : 2 * (2 * α * R ^ 2) + 2 * (2 * β * R ^ 2) + 2 * (2 * γ * R ^ 2)
      = 4 * π * R ^ 2 + 4 * A) :
    A = R ^ 2 * (α + β + γ - π) := by
  linarith

/-- The octant, with three right angles, is one eighth of the sphere. -/
theorem octant (R : ℝ) : R ^ 2 * (π / 2 + π / 2 + π / 2 - π) = 4 * π * R ^ 2 / 8 := by
  ring

/-! ## Polygons -/

/-- **A geodesic polygon.** If the curvature `C` inside and the exterior angles `π - α i` of a
polygon with `n` geodesic sides add up to `2π`, its interior angles add up to `(n - 2) π + C`. -/
theorem polygon_angle_sum {n : ℕ} (α : Fin n → ℝ) (C : ℝ)
    (h : C + ∑ i, (π - α i) = 2 * π) :
    ∑ i, α i = (n - 2) * π + C := by
  rw [Finset.sum_sub_distrib] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  linarith

/-- A regular polygon with `n` sides and the angle `α` in the hyperbolic plane of the curvature
`-1` has the area `(n - 2) π - n α`: the right-angled pentagon has the area `π/2`. -/
theorem pentagon_area : ((5 : ℝ) - 2) * π - 5 * (π / 2) = π / 2 := by
  ring

/-- The regular octagon with the angles `π/4` has the area `4π`. Glued along the word of
`Surfaces.chi_genus_two` it is a closed surface with `χ = -2`, and `4π = -2π χ`. -/
theorem octagon_area : ((8 : ℝ) - 2) * π - 8 * (π / 4) = 4 * π ∧ (4 : ℝ) * π = -(2 * π * (-2)) := by
  constructor <;> ring

/-- **The size of the octagon.** Its vertices lie at the distance `R` from the centre with
`cosh R = cot² (π/8) = 3 + 2√2`, and on Poincaré's disc at the Euclidean distance `tanh (R/2)` with
`tanh² (R/2) = (cosh R - 1) / (cosh R + 1) = √2 / 2`. -/
theorem octagon_radius :
    (cos (π / 8) / sin (π / 8)) ^ 2 = 3 + 2 * √2
      ∧ (3 + 2 * √2 - 1) / (3 + 2 * √2 + 1) = √2 / 2 := by
  have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have hpos : 0 < √2 := sqrt_pos.mpr (by norm_num)
  have hlt : √2 < 2 := by nlinarith
  constructor
  · rw [cos_pi_div_eight, sin_pi_div_eight, div_pow, div_pow, div_pow, sq_sqrt (by positivity),
      sq_sqrt (by linarith)]
    have : (2 : ℝ) - √2 ≠ 0 := by linarith
    field_simp
    nlinarith
  · have : (3 : ℝ) + 2 * √2 + 1 ≠ 0 := by positivity
    field_simp
    nlinarith

/-- The triangle with the angles `π/2`, `π/3`, `π/7` has the area `π/42`. -/
theorem triangle_237 : π - π / 2 - π / 3 - π / 7 = π / 42 := by
  ring

/-- **Hurwitz's number.** A closed surface of the genus `g` and the curvature `-1` has the area
`4π (g - 1)`; two triangles `(2, 3, 7)`, the smallest tile of a group of motions that keep the
orientation, fit into it `84 (g - 1)` times. -/
theorem hurwitz_count (g : ℝ) :
    4 * π * (g - 1) / (2 * (π / 42)) = 84 * (g - 1) := by
  have := pi_pos.ne'
  field_simp
  ring

/-- **A disc on the sphere.** On the unit sphere the disc of the radius `r` has the area
`2π (1 - cos r)` and its rim, of the length `2π sin r`, has the geodesic curvature `cot r`:
curvature inside plus turning of the rim is `2π`. -/
theorem disc_sphere (r : ℝ) (hr : sin r ≠ 0) :
    1 * (2 * π * (1 - cos r)) + cos r / sin r * (2 * π * sin r) = 2 * π := by
  field_simp
  ring

/-- **A disc in the plane**: no curvature inside, and the rim turns by `(1/r) · 2π r = 2π`. -/
theorem disc_plane (r : ℝ) (hr : r ≠ 0) : 0 * (π * r ^ 2) + 1 / r * (2 * π * r) = 2 * π := by
  field_simp
  ring

/-- **A disc in the hyperbolic plane**: the area is `2π (cosh r - 1)`, the rim has the length
`2π sinh r` and the geodesic curvature `coth r`; the rim turns by more than `2π`, and the
curvature inside takes the surplus back. -/
theorem disc_hyperbolic (r : ℝ) (hr : sinh r ≠ 0) :
    -1 * (2 * π * (cosh r - 1)) + cosh r / sinh r * (2 * π * sinh r) = 2 * π := by
  field_simp
  ring

/-! ## Gauss's proof in geodesic polar coordinates (lesson `ehg_exponential_map_curvatures`) -/

/-- In geodesic polar coordinates `ds² = dr² + f² dθ²` Jacobi's equation `f'' = -K f` with
`f'(0) = 1` turns the curvature inside the radius `R` into the slope at the rim:
`∫₀ᴿ K f dr = 1 - f'(R)`. -/
theorem disc_by_jacobi (K f f' : ℝ → ℝ) (R : ℝ)
    (hf' : ∀ r, HasDerivAt f' (-(K r * f r)) r) (h0 : f' 0 = 1)
    (hint : IntervalIntegrable (fun r => K r * f r) volume 0 R) :
    ∫ r in (0:ℝ)..R, K r * f r = 1 - f' R := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -f' r)
    (f' := fun r => K r * f r) (a := 0) (b := R)
    (fun r _ => ((hf' r).neg).congr_deriv (neg_neg _)) hint
  rw [h, h0]; ring

/-- Along a geodesic the angle `φ` with the radial direction obeys `dφ/dθ = -F`, where `F` is the
slope `f_r` on the geodesic; so `∫ (1 - F) dθ` is the opening at the pole plus the change of `φ`. -/
theorem sector_angle_sum (F φ : ℝ → ℝ) (θ₁ θ₂ : ℝ)
    (hφ : ∀ θ, HasDerivAt φ (-F θ) θ)
    (hint : IntervalIntegrable F volume θ₁ θ₂) :
    ∫ θ in θ₁..θ₂, (1 - F θ) = (θ₂ - θ₁) + (φ θ₂ - φ θ₁) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => -φ θ)
    (f' := F) (a := θ₁) (b := θ₂)
    (fun θ _ => ((hφ θ).neg).congr_deriv (neg_neg _)) hint
  rw [intervalIntegral.integral_sub (by simp) hint, h]
  simp; ring

/-- **Gauss's proof for a triangle with a vertex at the pole.** The sides are the rays `θ₁`, `θ₂`
and a geodesic `r = ρ(θ)`. If `f` solves Jacobi's equation along every ray and the angle `φ` of
the geodesic with the rays obeys `dφ/dθ = -f_r`, then the curvature inside, integrated first along
the rays and then across them, is `α + β + γ - π` for the angles `α = θ₂ - θ₁` at the pole,
`β = π - φ(θ₁)` and `γ = φ(θ₂)`. -/
theorem polar_triangle (K f fr : ℝ → ℝ → ℝ) (ρ φ : ℝ → ℝ) (θ₁ θ₂ α β γ : ℝ)
    (hJ : ∀ θ r, HasDerivAt (fr θ) (-(K θ r * f θ r)) r) (h0 : ∀ θ, fr θ 0 = 1)
    (hr : ∀ θ, IntervalIntegrable (fun r => K θ r * f θ r) volume 0 (ρ θ))
    (hφ : ∀ θ, HasDerivAt φ (-fr θ (ρ θ)) θ)
    (hθ : IntervalIntegrable (fun θ => fr θ (ρ θ)) volume θ₁ θ₂)
    (hα : α = θ₂ - θ₁) (hβ : β = π - φ θ₁) (hγ : γ = φ θ₂) :
    ∫ θ in θ₁..θ₂, ∫ r in (0:ℝ)..(ρ θ), K θ r * f θ r = α + β + γ - π := by
  have inner : ∀ θ, ∫ r in (0:ℝ)..(ρ θ), K θ r * f θ r = 1 - fr θ (ρ θ) := fun θ =>
    disc_by_jacobi (K θ) (f θ) (fr θ) (ρ θ) (hJ θ) (h0 θ) (hr θ)
  simp_rw [inner]
  rw [sector_angle_sum (fun θ => fr θ (ρ θ)) φ θ₁ θ₂ hφ hθ, hα, hβ, hγ]
  ring

/-- A bigon is a triangle whose third angle is straight: its total curvature is the sum of its two
angles, so it is positive. Where `K ≤ 0` two geodesics that part never meet again. -/
theorem bigon {C α β : ℝ} (h : C = α + β + π - π) (hα : 0 < α) (hβ : 0 < β) : 0 < C := by
  rw [h]; linarith

/-- On the sphere of the radius `R` the bigon is the lune: its total curvature, `1/R²` times the
area `2αR²`, is `α + α`. -/
theorem bigon_sphere (R α : ℝ) (hR : R ≠ 0) : 1 / R ^ 2 * (2 * α * R ^ 2) = α + α := by
  field_simp; ring

/-- The cap of the paraboloid `z = r²/2` over the unit disc: the curvature `K = (1 + r²)⁻²` against
the area element `r √(1 + r²) dr dθ` integrates along a meridian to `1 - 1/√2`. -/
theorem paraboloid_cap_curvature :
    ∫ r in (0:ℝ)..1, r / ((1 + r ^ 2) * √(1 + r ^ 2)) = 1 - 1 / √2 := by
  have hpos : ∀ r : ℝ, 0 < 1 + r ^ 2 := fun r => by positivity
  have hd : ∀ r : ℝ, HasDerivAt (fun r : ℝ => -(1 / √(1 + r ^ 2)))
      (r / ((1 + r ^ 2) * √(1 + r ^ 2))) r := by
    intro r
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have h2 := h1.sqrt (hpos r).ne'
    have hs : √(1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.2 (hpos r)).ne'
    have h3 := ((hasDerivAt_const r (1:ℝ)).div h2 hs).neg
    refine h3.congr_deriv ?_
    have hsq : √(1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (hpos r).le
    field_simp
    rw [hsq]; ring
  have hc : Continuous fun r : ℝ => r / ((1 + r ^ 2) * √(1 + r ^ 2)) := by
    refine continuous_id.div ((continuous_const.add (continuous_pow 2)).mul
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))) fun r => ?_
    exact mul_ne_zero (hpos r).ne' (Real.sqrt_pos.2 (hpos r)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hc.intervalIntegrable _ _)]
  norm_num
  ring

/-- The same cap by the whole theorem: curvature inside `2π (1 - 1/√2)` plus the turning of the
rim `2π/√2` is one full turn. -/
theorem paraboloid_cap : 2 * π * (1 - 1 / √2) + 2 * π * (1 / √2) = 2 * π := by ring

/-! ## Closed surfaces -/

/-- **The count.** Cut a closed surface into `F` polygons with `E` edges and `V` vertices. Each
face obeys `C_f + Σ (π - α) = 2π`, the geodesic curvatures of the edges cancel in pairs, the faces
have `2E` corners in all, and the angles add up to `S = 2π V` around the vertices. Then the total
curvature `C` is `2π (V - E + F)`. -/
theorem triangulation_count {V E F S C : ℝ}
    (faces : C + (π * (2 * E) - S) = 2 * π * F) (vertices : S = 2 * π * V) :
    C = 2 * π * (V - E + F) := by
  rw [vertices] at faces
  linarith

/-- The total curvature of the round sphere of the radius `R` is `4π`. -/
theorem sphere_total (R : ℝ) (hR : R ≠ 0) :
    ∫ _φ in (0 : ℝ)..(2 * π), ∫ θ in (0 : ℝ)..π, 1 / R ^ 2 * (R ^ 2 * sin θ) = 4 * π := by
  have e : ∀ θ : ℝ, 1 / R ^ 2 * (R ^ 2 * sin θ) = sin θ := by
    intro θ
    field_simp
  simp only [e, integral_sin, intervalIntegral.integral_const]
  simp
  ring

/-- **The torus of revolution** with the radii `r < R`: the curvature `cos v / (r (R + r cos v))`
times the area element `r (R + r cos v) du dv` is `cos v du dv`. -/
theorem torus_density {R r v : ℝ} (hr : 0 < r) (hR : r < R) :
    cos v / (r * (R + r * cos v)) * (r * (R + r * cos v)) = cos v := by
  have h1 := neg_one_le_cos v
  have h2 : 0 < R + r * cos v := by nlinarith
  have h3 : r * (R + r * cos v) ≠ 0 := by positivity
  exact div_mul_cancel₀ _ h3

/-- The total curvature of the torus is zero. -/
theorem torus_total :
    ∫ _u in (0 : ℝ)..(2 * π), ∫ v in (0 : ℝ)..(2 * π), cos v = 0 := by
  simp [integral_cos]

/-- The outer half of the torus, `-π/2 ≤ v ≤ π/2`, carries the total curvature `4π`, as much as a
sphere. -/
theorem torus_outer :
    ∫ _u in (0 : ℝ)..(2 * π), ∫ v in (-(π / 2))..(π / 2), cos v = 4 * π := by
  simp [integral_cos]
  ring

/-- The inner half, `π/2 ≤ v ≤ 3π/2`, carries `-4π`. -/
theorem torus_inner :
    ∫ _u in (0 : ℝ)..(2 * π), ∫ v in (π / 2)..(3 * π / 2), cos v = -(4 * π) := by
  have h : sin (3 * π / 2) = -1 := by
    have e : 3 * π / 2 = π / 2 + π := by ring
    rw [e, sin_add_pi, sin_pi_div_two]
  simp [integral_cos, h]
  ring

/-- A closed surface of the genus `g` has `2π χ = 4π (1 - g)`; with the curvature `-1` its area is
`4π (g - 1)`. -/
theorem genus_area (g : ℝ) : -(2 * π * (2 - 2 * g)) = 4 * π * (g - 1) := by
  ring

end GaussBonnet
