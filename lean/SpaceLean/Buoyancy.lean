/-
Buoyancy and the metacentre
(lesson `buoyancy_metacentre_stability`).

* Archimedes' law from the formula of Gauss and Ostrogradsky: the pressure
  of the water on a body cut into blocks lifts it with the weight of the
  displaced water (`archimedes`), pushes it nowhere sideways (`no_side_force`)
  and turns it as one force at the centroid of the displaced volume
  (`buoyancy_moment`); a face in the plane of the water carries nothing
  (`waterplane_no_flux`).
* Heeling at constant volume: a tilted waterplane keeps the volume exactly
  when it passes through the centroid of the waterplane
  (`tilt_through_centroid`); the wedge that goes under carries the second
  moment of the waterplane (`wedge_transfer`, `wedge_rise`).
* The box: the centre of buoyancy of a heeled rectangular section, computed
  exactly (`box_centre`), the second moment of a rectangle
  (`rectangle_moment`), the righting arm to the first order
  (`initial_stability`), a floating beam (`box_upright_iff`,
  `square_upright_iff`).
* Every axis: the second moment about an axis stays between the two
  principal ones (`axis_moment`).
* The distribution of the waterplane: a hull away from the axis
  (`hull_moment`), a catamaran (`catamaran_example`), a plank
  (`plank_example`).
* Weights: a shifted weight (`shift_heel`), a hanging weight acts from its
  point of suspension (`hanging_load`), a free surface and bulkheads
  (`bulkheads`, `cross_bulkheads`).
* Rolling: the harmonic motion and its period (`roll_solution`,
  `roll_period`, `period_ratio`).
* The numbers of the lesson (`iceberg`, `pontoon_numbers`, `inclining_example`,
  `tank_example`, `roll_example`, `turn_example`, `crane_example`,
  `trim_example`).
-/
import Mathlib
import SpaceLean.IntroStokes

namespace Buoyancy

open MeasureTheory Set Real
open scoped Interval RealInnerProductSpace
open IntroVectors (E3)
open IntroStokes

/-! ## Archimedes' law -/

/-- The field `(0, 0, z)`. With the water at rest above the plane `z = 0`
removed, the pressure at the height `z ≤ 0` is `-ρ g z`, so the flux of this
field out of a body is the lift of the water divided by `ρ g`. -/
noncomputable def depthField (p : E3) : E3 := !₂[0, 0, p 2]

/-- The field `(z, 0, 0)`: its flux is the sideways push of the water along
the first axis, divided by `ρ g`. -/
noncomputable def sideField (p : E3) : E3 := !₂[p 2, 0, 0]

/-- The field `(0, -z², y z)`: its flux is the turning moment of the
pressure about the first axis, divided by `ρ g`. -/
noncomputable def momentField (p : E3) : E3 := !₂[0, -(p 2) ^ 2, p 1 * p 2]

private theorem smooth3 {f g h : E3 → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 fun p => (!₂[f p, g p, h p] : E3) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

private theorem depth_smooth : ContDiff ℝ 1 depthField :=
  smooth3 contDiff_const contDiff_const (by fun_prop)

private theorem side_smooth : ContDiff ℝ 1 sideField :=
  smooth3 (by fun_prop) contDiff_const contDiff_const

private theorem moment_smooth : ContDiff ℝ 1 momentField :=
  smooth3 contDiff_const (by fun_prop) (by fun_prop)

private theorem partial_of_line {F : E3 → E3} (hF : ContDiff ℝ 1 F) {p : E3}
    {i j : Fin 3} {c : ℝ}
    (h : ∀ t : ℝ, F (p + t • EuclideanSpace.single j 1) i = F p i + t * c) :
    partialD F i j p = c := by
  refine (partialD_line (hF.differentiable (by norm_num) p) i j).unique ?_
  simp only [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add (F p i)

/-- The field `(0, 0, z)` has the divergence `1`. -/
theorem depthField_divergence (p : E3) : divergence depthField p = 1 := by
  have h0 : partialD depthField 0 0 p = 0 :=
    partial_of_line depth_smooth (fun t => by simp [depthField])
  have h1 : partialD depthField 1 1 p = 0 :=
    partial_of_line depth_smooth (fun t => by simp [depthField])
  have h2 : partialD depthField 2 2 p = 1 :=
    partial_of_line depth_smooth (fun t => by simp [depthField])
  simp [divergence, Fin.sum_univ_three, h0, h1, h2]

/-- The field `(z, 0, 0)` has the divergence `0`. -/
theorem sideField_divergence (p : E3) : divergence sideField p = 0 := by
  have h0 : partialD sideField 0 0 p = 0 :=
    partial_of_line side_smooth (fun t => by simp [sideField])
  have h1 : partialD sideField 1 1 p = 0 :=
    partial_of_line side_smooth (fun t => by simp [sideField])
  have h2 : partialD sideField 2 2 p = 0 :=
    partial_of_line side_smooth (fun t => by simp [sideField])
  simp [divergence, Fin.sum_univ_three, h0, h1, h2]

/-- The field `(0, -z², y z)` has the divergence `y`. -/
theorem momentField_divergence (p : E3) : divergence momentField p = p 1 := by
  have h0 : partialD momentField 0 0 p = 0 :=
    partial_of_line moment_smooth (fun t => by simp [momentField])
  have h1 : partialD momentField 1 1 p = 0 :=
    partial_of_line moment_smooth (fun t => by simp [momentField])
  have h2 : partialD momentField 2 2 p = p 1 :=
    partial_of_line moment_smooth (fun t => by simp [momentField]; ring)
  simp [divergence, Fin.sum_univ_three, h0, h1, h2]

/-- **Archimedes' law.** For a body cut into blocks, the flux of the field
`(0, 0, z)` out through its surface is its volume: the pressure `-ρ g z` of
the water lifts the body with the force `ρ g V`, the weight of the water it
displaces. -/
theorem archimedes {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set E3}
    {φ : ι → ℝ × ℝ × ℝ → E3} (hK : IsBuiltOf K φ) (g : FaceGluing φ) :
    ∑ e ∈ g.innerᶜ, flux depthField (sheet φ e) square = volume.real K := by
  rw [← gauss (F := depthField) isOpen_univ depth_smooth.contDiffOn hK
    (fun _ _ _ => mem_univ _) g]
  simp only [depthField_divergence, setIntegral_const, smul_eq_mul, mul_one]

/-- **The water pushes nowhere sideways**: the flux of `(z, 0, 0)` out of a
body cut into blocks is zero. -/
theorem no_side_force {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set E3}
    {φ : ι → ℝ × ℝ × ℝ → E3} (hK : IsBuiltOf K φ) (g : FaceGluing φ) :
    ∑ e ∈ g.innerᶜ, flux sideField (sheet φ e) square = 0 := by
  rw [← gauss (F := sideField) isOpen_univ side_smooth.contDiffOn hK
    (fun _ _ _ => mem_univ _) g]
  simp [sideField_divergence]

/-- **The lift acts at the centroid of the displaced volume.** The turning
moment of the pressure about the first axis is the integral of `y` over the
body: the moment of the single force `ρ g V` placed at the centroid. -/
theorem buoyancy_moment {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set E3}
    {φ : ι → ℝ × ℝ × ℝ → E3} (hK : IsBuiltOf K φ) (g : FaceGluing φ) :
    ∑ e ∈ g.innerᶜ, flux momentField (sheet φ e) square = ∫ q in K, q 1 := by
  rw [← gauss (F := momentField) isOpen_univ moment_smooth.contDiffOn hK
    (fun _ _ _ => mem_univ _) g]
  simp only [momentField_divergence]

/-- A face that lies in the plane of the water, `z = 0`, carries no flux of
`(0, 0, z)`: the underwater part of a floating body may be closed by its
waterplane. -/
theorem waterplane_no_flux {r : ℝ × ℝ → E3} {U : Set (ℝ × ℝ)}
    (h : ∀ p ∈ U, r p 2 = 0) :
    flux depthField r U = 0 := by
  unfold flux
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro p hp
  have : depthField (r p) = 0 := by
    ext i
    fin_cases i <;> simp [depthField, h p hp]
  rw [this, inner_zero_left]

/-! ## Heeling at constant volume -/

section waterplane

variable {α : Type*} [MeasurableSpace α]

/-- **The axis of a heel passes through the centroid of the waterplane.**
A new plane of the water, at the height `a x + b y + c` over the point
`(x, y)` of the old waterplane, cuts off as much volume as it adds exactly
when it passes through the centroid of the waterplane. -/
theorem tilt_through_centroid (μ : Measure α) [IsFiniteMeasure μ]
    {x y : α → ℝ} (hx : Integrable x μ) (hy : Integrable y μ)
    (hμ : μ.real univ ≠ 0) (a b c : ℝ) :
    ∫ p, (a * x p + b * y p + c) ∂μ = 0 ↔
      a * ((∫ p, x p ∂μ) / μ.real univ)
        + b * ((∫ p, y p ∂μ) / μ.real univ) + c = 0 := by
  have h : ∫ p, (a * x p + b * y p + c) ∂μ =
      a * ∫ p, x p ∂μ + b * ∫ p, y p ∂μ + c * μ.real univ := by
    rw [integral_add (f := fun p => a * x p + b * y p) (g := fun _ => c)
      ((hx.const_mul a).add (hy.const_mul b)) (integrable_const c),
      integral_add (f := fun p => a * x p) (g := fun p => b * y p)
      (hx.const_mul a) (hy.const_mul b),
      integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
    ring
  rw [h]
  constructor
  · intro h0
    field_simp
    linarith
  · intro h0
    field_simp at h0
    linarith

/-- **The transfer of the wedge.** A heel by the small angle `φ` about the
axis `y = 0` raises the water by `φ y` over the point at the distance `y`.
The moment of the added layer about the axis is `φ` times the second moment
of the waterplane. -/
theorem wedge_transfer (μ : Measure α) (y : α → ℝ) (φ : ℝ) :
    ∫ p, y p * (φ * y p) ∂μ = φ * ∫ p, y p ^ 2 ∂μ := by
  rw [← integral_const_mul]
  congr 1
  funext p
  ring

/-- The same layer lifts the centre of buoyancy by the second order: its
moment about the waterplane is `φ² / 2` times the second moment. -/
theorem wedge_rise (μ : Measure α) (y : α → ℝ) (φ : ℝ) :
    ∫ p, (φ * y p) ^ 2 / 2 ∂μ = φ ^ 2 / 2 * ∫ p, y p ^ 2 ∂μ := by
  rw [← integral_const_mul]
  congr 1
  funext p
  ring

end waterplane

/-! ## The box -/

private theorem quad_integral (a b c u v : ℝ) :
    ∫ y in u..v, (a + b * y + c * y ^ 2) =
      a * (v - u) + b * (v ^ 2 - u ^ 2) / 2 + c * (v ^ 3 - u ^ 3) / 3 := by
  have hd : ∀ y ∈ Set.uIcc u v, HasDerivAt
      (fun y : ℝ => a * y + b * y ^ 2 / 2 + c * y ^ 3 / 3)
      (a + b * y + c * y ^ 2) y := by
    intro y _
    have h1 : HasDerivAt (fun y : ℝ => a * y) a y := by
      simpa using (hasDerivAt_id y).const_mul a
    have h2 : HasDerivAt (fun y : ℝ => b * y ^ 2 / 2) (b * y) y := by
      have := ((hasDerivAt_pow 2 y).const_mul b).div_const 2
      refine this.congr_deriv ?_
      norm_num
      ring
    have h3 : HasDerivAt (fun y : ℝ => c * y ^ 3 / 3) (c * y ^ 2) y := by
      have := ((hasDerivAt_pow 3 y).const_mul c).div_const 3
      refine this.congr_deriv ?_
      norm_num
      ring
    exact (h1.add h2).add h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- **The second moment of a rectangle** of length `L` and breadth `B` about
its long axis is `L B³ / 12`. -/
theorem rectangle_moment (L B : ℝ) :
    ∫ y in (-(B / 2))..(B / 2), L * y ^ 2 = L * B ^ 3 / 12 := by
  have h := quad_integral 0 0 L (-(B / 2)) (B / 2)
  simp only [zero_mul, zero_add] at h
  rw [h]
  ring

/-- **A hull away from the axis.** A strip of length `L` and breadth `w`
whose middle line lies at the distance `d` from the axis has the second
moment `L w³ / 12 + L w d²`: its own, and its area times `d²`. -/
theorem hull_moment (L w d : ℝ) :
    ∫ y in (d - w / 2)..(d + w / 2), L * y ^ 2
      = L * w ^ 3 / 12 + L * w * d ^ 2 := by
  have h := quad_integral 0 0 L (d - w / 2) (d + w / 2)
  simp only [zero_mul, zero_add] at h
  rw [h]
  ring

/-- **The centre of buoyancy of a heeled box.** A rectangular section of
breadth `B` floats at the draught `T`; the origin is the middle of the
waterline. Heeled so that the water stands along the line `z = τ y`
(`τ` is the tangent of the angle of heel), the section keeps its underwater
area `B T`, and the centre of that area is the point

  `y = B² / (12 T) · τ`, `z = -T / 2 + B² / (24 T) · τ²`:

a parabola. -/
theorem box_centre {B T : ℝ} (hB : 0 < B) (hT : 0 < T) (τ : ℝ) :
    ∫ y in (-(B / 2))..(B / 2), (T + τ * y) = B * T ∧
    (∫ y in (-(B / 2))..(B / 2), y * (T + τ * y)) / (B * T)
      = B ^ 2 / (12 * T) * τ ∧
    (∫ y in (-(B / 2))..(B / 2), ((τ * y) ^ 2 - T ^ 2) / 2) / (B * T)
      = -(T / 2) + B ^ 2 / (24 * T) * τ ^ 2 := by
  have e1 : (fun y : ℝ => T + τ * y) = fun y => T + τ * y + 0 * y ^ 2 := by
    funext y
    ring
  have e2 : (fun y : ℝ => y * (T + τ * y))
      = fun y => 0 + T * y + τ * y ^ 2 := by
    funext y
    ring
  have e3 : (fun y : ℝ => ((τ * y) ^ 2 - T ^ 2) / 2)
      = fun y => -(T ^ 2 / 2) + 0 * y + τ ^ 2 / 2 * y ^ 2 := by
    funext y
    ring
  rw [e1, e2, e3, quad_integral, quad_integral, quad_integral]
  refine ⟨by ring, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring

/-- **The righting arm to the first order.** The centre of buoyancy of the
box moves along `y = a tan φ`, `z = z₀ + (a / 2) tan² φ`, with `a` the
metacentric radius. The horizontal distance from the centre of gravity, at
the height `z_G` on the centre line, to the vertical through the centre of
buoyancy grows at the rate `a + z₀ - z_G`: the metacentric height. -/
theorem initial_stability (a z₀ zG : ℝ) :
    HasDerivAt (fun φ : ℝ => a * tan φ * cos φ
      + (z₀ + a / 2 * tan φ ^ 2 - zG) * sin φ) (a + z₀ - zG) 0 := by
  have ht : HasDerivAt tan 1 0 := by
    simpa using Real.hasDerivAt_tan (x := 0) (by simp)
  have hc : HasDerivAt cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have h1 : HasDerivAt (fun φ : ℝ => a * tan φ * cos φ) a 0 := by
    have := (ht.const_mul a).mul hc
    refine this.congr_deriv ?_
    simp
  have h2 : HasDerivAt (fun φ : ℝ => (z₀ + a / 2 * tan φ ^ 2 - zG) * sin φ)
      (z₀ - zG) 0 := by
    have := ((((ht.pow 2).const_mul (a / 2)).const_add z₀).sub_const zG).mul hs
    refine this.congr_deriv ?_
    simp
  exact (h1.add h2).congr_deriv (by ring)

/-- **A floating beam.** A beam of rectangular section, breadth `B` and
height `H`, of the density `s` times that of the water, floats at the
draught `s H`. Its metacentric height
`s H / 2 + B² / (12 s H) - H / 2` is positive exactly when
`B² > 6 s (1 - s) H²`. -/
theorem box_upright_iff {B H s : ℝ} (hH : 0 < H) (hs : 0 < s) :
    0 < s * H / 2 + B ^ 2 / (12 * (s * H)) - H / 2 ↔
      6 * s * (1 - s) * H ^ 2 < B ^ 2 := by
  have h : s * H / 2 + B ^ 2 / (12 * (s * H)) - H / 2
      = (B ^ 2 - 6 * s * (1 - s) * H ^ 2) / (12 * (s * H)) := by
    field_simp
    ring
  have hp : 0 < 12 * (s * H) := by positivity
  rw [h, div_pos_iff_of_pos_right hp]
  constructor <;> intro h' <;> linarith

/-- **The square beam** floats with a face up exactly when its relative
density is below `(3 - √3) / 6 ≈ 0.211` or above `(3 + √3) / 6 ≈ 0.789`. -/
theorem square_upright_iff {H s : ℝ} (hH : 0 < H) (hs : 0 < s) :
    0 < s * H / 2 + H ^ 2 / (12 * (s * H)) - H / 2 ↔
      s < (3 - √3) / 6 ∨ (3 + √3) / 6 < s := by
  rw [box_upright_iff hH hs]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hH2 : 0 < H ^ 2 := by positivity
  have key : H ^ 2 - 6 * s * (1 - s) * H ^ 2
      = 6 * H ^ 2 * ((s - (3 - √3) / 6) * (s - (3 + √3) / 6)) := by
    linear_combination (H ^ 2 / 6) * h3
  have h6 : 0 < 6 * H ^ 2 := by positivity
  have hlt : (3 - √3) / 6 < (3 + √3) / 6 := by
    have : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
    linarith
  constructor
  · intro h
    have hpos : 0 < (s - (3 - √3) / 6) * (s - (3 + √3) / 6) := by
      have : 0 < 6 * H ^ 2 * ((s - (3 - √3) / 6) * (s - (3 + √3) / 6)) := by
        linarith
      exact (mul_pos_iff_of_pos_left h6).1 this
    rcases mul_pos_iff.1 hpos with ⟨_, h2⟩ | ⟨h1, _⟩
    · right; linarith
    · left; linarith
  · intro h
    have hpos : 0 < (s - (3 - √3) / 6) * (s - (3 + √3) / 6) := by
      rcases h with h | h
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (by linarith)
    have := mul_pos h6 hpos
    linarith

/-! ## Every axis -/

/-- **The second moment about any axis lies between the two principal
ones.** For a waterplane with the second moments `I_x`, `I_y` and the
product moment `I_xy` about axes through its centroid, the second moment
about the axis turned by `θ` differs from the mean `(I_x + I_y) / 2` by at
most `√(((I_x - I_y) / 2)² + I_xy²)`. -/
theorem axis_moment (Ix Iy Ixy θ : ℝ) :
    |Ix * cos θ ^ 2 + Iy * sin θ ^ 2 - 2 * Ixy * sin θ * cos θ
      - (Ix + Iy) / 2| ≤ √(((Ix - Iy) / 2) ^ 2 + Ixy ^ 2) := by
  apply Real.abs_le_sqrt
  have h := sin_sq_add_cos_sq θ
  have e : Ix * cos θ ^ 2 + Iy * sin θ ^ 2 - 2 * Ixy * sin θ * cos θ
      - (Ix + Iy) / 2 = (Ix - Iy) / 2 * (cos θ ^ 2 - sin θ ^ 2)
        + Ixy * (-(2 * sin θ * cos θ)) := by
    linear_combination ((Ix + Iy) / 2) * h
  have hpq : (cos θ ^ 2 - sin θ ^ 2) ^ 2 + (-(2 * sin θ * cos θ)) ^ 2 = 1 := by
    have : (cos θ ^ 2 - sin θ ^ 2) ^ 2 + (-(2 * sin θ * cos θ)) ^ 2
        = (sin θ ^ 2 + cos θ ^ 2) ^ 2 := by ring
    rw [this, h]
    norm_num
  rw [e]
  generalize cos θ ^ 2 - sin θ ^ 2 = p at hpq
  generalize -(2 * sin θ * cos θ) = q at hpq
  have : ((Ix - Iy) / 2) ^ 2 + Ixy ^ 2
      = (((Ix - Iy) / 2) ^ 2 + Ixy ^ 2) * (p ^ 2 + q ^ 2) := by
    rw [hpq, mul_one]
  rw [this]
  nlinarith [sq_nonneg ((Ix - Iy) / 2 * q - Ixy * p)]

/-! ## Weights -/

/-- **A weight moved across the deck.** The ship of mass `D` and metacentric
height `h` comes to rest at the angle where the righting moment
`D h sin φ` balances the moment `m l cos φ` of the weight `m` moved by `l`:
`tan φ = m l / (D h)`. -/
theorem shift_heel {m l D h φ : ℝ} (hD : 0 < D) (hh : 0 < h)
    (hc : 0 < cos φ) :
    D * h * sin φ = m * l * cos φ ↔ tan φ = m * l / (D * h) := by
  have hDh : D * h ≠ 0 := (mul_pos hD hh).ne'
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hDh]
  constructor <;> intro h' <;> linarith

/-- **A hanging weight acts from its point of suspension.** A weight hangs
on a rope of length `l` from the point `(q₁, q₂)` of the ship. In the heeled
ship the rope points along the true vertical, so the weight is at
`(q₁ + l sin φ, q₂ - l cos φ)`; its horizontal distance from the centre line,
measured along the water, is that of the point of suspension. -/
theorem hanging_load (q₁ q₂ l φ : ℝ) :
    (q₁ + l * sin φ) * cos φ + (q₂ - l * cos φ) * sin φ
      = q₁ * cos φ + q₂ * sin φ := by
  ring

/-- **Longitudinal bulkheads.** A tank of length `l` and breadth `b` has the
free surface of second moment `l b³ / 12`. Divided lengthwise into `n` equal
tanks, the sum of the second moments is `n²` times smaller. -/
theorem bulkheads (l b : ℝ) {n : ℕ} (hn : 0 < n) :
    n * (l * (b / n) ^ 3 / 12) = l * b ^ 3 / 12 / (n : ℝ) ^ 2 := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Transverse bulkheads do not help**: divided crosswise into `n` equal
tanks, the free surface keeps its second moment. -/
theorem cross_bulkheads (l b : ℝ) {n : ℕ} (hn : 0 < n) :
    n * (l / n * b ^ 3 / 12) = l * b ^ 3 / 12 := by
  have : (n : ℝ) ≠ 0 := by positivity
  field_simp

/-! ## Rolling -/

/-- **Rolling is a harmonic motion.** The angle `φ₀ cos ω t` has the
velocity `-φ₀ ω sin ω t` and the acceleration `-ω²` times itself: it solves
`φ'' = -ω² φ`, the equation of a ship of metacentric height `h` and radius
of gyration `j`, with `ω² = g h / j²`. -/
theorem roll_solution (φ₀ ω t : ℝ) :
    HasDerivAt (fun t => φ₀ * cos (ω * t)) (-(φ₀ * ω * sin (ω * t))) t ∧
    HasDerivAt (fun t => -(φ₀ * ω * sin (ω * t)))
      (-ω ^ 2 * (φ₀ * cos (ω * t))) t := by
  have hl : HasDerivAt (fun t : ℝ => ω * t) ω t := by
    simpa using (hasDerivAt_id t).const_mul ω
  constructor
  · have := (hl.cos).const_mul φ₀
    exact this.congr_deriv (by ring)
  · have := ((hl.sin).const_mul (φ₀ * ω)).neg
    exact this.congr_deriv (by ring)

/-- The motion repeats after the time `2π / ω`. -/
theorem roll_period {ω : ℝ} (hω : ω ≠ 0) (φ₀ t : ℝ) :
    φ₀ * cos (ω * (t + 2 * π / ω)) = φ₀ * cos (ω * t) := by
  have : ω * (t + 2 * π / ω) = ω * t + 2 * π := by
    field_simp
  rw [this, cos_add_two_pi]

/-- **Stiff and tender.** The period `2π j / √(g h)` of two loadings of the
same ship, with the metacentric heights `h₁` and `h₂`, are in the ratio
`√(h₂ / h₁)`: four times the height halves the period. -/
theorem period_ratio {g j h₁ h₂ : ℝ} (hg : 0 < g) (hj : 0 < j) (h1 : 0 < h₁)
    (h2 : 0 < h₂) :
    2 * π * j / √(g * h₁) / (2 * π * j / √(g * h₂)) = √(h₂ / h₁) := by
  have hs1 : 0 < √h₁ := Real.sqrt_pos.2 h1
  have hs2 : 0 < √h₂ := Real.sqrt_pos.2 h2
  have hsg : 0 < √g := Real.sqrt_pos.2 hg
  rw [Real.sqrt_mul hg.le, Real.sqrt_mul hg.le, Real.sqrt_div h2.le]
  field_simp

/-! ## The numbers of the lesson -/

/-- **An iceberg**: ice of `917 kg/m³` in sea water of `1025 kg/m³` keeps
`89.5 %` of its volume under water. -/
theorem iceberg : (0.894 : ℝ) < 917 / 1025 ∧ (917 : ℝ) / 1025 < 0.895 := by
  norm_num

/-- **The pontoon** `60 × 10 m` at the draught `2.5 m`, with the centre of
gravity `3 m` above the keel: the volume, the two metacentric radii and the
metacentric height `KB + BM - KG`. -/
theorem pontoon_numbers :
    (60 : ℝ) * 10 * 2.5 = 1500 ∧
    (10 : ℝ) ^ 2 / (12 * 2.5) = 10 / 3 ∧
    (60 : ℝ) ^ 2 / (12 * 2.5) = 120 ∧
    (2.5 : ℝ) / 2 + 10 / 3 - 3 = 19 / 12 ∧
    (1.583 : ℝ) < 19 / 12 ∧ (19 : ℝ) / 12 < 1.584 := by
  norm_num

/-- **A catamaran**: two hulls `60 × 2 m` with the middle lines `8 m` apart
have the second moment `3920 m⁴`, and one hull `60 × 4 m` of the same area
has `320 m⁴`: `12.25` times less. -/
theorem catamaran_example :
    (60 : ℝ) * 4 ^ 3 / 12 = 320 ∧
    2 * ((60 : ℝ) * 2 ^ 3 / 12 + 60 * 2 * 4 ^ 2) = 3920 ∧
    (3920 : ℝ) / 320 = 12.25 := by
  norm_num

/-- **A plank** `0.30 × 0.05 m` of half the density of water: lying flat it
has the metacentric height `0.2875 m`; on its edge the condition of
`box_upright_iff` fails. -/
theorem plank_example :
    (0.5 : ℝ) * 0.05 / 2 + 0.30 ^ 2 / (12 * (0.5 * 0.05)) - 0.05 / 2 = 0.2875 ∧
    ¬ (6 * (0.5 : ℝ) * (1 - 0.5) * 0.30 ^ 2 < 0.05 ^ 2) := by
  norm_num

/-- **The inclining experiment**: `10 t` moved `8 m` across the pontoon of
`1500 t` with the metacentric height `19/12 m` gives
`tan φ = 16 / 475 ≈ 0.0337`; read backwards, the measured tangent gives the
metacentric height. -/
theorem inclining_example :
    (10 : ℝ) * 8 / (1500 * (19 / 12)) = 16 / 475 ∧
    (0.0336 : ℝ) < 16 / 475 ∧ (16 : ℝ) / 475 < 0.0337 ∧
    (10 : ℝ) * 8 / (1500 * (16 / 475)) = 19 / 12 := by
  norm_num

/-- **A tank with a free surface**, `20 × 8 m`, of fresh water in fresh
water: the metacentric height falls by `0.569 m`, to `1.014 m`; with one
longitudinal bulkhead it falls by `0.142 m` only. -/
theorem tank_example :
    (20 : ℝ) * 8 ^ 3 / 12 / 1500 = 128 / 225 ∧
    (0.568 : ℝ) < 128 / 225 ∧ (128 : ℝ) / 225 < 0.569 ∧
    (1.014 : ℝ) < 19 / 12 - 128 / 225 ∧ (19 : ℝ) / 12 - 128 / 225 < 1.015 ∧
    (0.142 : ℝ) < 128 / 225 / 2 ^ 2 ∧ (128 : ℝ) / 225 / 2 ^ 2 < 0.143 := by
  norm_num

/-- **The period of rolling** of the pontoon, with the radius of gyration
`3.5 m`: between `5.57 s` and `5.59 s`. -/
theorem roll_example :
    5.57 < 2 * π * 3.5 / √(9.81 * (19 / 12)) ∧
    2 * π * 3.5 / √(9.81 * (19 / 12)) < 5.59 := by
  have hlo : (3.941 : ℝ) < √(9.81 * (19 / 12)) := by
    apply Real.lt_sqrt_of_sq_lt
    norm_num
  have hhi : √(9.81 * (19 / 12)) < (3.942 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < √(9.81 * (19 / 12)) := by linarith
  have h1 := Real.pi_gt_d6
  have h2 := Real.pi_lt_d6
  constructor
  · rw [lt_div_iff₀ hpos]
    nlinarith
  · rw [div_lt_iff₀ hpos]
    nlinarith

/-- **A turn**: at `6 m/s` on a circle of radius `150 m`, with the arm
`1.75 m` between the centre of gravity and the middle of the draught, the
pontoon heels by `0.027 rad`, about `1.5°`. -/
theorem turn_example :
    (0.0270 : ℝ) < 6 ^ 2 * 1.75 / (9.81 * 150 * (19 / 12)) ∧
    (6 : ℝ) ^ 2 * 1.75 / (9.81 * 150 * (19 / 12)) < 0.0271 := by
  norm_num

/-- **A crane**: `20 t` lifted off the deck hang from the tip of the crane,
`11 m` above the place where they lay: the metacentric height falls at once
by `0.147 m`. -/
theorem crane_example :
    (20 : ℝ) * 11 / 1500 = 11 / 75 ∧ (0.146 : ℝ) < 11 / 75 ∧
    (11 : ℝ) / 75 < 0.147 := by
  norm_num

/-- **Trim**: `10 t` moved `40 m` along the pontoon. The longitudinal
metacentric height is `1.25 + 120 - 3 = 118.25 m`, the angle of trim
`0.00226 rad`, and the difference of the draughts at the ends `0.135 m`. -/
theorem trim_example :
    (2.5 : ℝ) / 2 + 120 - 3 = 118.25 ∧
    (0.00225 : ℝ) < 10 * 40 / (1500 * 118.25) ∧
    (10 : ℝ) * 40 / (1500 * 118.25) < 0.00226 ∧
    (0.135 : ℝ) < 60 * (10 * 40 / (1500 * 118.25)) ∧
    (60 : ℝ) * (10 * 40 / (1500 * 118.25)) < 0.136 := by
  norm_num

end Buoyancy
