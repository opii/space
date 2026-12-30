import Mathlib
import SpaceLean.Epicycles
import SpaceLean.Riemann

/-!
# Epicycles and epispheres, all at once

`Epicycles.lean` computes with the three standard curves of the hyperbolic plane. Here one statement
covers all of them, in the plane and in a space of any dimension. The points of the hyperbolic space
are the vectors `x` of a space `V` with `⟪x, x⟫ = -1`, where `⟪·, ·⟫` is a symmetric bilinear form
`B`; the hyperbolic plane is the case `dim V = 3`, with the form of `Epicycles.lean` (`plane`).

* **The pole** (`On`): an epicycle, or an episphere, is a level `⟪x, w⟫ = κ` of a vector with
  `⟪w, w⟫ = 1 - κ²`, and `κ` is its curvature. Circles and spheres have `κ = coth r`, horocycles and
  horospheres `κ = 1`, equidistant curves and surfaces `κ = tanh d` (`sphere_iff`, `horo_iff`,
  `equidistant_iff`), and there are no others (`kinds`).
* **Mirrors** (`mirror_on`, `mirror_between`): the mirrors of the bundle draw the episphere from any
  one of its points.
* **The tangent–chord law** (`tangent_chord`, `curvature_limit`), and Euclid's case
  (`euclid_tangent_chord`).
* **The moving frame** (`frame_equations`) and the converse (`constant_curvature`): a curve of
  constant geodesic curvature is an arc of an epicycle, because `N - κP` does not change.
* **Epispheres in any dimension**: every point is umbilic (`umbilic`), plane sections are epicycles
  (`plane_section`), and the curvature inside is the constant `-1 + κ²` (`episphere_curvature`), by
  Gauss's equation of `Riemann.lean`.
-/

open Set Filter Topology Real

set_option maxSynthPendingDepth 3

namespace Epispheres

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ}
  {w x y P Q T N : V} {κ r d s : ℝ}

/-! ## The pole -/

/-- The point `x` of the hyperboloid `⟪x, x⟫ = -1` lies on the **epicycle** (in a plane) or the
**episphere** (in space) with the pole `w` and the curvature `κ`: it is at the level `⟪x, w⟫ = κ`,
and the pole is normalized by `⟪w, w⟫ = 1 - κ²`. -/
structure On (B : V →L[ℝ] V →L[ℝ] ℝ) (w : V) (κ : ℝ) (x : V) : Prop where
  sheet : B x x = -1
  level : B x w = κ
  pole : B w w = 1 - κ ^ 2

/-- **A circle or a sphere** of radius `r` with the centre `C`, `cosh d(x, C) = -⟪x, C⟫`: its
curvature is `coth r`. -/
theorem sphere_iff {C : V} (hr : 0 < r) (hC : B C C = -1) (hx : B x x = -1) :
    -B x C = cosh r ↔ On B (-(sinh r)⁻¹ • C) (cosh r / sinh r) x := by
  have hs : sinh r ≠ 0 := (sinh_pos_iff.2 hr).ne'
  constructor
  · intro h
    refine ⟨hx, ?_, ?_⟩
    · simp only [map_smul, smul_eq_mul]
      rw [← h]; ring
    · simp only [map_smul, smul_apply, smul_eq_mul, hC]
      field_simp
      linear_combination cosh_sq r
  · intro h
    have h1 := h.level
    simp only [map_smul, smul_eq_mul] at h1
    field_simp at h1
    linarith

/-- **An equidistant curve or surface** at the height `d` over the line, or plane, `u⊥`. The height
of a point `x` is given by `sinh d = ⟪x, u⟫`, and the curvature is `tanh d`. -/
theorem equidistant_iff {u : V} (hu : B u u = 1) (hx : B x x = -1) :
    B x u = sinh d ↔ On B ((cosh d)⁻¹ • u) (tanh d) x := by
  have hc : cosh d ≠ 0 := (cosh_pos d).ne'
  rw [tanh_eq_sinh_div_cosh]
  constructor
  · intro h
    refine ⟨hx, ?_, ?_⟩
    · simp only [map_smul, smul_eq_mul]
      rw [h]; ring
    · simp only [map_smul, smul_apply, smul_eq_mul, hu]
      field_simp
      linear_combination -cosh_sq d
  · intro h
    have h1 := h.level
    simp only [map_smul, smul_eq_mul] at h1
    field_simp at h1
    linarith

/-- **A horocycle or a horosphere**: a level of a vector on the light cone. The curvature is `1`. -/
theorem horo_iff (hs : s ≠ 0) (hw : B w w = 0) (hx : B x x = -1) :
    B x w = s ↔ On B (s⁻¹ • w) 1 x := by
  constructor
  · intro h
    refine ⟨hx, ?_, ?_⟩
    · simp only [map_smul, smul_eq_mul, h]
      field_simp
    · simp [hw]
  · intro h
    have h1 := h.level
    simp only [map_smul, smul_eq_mul] at h1
    field_simp at h1
    linarith

/-- **There are no other epicycles**: the curvature decides which of the three it is. -/
theorem kinds (hκ : 0 ≤ κ) (hw : B w w = 1 - κ ^ 2) :
    (κ < 1 → ∃ u d, 0 ≤ d ∧ B u u = 1 ∧ κ = tanh d ∧ w = (cosh d)⁻¹ • u) ∧
      (κ = 1 → B w w = 0) ∧
      (1 < κ → ∃ C r, 0 < r ∧ B C C = -1 ∧ κ = cosh r / sinh r ∧ w = -(sinh r)⁻¹ • C) := by
  refine ⟨fun h => ?_, fun h => by rw [hw, h]; ring, fun h => ?_⟩
  · have h0 : 0 < 1 - κ ^ 2 := by nlinarith
    set l := √(1 - κ ^ 2) with hl
    have l0 : 0 < l := sqrt_pos.2 h0
    have l2 : l ^ 2 = 1 - κ ^ 2 := sq_sqrt h0.le
    have hs : sinh (arsinh (κ / l)) = κ / l := sinh_arsinh _
    have hc : cosh (arsinh (κ / l)) = 1 / l := by
      rw [cosh_arsinh, show 1 + (κ / l) ^ 2 = (1 / l) ^ 2 by field_simp; linarith,
        sqrt_sq (by positivity)]
    refine ⟨l⁻¹ • w, arsinh (κ / l), arsinh_nonneg_iff.2 (by positivity), ?_, ?_, ?_⟩
    · simp only [map_smul, smul_apply, smul_eq_mul, hw, ← l2]
      field_simp
    · rw [tanh_eq_sinh_div_cosh, hs, hc]; field_simp
    · rw [hc, smul_smul]
      field_simp
      simp
  · have h0 : 0 < κ ^ 2 - 1 := by nlinarith
    set l := √(κ ^ 2 - 1) with hl
    have l0 : 0 < l := sqrt_pos.2 h0
    have l2 : l ^ 2 = κ ^ 2 - 1 := sq_sqrt h0.le
    have hs : sinh (arsinh (1 / l)) = 1 / l := sinh_arsinh _
    have hc : cosh (arsinh (1 / l)) = κ / l := by
      rw [cosh_arsinh, show 1 + (1 / l) ^ 2 = (κ / l) ^ 2 by field_simp; linarith,
        sqrt_sq (by positivity)]
    refine ⟨-l⁻¹ • w, arsinh (1 / l), arsinh_pos_iff.2 (by positivity), ?_, ?_, ?_⟩
    · simp only [map_smul, smul_apply, smul_eq_mul, hw]
      field_simp
      linarith
    · rw [hs, hc]; field_simp
    · rw [hs, smul_smul]
      field_simp
      simp

/-! ## The mirrors of the pencil or bundle -/

/-- The **mirror** in the line, or plane, `u⊥`, where `⟪u, u⟫ = 1`. -/
def mirror (B : V →L[ℝ] V →L[ℝ] ℝ) (u x : V) : V := x - (2 * B x u) • u

/-- The mirrors through the lines of the bundle, `u ⊥ w`, keep the episphere. -/
theorem mirror_on (hs : ∀ X Y, B X Y = B Y X) {u : V} (hu : B u u = 1) (huw : B u w = 0)
    (h : On B w κ x) : On B w κ (mirror B u x) := by
  refine ⟨?_, ?_, h.pole⟩
  · simp only [mirror, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h.sheet, hu, hs u x]
    ring
  · simp only [mirror, map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, huw, h.level]
    ring

/-- **An episphere is drawn by one of its points**: a mirror of the bundle leads from `x` to any
other point `y` of the episphere. The hypothesis says that `x` and `y` are two points of one sheet:
`-⟪x, y⟫` is the hyperbolic cosine of their distance. -/
theorem mirror_between (hs : ∀ X Y, B X Y = B Y X) (hx : On B w κ x) (hy : On B w κ y)
    (far : 1 < -B x y) : ∃ u, B u u = 1 ∧ B u w = 0 ∧ mirror B u x = y := by
  have hq : B (y - x) (y - x) = 2 * (-B x y - 1) := by
    simp only [map_sub, sub_apply, hx.sheet, hy.sheet, hs y x]
    ring
  have h0 : 0 < B (y - x) (y - x) := by rw [hq]; linarith
  set l := √(B (y - x) (y - x)) with hl
  have l0 : 0 < l := sqrt_pos.2 h0
  have l2 : l ^ 2 = B (y - x) (y - x) := sq_sqrt h0.le
  refine ⟨l⁻¹ • (y - x), ?_, ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← l2]; field_simp
  · simp [hx.level, hy.level]
  · have e : 2 * B x (l⁻¹ • (y - x)) * l⁻¹ = -1 := by
      simp only [map_smul, map_sub, smul_eq_mul, hx.sheet]
      field_simp
      rw [l2, hq]; ring
    rw [mirror, smul_smul, e]
    module

/-! ## The tangent and the chord -/

/-- A point `P` of the hyperbolic plane with an orthonormal pair of tangent vectors `T`, `N`. -/
structure Frame (B : V →L[ℝ] V →L[ℝ] ℝ) (P T N : V) : Prop where
  pp : B P P = -1
  tt : B T T = 1
  nn : B N N = 1
  pt : B P T = 0
  pn : B P N = 0
  tn : B T N = 0

/-- In the hyperbolic plane, `dim V = 3`, a frame is a basis of the space around it. -/
theorem Frame.expand (hs : ∀ X Y, B X Y = B Y X) (h : Frame B P T N)
    (hd : Module.finrank ℝ V = 3) (x : V) :
    x = -B x P • P + B x T • T + B x N • N := by
  obtain ⟨pp, tt, nn, pt, pn, tn⟩ := h
  have tp : B T P = 0 := by rw [hs, pt]
  have np : B N P = 0 := by rw [hs, pn]
  have nt : B N T = 0 := by rw [hs, tn]
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] V := (LinearMap.toSpanSingleton ℝ V P).coprod
    ((LinearMap.toSpanSingleton ℝ V T).coprod (LinearMap.toSpanSingleton ℝ V N))
  have hL : ∀ a b c, L (a, b, c) = a • P + (b • T + c • N) := fun a b c => by simp [L]
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a, b, c⟩ h
    rw [hL] at h
    have h1 := congrArg (fun v => B v P) h
    have h2 := congrArg (fun v => B v T) h
    have h3 := congrArg (fun v => B v N) h
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, pp, tt, nn, pt, pn, tn, tp,
      np, nt, map_zero, zero_apply] at h1 h2 h3
    simp only [Prod.mk_eq_zero]
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hd])).1 hinj
  obtain ⟨⟨a, b, c⟩, rfl⟩ := hsur x
  rw [hL]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, pp, tt, nn, pt, pn, tn, tp,
    np, nt]
  module

/-- The unit normal of an epicycle at its point `P` is `w + κP`. -/
theorem On.frame (h : On B w κ P) (hs : ∀ X Y, B X Y = B Y X) (hT : B T T = 1) (hPT : B P T = 0)
    (hTw : B T w = 0) : Frame B P T (w + κ • P) := by
  have h1 := h.sheet
  have h2 := h.level
  have h3 := h.pole
  have hTP : B T P = 0 := by rw [hs, hPT]
  refine ⟨h1, hT, ?_, hPT, ?_, ?_⟩ <;>
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2, h3, hTw, hTP, hs w P]
  <;> ring

/-- **The tangent–chord law** for every epicycle of the hyperbolic plane. `P` and `Q` are points of
the epicycle at the distance `c > 0`, `T` is the unit tangent at `P`, and the chord `PQ` leaves `P`
in the direction `(Q - cosh c P) / sinh c` under the angle `β`: `sin β = κ tanh (c/2)`. -/
theorem tangent_chord (hs : ∀ X Y, B X Y = B Y X) (hd : Module.finrank ℝ V = 3) {c β : ℝ}
    (hκ : 0 ≤ κ) (hP : On B w κ P) (hQ : On B w κ Q) (hT : B T T = 1) (hPT : B P T = 0)
    (hTw : B T w = 0) (hc : 0 < c) (hβ₀ : 0 ≤ β) (hβπ : β ≤ π) (dist : -B P Q = cosh c)
    (angle : cos β = B T ((sinh c)⁻¹ • (Q - cosh c • P))) : sin β = κ * tanh (c / 2) := by
  have hTP : B T P = 0 := by rw [hs, hPT]
  have hf := hP.frame hs hT hPT hTw
  have hN : B Q (w + κ • P) = κ + κ * B P Q := by
    simp only [map_add, map_smul, smul_eq_mul, hQ.level, hs Q P]
  have e := congrArg (fun v => B v Q) (hf.expand hs hd Q)
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hN, hs w Q, hQ.level,
    hs Q P, hs Q T, hQ.sheet] at e
  refine Epicycles.tangent_chord_law hc hκ hβ₀ hβπ dist (t := B T Q) ?_ ?_
  · rw [angle]
    simp only [map_smul, map_sub, smul_eq_mul, hTP]
    ring
  · linear_combination e

/-- **The curvature is the limit `2β / c`** of the angles of short chords with the tangent. -/
theorem curvature_limit {β : ℝ → ℝ} (h : ∀ᶠ c in 𝓝[>] (0 : ℝ),
    0 ≤ β c ∧ β c ≤ π / 2 ∧ sin (β c) = κ * tanh (c / 2)) :
    Tendsto (fun c => 2 * β c / c) (𝓝[>] 0) (𝓝 κ) := by
  have ht : HasDerivAt (fun c : ℝ => κ * tanh (c / 2)) (κ * (1 / 2)) 0 := by
    have h1 : HasDerivAt (fun c : ℝ => c / 2) (1 / 2) 0 := (hasDerivAt_id 0).div_const 2
    have h0 : HasDerivAt tanh 1 ((0 : ℝ) / 2) := by
      have h := (hasDerivAt_sinh ((0 : ℝ) / 2)).div (hasDerivAt_cosh ((0 : ℝ) / 2))
        (cosh_pos _).ne'
      rw [show tanh = sinh / cosh from funext tanh_eq_sinh_div_cosh]
      exact h.congr_deriv (by simp)
    refine ((h0.comp (0 : ℝ) h1).const_mul κ).congr_deriv ?_
    ring
  have ha : HasDerivAt (fun c : ℝ => 2 * arcsin (κ * tanh (c / 2))) κ 0 := by
    have h1 : HasDerivAt arcsin 1 (κ * tanh ((0 : ℝ) / 2)) := by
      simpa using hasDerivAt_arcsin (x := κ * tanh ((0 : ℝ) / 2)) (by simp) (by simp)
    refine ((h1.comp (0 : ℝ) ht).const_mul 2).congr_deriv ?_
    ring
  have hl := (hasDerivAt_iff_tendsto_slope.1 ha).mono_left
    (nhdsWithin_mono (0 : ℝ) (t := {0}ᶜ) fun c hc => ne_of_gt (mem_Ioi.1 hc))
  refine hl.congr' ?_
  filter_upwards [h, self_mem_nhdsWithin] with c hc _
  have hb : β c = arcsin (κ * tanh (c / 2)) := by
    rw [← hc.2.2, arcsin_sin (by linarith [pi_pos]) hc.2.1]
  simp [slope_def_field, hb]

/-- **Euclid's law**, the tangent–chord angle of the *Elements* III.32: on a circle of radius `R`
with the centre `O` the chord of the length `c` meets the tangent under the angle `β` with
`sin β = κ c / 2`, `κ = 1 / R`. -/
theorem euclid_tangent_chord {O P Q T : EuclideanSpace ℝ (Fin 2)} {R c β : ℝ} (hR : 0 < R)
    (hP : ‖P - O‖ = R) (hQ : ‖Q - O‖ = R) (hT : ‖T‖ = 1) (hPT : inner ℝ (P - O) T = 0)
    (hc : 0 < c) (dist : ‖Q - P‖ = c) (hβ₀ : 0 ≤ β) (hβπ : β ≤ π)
    (angle : cos β = inner ℝ T (Q - P) / c) : sin β = 1 / R * c / 2 := by
  have n2 : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have h1 := n2 (P - O); have h2 := n2 (Q - O); have h3 := n2 T; have h4 := n2 (Q - P)
  rw [hP] at h1; rw [hQ] at h2; rw [hT] at h3; rw [dist] at h4
  have i1 : (P 0 - O 0) * T 0 + (P 1 - O 1) * T 1 = 0 := by
    have := hPT
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at this
    simp at this; linarith
  have i2 : cos β * c = T 0 * (Q 0 - P 0) + T 1 * (Q 1 - P 1) := by
    rw [angle, div_mul_cancel₀ _ hc.ne']
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp; ring
  simp only [PiLp.sub_apply] at h1 h2 h4
  have hs : (sin β * c * R) ^ 2 = (c ^ 2 / 2) ^ 2 := by
    have e1 : P 0 - O 0 = -((P 1 - O 1) * T 0 - (P 0 - O 0) * T 1) * T 1 := by
      linear_combination (P 0 - O 0) * h3 + T 0 * i1
    have e2 : P 1 - O 1 = ((P 1 - O 1) * T 0 - (P 0 - O 0) * T 1) * T 0 := by
      linear_combination (P 1 - O 1) * h3 + T 1 * i1
    generalize (P 1 - O 1) * T 0 - (P 0 - O 0) * T 1 = l at e1 e2
    have e3 : l * (T 0 * (Q 1 - P 1) - T 1 * (Q 0 - P 0)) = -(c ^ 2 / 2) := by
      have h5 : (P 0 - O 0) * (Q 0 - P 0) + (P 1 - O 1) * (Q 1 - P 1) = -(c ^ 2 / 2) := by
        linear_combination (h1 - h2 + h4) / 2
      rw [e1, e2] at h5
      linear_combination h5
    have e4 : R ^ 2 = l ^ 2 := by
      rw [e1, e2] at h1
      linear_combination h1 - l ^ 2 * h3
    have e5 : (sin β * c) ^ 2 = (T 0 * (Q 1 - P 1) - T 1 * (Q 0 - P 0)) ^ 2 := by
      have h6 := sin_sq_add_cos_sq β
      have h7 : (cos β * c) ^ 2 = (T 0 * (Q 0 - P 0) + T 1 * (Q 1 - P 1)) ^ 2 := by rw [i2]
      linear_combination c ^ 2 * h6 - h7 + h4 + ((Q 0 - P 0) ^ 2 + (Q 1 - P 1) ^ 2) * h3
    rw [mul_pow, e5, e4, ← mul_pow, mul_comm _ l, e3]
    ring
  have hs' : sin β * c * R = c ^ 2 / 2 :=
    (sq_eq_sq₀ (by have := sin_nonneg_of_nonneg_of_le_pi hβ₀ hβπ; positivity) (by positivity)).1 hs
  field_simp
  nlinarith

/-! ## The moving frame -/

section Curves
variable {I : Set ℝ} {t : ℝ}

private theorem pair {X Y : ℝ → V} {X' Y' : V} (hX : HasDerivAt X X' t) (hY : HasDerivAt Y Y' t) :
    HasDerivAt (fun s => B (X s) (Y s)) (B X' (Y t) + B (X t) Y') t := by
  have h1 : HasDerivAt (fun s => B (X s)) (B X') t := B.hasFDerivAt.comp_hasDerivAt t hX
  exact h1.clm_apply hY

private theorem still {f : ℝ → ℝ} {f' c : ℝ} (hI : IsOpen I) (ht : t ∈ I) (h : ∀ s ∈ I, f s = c)
    (hf : HasDerivAt f f' t) : f' = 0 :=
  hf.unique ((hasDerivAt_const t c).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs => h s hs))

/-- **The frame of an epicycle.** A curve `P` runs along an epicycle at unit speed; `T = P'`, and
`N = w + κP` is the unit normal. Then `T' = P - κN` and `N' = κT`: the geodesic curvature of the
epicycle is `κ`, the same at every point. -/
theorem frame_equations (hs : ∀ X Y, B X Y = B Y X) (hd : Module.finrank ℝ V = 3) (hI : IsOpen I)
    {P T T' : ℝ → V} (on : ∀ s ∈ I, On B w κ (P s)) (hP : ∀ s ∈ I, HasDerivAt P (T s) s)
    (unit : ∀ s ∈ I, B (T s) (T s) = 1) (hT : ∀ s ∈ I, HasDerivAt T (T' s) s) (ht : t ∈ I) :
    Frame B (P t) (T t) (w + κ • P t) ∧ T' t = P t - κ • (w + κ • P t) ∧
      HasDerivAt (fun s => w + κ • P s) (κ • T t) t := by
  have tw : ∀ s ∈ I, B (T s) w = 0 := fun s h => by
    have h1 := pair (B := B) (hP s h) (hasDerivAt_const s w)
    simpa using still hI h (fun q hq => (on q hq).level) h1
  have pt : ∀ s ∈ I, B (P s) (T s) = 0 := fun s h => by
    have h1 := still hI h (fun q hq => (on q hq).sheet) (pair (B := B) (hP s h) (hP s h))
    rw [hs (T s) (P s)] at h1
    linarith
  have hf := (on t ht).frame hs (unit t ht) (pt t ht) (tw t ht)
  refine ⟨hf, ?_, ((hP t ht).const_smul κ).const_add w⟩
  have a1 : B (T' t) (P t) = -1 := by
    have h1 := still hI ht pt (pair (B := B) (hP t ht) (hT t ht))
    rw [hs (T' t) (P t)]
    linarith [unit t ht]
  have a2 : B (T' t) (T t) = 0 := by
    have h1 := still hI ht unit (pair (B := B) (hT t ht) (hT t ht))
    rw [hs (T t) (T' t)] at h1
    linarith
  have a3 : B (T' t) w = 0 := by
    have h1 := still hI ht tw (pair (B := B) (hT t ht) (hasDerivAt_const t w))
    simpa using h1
  have e := hf.expand hs hd (T' t)
  simp only [map_add, map_smul, smul_eq_mul, a1, a2, a3] at e
  rw [e]
  module

/-- A continuous unit normal of a curve of class `C²` is differentiable. -/
theorem normal_differentiable (hs : ∀ X Y, B X Y = B Y X) (hd : Module.finrank ℝ V = 3)
    (hI : IsOpen I) {P T N : ℝ → V} {T' : V} (fr : ∀ s ∈ I, Frame B (P s) (T s) (N s))
    (hN : ContinuousOn N I) (hP : ∀ s ∈ I, HasDerivAt P (T s) s) (ht : t ∈ I)
    (hT : HasDerivAt T T' t) : DifferentiableAt ℝ N t := by
  -- the projection of the old normal onto the new one
  set M : ℝ → V := fun s => N t + B (N t) (P s) • P s - B (N t) (T s) • T s with hM
  have e : ∀ s ∈ I, M s = B (N t) (N s) • N s := fun s h => by
    have h1 := (fr s h).expand hs hd (N t)
    change N t + B (N t) (P s) • P s - B (N t) (T s) • T s = B (N t) (N s) • N s
    generalize B (N t) (P s) = a at h1 ⊢
    generalize B (N t) (T s) = b at h1 ⊢
    generalize B (N t) (N s) = c at h1 ⊢
    rw [h1]
    module
  have dM : DifferentiableAt ℝ M t :=
    ((differentiableAt_const _).add
      (((B (N t)).hasFDerivAt.comp_hasDerivAt t (hP t ht)).differentiableAt.smul
        (hP t ht).differentiableAt)).sub
      (((B (N t)).hasFDerivAt.comp_hasDerivAt t hT).differentiableAt.smul hT.differentiableAt)
  have hm : ∀ᶠ s in 𝓝 t, 0 < B (N t) (N s) := by
    have hc : ContinuousAt (fun s => B (N t) (N s)) t :=
      (B (N t)).continuous.continuousAt.comp (hN.continuousAt (hI.mem_nhds ht))
    exact hc.eventually_const_lt
      (show 0 < B (N t) (N t) by rw [(fr t ht).nn]; exact one_pos)
  have hq : ∀ᶠ s in 𝓝 t, N s = (√(B (M s) (M s)))⁻¹ • M s := by
    filter_upwards [hm, hI.mem_nhds ht] with s h1 h2
    have h3 : B (M s) (M s) = B (N t) (N s) ^ 2 := by
      rw [e s h2]
      simp only [map_smul, smul_apply, smul_eq_mul, (fr s h2).nn]
      ring
    rw [h3, sqrt_sq h1.le, e s h2, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
  have hMt : B (M t) (M t) = 1 := by
    rw [e t ht]; simp [(fr t ht).nn]
  have dq : DifferentiableAt ℝ (fun s => B (M s) (M s)) t :=
    (pair (B := B) dM.hasDerivAt dM.hasDerivAt).differentiableAt
  exact (((dq.sqrt (by rw [hMt]; norm_num)).inv (by rw [hMt]; norm_num)).smul
    dM).congr_of_eventuallyEq hq

/-- **A curve of constant geodesic curvature is an arc of an epicycle.** `P` is a curve of class
`C²` in the hyperbolic plane, run at unit speed over an interval, with the tangent `T = P'` and a
continuous unit normal `N`; its covariant acceleration `T' - P` is `-κN` with a constant `κ`. Then
the vector `w = N - κP` does not change, and it is the pole of an epicycle that contains the
curve. -/
theorem constant_curvature (hs : ∀ X Y, B X Y = B Y X) (hd : Module.finrank ℝ V = 3)
    (hI : IsOpen I) (hc : IsPreconnected I) (ne : I.Nonempty) {P T N : ℝ → V}
    (fr : ∀ s ∈ I, Frame B (P s) (T s) (N s)) (hN : ContinuousOn N I)
    (hP : ∀ s ∈ I, HasDerivAt P (T s) s) (hT : ∀ s ∈ I, HasDerivAt T (P s - κ • N s) s) :
    ∃ w, ∀ s ∈ I, On B w κ (P s) := by
  have dN : ∀ s ∈ I, HasDerivAt N (κ • T s) s := fun s h => by
    have h1 := (normal_differentiable hs hd hI fr hN hP h (hT s h)).hasDerivAt
    set N' := deriv N s
    have a1 : B N' (P s) = 0 := by
      have h2 := still hI h (fun q hq => (fr q hq).pn) (pair (B := B) (hP s h) h1)
      rw [(fr s h).tn, zero_add] at h2
      rw [hs, h2]
    have a2 : B N' (T s) = κ := by
      have h2 := still hI h (fun q hq => (fr q hq).tn) (pair (B := B) (hT s h) h1)
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, (fr s h).pn,
        (fr s h).nn] at h2
      rw [hs]
      linarith
    have a3 : B N' (N s) = 0 := by
      have h2 := still hI h (fun q hq => (fr q hq).nn) (pair (B := B) h1 h1)
      rw [hs (N s) N'] at h2
      linarith
    have e2 := (fr s h).expand hs hd N'
    rw [a1, a2, a3] at e2
    exact h1.congr_deriv (by rw [e2]; module)
  have dw : ∀ s ∈ I, HasDerivAt (fun s => N s - κ • P s) 0 s := fun s h =>
    ((dN s h).sub ((hP s h).const_smul κ)).congr_deriv (sub_self _)
  obtain ⟨a, ha⟩ := ne
  refine ⟨N a - κ • P a, fun s h => ?_⟩
  have e : N a - κ • P a = N s - κ • P s :=
    hI.is_const_of_deriv_eq_zero hc (fun q hq => (dw q hq).differentiableAt.differentiableWithinAt)
      (fun q hq => (dw q hq).deriv) ha h
  have hf := fr s h
  have np : B (N s) (P s) = 0 := by rw [hs, hf.pn]
  rw [e]
  refine ⟨hf.pp, ?_, ?_⟩ <;>
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hf.pp, hf.pn, hf.nn, np]
  <;> ring

end Curves

/-! ## The epispheres -/

section Chart
open Riemann
variable [FiniteDimensional ℝ V] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {g' : F → F →L[ℝ] F →L[ℝ] ℝ} {U' : Set F} {f : F → V} {y : F}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] in
/-- **Every point of an episphere is umbilic.** In a chart `f` of the episphere the unit normal
`n = w + κf` in hyperbolic space changes by `Dn(X) = κ Df(X)`: in every direction the episphere
bends with the same curvature `κ`. -/
theorem umbilic (hs : ∀ X Y, B X Y = B Y X) (hU : IsOpen U') (hf : DifferentiableOn ℝ f U')
    (on : ∀ z ∈ U', On B w κ (f z)) (hy : y ∈ U') :
    B (w + κ • f y) (w + κ • f y) = 1 ∧ B (w + κ • f y) (f y) = 0 ∧
      (∀ X, B (w + κ • f y) (fderiv ℝ f y X) = 0) ∧
      ∀ X, fderiv ℝ (fun z => w + κ • f z) y X = κ • fderiv ℝ f y X := by
  have h := on y hy
  have hd := (hf.differentiableAt (hU.mem_nhds hy)).hasFDerivAt
  have level : ∀ X, B (fderiv ℝ f y X) w = 0 := fun X => by
    have h1 := (B.hasFDerivAt.comp y hd).clm_apply (hasFDerivAt_const w y)
    have h2 := h1.unique ((hasFDerivAt_const κ y).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => (on z hz).level))
    simpa using congrArg (fun L : F →L[ℝ] ℝ => L X) h2
  have sheet : ∀ X, B (f y) (fderiv ℝ f y X) = 0 := fun X => by
    have h1 := (B.hasFDerivAt.comp y hd).clm_apply hd
    have h2 := h1.unique ((hasFDerivAt_const (-1 : ℝ) y).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => (on z hz).sheet))
    have h3 := congrArg (fun L : F →L[ℝ] ℝ => L X) h2
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      zero_apply, Function.comp_apply, hs (fderiv ℝ f y X) (f y)] at h3
    linarith
  have h1 := h.sheet
  have h2 := h.level
  have h3 := h.pole
  refine ⟨?_, ?_, fun X => ?_, fun X => ?_⟩
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2, h3, hs w (f y)]
    ring
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h1, h2, hs w (f y)]
    ring
  · simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, sheet, hs w, level]
    ring
  · have h5 : HasFDerivAt (fun z => w + κ • f z) (κ • fderiv ℝ f y) y :=
      (hd.const_smul κ).const_add w
    rw [h5.fderiv]
    rfl

/-- The second fundamental form of an episphere of hyperbolic space, as a surface of the flat space
around it. -/
theorem episphere_II (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ F + 2) (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) univ f) (on : ∀ z ∈ U', On B w κ (f z)) (hy : y ∈ U')
    (X Y : F) : II g' (fun _ => B) f y X Y = g' y X Y • (f y - κ • (w + κ • f y)) := by
  obtain ⟨p1, p2⟩ := quadric_position hs hg' hf (fun z hz => (on z hz).sheet) hy
  have hfd : DifferentiableOn ℝ f U' := hf.smooth.differentiableOn (by norm_num)
  have um := fun z hz => umbilic hs hg'.isOpen hfd on (y := z) hz
  obtain ⟨n1, n2, n3, -⟩ := um y hy
  -- the pole is normal to the second derivative as well
  have w1 : ∀ z ∈ U', ∀ X, B w (fderiv ℝ f z X) = 0 := fun z hz X => by
    have h1 := (um z hz).2.2.1 X
    have h2 := (quadric_position hs hg' hf (fun z hz => (on z hz).sheet) hz).1 X
    simpa [h2] using h1
  have hf2 := ((hf.smooth.contDiffAt (hg'.isOpen.mem_nhds hy)).fderiv_right (m := 2)
    (by norm_num)).differentiableAt (by norm_num)
  have w2 : B w (II g' (fun _ => B) f y X Y) = 0 := by
    have h1 : HasFDerivAt (fun z => B w (fderiv ℝ f z Y))
        ((B w).comp ((fderiv ℝ (fderiv ℝ f) y).flip Y)) y := by
      have := (B w).hasFDerivAt.comp y (hf2.hasFDerivAt.clm_apply (hasFDerivAt_const Y y))
      refine this.congr_fderiv ?_
      ext Z; simp
    have h2 := h1.unique ((hasFDerivAt_const (0 : ℝ) y).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hg'.isOpen.mem_nhds hy) fun z hz => w1 z hz Y))
    have h3 := congrArg (fun L : F →L[ℝ] ℝ => L X) h2
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply] at h3
    rw [II, map_sub, map_add, h3, w1 y hy, Γ_const]
    simp
  -- the image of `Df`, the position and the normal span the space
  let L : F × ℝ × ℝ →ₗ[ℝ] V := (fderiv ℝ f y : F →ₗ[ℝ] V).coprod
    ((LinearMap.toSpanSingleton ℝ V (f y)).coprod
      (LinearMap.toSpanSingleton ℝ V (w + κ • f y)))
  have hL : ∀ Z a b, L (Z, a, b) = fderiv ℝ f y Z + (a • f y + b • (w + κ • f y)) :=
    fun Z a b => by simp [L]
  have nw : B (w + κ • f y) w = 1 := by
    rw [map_add, map_smul, n2, smul_zero, add_zero] at n1
    exact n1
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨Z, a, b⟩ h
    rw [hL] at h
    have ha := congrArg (fun v => B (f y) v) h
    have hb := congrArg (fun v => B (w + κ • f y) v) h
    simp only [map_add (B (f y)), map_smul (B (f y)), p1, (on y hy).sheet, (on y hy).level,
      smul_eq_mul, map_zero] at ha
    simp only [map_add (B (w + κ • f y)), map_smul (B (w + κ • f y)), nw, n2, n3, smul_eq_mul,
      map_zero] at hb
    have ha' : a = 0 := by linarith
    have hb' : b = 0 := by linarith
    rw [ha', hb', zero_smul, zero_smul, add_zero, add_zero] at h
    rw [ha', hb', (injective_iff_map_eq_zero _).1 (hf.injective hg' hy) Z h]
    rfl
  have hsur : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hdim])).1 hinj
  rw [← sub_eq_zero]
  refine hn _ fun S => ?_
  obtain ⟨⟨Z, a, b⟩, rfl⟩ := hsur S
  have h3 := II_normal (isMetric_const hs hn) hg' hf hy X Y Z
  have fw := (on y hy).level
  have wf : B w (f y) = κ := by rw [hs, fw]
  have ff := (on y hy).sheet
  have ww := (on y hy).pole
  have q1 : B (II g' (fun _ => B) f y X Y) (f y) = -g' y X Y := by rw [hs, p2]
  have q2 : B (II g' (fun _ => B) f y X Y) w = 0 := by rw [hs, w2]
  simp only [hL, map_add, map_smul, map_sub, add_apply, sub_apply, smul_apply, smul_eq_mul, h3,
    q1, q2, p1, w1 y hy, ff, fw, wf, ww]
  ring

/-- **The three epispheres carry the three geometries of constant curvature.** With its own
distances an episphere of the curvature `κ` is a space of the constant curvature `-1 + κ²`, in
every dimension: this is Gauss's equation. -/
theorem episphere_curvature (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ F + 2) (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) univ f) (on : ∀ z ∈ U', On B w κ (f z)) :
    HasConstCurv g' U' (-1 + κ ^ 2) := by
  intro y hy X Y Z
  refine hg'.ext hy fun W => ?_
  have fw := (on y hy).level
  have ff := (on y hy).sheet
  have ww := (on y hy).pole
  rw [gauss_equation_flat hs hn hg' hf hy]
  simp only [episphere_II hs hn hdim hg' hf on hy, map_smul, smul_apply, map_sub, sub_apply,
    map_add, add_apply, smul_eq_mul, ff, fw, ww, hs w (f y)]
  ring

/-- **The covariant acceleration in the hyperboloid.** In a chart `f` of the hyperboloid, with the
metric that the form `B` gives it, the covariant derivative of the velocity of a curve `c` is the
part of the second derivative that is tangent to the hyperboloid: for a curve of unit speed it is
`P'' - P`. -/
theorem covariant_acceleration (hs : ∀ X Y, B X Y = B Y X) (hn : ∀ X, (∀ Y, B X Y = 0) → X = 0)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ F + 1) (hg' : IsMetric g' U')
    (hf : IsIsometric g' U' (fun _ => B) univ f) (hq : ∀ z ∈ U', B (f z) (f z) = -1) {a b t : ℝ}
    {c : ℝ → F} (hU : ∀ s ∈ Ioo a b, c s ∈ U') (hc : ∀ s ∈ Ioo a b, DifferentiableAt ℝ c s)
    (ht : t ∈ Ioo a b) (hc' : DifferentiableAt ℝ (deriv c) t) :
    deriv (deriv fun s => f (c s)) t =
      fderiv ℝ f (c t) (Dt (Γ g') c (deriv c) t) + g' (c t) (deriv c t) (deriv c t) • f (c t) := by
  have h := Dt_velocity_image hg' hf hU hc ht hc'
  rw [quadric_II hs hn (by norm_num) hdim hg' hf hq (hU t ht), Dt, Γ_const, div_neg, div_one,
    neg_neg] at h
  simpa using h

end Chart

/-! ## Plane sections -/

/-- **The sections of an episphere** by a plane `m⊥`, `⟪m, m⟫ = 1`. In the plane it is an epicycle,
with the pole `w - ⟪w, m⟫ m` up to a factor. If the plane contains the normal `w + κx`, then
`⟪w, m⟫ = 0` and the epicycle has the same pole and the same curvature `κ`; if the normal is
inclined to the plane, the curvature is divided by the cosine of the inclination, as in the theorem
of Meusnier. -/
theorem plane_section (hs : ∀ X Y, B X Y = B Y X) {m : V} (hm : B m m = 1) (h : On B w κ x)
    (hx : B x m = 0) (cut : B w m ^ 2 < 1) :
    B (w + κ • x) m = B w m ∧
      On B ((√(1 - B w m ^ 2))⁻¹ • (w - B w m • m)) (κ / √(1 - B w m ^ 2)) x ∧
      B ((√(1 - B w m ^ 2))⁻¹ • (w - B w m • m)) m = 0 := by
  set l := √(1 - B w m ^ 2) with hl
  have h0 : 0 < 1 - B w m ^ 2 := by linarith
  have l0 : 0 < l := sqrt_pos.2 h0
  have l2 : l ^ 2 = 1 - B w m ^ 2 := sq_sqrt h0.le
  refine ⟨by simp [hx], ⟨h.sheet, ?_, ?_⟩, ?_⟩
  · simp only [map_smul, map_sub, smul_eq_mul, h.level, hx]
    field_simp
    ring
  · simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, h.pole, hm, hs m w]
    field_simp
    rw [l2]
    ring
  · simp [hm]

/-! ## The hyperbolic plane and the hyperbolic space -/

/-- Minkowski's form `-x₀y₀ + x₁y₁ + x₂y₂` of the hyperbolic plane as a bilinear map. -/
noncomputable def plane : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let e (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  (e 1).smulRight (e 1) + (e 2).smulRight (e 2) - (e 0).smulRight (e 0)

theorem plane_apply (x y : Fin 3 → ℝ) : plane x y = HyperbolicQuantum.mink x y := by
  simp [plane, HyperbolicQuantum.mink]
  ring

/-- It is symmetric and not degenerate, and the space has the dimension three: the theorems above
hold in the hyperbolic plane. -/
theorem plane_form : (∀ x y, plane x y = plane y x) ∧ (∀ x, (∀ y, plane x y = 0) → x = 0) ∧
    Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
  refine ⟨fun x y => ?_, fun x h => ?_, by simp⟩
  · simp only [plane_apply, HyperbolicQuantum.mink]; ring
  · funext i
    have := h (Pi.single i 1)
    rw [plane_apply, HyperbolicQuantum.mink] at this
    fin_cases i <;> simpa using this

/-- Minkowski's form of the hyperbolic space. -/
noncomputable def space : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  let e (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  (e 1).smulRight (e 1) + (e 2).smulRight (e 2) + (e 3).smulRight (e 3) - (e 0).smulRight (e 0)

theorem space_apply (x y : Fin 4 → ℝ) : space x y = HyperbolicQuantum.mink4 x y := by
  simp [space, HyperbolicQuantum.mink4]
  ring

theorem space_form : (∀ x y, space x y = space y x) ∧ (∀ x, (∀ y, space x y = 0) → x = 0) ∧
    Module.finrank ℝ (Fin 4 → ℝ) = 4 := by
  refine ⟨fun x y => ?_, fun x h => ?_, by simp⟩
  · simp only [space_apply, HyperbolicQuantum.mink4]; ring
  · funext i
    have := h (Pi.single i 1)
    rw [space_apply, HyperbolicQuantum.mink4] at this
    fin_cases i <;> simpa using this

end Epispheres
