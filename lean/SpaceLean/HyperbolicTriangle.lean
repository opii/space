import Mathlib
import SpaceLean.Epispheres
import SpaceLean.GluedSurface

/-!
# Every triangle of the hyperbolic plane

The points of the hyperbolic plane are the vectors `⟪x, x⟫ = -1` of a space of dimension three with
a symmetric form `B`, as in `Epispheres.lean`. A triangle (`Tri`) is given by three points `P`, `Q`,
`R` of one sheet and by the unit normal `N` of the line `PQ` on the side of `R`; three points that
do not lie on one line always have it (`exists_tri`). Lengths and angles are the usual ones:
`cosh |PQ| = -⟪P, Q⟫` (`gap`), and the angle of the directions of two sides (`toward`, `angle`).

* **One corner** (`Tri.next`): how the frame of a side is turned into the frame of the next side.
* **Once around** (`Tri.around`): the translations along the sides (`carry`, a product of two
  mirrors) leave the rotation about `P` by the defect, against the sense of the walk. For a polygon
  cut into triangles the defects add up (`fan`).
* **Trigonometry**: the law of cosines (`Tri.cosines`), the law of sines (`Tri.sines`) and the
  second law of cosines (`Tri.dual_cosines`), by which angles determine triangles
  (`angles_determine`); the defect from the three sides (`Tri.wigner`).
* **Area is defect** (`Tri.area`), by Gauss's way: in geodesic polar coordinates about a corner,
  with the area element `sinh r dr dθ` (`polar_element`), and hence the angles add up to less than
  `π` (`Tri.defect_pos`). For a polygon in any surface of constant curvature: `polygon_defect`.
-/

set_option maxSynthPendingDepth 3

namespace HypTriangle

open Real MeasureTheory Set Epispheres

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : V →L[ℝ] V →L[ℝ] ℝ}
  {P Q R N N' : V}

/-! ## Points, sides and angles -/

/-- The distance of two points of the hyperbolic plane: `cosh (gap P Q) = -⟪P, Q⟫`. -/
noncomputable def gap (B : V →L[ℝ] V →L[ℝ] ℝ) (P Q : V) : ℝ := arcosh (-B P Q)

/-- The unit tangent vector at `P` that points to `Q`. -/
noncomputable def toward (B : V →L[ℝ] V →L[ℝ] ℝ) (P Q : V) : V :=
  (sinh (gap B P Q))⁻¹ • (Q - cosh (gap B P Q) • P)

/-- The angle at `P` between the directions to `Q` and to `R`. -/
noncomputable def angle (B : V →L[ℝ] V →L[ℝ] ℝ) (P Q R : V) : ℝ :=
  arccos (B (toward B P Q) (toward B P R))

/-- **The translation along the side from `P` to `Q`**, a product of two mirrors: first the line
orthogonal to `PQ` at `P`, then the perpendicular bisector of `PQ`. -/
noncomputable def carry (B : V →L[ℝ] V →L[ℝ] ℝ) (P Q x : V) : V :=
  mirror B ((2 * sinh (gap B P Q / 2))⁻¹ • (Q - P)) (mirror B (toward B P Q) x)

/-- The rotation about `P` by the angle `φ`, counted from `T` toward `N`. -/
noncomputable def spin (B : V →L[ℝ] V →L[ℝ] ℝ) (P T N : V) (φ : ℝ) (x : V) : V :=
  -B x P • P + B x T • (cos φ • T + sin φ • N) + B x N • (-sin φ • T + cos φ • N)

/-- **A triangle of the hyperbolic plane.** The points of the plane are the vectors `⟪x, x⟫ = -1` in
a space of dimension three with a symmetric form; `P`, `Q`, `R` are three of them on one sheet, and
`N` is the unit normal of the line `PQ` on the side of `R`. -/
structure Tri (B : V →L[ℝ] V →L[ℝ] ℝ) (P Q R N : V) : Prop where
  symm : ∀ X Y, B X Y = B Y X
  dim : Module.finrank ℝ V = 3
  pp : B P P = -1
  qq : B Q Q = -1
  rr : B R R = -1
  pq : B P Q < -1
  qr : B Q R < -1
  rp : B R P < -1
  nn : B N N = 1
  pn : B P N = 0
  qn : B Q N = 0
  side : 0 < B R N

theorem gap_pos (h : B P Q < -1) : 0 < gap B P Q := arcosh_pos (by linarith)

theorem cosh_gap (h : B P Q < -1) : cosh (gap B P Q) = -B P Q := cosh_arcosh (by linarith)

theorem gap_comm (hs : ∀ X Y, B X Y = B Y X) (P Q : V) : gap B P Q = gap B Q P := by
  unfold gap; rw [hs]

/-- The point `Q` in geodesic polar coordinates about `P`. -/
theorem toward_expand (h : B P Q < -1) :
    Q = cosh (gap B P Q) • P + sinh (gap B P Q) • toward B P Q := by
  have h0 := (sinh_pos_iff.2 (gap_pos h)).ne'
  unfold toward
  rw [smul_inv_smul₀ h0]
  module

theorem toward_unit (hs : ∀ X Y, B X Y = B Y X) (hP : B P P = -1) (hQ : B Q Q = -1)
    (h : B P Q < -1) : B P (toward B P Q) = 0 ∧ B (toward B P Q) (toward B P Q) = 1 ∧
      B Q (toward B P Q) = sinh (gap B P Q) := by
  have h0 := (sinh_pos_iff.2 (gap_pos h)).ne'
  have hc := cosh_gap h
  have h2 := cosh_sq (gap B P Q)
  have e1 : B P (toward B P Q) = 0 := by
    simp only [toward, map_smul, map_sub, smul_eq_mul, hP, hc]; ring
  have e2 : B Q (toward B P Q) = sinh (gap B P Q) := by
    simp only [toward, map_smul, map_sub, smul_eq_mul, hQ, hs Q P]
    field_simp
    rw [show B P Q = -cosh (gap B P Q) by rw [hc]; ring]
    linear_combination h2
  have e3 : B (toward B P Q) (toward B P Q) =
      (sinh (gap B P Q))⁻¹ * (B Q (toward B P Q) - cosh (gap B P Q) * B P (toward B P Q)) := by
    conv_lhs => rw [show B (toward B P Q) = B ((sinh (gap B P Q))⁻¹ • (Q - cosh (gap B P Q) • P))
      from rfl]
    simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
  refine ⟨e1, ?_, e2⟩
  rw [e3, e1, e2]
  field_simp
  ring

/-- Seen from `Q`, the direction back to `P` is minus the forward direction. -/
theorem toward_back (hs : ∀ X Y, B X Y = B Y X) (h : B P Q < -1) :
    toward B Q P = -(sinh (gap B P Q) • P + cosh (gap B P Q) • toward B P Q) := by
  have h0 := (sinh_pos_iff.2 (gap_pos h)).ne'
  have key : ∀ (c s : ℝ) (T Q : V), Q = c • P + s • T → c ^ 2 = s ^ 2 + 1 →
      P - c • Q = -(s • (s • P + c • T)) := by
    rintro c s T Q rfl h
    match_scalars
    · linear_combination -h
    · ring
  rw [show toward B Q P = (sinh (gap B P Q))⁻¹ • (P - cosh (gap B P Q) • Q) by
    rw [toward, gap_comm hs Q P], key _ _ _ _ (toward_expand h) (cosh_sq _), smul_neg,
    inv_smul_smul₀ h0]

/-! ## Around the triangle -/

/-- Two mirrors with a common perpendicular `T`, in coordinates. -/
theorem mirrors_frame {T : V} {s c : ℝ} (h : c ^ 2 = s ^ 2 + 1) (hPP : B P P = -1)
    (hTT : B T T = 1) (hPT : B P T = 0) (hTP : B T P = 0) (hNP : B N P = 0) (hNT : B N T = 0)
    (u v w : ℝ) :
    mirror B (s • P + c • T) (mirror B T (u • P + v • T + w • N)) =
      (u * (1 + 2 * s ^ 2) + v * (2 * s * c)) • P + (u * (2 * s * c) + v * (1 + 2 * s ^ 2)) • T +
        w • N := by
  simp only [mirror, map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, hPP,
    hPT, hTT, hTP, hNP, hNT]
  match_scalars
  · ring
  · linear_combination 2 * v * h
  · ring

/-- What the translation along `PQ` does with a frame at `P`: it moves the point to `Q`, tilts the
direction of the side into the new tangent plane, and keeps the normal. -/
theorem carry_frame (hs : ∀ X Y, B X Y = B Y X) (hP : B P P = -1) (hQ : B Q Q = -1)
    (h : B P Q < -1) (hPN : B P N = 0) (hQN : B Q N = 0) (u v w : ℝ) :
    carry B P Q (u • P + v • toward B P Q + w • N) = u • Q - v • toward B Q P + w • N := by
  obtain ⟨hPT, hTT, -⟩ := toward_unit hs hP hQ h
  have hTP : B (toward B P Q) P = 0 := by rw [hs, hPT]
  have hNP : B N P = 0 := by rw [hs, hPN]
  have hTN : B (toward B P Q) N = 0 := by
    simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, hPN, hQN]; ring
  have hNT : B N (toward B P Q) = 0 := by rw [hs, hTN]
  have g0 : sinh (gap B P Q / 2) ≠ 0 := (sinh_pos_iff.2 (half_pos (gap_pos h))).ne'
  have h3 := cosh_sq (gap B P Q / 2)
  have hc : cosh (gap B P Q) = 1 + 2 * sinh (gap B P Q / 2) ^ 2 := by
    have := cosh_two_mul (gap B P Q / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    rw [this]; linear_combination h3
  have hs' : sinh (gap B P Q) = 2 * sinh (gap B P Q / 2) * cosh (gap B P Q / 2) := by
    have := sinh_two_mul (gap B P Q / 2)
    rwa [mul_div_cancel₀ _ two_ne_zero] at this
  have e := toward_expand h
  have hm : (2 * sinh (gap B P Q / 2))⁻¹ • (Q - P) =
      sinh (gap B P Q / 2) • P + cosh (gap B P Q / 2) • toward B P Q := by
    have e2 : Q = (1 + 2 * sinh (gap B P Q / 2) ^ 2) • P +
        (2 * sinh (gap B P Q / 2) * cosh (gap B P Q / 2)) • toward B P Q := by
      rw [← hc, ← hs']; exact e
    rw [inv_smul_eq_iff₀ (mul_ne_zero two_ne_zero g0), sub_eq_iff_eq_add]
    refine e2.trans ?_
    module
  rw [toward_back hs h, carry, hm, mirrors_frame h3 hP hTT hPT hTP hNP hNT, ← hc, ← hs']
  rw [show u • Q = u • (cosh (gap B P Q) • P + sinh (gap B P Q) • toward B P Q) from
    congrArg (u • ·) e]
  module

/-- **One corner.** The normal of the side `QR` on the side of `P` is `sin β · (Q → P) - cos β · N`.
The translation along `PQ` keeps the coordinates of a vector in the frame of the side; in the
frame of the next side they are turned back by the exterior angle `π - β`. -/
theorem Tri.next (h : Tri B P Q R N) : ∃ N', Tri B Q R P N' ∧
    N' = sin (angle B Q P R) • toward B Q P - cos (angle B Q P R) • N ∧
    0 < sin (angle B Q P R) ∧ cos (angle B Q P R) = B (toward B Q P) (toward B Q R) ∧
    B (toward B Q R) N = sin (angle B Q P R) ∧
    toward B Q R = cos (angle B Q P R) • toward B Q P + sin (angle B Q P R) • N := by
  obtain ⟨hs, hd, hP, hQ, hR, pq, qr, rp, nn, pn, qn, side⟩ := h
  have qp : B Q P < -1 := by rw [hs]; exact pq
  obtain ⟨hQT, hTT, hPT⟩ := toward_unit hs hQ hP qp
  obtain ⟨hQU, hUU, -⟩ := toward_unit hs hQ hR qr
  have hTN : B (toward B Q P) N = 0 := by
    simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, pn, qn]; ring
  have hf : Frame B Q (toward B Q P) N := ⟨hQ, hTT, nn, hQT, qn, hTN⟩
  have sa := sinh_pos_iff.2 (gap_pos qr)
  have hq : B (toward B Q R) N = (sinh (gap B Q R))⁻¹ * B R N := by
    simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, qn]; ring
  have q0 : 0 < B (toward B Q R) N := by rw [hq]; positivity
  have hU := hf.expand hs hd (toward B Q R)
  have hUQ : B (toward B Q R) Q = 0 := by rw [hs, hQU]
  have hTU := hs (toward B Q P) (toward B Q R)
  set p := B (toward B Q R) (toward B Q P) with hp
  set q := B (toward B Q R) N with hqd
  have hpq : p ^ 2 + q ^ 2 = 1 := by
    have e := congrArg (fun v => B v (toward B Q R)) hU
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hUU, hUQ, hTU,
      hs N (toward B Q R)] at e
    rw [← hqd] at e
    linear_combination -e
  have hcos : cos (angle B Q P R) = p := by
    rw [angle, hTU]; exact cos_arccos (by nlinarith) (by nlinarith)
  have hsin : sin (angle B Q P R) = q := by
    rw [angle, hTU, sin_arccos, show 1 - p ^ 2 = q ^ 2 by linarith, sqrt_sq q0.le]
  have hU' : toward B Q R = p • toward B Q P + q • N := by
    rw [hUQ, neg_zero, zero_smul, zero_add] at hU; exact hU
  have hNT : B N (toward B Q P) = 0 := by rw [hs, hTN]
  have hNU : B (p • N - q • toward B Q P) (toward B Q R) = 0 := by
    rw [hU']
    simp only [map_sub, map_add, map_smul, sub_apply, smul_apply, smul_eq_mul, nn, hTT, hTN, hNT]
    ring
  refine ⟨q • toward B Q P - p • N, ⟨hs, hd, hQ, hR, hP, qr, rp, pq, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_,
    ?_, ?_⟩
  · simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, nn, hTT, hTN, hNT]
    linear_combination hpq
  · simp only [map_sub, map_smul, smul_eq_mul, hQT, qn]; ring
  · rw [toward_expand qr]
    simp only [map_sub, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hQT, qn]
    rw [← hp, ← hqd]
    ring
  · simp only [map_sub, map_smul, smul_eq_mul, hPT, pn, mul_zero, sub_zero]
    exact mul_pos q0 (sinh_pos_iff.2 (gap_pos qp))
  · rw [hsin, hcos]
  · rw [hsin]; exact q0
  · rw [hcos, hTU]
  · rw [hsin]
  · rw [hsin, hcos]; exact hU'

/-- The unit normal of a side is determined by the side of the third corner. -/
theorem Tri.unique (h : Tri B P Q R N) (h' : Tri B P Q R N') : N = N' := by
  obtain ⟨hs, hd, hP, hQ, hR, pq, qr, rp, nn, pn, qn, side⟩ := h
  obtain ⟨hPT, hTT, -⟩ := toward_unit hs hP hQ pq
  have hTN : B (toward B P Q) N = 0 := by
    simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, pn, qn]; ring
  have hTN' : B (toward B P Q) N' = 0 := by
    simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, h'.pn, h'.qn]; ring
  have hf : Frame B P (toward B P Q) N := ⟨hP, hTT, nn, hPT, pn, hTN⟩
  have e := hf.expand hs hd N'
  rw [hs N' P, h'.pn, hs N' (toward B P Q), hTN'] at e
  simp only [neg_zero, zero_smul, zero_add] at e
  have e1 : B N' N ^ 2 = 1 := by
    have := congrArg (fun v => B N' v) e
    simp only [map_smul, smul_eq_mul, h'.nn] at this
    linear_combination -this
  have e2 : B R N' = B N' N * B R N := by
    have := congrArg (fun v => B R v) e
    simpa only [map_smul, smul_eq_mul] using this
  have e3 : 0 < B N' N := by
    have := h'.side
    rw [e2] at this
    exact (pos_iff_pos_of_mul_pos this).2 side
  rw [e, show B N' N = 1 by nlinarith, one_smul]

/-- The translation along `PQ`, read in the frames of the sides `PQ` and `QR`: it turns the
coordinates back by the exterior angle at `Q`. -/
theorem Tri.step (h : Tri B P Q R N) : ∃ N', Tri B Q R P N' ∧ ∀ u v w : ℝ,
    carry B P Q (u • P + v • toward B P Q + w • N) = u • Q +
      (w * sin (angle B Q P R) - v * cos (angle B Q P R)) • toward B Q R +
        (-(v * sin (angle B Q P R)) - w * cos (angle B Q P R)) • N' := by
  obtain ⟨N', h1, e, -, -, -, t⟩ := h.next
  refine ⟨N', h1, fun u v w => ?_⟩
  rw [carry_frame h.symm h.pp h.qq h.pq h.pn h.qn, t, e]
  have hsc := sin_sq_add_cos_sq (angle B Q P R)
  match_scalars
  · ring
  · linear_combination v * hsc
  · linear_combination -w * hsc

/-- **Once around the triangle.** The three translations along the sides `P → Q → R → P` leave the
rotation about `P` by the defect, against the sense of the walk. -/
theorem Tri.around (h : Tri B P Q R N) (x : V) :
    carry B R P (carry B Q R (carry B P Q x)) =
      spin B P (toward B P Q) N (-(π - (angle B P Q R + angle B Q R P + angle B R P Q))) x := by
  have hs := h.symm
  have ang : ∀ X Y Z, angle B X Y Z = angle B X Z Y := fun X Y Z => by
    unfold angle; rw [hs]
  obtain ⟨N₁, h1, c1⟩ := h.step
  obtain ⟨N₂, h2, c2⟩ := h1.step
  obtain ⟨N₃, h3, c3⟩ := h2.step
  obtain rfl := h.unique h3
  obtain ⟨hPT, hTT, -⟩ := toward_unit hs h.pp h.qq h.pq
  have hTN : B (toward B P Q) N = 0 := by
    simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, h.pn, h.qn]; ring
  have hf : Frame B P (toward B P Q) N := ⟨h.pp, hTT, h.nn, hPT, h.pn, hTN⟩
  conv_lhs => rw [hf.expand hs h.dim x]
  rw [c1, c2, c3, spin, ang P R Q, ang R Q P, ang Q P R]
  have e1 : ∀ S, cos (-(π - S)) = -cos S := fun S => by rw [cos_neg, cos_pi_sub]
  have e2 : ∀ S, sin (-(π - S)) = -sin S := fun S => by rw [sin_neg, sin_pi_sub]
  simp only [e1, e2, cos_add, sin_add]
  match_scalars <;> ring

/-- The two ends of a side may be exchanged. -/
theorem Tri.swap (h : Tri B P Q R N) : Tri B Q P R N := by
  have hs := h.symm
  refine ⟨hs, h.dim, h.qq, h.pp, h.rr, ?_, ?_, ?_, h.nn, h.qn, h.pn, h.side⟩
  · rw [hs]; exact h.pq
  · rw [hs]; exact h.rp
  · rw [hs]; exact h.qr

theorem angle_comm (hs : ∀ X Y, B X Y = B Y X) (P Q R : V) : angle B P Q R = angle B P R Q := by
  unfold angle; rw [hs]

/-! ## Trigonometry -/

/-- **The law of cosines**, for the side opposite to `P`. -/
theorem Tri.cosines (h : Tri B P Q R N) : cosh (gap B Q R) =
    cosh (gap B P Q) * cosh (gap B P R) -
      sinh (gap B P Q) * sinh (gap B P R) * cos (angle B P Q R) := by
  have hs := h.symm
  have pr := h.swap.qr
  obtain ⟨-, -, -, -, hc, -, -⟩ := h.swap.next
  obtain ⟨hPT, -, -⟩ := toward_unit hs h.pp h.qq h.pq
  obtain ⟨hPU, -, -⟩ := toward_unit hs h.pp h.rr pr
  have hTP : B (toward B P Q) P = 0 := by rw [hs, hPT]
  have e : B Q R = B (cosh (gap B P Q) • P + sinh (gap B P Q) • toward B P Q)
      (cosh (gap B P R) • P + sinh (gap B P R) • toward B P R) := by
    rw [← toward_expand h.pq, ← toward_expand pr]
  rw [cosh_gap h.qr, e, hc]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h.pp, hPU, hTP]
  ring

/-- The distance of `P` from the line `QR`, computed from its two ends. -/
theorem Tri.height (h : Tri B P Q R N) (h1 : Tri B Q R P N') :
    B P N' = sinh (gap B P Q) * sin (angle B Q P R) ∧
      B P N' = sinh (gap B P R) * sin (angle B R P Q) := by
  have hs := h.symm
  have key : ∀ {A C D M : V}, Tri B A C D M → B D M = sinh (gap B C D) * sin (angle B C A D) := by
    intro A C D M ht
    obtain ⟨-, -, -, -, -, e, -⟩ := ht.next
    have e1 := congrArg (fun v => B v M) (toward_expand ht.qr)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ht.qn, e] at e1
    rw [e1]; ring
  constructor
  · rw [key h1.swap, gap_comm hs, angle_comm hs]
  · rw [key h1, gap_comm hs, angle_comm hs]

/-- **The law of sines.** -/
theorem Tri.sines (h : Tri B P Q R N) :
    sinh (gap B P Q) * sin (angle B Q P R) = sinh (gap B P R) * sin (angle B R P Q) := by
  obtain ⟨N', h1, -⟩ := h.next
  obtain ⟨e1, e2⟩ := h.height h1
  rw [← e1, e2]

/-- **The second law of cosines**: the angles determine the sides. -/
theorem Tri.dual_cosines (h : Tri B P Q R N) : cos (angle B P Q R) =
    sin (angle B Q R P) * sin (angle B R P Q) * cosh (gap B Q R) -
      cos (angle B Q R P) * cos (angle B R P Q) := by
  have hs := h.symm
  obtain ⟨N₁, h1, e1, -, -, s1, -⟩ := h.next
  obtain ⟨N₂, h2, e2, -, -, -, -⟩ := h1.next
  obtain ⟨N₃, h3, e3, -, -, -, -⟩ := h2.next
  obtain rfl := h.unique h3
  have n1 : B N₁ N = -cos (angle B Q P R) := by
    have hTN : B (toward B Q P) N = 0 := by
      simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, h.pn, h.qn]; ring
    rw [e1]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hTN, h.nn]; ring
  have n2 : B N₂ N = -cos (angle B P R Q) := by
    have hTN : B N₂ (toward B P R) = 0 := by
      rw [hs]
      simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, h2.pn, h2.qn]; ring
    conv_lhs => rw [e3]
    simp only [map_sub, map_smul, smul_eq_mul, hTN, h2.nn]; ring
  have n3 : B (toward B R Q) N = -(cosh (gap B Q R) * sin (angle B Q P R)) := by
    rw [toward_back hs h.qr]
    simp only [map_add, map_smul, map_neg, neg_apply, add_apply, smul_apply, smul_eq_mul, h.qn, s1]
    ring
  have e := n2
  rw [e2] at e
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, n1, n3] at e
  rw [angle_comm hs P Q R, angle_comm hs Q R P, angle_comm hs R P Q]
  linear_combination e

/-! ## The area -/

/-- Geodesic polar coordinates about `P`: the point at the distance `r` in the direction `θ`,
counted from `T` toward `N`. -/
noncomputable def polar (P T N : V) (r θ : ℝ) : V :=
  cosh r • P + sinh r • (cos θ • T + sin θ • N)

/-- The triangle with its inside, seen from the origin of the space around the plane: the vectors
with nonnegative coordinates. -/
def hull (P Q R : V) : Set V :=
  {x | ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ x = u • P + v • Q + w • R}

/-- The area of a set of the hyperbolic plane, in geodesic polar coordinates about `P`, where the
area element is `sinh r dr dθ` (`polar_element`). -/
noncomputable def areaAbout (P T N : V) (S : Set V) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * π), ∫ r in Ioi (0 : ℝ), {r | polar P T N r θ ∈ S}.indicator sinh r

/-- Which points of the ray in the direction `θ` lie in the triangle: three signs, one for a side.
-/
theorem Tri.mem_hull (h : Tri B P Q R N) (r θ : ℝ) :
    polar P (toward B P Q) N r θ ∈ hull P Q R ↔ 0 ≤ sinh r * sin θ ∧
      0 ≤ sinh r * sin (angle B P Q R - θ) ∧
      sinh r * (sin (angle B Q R P) * cosh (gap B P Q) * cos θ + cos (angle B Q R P) * sin θ) ≤
        cosh r * (sinh (gap B P Q) * sin (angle B Q R P)) := by
  have hs := h.symm
  obtain ⟨N₁, h1, e1, sβ, -, -, -⟩ := h.next
  obtain ⟨M, h2, e2, sα, -, -, -⟩ := h.swap.next
  rw [angle_comm hs Q P R] at e1 sβ
  obtain ⟨hPT, hTT, hQT⟩ := toward_unit hs h.pp h.qq h.pq
  have hTP : B (toward B P Q) P = 0 := by rw [hs, hPT]
  have hTN : B (toward B P Q) N = 0 := by
    simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, h.pn, h.qn]; ring
  have hNT : B N (toward B P Q) = 0 := by rw [hs, hTN]
  have hNP : B N P = 0 := by rw [hs, h.pn]
  have hf : Frame B P (toward B P Q) N := ⟨h.pp, hTT, h.nn, hPT, h.pn, hTN⟩
  have sc := sinh_pos_iff.2 (gap_pos h.pq)
  have hRN := h.side
  rw [toward_back hs h.pq] at e1
  have pN : B (polar P (toward B P Q) N r θ) N = sinh r * sin θ := by
    simp only [polar, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h.pn, hTN, h.nn]; ring
  have pM : B (polar P (toward B P Q) N r θ) M = sinh r * sin (angle B P Q R - θ) := by
    rw [e2, sin_sub]
    simp only [polar, map_add, map_sub, map_smul, add_apply, smul_apply, smul_eq_mul, h.pn, hTN,
      h.nn, hPT, hTT, hNT]; ring
  have p1 : B (polar P (toward B P Q) N r θ) N₁ =
      cosh r * (sinh (gap B P Q) * sin (angle B Q R P)) - sinh r * (sin (angle B Q R P) *
        cosh (gap B P Q) * cos θ + cos (angle B Q R P) * sin θ) := by
    rw [e1]
    simp only [polar, map_add, map_sub, map_neg, map_smul, add_apply, smul_apply, smul_eq_mul,
      h.pn, hTN, h.nn, hPT, hTT, hNT, h.pp, hTP, hNP]; ring
  have p1P : B P N₁ = sinh (gap B P Q) * sin (angle B Q R P) := by
    rw [e1]
    simp only [map_add, map_sub, map_neg, map_smul, smul_eq_mul, h.pn, hPT, h.pp]; ring
  have p1Q : B Q N₁ = 0 := h1.pn
  have p1R : B R N₁ = 0 := h1.qn
  have pMP : B P M = 0 := h2.pn
  have pMR : B R M = 0 := h2.qn
  have pMQ : B Q M = sinh (gap B P Q) * sin (angle B P Q R) := by
    rw [e2]
    simp only [map_sub, map_smul, smul_eq_mul, hQT, h.qn]; ring
  have p10 : 0 < sinh (gap B P Q) * sin (angle B Q R P) := mul_pos sc sβ
  have pM0 : 0 < sinh (gap B P Q) * sin (angle B P Q R) := mul_pos sc sα
  constructor
  · rintro ⟨u, v, w, hu, hv, hw, e⟩
    have f1 := congrArg (fun z => B z N) e
    have f2 := congrArg (fun z => B z M) e
    have f3 := congrArg (fun z => B z N₁) e
    simp only [pN, pM, p1, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, h.pn, h.qn, p1P,
      p1Q, p1R, pMP, pMR, pMQ, mul_zero, zero_add, add_zero] at f1 f2 f3
    refine ⟨?_, ?_, ?_⟩
    · rw [f1]; positivity
    · rw [f2]; positivity
    · have : 0 ≤ u * (sinh (gap B P Q) * sin (angle B Q R P)) := by positivity
      linarith
  · rintro ⟨f1, f2, f3⟩
    refine ⟨(cosh r * (sinh (gap B P Q) * sin (angle B Q R P)) - sinh r * (sin (angle B Q R P) *
        cosh (gap B P Q) * cos θ + cos (angle B Q R P) * sin θ)) /
          (sinh (gap B P Q) * sin (angle B Q R P)),
      sinh r * sin (angle B P Q R - θ) / (sinh (gap B P Q) * sin (angle B P Q R)),
      sinh r * sin θ / B R N, div_nonneg (by linarith) p10.le, div_nonneg f2 pM0.le,
      div_nonneg f1 hRN.le, ?_⟩
    rw [← sub_eq_zero]
    set d := polar P (toward B P Q) N r θ - _ with hd
    have d1 : B d N = 0 := by
      rw [hd]
      simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, pN,
        h.pn, h.qn]
      field_simp; ring
    have d2 : B d M = 0 := by
      rw [hd]
      simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, pM,
        pMP, pMQ, pMR]
      rw [div_mul_cancel₀ _ pM0.ne']; ring
    have d3 : B d N₁ = 0 := by
      rw [hd]
      simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, p1,
        p1P, p1Q, p1R]
      rw [div_mul_cancel₀ _ p10.ne']; ring
    have d4 : B d (toward B P Q) = 0 := by
      rw [e2] at d2
      simp only [map_sub, map_smul, smul_eq_mul, d1, mul_zero, sub_zero] at d2
      exact (mul_eq_zero.1 d2).resolve_left sα.ne'
    have d5 : B d P = 0 := by
      rw [e1] at d3
      simp only [map_sub, map_smul, map_neg, map_add, smul_eq_mul, d1, d4, mul_zero, sub_zero,
        add_zero, mul_neg, neg_eq_zero] at d3
      exact ((mul_eq_zero.1 d3).resolve_left sβ.ne' |> mul_eq_zero.1).resolve_left sc.ne'
    rw [hf.expand hs h.dim d, d1, d4, d5]
    simp

/-- Every ray inside the angle at `P` meets the side `QR` at a finite distance. -/
theorem Tri.side_near (h : Tri B P Q R N) {θ : ℝ} (hθ : θ ∈ Icc 0 (angle B P Q R)) :
    sinh (gap B P Q) * sin (angle B Q R P) <
      sin (angle B Q R P) * cosh (gap B P Q) * cos θ + cos (angle B Q R P) * sin θ := by
  have hs := h.symm
  obtain ⟨N₁, h1, e1, sβ, -, -, -⟩ := h.next
  obtain ⟨M, h2, e2, sα, -, -, eR⟩ := h.swap.next
  rw [angle_comm hs Q P R] at e1 sβ
  obtain ⟨hPT, hTT, -⟩ := toward_unit hs h.pp h.qq h.pq
  have pr := h.swap.qr
  have hTP : B (toward B P Q) P = 0 := by rw [hs, hPT]
  have hTN : B (toward B P Q) N = 0 := by
    simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, h.pn, h.qn]; ring
  have hNT : B N (toward B P Q) = 0 := by rw [hs, hTN]
  have hNP : B N P = 0 := by rw [hs, h.pn]
  have sc := sinh_pos_iff.2 (gap_pos h.pq)
  have sb := sinh_pos_iff.2 (gap_pos pr)
  have cs : ∀ t : ℝ, sinh t < cosh t := sinh_lt_cosh
  rw [toward_back hs h.pq] at e1
  set c := gap B P Q
  set b := gap B P R
  set α := angle B P Q R
  set β := angle B Q R P
  have w0 : sinh c * sin β < sin β * cosh c := by nlinarith [cs c]
  have wα : (sin β * cosh c * cos α + cos β * sin α) * sinh b = cosh b * (sinh c * sin β) := by
    have e := h1.qn
    rw [toward_expand pr, eR, e1] at e
    simp only [map_add, map_sub, map_neg, map_smul, add_apply, smul_apply, smul_eq_mul, h.pn, hTN,
      h.nn, hPT, hTT, hNT, h.pp, hTP, hNP] at e
    linear_combination -e
  have wα' : sinh c * sin β < sin β * cosh c * cos α + cos β * sin α := by
    have h0 : 0 < sinh c * sin β := mul_pos sc sβ
    have := cs b
    by_contra! hn
    have : (sin β * cosh c * cos α + cos β * sin α) * sinh b ≤ sinh c * sin β * sinh b :=
      mul_le_mul_of_nonneg_right hn sb.le
    nlinarith
  have hαπ : α ≤ π := arccos_le_pi _
  have t1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hαπ)
  have t2 : 0 ≤ sin (α - θ) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.2]) (by linarith [hθ.1])
  have t3 : sin α ≤ sin (α - θ) + sin θ := by
    have e1 : sin (α - θ) + sin θ = 2 * sin (α / 2) * cos (α / 2 - θ) := by
      have := sin_add (α / 2) (α / 2 - θ)
      have h2 := sin_sub (α / 2) (α / 2 - θ)
      rw [show α / 2 + (α / 2 - θ) = α - θ by ring] at this
      rw [show α / 2 - (α / 2 - θ) = θ by ring] at h2
      rw [this, h2]; ring
    have e2 : sin α = 2 * sin (α / 2) * cos (α / 2) := by
      rw [← sin_two_mul]; congr 1; ring
    have h0 : 0 ≤ α := hθ.1.trans hθ.2
    have h3 : cos (α / 2) ≤ cos (α / 2 - θ) := by
      rw [← cos_abs (α / 2 - θ)]
      refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) ?_
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
    have h4 : 0 ≤ sin (α / 2) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)
  have key : (sin β * cosh c * cos θ + cos β * sin θ) * sin α = sin β * cosh c * sin (α - θ) +
      (sin β * cosh c * cos α + cos β * sin α) * sin θ := by rw [sin_sub]; ring
  set s := sinh c * sin β
  have hs0 : 0 < s := mul_pos sc sβ
  have hm : s * sin α < (sin β * cosh c * cos θ + cos β * sin θ) * sin α := by
    rw [key]
    rcases eq_or_lt_of_le t1 with h0 | h0
    · rw [← h0] at t3 ⊢
      nlinarith
    · nlinarith
  exact lt_of_mul_lt_mul_right hm sα.le

/-- **The area of a triangle is its defect.** In geodesic polar coordinates about the corner `P` the
side `QR` is at the distance `ρ(θ)` in the direction `θ`, and `cosh ρ dθ` is the change of the
angle between the ray and the side (Gauss). -/
theorem Tri.area (h : Tri B P Q R N) :
    areaAbout P (toward B P Q) N (hull P Q R) =
      π - (angle B P Q R + angle B Q R P + angle B R P Q) := by
  have hs := h.symm
  obtain ⟨N₁, h1, -, sβ, -, -, -⟩ := h.next
  obtain ⟨N₂, h2, -⟩ := h1.next
  have sα := h.swap.next.choose_spec.2.2.1
  rw [angle_comm hs Q P R] at sβ
  have sc := sinh_pos_iff.2 (gap_pos h.pq)
  have dual := h2.dual_cosines
  have near := fun θ => h.side_near (θ := θ)
  have mem := h.mem_hull
  have hα0 : 0 ≤ angle B P Q R := arccos_nonneg _
  have hαπ : angle B P Q R ≤ π := arccos_le_pi _
  have hβ0 : 0 ≤ angle B Q R P := arccos_nonneg _
  have hβπ : angle B Q R P ≤ π := arccos_le_pi _
  have hγ0 : 0 ≤ angle B R P Q := arccos_nonneg _
  have hγπ : angle B R P Q ≤ π := arccos_le_pi _
  set c := gap B P Q
  set α := angle B P Q R
  set β := angle B Q R P
  set γ := angle B R P Q
  set s := sinh c * sin β with hsdef
  have hs0 : 0 < s := mul_pos sc sβ
  set W : ℝ → ℝ := fun θ => sin β * cosh c * cos θ + cos β * sin θ with hW
  set W' : ℝ → ℝ := fun θ => -(sin β * cosh c * sin θ) + cos β * cos θ with hW'
  have hα : 0 < α := lt_of_le_of_ne hα0 fun h0 => by rw [← h0, sin_zero] at sα; exact lt_irrefl _ sα
  have pyth : ∀ θ, W θ ^ 2 + W' θ ^ 2 = 1 + s ^ 2 := fun θ => by
    have a1 := sin_sq_add_cos_sq θ
    have a2 := sin_sq_add_cos_sq β
    have a3 := cosh_sq c
    simp only [hW, hW', hsdef]
    linear_combination (sin β ^ 2 * cosh c ^ 2 + cos β ^ 2) * a1 + a2 + sin β ^ 2 * a3
  have hsinh : ∀ ρ : ℝ, ∫ r in (0 : ℝ)..ρ, sinh r = cosh ρ - 1 := fun ρ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_cosh r)
      (continuous_sinh.intervalIntegrable _ _), cosh_zero]
  have inner : ∀ θ ∈ Ioo (0 : ℝ) (2 * π),
      ∫ r in Ioi (0 : ℝ), {r | polar P (toward B P Q) N r θ ∈ hull P Q R}.indicator sinh r =
        (Iic α).indicator (fun θ => W θ / √(1 - W' θ ^ 2) - 1) θ := by
    intro θ hθ
    by_cases hθα : θ ≤ α
    · have hw := near θ ⟨hθ.1.le, hθα⟩
      have hW0 : 0 < W θ := hs0.trans hw
      have hq : s / W θ < 1 := (div_lt_one hW0).2 hw
      have hq0 : 0 < s / W θ := div_pos hs0 hW0
      have t1 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1.le (hθα.trans hαπ)
      have t2 : 0 ≤ sin (α - θ) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.1])
      have hρ : 0 ≤ artanh (s / W θ) := artanh_nonneg hq0.le
      have e1 : ∀ r ∈ Ioi (0 : ℝ),
          {r | polar P (toward B P Q) N r θ ∈ hull P Q R}.indicator sinh r =
            (Iic (artanh (s / W θ))).indicator sinh r := by
        intro r hr
        have hr0 : 0 < sinh r := sinh_pos_iff.2 hr
        have : polar P (toward B P Q) N r θ ∈ hull P Q R ↔ r ≤ artanh (s / W θ) := by
          rw [mem, ← artanh_tanh r, artanh_le_artanh_iff ⟨neg_one_lt_tanh r, tanh_lt_one r⟩
            ⟨by linarith, hq⟩, artanh_tanh, tanh_eq_sinh_div_cosh, div_le_div_iff₀ (cosh_pos r) hW0]
          constructor
          · rintro ⟨-, -, f⟩; linarith
          · intro f; exact ⟨by positivity, by positivity, by linarith⟩
        by_cases hm : r ≤ artanh (s / W θ)
        · rw [indicator_of_mem (show r ∈ Iic _ from hm), indicator_of_mem
            (show r ∈ {r | polar P (toward B P Q) N r θ ∈ hull P Q R} from this.2 hm)]
        · rw [indicator_of_notMem (show r ∉ Iic _ from hm), indicator_of_notMem
            (show r ∉ {r | polar P (toward B P Q) N r θ ∈ hull P Q R} from mt this.1 hm)]
      rw [setIntegral_congr_fun measurableSet_Ioi e1, setIntegral_indicator measurableSet_Iic,
        Ioi_inter_Iic, ← intervalIntegral.integral_of_le hρ, hsinh,
        cosh_artanh ⟨by linarith, hq⟩, indicator_of_mem (show θ ∈ Iic α from hθα)]
      have e2 : 1 - (s / W θ) ^ 2 = (1 - W' θ ^ 2) / W θ ^ 2 := by
        have := pyth θ
        field_simp
        linear_combination this
      rw [e2, sqrt_div' _ (sq_nonneg _), sqrt_sq hW0.le, one_div_div]
    · rw [indicator_of_notMem (show θ ∉ Iic α from hθα)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
      have hr0 : 0 < sinh r := sinh_pos_iff.2 hr
      refine indicator_of_notMem (fun hm => ?_) _
      obtain ⟨f1, f2, -⟩ := (mem r θ).1 hm
      push Not at hθα
      rcases lt_or_ge π θ with h0 | h0
      · have : sin θ < 0 := by
          have := sin_pos_of_pos_of_lt_pi (x := θ - π) (by linarith) (by linarith [hθ.2])
          rw [sin_sub_pi] at this; linarith
        nlinarith
      · have : 0 < sin (θ - α) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [show α - θ = -(θ - α) by ring, sin_neg] at f2
        nlinarith
  have deriv : ∀ θ ∈ Icc (0 : ℝ) α, HasDerivAt (fun θ => arccos (W' θ) - θ)
      (W θ / √(1 - W' θ ^ 2) - 1) θ := by
    intro θ hθ
    have hw := near θ hθ
    have hW0 : 0 < W θ := hs0.trans hw
    have hlt : W' θ ^ 2 < 1 := by
      have := pyth θ
      have : s ^ 2 < W θ ^ 2 := by gcongr
      linarith
    have d1 : HasDerivAt W' (-W θ) θ := by
      have := (((hasDerivAt_sin θ).const_mul (sin β * cosh c)).neg).add
        ((hasDerivAt_cos θ).const_mul (cos β))
      refine this.congr_deriv ?_
      simp only [hW]; ring
    have d2 := hasDerivAt_arccos (x := W' θ) (fun h0 => by rw [h0] at hlt; norm_num at hlt)
      (fun h0 => by rw [h0] at hlt; norm_num at hlt)
    refine ((d2.comp θ d1).sub (hasDerivAt_id θ)).congr_deriv ?_
    ring
  have cont : ContinuousOn (fun θ => W θ / √(1 - W' θ ^ 2) - 1) (Icc 0 α) := by
    have cW : Continuous W := by simp only [hW]; fun_prop
    have cW' : Continuous W' := by simp only [hW']; fun_prop
    refine (cW.continuousOn.div (cW'.pow 2 |> continuous_const.sub |>.sqrt).continuousOn
      fun θ hθ => ?_).sub continuousOn_const
    have hw := near θ hθ
    have : s ^ 2 < W θ ^ 2 := by gcongr
    have := pyth θ
    have h4 : 0 < 1 - W' θ ^ 2 := by linarith
    exact (sqrt_pos.2 h4).ne'
  have h2π : α ≤ 2 * π := by linarith [pi_pos]
  rw [areaAbout, intervalIntegral.integral_congr_Ioo_of_le (by positivity) inner,
    intervalIntegral.integral_of_le (by positivity), setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, min_eq_right h2π, ← intervalIntegral.integral_of_le hα0,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ => deriv θ (by rwa [uIcc_of_le hα0] at hθ)) (cont.intervalIntegrable_of_Icc hα0)]
  have e1 : W' α = -cos γ := by simp only [hW']; linear_combination dual
  have e2 : W' 0 = cos β := by simp [hW']
  rw [e1, e2, arccos_neg, arccos_cos hγ0 hγπ, arccos_cos hβ0 hβπ]
  ring

/-- **The angles of a triangle add up to less than `π`.** -/
theorem Tri.defect_pos (h : Tri B P Q R N) :
    angle B P Q R + angle B Q R P + angle B R P Q < π := by
  have h0 : 0 ≤ areaAbout P (toward B P Q) N (hull P Q R) := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
      setIntegral_nonneg measurableSet_Ioi fun r hr => indicator_apply_nonneg fun _ => ?_
    exact (sinh_pos_iff.2 hr).le
  rw [h.area] at h0
  obtain ⟨N₁, h1, -, sβ, -, -, -⟩ := h.next
  obtain ⟨N₂, -, -, sγ, -, -, -⟩ := h1.next
  rw [angle_comm h.symm Q P R] at sβ
  rw [angle_comm h.symm R Q P] at sγ
  have e := h.dual_cosines
  have h1 : 1 < cosh (gap B Q R) := one_lt_cosh.2 (gap_pos h.qr).ne'
  have a0 : 0 ≤ angle B P Q R := arccos_nonneg _
  have b0 : 0 ≤ angle B Q R P := arccos_nonneg _
  have c0 : 0 ≤ angle B R P Q := arccos_nonneg _
  have h2 : cos (π - (angle B Q R P + angle B R P Q)) < cos (angle B P Q R) := by
    rw [cos_pi_sub, cos_add, e]
    nlinarith [mul_pos sβ sγ]
  have h3 : angle B P Q R < π - (angle B Q R P + angle B R P Q) := by
    by_contra! hn
    exact absurd (cos_le_cos_of_nonneg_of_le_pi (by linarith) (arccos_le_pi _) hn) (not_le.2 h2)
  linarith

/-- **Angles determine triangles** (Lučić, Theorem 30.3): two triangles, perhaps of two different
planes, with the same angles have the same sides. -/
theorem angles_determine {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {B' : V' →L[ℝ] V' →L[ℝ] ℝ} {P' Q' R' M : V'} (h : Tri B P Q R N) (h' : Tri B' P' Q' R' M)
    (hα : angle B P Q R = angle B' P' Q' R') (hβ : angle B Q R P = angle B' Q' R' P')
    (hγ : angle B R P Q = angle B' R' P' Q') :
    gap B Q R = gap B' Q' R' ∧ gap B R P = gap B' R' P' ∧ gap B P Q = gap B' P' Q' := by
  obtain ⟨N₁, h1, -, sβ, -, -, -⟩ := h.next
  obtain ⟨N₂, h2, -, sγ, -, -, -⟩ := h1.next
  obtain ⟨-, -, -, sα, -, -, -⟩ := h2.next
  obtain ⟨M₁, h1', -⟩ := h'.next
  obtain ⟨M₂, h2', -⟩ := h1'.next
  rw [angle_comm h.symm Q P R] at sβ
  rw [angle_comm h.symm R Q P] at sγ
  rw [angle_comm h.symm P R Q] at sα
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b → cosh a = cosh b → a = b := fun ha hb e => by
    have := cosh_le_cosh.1 e.le
    have h2 := cosh_le_cosh.1 e.ge
    rw [abs_of_pos ha, abs_of_pos hb] at this h2
    exact le_antisymm this h2
  have e1 := h.dual_cosines
  have e1' := h'.dual_cosines
  have e2 := h1.dual_cosines
  have e2' := h1'.dual_cosines
  have e3 := h2.dual_cosines
  have e3' := h2'.dual_cosines
  rw [← hα, ← hβ, ← hγ] at e1' e2' e3'
  refine ⟨key (gap_pos h.qr) (gap_pos h'.qr) ?_, key (gap_pos h.rp) (gap_pos h'.rp) ?_,
    key (gap_pos h.pq) (gap_pos h'.pq) ?_⟩
  · exact mul_left_cancel₀ (mul_pos sβ sγ).ne' (by linarith)
  · exact mul_left_cancel₀ (mul_pos sγ sα).ne' (by linarith)
  · exact mul_left_cancel₀ (mul_pos sα sβ).ne' (by linarith)

/-- **The defect from the three sides.** In physics the hyperbolic cosines are the factors `γ` of
the three relative velocities, and this is the angle of Wigner's rotation for two boosts of any
directions. -/
theorem Tri.wigner (h : Tri B P Q R N) :
    1 + cos (π - (angle B P Q R + angle B Q R P + angle B R P Q)) =
      (1 + cosh (gap B Q R) + cosh (gap B R P) + cosh (gap B P Q)) ^ 2 /
        ((1 + cosh (gap B Q R)) * (1 + cosh (gap B R P)) * (1 + cosh (gap B P Q))) := by
  have hs := h.symm
  obtain ⟨N₁, h1, -⟩ := h.next
  obtain ⟨N₂, h2, -⟩ := h1.next
  have a1 := h.cosines
  have a2 := h1.cosines
  have a3 := h2.cosines
  have b1 := h.sines
  have b2 := h1.sines
  rw [gap_comm hs P R] at a1 b1
  rw [gap_comm hs Q P] at a2 b2
  rw [angle_comm hs Q P R] at b1
  rw [angle_comm hs R Q P] at b2
  rw [gap_comm hs R Q] at a3
  have pa := sinh_pos_iff.2 (gap_pos h.qr)
  have pb := sinh_pos_iff.2 (gap_pos h.rp)
  have pc := sinh_pos_iff.2 (gap_pos h.pq)
  have xa := cosh_sq (gap B Q R)
  have xb := cosh_sq (gap B R P)
  have xc := cosh_sq (gap B P Q)
  have ca := cosh_pos (gap B Q R)
  have cb := cosh_pos (gap B R P)
  have cc := cosh_pos (gap B P Q)
  have t := sin_sq_add_cos_sq (angle B P Q R)
  rw [cos_pi_sub, cos_add, cos_add, sin_add]
  generalize cosh (gap B Q R) = x at *
  generalize cosh (gap B R P) = y at *
  generalize cosh (gap B P Q) = z at *
  generalize sinh (gap B Q R) = p at *
  generalize sinh (gap B R P) = q at *
  generalize sinh (gap B P Q) = r at *
  have eα : cos (angle B P Q R) = (y * z - x) / (q * r) := by
    rw [eq_div_iff (mul_pos pb pc).ne']; linear_combination a1
  have eβ : cos (angle B Q R P) = (x * z - y) / (p * r) := by
    rw [eq_div_iff (mul_pos pa pc).ne']; linear_combination a2
  have eγ : cos (angle B R P Q) = (x * y - z) / (p * q) := by
    rw [eq_div_iff (mul_pos pa pb).ne']; linear_combination a3
  set D := q * r * sin (angle B P Q R) with hD
  have sα : sin (angle B P Q R) = D / (q * r) := by rw [hD]; field_simp
  have sγ : sin (angle B R P Q) = D / (p * q) := by
    rw [hD, eq_div_iff (mul_pos pa pb).ne']; linear_combination q * b2
  have sβ : sin (angle B Q R P) = D / (p * r) := by
    rw [hD, eq_div_iff (mul_pos pa pc).ne']; linear_combination p * b1 + q * b2
  have D2 : D ^ 2 = (y ^ 2 - 1) * (z ^ 2 - 1) - (y * z - x) ^ 2 := by
    have : cos (angle B P Q R) * (q * r) = y * z - x := by rw [eα]; field_simp
    rw [← this, hD]
    linear_combination q ^ 2 * r ^ 2 * t + (1 - z ^ 2) * xb - q ^ 2 * xc
  have x1 : 0 < x - 1 := by nlinarith [sq_pos_of_pos pa]
  have y1 : 0 < y - 1 := by nlinarith [sq_pos_of_pos pb]
  have z1 : 0 < z - 1 := by nlinarith [sq_pos_of_pos pc]
  have e : (cos (angle B P Q R) * cos (angle B Q R P) - sin (angle B P Q R) * sin (angle B Q R P)) *
      cos (angle B R P Q) - (sin (angle B P Q R) * cos (angle B Q R P) +
        cos (angle B P Q R) * sin (angle B Q R P)) * sin (angle B R P Q) =
      ((y * z - x) * (x * z - y) * (x * y - z) -
        D ^ 2 * ((y * z - x) + (x * z - y) + (x * y - z))) / (p ^ 2 * q ^ 2 * r ^ 2) := by
    rw [eα, eβ, eγ, sα, sβ, sγ]
    field_simp
    ring
  rw [e, D2, show p ^ 2 = (x - 1) * (x + 1) by linear_combination -xa,
    show q ^ 2 = (y - 1) * (y + 1) by linear_combination -xb,
    show r ^ 2 = (z - 1) * (z + 1) by linear_combination -xc]
  field_simp
  ring

/-- **Any three points that do not lie on one line are the corners of a triangle**: if the
directions from `P` to `Q` and to `R` are neither equal nor opposite, the line `PQ` has a unit
normal on the side of `R`. -/
theorem exists_tri (hs : ∀ X Y, B X Y = B Y X) (hd : Module.finrank ℝ V = 3) (hP : B P P = -1)
    (hQ : B Q Q = -1) (hR : B R R = -1) (pq : B P Q < -1) (qr : B Q R < -1) (rp : B R P < -1)
    (line : B (toward B P Q) (toward B P R) ^ 2 < 1) : ∃ N, Tri B P Q R N := by
  have pr : B P R < -1 := by rw [hs]; exact rp
  obtain ⟨hPT, hTT, hQT⟩ := toward_unit hs hP hQ pq
  obtain ⟨hPU, hUU, hRU⟩ := toward_unit hs hP hR pr
  have hUT := hs (toward B P R) (toward B P Q)
  set t := B (toward B P Q) (toward B P R) with ht
  have h0 : 0 < 1 - t ^ 2 := by linarith
  have hl := sqrt_pos.2 h0
  have hl2 := sq_sqrt h0.le
  set l := √(1 - t ^ 2)
  have eR : B R (toward B P Q) = sinh (gap B P R) * t := by
    have := congrArg (fun v => B v (toward B P Q)) (toward_expand pr)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hPT, hUT] at this
    rw [this]; ring
  have eQ : B Q (toward B P R) = sinh (gap B P Q) * t := by
    have := congrArg (fun v => B v (toward B P R)) (toward_expand pq)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hPU, ← ht] at this
    rw [this]; ring
  refine ⟨l⁻¹ • (toward B P R - t • toward B P Q), hs, hd, hP, hQ, hR, pq, qr, rp, ?_, ?_, ?_, ?_⟩
  · simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, hUU, hTT, hUT, ← ht]
    field_simp
    linear_combination -hl2
  · simp only [map_sub, map_smul, smul_eq_mul, hPU, hPT]; ring
  · simp only [map_sub, map_smul, smul_eq_mul, eQ, hQT]; ring
  · simp only [map_sub, map_smul, smul_eq_mul, hRU, eR]
    have := sinh_pos_iff.2 (gap_pos pr)
    rw [show sinh (gap B P R) - t * (sinh (gap B P R) * t) = sinh (gap B P R) * (1 - t ^ 2) by ring]
    positivity

/-- **The area element in polar coordinates**: the map `polar` takes from the form `B` the metric
`dr² + sinh² r dθ²`, whose area element is `sinh r dr dθ`. -/
theorem polar_element {T : V} (hf : Frame B P T N) (hs : ∀ X Y, B X Y = B Y X) (q : ℝ × ℝ) :
    (Glued.pull (fun _ => B) fun p : ℝ × ℝ => polar P T N p.1 p.2).E q = 1 ∧
      (Glued.pull (fun _ => B) fun p : ℝ × ℝ => polar P T N p.1 p.2).F q = 0 ∧
        (Glued.pull (fun _ => B) fun p : ℝ × ℝ => polar P T N p.1 p.2).G q = sinh q.1 ^ 2 := by
  obtain ⟨pp, tt, nn, pt, pn, tn⟩ := hf
  have tp : B T P = 0 := by rw [hs, pt]
  have np : B N P = 0 := by rw [hs, pn]
  have nt : B N T = 0 := by rw [hs, tn]
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ => polar P T N p.1 p.2) q := by
    unfold polar; fun_prop
  have eU : SurfaceMetric.dU (fun p : ℝ × ℝ => polar P T N p.1 p.2) q =
      sinh q.1 • P + cosh q.1 • (cos q.2 • T + sin q.2 • N) := by
    have h1 : HasDerivAt (fun s => polar P T N s q.2)
        (sinh q.1 • P + cosh q.1 • (cos q.2 • T + sin q.2 • N)) q.1 := by
      unfold polar
      exact ((hasDerivAt_cosh q.1).smul_const P).add ((hasDerivAt_sinh q.1).smul_const _)
    have h2 : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, q.2)) q.1 h2).unique h1
  have eV : SurfaceMetric.dV (fun p : ℝ × ℝ => polar P T N p.1 p.2) q =
      sinh q.1 • (-sin q.2 • T + cos q.2 • N) := by
    have h1 : HasDerivAt (fun t => polar P T N q.1 t)
        (sinh q.1 • (-sin q.2 • T + cos q.2 • N)) q.2 := by
      unfold polar
      exact ((((hasDerivAt_cos q.2).smul_const T).add
        ((hasDerivAt_sin q.2).smul_const N)).const_smul (sinh q.1)).const_add _
    have h2 : HasDerivAt (fun t : ℝ => (q.1, t)) ((0 : ℝ), (1 : ℝ)) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (q.1, t)) q.2 h2).unique h1
  have a1 := sin_sq_add_cos_sq q.2
  have a2 := cosh_sq q.1
  simp only [Glued.pull, eU, eV, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, pp, tt, nn,
    pt, pn, tn, tp, np, nt]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination cosh q.1 ^ 2 * a1 + a2
  · ring
  · linear_combination sinh q.1 ^ 2 * a1

/-! ## Walks around polygons -/

/-- The translation along the polygonal line `q 0 → q 1 → … → q n`. -/
noncomputable def walk (B : V →L[ℝ] V →L[ℝ] ℝ) (q : ℕ → V) : ℕ → V → V
  | 0, x => x
  | n + 1, x => carry B (q n) (q (n + 1)) (walk B q n x)

/-- The translation back along a side undoes the translation. -/
theorem Tri.carry_back (h : Tri B P Q R N) (x : V) : carry B P Q (carry B Q P x) = x := by
  have hs := h.symm
  have qp := h.swap.pq
  obtain ⟨hQT, hTT, -⟩ := toward_unit hs h.qq h.pp qp
  have hTN : B (toward B Q P) N = 0 := by
    simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, h.pn, h.qn]; ring
  have hf : Frame B Q (toward B Q P) N := ⟨h.qq, hTT, h.nn, hQT, h.qn, hTN⟩
  conv_lhs => rw [hf.expand hs h.dim x]
  rw [carry_frame hs h.qq h.pp qp h.qn h.pn, sub_eq_add_neg, ← neg_smul,
    carry_frame hs h.pp h.qq h.pq h.pn h.qn]
  conv_rhs => rw [hf.expand hs h.dim x]
  module

theorem spin_spin {T : V} (hf : Frame B P T N) (hs : ∀ X Y, B X Y = B Y X) (φ ψ : ℝ) (x : V) :
    spin B P T N φ (spin B P T N ψ x) = spin B P T N (φ + ψ) x := by
  obtain ⟨pp, tt, nn, pt, pn, tn⟩ := hf
  have tp : B T P = 0 := by rw [hs, pt]
  have np : B N P = 0 := by rw [hs, pn]
  have nt : B N T = 0 := by rw [hs, tn]
  simp only [spin, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, pp, tt, nn, pt, pn, tn,
    tp, np, nt, cos_add, sin_add]
  match_scalars <;> ring

/-- A rotation does not depend on the frame in which it is written. -/
theorem spin_frame (P T N : V) (α φ : ℝ) (x : V) :
    spin B P (cos α • T + sin α • N) (cos α • N - sin α • T) φ x = spin B P T N φ x := by
  have hsc := sin_sq_add_cos_sq α
  simp only [spin, map_add, map_sub, map_smul, smul_eq_mul]
  match_scalars
  · ring
  · linear_combination (B x T * cos φ - B x N * sin φ) * hsc
  · linear_combination (B x T * sin φ + B x N * cos φ) * hsc

theorem Tri.frame (h : Tri B P Q R N) : Frame B P (toward B P Q) N := by
  obtain ⟨hPT, hTT, -⟩ := toward_unit h.symm h.pp h.qq h.pq
  refine ⟨h.pp, hTT, h.nn, hPT, h.pn, ?_⟩
  simp only [toward, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul, h.pn, h.qn]; ring

/-- **Around a polygon.** The polygon `P, q 0, …, q (n + 1)` is cut from `P` into triangles, each on
the far side of the one before (`turn`). The translations along its sides leave the rotation about
`P` by the sum of the defects, against the sense of the walk. -/
theorem fan (n : ℕ) {q M : ℕ → V} (h : ∀ i ≤ n, Tri B P (q i) (q (i + 1)) (M i))
    (turn : ∀ i < n, M (i + 1) = cos (angle B P (q i) (q (i + 1))) • M i -
      sin (angle B P (q i) (q (i + 1))) • toward B P (q i)) (x : V) :
    carry B (q (n + 1)) P (walk B q (n + 1) (carry B P (q 0) x)) =
      spin B P (toward B P (q 0)) (M 0) (-∑ i ∈ Finset.range (n + 1),
        (π - (angle B P (q i) (q (i + 1)) + angle B (q i) (q (i + 1)) P +
          angle B (q (i + 1)) P (q i)))) x := by
  have same : ∀ i ≤ n, ∀ φ y, spin B P (toward B P (q i)) (M i) φ y =
      spin B P (toward B P (q 0)) (M 0) φ y := by
    intro i
    induction i with
    | zero => intro _ φ y; rfl
    | succ i ih =>
      intro hi φ y
      rw [← ih (by omega) φ y, ← spin_frame P _ (M i) (angle B P (q i) (q (i + 1))) φ y,
        ← turn i (by omega)]
      obtain ⟨-, -, -, -, -, -, e⟩ := (h i (by omega)).swap.next
      rw [← e]
  induction n with
  | zero => simpa [walk] using (h 0 le_rfl).around x
  | succ n ih =>
    have ih := ih (fun i hi => h i (by omega)) (fun i hi => turn i (by omega))
      (fun i hi => same i (by omega))
    have h1 := h (n + 1) le_rfl
    have e : walk B q (n + 1) (carry B P (q 0) x) =
        carry B P (q (n + 1)) (carry B (q (n + 1)) P (walk B q (n + 1) (carry B P (q 0) x))) :=
      (h1.carry_back _).symm
    rw [walk, e, h1.around, ih, same (n + 1) le_rfl, spin_spin (h 0 (by omega)).frame h1.symm,
      Finset.sum_range_succ _ (n + 1)]
    congr 1
    ring

/-- **Area is defect** for every polygon with geodesic sides in any surface of the constant
curvature `-1 / k²`, cut into smooth patches (`Glued.Surface`). Vertices of the cut that lie inside
a side have the angle `π` and are not counted among the corners. -/
theorem polygon_defect {ι ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {b : W → W →L[ℝ] W →L[ℝ] ℝ}
    {r : ι → ℝ × ℝ → W} {vertex : ι × Fin 4 → ν} (S : Glued.Surface b r vertex)
    (loops : S.rim.card = S.innerᶜ.card) (disc : S.chi = 1)
    (geodesic : ∀ e ∉ S.inner, Glued.bending b (r e.1) e.2 = 0) {k : ℝ} (hk : k ≠ 0)
    (curvature : ∀ i, ∀ p ∈ IntroStokes.square, (Glued.pull b (r i)).K p = -1 / k ^ 2)
    {corners : Finset ν} (hc : corners ⊆ S.rim)
    (straight : ∀ x ∈ S.rim \ corners, Glued.angleAt b r vertex x = π) :
    ∑ i, Glued.area b (r i) =
      k ^ 2 * ((corners.card - 2) * π - ∑ x ∈ corners, Glued.angleAt b r vertex x) := by
  have e := Glued.polygon_area S loops disc geodesic curvature
  rw [← Finset.sum_sdiff hc, Finset.sum_congr rfl straight, Finset.sum_const, nsmul_eq_mul,
    Finset.card_sdiff_of_subset hc, Nat.cast_sub (Finset.card_le_card hc)] at e
  field_simp at e
  linear_combination e

end HypTriangle
