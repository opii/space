import Mathlib
import SpaceLean.IntroStokes
import SpaceLean.SurfaceMetric

/-!
# Gauss–Bonnet for a surface glued from patches

The curvature inside a surface and the turning along its rim add up to `2π χ`. `SurfaceMetric.lean`
proves this for a coordinate rectangle; here finitely many curved quadrilaterals are glued into a
surface, closed or with a rim, orientable or not. The surface lies in a normed space of any
dimension with a metric `B` of the class `C²` that may change from point to point. So the theorem
covers surfaces in Euclid's space, regions of a chart with its own metric, and every surface that is
embedded in some space, whatever its metric.

* **A patch** (`IsPatch`) is a map of the unit square of the class `C³`. The metric that it takes
  from the space (`pull`) has the curvature `K` of `SurfaceMetric.lean`; `total` is `∬ K dA`.
* **The geodesic curvature** of a curve depends only on the curve, the metric and the side toward
  which it is counted (`turn`); seen from the other side it changes its sign (`turn_across`).
* **One patch** (`patch_gauss_bonnet`): the curvature inside, the four sides and the four exterior
  angles add up to `2π`.
* **Around a point** (`angles_around`): the angles of sectors that fill a plane once add up to `2π`.
* **The surface** (`Surface`): the inner sides are glued in pairs, with one tangent plane and the
  patches on different sides; around an inner vertex the patches fill the tangent plane. Then the
  inner sides cancel (`Surface.inner_sides`), and counting gives the theorem: `gauss_bonnet` with a
  rim, `closed_gauss_bonnet` without one, `cone_points` where angles are missing, and
  `geodesic_polygon` for a disc with geodesic sides; in constant curvature its excess is the area
  (`polygon_area`).
* **Creases** (`creases`): if the patches only share their sides, each with a metric of its own, the
  curvature inside, along the sides and at the vertices adds up to `2π χ`; for a mesh of triangles
  it is the discrete theorem (`mesh`).
* **Every torus** has the total curvature zero, however it is bent and in every metric (`torus`).
-/

set_option maxSynthPendingDepth 3

namespace Glued

open Set Filter Topology Real MeasureTheory SurfaceMetric IntroStokes

section Patch

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : V → V →L[ℝ] V →L[ℝ] ℝ}

/-- The metric that a patch `r(u, v)` takes from the metric `B` of the space around it. -/
noncomputable def pull (B : V → V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ × ℝ → V) : SurfaceMetric :=
  ⟨fun q => B (r q) (dU r q) (dU r q), fun q => B (r q) (dU r q) (dV r q),
    fun q => B (r q) (dV r q) (dV r q)⟩

/-- The product of the vector `w` with the covariant acceleration of a curve that passes the point
`p` with the velocity `T` and the second derivative `A` (Koszul's formula). -/
noncomputable def acc (B : V → V →L[ℝ] V →L[ℝ] ℝ) (p T A w : V) : ℝ :=
  B p A w + fderiv ℝ B p T T w - fderiv ℝ B p w T T / 2

/-- **The geodesic curvature times the speed**, `κ_g ds/dt`, of a curve on a surface, at the point
`p` with the velocity `T` and the second derivative `A`, counted toward the side of the tangent
vector `w`. -/
noncomputable def turn (B : V → V →L[ℝ] V →L[ℝ] ℝ) (p T A w : V) : ℝ :=
  (acc B p T A w * B p T T - B p w T * acc B p T A T) /
    (B p T T * √(B p T T * B p w w - B p w T ^ 2))

/-- The angle between two vectors, measured by the form `b`. -/
noncomputable def wedge (b : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) : ℝ :=
  arccos (b v w / (√(b v v) * √(b w w)))

/-- The direction in which a curve is run does not matter. -/
theorem turn_neg (p T A w : V) : turn B p (-T) A w = turn B p T A w := by
  have h1 : ∀ z, acc B p (-T) A z = acc B p T A z := fun z => by simp [acc]
  have h2 : acc B p T A (-T) = -acc B p T A T := by simp [acc]; ring
  unfold turn
  rw [h1, h1, h2]
  simp

/-- **Seen from the other side** a curve bends the opposite way: if `w' = a T - b w` with `b > 0`,
the curvature changes its sign. -/
theorem turn_across (hs : ∀ x X Y, B x X Y = B x Y X) {a b : ℝ} (hb : 0 < b) (p T A w : V) :
    turn B p T A (a • T - b • w) = -turn B p T A w := by
  have h1 : acc B p T A (a • T - b • w) = a * acc B p T A T - b * acc B p T A w := by
    simp [acc]; ring
  have h2 : B p (a • T - b • w) T = a * B p T T - b * B p w T := by simp
  have h3 : B p T T * B p (a • T - b • w) (a • T - b • w) - (a * B p T T - b * B p w T) ^ 2 =
      b ^ 2 * (B p T T * B p w w - B p w T ^ 2) := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [hs p T w]; ring
  unfold turn
  rw [h1, h2, h3, sqrt_mul (sq_nonneg b), sqrt_sq hb.le, ← neg_div,
    ← mul_div_mul_left _ (B p T T * √(B p T T * B p w w - B p w T ^ 2)) hb.ne']
  congr 1 <;> ring

/-- The derivative of a product `B(r)(X, Y)` along a patch. -/
theorem fderiv_form {r X Y : ℝ × ℝ → V} {q : ℝ × ℝ} (hB : DifferentiableAt ℝ B (r q))
    (hr : DifferentiableAt ℝ r q) (hX : DifferentiableAt ℝ X q) (hY : DifferentiableAt ℝ Y q)
    (h : ℝ × ℝ) :
    fderiv ℝ (fun z => B (r z) (X z) (Y z)) q h =
      fderiv ℝ B (r q) (fderiv ℝ r q h) (X q) (Y q) + B (r q) (fderiv ℝ X q h) (Y q) +
        B (r q) (X q) (fderiv ℝ Y q h) := by
  have h1 : HasFDerivAt (fun z => B (r z)) ((fderiv ℝ B (r q)).comp (fderiv ℝ r q)) q :=
    hB.hasFDerivAt.comp q hr.hasFDerivAt
  have h2 := (h1.clm_apply hX.hasFDerivAt).clm_apply hY.hasFDerivAt
  rw [h2.fderiv]
  simp
  ring

theorem fderiv_symm (hs : ∀ x X Y, B x X Y = B x Y X) {p : V} (hB : DifferentiableAt ℝ B p)
    (h X Y : V) : fderiv ℝ B p h X Y = fderiv ℝ B p h Y X := by
  have h1 : ∀ X Y : V, fderiv ℝ (fun x => B x X Y) p h = fderiv ℝ B p h X Y := by
    intro X Y
    have := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const X p)).clm_apply (hasFDerivAt_const Y p)
    rw [this.fderiv]; simp
  rw [← h1, ← h1]
  congr 2
  ext x; exact hs x X Y

private theorem bend_algebra {E F G W s : ℝ} (a b : ℝ) (hE : E ≠ 0) (hs : s ^ 2 = W) (h0 : s ≠ 0) :
    s * (1 * ((E * b - F * a) / W) - 0 * ((G * a - F * b) / W)) /
      (E * (1 * 1) + F * (1 * 0 + 0 * 1) + G * (0 * 0)) = (b * E - F * a) / (E * s) := by
  subst hs
  simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, sub_zero]
  field_simp

private theorem bend_algebra' {E F G W s : ℝ} (a b : ℝ) (hG : G ≠ 0) (hs : s ^ 2 = W) (h0 : s ≠ 0) :
    s * (0 * ((E * b - F * a) / W) - 1 * ((G * a - F * b) / W)) /
      (E * (0 * 0) + F * (0 * 1 + 1 * 0) + G * (1 * 1)) = (-a * G - -F * b) / (G * s) := by
  subst hs
  simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, zero_sub]
  field_simp
  ring

/-- Along a line `v = const` the curvature of `SurfaceMetric` is `turn`, counted toward `V`. -/
theorem bend_U (hs : ∀ x X Y, B x X Y = B x Y X) {r : ℝ × ℝ → V} {p : ℝ × ℝ}
    (hr : ContDiffAt ℝ 2 r p) (hB : DifferentiableAt ℝ B (r p)) (hE : 0 < (pull B r).E p)
    (hW : 0 < (pull B r).W p) :
    (pull B r).bend p (1, 0) ((pull B r).nUU p) =
      turn B (r p) (dU r p) (dU (dU r) p) (dV r p) := by
  have d0 : DifferentiableAt ℝ r p := hr.differentiableAt (by norm_num)
  have d1 : ∀ w : ℝ × ℝ, DifferentiableAt ℝ (fun q => fderiv ℝ r q w) p := fun w =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have a1 : dU (pull B r).E p / 2 = acc B (r p) (dU r p) (dU (dU r) p) (dU r p) := by
    have := fderiv_form hB d0 (d1 (1, 0)) (d1 (1, 0)) (1, 0)
    change fderiv ℝ (fun z => B (r z) (fderiv ℝ r z (1, 0)) (fderiv ℝ r z (1, 0))) p (1, 0) / 2 = _
    rw [this, hs (r p) (fderiv ℝ r p (1, 0)), acc]
    delta dU; ring
  have a2 : dU (pull B r).F p - dV (pull B r).E p / 2 =
      acc B (r p) (dU r p) (dU (dU r) p) (dV r p) := by
    have e1 := fderiv_form hB d0 (d1 (1, 0)) (d1 (0, 1)) (1, 0)
    have e2 := fderiv_form hB d0 (d1 (1, 0)) (d1 (1, 0)) (0, 1)
    have e3 : fderiv ℝ (fun q => fderiv ℝ r q (0, 1)) p (1, 0) =
      fderiv ℝ (fun q => fderiv ℝ r q (1, 0)) p (0, 1) := dU_dV_comm hr
    change fderiv ℝ (fun z => B (r z) (fderiv ℝ r z (1, 0)) (fderiv ℝ r z (0, 1))) p (1, 0) -
      fderiv ℝ (fun z => B (r z) (fderiv ℝ r z (1, 0)) (fderiv ℝ r z (1, 0))) p (0, 1) / 2 = _
    rw [e1, e2, e3, hs (r p) (fderiv ℝ (fun q => fderiv ℝ r q (1, 0)) p (0, 1)), acc]
    delta dU dV; ring
  have hw : (pull B r).W p = B (r p) (dU r p) (dU r p) * B (r p) (dV r p) (dV r p) -
      B (r p) (dV r p) (dU r p) ^ 2 := by rw [hs (r p) (dV r p) (dU r p)]; rfl
  have hs' := sq_sqrt hW.le
  have hs0 : √((pull B r).W p) ≠ 0 := (sqrt_pos.2 hW).ne'
  have hE' : B (r p) (dU r p) (dU r p) ≠ 0 := hE.ne'
  rw [nUU, a1, a2, turn, ← hw, hs (r p) (dV r p) (dU r p)]
  exact bend_algebra _ _ hE' hs' hs0

/-- Along a line `u = const` it is `turn` counted toward `-U`. -/
theorem bend_V (hs : ∀ x X Y, B x X Y = B x Y X) {r : ℝ × ℝ → V} {p : ℝ × ℝ}
    (hr : ContDiffAt ℝ 2 r p) (hB : DifferentiableAt ℝ B (r p)) (hG : 0 < (pull B r).G p)
    (hW : 0 < (pull B r).W p) :
    (pull B r).bend p (0, 1) ((pull B r).nVV p) =
      turn B (r p) (dV r p) (dV (dV r) p) (-dU r p) := by
  have d0 : DifferentiableAt ℝ r p := hr.differentiableAt (by norm_num)
  have d1 : ∀ w : ℝ × ℝ, DifferentiableAt ℝ (fun q => fderiv ℝ r q w) p := fun w =>
    ((hr.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have a1 : dV (pull B r).G p / 2 = acc B (r p) (dV r p) (dV (dV r) p) (dV r p) := by
    have := fderiv_form hB d0 (d1 (0, 1)) (d1 (0, 1)) (0, 1)
    change fderiv ℝ (fun z => B (r z) (fderiv ℝ r z (0, 1)) (fderiv ℝ r z (0, 1))) p (0, 1) / 2 = _
    rw [this, hs (r p) (fderiv ℝ r p (0, 1)), acc]
    delta dV; ring
  have a2 : dV (pull B r).F p - dU (pull B r).G p / 2 =
      acc B (r p) (dV r p) (dV (dV r) p) (dU r p) := by
    have e1 := fderiv_form hB d0 (d1 (1, 0)) (d1 (0, 1)) (0, 1)
    have e2 := fderiv_form hB d0 (d1 (0, 1)) (d1 (0, 1)) (1, 0)
    have e3 : fderiv ℝ (fun q => fderiv ℝ r q (0, 1)) p (1, 0) =
      fderiv ℝ (fun q => fderiv ℝ r q (1, 0)) p (0, 1) := dU_dV_comm hr
    change fderiv ℝ (fun z => B (r z) (fderiv ℝ r z (1, 0)) (fderiv ℝ r z (0, 1))) p (0, 1) -
      fderiv ℝ (fun z => B (r z) (fderiv ℝ r z (0, 1)) (fderiv ℝ r z (0, 1))) p (1, 0) / 2 = _
    rw [e1, e2, e3,
      hs (r p) (fderiv ℝ r p (0, 1)) (fderiv ℝ (fun q => fderiv ℝ r q (1, 0)) p (0, 1)),
      hs (r p) (fderiv ℝ r p (1, 0)), acc,
      fderiv_symm hs hB (fderiv ℝ r p (0, 1)) (fderiv ℝ r p (1, 0)) (fderiv ℝ r p (0, 1))]
    delta dU dV; ring
  have a3 : ∀ T A w, acc B (r p) T A (-w) = -acc B (r p) T A w := fun T A w => by
    simp [acc]; ring
  have hw : (pull B r).W p = B (r p) (dV r p) (dV r p) * B (r p) (-dU r p) (-dU r p) -
      B (r p) (-dU r p) (dV r p) ^ 2 := by
    simp only [map_neg, neg_apply, neg_neg, neg_sq]; rw [mul_comm]; rfl
  have hs' := sq_sqrt hW.le
  have hs0 : √((pull B r).W p) ≠ 0 := (sqrt_pos.2 hW).ne'
  have hG' : B (r p) (dV r p) (dV r p) ≠ 0 := hG.ne'
  rw [nVV, a1, a2, turn, ← hw, a3, map_neg, neg_apply]
  exact bend_algebra' _ _ hG' hs' hs0

/-! ### The four sides of a patch -/

/-- The directions in which the four sides of the square are run; at each side the next direction
points inward. -/
def dir : Fin 4 → ℝ × ℝ
  | 0 => (1, 0)
  | 1 => (0, 1)
  | 2 => (-1, 0)
  | 3 => (0, -1)

/-- The side `k` of a patch, a curve on the surface. -/
def arc (r : ℝ × ℝ → V) (k : Fin 4) (t : ℝ) : V := r (side k t)

/-- The tangent vector that points from the side `k` into the patch. -/
noncomputable def inward (r : ℝ × ℝ → V) (k : Fin 4) (t : ℝ) : V :=
  fderiv ℝ r (side k t) (dir (k + 1))

/-- The integral of the geodesic curvature along the side `k`, counted toward the patch. -/
noncomputable def bending (B : V → V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ × ℝ → V) (k : Fin 4) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    turn B (arc r k t) (deriv (arc r k) t) (deriv (deriv (arc r k)) t) (inward r k t)

/-- The angle of the patch at the corner where the side `k` begins. -/
noncomputable def corner (B : V → V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ × ℝ → V) (k : Fin 4) : ℝ :=
  wedge (B (arc r k 0)) (fderiv ℝ r (side k 0) (dir k)) (inward r k 0)

/-- The total curvature `∬ K dA` of a patch. -/
noncomputable def total (B : V → V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ × ℝ → V) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, (pull B r).K (u, v) * √((pull B r).W (u, v))

/-- A patch of a surface: a map of the unit square of the class `C³`, into a space with a metric of
the class `C²`, that gives the tangent planes a positive definite metric. -/
structure IsPatch (B : V → V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ × ℝ → V) : Prop where
  smooth : ∀ p ∈ square, ContDiffAt ℝ 3 r p
  metric : ∀ p ∈ square, ContDiffAt ℝ 2 B (r p)
  positive : ∀ p ∈ square, 0 < (pull B r).E p ∧ 0 < (pull B r).W p

theorem hasDerivAt_side (k : Fin 4) (t : ℝ) : HasDerivAt (side k) (dir k) t := by
  have h : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
  fin_cases k
  · exact (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
  · exact (hasDerivAt_const t 1).prodMk (hasDerivAt_id t)
  · exact h.prodMk (hasDerivAt_const t 1)
  · exact (hasDerivAt_const t 0).prodMk h

theorem side_mem (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : side k t ∈ square := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases k <;> simp [side, square, h0, h1]

theorem arc_deriv {r : ℝ × ℝ → V} {k : Fin 4} {t : ℝ} (h : ContDiffAt ℝ 2 r (side k t)) :
    deriv (arc r k) t = fderiv ℝ r (side k t) (dir k) ∧
      deriv (deriv (arc r k)) t =
        fderiv ℝ (fun q => fderiv ℝ r q (dir k)) (side k t) (dir k) := by
  have first : ∀ s, ContDiffAt ℝ 2 r (side k s) →
      deriv (arc r k) s = fderiv ℝ r (side k s) (dir k) := fun s hs =>
    ((hs.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_side k s)).deriv
  refine ⟨first t h, ?_⟩
  have near : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 r (side k s) :=
    (hasDerivAt_side k t).continuousAt.eventually (h.eventually (by simp))
  have e : deriv (arc r k) =ᶠ[𝓝 t] fun s => fderiv ℝ r (side k s) (dir k) := near.mono first
  rw [e.deriv_eq]
  have d : DifferentiableAt ℝ (fun q => fderiv ℝ r q (dir k)) (side k t) :=
    ((h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  exact (d.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_side k t)).deriv

theorem turn_inward (hs : ∀ x X Y, B x X Y = B x Y X) (p T A w : V) :
    turn B p T A (-w) = -turn B p T A w := by
  simpa using turn_across hs (a := 0) one_pos p T A w

theorem wedge_neg (b : V →L[ℝ] V →L[ℝ] ℝ) (v w : V) : wedge b v (-w) = π - wedge b v w := by
  simp only [wedge, map_neg, neg_apply, neg_neg, neg_div, arccos_neg]

theorem wedge_comm {b : V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ X Y, b X Y = b Y X) (v w : V) :
    wedge b v w = wedge b w v := by
  simp only [wedge]; rw [hs v w, mul_comm (√(b v v))]

theorem wedge_angle {r : ℝ × ℝ → V} {p : ℝ × ℝ} (hE : 0 < (pull B r).E p)
    (hW : 0 < (pull B r).W p) : wedge (B (r p)) (dU r p) (dV r p) = (pull B r).angle p := by
  obtain ⟨h0, h1, h2⟩ := (pull B r).angle_spec hE hW
  rw [← arccos_cos h0.le h1.le, h2]; rfl

theorem IsPatch.regular {r : ℝ × ℝ → V} (h : IsPatch B r) {p : ℝ × ℝ} (hp : p ∈ square) :
    (pull B r).Regular p := by
  have h3 := h.smooth p hp
  have hB : ContDiffAt ℝ 2 (fun q => B (r q)) p :=
    (h.metric p hp).comp p (h3.of_le (by norm_num))
  have hd : ∀ w : ℝ × ℝ, ContDiffAt ℝ 2 (fun q => fderiv ℝ r q w) p := fun w =>
    (h3.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  exact ⟨(hB.clm_apply (hd _)).clm_apply (hd _), (hB.clm_apply (hd _)).clm_apply (hd _),
    (hB.clm_apply (hd _)).clm_apply (hd _), h.positive p hp⟩

private theorem dir_neg {r : ℝ × ℝ → V} (q : ℝ × ℝ) :
    fderiv ℝ r q (-1, 0) = -dU r q ∧ fderiv ℝ r q (0, -1) = -dV r q := by
  constructor
  · rw [dU, ← map_neg]; simp
  · rw [dV, ← map_neg]; simp

private theorem dir_neg_neg {r : ℝ × ℝ → V} (q : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ r q (-1, 0)) q (-1, 0) = dU (dU r) q ∧
      fderiv ℝ (fun q => fderiv ℝ r q (0, -1)) q (0, -1) = dV (dV r) q := by
  have h1 : (fun q => fderiv ℝ r q (-1, 0)) = fun q => -dU r q := funext fun q => (dir_neg q).1
  have h2 : (fun q => fderiv ℝ r q (0, -1)) = fun q => -dV r q := funext fun q => (dir_neg q).2
  constructor
  · rw [h1, (dir_neg (r := fun q => -dU r q) q).1, dU, fderiv_fun_neg]; simp [dU]
  · rw [h2, (dir_neg (r := fun q => -dV r q) q).2, dV, fderiv_fun_neg]; simp [dV]

/-- **The theorem of Gauss and Bonnet for one patch**: the curvature inside, the geodesic curvature
of the four sides and the four exterior angles add up to `2π`. -/
theorem patch_gauss_bonnet (hs : ∀ x X Y, B x X Y = B x Y X) {r : ℝ × ℝ → V} (h : IsPatch B r) :
    total B r + ∑ k, bending B r k + ∑ k, (π - corner B r k) = 2 * π := by
  have two : ∀ p ∈ square, ContDiffAt ℝ 2 r p := fun p hp => (h.smooth p hp).of_le (by norm_num)
  have dB : ∀ p ∈ square, DifferentiableAt ℝ B (r p) := fun p hp =>
    (h.metric p hp).differentiableAt (by norm_num)
  have pG : ∀ p ∈ square, 0 < (pull B r).G p := fun p hp => by
    obtain ⟨h1, h2⟩ := h.positive p hp
    unfold SurfaceMetric.W at h2
    nlinarith [sq_nonneg ((pull B r).F p)]
  have bU : ∀ p ∈ square, turn B (r p) (dU r p) (dU (dU r) p) (dV r p) =
      (pull B r).bend p (1, 0) ((pull B r).nUU p) := fun p hp =>
    (bend_U hs (two p hp) (dB p hp) (h.positive p hp).1 (h.positive p hp).2).symm
  have bV : ∀ p ∈ square, turn B (r p) (dV r p) (dV (dV r) p) (-dU r p) =
      (pull B r).bend p (0, 1) ((pull B r).nVV p) := fun p hp =>
    (bend_V hs (two p hp) (dB p hp) (pG p hp) (h.positive p hp).2).symm
  have i0 : bending B r 0 =
      ∫ u in (0 : ℝ)..1, (pull B r).bend (u, 0) (1, 0) ((pull B r).nUU (u, 0)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hp := side_mem 0 ht
    obtain ⟨e1, e2⟩ := arc_deriv (two _ hp)
    simp only [e1, e2]
    exact bU _ hp
  have i1 : bending B r 1 =
      ∫ v in (0 : ℝ)..1, (pull B r).bend (1, v) (0, 1) ((pull B r).nVV (1, v)) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hp := side_mem 1 ht
    obtain ⟨e1, e2⟩ := arc_deriv (two _ hp)
    simp only [e1, e2, inward]
    exact (congrArg _ (dir_neg _).1).trans (bV _ hp)
  have i2 : bending B r 2 =
      -∫ u in (0 : ℝ)..1, (pull B r).bend (u, 1) (1, 0) ((pull B r).nUU (u, 1)) := by
    have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun u => (pull B r).bend (u, 1) (1, 0) ((pull B r).nUU (u, 1))) 1
    rw [sub_self, sub_zero] at e
    rw [← e, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hp := side_mem 2 ht
    obtain ⟨e1, e2⟩ := arc_deriv (two _ hp)
    simp only [e1, e2, inward]
    change turn B (r (side 2 t)) (fderiv ℝ r (side 2 t) (-1, 0))
      (fderiv ℝ (fun q => fderiv ℝ r q (-1, 0)) (side 2 t) (-1, 0))
      (fderiv ℝ r (side 2 t) (0, -1)) = _
    rw [(dir_neg _).1, (dir_neg _).2, (dir_neg_neg _).1, turn_neg, turn_inward hs, bU _ hp]
    rfl
  have i3 : bending B r 3 =
      -∫ v in (0 : ℝ)..1, (pull B r).bend (0, v) (0, 1) ((pull B r).nVV (0, v)) := by
    have e := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun v => (pull B r).bend (0, v) (0, 1) ((pull B r).nVV (0, v))) 1
    rw [sub_self, sub_zero] at e
    rw [← e, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hp := side_mem 3 ht
    obtain ⟨e1, e2⟩ := arc_deriv (two _ hp)
    simp only [e1, e2, inward]
    change turn B (r (side 3 t)) (fderiv ℝ r (side 3 t) (0, -1))
      (fderiv ℝ (fun q => fderiv ℝ r q (0, -1)) (side 3 t) (0, -1)) (dU r (side 3 t)) = _
    have f := bV _ hp
    rw [turn_inward hs] at f
    rw [(dir_neg _).2, (dir_neg_neg _).2, turn_neg, ← neg_neg (turn _ _ _ _ _), f]
    rfl
  have sy : ∀ p X Y, B (r p) X Y = B (r p) Y X := fun p => hs (r p)
  have q0 : ((0 : ℝ), (0 : ℝ)) ∈ square := by simp [square]
  have q1 : ((1 : ℝ), (0 : ℝ)) ∈ square := by simp [square]
  have q2 : ((1 : ℝ), (1 : ℝ)) ∈ square := by simp [square]
  have q3 : ((0 : ℝ), (1 : ℝ)) ∈ square := by simp [square]
  have c0 : corner B r 0 = (pull B r).angle (0, 0) :=
    wedge_angle (h.positive _ q0).1 (h.positive _ q0).2
  have c1 : corner B r 1 = π - (pull B r).angle (1, 0) := by
    change wedge (B (r (1, 0))) (dV r (1, 0)) (fderiv ℝ r (1, 0) (-1, 0)) = _
    rw [(dir_neg _).1, wedge_neg, wedge_comm (sy _),
      wedge_angle (h.positive _ q1).1 (h.positive _ q1).2]
  have c2 : corner B r 2 = (pull B r).angle (1, 1) := by
    change wedge (B (r (1 - 0, 1))) (fderiv ℝ r (1 - 0, 1) (-1, 0))
      (fderiv ℝ r (1 - 0, 1) (0, -1)) = _
    rw [sub_zero, (dir_neg _).1, (dir_neg _).2, wedge_neg, wedge_comm (sy _), wedge_neg,
      wedge_comm (sy _), wedge_angle (h.positive _ q2).1 (h.positive _ q2).2]
    ring
  have c3 : corner B r 3 = π - (pull B r).angle (0, 1) := by
    change wedge (B (r (0, 1 - 0))) (fderiv ℝ r (0, 1 - 0) (0, -1)) (dU r (0, 1 - 0)) = _
    rw [sub_zero, (dir_neg _).2, wedge_comm (sy _), wedge_neg,
      wedge_angle (h.positive _ q3).1 (h.positive _ q3).2]
  have m := (pull B r).gauss_bonnet_rectangle (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1) (by
    rw [uIcc_of_le zero_le_one]; exact fun p hp => h.regular hp)
  rw [Fin.sum_univ_four, Fin.sum_univ_four, i0, i1, i2, i3, c0, c1, c2, c3, total]
  linarith

end Patch

section Vertex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {b : V →L[ℝ] V →L[ℝ] ℝ}

/-- The sector between the vectors `v` and `w`, with its two rays. -/
def sector (v w : V) : Set V := {z | ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ z = x • v + y • w}

/-- The sector without its rays. -/
def openSector (v w : V) : Set V := {z | ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ z = x • v + y • w}

/-- **The sectors fill the plane `P` once**: they lie in it and cover it, and no two of them have an
inner point in common. So look the patches of a smooth surface around an inner vertex. -/
structure FillPlane {κ : Type*} (S : Finset κ) (v w : κ → V) (P : Submodule ℝ V) : Prop where
  plane : ∀ e ∈ S, Submodule.span ℝ {v e, w e} = P
  cover : (P : Set V) ⊆ ⋃ e ∈ S, sector (v e) (w e)
  apart : (S : Set κ).PairwiseDisjoint fun e => openSector (v e) (w e)

/-- The unit vector of the direction `θ` in the frame `x`, `y`. -/
private noncomputable def ray (x y : V) (θ : ℝ) : V := cos θ • x + sin θ • y

/-- A sector in its own frame. -/
private theorem own_frame (hs : ∀ X Y, b X Y = b Y X) {v w : V} (hv : 0 < b v v)
    (hW : 0 < b v v * b w w - b w v ^ 2) :
    0 < wedge b v w ∧ wedge b v w < π ∧ ∃ x y : V, ∃ ρ σ : ℝ, 0 < ρ ∧ 0 < σ ∧ b x x = 1 ∧
      b x y = 0 ∧ b y y = 1 ∧ v = ρ • x ∧ w = σ • ray x y (wedge b v w) := by
  have hw : 0 < b w w := by
    by_contra h
    nlinarith [sq_nonneg (b w v), mul_nonneg hv.le (neg_nonneg.2 (not_lt.1 h))]
  set ρ := √(b v v) with hρ
  set σ := √(b w w) with hσ
  have ρ0 : 0 < ρ := sqrt_pos.2 hv
  have σ0 : 0 < σ := sqrt_pos.2 hw
  have ρ2 : ρ ^ 2 = b v v := sq_sqrt hv.le
  have σ2 : σ ^ 2 = b w w := sq_sqrt hw.le
  have hc : (b v w / (ρ * σ)) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (by positivity), mul_pow, ρ2, σ2, hs v w]; linarith
  obtain ⟨c1, c2⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hc)
  have hβ : cos (wedge b v w) = b v w / (ρ * σ) := cos_arccos c1.le c2.le
  have β0 : 0 < wedge b v w := arccos_pos.2 c2
  have β1 : wedge b v w < π := arccos_lt_pi.2 c1
  have hsin : 0 < sin (wedge b v w) := sin_pos_of_pos_of_lt_pi β0 β1
  set β := wedge b v w
  refine ⟨β0, β1, ρ⁻¹ • v, (sin β)⁻¹ • (σ⁻¹ • w - cos β • ρ⁻¹ • v), ρ, σ, ρ0, σ0,
    ?_, ?_, ?_, ?_, ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← ρ2]; field_simp
  · have : b v w = cos β * (ρ * σ) := by rw [hβ]; field_simp
    simp only [map_smul, map_sub, smul_apply, smul_eq_mul]
    rw [this, ← ρ2]; field_simp; ring
  · have h1 : b v w = cos β * (ρ * σ) := by rw [hβ]; field_simp
    have h2 : b w v = cos β * (ρ * σ) := by rw [hs w v, h1]
    simp only [map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
    rw [h1, h2, ← ρ2, ← σ2]
    field_simp
    linarith [sin_sq_add_cos_sq β]
  · rw [smul_smul, mul_inv_cancel₀ ρ0.ne', one_smul]
  · rw [ray, smul_smul (sin β), mul_inv_cancel₀ hsin.ne', one_smul, add_sub_cancel, smul_smul,
      mul_inv_cancel₀ σ0.ne', one_smul]

/-- When a direction lies in a sector. -/
private theorem ray_mem {x y : V} (hx : b x x = 1) (hxy : b x y = 0) (hy : b y y = 1)
    (hyx : b y x = 0) {ρ σ β θ : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hβ : 0 < sin β) :
    (ray x y θ ∈ sector (ρ • x) (σ • ray x y β) ↔ 0 ≤ sin θ ∧ 0 ≤ sin (β - θ)) ∧
      (ray x y θ ∈ openSector (ρ • x) (σ • ray x y β) ↔ 0 < sin θ ∧ 0 < sin (β - θ)) := by
  have coords : ∀ p q : ℝ, ray x y θ = p • ρ • x + q • σ • ray x y β →
      sin θ = q * (σ * sin β) ∧ sin (β - θ) = p * (ρ * sin β) := by
    intro p q h
    have h1 := congrArg (b · x) h
    have h2 := congrArg (b · y) h
    simp only [ray, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hx, hxy, hy, hyx]
      at h1 h2
    refine ⟨by linarith, ?_⟩
    rw [sin_sub]
    linear_combination sin β * h1 - cos β * h2
  have back : ray x y θ =
      (sin (β - θ) / (ρ * sin β)) • ρ • x + (sin θ / (σ * sin β)) • σ • ray x y β := by
    rw [ray, ray, smul_smul, smul_smul, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
    have := hβ.ne'
    congr 2
    · rw [sin_sub]; field_simp; ring
    · field_simp
  constructor
  · refine ⟨?_, fun h => ⟨_, _, ?_, ?_, back⟩⟩
    · rintro ⟨p, q, hp, hq, h⟩
      obtain ⟨h1, h2⟩ := coords p q h
      exact ⟨h1 ▸ by positivity, h2 ▸ by positivity⟩
    · exact div_nonneg h.2 (by positivity)
    · exact div_nonneg h.1 (by positivity)
  · refine ⟨?_, fun h => ⟨_, _, ?_, ?_, back⟩⟩
    · rintro ⟨p, q, hp, hq, h⟩
      obtain ⟨h1, h2⟩ := coords p q h
      exact ⟨h1 ▸ by positivity, h2 ▸ by positivity⟩
    · exact div_pos h.2 (by positivity)
    · exact div_pos h.1 (by positivity)

private theorem step_integral {f : ℝ → ℝ} {β T : ℝ} (h0 : 0 < β) (hT : β < T)
    (h1 : ∀ θ ∈ Ioo 0 β, f θ = 1) (h2 : ∀ θ ∈ Ioo β T, f θ = 0) :
    IntervalIntegrable f volume 0 T ∧ ∫ θ in (0 : ℝ)..T, f θ = β := by
  have i1 : IntervalIntegrable f volume 0 β :=
    (intervalIntegrable_const (c := (1 : ℝ))).congr_uIoo fun θ hθ => by
      rw [uIoo_of_le h0.le] at hθ; exact (h1 θ hθ).symm
  have i2 : IntervalIntegrable f volume β T :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun θ hθ => by
      rw [uIoo_of_le hT.le] at hθ; exact (h2 θ hθ).symm
  refine ⟨i1.trans i2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals i1 i2,
    intervalIntegral.integral_congr_Ioo_of_le h0.le (g := fun _ => 1) h1,
    intervalIntegral.integral_congr_Ioo_of_le hT.le (g := fun _ => 0) h2]
  simp

/-- The directions of a sector fill an arc of the length of its angle, with the rays or without. -/
private theorem sector_measure {x y : V} (hx : b x x = 1) (hxy : b x y = 0) (hy : b y y = 1)
    (hyx : b y x = 0) {ρ σ β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (h0 : 0 < β) (h1 : β < π)
    {Z : Set V} (hZ : Z = sector (ρ • x) (σ • ray x y β) ∨ Z = openSector (ρ • x) (σ • ray x y β)) :
    IntervalIntegrable (fun θ => Z.indicator (fun _ => (1 : ℝ)) (ray x y θ)) volume 0 (2 * π) ∧
      ∫ θ in (0 : ℝ)..(2 * π), Z.indicator (fun _ => (1 : ℝ)) (ray x y θ) = β := by
  have hβ : 0 < sin β := sin_pos_of_pos_of_lt_pi h0 h1
  refine step_integral h0 (by linarith) (fun θ hθ => ?_) fun θ hθ => ?_
  · have s1 : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (hθ.2.trans h1)
    have s2 : 0 < sin (β - θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.2]) (by linarith [hθ.1])
    obtain ⟨m1, m2⟩ := ray_mem (θ := θ) hx hxy hy hyx hρ hσ hβ
    refine indicator_of_mem ?_ _
    rcases hZ with rfl | rfl
    · exact m1.2 ⟨s1.le, s2.le⟩
    · exact m2.2 ⟨s1, s2⟩
  · have no : ¬(0 ≤ sin θ ∧ 0 ≤ sin (β - θ)) := by
      rintro ⟨s1, s2⟩
      rcases le_or_gt θ π with h | h
      · exact absurd (sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.1]) (by linarith)) (not_lt.2 s2)
      · have := sin_neg_of_neg_of_neg_pi_lt (x := θ - 2 * π) (by linarith [hθ.2]) (by linarith)
        rw [sin_sub_two_pi] at this
        exact absurd this (not_lt.2 s1)
    obtain ⟨m1, m2⟩ := ray_mem (θ := θ) hx hxy hy hyx hρ hσ hβ
    refine indicator_of_notMem ?_ _
    rcases hZ with rfl | rfl
    · exact fun h => no (m1.1 h)
    · exact fun h => no ⟨(m2.1 h).1.le, (m2.1 h).2.le⟩

/-- A turn or a reflection of the circle changes no integral over the circle. -/
private theorem circle_shift {g : ℝ → ℝ} (per : Function.Periodic g (2 * π))
    (hg : IntervalIntegrable g volume 0 (2 * π)) (φ : ℝ) :
    (IntervalIntegrable (fun θ => g (φ + θ)) volume 0 (2 * π) ∧
      ∫ θ in (0 : ℝ)..(2 * π), g (φ + θ) = ∫ θ in (0 : ℝ)..(2 * π), g θ) ∧
    IntervalIntegrable (fun θ => g (φ - θ)) volume 0 (2 * π) ∧
      ∫ θ in (0 : ℝ)..(2 * π), g (φ - θ) = ∫ θ in (0 : ℝ)..(2 * π), g θ := by
  have int : ∀ s t, IntervalIntegrable g volume s t := fun s t =>
    per.intervalIntegrable₀ two_pi_pos.ne' hg s t
  have p1 := per.intervalIntegral_add_eq φ 0
  have p2 := per.intervalIntegral_add_eq (φ - 2 * π) 0
  rw [zero_add] at p1 p2
  rw [sub_add_cancel] at p2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have := (int φ (φ + 2 * π)).comp_add_left φ
    rwa [sub_self, add_sub_cancel_left] at this
  · rw [← p1, intervalIntegral.integral_comp_add_left g φ, add_zero]
  · have := (int φ (φ - 2 * π)).comp_sub_left φ
    rwa [sub_self, sub_sub_cancel] at this
  · rw [← p2, intervalIntegral.integral_comp_sub_left g φ, sub_zero]

private theorem ray_turn (x y : V) (φ θ : ℝ) :
    ray (cos φ • x + sin φ • y) (-sin φ • x + cos φ • y) θ = ray x y (φ + θ) := by
  simp only [ray, cos_add, sin_add]; module

private theorem ray_flip (x y : V) (φ θ : ℝ) :
    ray (cos φ • x + sin φ • y) (sin φ • x + -cos φ • y) θ = ray x y (φ - θ) := by
  simp only [ray, cos_sub, sin_sub]; module

/-- The coordinates of an orthonormal frame in another one. -/
private theorem frame_angle {p q p' q' : ℝ} (e1 : p ^ 2 + q ^ 2 = 1) (e2 : p * p' + q * q' = 0)
    (e3 : p' ^ 2 + q' ^ 2 = 1) :
    ∃ φ, p = cos φ ∧ q = sin φ ∧ (p' = -sin φ ∧ q' = cos φ ∨ p' = sin φ ∧ q' = -cos φ) := by
  have hz : ‖(⟨p, q⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [e1]
  have h1 : cos (Complex.arg ⟨p, q⟩) = p := by
    have := Complex.norm_mul_cos_arg (⟨p, q⟩ : ℂ)
    rwa [hz, one_mul] at this
  have h2 : sin (Complex.arg ⟨p, q⟩) = q := by
    have := Complex.norm_mul_sin_arg (⟨p, q⟩ : ℂ)
    rwa [hz, one_mul] at this
  refine ⟨Complex.arg ⟨p, q⟩, h1.symm, h2.symm, ?_⟩
  rw [h1, h2]
  have det : (p * q' - q * p') * (p * q' - q * p') = 1 := by
    linear_combination (p' ^ 2 + q' ^ 2) * e1 + e3 - (p * p' + q * q') * e2
  rcases mul_self_eq_one_iff.1 det with h | h
  · exact Or.inl ⟨by linear_combination (-p') * e1 + p * e2 - q * h,
      by linear_combination (-q') * e1 + q * e2 + p * h⟩
  · exact Or.inr ⟨by linear_combination (-p') * e1 + p * e2 - q * h,
      by linear_combination (-q') * e1 + q * e2 + p * h⟩

/-- Two orthonormal frames of one plane differ by a rotation or a reflection, so the integral over
all directions does not depend on the frame. -/
private theorem change_frame {x y x' y' : V} (hx : b x x = 1) (hxy : b x y = 0) (hy : b y y = 1)
    (hyx : b y x = 0) (hx' : b x' x' = 1) (hxy' : b x' y' = 0) (hy' : b y' y' = 1)
    (px : ∃ p q : ℝ, p • x + q • y = x') (py : ∃ p q : ℝ, p • x + q • y = y') {f : V → ℝ}
    (hf : IntervalIntegrable (fun θ => f (ray x y θ)) volume 0 (2 * π)) :
    IntervalIntegrable (fun θ => f (ray x' y' θ)) volume 0 (2 * π) ∧
      ∫ θ in (0 : ℝ)..(2 * π), f (ray x' y' θ) = ∫ θ in (0 : ℝ)..(2 * π), f (ray x y θ) := by
  obtain ⟨p, q, rfl⟩ := px
  obtain ⟨p', q', rfl⟩ := py
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hx, hxy, hy, hyx]
    at hx' hxy' hy'
  obtain ⟨φ, rfl, rfl, h⟩ := frame_angle (p := p) (q := q) (p' := p') (q' := q')
    (by linarith) (by linarith) (by linarith)
  have per : Function.Periodic (fun θ => f (ray x y θ)) (2 * π) := fun θ => by
    simp only [ray, cos_add_two_pi, sin_add_two_pi]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [ray_turn]; exact (circle_shift per hf φ).1
  · simp only [ray_flip]; exact (circle_shift per hf φ).2

private theorem in_frame {v w x y : V} {ρ σ β : ℝ} (hv : v = ρ • x) (hw : w = σ • ray x y β)
    {P : Submodule ℝ V} (hP : Submodule.span ℝ {v, w} = P) {z : V} (hz : z ∈ P) :
    ∃ p q : ℝ, p • x + q • y = z := by
  rw [← hP, Submodule.mem_span_pair] at hz
  obtain ⟨p, q, rfl⟩ := hz
  refine ⟨p * ρ + q * σ * cos β, q * σ * sin β, ?_⟩
  rw [hv, hw, ray]; module

private theorem frame_mem {v w x y : V} {ρ σ β : ℝ} (hρ : 0 < ρ) (hσ : 0 < σ) (hβ : 0 < sin β)
    (hv : v = ρ • x) (hw : w = σ • ray x y β) {P : Submodule ℝ V}
    (hP : Submodule.span ℝ {v, w} = P) : x ∈ P ∧ y ∈ P := by
  have hvP : v ∈ P := by rw [← hP]; exact Submodule.subset_span (by simp)
  have hwP : w ∈ P := by rw [← hP]; exact Submodule.subset_span (by simp)
  have ex : x = ρ⁻¹ • v := by rw [hv, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  have ey : y = (sin β)⁻¹ • (σ⁻¹ • w - cos β • x) := by
    rw [hw, ray, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ hβ.ne', one_smul]
  have hxP : x ∈ P := by rw [ex]; exact P.smul_mem _ hvP
  exact ⟨hxP, by rw [ey]; exact P.smul_mem _ (P.sub_mem (P.smul_mem _ hwP) (P.smul_mem _ hxP))⟩

private theorem sum_fun {κ : Type*} {S : Finset κ} {f : κ → ℝ → ℝ} {s t : ℝ}
    (h : ∀ e ∈ S, IntervalIntegrable (f e) volume s t) :
    IntervalIntegrable (fun θ => ∑ e ∈ S, f e θ) volume s t := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum S h

/-- **The angles around a point make a full turn.** If finitely many sectors fill a plane once,
their angles, measured by a form that is positive definite on the plane, add up to `2π`. -/
theorem angles_around (hs : ∀ X Y, b X Y = b Y X) {κ : Type*} {S : Finset κ} {v w : κ → V}
    {P : Submodule ℝ V}
    (pos : ∀ e ∈ S, 0 < b (v e) (v e) ∧ 0 < b (v e) (v e) * b (w e) (w e) - b (w e) (v e) ^ 2)
    (h : FillPlane S v w P) : ∑ e ∈ S, wedge b (v e) (w e) = 2 * π := by
  classical
  obtain ⟨e₀, he₀⟩ : S.Nonempty := by
    by_contra hS
    have := h.cover P.zero_mem
    simp [Finset.not_nonempty_iff_eq_empty.1 hS] at this
  obtain ⟨β0, β1, x, y, ρ₀, σ₀, ρp, σp, hx, hxy, hy, hv₀, hw₀⟩ :=
    own_frame hs (pos e₀ he₀).1 (pos e₀ he₀).2
  obtain ⟨xP, yP⟩ := frame_mem ρp σp (sin_pos_of_pos_of_lt_pi β0 β1) hv₀ hw₀ (h.plane e₀ he₀)
  have I : ∀ e ∈ S, ∀ Z : Set V, (Z = sector (v e) (w e) ∨ Z = openSector (v e) (w e)) →
      IntervalIntegrable (fun θ => Z.indicator (fun _ => (1 : ℝ)) (ray x y θ)) volume 0 (2 * π) ∧
        ∫ θ in (0 : ℝ)..(2 * π), Z.indicator (fun _ => (1 : ℝ)) (ray x y θ) =
          wedge b (v e) (w e) := by
    intro e he Z hZ
    obtain ⟨β0, β1, x', y', ρ, σ, hρ, hσ, hx', hxy', hy', hv, hw⟩ :=
      own_frame hs (pos e he).1 (pos e he).2
    have hZ' : Z = sector (ρ • x') (σ • ray x' y' (wedge b (v e) (w e))) ∨
        Z = openSector (ρ • x') (σ • ray x' y' (wedge b (v e) (w e))) := by rwa [← hv, ← hw]
    obtain ⟨i1, i2⟩ := sector_measure hx' hxy' hy' (by rw [hs, hxy']) hρ hσ β0 β1 hZ'
    obtain ⟨j1, j2⟩ := change_frame hx' hxy' hy' (by rw [hs, hxy']) hx hxy hy
      (in_frame hv hw (h.plane e he) xP) (in_frame hv hw (h.plane e he) yP)
      (f := Z.indicator fun _ => (1 : ℝ)) i1
    exact ⟨j1, j2.trans i2⟩
  have one : ∫ _θ in (0 : ℝ)..(2 * π), (1 : ℝ) = 2 * π := by simp
  apply le_antisymm
  · rw [← one, Finset.sum_congr rfl fun e he => ((I e he _ (Or.inr rfl)).2).symm,
      ← intervalIntegral.integral_finsetSum fun e he => (I e he _ (Or.inr rfl)).1]
    refine intervalIntegral.integral_mono_on two_pi_pos.le
      (sum_fun fun e he => (I e he _ (Or.inr rfl)).1)
      intervalIntegrable_const fun θ _ => ?_
    by_cases hθ : ∃ e ∈ S, ray x y θ ∈ openSector (v e) (w e)
    · obtain ⟨e, he, m⟩ := hθ
      rw [Finset.sum_eq_single_of_mem e he fun e' he' hne => indicator_of_notMem
        (fun m' => disjoint_left.1 (h.apart he he' hne.symm) m m') _, indicator_of_mem m]
    · rw [Finset.sum_eq_zero fun e he => indicator_of_notMem (fun m => hθ ⟨e, he, m⟩) _]
      exact zero_le_one
  · rw [← one, Finset.sum_congr rfl fun e he => ((I e he _ (Or.inl rfl)).2).symm,
      ← intervalIntegral.integral_finsetSum fun e he => (I e he _ (Or.inl rfl)).1]
    refine intervalIntegral.integral_mono_on two_pi_pos.le intervalIntegrable_const
      (sum_fun fun e he => (I e he _ (Or.inl rfl)).1) fun θ _ => ?_
    have m : ray x y θ ∈ ⋃ e ∈ S, sector (v e) (w e) :=
      h.cover (P.add_mem (P.smul_mem (cos θ) xP) (P.smul_mem (sin θ) yP))
    simp only [mem_iUnion] at m
    obtain ⟨e, he, m⟩ := m
    calc (1 : ℝ) = (sector (v e) (w e)).indicator (fun _ => (1 : ℝ)) (ray x y θ) :=
          (indicator_of_mem m fun _ => (1 : ℝ)).symm
      _ ≤ _ := Finset.single_le_sum (f := fun e => (sector (v e) (w e)).indicator
          (fun _ => (1 : ℝ)) (ray x y θ))
          (fun e _ => indicator_nonneg (fun _ _ => zero_le_one) _) he

end Vertex

section Surface

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {B : V → V →L[ℝ] V →L[ℝ] ℝ}
  {ι ν : Type*} [Fintype ι] [DecidableEq ν]

/-- The place on the mate of a side: two glued sides are run in the same direction or, as on every
oriented surface, in opposite ones. -/
def run (same : Bool) (t : ℝ) : ℝ := if same then t else 1 - t

/-- **A surface glued from finitely many patches** `r i` in a space with the metric `B`. The sides
of the patches are the pairs `(i, k)`; the same pair names the corner where the side begins, and
`vertex` says at which vertex of the surface it lies.

* The inner sides are glued in pairs (`mate`): the two sides are the same curve (`fit`), and there
  the patches have the same tangent plane and lie on different sides of the curve (`across`).
* Around every vertex that is not on the rim the patches fill the tangent plane once (`full`).

Nothing is assumed about an orientation. -/
structure Surface (B : V → V →L[ℝ] V →L[ℝ] ℝ) (r : ι → ℝ × ℝ → V) (vertex : ι × Fin 4 → ν) where
  symm : ∀ x X Y, B x X Y = B x Y X
  patch : ∀ i, IsPatch B (r i)
  inner : Finset (ι × Fin 4)
  mate : ι × Fin 4 → ι × Fin 4
  same : ι × Fin 4 → Bool
  mate_inner : ∀ e ∈ inner, mate e ∈ inner
  mate_mate : ∀ e ∈ inner, mate (mate e) = e
  mate_ne : ∀ e ∈ inner, mate e ≠ e
  fit : ∀ e ∈ inner, ∀ t ∈ Ioo (0 : ℝ) 1,
    arc (r (mate e).1) (mate e).2 t = arc (r e.1) e.2 (run (same e) t)
  across : ∀ e ∈ inner, ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x y : ℝ, 0 < y ∧
    inward (r (mate e).1) (mate e).2 t =
      x • deriv (arc (r e.1) e.2) (run (same e) t) - y • inward (r e.1) e.2 (run (same e) t)
  rim : Finset ν
  full : ∀ x ∉ rim, ∃ (p : V) (P : Submodule ℝ V), (∀ e, vertex e = x → arc (r e.1) e.2 0 = p) ∧
    FillPlane {e | vertex e = x} (fun e => fderiv ℝ (r e.1) (side e.2 0) (dir e.2))
      (fun e => inward (r e.1) e.2 0) P

/-- The angle of the surface at the vertex `x`: the sum of the angles of the patches there. -/
noncomputable def angleAt (B : V → V →L[ℝ] V →L[ℝ] ℝ) (r : ι → ℝ × ℝ → V) (vertex : ι × Fin 4 → ν)
    (x : ν) : ℝ :=
  ∑ e with vertex e = x, corner B (r e.1) e.2

variable {r : ι → ℝ × ℝ → V} {vertex : ι × Fin 4 → ν}

/-- **The Euler characteristic** `V - E + F` of the cut; two glued sides are one edge. -/
def Surface.chi [DecidableEq ι] [Fintype ν] (S : Surface B r vertex) : ℤ :=
  Fintype.card ν - (S.inner.card / 2 + S.innerᶜ.card : ℕ) + Fintype.card ι

theorem side_positive (hs : ∀ x X Y, B x X Y = B x Y X) {r : ℝ × ℝ → V} (h : IsPatch B r)
    (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < B (arc r k t) (fderiv ℝ r (side k t) (dir k)) (fderiv ℝ r (side k t) (dir k)) ∧
      0 < B (arc r k t) (fderiv ℝ r (side k t) (dir k)) (fderiv ℝ r (side k t) (dir k)) *
        B (arc r k t) (inward r k t) (inward r k t) -
          B (arc r k t) (inward r k t) (fderiv ℝ r (side k t) (dir k)) ^ 2 := by
  have hp := side_mem k ht
  obtain ⟨hE, hW⟩ := h.positive _ hp
  have hG : 0 < (pull B r).G (side k t) := by
    unfold SurfaceMetric.W at hW
    nlinarith [sq_nonneg ((pull B r).F (side k t))]
  have hF := hs (r (side k t)) (dV r (side k t)) (dU r (side k t))
  unfold SurfaceMetric.W at hW
  simp only [pull] at hE hW hG
  rw [← hF] at hW
  unfold arc inward
  fin_cases k
  · exact ⟨hE, hW⟩
  · change 0 < B _ (dV r _) (dV r _) ∧ 0 < B _ (dV r _) (dV r _) *
      B _ (fderiv ℝ r _ (-1, 0)) (fderiv ℝ r _ (-1, 0)) - B _ (fderiv ℝ r _ (-1, 0)) (dV r _) ^ 2
    rw [(dir_neg _).1]
    simp only [map_neg, neg_apply, neg_neg, neg_sq]
    refine ⟨hG, ?_⟩
    rw [← hF, mul_comm]; exact hW
  · change 0 < B _ (fderiv ℝ r _ (-1, 0)) (fderiv ℝ r _ (-1, 0)) ∧
      0 < B _ (fderiv ℝ r _ (-1, 0)) (fderiv ℝ r _ (-1, 0)) *
        B _ (fderiv ℝ r _ (0, -1)) (fderiv ℝ r _ (0, -1)) -
          B _ (fderiv ℝ r _ (0, -1)) (fderiv ℝ r _ (-1, 0)) ^ 2
    rw [(dir_neg _).1, (dir_neg _).2]
    simp only [map_neg, neg_apply, neg_neg]
    exact ⟨hE, hW⟩
  · change 0 < B _ (fderiv ℝ r _ (0, -1)) (fderiv ℝ r _ (0, -1)) ∧
      0 < B _ (fderiv ℝ r _ (0, -1)) (fderiv ℝ r _ (0, -1)) * B _ (dU r _) (dU r _) -
        B _ (dU r _) (fderiv ℝ r _ (0, -1)) ^ 2
    rw [(dir_neg _).2]
    simp only [map_neg, neg_apply, neg_neg, neg_sq]
    refine ⟨hG, ?_⟩
    rw [← hF, mul_comm]; exact hW

/-- **An inner edge bends as much to one side as to the other.** -/
theorem Surface.bending_mate (S : Surface B r vertex) {e : ι × Fin 4} (he : e ∈ S.inner) :
    bending B (r (S.mate e).1) (S.mate e).2 = -bending B (r e.1) e.2 := by
  have open01 : ∀ t ∈ Ioo (0 : ℝ) 1, Ioo (0 : ℝ) 1 ∈ 𝓝 t := fun t ht => isOpen_Ioo.mem_nhds ht
  have hf := S.fit e he
  have ha := S.across e he
  set c := arc (r e.1) e.2 with hc
  set c' := arc (r (S.mate e).1) (S.mate e).2 with hc'
  unfold bending
  rw [← hc, ← hc']
  cases hk : S.same e
  · simp only [hk, run, Bool.false_eq_true, ↓reduceIte] at hf ha
    have e2 := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun t => turn B (c t) (deriv c t) (deriv (deriv c) t) (inward (r e.1) e.2 t)) 1
    rw [sub_self, sub_zero] at e2
    rw [← e2, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_
    have n1 : c' =ᶠ[𝓝 t] fun s => c (1 - s) := eventually_of_mem (open01 t ht) hf
    have n2 : deriv c' =ᶠ[𝓝 t] fun s => -deriv c (1 - s) :=
      n1.deriv.trans (Eventually.of_forall fun s => deriv_comp_const_sub c 1 s)
    have d2 : deriv (deriv c') t = deriv (deriv c) (1 - t) := by
      rw [n2.deriv_eq, deriv.fun_neg, deriv_comp_const_sub, neg_neg]
    obtain ⟨x, y, hy, h⟩ := ha t ht
    rw [n1.eq_of_nhds, n2.eq_of_nhds, d2, h, turn_neg, turn_across S.symm hy]
  · simp only [hk, run, ↓reduceIte] at hf ha
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht => ?_
    have n1 : c' =ᶠ[𝓝 t] c := eventually_of_mem (open01 t ht) hf
    obtain ⟨x, y, hy, h⟩ := ha t ht
    rw [n1.eq_of_nhds, n1.deriv_eq, n1.deriv.deriv_eq, h, turn_across S.symm hy]

/-- The geodesic curvatures of the inner sides cancel. -/
theorem Surface.inner_sides (S : Surface B r vertex) :
    ∑ e ∈ S.inner, bending B (r e.1) e.2 = 0 := by
  have h : ∑ e ∈ S.inner, bending B (r (S.mate e).1) (S.mate e).2 =
      ∑ e ∈ S.inner, bending B (r e.1) e.2 :=
    Finset.sum_nbij' S.mate S.mate S.mate_inner S.mate_inner S.mate_mate S.mate_mate fun _ _ => rfl
  rw [Finset.sum_congr rfl fun e he => S.bending_mate he, Finset.sum_neg_distrib] at h
  linarith

/-- Two sides make one edge, so the number of inner sides is even. -/
theorem Surface.inner_even (S : Surface B r vertex) : 2 ∣ S.inner.card := by
  have h : ∑ _e ∈ S.inner, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun e _ => S.mate e) (fun _ _ => by decide)
      (fun e he _ => S.mate_ne e he) S.mate_inner S.mate_mate
  rw [Finset.sum_const, nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

/-- At an inner vertex the angles make a full turn. -/
theorem Surface.angle_inner (S : Surface B r vertex) {x : ν} (hx : x ∉ S.rim) :
    angleAt B r vertex x = 2 * π := by
  obtain ⟨p, P, hp, hP⟩ := S.full x hx
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [← angles_around (b := B p) (S.symm p) (fun e he => ?_) hP, angleAt]
  · refine Finset.sum_congr rfl fun e he => ?_
    rw [corner, hp e (by simpa using he)]
  · rw [← hp e (by simpa using he)]
    exact side_positive S.symm (S.patch e.1) e.2 h0

variable [DecidableEq ι] [Fintype ν]

/-- **The count.** For every surface glued from patches the curvature inside, the geodesic curvature
of the free sides and what is missing from `2π` at the vertices of the rim add up to
`2π (V - E + F)` and `π` for every free side. -/
theorem Surface.count (S : Surface B r vertex) :
    ∑ i, total B (r i) + ∑ e ∈ S.innerᶜ, bending B (r e.1) e.2 +
      ∑ x ∈ S.rim, (2 * π - angleAt B r vertex x) = 2 * π * S.chi + S.innerᶜ.card * π := by
  have h1 : ∑ i, (total B (r i) + ∑ k, bending B (r i) k + ∑ k, (π - corner B (r i) k)) =
      Fintype.card ι * (2 * π) := by
    rw [Finset.sum_congr rfl fun i _ => patch_gauss_bonnet S.symm (S.patch i)]
    simp
  have h2 : ∑ i, ∑ k, bending B (r i) k = ∑ e ∈ S.innerᶜ, bending B (r e.1) e.2 := by
    rw [← Fintype.sum_prod_type (f := fun e : ι × Fin 4 => bending B (r e.1) e.2),
      ← Finset.sum_add_sum_compl S.inner, S.inner_sides, zero_add]
  have h3 : ∑ i, ∑ k, (π - corner B (r i) k) =
      Fintype.card ι * 4 * π - ∑ x, angleAt B r vertex x := by
    rw [← Fintype.sum_prod_type (f := fun e : ι × Fin 4 => π - corner B (r e.1) e.2),
      Finset.sum_sub_distrib]
    unfold angleAt
    rw [Finset.sum_fiberwise]
    simp
  have h4 : ∑ x, angleAt B r vertex x =
      ∑ x ∈ S.rim, angleAt B r vertex x + (Fintype.card ν - S.rim.card : ℝ) * (2 * π) := by
    rw [← Finset.sum_add_sum_compl S.rim,
      Finset.sum_congr rfl fun x hx => S.angle_inner (Finset.mem_compl.1 hx), Finset.sum_const,
      nsmul_eq_mul, Finset.card_compl, Nat.cast_sub (Finset.card_le_univ _)]
  obtain ⟨m, hm⟩ := S.inner_even
  have h5 : S.inner.card + S.innerᶜ.card = Fintype.card ι * 4 := by
    rw [Finset.card_add_card_compl]; simp
  have h6 : (2 * m + S.innerᶜ.card : ℝ) = Fintype.card ι * 4 := by exact_mod_cast hm ▸ h5
  have h7 : (S.chi : ℝ) = Fintype.card ν - (m + S.innerᶜ.card) + Fintype.card ι := by
    rw [Surface.chi, hm, Nat.mul_div_cancel_left _ two_pos]; push_cast; ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2, h3, h4] at h1
  rw [h7, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  linear_combination h1 + π * h6

/-- **The theorem of Gauss and Bonnet** for a surface glued from patches, with a rim or without. The
curvature inside, the geodesic curvature of the rim and the exterior angles at the vertices of the
rim add up to `2π (V - E + F)`. The rim consists of closed polygons, so it has as many vertices as
sides (`loops`). For a disc `V - E + F = 1`. -/
theorem gauss_bonnet (S : Surface B r vertex) (loops : S.rim.card = S.innerᶜ.card) :
    ∑ i, total B (r i) + ∑ e ∈ S.innerᶜ, bending B (r e.1) e.2 +
      ∑ x ∈ S.rim, (π - angleAt B r vertex x) = 2 * π * S.chi := by
  have h := S.count
  rw [← loops] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h ⊢
  linarith

/-- **The total curvature of a closed surface is `2π χ`.** All sides are glued and no vertex is on a
rim; the surface may be orientable or not. -/
theorem closed_gauss_bonnet (S : Surface B r vertex) (sides : S.inner = Finset.univ)
    (points : S.rim = ∅) : ∑ i, total B (r i) = 2 * π * S.chi := by
  simpa [sides, points] using S.count

/-- **Cone points.** If all sides are glued, but at the vertices of `S.rim` the angles need not fill
`2π`, the missing angles count as curvature. -/
theorem cone_points (S : Surface B r vertex) (sides : S.inner = Finset.univ) :
    ∑ i, total B (r i) + ∑ x ∈ S.rim, (2 * π - angleAt B r vertex x) = 2 * π * S.chi := by
  simpa [sides] using S.count

omit [DecidableEq ι] in
/-- **Faces, creases and vertices.** Finitely many patches, each with a metric of its own, whose
sides are glued in pairs, so that `2E = 4F`. Nothing is assumed about how two patches meet along a
side or around a vertex. The curvature inside the patches, the geodesic curvatures of all the
sides, seen from their patches, and the angles that are missing from `2π` at the vertices add up
to `2π (V - E + F)`. Where the surface is smooth along a side, its two geodesic curvatures cancel;
a tin can has all its curvature along the two rims, and a polyhedron at the vertices. -/
theorem creases {B : ι → V → V →L[ℝ] V →L[ℝ] ℝ} (hs : ∀ i x X Y, B i x X Y = B i x Y X)
    (h : ∀ i, IsPatch (B i) (r i)) (vertex : ι × Fin 4 → ν) {E : ℕ}
    (pairs : 2 * E = 4 * Fintype.card ι) :
    ∑ i, total (B i) (r i) + ∑ i, ∑ k, bending (B i) (r i) k +
        ∑ x, (2 * π - ∑ e with vertex e = x, corner (B e.1) (r e.1) e.2) =
      2 * π * (Fintype.card ν - E + Fintype.card ι) := by
  have h1 : ∑ i, (total (B i) (r i) + ∑ k, bending (B i) (r i) k +
      ∑ k, (π - corner (B i) (r i) k)) = Fintype.card ι * (2 * π) := by
    rw [Finset.sum_congr rfl fun i _ => patch_gauss_bonnet (hs i) (h i)]
    simp
  have h2 : ∑ i, ∑ k, (π - corner (B i) (r i) k) = Fintype.card ι * 4 * π -
      ∑ x, ∑ e with vertex e = x, corner (B e.1) (r e.1) e.2 := by
    rw [← Fintype.sum_prod_type (f := fun e : ι × Fin 4 => π - corner (B e.1) (r e.1) e.2),
      Finset.sum_sub_distrib, Finset.sum_fiberwise]
    simp
  have h3 : (2 * E : ℝ) = 4 * Fintype.card ι := by exact_mod_cast pairs
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2] at h1
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  linear_combination h1 + π * h3

/-- **The discrete theorem**, for every mesh of triangles in a Euclidean space of any dimension:
`p i` are the three corners of the triangle `i`, and `vertex` says which corners are the same
vertex. If the sides are glued in pairs, `2E = 3F`, the angle defects add up to
`2π (V - E + F)`. -/
theorem mesh {W P κ : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MetricSpace P]
    [NormedAddTorsor W P] [Fintype κ] {p : κ → Fin 3 → P} (hp : ∀ i, p i 1 ≠ p i 0)
    (vertex : κ × Fin 3 → ν) {E : ℕ} (pairs : 2 * E = 3 * Fintype.card κ) :
    ∑ x, (2 * π - ∑ e with vertex e = x,
        EuclideanGeometry.angle (p e.1 (e.2 + 2)) (p e.1 e.2) (p e.1 (e.2 + 1))) =
      2 * π * (Fintype.card ν - E + Fintype.card κ) := by
  have h1 : ∀ i, ∑ k, EuclideanGeometry.angle (p i (k + 2)) (p i k) (p i (k + 1)) = π := fun i => by
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p i 2) (hp i)
    rw [Fin.sum_univ_three]
    change EuclideanGeometry.angle (p i 2) (p i 0) (p i 1) +
      EuclideanGeometry.angle (p i 0) (p i 1) (p i 2) +
        EuclideanGeometry.angle (p i 1) (p i 2) (p i 0) = π
    linarith
  have h2 : (2 * E : ℝ) = 3 * Fintype.card κ := by exact_mod_cast pairs
  rw [Finset.sum_sub_distrib, Finset.sum_fiberwise, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun i _ => h1 i]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linear_combination π * h2

/-- **A polygon with geodesic sides**: the angles exceed `(n - 2) π`, the sum in Euclid's plane, by
the curvature inside. A disc has `V - E + F = 1`. -/
theorem geodesic_polygon (S : Surface B r vertex) (loops : S.rim.card = S.innerᶜ.card)
    (disc : S.chi = 1) (geodesic : ∀ e ∉ S.inner, bending B (r e.1) e.2 = 0) :
    ∑ x ∈ S.rim, angleAt B r vertex x = (S.rim.card - 2) * π + ∑ i, total B (r i) := by
  have h := gauss_bonnet S loops
  rw [Finset.sum_eq_zero fun e he => geodesic e (Finset.mem_compl.1 he), disc,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h
  push_cast at h
  linarith

/-- The area `∬ dA` of a patch. -/
noncomputable def area (B : V → V →L[ℝ] V →L[ℝ] ℝ) (r : ℝ × ℝ → V) : ℝ :=
  ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, √((pull B r).W (u, v))

omit [Fintype ι] [DecidableEq ν] [DecidableEq ι] [Fintype ν] in
/-- Where the curvature is a constant `κ`, the total curvature is `κ` times the area. -/
theorem total_const {κ : ℝ} {r : ℝ × ℝ → V} (h : ∀ p ∈ square, (pull B r).K p = κ) :
    total B r = κ * area B r := by
  unfold total area
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [uIcc_of_le zero_le_one] at hu hv
  rw [h (u, v) ⟨hu, hv⟩]

/-- **Area is excess or defect.** On a surface of the constant curvature `κ` the angles of a polygon
with `n` geodesic sides add up to `(n - 2) π + κ · area`. -/
theorem polygon_area (S : Surface B r vertex) (loops : S.rim.card = S.innerᶜ.card)
    (disc : S.chi = 1) (geodesic : ∀ e ∉ S.inner, bending B (r e.1) e.2 = 0) {κ : ℝ}
    (hκ : ∀ i, ∀ p ∈ square, (pull B (r i)).K p = κ) :
    ∑ x ∈ S.rim, angleAt B r vertex x = (S.rim.card - 2) * π + κ * ∑ i, area B (r i) := by
  rw [geodesic_polygon S loops disc geodesic, Finset.sum_congr rfl fun i _ => total_const (hκ i),
    Finset.mul_sum]

/-! ### Every torus -/

omit [Fintype ι] [DecidableEq ν] [DecidableEq ι] [Fintype ν] in
/-- The four quadrants fill the plane of two independent vectors. -/
private theorem quadrants {a c : V}
    (ind : ∀ x y x' y' : ℝ, x • a + y • c = x' • a + y' • c → x = x' ∧ y = y')
    {v w : Unit × Fin 4 → V} (h0 : v ((), 0) = a ∧ w ((), 0) = c)
    (h1 : v ((), 1) = c ∧ w ((), 1) = -a) (h2 : v ((), 2) = -a ∧ w ((), 2) = -c)
    (h3 : v ((), 3) = -c ∧ w ((), 3) = a) (S : Finset (Unit × Fin 4)) (hS : S = Finset.univ) :
    FillPlane S v w (Submodule.span ℝ {a, c}) := by
  subst hS
  have coords : ∀ k : Fin 4, ∀ z ∈ openSector (v ((), k)) (w ((), k)), ∃ x y : ℝ,
      z = x • a + y • c ∧ (k = 0 → 0 < x ∧ 0 < y) ∧ (k = 1 → x < 0 ∧ 0 < y) ∧
        (k = 2 → x < 0 ∧ y < 0) ∧ (k = 3 → 0 < x ∧ y < 0) := by
    rintro k z ⟨x, y, hx, hy, rfl⟩
    fin_cases k
    · exact ⟨x, y, by simp [h0], by simp [hx, hy], by simp, by simp, by simp⟩
    · exact ⟨-y, x, by simp [h1]; abel, by simp, by simp [hx, hy], by simp, by simp⟩
    · exact ⟨-x, -y, by simp [h2], by simp, by simp, by simp [hx, hy], by simp⟩
    · exact ⟨y, -x, by simp [h3]; abel, by simp, by simp, by simp, by simp [hx, hy]⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨⟩, k⟩ -
    have neg : ∀ p q : V, Submodule.span ℝ {p, -q} = Submodule.span ℝ {p, q} := fun p q => by
      rw [Submodule.span_insert, Submodule.span_insert, ← neg_one_smul ℝ q,
        Submodule.span_singleton_smul_eq (by simp)]
    fin_cases k
    · simp only [Fin.zero_eta, h0]
    · simp only [Fin.mk_one, h1, neg]; rw [pair_comm]
    · simp only [Fin.reduceFinMk, h2, neg]; rw [pair_comm, neg, pair_comm]
    · simp only [Fin.reduceFinMk, h3]; rw [pair_comm, neg]
  · intro z hz
    obtain ⟨x, y, rfl⟩ := Submodule.mem_span_pair.1 hz
    simp only [mem_iUnion]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · exact ⟨((), 0), Finset.mem_univ _, x, y, hx, hy, by simp [h0]⟩
    · exact ⟨((), 3), Finset.mem_univ _, -y, x, by linarith, hx, by simp [h3]; abel⟩
    · exact ⟨((), 1), Finset.mem_univ _, y, -x, hy, by linarith, by simp [h1]; abel⟩
    · exact ⟨((), 2), Finset.mem_univ _, -x, -y, by linarith, by linarith, by simp [h2]⟩
  · rintro ⟨⟨⟩, k⟩ - ⟨⟨⟩, l⟩ - hkl
    refine disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨x, y, e, p0, p1, p2, p3⟩ := coords k z hz
    obtain ⟨x', y', e', q0, q1, q2, q3⟩ := coords l z hz'
    obtain ⟨rfl, rfl⟩ := ind x y x' y' (e.symm.trans e')
    fin_cases k <;> fin_cases l <;> simp at hkl p0 p1 p2 p3 q0 q1 q2 q3 <;> linarith

omit [Fintype ι] [DecidableEq ν] [DecidableEq ι] [Fintype ν] in
/-- **The total curvature of every torus is zero**, however it is bent and in every metric: a map of
the plane that has the period `1` in both variables is a surface glued from one square, with one
vertex and two edges, `1 - 2 + 1 = 0`. -/
theorem torus (hs : ∀ x X Y, B x X Y = B x Y X) {r : ℝ × ℝ → V} (h : IsPatch B r)
    (hu : ∀ u v, r (u + 1, v) = r (u, v)) (hv : ∀ u v, r (u, v + 1) = r (u, v)) :
    total B r = 0 := by
  have du : ∀ u v, fderiv ℝ r (u + 1, v) = fderiv ℝ r (u, v) := fun u v => by
    have e : (fun p : ℝ × ℝ => r (p + (1, 0))) = r := by
      ext ⟨x, y⟩; simpa using hu x y
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := r) (x := (u, v)) (1, 0)
    rw [e] at this
    simpa using this.symm
  have dv : ∀ u v, fderiv ℝ r (u, v + 1) = fderiv ℝ r (u, v) := fun u v => by
    have e : (fun p : ℝ × ℝ => r (p + (0, 1))) = r := by
      ext ⟨x, y⟩; simpa using hv x y
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := r) (x := (u, v)) (0, 1)
    rw [e] at this
    simpa using this.symm
  have r1 : ∀ v, r (1, v) = r (0, v) := fun v => by simpa using hu 0 v
  have r2 : ∀ u, r (u, 1) = r (u, 0) := fun u => by simpa using hv u 0
  have d1 : ∀ v, fderiv ℝ r (1, v) = fderiv ℝ r (0, v) := fun v => by simpa using du 0 v
  have d2 : ∀ u, fderiv ℝ r (u, 1) = fderiv ℝ r (u, 0) := fun u => by simpa using dv u 0
  have n1 : ∀ q, fderiv ℝ r q (-1, 0) = -fderiv ℝ r q (1, 0) := fun q => (dir_neg q).1
  have n2 : ∀ q, fderiv ℝ r q (0, -1) = -fderiv ℝ r q (0, 1) := fun q => (dir_neg q).2
  have q0 : ((0 : ℝ), (0 : ℝ)) ∈ square := by simp [square]
  obtain ⟨pE, pW⟩ := h.positive _ q0
  have ind : ∀ x y x' y' : ℝ, x • fderiv ℝ r (0, 0) (1, 0) + y • fderiv ℝ r (0, 0) (0, 1) =
      x' • fderiv ℝ r (0, 0) (1, 0) + y' • fderiv ℝ r (0, 0) (0, 1) → x = x' ∧ y = y' := by
    intro x y x' y' e
    have e1 := congrArg (B (r (0, 0)) (fderiv ℝ r (0, 0) (1, 0))) e
    have e2 := congrArg (B (r (0, 0)) (fderiv ℝ r (0, 0) (0, 1))) e
    simp only [map_add, map_smul, smul_eq_mul] at e1 e2
    rw [hs _ (fderiv ℝ r (0, 0) (0, 1)) (fderiv ℝ r (0, 0) (1, 0))] at e2
    unfold SurfaceMetric.W at pW
    simp only [pull, dU, dV] at pE pW
    constructor
    · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right pW.ne')
      linear_combination (B (r (0, 0)) (fderiv ℝ r (0, 0) (0, 1)) (fderiv ℝ r (0, 0) (0, 1))) * e1 -
        (B (r (0, 0)) (fderiv ℝ r (0, 0) (1, 0)) (fderiv ℝ r (0, 0) (0, 1))) * e2
    · refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right pW.ne')
      linear_combination (B (r (0, 0)) (fderiv ℝ r (0, 0) (1, 0)) (fderiv ℝ r (0, 0) (1, 0))) * e2 -
        (B (r (0, 0)) (fderiv ℝ r (0, 0) (1, 0)) (fderiv ℝ r (0, 0) (0, 1))) * e1
  let S : Surface B (fun _ : Unit => r) (fun _ => ()) :=
    { symm := hs
      patch := fun _ => h
      inner := Finset.univ
      mate := fun e => (e.1, e.2 + 2)
      same := fun _ => false
      mate_inner := fun _ _ => Finset.mem_univ _
      mate_mate := by rintro ⟨i, k⟩ -; fin_cases k <;> rfl
      mate_ne := by rintro ⟨i, k⟩ -; fin_cases k <;> simp
      fit := by
        rintro ⟨i, k⟩ - t -
        fin_cases k
        · exact r2 (1 - t)
        · exact (r1 (1 - t)).symm
        · change r (t, 0) = r (1 - (1 - t), 1)
          rw [sub_sub_cancel, r2]
        · change r (1, t) = r (0, 1 - (1 - t))
          rw [sub_sub_cancel, r1]
      across := by
        rintro ⟨i, k⟩ - t -
        refine ⟨0, 1, one_pos, ?_⟩
        rw [zero_smul, zero_sub, one_smul]
        fin_cases k
        · change fderiv ℝ r (1 - t, 1) (0, -1) = -fderiv ℝ r (1 - t, 0) (0, 1)
          rw [d2, n2]
        · change fderiv ℝ r (0, 1 - t) (1, 0) = -fderiv ℝ r (1, 1 - t) (-1, 0)
          rw [d1, n1, neg_neg]
        · change fderiv ℝ r (t, 0) (0, 1) = -fderiv ℝ r (1 - (1 - t), 1) (0, -1)
          rw [sub_sub_cancel, d2, n2, neg_neg]
        · change fderiv ℝ r (1, t) (-1, 0) = -fderiv ℝ r (0, 1 - (1 - t)) (1, 0)
          rw [sub_sub_cancel, d1, n1]
      rim := ∅
      full := by
        rintro ⟨⟩ -
        refine ⟨r (0, 0), _, ?_, quadrants ind ⟨rfl, rfl⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ _ (by simp)⟩
        · rintro ⟨i, k⟩ -
          fin_cases k
          · rfl
          · exact r1 0
          · change r (1 - 0, 1) = _
            rw [sub_zero, r1, r2]
          · change r (0, 1 - 0) = _
            rw [sub_zero, r2]
        · change fderiv ℝ r (1, 0) (0, 1) = _
          rw [d1]
        · change fderiv ℝ r (1, 0) (-1, 0) = _
          rw [d1, n1]
        · change fderiv ℝ r (1 - 0, 1) (-1, 0) = _
          rw [sub_zero, d1, d2, n1]
        · change fderiv ℝ r (1 - 0, 1) (0, -1) = _
          rw [sub_zero, d1, d2, n2]
        · change fderiv ℝ r (0, 1 - 0) (0, -1) = _
          rw [sub_zero, d2, n2]
        · change fderiv ℝ r (0, 1 - 0) (1, 0) = _
          rw [sub_zero, d2] }
  have g := closed_gauss_bonnet S rfl rfl
  have x : S.chi = 0 := by
    simp [Surface.chi, S]
  rw [x] at g
  simpa using g

end Surface

end Glued
