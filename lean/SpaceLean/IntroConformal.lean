/-
Conformal maps, Riemann and Dirichlet
(lesson `conformal_maps_riemann_dirichlet`).

* The mirror in a circle (`mirror`, `mirror_circle`, `mirror_turns_over`) and
  pairs of mirrors (`pairs_of_mirrors`); Möbius maps (`moebius`,
  `moebius_steps`, `moebius_comp`, `moebius_deriv`), which take circles and
  lines to circles and lines (`circle_or_line`, `moebius_circles`), keep the
  cross-ratio (`cross_ratio_kept`) and are fixed by three points
  (`three_points`, `three_points_unique`).
* Conformal bijections: an injective holomorphic function has a derivative
  that is never zero (`injective_conformal`), and its inverse is holomorphic
  (`inverse_holomorphic`); neither is in Mathlib. Cayley's map
  (`cayley_map`), the motions of the disc (`turn_map`, `turn_distance`,
  `schwarz_pick`, `disc_motions`) and of the half-plane (`half_plane_maps`,
  `half_plane_motions`).
* Joukowski's map: ellipses, the outside of a segment, the sharp edge
  (`joukowski_ellipse`, `joukowski_outside`, `sharp_edge`), the flow around
  a wing (`flow_line`, `edge_rule`) and `ribbon_field`.
* The number of zeros: the argument principle for a disc (`zeros_integral`)
  and Rouché's theorem (`rouche`), which are not in Mathlib either, with
  `quintic_zeros`.
* Riemann's theorem: the plane is excluded (`plane_excluded`), the map is
  unique (`riemann_unique`), a strip (`strip_to_disc`). The existence is
  cited in the lesson.
* Dirichlet's problem on the disc: Poisson's kernel (`kernel_polar`,
  `kernel_speed`, `kernel_chord`, `kernel_horocycle`), his formula
  (`poisson_formula`), the solution for every continuous function on the rim
  (`poisson_harmonic`, `poisson_limit`, `dirichlet`), the two half-circles
  (`half_circles`, `half_circles_levels`) and `harnack`.
* The answers of the exercises (`ex_…`).

`BijOn f s t` says that `f` is a bijection from the set `s` onto the set `t`,
`HarmonicContOnCl u s` that `u` is harmonic on `s` and continuous on its
closure, `EqOn` that two functions are equal on a set, and
`𝓝[ball 0 1] ζ` are the neighbourhoods of `ζ` inside the open disc.
-/
import Mathlib
import SpaceLean.IntroCauchy

namespace IntroConformal

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval ComplexConjugate

/-! ## Mirrors and Möbius maps -/

/-- The mirror in the circle with the centre `c` and the radius `R`: the
inversion. -/
noncomputable def mirror (c : ℂ) (R : ℝ) (z : ℂ) : ℂ :=
  c + (R : ℂ) ^ 2 / conj (z - c)

/-- The mirror in the line through `p` that makes the angle `α` with the
real axis. -/
noncomputable def lineMirror (p : ℂ) (α : ℝ) (z : ℂ) : ℂ :=
  p + exp (2 * α * I) * conj (z - p)

/-- The Möbius map `z ↦ (az + b)/(cz + d)`. -/
noncomputable def moebius (a b c d z : ℂ) : ℂ := (a * z + b) / (c * z + d)

/-- **The mirror in a circle** (§1.A): the image lies on the same ray from the
centre, the product of the two distances is `R²`, the points of the circle
stay, and two reflections give the point back. -/
theorem mirror_circle {c z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ≠ c) :
    mirror c R z - c = ((R / ‖z - c‖) ^ 2 : ℝ) * (z - c) ∧
      ‖mirror c R z - c‖ * ‖z - c‖ = R ^ 2 ∧
      (mirror c R z = z ↔ ‖z - c‖ = R) ∧
      mirror c R (mirror c R z) = z := by
  have h0 : z - c ≠ 0 := sub_ne_zero.2 hz
  have h1 : conj (z - c) ≠ 0 := (map_ne_zero _).2 h0
  have hn : 0 < ‖z - c‖ := norm_pos_iff.2 h0
  have hn' : (‖z - c‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 : (z - c) * conj (z - c) = (‖z - c‖ : ℂ) ^ 2 := by
    rw [mul_conj, normSq_eq_norm_sq]; push_cast; rfl
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e1 : mirror c R z - c = ((R / ‖z - c‖) ^ 2 : ℝ) * (z - c) := by
    rw [mirror, add_sub_cancel_left, div_eq_iff h1]
    push_cast
    rw [mul_assoc, h2]
    field_simp
  have e2 : ‖mirror c R z - c‖ * ‖z - c‖ = R ^ 2 := by
    rw [e1, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  refine ⟨e1, e2, ⟨fun h => ?_, fun h => ?_⟩, ?_⟩
  · rw [h, ← sq] at e2
    exact (sq_eq_sq₀ hn.le hR.le).1 e2
  · rw [h, div_self hR.ne'] at e1
    simpa [sub_left_inj] using e1
  · have h3 : (R : ℂ) ^ 2 / conj (mirror c R z - c) = z - c := by
      rw [e1, map_mul, conj_ofReal, div_eq_iff (mul_ne_zero
        (by exact_mod_cast (by positivity : (0 : ℝ) < _).ne') h1),
        mul_left_comm, h2]
      push_cast
      field_simp
    rw [mirror, h3, add_sub_cancel]

/-- **A mirror turns angles over** (§1.A): its conjugate is holomorphic and
has a derivative that is not zero. So a mirror keeps the size of the angles
and reverses their orientation. -/
theorem mirror_turns_over {c z : ℂ} {R : ℝ} (hR : 0 < R) (hz : z ≠ c) :
    HasDerivAt (fun w => conj (mirror c R w)) (-(R : ℂ) ^ 2 / (z - c) ^ 2) z ∧
      -(R : ℂ) ^ 2 / (z - c) ^ 2 ≠ 0 := by
  have h0 : z - c ≠ 0 := sub_ne_zero.2 hz
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  constructor
  · have h : (fun w => conj (mirror c R w)) =
        fun w => conj c + (R : ℂ) ^ 2 / (w - c) := by
      funext w
      simp [mirror]
    rw [h]
    refine (((hasDerivAt_const z ((R : ℂ) ^ 2)).fun_div
      ((hasDerivAt_id' z).sub_const c) h0).const_add (conj c)).congr_deriv ?_
    ring
  · exact div_ne_zero (neg_ne_zero.2 (pow_ne_zero 2 hR')) (pow_ne_zero 2 h0)

/-- **Two mirrors** (§1.A). Two lines perpendicular to `w` at the distance
`|w|/2` make the translation by `w`; two lines through `0` at the angle `α/2`
make the rotation by `α`; two circles about `0` make a scaling; the unit
circle and the real axis make `1/z`. -/
theorem pairs_of_mirrors :
    (∀ w : ℂ, w ≠ 0 → ∃ α : ℝ, ∀ z,
      lineMirror (w / 2) α (lineMirror 0 α z) = z + w) ∧
    (∀ (α : ℝ) (z : ℂ),
      lineMirror 0 (α / 2) (lineMirror 0 0 z) = exp (α * I) * z) ∧
    (∀ (r R : ℝ) (z : ℂ), r ≠ 0 →
      mirror 0 R (mirror 0 r z) = ((R / r) ^ 2 : ℝ) * z) ∧
    (∀ z : ℂ, lineMirror 0 0 (mirror 0 1 z) = 1 / z) := by
  refine ⟨fun w hw => ⟨(w.arg + π / 2), fun z => ?_⟩, fun α z => ?_,
    fun r R z hr => ?_, fun z => ?_⟩
  · have hw' : conj w ≠ 0 := (map_ne_zero _).2 hw
    have h1 : exp (2 * ((w.arg + π / 2 : ℝ) : ℂ) * I) * conj w = -w := by
      have h2 : w = ‖w‖ * exp (w.arg * I) := (norm_mul_exp_arg_mul_I w).symm
      have h3 : conj w = ‖w‖ * exp (-(w.arg * I)) := by
        conv_lhs => rw [h2]
        rw [map_mul, conj_ofReal, ← exp_conj]
        simp
      rw [h3]
      conv_rhs => rw [h2]
      have h4 : exp (2 * ((w.arg + π / 2 : ℝ) : ℂ) * I) =
          exp (w.arg * I) * exp (w.arg * I) * exp (π * I) := by
        rw [← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
      rw [h4, exp_pi_mul_I, exp_neg]
      field_simp
    have h5 : exp (2 * ((w.arg + π / 2 : ℝ) : ℂ) * I) *
        conj (exp (2 * ((w.arg + π / 2 : ℝ) : ℂ) * I)) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, ← ofReal_ofNat, ← ofReal_mul,
        norm_exp_ofReal_mul_I]
      simp
    simp only [lineMirror, sub_zero, zero_add, map_sub, map_mul, conj_conj,
      map_div₀, map_ofNat]
    linear_combination z * h5 - h1 / 2
  · simp only [lineMirror, sub_zero, zero_add, ofReal_zero, mul_zero,
      zero_mul, exp_zero, one_mul, conj_conj]
    congr 2
    push_cast
    ring
  · have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
    simp only [mirror, sub_zero, zero_add, map_div₀, conj_conj, map_pow,
      conj_ofReal]
    push_cast
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    · field_simp
  · simp [lineMirror, mirror]

/-- **A Möbius map in steps** (§1.A): a translation, `1/z`, a rotation with
scaling and a translation, if `c ≠ 0`; a rotation with scaling and a
translation, if `c = 0`. -/
theorem moebius_steps {a b c d z : ℂ} (hz : c * z + d ≠ 0) :
    (c ≠ 0 → moebius a b c d z =
      (b * c - a * d) / c ^ 2 * (1 / (z + d / c)) + a / c) ∧
    (c = 0 → moebius a b c d z = a / d * z + b / d) := by
  constructor
  · intro hc
    have h : z + d / c ≠ 0 := by
      intro h0
      apply hz
      field_simp at h0
      linear_combination h0
    have h2 : z + d / c = (c * z + d) / c := by field_simp
    rw [moebius, h2, one_div_div, div_mul_div_comm,
      div_add_div _ _ (mul_ne_zero (pow_ne_zero 2 hc) hz) hc,
      div_eq_div_iff hz (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hc) hz) hc)]
    ring
  · rintro rfl
    simp only [zero_mul, zero_add] at hz
    rw [moebius, zero_mul, zero_add]
    field_simp

/-- **Möbius maps are multiplied as matrices** (§1.A). -/
theorem moebius_comp {a b c d a' b' c' d' z : ℂ} (h1 : c' * z + d' ≠ 0) :
    moebius a b c d (moebius a' b' c' d' z) =
      moebius (a * a' + b * c') (a * b' + b * d') (c * a' + d * c')
        (c * b' + d * d') z := by
  have e : (a' * z + b') / (c' * z + d') * (c' * z + d') = a' * z + b' :=
    div_mul_cancel₀ _ h1
  rw [moebius, moebius, moebius, ← mul_div_mul_right _ _ h1]
  congr 1
  · linear_combination a * e
  · linear_combination c * e

/-- **The derivative** (§1.A): it is not zero, so a Möbius map is
conformal. -/
theorem moebius_deriv {a b c d z : ℂ} (hdet : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) :
    HasDerivAt (moebius a b c d) ((a * d - b * c) / (c * z + d) ^ 2) z ∧
      (a * d - b * c) / (c * z + d) ^ 2 ≠ 0 := by
  refine ⟨?_, div_ne_zero hdet (pow_ne_zero 2 hz)⟩
  have h1 : HasDerivAt (fun w => a * w + b) a z := by
    simpa using ((hasDerivAt_id' z).const_mul a).add_const b
  have h2 : HasDerivAt (fun w => c * w + d) c z := by
    simpa using ((hasDerivAt_id' z).const_mul c).add_const d
  refine (h1.fun_div h2 hz).congr_deriv ?_
  ring

/-- The points with `A|z|² + 2 Re(B̄z) + C = 0`, for real `A`, `C`. -/
def Rim (A : ℝ) (B : ℂ) (C : ℝ) : Set ℂ :=
  {z | A * normSq z + 2 * (conj B * z).re + C = 0}

/-- **One equation for circles and lines** (§1.B). Let `AC < |B|²`. If `A ≠ 0`
the equation describes the circle with the centre `-B/A` and the radius
`√(|B|² - AC)/|A|`; if `A = 0`, a line perpendicular to `B ≠ 0`. -/
theorem circle_or_line {A C : ℝ} {B : ℂ} (h : A * C < normSq B) :
    (A ≠ 0 → Rim A B C = sphere (-B / A) (√(normSq B - A * C) / |A|)) ∧
    (A = 0 → B ≠ 0 ∧ Rim A B C = {z | 2 * (conj B * z).re = -C}) := by
  constructor
  · intro hA
    have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA
    ext z
    have h1 : 0 < normSq B - A * C := by linarith
    have h2 : z - -B / A = (A * z + B) / A := by field_simp; ring
    rw [mem_sphere_iff_norm, h2, norm_div, norm_real, Real.norm_eq_abs,
      div_left_inj₀ (abs_ne_zero.2 hA), ← sq_eq_sq₀ (norm_nonneg _)
      (Real.sqrt_nonneg _), Real.sq_sqrt h1.le, ← normSq_eq_norm_sq]
    have h3 : normSq (A * z + B) - (normSq B - A * C) =
        A * (A * normSq z + 2 * (conj B * z).re + C) := by
      simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re,
        ofReal_im, conj_re, conj_im]
      ring
    rw [← sub_eq_zero, h3, mul_eq_zero, or_iff_right hA]
    rfl
  · rintro rfl
    refine ⟨fun hB => by simp [hB] at h, ?_⟩
    ext z
    simp only [Rim, Set.mem_ofPred_eq]
    constructor <;> intro h1 <;> linarith

/-- **Circles and lines go to circles and lines** (§1.B): under a Möbius map
with `ad - bc ≠ 0` a set of this kind goes to a set of this kind. -/
theorem moebius_circles {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) {A C : ℝ}
    {B : ℂ} (h : A * C < normSq B) :
    ∃ (A' : ℝ) (B' : ℂ) (C' : ℝ), A' * C' < normSq B' ∧
      ∀ z, c * z + d ≠ 0 → (z ∈ Rim A B C ↔
        moebius a b c d z ∈ Rim A' B' C') := by
  -- the Hermitian matrix of the equation, carried by the inverse matrix
  have key : ∀ u v : ℂ, (A * normSq d - 2 * (conj B * d * conj c).re +
      C * normSq c) * normSq u + 2 * (conj (-A * conj d * b + B * conj d * a +
      conj B * b * conj c - C * a * conj c) * u * conj v).re +
      (A * normSq b - 2 * (conj B * b * conj a).re + C * normSq a) *
        normSq v =
      A * normSq (d * u - b * v) +
        2 * (conj B * (d * u - b * v) * conj (a * v - c * u)).re +
        C * normSq (a * v - c * u) := by
    intro u v
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
      neg_re, neg_im, ofReal_re, ofReal_im, conj_re, conj_im]
    ring
  refine ⟨A * normSq d - 2 * (conj B * d * conj c).re + C * normSq c,
    -A * conj d * b + B * conj d * a + conj B * b * conj c - C * a * conj c,
    A * normSq b - 2 * (conj B * b * conj a).re + C * normSq a, ?_, ?_⟩
  · have h1 : normSq (-A * conj d * b + B * conj d * a + conj B * b * conj c -
        C * a * conj c) -
        (A * normSq d - 2 * (conj B * d * conj c).re + C * normSq c) *
        (A * normSq b - 2 * (conj B * b * conj a).re + C * normSq a) =
        normSq (a * d - b * c) * (normSq B - A * C) := by
      simp only [normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
        neg_re, neg_im, ofReal_re, ofReal_im, conj_re, conj_im]
      ring
    have h2 : 0 < normSq (a * d - b * c) := normSq_pos.2 hdet
    nlinarith [mul_pos h2 (sub_pos.2 h)]
  · intro z hz
    have hn : 0 < normSq (c * z + d) := normSq_pos.2 hz
    have hD : 0 < normSq (a * d - b * c) := normSq_pos.2 hdet
    have k := key (a * z + b) (c * z + d)
    have e1 : d * (a * z + b) - b * (c * z + d) = (a * d - b * c) * z := by
      ring
    have e2 : a * (c * z + d) - c * (a * z + b) = a * d - b * c := by ring
    rw [e1, e2, normSq_mul] at k
    have e3 : (conj B * ((a * d - b * c) * z) * conj (a * d - b * c)).re =
        normSq (a * d - b * c) * (conj B * z).re := by
      rw [← re_ofReal_mul, normSq_eq_conj_mul_self]
      congr 1
      ring
    rw [e3] at k
    set B' := -A * conj d * b + B * conj d * a + conj B * b * conj c -
      C * a * conj c
    have e4 : (conj B' * (a * z + b) * conj (c * z + d)).re =
        normSq (c * z + d) * (conj B' * ((a * z + b) / (c * z + d))).re := by
      have h0 : (a * z + b) / (c * z + d) * (c * z + d) = a * z + b :=
        div_mul_cancel₀ _ hz
      rw [← re_ofReal_mul, normSq_eq_conj_mul_self]
      congr 1
      linear_combination -(conj B' * conj (c * z + d)) * h0
    have e5 : normSq (a * z + b) = normSq (c * z + d) *
        normSq ((a * z + b) / (c * z + d)) := by
      rw [← normSq_mul, mul_div_cancel₀ _ hz]
    rw [e4, e5] at k
    simp only [Rim, moebius, Set.mem_ofPred_eq]
    constructor
    · intro h0
      have h1 : normSq (c * z + d) * ((A * normSq d -
          2 * (conj B * d * conj c).re + C * normSq c) *
          normSq ((a * z + b) / (c * z + d)) +
          2 * (conj B' * ((a * z + b) / (c * z + d))).re +
          (A * normSq b - 2 * (conj B * b * conj a).re + C * normSq a)) =
          0 := by
        linear_combination k + normSq (a * d - b * c) * h0
      exact (mul_eq_zero.1 h1).resolve_left hn.ne'
    · intro h0
      have h1 : normSq (a * d - b * c) *
          (A * normSq z + 2 * (conj B * z).re + C) = 0 := by
        linear_combination -k + normSq (c * z + d) * h0
      exact (mul_eq_zero.1 h1).resolve_left hD.ne'

/-- The difference of two values of a Möbius map. -/
theorem moebius_sub {a b c d z w : ℂ} (hz : c * z + d ≠ 0)
    (hw : c * w + d ≠ 0) : moebius a b c d z - moebius a b c d w =
      (a * d - b * c) * (z - w) / ((c * z + d) * (c * w + d)) := by
  rw [moebius, moebius, div_sub_div _ _ hz hw]
  congr 1
  ring

/-- **The cross-ratio is kept** (§1.B). -/
theorem cross_ratio_kept {a b c d z₁ z₂ z₃ z₄ : ℂ}
    (hdet : a * d - b * c ≠ 0) (h1 : c * z₁ + d ≠ 0) (h2 : c * z₂ + d ≠ 0)
    (h3 : c * z₃ + d ≠ 0) (h4 : c * z₄ + d ≠ 0) :
    (moebius a b c d z₃ - moebius a b c d z₁) *
        (moebius a b c d z₄ - moebius a b c d z₂) /
      ((moebius a b c d z₃ - moebius a b c d z₂) *
        (moebius a b c d z₄ - moebius a b c d z₁)) =
      (z₃ - z₁) * (z₄ - z₂) / ((z₃ - z₂) * (z₄ - z₁)) := by
  rw [moebius_sub h3 h1, moebius_sub h4 h2, moebius_sub h3 h2,
    moebius_sub h4 h1, div_mul_div_comm, div_mul_div_comm]
  have hq : (c * z₃ + d) * (c * z₁ + d) * ((c * z₄ + d) * (c * z₂ + d)) =
      (c * z₃ + d) * (c * z₂ + d) * ((c * z₄ + d) * (c * z₁ + d)) := by ring
  rw [hq, div_div_div_cancel_right₀ (by positivity)]
  have hp : ∀ x y : ℂ, (a * d - b * c) * x * ((a * d - b * c) * y) =
      (a * d - b * c) ^ 2 * (x * y) := fun x y => by ring
  rw [hp, hp, mul_div_mul_left _ _ (pow_ne_zero 2 hdet)]

/-- **Three points to three points** (§1.B): for three different points and
three different images there is a Möbius map that takes the first to the
second. -/
theorem three_points {z₁ z₂ z₃ w₁ w₂ w₃ : ℂ} (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃)
    (h23 : z₂ ≠ z₃) (k12 : w₁ ≠ w₂) (k13 : w₁ ≠ w₃) (k23 : w₂ ≠ w₃) :
    ∃ a b c d : ℂ, a * d - b * c ≠ 0 ∧
      (c * z₁ + d ≠ 0 ∧ moebius a b c d z₁ = w₁) ∧
      (c * z₂ + d ≠ 0 ∧ moebius a b c d z₂ = w₂) ∧
      (c * z₃ + d ≠ 0 ∧ moebius a b c d z₃ = w₃) := by
  have a12 := sub_ne_zero.2 h12
  have a13 := sub_ne_zero.2 h13
  have a23 := sub_ne_zero.2 h23
  have b12 := sub_ne_zero.2 k12
  have b13 := sub_ne_zero.2 k13
  have b23 := sub_ne_zero.2 k23
  -- the two maps to `0, 1, ∞`, one of them inverted
  refine ⟨w₁ * (w₂ - w₃) * (z₂ - z₁) - w₃ * (w₂ - w₁) * (z₂ - z₃),
    w₃ * (w₂ - w₁) * (z₂ - z₃) * z₁ - w₁ * (w₂ - w₃) * (z₂ - z₁) * z₃,
    (w₂ - w₃) * (z₂ - z₁) - (w₂ - w₁) * (z₂ - z₃),
    (w₂ - w₁) * (z₂ - z₃) * z₁ - (w₂ - w₃) * (z₂ - z₁) * z₃, ?_, ?_, ?_, ?_⟩
  · have : (w₁ * (w₂ - w₃) * (z₂ - z₁) - w₃ * (w₂ - w₁) * (z₂ - z₃)) *
        ((w₂ - w₁) * (z₂ - z₃) * z₁ - (w₂ - w₃) * (z₂ - z₁) * z₃) -
        (w₃ * (w₂ - w₁) * (z₂ - z₃) * z₁ - w₁ * (w₂ - w₃) * (z₂ - z₁) * z₃) *
        ((w₂ - w₃) * (z₂ - z₁) - (w₂ - w₁) * (z₂ - z₃)) =
        (w₁ - w₂) * (w₂ - w₃) * (w₁ - w₃) *
          ((z₁ - z₂) * (z₂ - z₃) * (z₁ - z₃)) := by
      ring
    rw [this]
    simp [a12, a13, a23, b12, b13, b23]
  · have : ((w₂ - w₃) * (z₂ - z₁) - (w₂ - w₁) * (z₂ - z₃)) * z₁ +
        ((w₂ - w₁) * (z₂ - z₃) * z₁ - (w₂ - w₃) * (z₂ - z₁) * z₃) =
        -((w₂ - w₃) * (z₁ - z₂) * (z₁ - z₃)) := by ring
    have h : ((w₂ - w₃) * (z₂ - z₁) - (w₂ - w₁) * (z₂ - z₃)) * z₁ +
        ((w₂ - w₁) * (z₂ - z₃) * z₁ - (w₂ - w₃) * (z₂ - z₁) * z₃) ≠ 0 := by
      rw [this]
      simp [a12, a13, b23]
    refine ⟨h, ?_⟩
    rw [moebius, div_eq_iff h]
    ring
  · have : ((w₂ - w₃) * (z₂ - z₁) - (w₂ - w₁) * (z₂ - z₃)) * z₂ +
        ((w₂ - w₁) * (z₂ - z₃) * z₁ - (w₂ - w₃) * (z₂ - z₁) * z₃) =
        -((w₁ - w₃) * (z₁ - z₂) * (z₂ - z₃)) := by ring
    have h : ((w₂ - w₃) * (z₂ - z₁) - (w₂ - w₁) * (z₂ - z₃)) * z₂ +
        ((w₂ - w₁) * (z₂ - z₃) * z₁ - (w₂ - w₃) * (z₂ - z₁) * z₃) ≠ 0 := by
      rw [this]
      simp [a12, a23, b13]
    refine ⟨h, ?_⟩
    rw [moebius, div_eq_iff h]
    ring
  · have : ((w₂ - w₃) * (z₂ - z₁) - (w₂ - w₁) * (z₂ - z₃)) * z₃ +
        ((w₂ - w₁) * (z₂ - z₃) * z₁ - (w₂ - w₃) * (z₂ - z₁) * z₃) =
        -((w₁ - w₂) * (z₂ - z₃) * (z₁ - z₃)) := by ring
    have h : ((w₂ - w₃) * (z₂ - z₁) - (w₂ - w₁) * (z₂ - z₃)) * z₃ +
        ((w₂ - w₁) * (z₂ - z₃) * z₁ - (w₂ - w₃) * (z₂ - z₁) * z₃) ≠ 0 := by
      rw [this]
      simp [a13, a23, b12]
    refine ⟨h, ?_⟩
    rw [moebius, div_eq_iff h]
    ring

/-- **There is only one** (§1.B): two Möbius maps with the same values at
three points have the same value everywhere. -/
theorem three_points_unique {a b c d a' b' c' d' z₁ z₂ z₃ : ℂ}
    (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃)
    (h : ∀ z ∈ ({z₁, z₂, z₃} : Set ℂ), c * z + d ≠ 0 ∧ c' * z + d' ≠ 0 ∧
      moebius a b c d z = moebius a' b' c' d' z) {z : ℂ}
    (hz : c * z + d ≠ 0) (hz' : c' * z + d' ≠ 0) :
    moebius a b c d z = moebius a' b' c' d' z := by
  have q : ∀ z ∈ ({z₁, z₂, z₃} : Set ℂ), (a * c' - a' * c) * z ^ 2 +
      (a * d' + b * c' - a' * d - b' * c) * z + (b * d' - b' * d) = 0 := by
    intro z hz
    obtain ⟨h1, h2, h3⟩ := h z hz
    rw [moebius, moebius, div_eq_div_iff h1 h2] at h3
    linear_combination h3
  have q1 := q z₁ (by simp)
  have q2 := q z₂ (by simp)
  have q3 := q z₃ (by simp)
  have a12 := sub_ne_zero.2 h12
  have a13 := sub_ne_zero.2 h13
  have a23 := sub_ne_zero.2 h23
  have p0 : a * c' - a' * c = 0 := by
    have : (z₁ - z₂) * ((z₁ - z₃) * ((z₂ - z₃) * (a * c' - a' * c))) = 0 := by
      linear_combination (z₂ - z₃) * q1 - (z₁ - z₃) * q2 + (z₁ - z₂) * q3
    simpa [a12, a13, a23] using this
  have p1 : a * d' + b * c' - a' * d - b' * c = 0 := by
    have : (z₁ - z₂) * (a * d' + b * c' - a' * d - b' * c) = 0 := by
      linear_combination q1 - q2 - (z₁ ^ 2 - z₂ ^ 2) * p0
    simpa [a12] using this
  have p2 : b * d' - b' * d = 0 := by
    linear_combination q1 - z₁ ^ 2 * p0 - z₁ * p1
  rw [moebius, moebius, div_eq_div_iff hz hz']
  linear_combination z ^ 2 * p0 + z * p1 + p2

/-! ## Conformal bijections -/

/-- **Injective means conformal** (§2.A): a holomorphic function that is
injective on an open set has a derivative that is nowhere zero there. -/
theorem injective_conformal {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    deriv f z₀ ≠ 0 := by
  intro h0
  have ha : AnalyticAt ℂ f z₀ := hf.analyticAt (hU.mem_nhds hz₀)
  -- `f - f z₀` has a zero of a finite order `n`
  have ha' : AnalyticAt ℂ (fun z => f z - f z₀) z₀ := ha.sub analyticAt_const
  have hne : ¬ ∀ᶠ z in 𝓝 z₀, f z - f z₀ = 0 := by
    intro h
    have h1 : ∀ᶠ z in 𝓝[≠] z₀, z ∈ U ∧ f z - f z₀ = 0 ∧ z ≠ z₀ :=
      ((hU.mem_nhds hz₀ |> eventually_mem_set.2).filter_mono
        nhdsWithin_le_nhds).and ((h.filter_mono nhdsWithin_le_nhds).and
        eventually_mem_nhdsWithin)
    obtain ⟨z, h2, h3, h4⟩ := h1.exists
    exact h4 (hinj h2 hz₀ (sub_eq_zero.1 h3))
  obtain ⟨n, g, hg, hg0, hfg⟩ :=
    (ha'.exists_eventuallyEq_pow_smul_ne_zero_iff).2 hne
  simp only [smul_eq_mul] at hfg
  have hn0 : n ≠ 0 := by
    rintro rfl
    have := hfg.self_of_nhds
    simp only [sub_self, pow_zero, one_mul] at this
    exact hg0 this.symm
  -- the derivative is zero, so `n ≥ 2`
  have hn1 : n ≠ 1 := by
    rintro rfl
    have h1 : HasDerivAt (fun z => (z - z₀) ^ 1 * g z) (g z₀) z₀ := by
      have h2 := (((hasDerivAt_id' z₀).sub_const z₀).fun_pow 1).fun_mul
        hg.differentiableAt.hasDerivAt
      simpa using h2
    have h3 : HasDerivAt (fun z => f z - f z₀) (g z₀) z₀ :=
      h1.congr_of_eventuallyEq hfg
    have h4 := h3.deriv
    rw [deriv_sub_const, h0] at h4
    exact hg0 h4.symm
  -- an `n`-th root of `g` near `z₀`
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (g z₀)
    (Nat.pos_of_ne_zero hn0)
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_pow hn0] at hk
    exact hg0 hk.symm
  set r : ℂ → ℂ := fun z => k * exp (log (g z / g z₀) / n) with hr
  have hra : AnalyticAt ℂ r z₀ := by
    refine analyticAt_const.mul (AnalyticAt.cexp ?_)
    refine AnalyticAt.div (AnalyticAt.clog (hg.div analyticAt_const hg0) ?_)
      analyticAt_const (by exact_mod_cast hn0)
    simp [div_self hg0]
  have hrn : ∀ᶠ z in 𝓝 z₀, r z ^ n = g z := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with z hz
    have h1 : g z / g z₀ ≠ 0 := div_ne_zero hz hg0
    simp only [hr]
    rw [mul_pow, hk, ← exp_natCast_mul, mul_div_cancel₀ _
      (by exact_mod_cast hn0 : (n : ℂ) ≠ 0), exp_log h1,
      mul_div_cancel₀ _ hg0]
  -- the new coordinate `φ`, with `f - f z₀ = φ ^ n`
  set φ : ℂ → ℂ := fun z => (z - z₀) * r z with hφ
  have hφa : AnalyticAt ℂ φ z₀ :=
    (analyticAt_id.sub analyticAt_const).mul hra
  have hφd : HasStrictDerivAt φ (r z₀) z₀ := by
    have h1 := hφa.hasStrictDerivAt
    have h2 : HasDerivAt φ (r z₀) z₀ := by
      simpa using ((hasDerivAt_id' z₀).sub_const z₀).fun_mul
        hra.differentiableAt.hasDerivAt
    rwa [h2.deriv] at h1
  have hr0 : r z₀ ≠ 0 := by simp [hr, div_self hg0, hk0]
  have hopen := hφd.map_nhds_eq hr0
  have hφ0 : φ z₀ = 0 := by simp [hφ]
  rw [hφ0] at hopen
  have hW : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ f z - f z₀ = φ z ^ n := by
    filter_upwards [hU.mem_nhds hz₀, hfg, hrn] with z h1 h2 h3
    exact ⟨h1, by rw [h2, hφ, mul_pow, h3]⟩
  have hV : φ '' {z | z ∈ U ∧ f z - f z₀ = φ z ^ n} ∈ 𝓝 (0 : ℂ) := by
    rw [← hopen]
    exact image_mem_map hW
  -- a small `ε` and `ζ ε` with an `n`-th root of unity `ζ ≠ 1`
  set ζ : ℂ := exp (2 * π * I / n) with hζ
  have hprim : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n hn0
  have hζ1 : ζ ≠ 1 := hprim.ne_one (by omega)
  have h1 : ∀ᶠ t : ℂ in 𝓝 0, t ∈ φ '' {z | z ∈ U ∧ f z - f z₀ = φ z ^ n} := hV
  have h2 : ∀ᶠ t : ℂ in 𝓝 0,
      ζ * t ∈ φ '' {z | z ∈ U ∧ f z - f z₀ = φ z ^ n} := by
    have h3 : Tendsto (fun t : ℂ => ζ * t) (𝓝 0) (𝓝 0) := by
      have := (continuous_const_mul ζ).tendsto (0 : ℂ)
      rwa [mul_zero] at this
    exact h3.eventually hV
  obtain ⟨t, ⟨ht1, ht2⟩, ht0⟩ := ((h1.and h2).filter_mono
    nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := {0}ᶜ)) |>.exists
  obtain ⟨z₁, ⟨hz₁, e₁⟩, hφ₁⟩ := ht1
  obtain ⟨z₂, ⟨hz₂, e₂⟩, hφ₂⟩ := ht2
  have h5 : f z₁ = f z₂ := by
    have : f z₁ - f z₀ = f z₂ - f z₀ := by
      rw [e₁, e₂, hφ₁, hφ₂, mul_pow, hprim.pow_eq_one, one_mul]
    exact sub_left_injective this
  have h6 := hinj hz₁ hz₂ h5
  rw [h6, hφ₂] at hφ₁
  exact hζ1 (by simpa [show t ≠ 0 from ht0] using hφ₁)

/-- **On the real line this is false** (§2.A): `x³` is injective and its
derivative at `0` is `0`. -/
theorem cube_injective :
    Function.Injective (fun x : ℝ => x ^ 3) ∧
      HasDerivAt (fun x : ℝ => x ^ 3) 0 0 := by
  constructor
  · exact (Odd.strictMono_pow (by decide : Odd 3)).injective
  · simpa using hasDerivAt_pow 3 (0 : ℝ)

/-- **The inverse is holomorphic** (§2.A): the inverse of a holomorphic
bijection between open sets is holomorphic, and its derivative is `1/f'`. -/
theorem inverse_holomorphic {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : ∀ z ∈ U, g (f z) = z) :
    IsOpen (f '' U) ∧ ∀ z ∈ U, HasDerivAt g (deriv f z)⁻¹ (f z) := by
  have hinj : InjOn f U := fun x hx y hy h => by rw [← hg x hx, h, hg y hy]
  have hs : ∀ z ∈ U, HasStrictDerivAt f (deriv f z) z := fun z hz =>
    (hf.analyticAt (hU.mem_nhds hz)).hasStrictDerivAt
  have h0 : ∀ z ∈ U, deriv f z ≠ 0 := fun z hz =>
    injective_conformal hU hf hinj hz
  refine ⟨isOpen_iff_mem_nhds.2 ?_, fun z hz => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [← (hs z hz).map_nhds_eq (h0 z hz)]
    exact image_mem_map (hU.mem_nhds hz)
  · have h1 := (hs z hz).to_localInverse (h0 z hz)
    refine h1.hasDerivAt.congr_of_eventuallyEq ?_
    -- near `f z` the function `g` is the local inverse
    have h2 := (hs z hz).eventually_right_inverse (h0 z hz)
    have h3 : Tendsto ((hs z hz).localInverse f (deriv f z) z (h0 z hz))
        (𝓝 (f z)) (𝓝 z) := by
      have h4 : (hs z hz).localInverse f (deriv f z) z (h0 z hz) (f z) = z :=
        ((hs z hz).hasStrictFDerivAt_equiv (h0 z hz)).localInverse_apply_image
      have := h1.hasDerivAt.continuousAt.tendsto
      rwa [h4] at this
    filter_upwards [h2, h3.eventually (hU.mem_nhds hz)] with w hw1 hw2
    conv_lhs => rw [← hw1]
    exact hg _ hw2

/-- Cayley's map from the upper half-plane to the disc. -/
noncomputable def cayley (z : ℂ) : ℂ := (z - I) / (z + I)

/-- The motion of the disc that takes `a` to `0`. -/
noncomputable def turn (a z : ℂ) : ℂ := (z - a) / (1 - conj a * z)

/-- **Cayley's map** (§2.B) is a bijection from the upper half-plane to the
unit disc with the inverse `i(1 + w)/(1 - w)`; the real line goes to the unit
circle. -/
theorem cayley_map :
    BijOn cayley {z | 0 < z.im} (ball 0 1) ∧
    (∀ z : ℂ, 0 < z.im → I * (1 + cayley z) / (1 - cayley z) = z) ∧
    (∀ x : ℝ, ‖cayley x‖ = 1) ∧
    (cayley I = 0 ∧ cayley 0 = -1 ∧ cayley 1 = -I ∧ cayley (-1) = I) := by
  have hne : ∀ z : ℂ, 0 < z.im → z + I ≠ 0 := fun z hz h => by
    have := congrArg Complex.im h
    simp at this
    linarith
  have hinv : ∀ z : ℂ, 0 < z.im →
      I * (1 + cayley z) / (1 - cayley z) = z := by
    intro z hz
    have h := hne z hz
    have h1 : 1 - cayley z = 2 * I / (z + I) := by
      rw [cayley, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
      ring
    have h2 : 1 + cayley z = 2 * z / (z + I) := by
      rw [cayley, eq_div_iff h, add_mul, div_mul_cancel₀ _ h]
      ring
    have hI : (2 : ℂ) * I ≠ 0 := by simp
    rw [h1, h2, mul_div_assoc', div_div_div_cancel_right₀ h,
      div_eq_iff hI]
    ring
  refine ⟨⟨fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩, hinv,
    fun x => ?_, ?_, ?_, ?_, ?_⟩
  · have hz' : 0 < z.im := hz
    rw [mem_ball_zero_iff, cayley, norm_div, div_lt_one
      (norm_pos_iff.2 (hne z hz)), ← sq_lt_sq₀ (norm_nonneg _)
      (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, I_re, I_im]
    nlinarith
  · rw [← hinv z hz, ← hinv w hw, h]
  · have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have h1 : 1 - w ≠ 0 := by
      intro h
      rw [← sub_eq_zero.1 h] at hw'
      simp at hw'
    refine ⟨I * (1 + w) / (1 - w), ?_, ?_⟩
    · have h2 : (I * (1 + w) / (1 - w)).im =
          (1 - normSq w) / normSq (1 - w) := by
        rw [div_im]
        simp only [normSq_apply, mul_re, mul_im, I_re, I_im, add_re, add_im,
          one_re, one_im, sub_re, sub_im]
        ring
      rw [Set.mem_ofPred_eq, h2]
      refine div_pos ?_ (normSq_pos.2 h1)
      rw [normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    · have h3 : I * (1 + w) / (1 - w) + I = 2 * I / (1 - w) := by
        rw [div_add' _ _ _ h1]
        ring
      have h4 : I * (1 + w) / (1 - w) - I = 2 * I * w / (1 - w) := by
        rw [div_sub' h1]
        ring
      have hI : (2 : ℂ) * I ≠ 0 := by simp
      rw [cayley, h3, h4, div_div_div_cancel_right₀ h1,
        mul_div_cancel_left₀ _ hI]
  · rw [cayley, norm_div, div_eq_one_iff_eq]
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq,
        ← normSq_eq_norm_sq]
      simp [normSq_apply]
    · intro h
      have := congrArg Complex.im (norm_eq_zero.1 h)
      simp at this
  · simp [cayley]
  · rw [cayley, zero_sub, zero_add, neg_div, div_self I_ne_zero]
  · rw [cayley, div_eq_iff (by
      intro h
      have := congrArg Complex.im h
      simp at this)]
    linear_combination I_sq
  · rw [cayley, div_eq_iff (by
      intro h
      have := congrArg Complex.im h
      simp at this)]
    linear_combination -I_sq

/-- The denominator of `turn` is not zero on the closed disc. -/
theorem turn_ne {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 - conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

/-- **The distance to the rim** (§2.C): for `w = (z - a)/(1 - āz)` one has
`1 - |w|² = (1 - |a|²)(1 - |z|²)/|1 - āz|²`. -/
theorem turn_factor {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    1 - ‖turn a z‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 := by
  have h1 : (‖1 - conj a * z‖ ^ 2 : ℝ) ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  rw [turn, norm_div, div_pow, eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re,
    mul_im, conj_re, conj_im, one_re, one_im]
  ring

/-- **The motions of the disc** (§2.C): for `|a| < 1` the map `turn a` is a
bijection of the disc onto itself, its inverse is `turn (-a)`, the unit circle
goes to itself, and the derivative is `(1 - |a|²)/(1 - āz)²`. -/
theorem turn_map {a : ℂ} (ha : ‖a‖ < 1) :
    BijOn (turn a) (ball 0 1) (ball 0 1) ∧
    (∀ z, ‖z‖ ≤ 1 → turn (-a) (turn a z) = z) ∧
    (∀ z, ‖z‖ = 1 → ‖turn a z‖ = 1) ∧
    (∀ z, ‖z‖ ≤ 1 →
      HasDerivAt (turn a) ((1 - ‖a‖ ^ 2 : ℝ) / (1 - conj a * z) ^ 2) z) ∧
    turn a a = 0 ∧ turn a 0 = -a := by
  have hinv : ∀ b : ℂ, ‖b‖ < 1 → ∀ z, ‖z‖ ≤ 1 →
      turn (-b) (turn b z) = z := by
    intro b hb z hz
    have h1 := turn_ne hb hz
    have h2 : (1 : ℂ) - conj b * b ≠ 0 := turn_ne hb hb.le
    have h3 : (z - b) / (1 - conj b * z) * (1 - conj b * z) = z - b :=
      div_mul_cancel₀ _ h1
    have h4 : 1 + conj b * ((z - b) / (1 - conj b * z)) =
        (1 - conj b * b) / (1 - conj b * z) := by
      rw [eq_div_iff h1]
      linear_combination conj b * h3
    have h5 : (z - b) / (1 - conj b * z) + b =
        (1 - conj b * b) * z / (1 - conj b * z) := by
      rw [eq_div_iff h1]
      linear_combination h3
    rw [turn, turn, map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add, h4, h5,
      div_div_div_cancel_right₀ h1, mul_div_cancel_left₀ _ h2]
  have hmaps : ∀ b : ℂ, ‖b‖ < 1 → MapsTo (turn b) (ball 0 1) (ball 0 1) := by
    intro b hb z hz
    rw [mem_ball_zero_iff] at hz ⊢
    have h1 := turn_factor (turn_ne hb hz.le)
    have h2 : 0 < (1 - ‖b‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj b * z‖ ^ 2 := by
      refine div_pos (mul_pos ?_ ?_)
        (pow_pos (norm_pos_iff.2 (turn_ne hb hz.le)) 2) <;>
      nlinarith [norm_nonneg b, norm_nonneg z]
    rw [← h1] at h2
    nlinarith [norm_nonneg (turn b z)]
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  refine ⟨⟨hmaps a ha, fun z hz w hw h => ?_, fun w hw => ?_⟩, hinv a ha,
    fun z hz => ?_, fun z hz => ?_, by simp [turn], by simp [turn]⟩
  · rw [← hinv a ha z (mem_ball_zero_iff.1 hz).le, h,
      hinv a ha w (mem_ball_zero_iff.1 hw).le]
  · refine ⟨turn (-a) w, hmaps _ ha' hw, ?_⟩
    have := hinv (-a) ha' w (mem_ball_zero_iff.1 hw).le
    rwa [neg_neg] at this
  · have h1 := turn_factor (turn_ne ha hz.le)
    rw [hz] at h1
    have h2 : ‖turn a z‖ ^ 2 = 1 := by linear_combination -h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  · have h1 := turn_ne ha hz
    have h2 : HasDerivAt (fun w => 1 - conj a * w) (-conj a) z := by
      simpa using ((hasDerivAt_id' z).const_mul (conj a)).const_sub 1
    refine (((hasDerivAt_id' z).sub_const a).fun_div h2 h1).congr_deriv ?_
    have h3 : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
    rw [ofReal_sub, ofReal_one, ← h3]
    ring

/-- **The hyperbolic distance is kept** (§2.C). In the disc
`cosh d = 1 + 2|z - w|²/((1 - |z|²)(1 - |w|²))` (`Models.disc_dist`), and
`turn a` does not change the fraction. -/
theorem turn_distance {a z w : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1)
    (hw : ‖w‖ < 1) :
    ‖turn a z - turn a w‖ ^ 2 /
        ((1 - ‖turn a z‖ ^ 2) * (1 - ‖turn a w‖ ^ 2)) =
      ‖z - w‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
  have h1 := turn_ne ha hz.le
  have h2 := turn_ne ha hw.le
  have n1 : ‖1 - conj a * z‖ ≠ 0 := norm_ne_zero_iff.2 h1
  have n2 : ‖1 - conj a * w‖ ≠ 0 := norm_ne_zero_iff.2 h2
  have h3 : turn a z - turn a w = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (z - w) /
      ((1 - conj a * z) * (1 - conj a * w)) := by
    have h4 : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
    rw [turn, turn, div_sub_div _ _ h1 h2, ofReal_sub, ofReal_one, ← h4]
    congr 1
    ring
  have pa : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have pz : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have pw : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [h3, turn_factor h1, turn_factor h2, norm_div, norm_mul, norm_mul,
    norm_real, Real.norm_of_nonneg pa.le]
  generalize ‖1 - conj a * z‖ = p at n1 ⊢
  generalize ‖1 - conj a * w‖ = q at n2 ⊢
  field_simp

/-- **The lemma of Schwarz and Pick** (§2.C): a holomorphic map of the disc
into itself never makes a hyperbolic distance longer. -/
theorem schwarz_pick {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : ‖z‖ < 1)
    (hw : ‖w‖ < 1) :
    ‖f z - f w‖ ^ 2 / ((1 - ‖f z‖ ^ 2) * (1 - ‖f w‖ ^ 2)) ≤
      ‖z - w‖ ^ 2 / ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) := by
  have hz' : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
  have hw' : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw
  have fz : ‖f z‖ < 1 := mem_ball_zero_iff.1 (hm hz')
  have fw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hm hw')
  have nz : ‖-z‖ < 1 := by rwa [norm_neg]
  obtain ⟨T1, T2, -, T4, -, -⟩ := turn_map fz
  obtain ⟨S1, -, -, S4, -, S6⟩ := turn_map nz
  obtain ⟨R1, R2, -, -, -, -⟩ := turn_map hz
  -- Schwarz's lemma for the map moved to the centre
  have h1 := IntroCauchy.schwarz (f := fun ζ => turn (f z) (f (turn (-z) ζ)))
    (fun ζ hζ => by
      have a1 := (S4 ζ (mem_ball_zero_iff.1 hζ).le).differentiableAt
      have a2 := hf.differentiableAt (isOpen_ball.mem_nhds (S1.mapsTo hζ))
      have a3 := (T4 _ (mem_ball_zero_iff.1
        (hm (S1.mapsTo hζ))).le).differentiableAt
      exact (a3.comp ζ (a2.comp ζ a1)).differentiableWithinAt)
    (fun ζ hζ => (mem_ball_zero_iff.1
      (T1.mapsTo (hm (S1.mapsTo hζ)))).le)
    (by simp only [S6, neg_neg]; simp [turn])
  have h2 := h1.1 (turn z w) (R1.mapsTo hw')
  simp only [R2 w hw.le] at h2
  -- the function `t ↦ t²/(1 - t²)` grows
  have key : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → ‖a - b‖ ^ 2 /
      ((1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2)) =
      ‖turn a b‖ ^ 2 / (1 - ‖turn a b‖ ^ 2) := by
    intro a b ha hb
    have h3 := turn_ne ha hb.le
    have n3 : ‖1 - conj a * b‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.2 h3)
    rw [turn_factor h3, turn, norm_div, div_pow,
      div_div_div_cancel_right₀ n3, norm_sub_rev]
  rw [key _ _ fz fw, key _ _ hz hw]
  have l1 : ‖turn z w‖ < 1 := mem_ball_zero_iff.1 (R1.mapsTo hw')
  have l2 := norm_nonneg (turn (f z) (f w))
  have l3 : ‖turn (f z) (f w)‖ ^ 2 ≤ ‖turn z w‖ ^ 2 :=
    pow_le_pow_left₀ l2 h2 2
  have l4 : 0 < 1 - ‖turn z w‖ ^ 2 := by nlinarith [norm_nonneg (turn z w)]
  exact div_le_div₀ (sq_nonneg _) l3 l4 (by linarith)

/-- **There are no other motions** (§2.C): every holomorphic bijection of the
disc onto itself is a rotation after a map `turn a`. -/
theorem disc_motions {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1))
    (hb : BijOn f (ball 0 1) (ball 0 1)) :
    ∃ a u : ℂ, ‖a‖ < 1 ∧ ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1,
      f z = u * turn a z := by
  obtain ⟨a, ha, hfa⟩ := hb.surjOn (mem_ball_self one_pos : (0 : ℂ) ∈ _)
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  have na : ‖-a‖ < 1 := by rwa [norm_neg]
  obtain ⟨T1, T2, -, T4, T5, -⟩ := turn_map ha'
  obtain ⟨S1, S2, -, S4, -, S6⟩ := turn_map na
  rw [neg_neg] at S2 S6
  -- the inverse is holomorphic
  set g := Function.invFunOn f (ball 0 1) with hg
  have hgf : ∀ z ∈ ball (0 : ℂ) 1, g (f z) = z := hb.injOn.leftInvOn_invFunOn
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
    exact ((inverse_holomorphic isOpen_ball hf hgf).2 z
      hz).differentiableAt.differentiableWithinAt
  have hgm : MapsTo g (ball 0 1) (ball 0 1) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hb.surjOn hw
    rwa [hgf z hz]
  -- Schwarz's lemma for `F` and for its inverse `G`
  have hF := IntroCauchy.schwarz (f := fun z => f (turn (-a) z))
    (fun z hz => ((hf.differentiableAt (isOpen_ball.mem_nhds
      (S1.mapsTo hz))).comp z
      (S4 z (mem_ball_zero_iff.1 hz).le).differentiableAt
      ).differentiableWithinAt)
    (fun z hz => (mem_ball_zero_iff.1 (hb.mapsTo (S1.mapsTo hz))).le)
    (by simp only [S6]; exact hfa)
  have hG := IntroCauchy.schwarz (f := fun w => turn a (g w))
    (fun w hw => ((T4 _ (mem_ball_zero_iff.1
      (hgm hw)).le).differentiableAt.comp w
      (hgd.differentiableAt (isOpen_ball.mem_nhds hw))
      ).differentiableWithinAt)
    (fun w hw => (mem_ball_zero_iff.1 (T1.mapsTo (hgm hw))).le)
    (by simp only [← hfa, hgf a ha, T5])
  have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; norm_num
  have h3 := hF.1 _ h2
  have h4 := hG.1 _ (hb.mapsTo (S1.mapsTo h2))
  simp only [hgf _ (S1.mapsTo h2), S2 _ (mem_ball_zero_iff.1 h2).le] at h4
  obtain ⟨u, hu, hu'⟩ := hF.2.2 _ h2 (by norm_num) (le_antisymm h3 h4)
  refine ⟨a, u, ha', hu, fun z hz => ?_⟩
  have h5 := hu' (turn a z) (T1.mapsTo hz)
  simp only [T2 z (mem_ball_zero_iff.1 hz).le] at h5
  exact h5

/-- **Worked example** (§2.C): on the real diameter two steps `a` and `b` make
the step `(a + b)/(1 + ab)`. Two steps `1/2` make `4/5`; the distances from
the centre are `ln 3` and `ln 9 = 2 ln 3`. -/
theorem two_steps :
    (∀ a b : ℝ, turn (-a) b = ((a + b) / (1 + a * b) : ℝ)) ∧
    turn (-(1 / 2)) (1 / 2) = 4 / 5 ∧
    1 + 2 * (1 / 2) ^ 2 / (1 - (1 / 2) ^ 2) = Real.cosh (Real.log 3) ∧
    1 + 2 * (4 / 5) ^ 2 / (1 - (4 / 5) ^ 2) = Real.cosh (2 * Real.log 3) := by
  have h1 : ∀ a b : ℝ, turn (-a) b = ((a + b) / (1 + a * b) : ℝ) := by
    intro a b
    rw [turn, map_neg, conj_ofReal]
    push_cast
    congr 1 <;> ring
  refine ⟨h1, ?_, ?_, ?_⟩
  · have h2 := h1 (1 / 2) (1 / 2)
    norm_num at h2 ⊢
    exact h2
  · rw [Real.cosh_log (by norm_num)]
    norm_num
  · rw [show 2 * Real.log 3 = Real.log (3 ^ 2) by
      rw [Real.log_pow]; norm_num, Real.cosh_log (by norm_num)]
    norm_num

/-- The upper half-plane. -/
def upper : Set ℂ := {z | 0 < z.im}

/-- **Real matrices move the half-plane** (§2.C): if `a, b, c, d` are real and
`ad - bc = 1`, the Möbius map is a bijection of the half-plane onto itself. -/
theorem half_plane_maps {a b c d : ℝ} (h : a * d - b * c = 1) :
    BijOn (moebius a b c d) upper upper := by
  have hne : ∀ p q r s : ℝ, p * s - q * r = 1 → ∀ z ∈ upper,
      (r : ℂ) * z + s ≠ 0 := by
    intro p q r s hd z hz h0
    have h1 := congrArg Complex.im h0
    have h2 := congrArg Complex.re h0
    simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      zero_im, add_re, mul_re, sub_zero, zero_re] at h1 h2
    have hz' : z.im ≠ 0 := ne_of_gt hz
    have hr : r = 0 := by simpa [hz'] using h1
    subst hr
    simp only [zero_mul, zero_add] at h2
    subst h2
    simp at hd
  have hmaps : ∀ p q r s : ℝ, p * s - q * r = 1 →
      MapsTo (moebius p q r s) upper upper := by
    intro p q r s hd z hz
    have h0 := hne p q r s hd z hz
    have h1 : (moebius p q r s z).im = z.im / normSq ((r : ℂ) * z + s) := by
      rw [moebius, div_im, ← sub_div]
      congr 1
      simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
        add_re, mul_re, sub_zero]
      linear_combination z.im * hd
    change 0 < (moebius p q r s z).im
    rw [h1]
    exact div_pos hz (normSq_pos.2 h0)
  have hinv : ∀ p q r s : ℝ, p * s - q * r = 1 → ∀ z ∈ upper,
      moebius (s : ℝ) (-q : ℝ) (-r : ℝ) (p : ℝ) (moebius p q r s z) = z := by
    intro p q r s hd z hz
    have hd' : (p : ℂ) * s - q * r = 1 := by exact_mod_cast hd
    rw [moebius_comp (hne p q r s hd z hz), moebius]
    have e1 : ((s : ℝ) : ℂ) * p + ((-q : ℝ) : ℂ) * r = 1 := by
      push_cast; linear_combination hd'
    have e2 : ((s : ℝ) : ℂ) * q + ((-q : ℝ) : ℂ) * s = 0 := by
      push_cast; ring
    have e3 : ((-r : ℝ) : ℂ) * p + (p : ℂ) * r = 0 := by push_cast; ring
    have e4 : ((-r : ℝ) : ℂ) * q + (p : ℂ) * s = 1 := by
      push_cast; linear_combination hd'
    rw [e1, e2, e3, e4]
    simp
  refine ⟨hmaps a b c d h, fun z hz w hw hzw => ?_, fun w hw => ?_⟩
  · rw [← hinv a b c d h z hz, hzw, hinv a b c d h w hw]
  · have h' : d * a - -b * -c = 1 := by linear_combination h
    refine ⟨moebius (d : ℝ) (-b : ℝ) (-c : ℝ) (a : ℝ) w,
      hmaps d (-b) (-c) a h' hw, ?_⟩
    have := hinv d (-b) (-c) a h' w hw
    simpa only [neg_neg] using this

/-- A Möbius map does not change when its matrix is divided by a number. -/
theorem moebius_scale {a b c d s z : ℂ} (hs : s ≠ 0) :
    moebius (a / s) (b / s) (c / s) (d / s) z = moebius a b c d z := by
  have h1 : a / s * z + b / s = (a * z + b) / s := by ring
  have h2 : c / s * z + d / s = (c * z + d) / s := by ring
  rw [moebius, moebius, h1, h2, div_div_div_cancel_right₀ hs]

/-- **From the disc to the half-plane** (§2.C): the motion of the disc with
the rows `p, q` and `q̄, p̄`, seen in the half-plane, has a real matrix. -/
theorem disc_matrix {p q z : ℂ}
    (hN : conj q * (z - I) + conj p * (z + I) ≠ 0) :
    I * (1 + (p * (z - I) + q * (z + I)) /
        (conj q * (z - I) + conj p * (z + I))) /
      (1 - (p * (z - I) + q * (z + I)) /
        (conj q * (z - I) + conj p * (z + I))) =
      moebius (p.re + q.re : ℝ) (p.im - q.im : ℝ) (-(p.im + q.im) : ℝ)
        (p.re - q.re : ℝ) z := by
  have e1 : conj q * (z - I) + conj p * (z + I) +
      (p * (z - I) + q * (z + I)) =
      2 * ((p.re + q.re : ℝ) * z + (p.im - q.im : ℝ)) := by
    have h1 : p + conj p = 2 * (p.re : ℂ) := by rw [add_conj]; push_cast; ring
    have h2 : q + conj q = 2 * (q.re : ℂ) := by rw [add_conj]; push_cast; ring
    have h3 : p - conj p = 2 * (p.im : ℂ) * I := by
      rw [sub_conj]; push_cast; ring
    have h4 : q - conj q = 2 * (q.im : ℂ) * I := by
      rw [sub_conj]; push_cast; ring
    push_cast
    linear_combination z * h1 + z * h2 - I * h3 + I * h4 -
      2 * (p.im - q.im) * I_sq
  have e2 : conj q * (z - I) + conj p * (z + I) -
      (p * (z - I) + q * (z + I)) =
      2 * I * ((-(p.im + q.im) : ℝ) * z + (p.re - q.re : ℝ)) := by
    have h1 : p + conj p = 2 * (p.re : ℂ) := by rw [add_conj]; push_cast; ring
    have h2 : q + conj q = 2 * (q.re : ℂ) := by rw [add_conj]; push_cast; ring
    have h3 : p - conj p = 2 * (p.im : ℂ) * I := by
      rw [sub_conj]; push_cast; ring
    have h4 : q - conj q = 2 * (q.im : ℂ) * I := by
      rw [sub_conj]; push_cast; ring
    push_cast
    linear_combination -z * h3 - z * h4 + I * h1 - I * h2
  have hI : (2 : ℂ) * I ≠ 0 := by simp
  rw [one_add_div hN, one_sub_div hN, mul_div_assoc',
    div_div_div_cancel_right₀ hN, e1, e2, moebius, mul_left_comm I 2,
    ← mul_assoc, mul_div_mul_left _ _ hI]

/-- **The motions of the half-plane** (§2.C): every holomorphic bijection of
the half-plane onto itself is a Möbius map with a real matrix of determinant
one. -/
theorem half_plane_motions {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f upper)
    (hb : BijOn f upper upper) :
    ∃ a b c d : ℝ, a * d - b * c = 1 ∧ ∀ z ∈ upper,
      f z = moebius a b c d z := by
  obtain ⟨C1, C2, -, -⟩ := cayley_map
  have hU : IsOpen upper := isOpen_lt continuous_const continuous_im
  -- the inverse of Cayley's map
  set k : ℂ → ℂ := fun w => I * (1 + w) / (1 - w) with hk
  have hkc : ∀ z ∈ upper, k (cayley z) = z := C2
  have hkm : MapsTo k (ball 0 1) upper := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := C1.surjOn hw
    rw [hkc z hz]
    exact hz
  have hck : ∀ w ∈ ball (0 : ℂ) 1, cayley (k w) = w := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := C1.surjOn hw
    rw [hkc z hz]
  have hcd : DifferentiableOn ℂ cayley upper := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    change DifferentiableAt ℂ (fun z => (z - I) / (z + I)) z
    refine DifferentiableAt.fun_div (by fun_prop) (by fun_prop) ?_
    intro h
    have := congrArg Complex.im h
    simp only [add_im, I_im, zero_im] at this
    linarith [show 0 < z.im from hz]
  have hkd : DifferentiableOn ℂ k (ball 0 1) := by
    intro w hw
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.fun_div (by fun_prop) (by fun_prop) ?_
    intro h
    have hw' := mem_ball_zero_iff.1 hw
    rw [← sub_eq_zero.1 h] at hw'
    simp at hw'
  -- the map seen in the disc is one of the motions of the disc
  obtain ⟨a, u, ha, hu, hF⟩ := disc_motions
    (f := fun w => cayley (f (k w)))
    ((hcd.comp hf hb.mapsTo).comp hkd hkm)
    ⟨fun w hw => C1.mapsTo (hb.mapsTo (hkm hw)), fun v hv w hw h => by
      have h1 := hb.injOn (hkm hv) (hkm hw)
        (C1.injOn (hb.mapsTo (hkm hv)) (hb.mapsTo (hkm hw)) h)
      rw [← hck v hv, h1, hck w hw],
      fun w hw => by
        obtain ⟨z, hz, h1⟩ := hb.surjOn (hkm hw)
        refine ⟨cayley z, C1.mapsTo hz, ?_⟩
        simp only [hkc z hz, h1, hck w hw]⟩
  -- a square root of `u`, and the matrix
  obtain ⟨p, hp⟩ := IsAlgClosed.exists_pow_nat_eq u two_pos
  have hpn : ‖p‖ = 1 := by
    have h1 : ‖p‖ ^ 2 = 1 := by rw [← norm_pow, hp, hu]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hpp : p * conj p = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hpn]; simp
  set q : ℂ := -a * p with hq
  have hq' : conj q = -conj a * conj p := by simp [hq]
  have hdet : (p.re + q.re) * (p.re - q.re) -
      (p.im - q.im) * (-(p.im + q.im)) = 1 - ‖a‖ ^ 2 := by
    have h1 : ‖p‖ ^ 2 = 1 := by rw [hpn]; norm_num
    have h2 : ‖q‖ ^ 2 = ‖a‖ ^ 2 := by
      rw [hq, norm_mul, norm_neg, hpn, mul_one]
    rw [← normSq_eq_norm_sq, normSq_apply] at h1 h2
    linear_combination h1 - h2
  have hs : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  set s := √(1 - ‖a‖ ^ 2) with hsdef
  have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hss : s ^ 2 = 1 - ‖a‖ ^ 2 := Real.sq_sqrt hs.le
  have hs0' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0
  refine ⟨(p.re + q.re) / s, (p.im - q.im) / s, -(p.im + q.im) / s,
    (p.re - q.re) / s, ?_, fun z hz => ?_⟩
  · rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, ← sq, hss, hdet,
      div_self hs.ne']
  · have hz' : cayley z ∈ ball (0 : ℂ) 1 := C1.mapsTo hz
    have h1 := hF _ hz'
    simp only [hkc z hz] at h1
    have h2 := hkc (f z) (hb.mapsTo hz)
    rw [h1] at h2
    have hzi : z + I ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp only [add_im, I_im, zero_im] at this
      linarith [show 0 < z.im from hz]
    -- the value in the disc as a quotient
    have ht := turn_ne ha (mem_ball_zero_iff.1 hz').le
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hpn
    set M := p * (z - I) + q * (z + I) with hM
    set N := conj q * (z - I) + conj p * (z + I) with hN
    have eN : N = conj p * ((1 - conj a * cayley z) * (z + I)) := by
      have : cayley z * (z + I) = z - I := div_mul_cancel₀ _ hzi
      rw [hN, hq']
      linear_combination (conj p * conj a) * this
    have hN0 : N ≠ 0 := by
      rw [eN]
      exact mul_ne_zero ((map_ne_zero _).2 hp0) (mul_ne_zero ht hzi)
    have hW : u * turn a (cayley z) = M / N := by
      rw [eq_div_iff hN0, eN, turn, ← hp]
      have h3 : (cayley z - a) / (1 - conj a * cayley z) *
          (1 - conj a * cayley z) = cayley z - a := div_mul_cancel₀ _ ht
      have h4 : cayley z * (z + I) = z - I := div_mul_cancel₀ _ hzi
      rw [hM, hq]
      linear_combination (p ^ 2 * conj p * (z + I)) * h3 +
        (p * (cayley z - a) * (z + I)) * hpp + p * h4
    have h3 : k (M / N) = moebius (p.re + q.re : ℝ) (p.im - q.im : ℝ)
        (-(p.im + q.im) : ℝ) (p.re - q.re : ℝ) z := disc_matrix hN0
    rw [← h2, hW, h3, ofReal_div, ofReal_div, ofReal_div, ofReal_div,
      moebius_scale hs0']

/-- **At most one map of Riemann** (§5.A): two conformal bijections of `U`
onto the disc that take `a` to `0` differ by a rotation. If both derivatives
at `a` are positive real numbers, the two maps are equal. -/
theorem riemann_unique {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} {a : ℂ}
    (ha : a ∈ U) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hfb : BijOn f U (ball 0 1)) (hgb : BijOn g U (ball 0 1))
    (hfa : f a = 0) (hga : g a = 0) :
    (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ U, g z = u * f z) ∧
    ((∃ r : ℝ, 0 < r ∧ deriv f a = r) → (∃ r : ℝ, 0 < r ∧ deriv g a = r) →
      EqOn f g U) := by
  set k := Function.invFunOn f U with hk
  have hkf : ∀ z ∈ U, k (f z) = z := hfb.injOn.leftInvOn_invFunOn
  have hkd : DifferentiableOn ℂ k (ball 0 1) := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hfb.surjOn hw
    exact ((inverse_holomorphic hU hf hkf).2 z
      hz).differentiableAt.differentiableWithinAt
  have hkm : MapsTo k (ball 0 1) U := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := hfb.surjOn hw
    rwa [hkf z hz]
  have hkb : BijOn k (ball 0 1) U :=
    ⟨hkm, fun v hv w hw h => by
      obtain ⟨x, hx, rfl⟩ := hfb.surjOn hv
      obtain ⟨y, hy, rfl⟩ := hfb.surjOn hw
      rw [hkf x hx, hkf y hy] at h
      rw [h], fun z hz => ⟨f z, hfb.mapsTo hz, hkf z hz⟩⟩
  obtain ⟨b, u, hb, hu, h1⟩ := disc_motions (f := g ∘ k)
    (hg.comp hkd hkm) (hgb.comp hkb)
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have h2 := h1 0 (mem_ball_self one_pos)
  rw [Function.comp_apply, ← hfa, hkf a ha, hga, hfa] at h2
  have hb0 : b = 0 := by
    have : turn b 0 = 0 := by simpa [hu0] using h2.symm
    simpa [turn] using this
  have h3 : ∀ z ∈ U, g z = u * f z := by
    intro z hz
    have h4 := h1 (f z) (hfb.mapsTo hz)
    rw [Function.comp_apply, hkf z hz, hb0] at h4
    simpa [turn] using h4
  refine ⟨⟨u, hu, h3⟩, ?_⟩
  rintro ⟨r, hr, hr'⟩ ⟨s, hs, hs'⟩
  have h5 : deriv g a = u * deriv f a := by
    have h6 : g =ᶠ[𝓝 a] fun z => u * f z := by
      filter_upwards [hU.mem_nhds ha] with z hz using h3 z hz
    rw [h6.deriv_eq, deriv_const_mul _ (hf.differentiableAt
      (hU.mem_nhds ha))]
  rw [hr', hs'] at h5
  have h7 : u = ((s / r : ℝ) : ℂ) := by
    have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    push_cast
    rw [eq_div_iff this, h5]
  have h8 : s / r = 1 := by
    rw [h7, norm_real, Real.norm_of_nonneg (div_pos hs hr).le] at hu
    exact hu
  intro z hz
  rw [h3 z hz, h7, h8]
  simp

/-! ## Joukowski's map -/

/-- Joukowski's map. -/
noncomputable def joukowski (z : ℂ) : ℂ := z + 1 / z

/-- **Circles become ellipses** (§3.A): the point `Re^{iθ}` goes to
`((R + 1/R) cos θ, (R - 1/R) sin θ)`, on the ellipse with these half-axes and
the foci `±2`; the unit circle goes to the segment from `-2` to `2`. -/
theorem joukowski_ellipse {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    joukowski (R * exp (θ * I)) =
        ((R + 1 / R) * Real.cos θ : ℝ) + ((R - 1 / R) * Real.sin θ : ℝ) * I ∧
      (R + 1 / R) ^ 2 - (R - 1 / R) ^ 2 = 2 ^ 2 ∧
      joukowski (exp (θ * I)) = (2 * Real.cos θ : ℝ) := by
  have key : ∀ r : ℝ, 0 < r → joukowski (r * exp (θ * I)) =
      ((r + 1 / r) * Real.cos θ : ℝ) +
        ((r - 1 / r) * Real.sin θ : ℝ) * I := by
    intro r hr
    have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have h1 : 1 / (r * exp (θ * I)) = 1 / r * exp (-θ * I) := by
      rw [neg_mul, exp_neg]
      field_simp
    rw [joukowski, h1, exp_mul_I, exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  refine ⟨key R hR, by field_simp; ring, ?_⟩
  have h := key 1 one_pos
  rw [ofReal_one, one_mul] at h
  rw [h]
  norm_num

/-- **Worked example** (§3.A): the circle `|z| = 2` becomes the ellipse with
the half-axes `5/2` and `3/2` and the foci `±2`. -/
theorem ellipse_two (θ : ℝ) :
    joukowski (2 * exp (θ * I)) =
        (5 / 2 * Real.cos θ : ℝ) + (3 / 2 * Real.sin θ : ℝ) * I ∧
      (5 / 2 : ℝ) ^ 2 - (3 / 2) ^ 2 = 2 ^ 2 := by
  refine ⟨?_, by norm_num⟩
  have h := (joukowski_ellipse (R := 2) (by norm_num) θ).1
  norm_num at h ⊢
  exact h

/-- **The derivative of Joukowski's map** (§3.A) is `1 - 1/z²`: it is zero
only at `1` and `-1`. -/
theorem joukowski_deriv {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt joukowski (1 - 1 / z ^ 2) z ∧
      (1 - 1 / z ^ 2 = 0 ↔ z = 1 ∨ z = -1) := by
  constructor
  · have h := (hasDerivAt_id' z).fun_add
      ((hasDerivAt_const z (1 : ℂ)).fun_div (hasDerivAt_id' z) hz)
    refine h.congr_deriv ?_
    ring
  · rw [sub_eq_zero, eq_div_iff (pow_ne_zero 2 hz), one_mul]
    constructor
    · intro h
      have h1 : (z - 1) * (z + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact Or.inl (sub_eq_zero.1 h2)
      · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
    · rintro (rfl | rfl) <;> norm_num

/-- **Two points for one** (§3.A): `z` and `1/z` have the same image, and no
other point has it. -/
theorem joukowski_two {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    joukowski z = joukowski w ↔ z = w ∨ z * w = 1 := by
  rw [← sub_eq_zero]
  have h : joukowski z - joukowski w = (z - w) * (z * w - 1) / (z * w) := by
    rw [joukowski, joukowski]
    field_simp
    ring
  rw [h, div_eq_zero_iff, or_iff_left (mul_ne_zero hz hw), mul_eq_zero,
    sub_eq_zero, sub_eq_zero]

/-- **The outside of a circle and the outside of a segment** (§3.A):
Joukowski's map is a bijection from `|z| > 1` onto the plane without the
segment from `-2` to `2`. -/
theorem joukowski_outside :
    BijOn joukowski {z | 1 < ‖z‖} {w | ¬(w.im = 0 ∧ |w.re| ≤ 2)} := by
  have h0 : ∀ z : ℂ, 1 < ‖z‖ → z ≠ 0 := by
    rintro z hz rfl
    norm_num at hz
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩
  · -- a point of the segment is the image of two points of the unit circle
    rintro ⟨h1, h2⟩
    have hz1 : 1 < ‖z‖ := hz
    set t := (joukowski z).re / 2 with ht
    have ht1 : |t| ≤ 1 := by
      rw [ht, abs_div, abs_two]
      linarith
    obtain ⟨h3, h4⟩ := abs_le.1 ht1
    have h5 := (joukowski_ellipse one_pos (Real.arccos t)).2.2
    rw [Real.cos_arccos h3 h4] at h5
    have h6 : joukowski z = joukowski (exp (Real.arccos t * I)) := by
      rw [h5]
      apply Complex.ext
      · simp [ht]
        ring
      · simpa using h1
    rcases (joukowski_two (h0 z hz) (exp_ne_zero _)).1 h6 with h7 | h7
    · rw [h7, norm_exp_ofReal_mul_I] at hz1
      exact lt_irrefl _ hz1
    · have h8 := congrArg norm h7
      rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_one] at h8
      exact hz1.ne' h8
  · rcases (joukowski_two (h0 z hz) (h0 w hw)).1 h with h1 | h1
    · exact h1
    · have h2 := congrArg norm h1
      rw [norm_mul, norm_one] at h2
      have hz1 : 1 < ‖z‖ := hz
      have hw1 : 1 < ‖w‖ := hw
      nlinarith
  · -- the two solutions of `z² - wz + 1 = 0`
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w ^ 2 - 4) two_pos
    have h1 : (w + s) / 2 * ((w - s) / 2) = 1 := by
      linear_combination -hs / 4
    have key : ∀ z z' : ℂ, z * z' = 1 → z + z' = w → 1 < ‖z‖ →
        ∃ x ∈ {z : ℂ | 1 < ‖z‖}, joukowski x = w := by
      intro z z' hzz hsum hz
      refine ⟨z, hz, ?_⟩
      rw [joukowski, ← hsum, ← hzz, mul_div_cancel_left₀ _ (h0 z hz)]
    rcases lt_trichotomy ‖(w + s) / 2‖ 1 with h2 | h2 | h2
    · refine key _ _ (by rw [mul_comm]; exact h1) (by ring) ?_
      have h3 := congrArg norm h1
      rw [norm_mul, norm_one] at h3
      by_contra h4
      nlinarith [norm_nonneg ((w + s) / 2), norm_nonneg ((w - s) / 2),
        not_lt.1 h4]
    · -- both on the unit circle: then `w` is in the segment
      exfalso
      apply hw
      set z := (w + s) / 2 with hz
      have h3 : (w - s) / 2 = conj z := by
        have h4 : z * conj z = 1 := by
          rw [mul_conj, normSq_eq_norm_sq, h2]; simp
        have h5 : z ≠ 0 := by
          intro h
          rw [h, norm_zero] at h2
          exact zero_ne_one h2
        exact mul_left_cancel₀ h5 (h1.trans h4.symm)
      have h4 : w = z + conj z := by rw [← h3]; ring
      rw [h4]
      have h5 : |z.re| ≤ 1 := (abs_re_le_norm z).trans h2.le
      constructor
      · simp
      · simp only [add_re, conj_re]
        rw [← two_mul, abs_mul, abs_two]
        linarith
    · exact key _ _ h1 (by ring) h2

/-- **The square inside Joukowski's map** (§3.B):
`(w - 2)/(w + 2) = ((z - 1)/(z + 1))²`. -/
theorem joukowski_square {z : ℂ} (hz : z ≠ 0) (hz1 : z ≠ -1) :
    (joukowski z - 2) / (joukowski z + 2) = ((z - 1) / (z + 1)) ^ 2 := by
  have h1 : z + 1 ≠ 0 := fun h => hz1 (eq_neg_of_add_eq_zero_left h)
  have h2 : joukowski z - 2 = (z - 1) ^ 2 / z := by
    rw [joukowski]; field_simp; ring
  have h3 : joukowski z + 2 = (z + 1) ^ 2 / z := by
    rw [joukowski]; field_simp; ring
  rw [h2, h3, div_div_div_cancel_right₀ hz, div_pow]

/-- **The sharp edge** (§3.B): let a curve pass through `1` with the velocity
`v`. Its image leaves the point `2` in the direction `v²` on both sides, so
the smooth curve folds into an edge with the angle `0`. -/
theorem sharp_edge {γ : ℝ → ℂ} {v : ℂ} (h1 : γ 0 = 1)
    (hγ : HasDerivAt γ v 0) :
    Tendsto (fun t : ℝ => (joukowski (γ t) - 2) / (t : ℂ) ^ 2) (𝓝[≠] 0)
      (𝓝 (v ^ 2)) := by
  have h2 : Tendsto (fun t : ℝ => (γ t - 1) / t) (𝓝[≠] 0) (𝓝 v) := by
    have := hγ.tendsto_slope_zero
    refine this.congr fun t => ?_
    rw [zero_add, h1, real_smul, ofReal_inv, div_eq_inv_mul]
  have h3 : Tendsto γ (𝓝[≠] 0) (𝓝 1) := by
    rw [← h1]
    exact hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h4 := (h2.pow 2).div h3 one_ne_zero
  rw [div_one] at h4
  refine h4.congr' ?_
  filter_upwards [h3.eventually_ne one_ne_zero, self_mem_nhdsWithin] with t ht
    ht0
  have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 from ht0)
  have h5 : joukowski (γ t) - 2 = (γ t - 1) ^ 2 / γ t := by
    rw [joukowski]; field_simp; ring
  simp only [Pi.div_apply]
  rw [h5]
  field_simp

/-- **The flow around the wing** (§3.B): on the circle `|ζ| = R` the
imaginary part of `ζ + R²/ζ + iγ log ζ` is the constant `γ log R`, so the
circle is a line of the flow for every strength `γ` of the whirl. -/
theorem flow_line {ζ : ℂ} {R : ℝ} (hR : 0 < R) (hζ : ‖ζ‖ = R) (γ : ℝ) :
    (ζ + (R : ℂ) ^ 2 / ζ + I * γ * log ζ).im = γ * Real.log R := by
  have h0 : ζ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hζ
    exact hR.ne hζ
  have h1 : (R : ℂ) ^ 2 = ζ * conj ζ := by
    rw [mul_conj, normSq_eq_norm_sq, hζ]
    push_cast
    rfl
  rw [h1, mul_div_cancel_left₀ _ h0, mul_assoc]
  simp [log_re, hζ]

/-- **Kutta's rule** (§3.B): the velocity of this flow at the point `ζ` of the
circle is zero exactly for `γ = -2 Im ζ`. -/
theorem edge_rule {ζ : ℂ} (hζ : ζ ≠ 0) (γ : ℝ) :
    1 - ((‖ζ‖ ^ 2 : ℝ) : ℂ) / ζ ^ 2 + I * γ / ζ = 0 ↔ γ = -2 * ζ.im := by
  have h1 : ((‖ζ‖ ^ 2 : ℝ) : ℂ) = ζ * conj ζ := by
    rw [mul_conj, normSq_eq_norm_sq]
  have h2 : 1 - ((‖ζ‖ ^ 2 : ℝ) : ℂ) / ζ ^ 2 + I * γ / ζ =
      I * ((2 * ζ.im + γ : ℝ) : ℂ) / ζ := by
    have h3 : ζ - conj ζ = 2 * (ζ.im : ℂ) * I := by
      rw [sub_conj]; push_cast; ring
    rw [h1, eq_div_iff hζ]
    field_simp
    push_cast
    linear_combination h3
  rw [h2, div_eq_zero_iff, or_iff_left hζ, mul_eq_zero,
    or_iff_right I_ne_zero, ofReal_eq_zero]
  constructor <;> intro h <;> linarith

/-- **Worked example** (§3.B): for `c = (-1 + i)/10` the circle about `c`
through `1` has the radius `√1.22`, it contains `-1`, and the whirl of Kutta's
rule is `1/5`. For a real `c` that whirl is `0`. -/
theorem wing_numbers :
    ‖1 - (-1 + I) / 10‖ ^ 2 = 1.22 ∧ (1.1045 < √1.22 ∧ √1.22 < 1.1055) ∧
    ‖-1 - (-1 + I) / 10‖ < ‖1 - (-1 + I) / 10‖ ∧
    -2 * (1 - (-1 + I) / 10).im = 1 / 5 ∧
    ∀ c : ℝ, -2 * (1 - (c : ℂ)).im = 0 := by
  have h1 : ‖1 - (-1 + I) / 10‖ ^ 2 = 1.22 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have h2 : ‖-1 - (-1 + I) / 10‖ ^ 2 = 0.82 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply]
  refine ⟨h1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [h1, h2]
    norm_num
  · norm_num [Complex.div_im, Complex.normSq_apply]
  · intro c
    simp

/-- **The field at the edge of a charged ribbon** (§3.C). Outside the segment
the potential is `log|z|`, `w = z + 1/z`; the function `log z` has the
derivative `1/(z - 1/z)` with respect to `w`, and `(z - 1/z)² = w² - 4`. So
the strength of the field at `w` is `1/√|w² - 4|`. -/
theorem ribbon_field {z : ℂ} (hz : 1 < ‖z‖) :
    (z - 1 / z) ^ 2 = joukowski z ^ 2 - 4 ∧
    (1 - 1 / z ^ 2) * (1 / (z - 1 / z)) = 1 / z ∧
    ‖1 / (z - 1 / z)‖ = 1 / √‖joukowski z ^ 2 - 4‖ := by
  have h0 : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have h1 : (z - 1 / z) ^ 2 = joukowski z ^ 2 - 4 := by
    rw [joukowski]; field_simp; ring
  have h2 : z - 1 / z ≠ 0 := by
    intro h
    have h3 : z ^ 2 = 1 := by
      field_simp at h
      linear_combination h
    have h4 := congrArg norm h3
    rw [norm_pow, norm_one] at h4
    nlinarith
  refine ⟨h1, ?_, ?_⟩
  · have h3 : 1 - 1 / z ^ 2 = (z - 1 / z) / z := by field_simp
    rw [h3, div_mul_div_comm, mul_one, mul_comm z, ← div_div, div_self h2]
  · rw [norm_div, norm_one, ← h1, norm_pow, Real.sqrt_sq (norm_nonneg _)]

/-! ## Counting zeros: Rouché's theorem -/

/-- The number of the zeros of `f` in the disc `|z - c| < R`, each counted
with its order. -/
noncomputable def zeros (f : ℂ → ℂ) (c : ℂ) (R : ℝ) : ℕ :=
  ∑ᶠ z ∈ ball c R, analyticOrderNatAt f z

/-- A function holomorphic near a closed disc and without zeros on the rim is
not locally zero anywhere in the disc. -/
theorem not_flat {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (h0 : ∀ z ∈ sphere c R, f z ≠ 0) {a : ℂ} (ha : a ∈ closedBall c R) :
    ∀ᶠ z in 𝓝[≠] a, f z ≠ 0 := by
  by_contra h
  have h1 : ∃ᶠ z in 𝓝[≠] a, f z = 0 := by
    rw [Filter.not_eventually] at h
    exact h.mono fun z hz => not_not.1 hz
  have h2 := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_closedBall c R).isPreconnected ha h1
  obtain ⟨z, hz⟩ : (sphere c R).Nonempty :=
    NormedSpace.sphere_nonempty.2 hR.le
  exact h0 z hz (h2 (sphere_subset_closedBall hz))

/-- The zeros in the closed disc are finitely many. -/
theorem zeros_finite {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (h0 : ∀ z ∈ sphere c R, f z ≠ 0) :
    {z | z ∈ closedBall c R ∧ f z = 0}.Finite := by
  by_contra h
  obtain ⟨a, ha, h1⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h
    (isCompact_closedBall c R) (fun z hz => hz.1)
  have h2 := not_flat hR hf h0 ha
  rw [accPt_iff_frequently_nhdsNE] at h1
  obtain ⟨z, h3, h4⟩ := (h1.and_eventually h2).exists
  exact h4 h3.2

/-- **The argument principle for a disc** (§4.A): the integral of `f'/f` over
the rim counts the zeros inside. First for a finite set that contains the
zeros. -/
theorem zeros_integral_aux {c : ℂ} {R : ℝ} (hR : 0 < R) (s : Finset ℂ) :
    ∀ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall c R) →
      (∀ z ∈ sphere c R, f z ≠ 0) → (∀ a ∈ s, a ∈ ball c R) →
      (∀ z ∈ closedBall c R, f z = 0 → z ∈ s) →
      ∮ z in C(c, R), deriv f z / f z =
        2 * π * I * ∑ a ∈ s, analyticOrderNatAt f a := by
  induction s using Finset.induction_on with
  | empty =>
    intro f hf _ _ h1
    simp only [Finset.sum_empty, Nat.cast_zero, mul_zero]
    have h2 : AnalyticOnNhd ℂ (fun z => deriv f z / f z)
        (closedBall c R) := fun z hz =>
      (hf z hz).deriv.div (hf z hz) fun h => by simpa using h1 z hz h
    exact IntroCauchy.cauchy_disc hR.le h2.continuousOn
      fun z hz => (h2 z (ball_subset_closedBall hz)
        ).differentiableAt.differentiableWithinAt
  | insert a s has ih =>
    intro f hf h0 hs h1
    have ha : a ∈ ball c R := hs a (Finset.mem_insert_self a s)
    have ha' : a ∈ closedBall c R := ball_subset_closedBall ha
    have hfa := hf a ha'
    have ht : analyticOrderAt f a ≠ ⊤ := by
      intro h
      rw [analyticOrderAt_eq_top] at h
      obtain ⟨z, h2, h3⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
        (not_flat hR hf h0 ha')).exists
      exact h3 h2
    -- divide by the zero at `a`
    obtain ⟨h, hh, hh0, hfh⟩ := hfa.analyticOrderAt_ne_top.1 ht
    simp only [smul_eq_mul] at hfh
    set n := analyticOrderNatAt f a with hn
    set g : ℂ → ℂ := fun z => if z = a then h a else f z / (z - a) ^ n with hg
    have hga : g =ᶠ[𝓝 a] h := by
      filter_upwards [hfh] with z hz
      simp only [hg]
      split_ifs with hza
      · rw [hza]
      · rw [hz, mul_div_cancel_left₀ _ (pow_ne_zero n (sub_ne_zero.2 hza))]
    have hgne : ∀ b, b ≠ a → g =ᶠ[𝓝 b] fun z => f z / (z - a) ^ n := by
      intro b hb
      filter_upwards [isOpen_ne.mem_nhds hb] with z hz
      simp only [hg, ite_eq_right hz]
    have hfg : ∀ b, b ≠ a → f =ᶠ[𝓝 b] fun z => (z - a) ^ n * g z := by
      intro b hb
      filter_upwards [isOpen_ne.mem_nhds hb] with z hz
      simp only [hg, ite_eq_right hz]
      rw [mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.2 hz))]
    have hgan : AnalyticOnNhd ℂ g (closedBall c R) := by
      intro b hb
      rcases eq_or_ne b a with rfl | hba
      · exact hh.congr hga.symm
      · refine AnalyticAt.congr ?_ (hgne b hba).symm
        exact (hf b hb).div ((analyticAt_id.sub analyticAt_const).pow n)
          (pow_ne_zero n (sub_ne_zero.2 hba))
    have hne : ∀ z ∈ sphere c R, z ≠ a := by
      rintro z hz rfl
      exact (mem_ball.1 ha).ne (mem_sphere.1 hz)
    have hg0 : ∀ z ∈ sphere c R, g z ≠ 0 := by
      intro z hz
      rw [(hgne z (hne z hz)).self_of_nhds]
      exact div_ne_zero (h0 z hz) (pow_ne_zero n (sub_ne_zero.2 (hne z hz)))
    have ih' := ih g hgan hg0 (fun b hb => hs b (Finset.mem_insert_of_mem hb))
      (fun z hz hgz => by
        have hza : z ≠ a := by
          rintro rfl
          rw [hga.self_of_nhds] at hgz
          exact hh0 hgz
        rw [(hgne z hza).self_of_nhds, div_eq_zero_iff, or_iff_left
          (pow_ne_zero n (sub_ne_zero.2 hza))] at hgz
        exact (Finset.mem_insert.1 (h1 z hz hgz)).resolve_left hza)
    -- the orders at the other points do not change
    have hord : ∀ b ∈ s, analyticOrderNatAt g b = analyticOrderNatAt f b := by
      intro b hb
      have hba : b ≠ a := by
        rintro rfl
        exact has hb
      have hb' := ball_subset_closedBall
        (hs b (Finset.mem_insert_of_mem hb))
      have h2 : AnalyticAt ℂ (fun z : ℂ => (z - a) ^ n) b :=
        (analyticAt_id.sub analyticAt_const).pow n
      have h3 : analyticOrderAt (fun z : ℂ => (z - a) ^ n) b = 0 :=
        h2.analyticOrderAt_eq_zero.2 (pow_ne_zero n (sub_ne_zero.2 hba))
      rw [analyticOrderNatAt, analyticOrderNatAt,
        analyticOrderAt_congr (hfg b hba),
        show (fun z => (z - a) ^ n * g z) =
          (fun z => (z - a) ^ n) * g from rfl,
        analyticOrderAt_mul h2 (hgan b hb'), h3, zero_add]
    rw [Finset.sum_insert has, ← hn, ← Finset.sum_congr rfl hord]
    -- the logarithmic derivative is a sum
    have hsum : ∮ z in C(c, R), deriv f z / f z =
        ∮ z in C(c, R), (n * (z - a)⁻¹ + deriv g z / g z) := by
      refine circleIntegral.integral_congr hR.le fun z hz => ?_
      have hza := hne z hz
      have h2 : HasDerivAt (fun w => (w - a) ^ n * g w)
          (n * (z - a) ^ (n - 1) * g z + (z - a) ^ n * deriv g z) z := by
        have h3 := (((hasDerivAt_id' z).sub_const a).fun_pow n).fun_mul
          (hgan z (sphere_subset_closedBall hz)).differentiableAt.hasDerivAt
        simpa using h3
      have h4 : deriv f z =
          n * (z - a) ^ (n - 1) * g z + (z - a) ^ n * deriv g z := by
        rw [(hfg z hza).deriv_eq, h2.deriv]
      have hz0 : z - a ≠ 0 := sub_ne_zero.2 hza
      have hgz := hg0 z hz
      rw [h4, (hfg z hza).self_of_nhds]
      rcases Nat.eq_zero_or_pos n with h5 | h5
      · rw [h5]; simp
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h5.ne'
        rw [hm]
        simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
        field_simp
    have hi1 : CircleIntegrable (fun z => (n : ℂ) * (z - a)⁻¹) c R := by
      refine ContinuousOn.circleIntegrable hR.le ?_
      refine continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop) ?_)
      exact fun z hz => sub_ne_zero.2 (hne z hz)
    have hi2 : CircleIntegrable (fun z => deriv g z / g z) c R := by
      refine ContinuousOn.circleIntegrable hR.le fun z hz => ?_
      have h2 := hgan z (sphere_subset_closedBall hz)
      exact (h2.deriv.div h2 (hg0 z hz)).continuousAt.continuousWithinAt
    rw [hsum, circleIntegral.integral_add hi1 hi2, ih',
      circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_inv_of_mem_ball ha]
    push_cast
    ring

/-- The number of zeros as a finite sum. -/
theorem zeros_eq_sum {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (s : Finset ℂ)
    (hs : ∀ a ∈ s, a ∈ ball c R)
    (h1 : ∀ z ∈ ball c R, f z = 0 → z ∈ s) :
    zeros f c R = ∑ a ∈ s, analyticOrderNatAt f a := by
  refine finsum_mem_eq_sum_of_subset _ ?_ fun a ha => hs a ha
  rintro z ⟨hz, hz'⟩
  exact h1 z hz (apply_eq_zero_of_analyticOrderNatAt_ne_zero hz')

/-- **The argument principle for a disc** (§4.A): if `f` is holomorphic near
the closed disc and not zero on the rim, the integral of `f'/f` over the rim
is `2πi` times the number of the zeros inside. -/
theorem zeros_integral {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (h0 : ∀ z ∈ sphere c R, f z ≠ 0) :
    ∮ z in C(c, R), deriv f z / f z = 2 * π * I * zeros f c R := by
  have hfin := zeros_finite hR hf h0
  have hs : ∀ a ∈ hfin.toFinset, a ∈ ball c R := by
    intro a ha
    obtain ⟨h1, h2⟩ := (Set.Finite.mem_toFinset hfin).1 ha
    rw [← ball_union_sphere] at h1
    exact h1.resolve_right fun h => h0 a h h2
  have h1 : ∀ z ∈ closedBall c R, f z = 0 → z ∈ hfin.toFinset :=
    fun z hz hz' => (Set.Finite.mem_toFinset hfin).2 ⟨hz, hz'⟩
  rw [zeros_eq_sum _ hs fun z hz => h1 z (ball_subset_closedBall hz)]
  exact zeros_integral_aux hR _ f hf h0 hs h1

/-- Different zeros are counted separately: a finite set of zeros has at most
as many points as `zeros` counts. -/
theorem card_le_zeros {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (h0 : ∀ z ∈ sphere c R, f z ≠ 0) (t : Finset ℂ)
    (ht : ∀ a ∈ t, a ∈ ball c R ∧ f a = 0) : t.card ≤ zeros f c R := by
  have hfin := zeros_finite hR hf h0
  have hs : ∀ a ∈ hfin.toFinset, a ∈ ball c R := by
    intro a ha
    obtain ⟨h1, h2⟩ := (Set.Finite.mem_toFinset hfin).1 ha
    rw [← ball_union_sphere] at h1
    exact h1.resolve_right fun h => h0 a h h2
  rw [zeros_eq_sum _ hs fun z hz hz' => (Set.Finite.mem_toFinset hfin).2
    ⟨ball_subset_closedBall hz, hz'⟩]
  have hsub : t ⊆ hfin.toFinset := fun a ha =>
    (Set.Finite.mem_toFinset hfin).2
      ⟨ball_subset_closedBall (ht a ha).1, (ht a ha).2⟩
  calc t.card = ∑ a ∈ t, 1 := by simp
    _ ≤ ∑ a ∈ t, analyticOrderNatAt f a := by
      refine Finset.sum_le_sum fun a ha => Nat.one_le_iff_ne_zero.2 ?_
      have ha' := ball_subset_closedBall (ht a ha).1
      refine (analyticOrderNatAt_pos.2 ⟨hf a ha', (ht a ha).2, ?_⟩).ne'
      intro h
      obtain ⟨z, h2, h3⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
        (not_flat hR hf h0 ha')).exists
      exact h3 h2
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

/-- **Rouché's theorem** (§4.B): let `f` and `g` be holomorphic near the
closed disc and `|f - g| < |g|` on the rim. Then they have the same number of
zeros in the disc. -/
theorem rouche {f g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hg : AnalyticOnNhd ℂ g (closedBall c R))
    (h : ∀ z ∈ sphere c R, ‖f z - g z‖ < ‖g z‖) :
    zeros f c R = zeros g c R := by
  have g0 : ∀ z ∈ sphere c R, g z ≠ 0 := fun z hz =>
    norm_pos_iff.1 ((norm_nonneg _).trans_lt (h z hz))
  have f0 : ∀ z ∈ sphere c R, f z ≠ 0 := by
    intro z hz h1
    have := h z hz
    rw [h1, zero_sub, norm_neg] at this
    exact lt_irrefl _ this
  -- the quotient `f/g` stays in the disc `|w - 1| < 1`, so it has a logarithm
  set U : Set ℂ := {z | AnalyticAt ℂ f z ∧ AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
    f z / g z ∈ slitPlane} with hU
  have hin : ∀ z ∈ sphere c R, z ∈ U := by
    intro z hz
    have hz' := sphere_subset_closedBall hz
    refine ⟨hf z hz', hg z hz', g0 z hz, ?_⟩
    have h1 : f z / g z = 1 + (f z - g z) / g z := by
      field_simp [g0 z hz]
      ring
    rw [h1]
    refine mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one (norm_pos_iff.2 (g0 z hz))]
    exact h z hz
  have hprim : ∀ z ∈ U, HasDerivAt (fun w => log (f w / g w))
      (deriv f z / f z - deriv g z / g z) z := by
    rintro z ⟨h1, h2, h3, h4⟩
    have h5 := (h1.differentiableAt.hasDerivAt.fun_div
      h2.differentiableAt.hasDerivAt h3).clog h4
    refine h5.congr_deriv ?_
    have h6 : f z ≠ 0 := by
      intro h7
      rw [h7, zero_div] at h4
      exact zero_notMem_slitPlane h4
    field_simp
  have hq : ∀ k : ℂ → ℂ, AnalyticOnNhd ℂ k (closedBall c R) →
      (∀ z ∈ sphere c R, k z ≠ 0) →
      ContinuousOn (fun z => deriv k z / k z) (sphere c R) := by
    intro k hk k0 z hz
    have h2 := hk z (sphere_subset_closedBall hz)
    exact (h2.deriv.div h2 (k0 z hz)).continuousAt.continuousWithinAt
  have hcf := hq f hf f0
  have hcg := hq g hg g0
  have hmem : ∀ t : ℝ, circleMap c R t ∈ sphere c R := fun t =>
    circleMap_mem_sphere c hR.le t
  have hzero : ∮ z in C(c, R), (deriv f z / f z - deriv g z / g z) = 0 := by
    rw [IntroCauchy.circle_is_path]
    refine IntroCauchy.closed_path hprim (s := ∅) countable_empty
      (continuous_circleMap c R).continuousOn
      (fun t _ => (hasDerivAt_circleMap c R t).differentiableAt)
      (fun t _ => hin _ (hmem t)) ?_ ?_
    · refine Continuous.intervalIntegrable ?_ _ _
      have h1 : Continuous fun t : ℝ =>
          deriv f (circleMap c R t) / f (circleMap c R t) -
            deriv g (circleMap c R t) / g (circleMap c R t) :=
        (hcf.sub hcg).comp_continuous (continuous_circleMap c R) hmem
      refine h1.mul ?_
      rw [show deriv (circleMap c R) = fun t => circleMap 0 R t * I from
        funext fun t => deriv_circleMap c R t]
      exact (continuous_circleMap 0 R).mul continuous_const
    · simp [circleMap]
  rw [circleIntegral.integral_sub (hcf.circleIntegrable hR.le)
    (hcg.circleIntegrable hR.le), zeros_integral hR hf f0,
    zeros_integral hR hg g0, ← mul_sub, mul_eq_zero,
    or_iff_right two_pi_I_ne_zero, sub_eq_zero] at hzero
  exact_mod_cast hzero

/-- The function `kzⁿ`, `k ≠ 0`, has `n` zeros in every disc about `0`. -/
theorem zeros_power {k : ℂ} (hk : k ≠ 0) (n : ℕ) {R : ℝ} (hR : 0 < R) :
    zeros (fun z => k * z ^ n) 0 R = n := by
  have hf : AnalyticOnNhd ℂ (fun z : ℂ => k * z ^ n) (closedBall 0 R) :=
    fun z _ => analyticAt_const.mul (analyticAt_id.pow n)
  have hz : ∀ z ∈ sphere (0 : ℂ) R, z ≠ 0 := by
    rintro z hz rfl
    exact hR.ne (by simpa using hz)
  have h1 := zeros_integral hR hf fun z h =>
    mul_ne_zero hk (pow_ne_zero n (hz z h))
  have h2 : ∮ z in C(0, R), deriv (fun z : ℂ => k * z ^ n) z / (k * z ^ n) =
      ∮ z in C(0, R), (n : ℂ) * (z - 0)⁻¹ := by
    refine circleIntegral.integral_congr hR.le fun z h => ?_
    have h0 := hz z h
    have h3 : deriv (fun z : ℂ => k * z ^ n) z = k * (n * z ^ (n - 1)) := by
      rw [deriv_const_mul _ (differentiableAt_pow n), deriv_pow_field]
    simp only [sub_zero]
    rw [h3]
    rcases Nat.eq_zero_or_pos n with h5 | h5
    · rw [h5]; simp
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h5.ne'
      rw [hm]
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
      field_simp
  rw [h2, circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hR),
    mul_comm] at h1
  have h3 := mul_left_cancel₀ two_pi_I_ne_zero h1
  exact_mod_cast h3.symm

/-- **Worked example** (§4.B): `z⁵ + 3z + 1` has one zero in `|z| < 1` and all
five in `|z| < 2`; the first is real and lies between `-0.34` and `-0.33`. -/
theorem quintic_zeros :
    zeros (fun z => z ^ 5 + 3 * z + 1) 0 1 = 1 ∧
    zeros (fun z => z ^ 5 + 3 * z + 1) 0 2 = 5 ∧
    ∃ x : ℝ, -0.34 < x ∧ x < -0.33 ∧
      ∀ z : ℂ, ‖z‖ < 1 → (z ^ 5 + 3 * z + 1 = 0 ↔ z = x) := by
  have hf : ∀ R : ℝ, AnalyticOnNhd ℂ (fun z : ℂ => z ^ 5 + 3 * z + 1)
      (closedBall 0 R) := fun R z _ => by fun_prop
  have hr1 : ∀ z ∈ sphere (0 : ℂ) 1,
      ‖(z ^ 5 + 3 * z + 1) - 3 * z ^ 1‖ < ‖3 * z ^ 1‖ := by
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa using hz
    rw [pow_one, show z ^ 5 + 3 * z + 1 - 3 * z = z ^ 5 + 1 by ring, norm_mul,
      hz']
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_pow, hz']
    norm_num
  have h1 : zeros (fun z => z ^ 5 + 3 * z + 1) 0 1 = 1 := by
    rw [rouche one_pos (hf 1) (g := fun z => 3 * z ^ 1)
      (fun z _ => by fun_prop) hr1]
    exact zeros_power three_ne_zero 1 one_pos
  have h2 : zeros (fun z => z ^ 5 + 3 * z + 1) 0 2 = 5 := by
    rw [rouche two_pos (hf 2) (g := fun z => 1 * z ^ 5)
      (fun z _ => by fun_prop) ?_]
    · exact zeros_power one_ne_zero 5 two_pos
    · intro z hz
      have hz' : ‖z‖ = 2 := by simpa using hz
      rw [one_mul, show z ^ 5 + 3 * z + 1 - z ^ 5 = 3 * z + 1 by ring,
        norm_pow, hz']
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hz']
      norm_num
  refine ⟨h1, h2, ?_⟩
  have hc : ContinuousOn (fun x : ℝ => x ^ 5 + 3 * x + 1)
      (Icc (-0.34) (-0.33)) := by fun_prop
  have hiv := intermediate_value_Ioo (by norm_num : (-0.34 : ℝ) ≤ -0.33) hc
  obtain ⟨x, hx, hx0⟩ : (0 : ℝ) ∈ (fun x : ℝ => x ^ 5 + 3 * x + 1) ''
      Ioo (-0.34) (-0.33) := hiv (by constructor <;> norm_num)
  have hx0' : (x : ℂ) ^ 5 + 3 * x + 1 = 0 := by exact_mod_cast hx0
  have hxn : ‖(x : ℂ)‖ < 1 := by
    rw [norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  refine ⟨x, hx.1, hx.2, fun z hz => ⟨fun h => ?_, fun h => by rw [h, hx0']⟩⟩
  by_contra hne
  have h3 := card_le_zeros one_pos (hf 1) (fun w hw h4 => by
    have h5 := hr1 w hw
    rw [show w ^ 5 + 3 * w + 1 = 0 from h4, zero_sub, norm_neg] at h5
    exact lt_irrefl _ h5) {z, (x : ℂ)} (by
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact ⟨mem_ball_zero_iff.2 hz, h⟩
      · rw [Finset.mem_singleton.1 ha]
        exact ⟨mem_ball_zero_iff.2 hxn, hx0'⟩)
  rw [Finset.card_pair hne, h1] at h3
  norm_num at h3

/-! ## Dirichlet's problem on the disc -/

/-- Poisson's kernel of the unit disc. -/
noncomputable def kernel (w ζ : ℂ) : ℝ := (1 - ‖w‖ ^ 2) / ‖ζ - w‖ ^ 2

/-- Poisson's integral of the function `g` on the unit circle. -/
noncomputable def poisson (g : ℂ → ℝ) (w : ℂ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
    kernel w (exp (θ * I)) * g (exp (θ * I))

/-- **The kernel in polar coordinates** (§6.A). -/
theorem kernel_polar (r φ θ : ℝ) :
    kernel (r * exp (φ * I)) (exp (θ * I)) =
      (1 - r ^ 2) / (1 - 2 * r * Real.cos (θ - φ) + r ^ 2) := by
  have h1 : ‖(r : ℂ) * exp (φ * I)‖ ^ 2 = r ^ 2 := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      sq_abs]
  have h2 : ‖exp (θ * I) - r * exp (φ * I)‖ ^ 2 =
      1 - 2 * r * Real.cos (θ - φ) + r ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, exp_mul_I, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, ← ofReal_cos, ← ofReal_sin, Real.cos_sub]
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re,
      ofReal_im, I_re, I_im]
    linear_combination Real.sin_sq_add_cos_sq θ +
      r ^ 2 * Real.sin_sq_add_cos_sq φ
  rw [kernel, h1, h2]

/-- **The kernel is a speed** (§6.A): it is the length of the derivative at
`ζ` of the motion that takes `w` to the centre. -/
theorem kernel_speed {w ζ : ℂ} (hw : ‖w‖ < 1) (hζ : ‖ζ‖ = 1) :
    kernel w ζ = ‖deriv (turn w) ζ‖ := by
  have h1 : ‖1 - conj w * ζ‖ = ‖ζ - w‖ := by
    have h2 : conj ζ * ζ = 1 := by
      rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hζ]; simp
    have h3 : 1 - conj w * ζ = conj (ζ - w) * ζ := by
      rw [map_sub]
      linear_combination -h2
    rw [h3, norm_mul, norm_conj, hζ, mul_one]
  have h4 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [((turn_map hw).2.2.2.1 ζ hζ.le).deriv, norm_div, norm_pow, h1,
    norm_real, Real.norm_of_nonneg h4.le, kernel]

/-- **Worked example** (§6.A): at `w = 1/2` the kernel has the value `3` at
the nearest point `1` of the rim and `1/3` at the farthest point `-1`. -/
theorem kernel_values :
    kernel (1 / 2) 1 = 3 ∧ kernel (1 / 2) (-1) = 1 / 3 := by
  have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h2 : ‖(1 - 1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h3 : ‖(-1 - 1 / 2 : ℂ)‖ = 3 / 2 := by norm_num
  rw [kernel, kernel, h1, h2, h3]
  norm_num

/-- **The kernel by a chord** (§6.A): if the chord from `ζ` through `w` ends
at `ζ'`, the kernel is the quotient of its two pieces. -/
theorem kernel_chord {ζ ζ' : ℂ} (h : ‖ζ‖ = 1) (h' : ‖ζ'‖ = 1) (hne : ζ ≠ ζ')
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    kernel ((1 - t : ℝ) * ζ + (t : ℝ) * ζ') ζ =
      ‖ζ' - ((1 - t : ℝ) * ζ + (t : ℝ) * ζ')‖ /
        ‖ζ - ((1 - t : ℝ) * ζ + (t : ℝ) * ζ')‖ := by
  have hd : 0 < ‖ζ - ζ'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have e1 : ‖ζ - ((1 - t : ℝ) * ζ + (t : ℝ) * ζ')‖ = t * ‖ζ - ζ'‖ := by
    rw [show ζ - ((1 - t : ℝ) * ζ + (t : ℝ) * ζ') = (t : ℝ) * (ζ - ζ') by
      push_cast; ring, norm_mul, norm_real, Real.norm_of_nonneg h0.le]
  have e2 : ‖ζ' - ((1 - t : ℝ) * ζ + (t : ℝ) * ζ')‖ =
      (1 - t) * ‖ζ - ζ'‖ := by
    rw [show ζ' - ((1 - t : ℝ) * ζ + (t : ℝ) * ζ') =
      -((1 - t : ℝ) * (ζ - ζ')) by push_cast; ring, norm_neg, norm_mul,
      norm_real, Real.norm_of_nonneg (by linarith)]
  have e3 : 1 - ‖((1 - t : ℝ) * ζ + (t : ℝ) * ζ' : ℂ)‖ ^ 2 =
      t * (1 - t) * ‖ζ - ζ'‖ ^ 2 := by
    have a1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, h]; norm_num
    have a2 : ζ'.re * ζ'.re + ζ'.im * ζ'.im = 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq, h']; norm_num
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, sub_re,
      sub_im]
    linear_combination -(1 - t) * a1 - t * a2
  rw [kernel, e1, e2, e3]
  have : (1 : ℝ) - t ≠ 0 := by linarith
  field_simp

/-- **The level curves are horocycles** (§6.A): for `|ζ| = 1` the points of
the disc where the kernel has the value `k > 0` form the circle that touches
the rim at `ζ` and has the radius `1/(k + 1)`. -/
theorem kernel_horocycle {w ζ : ℂ} (hw : ‖w‖ < 1) (hζ : ‖ζ‖ = 1) {k : ℝ}
    (hk : 0 < k) :
    kernel w ζ = k ↔ ‖w - (k / (k + 1) : ℝ) * ζ‖ = 1 / (k + 1) := by
  have h1 : ζ - w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h, hζ] at hw
    exact lt_irrefl _ hw
  have h2 : 0 < ‖ζ - w‖ ^ 2 := pow_pos (norm_pos_iff.2 h1) 2
  have hk1 : 0 < k + 1 := by linarith
  have a1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, hζ]; norm_num
  have key : ‖w - (k / (k + 1) : ℝ) * ζ‖ ^ 2 - (1 / (k + 1)) ^ 2 =
      (k * ‖ζ - w‖ ^ 2 - (1 - ‖w‖ ^ 2)) / (k + 1) := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
      normSq_apply, normSq_apply, normSq_apply]
    simp only [sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im]
    field_simp
    linear_combination (-k : ℝ) * a1
  rw [kernel, div_eq_iff h2.ne', ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
    ← sub_eq_zero (a := ‖w - _‖ ^ 2), key, div_eq_zero_iff,
    or_iff_left hk1.ne', sub_eq_zero]
  exact eq_comm

/-- Poisson's integral is Mathlib's mean over the circle with the weight of
the kernel. -/
theorem poisson_eq (g : ℂ → ℝ) (w : ℂ) :
    poisson g w = Real.circleAverage (poissonKernel 0 w • g) 0 1 := by
  rw [poisson, Real.circleAverage_def, smul_eq_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h1 : circleMap 0 1 θ = exp (θ * I) := by simp [circleMap]
  simp only [Pi.smul_apply', smul_eq_mul, h1, poissonKernel_def, sub_zero,
    norm_exp_ofReal_mul_I, one_pow, kernel]

/-- **Poisson's formula** (§6.A): a function that is harmonic in the disc and
continuous up to the rim is the Poisson integral of its values on the rim. -/
theorem poisson_formula {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicContOnCl u (ball 0 1)) {w : ℂ}
    (hw : ‖w‖ < 1) : u w = poisson u w := by
  rw [poisson_eq]
  exact (hu.circleAverage_poissonKernel_smul (mem_ball_zero_iff.2 hw)).symm

/-- The integrand of Poisson's integral is continuous. -/
theorem poisson_integrand {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1))
    {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous fun θ : ℝ => kernel w (exp (θ * I)) * g (exp (θ * I)) := by
  have h1 : ∀ θ : ℝ, exp (θ * I) ∈ sphere (0 : ℂ) 1 := fun θ => by simp
  have h2 : Continuous fun θ : ℝ => exp (θ * I) := by fun_prop
  refine Continuous.mul ?_ (hg.comp_continuous h2 h1)
  have h3 : Continuous fun θ : ℝ => ‖exp (θ * I) - w‖ ^ 2 := by fun_prop
  have h4 : ∀ θ : ℝ, ‖exp (θ * I) - w‖ ^ 2 ≠ 0 := by
    intro θ
    refine pow_ne_zero 2 (norm_ne_zero_iff.2 fun h => ?_)
    rw [← sub_eq_zero.1 h, norm_exp_ofReal_mul_I] at hw
    exact lt_irrefl _ hw
  exact continuous_const.div h3 h4

/-- Larger values on the rim give a larger Poisson integral. -/
theorem poisson_mono {g h : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1))
    (hh : ContinuousOn h (sphere 0 1))
    (hgh : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ h ζ) {w : ℂ} (hw : ‖w‖ < 1) :
    poisson g w ≤ poisson h w := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine intervalIntegral.integral_mono_on (by positivity)
    ((poisson_integrand hg hw).intervalIntegrable _ _)
    ((poisson_integrand hh hw).intervalIntegrable _ _) fun θ _ => ?_
  refine mul_le_mul_of_nonneg_left (hgh _ (by simp)) ?_
  exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)

/-- The real part of `a + bz` is harmonic, so Poisson's integral gives it
back. -/
theorem poisson_affine (a b : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    poisson (fun z => (a + b * z).re) w = (a + b * w).re := by
  refine (poisson_formula (u := fun z => (a + b * z).re)
    ⟨fun z _ => ?_, by fun_prop⟩ hw).symm
  exact AnalyticAt.harmonicAt_re (f := fun z => a + b * z) (by fun_prop)

/-- **Poisson's integral is harmonic** (§6.B), for every continuous function
on the rim. -/
theorem poisson_harmonic {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    InnerProductSpace.HarmonicOnNhd (poisson g) (ball 0 1) := by
  have hgi : CircleIntegrable g 0 1 := hg.circleIntegrable zero_le_one
  have hgi' : CircleIntegrable (fun ζ => (g ζ : ℂ)) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one ?_
    exact continuous_ofReal.comp_continuousOn hg
  have hs : ∀ w ∈ ball (0 : ℂ) 1, w ∉ sphere (0 : ℂ) |1| := by
    intro w hw h
    rw [abs_one] at h
    exact (mem_ball.1 hw).ne (mem_sphere.1 h)
  -- the real part of a holomorphic function
  set F : ℂ → ℂ := fun w => Real.circleAverage
    (fun ζ => herglotzRieszKernel 0 w ζ • (g ζ : ℂ)) 0 1 with hF
  have h1 : ∀ w ∈ ball (0 : ℂ) 1, (F w).re = poisson g w := by
    intro w hw
    rw [poisson_eq, hF]
    simp only []
    rw [re_circleAverage_herglotzRieszKernel_smul hgi (hs w hw),
      poissonKernel_eq_re_herglotzRieszKernel]
  intro w hw
  have h2 : AnalyticAt ℂ F w :=
    analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgi' w (hs w hw)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h2.harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hw] with z hz using h1 z hz

/-- The square of the distance of two points of the rim is
`2 - 2 Re(ζ̄₀ζ)`. -/
theorem rim_distance {ζ ζ₀ : ℂ} (h : ‖ζ‖ = 1) (h0 : ‖ζ₀‖ = 1) :
    ‖ζ - ζ₀‖ ^ 2 = 2 - 2 * (conj ζ₀ * ζ).re := by
  have a1 : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, h]; norm_num
  have a2 : ζ₀.re * ζ₀.re + ζ₀.im * ζ₀.im = 1 := by
    rw [← normSq_apply, normSq_eq_norm_sq, h0]; norm_num
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im, mul_re, conj_re, conj_im]
  linear_combination a1 + a2

/-- **The values on the rim** (§6.B): Poisson's integral tends to `g ζ₀` when
the point tends to `ζ₀`. The function `ε + C|ζ - ζ₀|²` that bounds the
oscillation of `g` is, on the rim, harmonic itself. -/
theorem poisson_limit {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) {ζ₀ : ℂ}
    (h0 : ‖ζ₀‖ = 1) :
    Tendsto (poisson g) (𝓝[ball 0 1] ζ₀) (𝓝 (g ζ₀)) := by
  have hζ₀ : ζ₀ ∈ sphere (0 : ℂ) 1 := by simpa using h0
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- a bound of the oscillation
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ ζ ∈ sphere (0 : ℂ) 1,
      |g ζ - g ζ₀| ≤ ε / 2 + C * ‖ζ - ζ₀‖ ^ 2 := by
    obtain ⟨M, hM⟩ :=
      (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hg
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 hg ζ₀ hζ₀ (ε / 2)
      (by positivity)
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ζ₀ hζ₀)
    refine ⟨2 * M / δ ^ 2, by positivity, fun ζ hζ => ?_⟩
    rcases lt_or_ge (dist ζ ζ₀) δ with h1 | h1
    · have h2 := (hδ' ζ hζ h1).le
      rw [Real.dist_eq] at h2
      exact h2.trans (le_add_of_nonneg_right (by positivity))
    · have h2 : |g ζ - g ζ₀| ≤ 2 * M := by
        refine (abs_sub _ _).trans ?_
        have h3 := hM ζ hζ
        have h4 := hM ζ₀ hζ₀
        rw [Real.norm_eq_abs] at h3 h4
        linarith
      have h3 : (1 : ℝ) ≤ ‖ζ - ζ₀‖ ^ 2 / δ ^ 2 := by
        rw [one_le_div (by positivity), ← dist_eq_norm]
        exact pow_le_pow_left₀ hδ.le h1 2
      calc |g ζ - g ζ₀| ≤ 2 * M * 1 := by rw [mul_one]; exact h2
        _ ≤ 2 * M * (‖ζ - ζ₀‖ ^ 2 / δ ^ 2) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * M / δ ^ 2 * ‖ζ - ζ₀‖ ^ 2 := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  -- the bound survives in the disc, because it is harmonic
  have hb : ∀ w ∈ ball (0 : ℂ) 1, |poisson g w - g ζ₀| ≤
      ε / 2 + C * (2 - 2 * (conj ζ₀ * w).re) := by
    intro w hw
    have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
    have up := poisson_affine ((g ζ₀ + ε / 2 + 2 * C : ℝ) : ℂ)
      (((-2 * C : ℝ) : ℂ) * conj ζ₀) hw'
    have lo := poisson_affine ((g ζ₀ - ε / 2 - 2 * C : ℝ) : ℂ)
      (((2 * C : ℝ) : ℂ) * conj ζ₀) hw'
    have e : ∀ (a b : ℝ) (z : ℂ), ((a : ℂ) + (b : ℂ) * conj ζ₀ * z).re =
        a + b * (conj ζ₀ * z).re := by
      intro a b z
      rw [add_re, ofReal_re, mul_assoc, re_ofReal_mul]
    have h1 := poisson_mono hg (h := fun z =>
      (((g ζ₀ + ε / 2 + 2 * C : ℝ) : ℂ) +
        ((-2 * C : ℝ) : ℂ) * conj ζ₀ * z).re)
      (by fun_prop) (fun ζ hζ => by
        have h2 := (abs_le.1 (hC ζ hζ)).2
        rw [rim_distance (by simpa using hζ) h0] at h2
        simp only [e]
        linarith) hw'
    have h3 := poisson_mono (g := fun z =>
      (((g ζ₀ - ε / 2 - 2 * C : ℝ) : ℂ) + ((2 * C : ℝ) : ℂ) * conj ζ₀ * z).re)
      (by fun_prop) hg (fun ζ hζ => by
        have h2 := (abs_le.1 (hC ζ hζ)).1
        rw [rim_distance (by simpa using hζ) h0] at h2
        simp only [e]
        linarith) hw'
    rw [up, e] at h1
    rw [lo, e] at h3
    rw [abs_le]
    constructor <;> linarith
  -- and near `ζ₀` it is small
  have hlim : Tendsto (fun w : ℂ => ε / 2 + C * (2 - 2 * (conj ζ₀ * w).re))
      (𝓝[ball 0 1] ζ₀) (𝓝 (ε / 2)) := by
    have h1 : Continuous fun w : ℂ =>
        ε / 2 + C * (2 - 2 * (conj ζ₀ * w).re) := by fun_prop
    have h2 := (h1.tendsto ζ₀).mono_left
      (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
    have h3 : (conj ζ₀ * ζ₀).re = 1 := by
      rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, h0]; simp
    rw [h3] at h2
    simpa using h2
  filter_upwards [hlim.eventually (gt_mem_nhds (half_lt_self hε)),
    self_mem_nhdsWithin] with w h1 h2
  rw [Real.dist_eq]
  exact (hb w h2).trans_lt h1

/-- **Dirichlet's problem on the disc** (§6.B): for every continuous function
`g` on the rim there is exactly one function that is harmonic in the disc,
continuous on the closed disc and equal to `g` on the rim. -/
theorem dirichlet {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    ∃ u : ℂ → ℝ, InnerProductSpace.HarmonicContOnCl u (ball 0 1) ∧
      EqOn u g (sphere 0 1) ∧ (∀ w ∈ ball (0 : ℂ) 1, u w = poisson g w) ∧
      ∀ v : ℂ → ℝ, InnerProductSpace.HarmonicContOnCl v (ball 0 1) →
        EqOn v g (sphere 0 1) → EqOn v u (closedBall 0 1) := by
  classical
  set u : ℂ → ℝ := fun w => if ‖w‖ < 1 then poisson g w else g w with hu
  have h1 : ∀ w ∈ ball (0 : ℂ) 1, u w = poisson g w := fun w hw => by
    simp only [hu, ite_eq_left (mem_ball_zero_iff.1 hw)]
  have h2 : EqOn u g (sphere 0 1) := fun ζ hζ => by
    have : ¬ ‖ζ‖ < 1 := by
      rw [mem_sphere_zero_iff_norm.1 hζ]; exact lt_irrefl _
    simp only [hu, ite_eq_right this]
  have h3 : InnerProductSpace.HarmonicOnNhd u (ball 0 1) := fun w hw => by
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1
      (poisson_harmonic hg w hw)
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz using (h1 z hz).symm
  have h4 : ContinuousOn u (closedBall 0 1) := by
    intro w hw
    rw [← ball_union_sphere] at hw ⊢
    rcases hw with hw | hw
    · exact ((h3 w hw).1.continuousAt).continuousWithinAt
    · refine ContinuousWithinAt.union ?_ ?_
      · rw [ContinuousWithinAt, h2 hw]
        refine (poisson_limit hg (by simpa using hw)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz using (h1 z hz).symm
      · exact (hg w hw).congr (fun z hz => h2 hz) (h2 hw)
  refine ⟨u, InnerProductSpace.HarmonicContOnCl.mk_ball h3 h4, h2, h1,
    fun v hv hvg => ?_⟩
  intro w hw
  rw [← ball_union_sphere] at hw
  rcases hw with hw | hw
  · rw [h1 w hw, poisson_formula hv (mem_ball_zero_iff.1 hw), poisson,
      poisson]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [hvg (show exp (θ * I) ∈ sphere (0 : ℂ) 1 by simp)]
  · rw [hvg hw, h2 hw]

/-- The temperature of a disc whose upper half-circle is held at `1` and the
lower one at `0`. -/
noncomputable def halves (w : ℂ) : ℝ :=
  1 / 2 + Real.arctan (2 * w.im / (1 - ‖w‖ ^ 2)) / π

/-- The quotient `(1 + w)/(1 - w)` takes the disc to the right half-plane, and
its argument is the arctangent in `halves`. -/
theorem halves_arg {w : ℂ} (hw : ‖w‖ < 1) :
    (1 + w) / (1 - w) ∈ slitPlane ∧
      halves w = 1 / 2 + arg ((1 + w) / (1 - w)) / π := by
  have h1 : 1 - w ≠ 0 := by
    intro h
    rw [← sub_eq_zero.1 h, norm_one] at hw
    exact lt_irrefl _ hw
  have hn : 0 < normSq (1 - w) := normSq_pos.2 h1
  have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hre : ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / normSq (1 - w) := by
    rw [div_re, ← add_div, ← normSq_eq_norm_sq]
    congr 1
    simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]
    ring
  have him : ((1 + w) / (1 - w)).im = 2 * w.im / normSq (1 - w) := by
    rw [div_im, ← sub_div]
    congr 1
    simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]
    ring
  have hpos : 0 < ((1 + w) / (1 - w)).re := by
    rw [hre]; exact div_pos hw2 hn
  refine ⟨Or.inl hpos, ?_⟩
  have h2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hpos)
  have h3 : Real.arctan (2 * w.im / (1 - ‖w‖ ^ 2)) =
      arg ((1 + w) / (1 - w)) := by
    rw [← Real.arctan_tan (abs_lt.1 h2).1 (abs_lt.1 h2).2, tan_arg, hre, him,
      div_div_div_cancel_right₀ hn.ne']
  rw [halves, h3]

/-- **Two half-circles** (§6.C). The function `halves` is harmonic in the
disc; it tends to `1` at every point of the upper half-circle and to `0` at
every point of the lower one. -/
theorem half_circles :
    InnerProductSpace.HarmonicOnNhd halves (ball 0 1) ∧
    (∀ ζ : ℂ, ‖ζ‖ = 1 → 0 < ζ.im →
      Tendsto halves (𝓝[ball 0 1] ζ) (𝓝 1)) ∧
    (∀ ζ : ℂ, ‖ζ‖ = 1 → ζ.im < 0 →
      Tendsto halves (𝓝[ball 0 1] ζ) (𝓝 0)) := by
  have hgap : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      Tendsto (fun w : ℂ => 1 - ‖w‖ ^ 2) (𝓝[ball 0 1] ζ) (𝓝[>] 0) := by
    intro ζ hζ
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Continuous fun w : ℂ => 1 - ‖w‖ ^ 2 := by fun_prop
      have h2 := (h1.tendsto ζ).mono_left
        (nhdsWithin_le_nhds (s := ball (0 : ℂ) 1))
      simpa [hζ] using h2
    · filter_upwards [self_mem_nhdsWithin] with w hw
      have hw' : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
      change 0 < 1 - ‖w‖ ^ 2
      nlinarith [norm_nonneg w]
  have him : ∀ ζ : ℂ, Tendsto (fun w : ℂ => 2 * w.im) (𝓝[ball 0 1] ζ)
      (𝓝 (2 * ζ.im)) := by
    intro ζ
    have h1 : Continuous fun w : ℂ => 2 * w.im := by fun_prop
    exact (h1.tendsto ζ).mono_left nhdsWithin_le_nhds
  refine ⟨fun w hw => ?_, fun ζ hζ h => ?_, fun ζ hζ h => ?_⟩
  · -- the imaginary part of a holomorphic function
    have h1 : AnalyticAt ℂ
        (fun z : ℂ => I / 2 + log ((1 + z) / (1 - z)) / π) w := by
      have h2 : 1 - w ≠ 0 := by
        intro h
        have h3 := mem_ball_zero_iff.1 hw
        rw [← sub_eq_zero.1 h, norm_one] at h3
        exact lt_irrefl _ h3
      have a1 : AnalyticAt ℂ (fun z : ℂ => (1 + z) / (1 - z)) w :=
        (analyticAt_const.fun_add analyticAt_id).fun_div
          (analyticAt_const.fun_sub analyticAt_id) h2
      have a2 : AnalyticAt ℂ (fun z : ℂ => log ((1 + z) / (1 - z))) w :=
        a1.clog (halves_arg (mem_ball_zero_iff.1 hw)).1
      have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      exact analyticAt_const.fun_add (a2.fun_div analyticAt_const hπ)
    refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h1.harmonicAt_im
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    rw [(halves_arg (mem_ball_zero_iff.1 hz)).2, add_im, div_ofReal_im,
      log_im]
    congr 1
    norm_num
  · have h1 : Tendsto (fun w : ℂ => 2 * w.im / (1 - ‖w‖ ^ 2))
        (𝓝[ball 0 1] ζ) atTop := by
      simp only [div_eq_mul_inv]
      exact (him ζ).pos_mul_atTop (by linarith)
        (tendsto_inv_nhdsGT_zero.comp (hgap ζ hζ))
    have h2 := (Real.tendsto_arctan_atTop.mono_right
      nhdsWithin_le_nhds).comp h1
    have h3 := (h2.div_const π).const_add (1 / 2)
    have h4 : 1 / 2 + π / 2 / π = 1 := by field_simp; norm_num
    rw [h4] at h3
    exact h3
  · have h1 : Tendsto (fun w : ℂ => 2 * w.im / (1 - ‖w‖ ^ 2))
        (𝓝[ball 0 1] ζ) atBot := by
      simp only [div_eq_mul_inv]
      exact (him ζ).neg_mul_atTop (by linarith)
        (tendsto_inv_nhdsGT_zero.comp (hgap ζ hζ))
    have h2 := (Real.tendsto_arctan_atBot.mono_right
      nhdsWithin_le_nhds).comp h1
    have h3 := (h2.div_const π).const_add (1 / 2)
    have h4 : 1 / 2 + -(π / 2) / π = 0 := by field_simp; norm_num
    rw [h4] at h3
    exact h3

/-- **The level curves** (§6.C) are the arcs of the circles through `1` and
`-1`; on the vertical diameter the value is `1/2 + (2/π) arctan t`, and `3/4`
is reached at the height `√2 - 1`. -/
theorem half_circles_levels :
    (∀ (k : ℝ) (w : ℂ), k ≠ 0 → ‖w‖ < 1 →
      (halves w = 1 / 2 + Real.arctan k / π ↔
        ‖w + I / k‖ ^ 2 = 1 + 1 / k ^ 2)) ∧
    (∀ t : ℝ, -1 < t → t < 1 →
      halves (t * I) = 1 / 2 + 2 / π * Real.arctan t) ∧
    halves ((√2 - 1 : ℝ) * I) = 3 / 4 := by
  have hax : ∀ t : ℝ, -1 < t → t < 1 →
      halves (t * I) = 1 / 2 + 2 / π * Real.arctan t := by
    intro t h1 h2
    have h3 : ‖(t : ℂ) * I‖ ^ 2 = t ^ 2 := by
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, sq_abs]
    rw [halves, h3, show ((t : ℂ) * I).im = t by simp,
      ← Real.two_mul_arctan h1 h2]
    ring
  refine ⟨fun k w hk hw => ?_, hax, ?_⟩
  · have hw2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    rw [halves, add_right_inj, div_left_inj₀ Real.pi_ne_zero,
      Real.arctan_injective.eq_iff, div_eq_iff hw2.ne']
    have h1 : ‖w + I / k‖ ^ 2 - (1 + 1 / k ^ 2) =
        (2 * w.im - k * (1 - ‖w‖ ^ 2)) / k := by
      have h2 : (I / (k : ℂ)).re = 0 ∧ (I / (k : ℂ)).im = 1 / k := by
        constructor
        · rw [div_ofReal_re, I_re, zero_div]
        · rw [div_ofReal_im, I_im]
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply,
        normSq_apply, add_re, add_im, h2.1, h2.2]
      field_simp
      ring
    rw [← sub_eq_zero (a := ‖w + I / k‖ ^ 2), h1, div_eq_zero_iff,
      or_iff_left hk, sub_eq_zero]
  · have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h3 : 1 < √2 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : √2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
    have h5 := Real.two_mul_arctan (x := √2 - 1) (by linarith) (by linarith)
    have h6 : 2 * (√2 - 1) / (1 - (√2 - 1) ^ 2) = 1 := by
      have : 1 - (√2 - 1) ^ 2 = 2 * (√2 - 1) := by linear_combination -h2
      rw [this, div_self (by linarith)]
    rw [h6, Real.arctan_one] at h5
    rw [hax _ (by linarith) (by linarith)]
    have h7 : Real.arctan (√2 - 1) = π / 8 := by linarith
    rw [h7]
    field_simp
    norm_num

/-- **Harnack's inequality** (exercise 6): a harmonic function that is nowhere
negative on the rim cannot differ much from its value at the centre. -/
theorem harnack {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicContOnCl u (ball 0 1))
    (h0 : ∀ ζ ∈ sphere (0 : ℂ) 1, 0 ≤ u ζ) {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - ‖w‖) / (1 + ‖w‖) * u 0 ≤ u w ∧
      u w ≤ (1 + ‖w‖) / (1 - ‖w‖) * u 0 := by
  have hc : ContinuousOn u (sphere 0 1) :=
    hu.continuousOn_ball.mono sphere_subset_closedBall
  have hr := norm_nonneg w
  have z1 : ‖(0 : ℂ)‖ < 1 := by simp
  have hk : ∀ θ : ℝ, (1 - ‖w‖) / (1 + ‖w‖) ≤ kernel w (exp (θ * I)) ∧
      kernel w (exp (θ * I)) ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
    intro θ
    have h1 : ‖exp (θ * I) - w‖ ≤ 1 + ‖w‖ := by
      have := norm_sub_le (exp (θ * I)) w
      rwa [norm_exp_ofReal_mul_I] at this
    have h2 : 1 - ‖w‖ ≤ ‖exp (θ * I) - w‖ := by
      have := norm_sub_norm_le (exp (θ * I)) w
      rwa [norm_exp_ofReal_mul_I] at this
    have h3 : 0 < 1 - ‖w‖ := by linarith
    have h4 : 0 < ‖exp (θ * I) - w‖ := h3.trans_le h2
    have e1 : (1 - ‖w‖) / (1 + ‖w‖) = (1 - ‖w‖ ^ 2) / (1 + ‖w‖) ^ 2 := by
      field_simp; ring
    have e2 : (1 + ‖w‖) / (1 - ‖w‖) = (1 - ‖w‖ ^ 2) / (1 - ‖w‖) ^ 2 := by
      field_simp; ring
    have h5 : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith
    rw [kernel, e1, e2]
    exact ⟨div_le_div_of_nonneg_left h5 (by positivity)
        (pow_le_pow_left₀ h4.le h1 2),
      div_le_div_of_nonneg_left h5 (by positivity)
        (pow_le_pow_left₀ h3.le h2 2)⟩
  have hu0 : ∀ θ : ℝ, 0 ≤ u (exp (θ * I)) := fun θ => h0 _ (by simp)
  have e0 : u 0 = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, u (exp (θ * I)) := by
    rw [poisson_formula hu z1, poisson]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp [kernel]
  have hi : ∀ a : ℝ, IntervalIntegrable
      (fun θ : ℝ => a * u (exp (θ * I))) volume 0 (2 * π) := by
    intro a
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul (hc.comp_continuous
      (by fun_prop : Continuous fun θ : ℝ => exp (θ * I)) fun θ => by simp)
  have hp := (poisson_integrand hc hw).intervalIntegrable (μ := volume) 0
    (2 * π)
  have l : ∀ a : ℝ, ∫ θ in (0 : ℝ)..2 * π, a * u (exp (θ * I)) =
      a * ∫ θ in (0 : ℝ)..2 * π, u (exp (θ * I)) := fun a =>
    intervalIntegral.integral_const_mul a _
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  rw [poisson_formula hu hw, poisson, e0, mul_left_comm,
    mul_left_comm ((1 + ‖w‖) / (1 - ‖w‖)), ← l, ← l]
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpi)
    exact intervalIntegral.integral_mono_on hpi (hi _) hp
      fun θ _ => mul_le_mul_of_nonneg_right (hk θ).1 (hu0 θ)
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpi)
    exact intervalIntegral.integral_mono_on hpi hp (hi _)
      fun θ _ => mul_le_mul_of_nonneg_right (hk θ).2 (hu0 θ)

/-! ## Riemann's theorem: the excluded plane, and a strip -/

/-- **The plane is excluded** (§5.A): no holomorphic map takes the whole plane
bijectively onto the disc, because it would be bounded and so constant. -/
theorem plane_excluded :
    ¬ ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ BijOn f univ (ball 0 1) := by
  rintro ⟨f, hf, hb⟩
  obtain ⟨w, hw⟩ := IntroCauchy.liouville hf (M := 1) fun z =>
    (mem_ball_zero_iff.1 (hb.mapsTo (mem_univ z))).le
  exact zero_ne_one (hb.injOn (mem_univ 0) (mem_univ 1)
    ((hw 0).trans (hw 1).symm))

/-- **A strip** (§5.A): `e^z` takes the strip `0 < Im z < π` onto the upper
half-plane, so `(e^z - i)/(e^z + i)` takes it onto the disc; the point `iπ/2`
goes to the centre. -/
theorem strip_to_disc :
    BijOn (fun z => cayley (exp z)) {z | 0 < z.im ∧ z.im < π} (ball 0 1) ∧
      cayley (exp (π / 2 * I)) = 0 := by
  have h1 : BijOn exp {z | 0 < z.im ∧ z.im < π} {z | 0 < z.im} := by
    refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩
    · change 0 < (exp z).im
      rw [exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
    · exact exp_inj_of_neg_pi_lt_of_le_pi (by linarith [hz.1, Real.pi_pos])
        hz.2.le (by linarith [hw.1, Real.pi_pos]) hw.2.le h
    · have hw' : 0 < w.im := hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        simp at hw'
      refine ⟨log w, ⟨?_, ?_⟩, exp_log hw0⟩
      · rw [log_im]
        refine lt_of_le_of_ne (arg_nonneg_iff.2 hw'.le) fun h => ?_
        have h2 := (arg_eq_zero_iff.1 h.symm).2
        exact hw'.ne' h2
      · rw [log_im]
        exact arg_lt_pi_iff.2 (Or.inr hw'.ne')
  refine ⟨cayley_map.1.comp h1, ?_⟩
  rw [exp_pi_div_two_mul_I]
  exact cayley_map.2.2.2.1

/-! ## The exercises -/

/-- **Exercise 1**: the mirror in the unit circle takes the line `Re z = 1/2`
to the circle with the centre `1` and the radius `1`. -/
theorem ex_line (y : ℝ) : ‖mirror 0 1 (1 / 2 + y * I) - 1‖ = 1 := by
  have h0 : (1 / 2 + y * I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have h1 : conj (1 / 2 + y * I : ℂ) ≠ 0 := (map_ne_zero _).2 h0
  have h2 : mirror 0 1 (1 / 2 + y * I) - 1 =
      (1 / 2 + y * I) / conj (1 / 2 + y * I) := by
    rw [mirror, sub_zero, zero_add, eq_div_iff h1, sub_mul,
      div_mul_cancel₀ _ h1]
    simp only [map_add, map_mul, conj_ofReal, conj_I, map_div₀, map_one,
      map_ofNat]
    norm_num
    ring
  rw [h2, norm_div, norm_conj, div_self (norm_ne_zero_iff.2 h0)]

/-- **Exercise 2**: the motion of the disc that takes `1/2` to the centre is
`(2z - 1)/(2 - z)`; it takes `0` to `-1/2`, and its derivative at `1/2` is
`4/3`. -/
theorem ex_turn :
    (∀ z : ℂ, turn (1 / 2) z = (2 * z - 1) / (2 - z)) ∧
    turn (1 / 2) 0 = -1 / 2 ∧ HasDerivAt (turn (1 / 2)) (4 / 3) (1 / 2) := by
  have hc : conj (1 / 2 : ℂ) = 1 / 2 := by
    rw [map_div₀, map_one, map_ofNat]
  refine ⟨fun z => ?_, ?_, ?_⟩
  · rw [turn, hc, ← mul_div_mul_left _ _ (two_ne_zero (α := ℂ))]
    congr 1 <;> ring
  · rw [turn, hc]; norm_num
  · have h := (turn_map (a := 1 / 2) (by norm_num)).2.2.2.1 (1 / 2)
      (by norm_num)
    refine h.congr_deriv ?_
    rw [hc]
    norm_num

/-- **Exercise 3**: Joukowski's map takes the circle `|z| = 3` to the ellipse
with the half-axes `10/3` and `8/3` and the foci `±2`. -/
theorem ex_ellipse (θ : ℝ) :
    joukowski (3 * exp (θ * I)) =
        (10 / 3 * Real.cos θ : ℝ) + (8 / 3 * Real.sin θ : ℝ) * I ∧
      (10 / 3 : ℝ) ^ 2 - (8 / 3) ^ 2 = 2 ^ 2 := by
  have h := (joukowski_ellipse (by norm_num : (0 : ℝ) < 3) θ).1
  constructor
  · push_cast at h ⊢
    rw [h]
    norm_num
  · norm_num

/-- **Exercise 4**: `z⁴ - 5z + 1` has one zero in `|z| < 1` and four in
`|z| < 2`. -/
theorem ex_zeros :
    zeros (fun z => z ^ 4 - 5 * z + 1) 0 1 = 1 ∧
    zeros (fun z => z ^ 4 - 5 * z + 1) 0 2 = 4 := by
  have hf : ∀ R : ℝ, AnalyticOnNhd ℂ (fun z : ℂ => z ^ 4 - 5 * z + 1)
      (closedBall 0 R) := fun R z _ => by fun_prop
  constructor
  · rw [rouche one_pos (hf 1) (g := fun z => -5 * z ^ 1)
      (fun z _ => by fun_prop) ?_]
    · exact zeros_power (by norm_num) 1 one_pos
    · intro z hz
      have hz' : ‖z‖ = 1 := by simpa using hz
      rw [pow_one, show z ^ 4 - 5 * z + 1 - -5 * z = z ^ 4 + 1 by ring,
        norm_mul, hz']
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_pow, hz']
      norm_num
  · rw [rouche two_pos (hf 2) (g := fun z => 1 * z ^ 4)
      (fun z _ => by fun_prop) ?_]
    · exact zeros_power one_ne_zero 4 two_pos
    · intro z hz
      have hz' : ‖z‖ = 2 := by simpa using hz
      rw [one_mul, show z ^ 4 - 5 * z + 1 - z ^ 4 = -5 * z + 1 by ring,
        norm_pow, hz']
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hz']
      norm_num

/-- **Exercise 5**: `z²` takes the quadrant `x > 0`, `y > 0` onto the upper
half-plane, so `(z² - i)/(z² + i)` takes it onto the disc; `(1 + i)/√2` goes
to the centre. -/
theorem ex_quadrant :
    BijOn (fun z => cayley (z ^ 2)) {z | 0 < z.re ∧ 0 < z.im} (ball 0 1) ∧
      cayley (((1 + I) / √2) ^ 2) = 0 := by
  have him : ∀ z : ℂ, (z ^ 2).im = 2 * z.re * z.im := fun z => by
    rw [sq, mul_im]; ring
  have h1 : BijOn (fun z : ℂ => z ^ 2) {z | 0 < z.re ∧ 0 < z.im}
      {z | 0 < z.im} := by
    refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩
    · change 0 < (z ^ 2).im
      rw [him]
      exact mul_pos (mul_pos two_pos hz.1) hz.2
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h2 | h2
      · exact h2
      · have h3 := congrArg Complex.re h2
        rw [neg_re] at h3
        linarith [hz.1, hw.1]
    · have hw' : 0 < w.im := hw
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
      have h2 : 0 < 2 * z.re * z.im := by rw [← him, hz]; exact hw'
      rcases lt_trichotomy z.re 0 with h3 | h3 | h3
      · refine ⟨-z, ⟨?_, ?_⟩, by simp only [neg_sq]; exact hz⟩
        · rw [neg_re]; linarith
        · rw [neg_im]; nlinarith
      · rw [h3] at h2; simp at h2
      · exact ⟨z, ⟨h3, by nlinarith⟩, hz⟩
  refine ⟨cayley_map.1.comp h1, ?_⟩
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have h3 : ((1 + I) / (√2 : ℝ)) ^ 2 = I := by
    rw [div_pow, h2]
    linear_combination I_sq / 2
  rw [h3]
  exact cayley_map.2.2.2.1

/-- **Exercise 6**: a plate whose rim is nowhere below zero has the
temperature `10` at the centre; at half of the radius it is between `10/3`
and `30`. -/
theorem ex_plate {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicContOnCl u (ball 0 1))
    (h0 : ∀ ζ ∈ sphere (0 : ℂ) 1, 0 ≤ u ζ) (h10 : u 0 = 10) {w : ℂ}
    (hw : ‖w‖ = 1 / 2) : 10 / 3 ≤ u w ∧ u w ≤ 30 := by
  have h := harnack hu h0 (w := w) (by rw [hw]; norm_num)
  rw [hw, h10] at h
  norm_num at h
  exact h

end IntroConformal
