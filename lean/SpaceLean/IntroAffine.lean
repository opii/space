/-
Affine maps of the plane: mirrors, rotations, shears
(lesson `affine_maps_mirrors_shears`).
-/
import Mathlib
import SpaceLean.Reflections
import SpaceLean.Lorentz

namespace IntroAffine

open Matrix Real

/-! ## Linear maps as pictures of the unit square -/

/-- **The five maps of the table**, what they do and their determinants. The
rotation by `θ` takes the direction `φ` to `φ + θ`, the mirror in the line at
the angle `α` takes it to `2 α - φ`; then the scaling, the shear and the
projection. -/
theorem five_maps (θ α φ p q k x y : ℝ) :
    (Reflections.rotMat θ *ᵥ ![cos φ, sin φ] = ![cos (φ + θ), sin (φ + θ)] ∧
      (Reflections.rotMat θ).det = 1) ∧
    (Reflections.reflMat α *ᵥ ![cos φ, sin φ] =
        ![cos (2 * α - φ), sin (2 * α - φ)] ∧
      (Reflections.reflMat α).det = -1) ∧
    (!![p, 0; 0, q] *ᵥ ![x, y] = ![p * x, q * y] ∧
      !![p, 0; 0, q].det = p * q) ∧
    (!![1, k; 0, 1] *ᵥ ![x, y] = ![x + k * y, y] ∧
      !![1, k; 0, (1 : ℝ)].det = 1) ∧
    (!![1, 0; 0, 0] *ᵥ ![x, y] = ![x, 0] ∧
      !![1, 0; 0, (0 : ℝ)].det = 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · ext i
    fin_cases i <;> simp [Reflections.rotMat, cos_add, sin_add] <;> ring
  · rw [Reflections.rotMat, det_fin_two_of]
    linear_combination cos_sq_add_sin_sq θ
  · ext i
    fin_cases i <;> simp [Reflections.reflMat, cos_sub, sin_sub] <;> ring
  · rw [Reflections.reflMat, det_fin_two_of]
    linear_combination -cos_sq_add_sin_sq (2 * α)
  · ext i; fin_cases i <;> simp <;> ring
  · simp [det_fin_two_of]
  · ext i
    fin_cases i <;> simp
    ring
  · simp [det_fin_two_of]
  · ext i; fin_cases i <;> simp
  · simp [det_fin_two_of]

/-- The mirror with the unit normal `n`: `x ↦ x - 2⟨x, n⟩ n`. -/
def mirror {m : ℕ} (n x : Fin m → ℝ) : Fin m → ℝ := x - (2 * (x ⬝ᵥ n)) • n

/-- A mirror keeps every vector perpendicular to its normal `n`, turns `n`
into `-n`, and is its own inverse. -/
theorem mirror_mirror {m : ℕ} {n : Fin m → ℝ} (hn : n ⬝ᵥ n = 1) :
    (∀ x, x ⬝ᵥ n = 0 → mirror n x = x) ∧ mirror n n = -n ∧
    ∀ x, mirror n (mirror n x) = x := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp [mirror, hx]
  · rw [mirror, hn, mul_one, two_smul]
    abel
  · intro x
    have h : mirror n x ⬝ᵥ n = -(x ⬝ᵥ n) := by
      simp only [mirror, sub_dotProduct, smul_dotProduct, hn, smul_eq_mul]
      ring
    rw [mirror, h, mirror]
    module

/-- A mirror keeps the scalar product, so it keeps lengths and angles. -/
theorem mirror_dot {m : ℕ} {n : Fin m → ℝ} (hn : n ⬝ᵥ n = 1)
    (x y : Fin m → ℝ) : mirror n x ⬝ᵥ mirror n y = x ⬝ᵥ y := by
  simp only [mirror, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, hn, smul_eq_mul, dotProduct_comm n y]
  ring

/-- The matrix of a mirror of the plane, and its determinant `-1`. -/
theorem mirror_det {n : Fin 2 → ℝ} (hn : n ⬝ᵥ n = 1) :
    (∀ x, !![1 - 2 * n 0 ^ 2, -2 * n 0 * n 1;
        -2 * n 0 * n 1, 1 - 2 * n 1 ^ 2] *ᵥ x = mirror n x) ∧
    !![1 - 2 * n 0 ^ 2, -2 * n 0 * n 1;
        -2 * n 0 * n 1, 1 - 2 * n 1 ^ 2].det = -1 := by
  have h : n 0 * n 0 + n 1 * n 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hn
  constructor
  · intro x
    ext i
    fin_cases i <;>
      simp [mirror, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rw [det_fin_two_of]
    linear_combination -2 * h

/-- The mirror in the line at the angle `α` has the normal
`(-sin α, cos α)`, its matrix is `Reflections.reflMat α`, and it takes the
direction `φ` to `2 α - φ`. -/
theorem mirror_angle (α : ℝ) :
    (∀ x, mirror ![-sin α, cos α] x = Reflections.reflMat α *ᵥ x) ∧
    ∀ φ, Reflections.reflMat α *ᵥ ![cos φ, sin φ] =
      ![cos (2 * α - φ), sin (2 * α - φ)] := by
  constructor
  · intro x
    ext i
    fin_cases i <;>
      simp [mirror, Reflections.reflMat, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, cos_two_mul, sin_two_mul]
    · linear_combination (-2 * x 0) * sin_sq_add_cos_sq α
    · ring
  · intro φ
    ext i
    fin_cases i <;> simp [Reflections.reflMat, cos_sub, sin_sub] <;> ring

/-- The length of the vector `n` matters: with `n = (2, 0)` the formula of
the mirror sends `(1, 0)` to `(-7, 0)`. -/
theorem mirror_unit : mirror ![2, 0] ![1, 0] = ![(-7 : ℝ), 0] := by
  ext i
  fin_cases i <;> simp [mirror]
  norm_num

/-- **Two mirrors at `30°`.** The mirror at the angle `0`, then the mirror at
the angle `30°`: the rotation by `60°`. In the other order: by `-60°`. -/
theorem two_mirrors_thirty :
    Reflections.reflMat (π / 6) = !![1 / 2, √3 / 2; √3 / 2, -(1 / 2)] ∧
    Reflections.reflMat 0 = !![1, 0; 0, -1] ∧
    !![1 / 2, √3 / 2; √3 / 2, -(1 / 2)] * !![1, 0; 0, -1] =
      !![1 / 2, -(√3 / 2); √3 / 2, (1 / 2 : ℝ)] ∧
    Reflections.rotMat (π / 3) = !![1 / 2, -(√3 / 2); √3 / 2, 1 / 2] ∧
    !![1, 0; 0, -1] * !![1 / 2, √3 / 2; √3 / 2, -(1 / 2)] =
      Reflections.rotMat (-(π / 3)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Reflections.reflMat, show 2 * (π / 6) = π / 3 by ring,
      cos_pi_div_three, sin_pi_div_three]
  · simp [Reflections.reflMat]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · rw [Reflections.rotMat, cos_pi_div_three, sin_pi_div_three]
  · rw [Reflections.rotMat, cos_neg, sin_neg, cos_pi_div_three,
      sin_pi_div_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-! ## The determinant as the factor of area -/

/-- The oriented area of the parallelogram with the sides `u` and `v`. -/
def area (u v : Fin 2 → ℝ) : ℝ := u 0 * v 1 - u 1 * v 0

/-- **Same base, same height.** Adding a multiple of one side to the other
side shears the parallelogram and keeps its area. -/
theorem area_shear (u v : Fin 2 → ℝ) (k : ℝ) :
    area u (v + k • u) = area u v ∧ area (u + k • v) v = area u v := by
  simp only [area, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> ring

/-- **Shear, scaling, shear.** A matrix with `a ≠ 0` in the corner is a shear
along the first axis, then a scaling, then a shear along the second axis. The
mirror in the line `y = x` exchanges the rows, for a matrix with `a = 0`. -/
theorem shear_scale_shear (a b c d : ℝ) :
    (a ≠ 0 → !![a, b; c, d] = !![1, 0; c / a, 1] *
      !![a, 0; 0, (a * d - b * c) / a] * !![1, b / a; 0, 1]) ∧
    !![0, 1; 1, 0] * !![a, b; c, d] = !![c, d; a, b] := by
  constructor
  · intro ha
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- The determinant is the factor of oriented area: `A u` and `A v` span
`det A` times the area that `u` and `v` span. -/
theorem area_det (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    area (A *ᵥ u) (A *ᵥ v) = A.det * area u v := by
  simp only [area, Matrix.mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

/-! ## Affine maps -/

/-- The affine map `x ↦ A x + b` of the plane. -/
def aff (A : Matrix (Fin 2) (Fin 2) ℝ) (b x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  A *ᵥ x + b

/-- **Reading a map off its picture**: `b` is the image of `0`, and the
columns of `A` are the images of `(1, 0)` and `(0, 1)` seen from there. -/
theorem read_off (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) :
    aff A b 0 = b ∧
    aff A b ![1, 0] - aff A b 0 = ![A 0 0, A 1 0] ∧
    aff A b ![0, 1] - aff A b 0 = ![A 0 1, A 1 1] := by
  have h : ∀ v, aff A b v - aff A b 0 = A *ᵥ v := fun v => by simp [aff]
  refine ⟨by simp [aff], ?_, ?_⟩ <;> rw [h] <;> ext i <;>
    fin_cases i <;> simp

/-- An affine map does not carry sums to sums: `b` is counted once too
often. -/
theorem aff_sum (A : Matrix (Fin 2) (Fin 2) ℝ) (b p q : Fin 2 → ℝ) :
    aff A b (p + q) = aff A b p + aff A b q - b := by
  simp only [aff, Matrix.mulVec_add]
  abel

/-- Composition, first `(A, b)` and then `(A', b')`: the matrix is `A' A`,
the translation is `A' b + b'`. -/
theorem aff_comp (A A' : Matrix (Fin 2) (Fin 2) ℝ) (b b' x : Fin 2 → ℝ) :
    aff A' b' (aff A b x) = aff (A' * A) (A' *ᵥ b + b') x := by
  simp only [aff, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- The inverse of `x ↦ A x + b`, for `det A ≠ 0`, is
`y ↦ A⁻¹ y - A⁻¹ b`. -/
theorem aff_inv {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det ≠ 0)
    (b x : Fin 2 → ℝ) :
    aff A⁻¹ (-(A⁻¹ *ᵥ b)) (aff A b x) = x ∧
    aff A b (aff A⁻¹ (-(A⁻¹ *ᵥ b)) x) = x := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr h
  constructor
  · simp only [aff, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
    abel
  · simp only [aff, Matrix.mulVec_add, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    abel

/-- **The affine group.** The affine maps `x ↦ A x + b` with `det A ≠ 0`
form a group under composition. -/
theorem aff_group : ∃ G : Subgroup (Equiv.Perm (Fin 2 → ℝ)),
    ∀ f, f ∈ G ↔ ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      A.det ≠ 0 ∧ ∀ x, f x = aff A b x := by
  refine ⟨{ carrier := {f | ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
              (b : Fin 2 → ℝ), A.det ≠ 0 ∧ ∀ x, f x = aff A b x}
            mul_mem' := ?_
            one_mem' := ⟨1, 0, by simp, fun x => by simp [aff]⟩
            inv_mem' := ?_ }, fun f => Iff.rfl⟩
  · rintro f g ⟨A, b, hA, hf⟩ ⟨A', b', hA', hg⟩
    refine ⟨A * A', A *ᵥ b' + b, ?_, fun x => ?_⟩
    · rw [det_mul]
      exact mul_ne_zero hA hA'
    · rw [Equiv.Perm.mul_apply, hg, hf, aff_comp]
  · rintro f ⟨A, b, hA, hf⟩
    refine ⟨A⁻¹, -(A⁻¹ *ᵥ b), left_ne_zero_of_mul_eq_one
      (Matrix.det_nonsing_inv_mul_det A (isUnit_iff_ne_zero.mpr hA)),
      fun x => ?_⟩
    rw [Equiv.Perm.inv_eq_iff_eq, hf, (aff_inv hA b x).2]

/-- **The order matters.** A quarter turn and then the translation by
`(1, 0)` take `0` to `(1, 0)`; in the other order they take it to `(0, 1)`. -/
theorem order_matters :
    aff 1 ![1, 0] (aff !![0, -1; 1, 0] 0 0) = ![1, 0] ∧
    aff !![0, -1; 1, 0] 0 (aff 1 ![1, 0] 0) = ![0, 1] := by
  constructor <;> ext i <;> fin_cases i <;> simp [aff]

/-- An affine map keeps the ratio in which a point divides a segment. It moves
differences of points by the matrix alone, so it carries equal (or
proportional) vectors to equal (or proportional) ones. -/
theorem aff_segment (A : Matrix (Fin 2) (Fin 2) ℝ) (b p q : Fin 2 → ℝ)
    (t : ℝ) :
    aff A b ((1 - t) • p + t • q) = (1 - t) • aff A b p + t • aff A b q ∧
    aff A b q - aff A b p = A *ᵥ (q - p) ∧
    ∀ p' q' : Fin 2 → ℝ, q' - p' = t • (q - p) →
      aff A b q' - aff A b p' = t • (aff A b q - aff A b p) := by
  have h1 : ∀ u v : Fin 2 → ℝ, aff A b u - aff A b v = A *ᵥ (u - v) := by
    intro u v
    simp only [aff, Matrix.mulVec_sub]
    abel
  refine ⟨?_, h1 q p, ?_⟩
  · simp only [aff, Matrix.mulVec_add, Matrix.mulVec_smul]
    module
  · intro p' q' h
    rw [h1, h1, h, Matrix.mulVec_smul]

/-- **Lines go to lines, parallel lines to parallel lines.** For `det A ≠ 0`
the line through `p` with the direction `u` goes onto the line through the
image of `p` with the direction `A u`, which is not zero and does not depend
on `p`. -/
theorem aff_line {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det ≠ 0)
    (b p : Fin 2 → ℝ) {u : Fin 2 → ℝ} (hu : u ≠ 0) :
    A *ᵥ u ≠ 0 ∧ aff A b '' {x | ∃ s : ℝ, x = p + s • u} =
      {x | ∃ s : ℝ, x = aff A b p + s • A *ᵥ u} := by
  have e : ∀ s : ℝ, aff A b (p + s • u) = aff A b p + s • A *ᵥ u := by
    intro s
    simp only [aff, Matrix.mulVec_add, Matrix.mulVec_smul]
    module
  refine ⟨fun h0 => hu (Matrix.eq_zero_of_mulVec_eq_zero h h0), ?_⟩
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, e s⟩
  · rintro ⟨s, rfl⟩
    exact ⟨p + s • u, ⟨s, rfl⟩, e s⟩

/-- The oriented area of the triangle `p q r`. -/
noncomputable def tri (p q r : Fin 2 → ℝ) : ℝ := area (q - p) (r - p) / 2

/-- An affine map multiplies every area by the same factor `det A`, so it
keeps the ratios of areas. -/
theorem aff_area (A : Matrix (Fin 2) (Fin 2) ℝ) (b p q r : Fin 2 → ℝ) :
    tri (aff A b p) (aff A b q) (aff A b r) = A.det * tri p q r := by
  have h : ∀ u v : Fin 2 → ℝ, aff A b u - aff A b v = A *ᵥ (u - v) := by
    intro u v
    simp only [aff, Matrix.mulVec_sub]
    abel
  rw [tri, h, h, area_det, tri]
  ring

open MeasureTheory in
/-- **The factor of area, for every figure.** The affine map `x ↦ A x + b`
multiplies the area (Lebesgue's measure) of every set by `|det A|`. -/
theorem area_image (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (s : Set (Fin 2 → ℝ)) :
    volume (aff A b '' s) = ENNReal.ofReal |A.det| * volume s := by
  have h : aff A b '' s = (fun x => x + b) '' (A.mulVecLin '' s) := by
    rw [Set.image_image]
    rfl
  rw [h, Set.image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap, Matrix.det_mulVecLin]

open MeasureTheory in
private theorem disc_volume :
    volume {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} = ENNReal.ofReal π := by
  have h : {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 < 1} =
      (WithLp.toLp 2) ⁻¹' (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_ball_zero_iff,
      EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_lt' one_pos, one_pow]
  rw [h, (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    Metric.isOpen_ball.measurableSet.nullMeasurableSet,
    EuclideanSpace.volume_ball_fin_two]
  simp

open MeasureTheory in
/-- **The worked example.** The unit disc goes to a figure of the area
`|det A| π`; for the matrix with the rows `(3, 1)`, `(1, 2)` it is `5 π`,
which is `15.71` to two digits. -/
theorem disc_image (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) :
    volume (aff A b '' {x | x 0 ^ 2 + x 1 ^ 2 < 1}) =
      ENNReal.ofReal (|A.det| * π) ∧ !![3, 1; 1, (2 : ℝ)].det = 5 ∧
    |5 * π - 15.71| < 0.005 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [area_image, disc_volume, ENNReal.ofReal_mul (abs_nonneg _)]
  · norm_num [det_fin_two_of]
  · have h1 := pi_gt_d4
    have h2 := pi_lt_d4
    rw [abs_lt]
    constructor <;> linarith

/-- **What is lost.** The shear `(x, y) ↦ (x + y, y)` takes the perpendicular
unit vectors `(1, 0)`, `(0, 1)` to `(1, 0)`, `(1, 1)`: the length of the
second one is now `√2`, and the angle `45°`. -/
theorem shear_loses :
    !![1, 1; 0, 1] *ᵥ ![1, 0] = ![1, (0 : ℝ)] ∧
    !![1, 1; 0, 1] *ᵥ ![0, 1] = ![1, (1 : ℝ)] ∧
    ![1, (0 : ℝ)] ⬝ᵥ ![0, 1] = 0 ∧
    √(![1, (1 : ℝ)] ⬝ᵥ ![1, 1]) = √2 ∧
    ![1, (0 : ℝ)] ⬝ᵥ ![1, 1] = 1 * √2 * cos (π / 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · simp
  · simp; norm_num
  · rw [cos_pi_div_four, one_mul, mul_div_assoc', Real.mul_self_sqrt
      (by norm_num)]
    simp

/-- **The medians of every triangle meet in one point**, `(p + q + r) / 3`,
which divides each of them in the ratio `2 : 1` from the vertex. The three
triangles between this point and the sides have equal areas. -/
theorem medians (p q r : Fin 2 → ℝ) :
    ((1 / 3 : ℝ) • (p + q + r) =
        (1 - 2 / 3 : ℝ) • p + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (q + r)) ∧
      (1 / 3 : ℝ) • (p + q + r) =
        (1 - 2 / 3 : ℝ) • q + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (r + p)) ∧
      (1 / 3 : ℝ) • (p + q + r) =
        (1 - 2 / 3 : ℝ) • r + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • (p + q))) ∧
    tri ((1 / 3 : ℝ) • (p + q + r)) q r = tri p q r / 3 ∧
    tri p ((1 / 3 : ℝ) • (p + q + r)) r = tri p q r / 3 ∧
    tri p q ((1 / 3 : ℝ) • (p + q + r)) = tri p q r / 3 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · module
  · module
  · module
  all_goals
    simp only [tri, area, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul]
    ring

/-- The matrix with the columns `u` and `v`. -/
private def cols (u v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u 0, v 0; u 1, v 1]

private theorem cols_mulVec (u v : Fin 2 → ℝ) :
    cols u v *ᵥ ![1, 0] = u ∧ cols u v *ᵥ ![0, 1] = v := by
  constructor <;> ext i <;> fin_cases i <;> simp [cols]

private theorem eq_cols {M : Matrix (Fin 2) (Fin 2) ℝ} {u v : Fin 2 → ℝ}
    (hu : M *ᵥ ![1, 0] = u) (hv : M *ᵥ ![0, 1] = v) : M = cols u v := by
  subst hu hv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cols]

/-- **Three points decide.** If `p`, `q`, `r` do not lie on one line, then
for any three points `p'`, `q'`, `r'` there is exactly one affine map with
`p ↦ p'`, `q ↦ q'`, `r ↦ r'`. -/
theorem three_points {p q r : Fin 2 → ℝ} (h : area (q - p) (r - p) ≠ 0)
    (p' q' r' : Fin 2 → ℝ) :
    ∃! f : Matrix (Fin 2) (Fin 2) ℝ × (Fin 2 → ℝ),
      aff f.1 f.2 p = p' ∧ aff f.1 f.2 q = q' ∧ aff f.1 f.2 r = r' := by
  have hd : (cols (q - p) (r - p)).det ≠ 0 := by
    have : (cols (q - p) (r - p)).det = area (q - p) (r - p) := by
      rw [cols, det_fin_two_of, area]
      ring
    rwa [this]
  have hu : IsUnit (cols (q - p) (r - p)).det := isUnit_iff_ne_zero.mpr hd
  set U := cols (q - p) (r - p) with hU
  set A := cols (q' - p') (r' - p') * U⁻¹ with hA
  have e1 : A *ᵥ (q - p) = q' - p' := by
    have h1 : U *ᵥ ![1, 0] = q - p := (cols_mulVec _ _).1
    rw [← h1, Matrix.mulVec_mulVec, hA, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    exact (cols_mulVec _ _).1
  have e2 : A *ᵥ (r - p) = r' - p' := by
    have h1 : U *ᵥ ![0, 1] = r - p := (cols_mulVec _ _).2
    rw [← h1, Matrix.mulVec_mulVec, hA, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    exact (cols_mulVec _ _).2
  refine ⟨(A, p' - A *ᵥ p), ⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [aff]
    abel
  · have : A *ᵥ q = A *ᵥ p + (q' - p') := by
      rw [← e1, Matrix.mulVec_sub]
      abel
    simp only [aff, this]
    abel
  · have : A *ᵥ r = A *ᵥ p + (r' - p') := by
      rw [← e2, Matrix.mulVec_sub]
      abel
    simp only [aff, this]
    abel
  · rintro ⟨B, b⟩ ⟨h1, h2, h3⟩
    simp only [aff] at h1 h2 h3
    have f1 : B *ᵥ (q - p) = q' - p' := by
      rw [Matrix.mulVec_sub, ← h1, ← h2]
      abel
    have f2 : B *ᵥ (r - p) = r' - p' := by
      rw [Matrix.mulVec_sub, ← h1, ← h3]
      abel
    have hB : B * U = cols (q' - p') (r' - p') := by
      apply eq_cols
      · rw [← Matrix.mulVec_mulVec, (cols_mulVec _ _).1, f1]
      · rw [← Matrix.mulVec_mulVec, (cols_mulVec _ _).2, f2]
    have hBA : B = A := by
      rw [hA, ← hB, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu,
        Matrix.mul_one]
    subst hBA
    refine Prod.ext rfl ?_
    simp only
    rw [← h1]
    abel

/-- **Three points on one line do not decide.** No affine map takes `0`,
`(1, 0)`, `(2, 0)` to `0`, `(1, 0)`, `(0, 1)`, and two different maps, the
identity and `(x, y) ↦ (x, 2 y)`, keep all three. -/
theorem three_on_a_line :
    (¬ ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      aff A b ![0, 0] = ![0, 0] ∧ aff A b ![1, 0] = ![1, 0] ∧
      aff A b ![2, 0] = ![0, 1]) ∧
    (∀ t : ℝ, aff 1 0 ![t, 0] = ![t, 0] ∧
      aff !![1, 0; 0, 2] 0 ![t, 0] = ![t, 0]) ∧
    aff 1 0 ![0, 1] ≠ aff !![1, 0; 0, 2] 0 ![0, (1 : ℝ)] := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, b, h0, h1, h2⟩
    have a0 := congrFun h0 1
    have a1 := congrFun h1 1
    have a2 := congrFun h2 1
    simp [aff] at a0 a1 a2
    rw [a0] at a1 a2
    linarith
  · intro t
    constructor <;> ext i <;> fin_cases i <;> simp [aff]
  · intro h
    have := congrFun h 1
    simp [aff] at this

/-- **The worked example**: `(1, 0)`, `(3, 1)`, `(2, 2)` go to `(2, 2)`,
`(5, 5)`, `(2, 5)`. The matrix takes the two sides to the two sides; the
areas are `3/2` and `9/2`, and `det A = 3`. -/
theorem three_points_example :
    !![2, -1; 1, 1] * !![2, 1; 1, 2] = !![3, 0; 3, (3 : ℝ)] ∧
    aff !![2, -1; 1, 1] ![0, 1] ![1, 0] = ![2, 2] ∧
    aff !![2, -1; 1, 1] ![0, 1] ![3, 1] = ![5, 5] ∧
    aff !![2, -1; 1, 1] ![0, 1] ![2, 2] = ![2, 5] ∧
    tri ![1, 0] ![3, 1] ![2, 2] = 3 / 2 ∧
    tri ![2, 2] ![5, 5] ![2, 5] = 9 / 2 ∧
    !![2, -1; 1, (1 : ℝ)].det = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num
  · ext i; fin_cases i <;> norm_num [aff]
  · ext i; fin_cases i <;> norm_num [aff]
  · ext i; fin_cases i <;> norm_num [aff]
  · norm_num [tri, area]
  · norm_num [tri, area]
  · norm_num [det_fin_two_of]

/-! ## Homogeneous coordinates -/

/-- The matrix of `x ↦ A x + b` in homogeneous coordinates. -/
def hom (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![A 0 0, A 0 1, b 0; A 1 0, A 1 1, b 1; 0, 0, 1]

/-- In homogeneous coordinates an affine map is a matrix acting on the
column `(x, y, 1)`, and composition is the product of the matrices. -/
theorem hom_mul (A A' : Matrix (Fin 2) (Fin 2) ℝ) (b b' x : Fin 2 → ℝ) :
    hom A b *ᵥ ![x 0, x 1, 1] = ![aff A b x 0, aff A b x 1, 1] ∧
    hom A' b' * hom A b = hom (A' * A) (A' *ᵥ b + b') := by
  constructor
  · ext i
    fin_cases i <;>
      simp [hom, aff, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hom, Matrix.mul_apply, Fin.sum_univ_three]

/-- **A translation is a shear one dimension up.** Its matrix `T` slides the
plane at the height `z` in itself by `z b`; `(T - 1)² = 0` and `det T = 1`,
as for a shear of the plane. -/
theorem translation_shear (b : Fin 2 → ℝ) :
    (∀ x y z : ℝ,
      hom 1 b *ᵥ ![x, y, z] = ![x + z * b 0, y + z * b 1, z]) ∧
    (hom 1 b - 1) ^ 2 = 0 ∧ (hom 1 b).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    ext i
    fin_cases i <;>
      simp [hom, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hom, sq, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [hom, det_fin_three]

/-! ## Fixed points -/

/-- **The rotation about the point `c`**: move `c` to `0`, rotate, move
back. The result is `x ↦ R x + (c - R c)`, and it keeps `c`. -/
theorem rotation_about (R : Matrix (Fin 2) (Fin 2) ℝ) (c x : Fin 2 → ℝ) :
    aff 1 c (aff R 0 (aff 1 (-c) x)) = aff R (c - R *ᵥ c) x ∧
    aff R (c - R *ᵥ c) c = c := by
  constructor
  · simp only [aff, Matrix.one_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg]
    abel
  · simp only [aff]
    abel

/-- If `det (I - A) ≠ 0`, the map `x ↦ A x + b` has exactly one fixed point,
`(I - A)⁻¹ b`. -/
theorem fixed_point {A : Matrix (Fin 2) (Fin 2) ℝ} (h : (1 - A).det ≠ 0)
    (b x : Fin 2 → ℝ) : aff A b x = x ↔ x = (1 - A)⁻¹ *ᵥ b := by
  have hu : IsUnit (1 - A).det := isUnit_iff_ne_zero.mpr h
  have e : aff A b x = x ↔ (1 - A) *ᵥ x = b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, aff,
      add_comm, eq_comm]
  rw [e]
  constructor
  · intro hx
    rw [← hx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec]
  · intro hx
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
      Matrix.one_mulVec]

/-- For a rotation `det (I - R) = 2 - 2 cos θ`, which is zero only for a full
turn: every other rotation followed by a translation has one centre. -/
theorem rotation_center (θ : ℝ) :
    (1 - Reflections.rotMat θ).det = 2 - 2 * cos θ ∧
    ((1 - Reflections.rotMat θ).det = 0 ↔ ∃ n : ℤ, n * (2 * π) = θ) := by
  have h : (1 - Reflections.rotMat θ).det = 2 - 2 * cos θ := by
    simp [Reflections.rotMat, det_fin_two]
    linear_combination cos_sq_add_sin_sq θ
  refine ⟨h, ?_⟩
  rw [h, ← cos_eq_one_iff]
  constructor <;> intro h' <;> linarith

/-- **A rotation followed by a translation is a rotation.** If the angle `θ`
is not a full turn, then for every `b` there is exactly one centre `c` for
which `x ↦ R x + b` is the rotation about `c` by the same angle. -/
theorem rotation_moved {θ : ℝ} (h : cos θ ≠ 1) (b : Fin 2 → ℝ) :
    ∃! c : Fin 2 → ℝ, ∀ x, aff (Reflections.rotMat θ) b x =
      aff 1 c (aff (Reflections.rotMat θ) 0 (aff 1 (-c) x)) := by
  set R := Reflections.rotMat θ with hR
  have hd : (1 - R).det ≠ 0 := by
    rw [hR, (rotation_center θ).1]
    intro h'
    apply h
    linarith
  have key : ∀ c, aff R b c = c → ∀ x, aff R b x =
      aff 1 c (aff R 0 (aff 1 (-c) x)) := by
    intro c hc x
    rw [(rotation_about R c x).1]
    have : c - R *ᵥ c = b := by
      rw [sub_eq_iff_eq_add']
      exact hc.symm
    rw [this]
  refine ⟨(1 - R)⁻¹ *ᵥ b, key _ ((fixed_point hd b _).mpr rfl), ?_⟩
  intro c hc
  apply (fixed_point hd b c).mp
  rw [hc c, (rotation_about R c c).1, (rotation_about R c c).2]

/-- **The worked example**: a quarter turn about `0`, then the translation by
`(4, 2)`, is `(x, y) ↦ (4 - y, x + 2)`, the quarter turn about `(1, 3)`. The
points `0` and `(4, 2)` have the same distance `√10` from the centre. -/
theorem center_example :
    (∀ x y : ℝ, aff !![0, -1; 1, 0] ![4, 2] ![x, y] = ![4 - y, x + 2]) ∧
    (∀ x, aff !![0, -1; 1, 0] ![4, 2] x = x ↔ x = ![1, 3]) ∧
    (0 - ![1, 3]) ⬝ᵥ (0 - ![1, (3 : ℝ)]) = 10 ∧
    (![4, 2] - ![1, 3]) ⬝ᵥ (![4, 2] - ![1, (3 : ℝ)]) = 10 := by
  refine ⟨fun x y => ?_, fun x => ⟨fun h => ?_, ?_⟩, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [aff]
    ring
  · have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [aff, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    ext i
    fin_cases i <;> norm_num [aff]
  · norm_num [dotProduct, Fin.sum_univ_two]
  · norm_num [dotProduct, Fin.sum_univ_two]

/-! ## Shears as pairs of mirrors -/

/-- The skew mirror with the axis `y = 0` and the direction `(a, 1)`:
`(x, y) ↦ (x - 2 a y, -y)`. -/
def skew (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, -2 * a; 0, -1]

/-- A skew mirror subtracts `2 y` times its direction `(a, 1)`, keeps its
axis, turns the direction around, is its own inverse and has the determinant
`-1`. -/
theorem skew_mirror (a : ℝ) :
    (∀ v, skew a *ᵥ v = v - (2 * v 1) • ![a, 1]) ∧
    (∀ x : ℝ, skew a *ᵥ ![x, 0] = ![x, 0]) ∧
    skew a *ᵥ ![a, 1] = -![a, 1] ∧ skew a * skew a = 1 ∧
    (skew a).det = -1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro v
    ext i; fin_cases i <;>
      simp [skew, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · intro x
    ext i; fin_cases i <;> simp [skew]
  · ext i; fin_cases i <;> simp [skew]
    ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [skew]
  · simp [skew, det_fin_two_of]

/-- **Two skew mirrors with one axis make a shear**, by `2 (b - a)`. -/
theorem skew_mul (a b : ℝ) : skew b * skew a = !![1, 2 * (b - a); 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [skew]
  ring

/-- **The worked example**: the mirror `(x, y) ↦ (x, -y)` and then the skew
mirror with the direction `(1, 1)` take `(0, 1)` to `(0, -1)` and to `(2, 1)`;
the product is the shear by `2`. -/
theorem skew_example :
    skew 0 *ᵥ ![0, 1] = ![0, -1] ∧ skew 1 *ᵥ ![0, -1] = ![2, 1] ∧
    skew 1 * skew 0 = !![1, 2; 0, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [skew]
  · ext i; fin_cases i <;> simp [skew]
  · rw [skew_mul]
    norm_num

/-- The mirror in the line `x = a`, in homogeneous coordinates. -/
def wall (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 0, 2 * a; 0, 1, 0; 0, 0, 1]

/-- **Two parallel mirrors make a translation**, by `2 (b - a)`. -/
theorem parallel_mirrors (a b : ℝ) :
    (∀ x y : ℝ, wall a *ᵥ ![x, y, 1] = ![2 * a - x, y, 1]) ∧
    wall b * wall a = hom 1 ![2 * (b - a), 0] := by
  constructor
  · intro x y
    ext i
    fin_cases i <;>
      simp [wall, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [wall, hom, Matrix.mul_apply, Fin.sum_univ_three]
    ring

/-- The mirror `x ↦ 2 a - x` of a line, on the column `(x, 1)`, is minus the
skew mirror; in a product of two of them the signs cancel. -/
theorem point_mirror (a b x : ℝ) :
    -skew a *ᵥ ![x, 1] = ![2 * a - x, 1] ∧
    -skew b * -skew a = skew b * skew a := by
  constructor
  · ext i
    fin_cases i <;> simp [skew, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · rw [neg_mul_neg]

/-! ## A rotation from three shears -/

/-- The shear along the first axis: `(x, y) ↦ (x + k y, y)`. -/
def shX (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, k; 0, 1]

/-- The shear along the second axis: `(x, y) ↦ (x, y + k x)`. -/
def shY (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; k, 1]

/-- The product of the three shears, multiplied out, and the two formulas for
the half angle that turn it into a rotation. -/
theorem three_shears_steps (t s θ : ℝ) :
    shX (-t) * shY s * shX (-t) =
      !![1 - t * s, -(t * (2 - t * s)); s, 1 - t * s] ∧
    (cos (θ / 2) ≠ 0 → tan (θ / 2) * sin θ = 1 - cos θ ∧
      tan (θ / 2) * (1 + cos θ) = sin θ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [shX, shY] <;> ring
  · intro h
    have hs : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
      rw [← sin_two_mul]
      ring_nf
    have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
      rw [← cos_two_mul]
      ring_nf
    have h1 := sin_sq_add_cos_sq (θ / 2)
    rw [hs, hc, tan_eq_sin_div_cos]
    constructor
    · field_simp
      linear_combination 2 * h1
    · field_simp
      ring

/-- **A rotation is a product of three shears**, if `θ / 2` has a tangent,
that is, if `cos (θ / 2) ≠ 0`. -/
theorem three_shears {θ : ℝ} (h : cos (θ / 2) ≠ 0) :
    shX (-tan (θ / 2)) * shY (sin θ) * shX (-tan (θ / 2)) =
      Reflections.rotMat θ := by
  have hs : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul]
    ring_nf
  have hc : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
    rw [← cos_two_mul]
    ring_nf
  have h1 := sin_sq_add_cos_sq (θ / 2)
  rw [Reflections.rotMat, hs, hc, tan_eq_sin_div_cos]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shX, shY] <;> field_simp
  · linear_combination -2 * h1
  · linear_combination (2 * sin (θ / 2)) * h1
  · linear_combination -2 * h1

/-- The half-turn is not a product of this form, so the hypothesis on `θ` is
needed; four shears make it. -/
theorem half_turn :
    (∀ p q r : ℝ, shX p * shY q * shX r ≠ -1) ∧
    shX (-2) * shY 1 * shX (-2) * shY 1 = -1 := by
  constructor
  · intro p q r h
    have h1 := congrFun (congrFun h 1) 0
    have h2 := congrFun (congrFun h 1) 1
    simp [shX, shY] at h1 h2
    rw [h1] at h2
    norm_num at h2
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [shX, shY]

/-- Nine terms of the series of the arc tangent at `1/2`. -/
private theorem arctan_half :
    0.463647 < arctan (1 / 2) ∧ arctan (1 / 2) < 0.463648 := by
  set f : ℕ → ℝ := fun n => (1 / 2) ^ (2 * n + 1) / (2 * n + 1 : ℕ) with hf
  have hs := (Real.hasSum_arctan (x := 1 / 2) (by norm_num)).tendsto_sum_nat
  have ht : Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, (-1) ^ i * f i)
      Filter.atTop (nhds (arctan (1 / 2))) := by
    simpa only [hf, mul_div_assoc] using hs
  have ha : Antitone f := by
    apply antitone_nat_of_succ_le
    intro n
    simp only [hf]
    apply div_le_div₀ (by positivity) _ (by positivity) _
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · exact_mod_cast (by omega : 2 * n + 1 ≤ 2 * (n + 1) + 1)
  have h1 := ha.alternating_series_le_tendsto ht 4
  have h2 := ha.tendsto_le_alternating_series ht 4
  norm_num [hf, Finset.sum_range_succ] at h1 h2
  constructor <;> linarith

/-- **The worked example**, `tan (θ / 2) = 1/2`: the sine is `4/5`, the cosine
`3/5`, the angle `53.13°`. The three shears with the factors `-1/2`, `4/5`,
`-1/2` take the point `(1, 2)` to `(0, 2)`, again to `(0, 2)`, and to
`(-1, 2)`; their product is the rotation. -/
theorem three_shears_example {θ : ℝ} (hθ : θ = 2 * arctan (1 / 2)) :
    (tan (θ / 2) = 1 / 2 ∧ sin θ = 4 / 5 ∧ cos θ = 3 / 5 ∧
      |θ * (180 / π) - 53.13| < 0.005) ∧
    shX (-(1 / 2)) * shY (4 / 5) * shX (-(1 / 2)) =
      !![3 / 5, -(4 / 5); 4 / 5, 3 / 5] ∧
    shX (-(1 / 2)) *ᵥ ![1, 2] = ![0, 2] ∧ shY (4 / 5) *ᵥ ![0, 2] = ![0, 2] ∧
    shX (-(1 / 2)) *ᵥ ![0, 2] = ![-1, 2] := by
  have h2 : θ / 2 = arctan (1 / 2) := by rw [hθ]; ring
  have ht : tan (θ / 2) = 1 / 2 := by rw [h2, tan_arctan]
  have hc : cos (θ / 2) ≠ 0 := by rw [h2]; exact (cos_arctan_pos _).ne'
  obtain ⟨e1, e2⟩ := (three_shears_steps 0 0 θ).2 hc
  rw [ht] at e1 e2
  refine ⟨⟨ht, by linarith, by linarith, ?_⟩, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a1, a2⟩ := arctan_half
    have p1 := pi_gt_d4
    have p2 := pi_lt_d4
    have hπ := pi_pos
    rw [hθ, show 2 * arctan (1 / 2) * (180 / π) - 53.13 =
      (360 * arctan (1 / 2) - 53.13 * π) / π by field_simp; ring, abs_lt]
    constructor
    · rw [lt_div_iff₀ hπ]
      linarith
    · rw [div_lt_iff₀ hπ]
      linarith
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [shX, shY]
  · ext i; fin_cases i <;> norm_num [shX]
  · ext i; fin_cases i <;> norm_num [shY]
  · ext i; fin_cases i <;> norm_num [shX]

/-! ## Galileo's shear and Lorentz's squeeze -/

/-- **Velocities add for shears.** Galileo's transformation is the shear
`(t, x) ↦ (t, x + v t)` of the plane of time and place. -/
theorem galileo_add (v w t x : ℝ) :
    shY v *ᵥ ![t, x] = ![t, x + v * t] ∧ shY w * shY v = shY (v + w) := by
  constructor
  · ext i; fin_cases i <;> simp [shY]
    ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [shY]
    ring

/-- The squeeze with the factor `k`, in the coordinates `(t, x)`. -/
noncomputable def squeeze (k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(k + k⁻¹) / 2, (k - k⁻¹) / 2; (k - k⁻¹) / 2, (k + k⁻¹) / 2]

/-- The squeeze multiplies the light direction `(1, 1)` by `k` and the light
direction `(1, -1)` by `1/k`; it is Lorentz's boost of rapidity `ln k`. -/
theorem squeeze_light {k : ℝ} (hk : 0 < k) :
    squeeze k *ᵥ ![1, 1] = k • ![1, 1] ∧
    squeeze k *ᵥ ![1, -1] = k⁻¹ • ![1, -1] ∧
    squeeze k = Lorentz.boost (log k) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [squeeze] <;> ring
  · ext i; fin_cases i <;> simp [squeeze] <;> ring
  · rw [squeeze, Lorentz.boost, cosh_log hk, sinh_log hk]

/-- **Two light lines leave only the squeeze.** If a matrix of determinant
one keeps the directions `(1, 1)` and `(1, -1)`, it multiplies the first by
some `k` and the second by `1/k`: it is the squeeze with the factor `k`. -/
theorem light_lines {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : B.det = 1)
    {k l : ℝ} (h1 : B *ᵥ ![1, 1] = k • ![1, 1])
    (h2 : B *ᵥ ![1, -1] = l • ![1, -1]) : l = k⁻¹ ∧ B = squeeze k := by
  have a := congrFun h1 0
  have b := congrFun h1 1
  have c := congrFun h2 0
  have d := congrFun h2 1
  simp at a b c d
  rw [det_fin_two] at hB
  have e00 : B 0 0 = (k + l) / 2 := by linarith
  have e01 : B 0 1 = (k - l) / 2 := by linarith
  have e10 : B 1 0 = (k - l) / 2 := by linarith
  have e11 : B 1 1 = (k + l) / 2 := by linarith
  have hkl : k * l = 1 := by
    rw [e00, e01, e10, e11] at hB
    linarith
  have hl : l = k⁻¹ := (inv_eq_of_mul_eq_one_right hkl).symm
  refine ⟨hl, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [squeeze, e00, e01, e10, e11, hl]

/-- The squeeze with the factor `k` gives a body at rest the velocity
`v = (k² - 1) / (k² + 1)`, below the speed of light, `1`; conversely
`k² = (1 + v) / (1 - v)`. -/
theorem squeeze_velocity {k v : ℝ} (hk : 0 < k)
    (hv : v = (k ^ 2 - 1) / (k ^ 2 + 1)) :
    (squeeze k *ᵥ ![1, 0]) 1 / (squeeze k *ᵥ ![1, 0]) 0 = v ∧ |v| < 1 ∧
    k ^ 2 = (1 + v) / (1 - v) := by
  have h : 0 < k ^ 2 + 1 := by positivity
  have h2 : 0 < k ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hv]
    simp [squeeze]
    field_simp
  · rw [hv, abs_lt, lt_div_iff₀ h, div_lt_iff₀ h]
    constructor <;> linarith
  · have h1 : 1 - v = 2 / (k ^ 2 + 1) := by rw [hv]; field_simp; ring
    have h3 : 1 + v = 2 * k ^ 2 / (k ^ 2 + 1) := by
      rw [hv]; field_simp; ring
    rw [h1, h3]
    field_simp

/-- **Factors multiply for squeezes**, so their logarithms, the rapidities,
add; the velocities combine to `(v + w) / (1 + v w)`. -/
theorem squeeze_mul {k l v w : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hv : v = (k ^ 2 - 1) / (k ^ 2 + 1))
    (hw : w = (l ^ 2 - 1) / (l ^ 2 + 1)) :
    squeeze k * squeeze l = squeeze (k * l) ∧
    log (k * l) = log k + log l ∧
    ((k * l) ^ 2 - 1) / ((k * l) ^ 2 + 1) = (v + w) / (1 + v * w) := by
  refine ⟨?_, Real.log_mul hk.ne' hl.ne', ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [squeeze] <;> ring
  · have h1 : 0 < k ^ 2 + 1 := by positivity
    have h2 : 0 < l ^ 2 + 1 := by positivity
    have h3 : 0 < (k * l) ^ 2 + 1 := by positivity
    have h4 : 1 + v * w = 2 * ((k * l) ^ 2 + 1) /
        ((k ^ 2 + 1) * (l ^ 2 + 1)) := by
      rw [hv, hw]; field_simp; ring
    have h5 : v + w = 2 * ((k * l) ^ 2 - 1) /
        ((k ^ 2 + 1) * (l ^ 2 + 1)) := by
      rw [hv, hw]; field_simp; ring
    rw [h4, h5]
    field_simp

/-- **The worked example.** The factors `3/2` and `3` belong to the
velocities `5/13` and `4/5`, their product `9/2` to `77/85`; the sum of the
two velocities would be `77/65`, more than the speed of light. -/
theorem velocity_example :
    (((3 / 2 : ℝ) ^ 2 - 1) / ((3 / 2) ^ 2 + 1) = 5 / 13 ∧
      ((3 : ℝ) ^ 2 - 1) / (3 ^ 2 + 1) = 4 / 5 ∧
      ((3 / 2 * 3 : ℝ) ^ 2 - 1) / ((3 / 2 * 3) ^ 2 + 1) = 77 / 85) ∧
    (5 / 13 + 4 / 5 : ℝ) = 77 / 65 ∧ (1 : ℝ) < 77 / 65 := by
  norm_num

/-- **A walker in a train**, `30` and `2` metres per second in units of the
speed of light: Galileo's sum exceeds the exact one by `6.7 · 10⁻¹⁶` of
itself. -/
theorem train_example {v w : ℝ} (hv : v = 30 / 299792458)
    (hw : w = 2 / 299792458) :
    667 / 10 ^ 18 * (v + w) < (v + w) - (v + w) / (1 + v * w) ∧
    (v + w) - (v + w) / (1 + v * w) < 668 / 10 ^ 18 * (v + w) := by
  subst hv hw
  constructor <;> norm_num

/-- **Three traces**: the rotation by `θ` has `2 cos θ`, at most `2` in
absolute value, every shear has `2`, and the squeeze has `k + 1/k`, which is
above `2` unless `k = 1`. -/
theorem three_traces (θ s : ℝ) {k : ℝ} (hk : 0 < k) :
    (Reflections.rotMat θ).trace = 2 * cos θ ∧ |2 * cos θ| ≤ 2 ∧
    (shX s).trace = 2 ∧ (squeeze k).trace = k + k⁻¹ ∧
    (k ≠ 1 → 2 < k + k⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, fun h1 => ?_⟩
  · simp [Reflections.rotMat, trace_fin_two]
    ring
  · rw [abs_mul, abs_two]
    linarith [abs_cos_le_one θ]
  · norm_num [shX, trace_fin_two]
  · simp [squeeze, trace_fin_two]
  · have h2 : 0 < (k - 1) ^ 2 / k :=
      div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h1)) hk
    have h3 : (k - 1) ^ 2 / k = k + k⁻¹ - 2 := by field_simp; ring
    linarith

/-! ## The form that a matrix keeps -/

/-- The form of a matrix: the oriented area of `v` and `A v`. -/
def Q (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) : ℝ :=
  area v (A *ᵥ v)

/-- In coordinates `Q` is a quadratic form, `c x² + (d - a) x y - b y²`. -/
theorem Q_formula (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    Q A ![x, y] =
      A 1 0 * x ^ 2 + (A 1 1 - A 0 0) * x * y - A 0 1 * y ^ 2 := by
  simp [Q, area, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- **The form is kept**: `Q (A v) = det A · Q v`. So for `det A = 1` the
whole orbit `v, A v, A² v, …` lies on one curve `Q = const`. -/
theorem Q_invariant (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    Q A (A *ᵥ v) = A.det * Q A v ∧
    (A.det = 1 → ∀ n : ℕ, Q A (A ^ n *ᵥ v) = Q A v) := by
  have h : ∀ w, Q A (A *ᵥ w) = A.det * Q A w := fun w => area_det A w _
  refine ⟨h v, fun hA n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, h, hA, one_mul, ih]

/-- **Equal areas in equal steps.** For `det A = 1` the triangles with the
corners `0`, `Aⁿ v`, `Aⁿ⁺¹ v` all have the oriented area `Q v / 2`. -/
theorem equal_areas {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1)
    (v : Fin 2 → ℝ) (n : ℕ) :
    tri 0 (A ^ n *ᵥ v) (A ^ (n + 1) *ᵥ v) = Q A v / 2 := by
  rw [pow_succ', ← Matrix.mulVec_mulVec, tri, sub_zero, sub_zero,
    ← (Q_invariant A v).2 h n, Q]

/-- The discriminant of the form is `(tr A)² - 4 det A`, and the form is a
square minus the discriminant times a square (completing the square). -/
theorem Q_discr (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ) :
    (A 1 1 - A 0 0) ^ 2 + 4 * A 1 0 * A 0 1 = A.trace ^ 2 - 4 * A.det ∧
    4 * A 1 0 * Q A ![x, y] =
      (2 * A 1 0 * x + (A 1 1 - A 0 0) * y) ^ 2
        - (A.trace ^ 2 - 4 * A.det) * y ^ 2 := by
  rw [Q_formula, trace_fin_two, det_fin_two]
  constructor <;> ring

/-- For `v ≠ 0` the form vanishes exactly when `A v` is a multiple of `v`:
the directions that `A` keeps. -/
theorem kept_directions (A : Matrix (Fin 2) (Fin 2) ℝ) {v : Fin 2 → ℝ}
    (hv : v ≠ 0) : Q A v = 0 ↔ ∃ t : ℝ, A *ᵥ v = t • v := by
  constructor
  · intro h
    rw [Q, area] at h
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        ext i
        fin_cases i <;> simp [h0, h1]
      refine ⟨(A *ᵥ v) 1 / v 1, ?_⟩
      rw [h0, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
      ext i
      fin_cases i
      · simpa [h0] using h.resolve_left h1
      · simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        rfl
    · refine ⟨(A *ᵥ v) 0 / v 0, ?_⟩
      ext i
      fin_cases i
      · simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
        rfl
      · change (A *ᵥ v) 1 = (A *ᵥ v) 0 / v 0 * v 1
        field_simp
        linear_combination h
  · rintro ⟨t, ht⟩
    rw [Q, ht, area]
    simp
    ring

/-- **How many lines a matrix keeps.** Let `D = (tr A)² - 4 det A`. The form
`Q` vanishes on two different lines through `0` if `D > 0`, on exactly one if
`D = 0` and `A` is not a multiple of the identity, and only at `0` if
`D < 0`. (`area u v = 0` says that `v` lies on the line of `u`.) -/
theorem kept_lines (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (0 < A.trace ^ 2 - 4 * A.det → ∃ u w : Fin 2 → ℝ, area u w ≠ 0 ∧
      ∀ v, Q A v = 0 ↔ area u v = 0 ∨ area w v = 0) ∧
    (A.trace ^ 2 - 4 * A.det = 0 → (¬ ∃ s : ℝ, A = s • 1) →
      ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ ∀ v, Q A v = 0 ↔ area u v = 0) ∧
    (A.trace ^ 2 - 4 * A.det < 0 → ∀ v, Q A v = 0 → v = 0) := by
  have hv : ∀ v : Fin 2 → ℝ, v = ![v 0, v 1] := fun v => by
    ext i; fin_cases i <;> rfl
  have hD : A.trace ^ 2 - 4 * A.det =
      (A 1 1 - A 0 0) ^ 2 + 4 * A 1 0 * A 0 1 := (Q_discr A 0 0).1.symm
  have hQ : ∀ v, 4 * A 1 0 * Q A v =
      (2 * A 1 0 * v 0 + (A 1 1 - A 0 0) * v 1) ^ 2
        - (A.trace ^ 2 - 4 * A.det) * v 1 ^ 2 := fun v => by
    conv_lhs => rw [hv v]
    exact (Q_discr A (v 0) (v 1)).2
  have hQ0 : A 1 0 = 0 → ∀ v, Q A v =
      v 1 * ((A 1 1 - A 0 0) * v 0 - A 0 1 * v 1) := fun hc v => by
    conv_lhs => rw [hv v, Q_formula, hc]
    ring
  refine ⟨fun h => ?_, fun h hs => ?_, fun h v h0 => ?_⟩
  · have hs := Real.sq_sqrt h.le
    have hs0 := Real.sqrt_pos.mpr h
    set s := √(A.trace ^ 2 - 4 * A.det)
    by_cases hc : A 1 0 = 0
    · have hne : A 1 1 - A 0 0 ≠ 0 := by
        intro h0
        rw [hD, h0, hc] at h
        norm_num at h
      refine ⟨![1, 0], ![A 0 1, A 1 1 - A 0 0], ?_, fun v => ?_⟩
      · simpa [area] using hne
      · rw [hQ0 hc v, mul_eq_zero]
        refine or_congr (by simp [area]) ?_
        simp only [area, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor <;> intro h' <;> linarith
    · refine ⟨![-(A 1 1 - A 0 0) + s, 2 * A 1 0],
        ![-(A 1 1 - A 0 0) - s, 2 * A 1 0], ?_, fun v => ?_⟩
      · have : area ![-(A 1 1 - A 0 0) + s, 2 * A 1 0]
            ![-(A 1 1 - A 0 0) - s, 2 * A 1 0] = 4 * A 1 0 * s := by
          simp [area]; ring
        rw [this]
        exact mul_ne_zero (mul_ne_zero four_ne_zero hc) hs0.ne'
      · have hc4 : 4 * A 1 0 ≠ 0 := mul_ne_zero four_ne_zero hc
        rw [← mul_eq_zero, ← mul_right_inj' hc4, mul_zero, hQ v, ← hs]
        simp only [area, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor <;> intro h' <;> linear_combination h'
  · by_cases hc : A 1 0 = 0
    · have had : A 1 1 - A 0 0 = 0 := by
        rw [hD, hc, mul_zero, zero_mul, add_zero] at h
        exact pow_eq_zero_iff two_ne_zero |>.mp h
      have hb : A 0 1 ≠ 0 := by
        intro hb
        apply hs
        refine ⟨A 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc]
        linarith
      refine ⟨![1, 0], fun h' => one_ne_zero (congrFun h' 0), fun v => ?_⟩
      rw [hQ0 hc v, had]
      simp [area, hb]
    · refine ⟨![-(A 1 1 - A 0 0), 2 * A 1 0], fun h' => hc ?_, fun v => ?_⟩
      · have := congrFun h' 1
        simpa using this
      · have hc4 : 4 * A 1 0 ≠ 0 := mul_ne_zero four_ne_zero hc
        rw [← mul_right_inj' hc4, mul_zero, hQ v, h, zero_mul, sub_zero,
          pow_eq_zero_iff two_ne_zero]
        simp only [area, Matrix.cons_val_zero, Matrix.cons_val_one]
        constructor <;> intro h' <;> linear_combination -h'
  · have hc : A 1 0 ≠ 0 := by
      intro hc
      rw [hD, hc] at h
      nlinarith [sq_nonneg (A 1 1 - A 0 0)]
    have h1 := hQ v
    rw [h0, mul_zero] at h1
    have h2 : v 1 = 0 := by
      by_contra h3
      have h4 := sq_pos_of_ne_zero h3
      nlinarith [sq_nonneg (2 * A 1 0 * v 0 + (A 1 1 - A 0 0) * v 1),
        mul_pos_of_neg_of_neg h (neg_lt_zero.mpr h4)]
    rw [h2] at h1
    have h5 : v 0 = 0 := by
      have : (2 * A 1 0 * v 0) ^ 2 = 0 := by linarith
      simpa [hc] using this
    ext i
    fin_cases i
    · exact h5
    · exact h2

/-! ## Three types by the trace -/

/-- If `A` acts on the basis `u`, `w` by the matrix `M`, then `P A = M P` in
the coordinates `P` of that basis. -/
private theorem in_basis {A M : Matrix (Fin 2) (Fin 2) ℝ} {u w : Fin 2 → ℝ}
    (h : area u w ≠ 0) (hu : A *ᵥ u = M 0 0 • u + M 1 0 • w)
    (hw : A *ᵥ w = M 0 1 • u + M 1 1 • w) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧ P * A = M * P := by
  have hd : (cols u w).det = area u w := by
    rw [cols, det_fin_two_of, area]
    ring
  have hB : IsUnit (cols u w).det := by
    rw [hd]
    exact isUnit_iff_ne_zero.mpr h
  have hAB : A * cols u w = cols u w * M := by
    have a0 := congrFun hu 0
    have a1 := congrFun hu 1
    have b0 := congrFun hw 0
    have b1 := congrFun hw 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at a0 a1 b0 b1
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cols, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination a0
    · linear_combination b0
    · linear_combination a1
    · linear_combination b1
  refine ⟨(cols u w)⁻¹, left_ne_zero_of_mul_eq_one
    (Matrix.det_nonsing_inv_mul_det _ hB), ?_⟩
  calc (cols u w)⁻¹ * A
      = (cols u w)⁻¹ * (A * cols u w) * (cols u w)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
    _ = M * (cols u w)⁻¹ := by
        rw [hAB, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB,
          Matrix.one_mul]

/-- **Trace between `-2` and `2`: a rotation.** In suitable coordinates `P`
the matrix `A` is the rotation by the angle `θ` with `2 cos θ = tr A`. -/
private theorem rotation_type {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1)
    (ht : |A.trace| < 2) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧
      P * A = Reflections.rotMat (arccos (A.trace / 2)) * P := by
  rw [abs_lt] at ht
  obtain ⟨h1, h2⟩ := ht
  have hpos : 0 < 4 - A.trace ^ 2 := by nlinarith
  set s := √(4 - A.trace ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hpos
  have hs2 : s ^ 2 = 4 - A.trace ^ 2 := Real.sq_sqrt hpos.le
  have hcos : cos (arccos (A.trace / 2)) = A.trace / 2 :=
    cos_arccos (by linarith) (by linarith)
  have hsin : sin (arccos (A.trace / 2)) = s / 2 := by
    rw [sin_arccos, hs, show 1 - (A.trace / 2) ^ 2 =
      (4 - A.trace ^ 2) / 2 ^ 2 by ring, Real.sqrt_div hpos.le,
      Real.sqrt_sq (by norm_num)]
  rw [det_fin_two] at h
  rw [trace_fin_two] at hs2 hcos h1 h2 hpos
  have hc : A 1 0 ≠ 0 := by
    intro hc
    rw [hc] at h
    nlinarith [sq_nonneg (A 0 0 - A 1 1)]
  refine ⟨!![2 * A 1 0, A 1 1 - A 0 0; 0, s], ?_, ?_⟩
  · rw [det_fin_two_of]
    simp [hc, hs0.ne']
  · rw [Reflections.rotMat, hsin, trace_fin_two, hcos]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination (1 / 2) * hs2 - 2 * h
    · ring
    · ring

/-- **Trace `2`: a shear.** If `A` is not the identity, there is a basis
`u`, `w` with `A u = u` and `A w = w + u`. -/
private theorem shear_basis {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1)
    (ht : A.trace = 2) (hA : A ≠ 1) :
    ∃ u w : Fin 2 → ℝ, area u w ≠ 0 ∧ A *ᵥ u = u ∧ A *ᵥ w = w + u := by
  rw [det_fin_two] at h
  rw [trace_fin_two] at ht
  have hd : A 1 1 = 2 - A 0 0 := by linarith
  have hbc : A 0 1 * A 1 0 = -(A 0 0 - 1) ^ 2 := by
    rw [hd] at h
    linear_combination -h
  by_cases hc : A 1 0 = 0
  · have ha : A 0 0 = 1 := by
      rw [hc, mul_zero] at hbc
      nlinarith [sq_nonneg (A 0 0 - 1)]
    have hb : A 0 1 ≠ 0 := by
      intro hb
      apply hA
      ext i j
      fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
      norm_num
    refine ⟨![A 0 1, 0], ![0, 1], ?_, ?_, ?_⟩
    · simp [area, hb]
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, ha, hc]
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, ha, hd]
      norm_num
  · refine ⟨![A 0 0 - 1, A 1 0], ![1, 0], ?_, ?_, ?_⟩
    · simp [area, hc]
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, hd]
      · linear_combination hbc
      · ring
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- **Trace above `2`: a squeeze.** There are a factor `k > 1` with
`k + 1/k = tr A` and a basis `u`, `w` with `A u = k u` and `A w = w / k`. -/
private theorem squeeze_basis {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1)
    (ht : 2 < A.trace) :
    ∃ (k : ℝ) (u w : Fin 2 → ℝ), 1 < k ∧ k + k⁻¹ = A.trace ∧
      area u w ≠ 0 ∧ A *ᵥ u = k • u ∧ A *ᵥ w = k⁻¹ • w := by
  rw [det_fin_two] at h
  have hT : A.trace = A 0 0 + A 1 1 := trace_fin_two A
  have hpos : 0 < A.trace ^ 2 - 4 := by nlinarith
  have hr0 : 0 < √(A.trace ^ 2 - 4) := Real.sqrt_pos.mpr hpos
  have hr2 : √(A.trace ^ 2 - 4) ^ 2 = A.trace ^ 2 - 4 := Real.sq_sqrt hpos.le
  set r := √(A.trace ^ 2 - 4)
  obtain ⟨k, hk⟩ : ∃ k, k = (A.trace + r) / 2 := ⟨_, rfl⟩
  have hk1 : 1 < k := by rw [hk]; linarith
  have hinv : k⁻¹ = (A.trace - r) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [hk]
    linear_combination (-1 / 4) * hr2
  have hq : k * k = (A 0 0 + A 1 1) * k - 1 := by
    rw [← hT, hk]
    linear_combination (1 / 4) * hr2
  have hq' : k⁻¹ * k⁻¹ = (A 0 0 + A 1 1) * k⁻¹ - 1 := by
    rw [← hT, hinv]
    linear_combination (1 / 4) * hr2
  have hne : k - k⁻¹ ≠ 0 := by
    rw [hinv, hk]
    have : (A.trace + r) / 2 - (A.trace - r) / 2 = r := by ring
    rw [this]
    exact hr0.ne'
  have hsum : k + k⁻¹ = A.trace := by rw [hinv, hk]; ring
  by_cases hc : A 1 0 = 0
  · by_cases hb : A 0 1 = 0
    · have h0 : (k - A 0 0) * (k - A 1 1) = 0 := by
        rw [hc] at h
        linear_combination hq + h
      rcases mul_eq_zero.mp h0 with h1 | h1
      · have ha : A 0 0 = k := by linarith
        have hd : A 1 1 = k⁻¹ := by linarith
        refine ⟨k, ![1, 0], ![0, 1], hk1, hsum, ?_, ?_, ?_⟩
        · simp [area]
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ha, hc]
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, hd, hb]
      · have hd : A 1 1 = k := by linarith
        have ha : A 0 0 = k⁻¹ := by linarith
        refine ⟨k, ![0, 1], ![1, 0], hk1, hsum, ?_, ?_, ?_⟩
        · simp [area]
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, hd, hb]
        · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, ha, hc]
    · refine ⟨k, ![A 0 1, k - A 0 0], ![A 0 1, k⁻¹ - A 0 0], hk1, hsum,
        ?_, ?_, ?_⟩
      · have : area ![A 0 1, k - A 0 0] ![A 0 1, k⁻¹ - A 0 0] =
            -(A 0 1 * (k - k⁻¹)) := by simp [area]; ring
        rw [this]
        exact neg_ne_zero.mpr (mul_ne_zero hb hne)
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
        · ring
        · linear_combination -hq - h
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
        · ring
        · linear_combination -hq' - h
  · refine ⟨k, ![k - A 1 1, A 1 0], ![k⁻¹ - A 1 1, A 1 0], hk1, hsum,
      ?_, ?_, ?_⟩
    · have : area ![k - A 1 1, A 1 0] ![k⁻¹ - A 1 1, A 1 0] =
          A 1 0 * (k - k⁻¹) := by simp [area]; ring
      rw [this]
      exact mul_ne_zero hc hne
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      · linear_combination -hq - h
      · ring
    · ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      · linear_combination -hq' - h
      · ring

/-- **Trace `2`: a shear.** If `A` is not the identity, then in suitable
coordinates `P` it is the shear `(X, Y) ↦ (X + Y, Y)`. -/
private theorem shear_type {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1)
    (ht : A.trace = 2) (hA : A ≠ 1) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧ P * A = shX 1 * P := by
  obtain ⟨u, w, huw, hu, hw⟩ := shear_basis h ht hA
  apply in_basis huw
  · simp [shX, hu]
  · simp [shX, hw, add_comm]

/-- **Trace above `2`: a squeeze.** In suitable coordinates `P` the matrix is
`(X, Y) ↦ (k X, Y / k)`, with the factor `k > 1` for which
`k + 1/k = tr A`. -/
private theorem squeeze_type {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1)
    (ht : 2 < A.trace) :
    ∃ (k : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ), 1 < k ∧ k + k⁻¹ = A.trace ∧
      P.det ≠ 0 ∧ P * A = !![k, 0; 0, k⁻¹] * P := by
  obtain ⟨k, u, w, hk, hs, huw, hu, hw⟩ := squeeze_basis h ht
  obtain ⟨P, hP, hPA⟩ := in_basis (A := A) (M := !![k, 0; 0, k⁻¹]) huw
    (by simp [hu]) (by simp [hw])
  exact ⟨k, P, hk, hs, hP, hPA⟩

private theorem to_basis {A P M : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : P.det ≠ 0) (h : P * A = M * P) :
    P⁻¹.det ≠ 0 ∧ P⁻¹⁻¹ * A * P⁻¹ = M := by
  have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  refine ⟨left_ne_zero_of_mul_eq_one (Matrix.det_nonsing_inv_mul_det P hu),
    ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv P hu, h, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- **The three types.** A real matrix `A` of determinant one, other than `1`
and `-1`, has in a suitable basis (the columns of `P`) the matrix of a
rotation if `|tr A| < 2`, plus or minus that of a shear if `tr A = ± 2`, and
plus or minus that of a squeeze if `|tr A| > 2`; the trace gives the angle,
the factor and the sign. -/
theorem three_types {A : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det = 1)
    (h1 : A ≠ 1) (h2 : A ≠ -1) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧
      ((|A.trace| < 2 ∧ ∃ θ, 2 * cos θ = A.trace ∧
          P⁻¹ * A * P = Reflections.rotMat θ) ∨
       (A.trace = 2 ∧ P⁻¹ * A * P = !![1, 1; 0, 1]) ∨
       (A.trace = -2 ∧ P⁻¹ * A * P = -!![1, 1; 0, 1]) ∨
       (2 < A.trace ∧ ∃ k, 1 < k ∧ k + k⁻¹ = A.trace ∧
          P⁻¹ * A * P = !![k, 0; 0, k⁻¹]) ∨
       (A.trace < -2 ∧ ∃ k, 1 < k ∧ k + k⁻¹ = -A.trace ∧
          P⁻¹ * A * P = -!![k, 0; 0, k⁻¹])) := by
  have hn : (-A).det = 1 := by rw [det_neg, h]; simp
  have hneg : ∀ {P M : Matrix (Fin 2) (Fin 2) ℝ}, P * -A = M * P →
      P * A = -M * P := by
    intro P M hP
    rw [Matrix.neg_mul, ← hP, Matrix.mul_neg, neg_neg]
  rcases lt_trichotomy |A.trace| 2 with ht | ht | ht
  · obtain ⟨P, hP, hPA⟩ := rotation_type h ht
    have ht' := abs_lt.mp ht
    obtain ⟨hB, hBA⟩ := to_basis hP hPA
    refine ⟨P⁻¹, hB, Or.inl ⟨ht, _, ?_, hBA⟩⟩
    rw [cos_arccos (by linarith) (by linarith)]
    ring
  · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2)).mp ht with h' | h'
    · obtain ⟨P, hP, hPA⟩ := shear_type h h' h1
      obtain ⟨hB, hBA⟩ := to_basis hP hPA
      exact ⟨P⁻¹, hB, Or.inr (Or.inl ⟨h', hBA⟩)⟩
    · obtain ⟨P, hP, hPA⟩ := shear_type hn (by rw [trace_neg, h', neg_neg])
        (fun e => h2 (by rw [← e, neg_neg]))
      obtain ⟨hB, hBA⟩ := to_basis hP (hneg hPA)
      exact ⟨P⁻¹, hB, Or.inr (Or.inr (Or.inl ⟨h', hBA⟩))⟩
  · rcases lt_abs.mp ht with h' | h'
    · obtain ⟨k, P, hk, hs, hP, hPA⟩ := squeeze_type h h'
      obtain ⟨hB, hBA⟩ := to_basis hP hPA
      exact ⟨P⁻¹, hB, Or.inr (Or.inr (Or.inr (Or.inl
        ⟨h', k, hk, hs, hBA⟩)))⟩
    · obtain ⟨k, P, hk, hs, hP, hPA⟩ := squeeze_type hn
        (by rw [trace_neg]; exact h')
      obtain ⟨hB, hBA⟩ := to_basis hP (hneg hPA)
      exact ⟨P⁻¹, hB, Or.inr (Or.inr (Or.inr (Or.inr
        ⟨by linarith, k, hk, by rw [hs, trace_neg], hBA⟩)))⟩

/-- **The curves.** If `A` has the matrix `M` in the basis `P`, then its form
at the vector with the new coordinates `(X, Y)` is `det P` times the form of
`M`. For the rotation, the shear and the squeeze that is a constant times
`X² + Y²`, `Y²` and `X Y`. -/
theorem type_curves {A P M : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.det ≠ 0)
    (h : P⁻¹ * A * P = M) (w : Fin 2 → ℝ) (θ k X Y : ℝ) :
    Q A (P *ᵥ w) = P.det * Q M w ∧
    Q (Reflections.rotMat θ) ![X, Y] = sin θ * (X ^ 2 + Y ^ 2) ∧
    Q !![1, 1; 0, 1] ![X, Y] = -Y ^ 2 ∧
    Q !![k, 0; 0, k⁻¹] ![X, Y] = -(k - k⁻¹) * (X * Y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hAP : A * P = P * M := by
      rw [← h, Matrix.mul_assoc, ← Matrix.mul_assoc P,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hP),
        Matrix.one_mul]
    rw [Q, Q, ← area_det, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAP]
  · rw [Q_formula]
    simp [Reflections.rotMat]
    ring
  · rw [Q_formula]
    simp
  · rw [Q_formula]
    simp
    ring

/-- **Determinant one is needed.** For `(x, y) ↦ (2 x, y)`, with the trace
`3`, each step doubles the form, so the orbit leaves its curve; and a mirror
has the trace `0` but in no basis the matrix of a rotation. -/
theorem det_needed :
    (!![2, 0; 0, (1 : ℝ)].trace = 3 ∧ ∀ v, Q !![2, 0; 0, (1 : ℝ)]
      (!![2, 0; 0, (1 : ℝ)] *ᵥ v) = 2 * Q !![2, 0; 0, (1 : ℝ)] v) ∧
    ∀ α : ℝ, (Reflections.reflMat α).trace = 0 ∧
      ¬ ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (θ : ℝ), P.det ≠ 0 ∧
        P⁻¹ * Reflections.reflMat α * P = Reflections.rotMat θ := by
  refine ⟨⟨?_, ?_⟩, fun α => ⟨?_, ?_⟩⟩
  · norm_num [trace_fin_two]
  · intro v
    rw [Q, area_det, Q]
    norm_num [det_fin_two_of]
  · simp [Reflections.reflMat, trace_fin_two]
  · rintro ⟨P, θ, hP, h⟩
    have h' := congrArg Matrix.det h
    rw [det_mul, det_mul, mul_right_comm,
      Matrix.det_nonsing_inv_mul_det P (isUnit_iff_ne_zero.mpr hP), one_mul,
      (five_maps 0 α 0 0 0 0 0 0).2.1.2,
      (five_maps θ 0 0 0 0 0 0 0).1.2] at h'
    norm_num at h'

/-- **The trace of a velocity.** If a path of matrices starts from the
identity at `s = 0` with the velocity `X` (entry by entry), its factor of area
changes there with the speed `tr X`. -/
theorem area_speed {M : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {X : Matrix (Fin 2) (Fin 2) ℝ} (h0 : M 0 = 1)
    (h : ∀ i j, HasDerivAt (fun s => M s i j) (X i j) 0) :
    HasDerivAt (fun s => (M s).det) X.trace 0 := by
  have h1 := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have e : (fun s => (M s).det) =
      fun s => M s 0 0 * M s 1 1 - M s 0 1 * M s 1 0 := by
    funext s
    exact det_fin_two _
  rw [e]
  convert h1 using 1
  simp [h0, Matrix.trace, Fin.sum_univ_two]

/-- **The three types as flows.** The rotation by `s`, the shear by `s` and
the squeeze with the factor `eˢ` start from the identity at `s = 0`. Their
velocities there (entry by entry) have the trace `0`, since no area changes,
and the determinants `1`, `0`, `-1`. -/
theorem flow_velocities :
    (Reflections.rotMat 0 = 1 ∧ ∀ i j, HasDerivAt
      (fun s => Reflections.rotMat s i j) (!![0, -1; 1, (0 : ℝ)] i j) 0) ∧
    (shX 0 = 1 ∧ ∀ i j, HasDerivAt
      (fun s => shX s i j) (!![0, 1; 0, (0 : ℝ)] i j) 0) ∧
    (squeeze (exp 0) = 1 ∧ ∀ i j, HasDerivAt
      (fun s => squeeze (exp s) i j) (!![0, 1; 1, (0 : ℝ)] i j) 0) ∧
    (!![0, -1; 1, (0 : ℝ)].trace = 0 ∧ !![0, 1; 0, (0 : ℝ)].trace = 0 ∧
      !![0, 1; 1, (0 : ℝ)].trace = 0) ∧
    !![0, -1; 1, (0 : ℝ)].det = 1 ∧ !![0, 1; 0, (0 : ℝ)].det = 0 ∧
      !![0, 1; 1, (0 : ℝ)].det = -1 := by
  have hc : HasDerivAt cos 0 0 := by simpa using hasDerivAt_cos 0
  have hs : HasDerivAt sin 1 0 := by simpa using hasDerivAt_sin 0
  have h1 : HasDerivAt (fun s : ℝ => exp s) 1 0 := by
    simpa using Real.hasDerivAt_exp 0
  have h2 : HasDerivAt (fun s : ℝ => (exp s)⁻¹) (-1) 0 := by
    simpa using h1.fun_inv (exp_pos 0).ne'
  have h3 := (h1.add h2).div_const 2
  have h4 := (h1.sub h2).div_const 2
  norm_num at h3 h4
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Reflections.rotMat]
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [Reflections.rotMat] using hc
    · simpa [Reflections.rotMat] using hs.fun_neg
    · simpa [Reflections.rotMat] using hs
    · simpa [Reflections.rotMat] using hc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [shX]
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [shX] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [shX] using hasDerivAt_id' (0 : ℝ)
    · simpa [shX] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [shX] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [squeeze]
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [squeeze] using h3
    · simpa [squeeze] using h4
    · simpa [squeeze] using h4
    · simpa [squeeze] using h3
  · simp [Matrix.trace, Fin.sum_univ_two]
  · simp [det_fin_two_of]
  · simp [det_fin_two_of]
  · simp [det_fin_two_of]

/-- **The sign of the trace.** The matrix `-A` has the same determinant, the
opposite trace and the opposite form, so it keeps the same curves. -/
theorem neg_type (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) :
    (-A).det = A.det ∧ (-A).trace = -A.trace ∧ Q (-A) v = -Q A v := by
  refine ⟨by simp [det_fin_two], trace_neg A, ?_⟩
  simp only [Q, area, Matrix.neg_mulVec, Pi.neg_apply]
  ring

/-- The orbit of `-A` is the orbit of `A` with a half-turn at every second
point; for `-A` with the rows `(-2, -1)`, `(-1, -1)` it runs through
`(1, 0)`, `(-2, -1)`, `(5, 3)`, `(-13, -8)`. -/
theorem neg_orbit (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (n : ℕ) :
    (-A) ^ n *ᵥ v = (-1 : ℝ) ^ n • (A ^ n *ᵥ v) ∧
    !![-2, -1; -1, -1] *ᵥ ![1, 0] = ![-2, (-1 : ℝ)] ∧
    !![-2, -1; -1, -1] *ᵥ ![-2, -1] = ![5, (3 : ℝ)] ∧
    !![-2, -1; -1, -1] *ᵥ ![5, 3] = ![-13, (-8 : ℝ)] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.even_or_odd n with hn | hn
    · rw [hn.neg_pow, hn.neg_one_pow, one_smul]
    · rw [hn.neg_pow, hn.neg_one_pow, Matrix.neg_mulVec, neg_one_smul]
  all_goals ext i; fin_cases i <;> norm_num

/-! ## Three orbits of `(1, 0)` -/

/-- **Trace `1`.** The form is `x² + x y + y²`; the orbit of `(1, 0)` begins
with `(0, 1)`, `(-1, 1)`, and `A³ = -1`, so the orbit of every point closes
after six steps. In the coordinates `X = 2 x + y`, `Y = √3 y` the matrix is
the rotation by `60°`. -/
theorem orbit_ellipse (x y : ℝ) :
    Q !![0, -1; 1, 1] ![x, y] = x ^ 2 + x * y + y ^ 2 ∧
    !![0, -1; 1, 1] *ᵥ ![1, 0] = ![0, (1 : ℝ)] ∧
    !![0, -1; 1, 1] *ᵥ ![0, 1] = ![-1, (1 : ℝ)] ∧
    !![0, -1; 1, (1 : ℝ)] ^ 3 = -1 ∧ !![0, -1; 1, (1 : ℝ)] ^ 6 = 1 ∧
    !![2, 1; 0, √3].det ≠ 0 ∧ !![2, 1; 0, √3] * !![0, -1; 1, 1] =
      Reflections.rotMat (π / 3) * !![2, 1; 0, √3] := by
  have h3 : !![0, -1; 1, (1 : ℝ)] ^ 3 = -1 := by
    rw [pow_succ, sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, h3, ?_, ?_, ?_⟩
  · rw [Q_formula]
    simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · rw [show 6 = 3 * 2 by norm_num, pow_mul, h3, neg_one_sq]
  · simp [det_fin_two_of]
  · rw [Reflections.rotMat, cos_pi_div_three, sin_pi_div_three]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (1 / 2) * hq
    · ring

/-- **Trace `2`.** The form is `(x - y)²`, and the orbit of `(1, 0)` runs
along the line `x - y = 1` in equal steps `(1, 1)`. -/
theorem orbit_lines (x y : ℝ) (n : ℕ) :
    Q !![2, -1; 1, 0] ![x, y] = (x - y) ^ 2 ∧
    !![2, -1; 1, (0 : ℝ)] ^ n *ᵥ ![1, 0] = ![(n : ℝ) + 1, (n : ℝ)] := by
  constructor
  · rw [Q_formula]
    simp
    ring
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      ext i
      fin_cases i <;> simp
      ring

/-- **Trace `3`.** The form is `x² - x y - y²`, and the orbit of `(1, 0)`
runs along a hyperbola through pairs of Fibonacci numbers. -/
theorem orbit_hyperbola (x y : ℝ) (n : ℕ) :
    Q !![2, 1; 1, 1] ![x, y] = x ^ 2 - x * y - y ^ 2 ∧
    !![2, 1; 1, (1 : ℝ)] ^ n *ᵥ ![1, 0] =
      ![(Nat.fib (2 * n + 1) : ℝ), (Nat.fib (2 * n) : ℝ)] := by
  constructor
  · rw [Q_formula]
    simp
    ring
  · induction n with
    | zero => simp
    | succ n ih =>
      have h2 : Nat.fib (2 * (n + 1)) =
          Nat.fib (2 * n) + Nat.fib (2 * n + 1) := Nat.fib_add_two
      have h3 : Nat.fib (2 * (n + 1) + 1) =
          Nat.fib (2 * n + 1) + Nat.fib (2 * (n + 1)) := Nat.fib_add_two
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, h3, h2]
      ext i
      fin_cases i <;> simp <;> ring

open Filter Topology in
/-- The factor of the third matrix is `k = (3 + √5) / 2`, between `2.618` and
`2.619`: `k + 1/k = 3`, and along the orbit of `(1, 0)` the quotients of
neighbouring first coordinates tend to `k`. -/
theorem fibonacci_factor {k : ℝ} (hk : k = (3 + √5) / 2) :
    k + k⁻¹ = 3 ∧ 2618 / 1000 < k ∧ k < 2619 / 1000 ∧
    Tendsto (fun n : ℕ => (Nat.fib (2 * (n + 1) + 1) : ℝ) /
      Nat.fib (2 * n + 1)) atTop (𝓝 k) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : 0 ≤ √5 := Real.sqrt_nonneg 5
  have hinv : k⁻¹ = (3 - √5) / 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [hk]
    linear_combination (-1 / 4) * h5
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hinv, hk]
    ring
  · have : 2236 / 1000 < √5 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [hk]
    linarith
  · have : √5 < 2238 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    rw [hk]
    linarith
  · have hk2 : k = Real.goldenRatio * Real.goldenRatio := by
      rw [hk, Real.goldenRatio]
      linear_combination (-1 / 4) * h5
    have t := tendsto_fib_succ_div_fib_atTop
    have t1 := t.comp (tendsto_atTop_mono (fun n : ℕ => by omega :
      ∀ n : ℕ, n ≤ 2 * n + 1) tendsto_id)
    have t2 := t.comp (tendsto_atTop_mono (fun n : ℕ => by omega :
      ∀ n : ℕ, n ≤ 2 * n + 2) tendsto_id)
    rw [hk2]
    refine (t2.mul t1).congr fun n => ?_
    have hn : (Nat.fib (2 * n + 1 + 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (by omega)).ne'
    simp only [Function.comp_apply]
    rw [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by ring]
    exact div_mul_div_cancel₀ hn

/-! ## Motions of the plane -/

/-- The length of a vector, `‖x‖ = √⟨x, x⟩`. -/
noncomputable def len (x : Fin 2 → ℝ) : ℝ := √(x ⬝ᵥ x)

private theorem dot_nonneg (x : Fin 2 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]

private theorem dot_zero {x : Fin 2 → ℝ} (h : x ⬝ᵥ x = 0) : x = 0 :=
  dotProduct_self_eq_zero.mp h

private theorem len_eq {x y : Fin 2 → ℝ} : len x = len y ↔ x ⬝ᵥ x = y ⬝ᵥ y :=
  Real.sqrt_inj (dot_nonneg x) (dot_nonneg y)

/-- **A map that keeps all distances is affine.** The motions of the plane
are exactly the maps `x ↦ A x + b` with `Aᵀ A = 1`. -/
theorem motion_affine (f : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    (∀ x y, len (f x - f y) = len (x - y)) ↔
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
      Aᵀ * A = 1 ∧ ∀ x, f x = aff A b x := by
  constructor
  · intro hf
    have hd : ∀ x y, (f x - f y) ⬝ᵥ (f x - f y) = (x - y) ⬝ᵥ (x - y) :=
      fun x y => len_eq.mp (hf x y)
    -- `g` keeps `0` and all lengths, hence all scalar products
    set g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => f x - f 0 with hg
    have g1 : ∀ x, g x ⬝ᵥ g x = x ⬝ᵥ x := by
      intro x
      have h := hd x 0
      rw [sub_zero] at h
      exact h
    have g2 : ∀ x y, g x ⬝ᵥ g y = x ⬝ᵥ y := by
      intro x y
      have e : g x - g y = f x - f y := by simp [hg]
      have h := hd x y
      rw [← e] at h
      simp only [sub_dotProduct, dotProduct_sub, g1] at h
      rw [dotProduct_comm (g y) (g x), dotProduct_comm y x] at h
      linarith
    -- so `g` is linear
    have ga : ∀ x y, g (x + y) = g x + g y := by
      intro x y
      rw [← sub_eq_zero]
      apply dot_zero
      simp only [sub_dotProduct, dotProduct_sub, add_dotProduct,
        dotProduct_add, g2]
      ring
    have gs : ∀ (t : ℝ) x, g (t • x) = t • g x := by
      intro t x
      rw [← sub_eq_zero]
      apply dot_zero
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, g2, smul_eq_mul]
      ring
    let L : (Fin 2 → ℝ) →ₗ[ℝ] Fin 2 → ℝ :=
      { toFun := g, map_add' := ga, map_smul' := gs }
    have hL : ∀ x, LinearMap.toMatrix' L *ᵥ x = g x := fun x => by
      rw [LinearMap.toMatrix'_mulVec]
      rfl
    refine ⟨LinearMap.toMatrix' L, f 0, ?_, fun x => ?_⟩
    · ext i j
      have h := g2 (Pi.single i 1) (Pi.single j 1)
      rw [← hL, ← hL, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec] at h
      simpa [Matrix.one_apply, eq_comm, Pi.single_apply] using h
    · rw [aff, hL]
      simp [hg]
  · rintro ⟨A, b, hA, hf⟩ x y
    rw [len_eq, hf, hf]
    have e : aff A b x - aff A b y = A *ᵥ (x - y) := by
      simp only [aff, Matrix.mulVec_sub]
      abel
    rw [e, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hA,
      Matrix.vecMul_one]

private theorem angle_of {a c : ℝ} (h : a ^ 2 + c ^ 2 = 1) :
    ∃ θ : ℝ, cos θ = a ∧ sin θ = c := by
  have hz : ‖(⟨a, c⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_mk,
      show a * a + c * c = 1 by linarith, Real.sqrt_one]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hz
  have h1 := congrArg Complex.re hθ
  have h2 := congrArg Complex.im hθ
  rw [Complex.exp_ofReal_mul_I_re] at h1
  rw [Complex.exp_ofReal_mul_I_im] at h2
  exact ⟨θ, h1, h2⟩

/-- **A linear map of the plane that keeps lengths is a rotation or a
mirror.** -/
theorem rotation_or_mirror {A : Matrix (Fin 2) (Fin 2) ℝ} (h : Aᵀ * A = 1) :
    (∃ θ, A = Reflections.rotMat θ) ∨ ∃ α, A = Reflections.reflMat α := by
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  have h11 := congrFun (congrFun h 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h11
  obtain ⟨θ, hc, hs⟩ := angle_of (a := A 0 0) (c := A 1 0) (by linarith)
  have hd : (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 = 1 := by
    nlinarith
  have hd' : (A 0 0 * A 1 1 - A 0 1 * A 1 0 - 1) *
      (A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hd' with h1 | h1
  · left
    refine ⟨θ, ?_⟩
    have e1 : A 1 1 - A 0 0 = 0 := by
      nlinarith [sq_nonneg (A 1 1 - A 0 0), sq_nonneg (A 0 1 + A 1 0)]
    have e2 : A 0 1 + A 1 0 = 0 := by
      nlinarith [sq_nonneg (A 1 1 - A 0 0), sq_nonneg (A 0 1 + A 1 0)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Reflections.rotMat, hc, hs] <;> linarith
  · right
    refine ⟨θ / 2, ?_⟩
    have e1 : A 1 1 + A 0 0 = 0 := by
      nlinarith [sq_nonneg (A 1 1 + A 0 0), sq_nonneg (A 0 1 - A 1 0)]
    have e2 : A 0 1 - A 1 0 = 0 := by
      nlinarith [sq_nonneg (A 1 1 + A 0 0), sq_nonneg (A 0 1 - A 1 0)]
    rw [Reflections.reflMat, mul_div_cancel₀ θ two_ne_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hc, hs] <;> linarith

/-- The mirror in the line through `m` at the angle `α`. -/
noncomputable def lineMirror (α : ℝ) (m x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  Reflections.reflMat α *ᵥ (x - m) + m

private theorem refl_sq (α : ℝ) :
    Reflections.reflMat α * Reflections.reflMat α = 1 := by
  have h := cos_sq_add_sin_sq (2 * α)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Reflections.reflMat, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

/-- **The list of the motions.** A motion of the plane is the identity, a
translation, a rotation about a point, a mirror, or a mirror followed by a
translation along its axis (a glide reflection). -/
theorem motion_list {f : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hf : ∀ x y, len (f x - f y) = len (x - y)) :
    (∀ x, f x = x) ∨
    (∃ b : Fin 2 → ℝ, b ≠ 0 ∧ ∀ x, f x = x + b) ∨
    (∃ (θ : ℝ) (c : Fin 2 → ℝ), cos θ ≠ 1 ∧
      ∀ x, f x = Reflections.rotMat θ *ᵥ (x - c) + c) ∨
    (∃ (α : ℝ) (m : Fin 2 → ℝ), ∀ x, f x = lineMirror α m x) ∨
    (∃ (α : ℝ) (m t : Fin 2 → ℝ), t ≠ 0 ∧ Reflections.reflMat α *ᵥ t = t ∧
      ∀ x, f x = lineMirror α m x + t) := by
  obtain ⟨A, b, hA, hf⟩ := (motion_affine f).mp hf
  rcases rotation_or_mirror hA with ⟨θ, rfl⟩ | ⟨α, rfl⟩
  · by_cases hθ : cos θ = 1
    · have hs : sin θ = 0 := by
        have := sin_sq_add_cos_sq θ
        rw [hθ] at this
        nlinarith
      have h1 : Reflections.rotMat θ = 1 := by
        rw [Reflections.rotMat, hθ, hs, neg_zero, Matrix.one_fin_two]
      by_cases hb : b = 0
      · left
        intro x
        rw [hf, aff, h1, hb, Matrix.one_mulVec, add_zero]
      · right; left
        exact ⟨b, hb, fun x => by rw [hf, aff, h1, Matrix.one_mulVec]⟩
    · right; right; left
      obtain ⟨c, hc, -⟩ := rotation_moved hθ b
      refine ⟨θ, c, hθ, fun x => ?_⟩
      rw [hf, hc]
      simp [aff, sub_eq_add_neg]
  · right; right; right
    set S := Reflections.reflMat α with hS
    have hSS : ∀ v : Fin 2 → ℝ, S *ᵥ (S *ᵥ v) = v := by
      intro v
      rw [Matrix.mulVec_mulVec, hS, refl_sq, Matrix.one_mulVec]
    have e : ∀ x, f x = lineMirror α ((1 / 4 : ℝ) • (b - S *ᵥ b)) x +
        (1 / 2 : ℝ) • (b + S *ᵥ b) := by
      intro x
      rw [hf, aff, lineMirror, ← hS]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hSS]
      module
    by_cases ht : (1 / 2 : ℝ) • (b + S *ᵥ b) = 0
    · left
      refine ⟨α, (1 / 4 : ℝ) • (b - S *ᵥ b), fun x => ?_⟩
      rw [e, ht, add_zero]
    · right
      refine ⟨α, _, _, ht, ?_, e⟩
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, hSS, add_comm]

/-- **The points that stay**: of a rotation only its centre, of a mirror the
points of its axis, of a translation and of a glide reflection none. -/
theorem fixed_points (θ α : ℝ) (c m b t x : Fin 2 → ℝ) :
    (cos θ ≠ 1 → (Reflections.rotMat θ *ᵥ (x - c) + c = x ↔ x = c)) ∧
    (lineMirror α m x = x ↔ ∃ s : ℝ, x = m + s • ![cos α, sin α]) ∧
    (b ≠ 0 → x + b ≠ x) ∧
    (t ≠ 0 → Reflections.reflMat α *ᵥ t = t → lineMirror α m x + t ≠ x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hθ
    constructor
    · intro h
      have h' : (1 - Reflections.rotMat θ) *ᵥ (x - c) = 0 := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
        exact (eq_sub_of_add_eq h).symm
      have hd : (1 - Reflections.rotMat θ).det ≠ 0 := by
        rw [(rotation_center θ).1]
        intro h0
        apply hθ
        linarith
      exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero hd h')
    · rintro rfl
      simp
  · rw [lineMirror, ← eq_sub_iff_add_eq]
    constructor
    · intro h
      refine ⟨(x - m) ⬝ᵥ ![cos α, sin α], ?_⟩
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp [Reflections.reflMat, cos_two_mul, sin_two_mul, dotProduct,
        Fin.sum_univ_two] at h0 h1
      ext i
      fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]
      · linear_combination (-1 / 2) * h0
      · have hc := sin_sq_add_cos_sq α
        linear_combination (-1 / 2) * h1 - (x 1 - m 1) * hc
    · rintro ⟨s, rfl⟩
      have hc := sin_sq_add_cos_sq α
      rw [add_sub_cancel_left, Matrix.mulVec_smul]
      congr 1
      ext i
      fin_cases i <;>
        simp [Reflections.reflMat, cos_two_mul, sin_two_mul]
      · linear_combination (2 * cos α) * hc
      · linear_combination (0 : ℝ) * hc
  · intro hb h
    exact hb (left_eq_add.mp h.symm)
  · intro ht hS h
    apply ht
    rw [lineMirror] at h
    have h1 : Reflections.reflMat α *ᵥ (x - m) = x - m - t := by
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm]
      exact h
    have h2 := congrArg (Reflections.reflMat α *ᵥ ·) h1
    simp only [Matrix.mulVec_mulVec, refl_sq, Matrix.one_mulVec] at h2
    rw [Matrix.mulVec_sub, hS, h1, sub_sub (x - m), eq_comm,
      sub_eq_self, ← two_smul ℝ, smul_eq_zero] at h2
    exact h2.resolve_left two_ne_zero

private theorem mirror_two (α β : ℝ) (v : Fin 2 → ℝ) :
    Reflections.reflMat β *ᵥ (Reflections.reflMat α *ᵥ v) =
      Reflections.rotMat (2 * (β - α)) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, Reflections.reflMat_mul]

/-- For every vector there is a mirror through the origin that turns the
vector around. -/
private theorem mirror_flip (b : Fin 2 → ℝ) :
    ∃ γ : ℝ, Reflections.reflMat γ *ᵥ b = -b := by
  obtain ⟨r, φ, h0, h1⟩ : ∃ r φ : ℝ, b 0 = r * cos φ ∧ b 1 = r * sin φ :=
    ⟨‖(⟨b 0, b 1⟩ : ℂ)‖, (⟨b 0, b 1⟩ : ℂ).arg,
      (Complex.norm_mul_cos_arg ⟨b 0, b 1⟩).symm,
      (Complex.norm_mul_sin_arg ⟨b 0, b 1⟩).symm⟩
  refine ⟨φ + π / 2, ?_⟩
  have hc := sin_sq_add_cos_sq φ
  have e : 2 * (φ + π / 2) = 2 * φ + π := by ring
  ext i
  fin_cases i <;>
    simp [Reflections.reflMat, e, cos_add_pi, sin_add_pi, cos_two_mul,
      sin_two_mul, h0, h1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination (-2 * r * cos φ) * hc
  · linear_combination (0 : ℝ) * hc

/-- **The mirror between two points.** Two different points `p`, `q` are
exchanged by a mirror, and this mirror keeps every point that is equally far
from both. -/
theorem mirror_swap {p q : Fin 2 → ℝ} (h : p ≠ q) :
    ∃ (α : ℝ) (m : Fin 2 → ℝ),
      lineMirror α m p = q ∧ lineMirror α m q = p ∧
      ∀ x, len (x - p) = len (x - q) → lineMirror α m x = x := by
  obtain ⟨r, φ, h0, h1⟩ : ∃ r φ : ℝ,
      (p - q) 0 = r * cos φ ∧ (p - q) 1 = r * sin φ :=
    ⟨‖(⟨(p - q) 0, (p - q) 1⟩ : ℂ)‖, (⟨(p - q) 0, (p - q) 1⟩ : ℂ).arg,
      (Complex.norm_mul_cos_arg ⟨(p - q) 0, (p - q) 1⟩).symm,
      (Complex.norm_mul_sin_arg ⟨(p - q) 0, (p - q) 1⟩).symm⟩
  have hr : r ≠ 0 := by
    rintro rfl
    apply h
    rw [← sub_eq_zero]
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hc := sin_sq_add_cos_sq φ
  have e : 2 * (φ + π / 2) = 2 * φ + π := by ring
  -- the mirror with the normal `(cos φ, sin φ)`
  have hS : ∀ v : Fin 2 → ℝ, Reflections.reflMat (φ + π / 2) *ᵥ v =
      v - (2 * (v 0 * cos φ + v 1 * sin φ)) • ![cos φ, sin φ] := by
    intro v
    ext i
    fin_cases i <;>
      simp [Reflections.reflMat, e, cos_add_pi, sin_add_pi, cos_two_mul,
        sin_two_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · ring
    · linear_combination (2 * v 1) * hc
  have hp0 : p 0 = q 0 + r * cos φ := by
    have := h0; simp only [Pi.sub_apply] at this; linarith
  have hp1 : p 1 = q 1 + r * sin φ := by
    have := h1; simp only [Pi.sub_apply] at this; linarith
  refine ⟨φ + π / 2, (1 / 2 : ℝ) • (p + q), ?_, ?_, fun x hx => ?_⟩
  · rw [lineMirror, hS]
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hp0, hp1]
    · linear_combination (-r * cos φ) * hc
    · linear_combination (-r * sin φ) * hc
  · rw [lineMirror, hS]
    refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hp0, hp1]
    · linear_combination (r * cos φ) * hc
    · linear_combination (r * sin φ) * hc
  · have hx' : (x - p) ⬝ᵥ (x - p) = (x - q) ⬝ᵥ (x - q) := by
      have h2 := congrArg (· ^ 2) hx
      simpa only [len, Real.sq_sqrt (dot_nonneg _)] using h2
    simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, hp0, hp1] at hx'
    have hz : (x 0 - (q 0 + r * cos φ / 2)) * cos φ +
        (x 1 - (q 1 + r * sin φ / 2)) * sin φ = 0 := by
      have : r * ((x 0 - (q 0 + r * cos φ / 2)) * cos φ +
          (x 1 - (q 1 + r * sin φ / 2)) * sin φ) = 0 := by
        linear_combination (-1 / 2) * hx'
      exact (mul_eq_zero.mp this).resolve_left hr
    rw [lineMirror, hS]
    have hz' : (x - (1 / 2 : ℝ) • (p + q)) 0 * cos φ +
        (x - (1 / 2 : ℝ) • (p + q)) 1 * sin φ = 0 := by
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
        hp0, hp1]
      linear_combination hz
    rw [hz', mul_zero, zero_smul, sub_zero, sub_add_cancel]

/-- **The medians of an equilateral triangle are the axes of its mirrors.** If
`p` is equally far from `q` and `r`, the mirror that exchanges `q` and `r`
keeps `p` and the middle of `q r`. -/
theorem median_mirror {p q r : Fin 2 → ℝ} (h : q ≠ r)
    (hp : len (p - q) = len (p - r)) :
    ∃ (α : ℝ) (m : Fin 2 → ℝ),
      lineMirror α m q = r ∧ lineMirror α m r = q ∧ lineMirror α m p = p ∧
      lineMirror α m ((1 / 2 : ℝ) • (q + r)) = (1 / 2 : ℝ) • (q + r) := by
  obtain ⟨α, m, h1, h2, h3⟩ := mirror_swap h
  refine ⟨α, m, h1, h2, h3 p hp, h3 _ (len_eq.mpr ?_)⟩
  simp only [dotProduct, Fin.sum_univ_two, Pi.sub_apply, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]
  ring

/-- The product of the mirrors of a list. The last one acts first; each is
given by its angle and a point of its axis. -/
noncomputable def mirrors (l : List (ℝ × (Fin 2 → ℝ))) (x : Fin 2 → ℝ) :
    Fin 2 → ℝ := l.foldr (fun p y => lineMirror p.1 p.2 y) x

/-- A translation is a product of two parallel mirrors. -/
private theorem shift_mirrors (b : Fin 2 → ℝ) : ∃ γ : ℝ, ∀ y,
    lineMirror γ ((1 / 2 : ℝ) • b) (lineMirror γ 0 y) = y + b := by
  obtain ⟨γ, h⟩ := mirror_flip b
  refine ⟨γ, fun y => ?_⟩
  simp only [lineMirror, sub_zero, add_zero, Matrix.mulVec_sub,
    Matrix.mulVec_smul, h, Matrix.mulVec_mulVec, refl_sq, Matrix.one_mulVec]
  module

/-- A rotation is a product of two mirrors through its centre. -/
private theorem turn_mirrors (θ : ℝ) (c x : Fin 2 → ℝ) :
    lineMirror (θ / 2) c (lineMirror 0 c x) =
      Reflections.rotMat θ *ᵥ (x - c) + c := by
  simp only [lineMirror, add_sub_cancel_right, mirror_two]
  rw [sub_zero, mul_div_cancel₀ θ two_ne_zero]

/-- **At most three mirrors**: every motion of the plane is a product of at
most three mirrors. -/
theorem three_mirrors {f : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hf : ∀ x y, len (f x - f y) = len (x - y)) :
    ∃ l : List (ℝ × (Fin 2 → ℝ)), l.length ≤ 3 ∧ ∀ x, f x = mirrors l x := by
  rcases motion_list hf with h | ⟨b, -, h⟩ | ⟨θ, c, -, h⟩ | ⟨α, m, h⟩ |
    ⟨α, m, t, -, -, h⟩
  · exact ⟨[], by simp, fun x => h x⟩
  · obtain ⟨γ, hγ⟩ := shift_mirrors b
    exact ⟨[(γ, (1 / 2 : ℝ) • b), (γ, 0)], by simp, fun x => by
      rw [h]; exact (hγ x).symm⟩
  · exact ⟨[(θ / 2, c), (0, c)], by simp, fun x => by
      rw [h]; exact (turn_mirrors θ c x).symm⟩
  · exact ⟨[(α, m)], by simp, fun x => h x⟩
  · obtain ⟨γ, hγ⟩ := shift_mirrors t
    exact ⟨[(γ, (1 / 2 : ℝ) • t), (γ, 0), (α, m)], by simp, fun x => by
      rw [h]; exact (hγ _).symm⟩

/-- The map `f` is a product of `n` mirrors, and of no fewer. -/
def Needs (n : ℕ) (f : (Fin 2 → ℝ) → Fin 2 → ℝ) : Prop :=
  (∃ l, l.length = n ∧ ∀ x, f x = mirrors l x) ∧
    ∀ l, (∀ x, f x = mirrors l x) → n ≤ l.length

private theorem on_axis (α : ℝ) (m : Fin 2 → ℝ) (s : ℝ) :
    lineMirror α m (m + s • ![cos α, sin α]) = m + s • ![cos α, sin α] :=
  (fixed_points 0 α 0 m 0 0 _).2.1.mpr ⟨s, rfl⟩

/-- **How many mirrors a motion needs**: the identity none, a mirror one, a
rotation and a translation two, a glide reflection three. -/
theorem mirrors_needed (θ α : ℝ) (c m b t : Fin 2 → ℝ) :
    Needs 0 (fun x => x) ∧ Needs 1 (lineMirror α m) ∧
    (cos θ ≠ 1 → Needs 2 fun x => Reflections.rotMat θ *ᵥ (x - c) + c) ∧
    (b ≠ 0 → Needs 2 fun x => x + b) ∧
    (t ≠ 0 → Reflections.reflMat α *ᵥ t = t →
      Needs 3 fun x => lineMirror α m x + t) := by
  have axis : ∀ (β : ℝ) (k : Fin 2 → ℝ), lineMirror β k k = k := by
    intro β k
    simp [lineMirror]
  refine ⟨⟨⟨[], rfl, fun x => rfl⟩, fun l _ => Nat.zero_le _⟩,
    ⟨⟨[(α, m)], rfl, fun x => rfl⟩, fun l hl => ?_⟩, fun hθ => ⟨?_, ?_⟩,
    fun hb => ⟨?_, ?_⟩, fun ht hS => ⟨?_, ?_⟩⟩
  · -- a mirror is not the identity
    cases l with
    | cons p l => simp
    | nil =>
      exfalso
      obtain ⟨s, hs⟩ := (fixed_points 0 α 0 m 0 0 _).2.1.mp
        (hl (m + ![-sin α, cos α]))
      have h0 := congrFun hs 0
      have h1 := congrFun hs 1
      simp at h0 h1
      have hc := sin_sq_add_cos_sq α
      have : (1 : ℝ) = 0 := by
        linear_combination (-1 : ℝ) * hc - sin α * h0 + cos α * h1
      exact one_ne_zero this
  · exact ⟨[(θ / 2, c), (0, c)], rfl, fun x => (turn_mirrors θ c x).symm⟩
  · -- a rotation keeps one point, a mirror many
    intro l hl
    have fix : ∀ x, mirrors l x = x → x = c := fun x hx =>
      (fixed_points θ 0 c 0 0 0 x).1 hθ |>.mp ((hl x).trans hx)
    match l, hl, fix with
    | [], _, fix =>
      exfalso
      have h := congrFun (fix (c + ![1, 0]) rfl) 0
      simp at h
    | [p], _, fix =>
      exfalso
      have h0 := fix p.2 (axis p.1 p.2)
      have h1 := fix (p.2 + (1 : ℝ) • ![cos p.1, sin p.1]) (on_axis _ _ 1)
      rw [h0, add_eq_left, one_smul] at h1
      have e0 := congrFun h1 0
      have e1 := congrFun h1 1
      simp at e0 e1
      have hc := sin_sq_add_cos_sq p.1
      rw [e0, e1] at hc
      norm_num at hc
    | p :: q :: l, _, _ => simp
  · obtain ⟨γ, hγ⟩ := shift_mirrors b
    exact ⟨[(γ, (1 / 2 : ℝ) • b), (γ, 0)], rfl, fun x => (hγ x).symm⟩
  · -- a translation keeps no point
    intro l hl
    have fix : ∀ x, mirrors l x ≠ x := fun x hx =>
      hb (add_eq_left.mp ((hl x).trans hx))
    match l, fix with
    | [], fix => exact absurd rfl (fix 0)
    | [p], fix => exact absurd (axis p.1 p.2) (fix p.2)
    | p :: q :: l, _ => simp
  · obtain ⟨γ, hγ⟩ := shift_mirrors t
    exact ⟨[(γ, (1 / 2 : ℝ) • t), (γ, 0), (α, m)], rfl,
      fun x => (hγ _).symm⟩
  · -- a glide keeps no point, and it turns figures over
    intro l hl
    have fix : ∀ x, mirrors l x ≠ x := fun x hx =>
      (fixed_points 0 α 0 m 0 t x).2.2.2 ht hS ((hl x).trans hx)
    match l, hl, fix with
    | [], _, fix => exact absurd rfl (fix 0)
    | [p], _, fix => exact absurd (axis p.1 p.2) (fix p.2)
    | [p, q], hl, _ =>
      exfalso
      have e : Reflections.reflMat α =
          Reflections.rotMat (2 * (p.1 - q.1)) := by
        apply Matrix.mulVec_injective
        funext v
        have h1 := hl v
        have h0 := hl 0
        simp only [mirrors, List.foldr, lineMirror, add_sub_assoc,
          Matrix.mulVec_add, Matrix.mulVec_sub, mirror_two] at h0 h1
        have h2 := congrArg₂ (· - ·) h1 h0
        simp only [Matrix.mulVec_zero] at h2
        rw [← sub_eq_zero] at h2 ⊢
        rw [← h2]
        abel
      have hd := congrArg Matrix.det e
      rw [(five_maps 0 α 0 0 0 0 0 0).2.1.2,
        (five_maps _ 0 0 0 0 0 0 0).1.2] at hd
      norm_num at hd
    | p :: q :: r :: l, _, _ => simp

/-- **Mirror or glide.** Let `S` be a mirror of the plane, `t = (b + S b) / 2`
the part of `b` along its axis and `m = (b - S b) / 4`. The map `x ↦ S x + b`
is the mirror in the line through `m` followed by the translation by `t`
along it; done twice, it is the translation by `2 t`. -/
theorem glide_axis {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S * S = 1)
    {b m t : Fin 2 → ℝ} (ht : t = (1 / 2 : ℝ) • (b + S *ᵥ b))
    (hm : m = (1 / 4 : ℝ) • (b - S *ᵥ b)) (x : Fin 2 → ℝ) :
    S *ᵥ t = t ∧ aff S b x = S *ᵥ (x - m) + m + t ∧
    aff S b (aff S b x) = x + (2 : ℝ) • t := by
  have h : ∀ v : Fin 2 → ℝ, S *ᵥ (S *ᵥ v) = v := by
    intro v
    rw [Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]
  subst ht hm
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, Matrix.mulVec_add, h, add_comm]
  · simp only [aff, Matrix.mulVec_sub, Matrix.mulVec_smul, h]
    module
  · simp only [aff, Matrix.mulVec_add, h]
    module

/-- **The worked example** `(x, y) ↦ (y + 1, x + 3)`: here `t = (2, 2)` and
`m = (-1/2, 1/2)`; the map slides the line `y = x + 1` in itself by `(2, 2)`,
and done twice it is the translation by `(4, 4)`. -/
theorem glide_example (x y : ℝ) :
    aff !![0, 1; 1, 0] ![1, 3] ![x, y] = ![y + 1, x + 3] ∧
    (1 / 2 : ℝ) • (![1, 3] + !![0, 1; 1, (0 : ℝ)] *ᵥ ![1, 3]) = ![2, 2] ∧
    (1 / 4 : ℝ) • (![1, 3] - !![0, 1; 1, (0 : ℝ)] *ᵥ ![1, 3]) =
      ![-(1 / 2), 1 / 2] ∧
    aff !![0, 1; 1, 0] ![1, 3] ![x, x + 1] = ![x + 2, x + 1 + 2] ∧
    aff !![0, 1; 1, 0] ![1, 3] (aff !![0, 1; 1, 0] ![1, 3] ![x, y]) =
      ![x + 4, y + 4] := by
  have h : ∀ u v : ℝ,
      aff !![0, 1; 1, 0] ![1, 3] ![u, v] = ![v + 1, u + 3] := by
    intro u v
    ext i; fin_cases i <;> simp [aff]
  have hS : !![0, 1; 1, (0 : ℝ)] *ᵥ ![1, 3] = ![3, 1] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
  refine ⟨h x y, ?_, ?_, ?_, ?_⟩
  · rw [hS]
    ext i; fin_cases i <;> norm_num
  · rw [hS]
    ext i; fin_cases i <;> norm_num
  · rw [h]
    ext i; fin_cases i <;> simp <;> ring
  · rw [h, h]
    ext i; fin_cases i <;> simp <;> ring

open UpperHalfPlane in
/-- A matrix of determinant one acts on the half-plane and on its edge by
`w ↦ (a w + b) / (c w + d)`. -/
theorem half_plane_action {g : GL (Fin 2) ℝ} (h : g.val.det = 1) (z : ℍ)
    (x : ℝ) :
    ((g • z : ℍ) : ℂ) =
      (g.val 0 0 * z + g.val 0 1) / (g.val 1 0 * z + g.val 1 1) ∧
    (g.val 1 0 * x + g.val 1 1 ≠ 0 → g • (x : OnePoint ℝ) =
      ((g.val 0 0 * x + g.val 0 1) / (g.val 1 0 * x + g.val 1 1) : ℝ)) := by
  constructor
  · rw [UpperHalfPlane.coe_smul_of_det_pos (by
      rw [Matrix.GeneralLinearGroup.val_det_apply, h]; exact one_pos)]
    rfl
  · intro hx
    rw [OnePoint.smul_some_eq_ite, ite_eq_right hx]

open UpperHalfPlane Matrix.GeneralLinearGroup in
/-- **The same three types in the hyperbolic plane.** A real matrix `g` of
determinant one, other than `1` and `-1`, acts on the upper half-plane `ℍ`
and on its edge `ℝ ∪ {∞}` by `w ↦ (a w + b) / (c w + d)`. If `|tr g| < 2`, it
keeps exactly one point of `ℍ` and none of the edge; if `|tr g| = 2`, no
point of `ℍ` and exactly one of the edge; if `|tr g| > 2`, no point of `ℍ`
and exactly two of the edge. -/
theorem half_plane_types {g : GL (Fin 2) ℝ} (h : g.val.det = 1)
    (h1 : g ≠ 1) (h2 : g ≠ -1) :
    (|g.val.trace| < 2 ∧ (∃! z : ℍ, g • z = z) ∧
      ∀ c : OnePoint ℝ, g • c ≠ c) ∨
    (|g.val.trace| = 2 ∧ (∀ z : ℍ, g • z ≠ z) ∧
      ∃! c : OnePoint ℝ, g • c = c) ∨
    (2 < |g.val.trace| ∧ (∀ z : ℍ, g • z ≠ z) ∧
      ∃ p q : OnePoint ℝ, p ≠ q ∧ ∀ c, g • c = c ↔ c = p ∨ c = q) := by
  have hpos : 0 < g.val.det := by rw [h]; exact one_pos
  have hdis : g.val.discr = g.val.trace ^ 2 - 4 := by
    rw [discr_fin_two, h, mul_one]
  have hsc : g.val ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨a, ha⟩
    have hdet := h
    rw [← ha] at hdet
    simp at hdet
    rcases hdet with rfl | rfl
    · apply h1
      ext i j
      rw [← ha]
      simp
    · apply h2
      ext i j
      rw [← ha]
      fin_cases i <;> fin_cases j <;> simp
  have hcen : g ∉ Subgroup.center (GL (Fin 2) ℝ) := by
    rw [mem_center_iff_val_mem_range_scalar]
    exact hsc
  have hno : ¬ g.val.discr < 0 → ∀ z : ℍ, g • z ≠ z := fun hd z hz =>
    hd (isElliptic_of_exists_smul_eq_self hpos hcen ⟨z, hz⟩)
  rcases lt_trichotomy |g.val.trace| 2 with ht | ht | ht
  · left
    have hell : g.IsElliptic := by
      change g.val.discr < 0
      rw [hdis]
      rw [abs_lt] at ht
      nlinarith
    exact ⟨ht, ⟨fixedPt g hell,
      (gl_smul_eq_self_iff_eq_fixedPt hpos hell).mpr rfl,
      fun z hz => (gl_smul_eq_self_iff_eq_fixedPt hpos hell).mp hz⟩,
      hell.smul_ne_self⟩
  · right; left
    have hd : g.val.discr = 0 := by
      rw [hdis, ← sq_abs, ht]
      norm_num
    have hpar : g.IsParabolic := ⟨hsc, hd⟩
    exact ⟨ht, hno (by rw [hd]; exact lt_irrefl 0),
      ⟨parabolicFixedPoint g, hpar.smul_eq_self_iff.mpr rfl,
        fun c hc => hpar.smul_eq_self_iff.mp hc⟩⟩
  · right; right
    have hd : 0 < g.val.discr := by
      rw [hdis, ← sq_abs]
      nlinarith
    refine ⟨ht, hno hd.le.not_gt, ?_⟩
    have hfin : ∀ x : ℝ, g • (x : OnePoint ℝ) = x ↔
        g 1 0 * (x * x) + (g 1 1 - g 0 0) * x + -g 0 1 = 0 := by
      intro x
      rw [← fixpointPolynomial_aeval_eq_zero_iff]
      simp [fixpointPolynomial, sq, sub_eq_add_neg]
    rw [discr_fin_two, trace_fin_two, det_fin_two] at hd
    by_cases hc : g 1 0 = 0
    · have hda : g 1 1 - g 0 0 ≠ 0 := by
        intro h0
        have : g.val 1 1 = g.val 0 0 := by linarith [h0]
        rw [this, hc] at hd
        nlinarith
      refine ⟨OnePoint.infty, ((g 0 1 / (g 1 1 - g 0 0) : ℝ) : OnePoint ℝ),
        OnePoint.infty_ne_coe _, fun c => ?_⟩
      induction c using OnePoint.rec with
      | infty => simp [OnePoint.smul_infty_eq_self_iff, hc]
      | coe x =>
        rw [hfin, hc]
        simp only [OnePoint.coe_ne_infty, false_or, OnePoint.coe_eq_coe]
        rw [eq_div_iff hda]
        constructor <;> intro h' <;> linarith
    · have hs := Real.mul_self_sqrt hd.le
      set r := √((g.val 0 0 + g.val 1 1) ^ 2 -
        4 * (g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0)) with hr
      have hr0 : 0 < r := Real.sqrt_pos.mpr hd
      have hdisc : discrim (g 1 0) (g 1 1 - g 0 0) (-g 0 1) = r * r := by
        rw [hs, discrim]
        ring
      refine ⟨(((-(g 1 1 - g 0 0) + r) / (2 * g 1 0) : ℝ) : OnePoint ℝ),
        (((-(g 1 1 - g 0 0) - r) / (2 * g 1 0) : ℝ) : OnePoint ℝ),
        ?_, fun c => ?_⟩
      · rw [Ne, OnePoint.coe_eq_coe,
          div_left_inj₀ (mul_ne_zero two_ne_zero hc)]
        intro h'
        linarith
      · induction c using OnePoint.rec with
        | infty => simp [OnePoint.smul_infty_eq_self_iff, hc]
        | coe x =>
          rw [hfin, quadratic_eq_zero_iff hc hdisc, OnePoint.coe_eq_coe,
            OnePoint.coe_eq_coe]

/-- **The edge of the half-plane**: a point `x` of the real line stays fixed
exactly when the form of `g` vanishes at `(x, 1)`, that is, when `g` keeps
the line through `(x, 1)`; the point `∞` belongs to the line of `(1, 0)`. -/
theorem edge_points (g : GL (Fin 2) ℝ) :
    (∀ x : ℝ, g • (x : OnePoint ℝ) = x ↔ Q g.val ![x, 1] = 0) ∧
    (g • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty ↔
      Q g.val ![1, 0] = 0) := by
  constructor
  · intro x
    rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff,
      Q_formula]
    simp [Matrix.GeneralLinearGroup.fixpointPolynomial]
  · rw [OnePoint.smul_infty_eq_self_iff, Q_formula]
    simp

/-! ## The answers of the exercises -/

/-- The mirror in the line `y = 2 x`, with the unit normal `(2, -1) / √5`:
its matrix, the image of `(1, 0)`, and `(1, 2)` stays. -/
theorem answer_mirror :
    (∀ x, mirror ![2 / √5, -(1 / √5)] x =
      !![-(3 / 5), 4 / 5; 4 / 5, 3 / 5] *ᵥ x) ∧
    !![-(3 / 5), 4 / 5; 4 / 5, 3 / 5] *ᵥ ![1, 0] = ![-(3 / 5), 4 / 5] ∧
    !![-(3 / 5), 4 / 5; 4 / 5, 3 / 5] *ᵥ ![1, 2] = ![1, (2 : ℝ)] := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h0 : √5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨?_, ?_, ?_⟩
  · intro x
    ext i
    fin_cases i <;>
      simp [mirror, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      field_simp <;> rw [h5] <;> ring
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> norm_num

/-- A quarter turn and then the translation by `(3, 1)`: the centre is
`(1, 2)`. -/
theorem answer_center (x : Fin 2 → ℝ) :
    aff !![0, -1; 1, 0] ![3, 1] x = x ↔ x = ![1, 2] := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [aff, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    ext i
    fin_cases i <;> norm_num [aff]

/-- The quarter turn from three shears with the factors `-1`, `1`, `-1`, and
the way of the point `(1, 0)`. -/
theorem answer_shears :
    shX (-1) * shY 1 * shX (-1) = !![0, -1; 1, 0] ∧
    shX (-1) *ᵥ ![1, 0] = ![1, 0] ∧ shY 1 *ᵥ ![1, 0] = ![1, 1] ∧
    shX (-1) *ᵥ ![1, 1] = ![0, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [shX, shY]
  · ext i; fin_cases i <;> simp [shX]
  · ext i; fin_cases i <;> simp [shY]
  · ext i; fin_cases i <;> simp [shX]

/-- The velocities `3/5` and `5/13` have the factors `2` and `3/2`; the
product `3` belongs to `4/5`, while Galileo's sum is `64/65`. -/
theorem answer_velocity :
    ((2 : ℝ) ^ 2 - 1) / (2 ^ 2 + 1) = 3 / 5 ∧
    ((3 / 2 : ℝ) ^ 2 - 1) / ((3 / 2) ^ 2 + 1) = 5 / 13 ∧
    ((2 * (3 / 2) : ℝ) ^ 2 - 1) / ((2 * (3 / 2)) ^ 2 + 1) = 4 / 5 ∧
    (3 / 5 + 5 / 13 : ℝ) = 64 / 65 := by
  norm_num

/-- The matrix with the rows `(5, -8)`, `(2, -3)`: determinant `1`, trace
`2`, the form `2 (x - 2 y)²`, and the orbit `(1, 0)`, `(5, 2)`, `(9, 4)`, …
of the points `(4 n + 1, 2 n)`, on the line `x - 2 y = 1`. -/
theorem answer_type (x y : ℝ) (n : ℕ) :
    !![5, -8; 2, (-3 : ℝ)].det = 1 ∧ !![5, -8; 2, (-3 : ℝ)].trace = 2 ∧
    Q !![5, -8; 2, -3] ![x, y] = 2 * (x - 2 * y) ^ 2 ∧
    !![5, -8; 2, (-3 : ℝ)] ^ n *ᵥ ![1, 0] =
      ![4 * (n : ℝ) + 1, 2 * (n : ℝ)] ∧
    (4 * (n : ℝ) + 1) - 2 * (2 * (n : ℝ)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [det_fin_two_of]
  · norm_num [trace_fin_two]
  · rw [Q_formula]
    simp
    ring
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      ext i
      fin_cases i <;> simp <;> ring
  · ring

/-- The map `(x, y) ↦ (x + 1, 4 - y)` slides the line `y = 2` in itself by
`(1, 0)`, has no fixed point, and done twice it is the translation by
`(2, 0)`. -/
theorem answer_glide (x y : ℝ) :
    aff !![1, 0; 0, -1] ![1, 4] ![x, y] = ![x + 1, 4 - y] ∧
    aff !![1, 0; 0, -1] ![1, 4] ![x, 2] = ![x + 1, 2] ∧
    aff !![1, 0; 0, -1] ![1, 4] ![x, y] ≠ ![x, y] ∧
    aff !![1, 0; 0, -1] ![1, 4] (aff !![1, 0; 0, -1] ![1, 4] ![x, y]) =
      ![x + 2, y] := by
  have h : ∀ u v : ℝ,
      aff !![1, 0; 0, -1] ![1, 4] ![u, v] = ![u + 1, 4 - v] := by
    intro u v
    ext i; fin_cases i <;> simp [aff]
    ring
  refine ⟨h x y, ?_, ?_, ?_⟩
  · rw [h]
    norm_num
  · rw [h]
    intro h'
    have := congrFun h' 0
    simp at this
  · rw [h, h]
    ext i; fin_cases i <;> simp
    ring

end IntroAffine
