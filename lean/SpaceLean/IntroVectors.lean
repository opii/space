/-
Vectors, lines and planes: geometry in coordinates
(lesson `vectors_lines_planes`).

* Coordinates: Cartesian axes in space, axes of the plane moved and turned
  (`toOld`, `toNew`), polar and spherical coordinates.
* The scalar product: the law of cosines, projection, Cauchy–Schwarz with its
  case of equality, the triangle inequality, Gram–Schmidt, the Hermitian
  product; the diagonals of a cube.
* The vector product `cross` and the mixed product `mixed` in space:
  Lagrange's identity, the area of a parallelogram and of a triangle, the
  double product, the determinant, the volume of a box and of a tetrahedron,
  and what a mirror (`IsMirror`) does to the three products.
* Lines and planes: the two forms of a plane, angles, and the distances to a
  plane, to a line, between skew and between parallel lines, each proved to be
  the least one.
* The unit sphere: great circles are the shortest curves
  (`arc_length`, `no_shorter_curve`, `sphere_distance`), the spherical law of
  cosines, and the way from Belgrade to New York.
* The answers of the exercises (`check_…`).

The angle of two vectors is Mathlib's `InnerProductGeometry.angle`, the arc
cosine of `⟪x, y⟫ / (‖x‖ * ‖y‖)`. Decimals are enclosed between two bounds;
`deg m` is the angle of `m` degrees.
-/
import Mathlib

namespace IntroVectors

open Real InnerProductGeometry
open scoped RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The plane with its scalar product. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Space with its scalar product. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An angle given in degrees. -/
noncomputable def deg (m : ℝ) : ℝ := m * (π / 180)

/-! ## Decimals: sine and cosine of an angle in degrees -/

private theorem deg_between {m : ℝ} (hm : 0 < m) :
    m * 3.141592 / 180 ≤ deg m ∧ deg m ≤ m * 3.141593 / 180 := by
  have h1 := pi_gt_d6
  have h2 := pi_lt_d6
  unfold deg
  constructor <;> nlinarith

private theorem cos_deg {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 171) {lo hi : ℝ}
    (hlo : ∀ b, b = m * 3.141593 / 180 → lo ≤ 1 - b ^ 2 / 2 + b ^ 4 / 24
      - b ^ 6 / 720 + b ^ 8 / 40320 - b ^ 10 / 3628800)
    (hhi : ∀ a, a = m * 3.141592 / 180 → 1 - a ^ 2 / 2 + a ^ 4 / 24
      - a ^ 6 / 720 + a ^ 8 / 40320 - a ^ 10 / 3628800
      + a ^ 12 / 479001600 ≤ hi) :
    lo < cos (deg m) ∧ cos (deg m) < hi := by
  obtain ⟨ha, hb⟩ := deg_between h0
  have ha0 : 0 < m * 3.141592 / 180 := by positivity
  have hb0 : 0 < m * 3.141593 / 180 := by positivity
  have hπ : m * 3.141593 / 180 ≤ π := by nlinarith [pi_gt_d6]
  constructor
  · refine lt_of_lt_of_le (lt_of_le_of_lt (hlo _ rfl) ?_)
      (cos_le_cos_of_nonneg_of_le_pi (by linarith) hπ hb)
    have h := sum_lt_cos hb0.ne' (n := 6) (by decide) (by decide)
    refine lt_of_eq_of_lt ?_ h
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  · refine lt_of_le_of_lt
      (cos_le_cos_of_nonneg_of_le_pi ha0.le (hb.trans hπ) ha)
      (lt_of_lt_of_le ?_ (hhi _ rfl))
    have h := cos_lt_sum ha0.ne' (n := 7) (by decide) (by decide)
    refine lt_of_lt_of_eq h ?_
    simp [Finset.sum_range_succ, Nat.factorial]
    ring

private theorem deg_mem {m : ℝ} (h0 : 0 ≤ m) (h1 : m ≤ 180) :
    deg m ∈ Set.Icc 0 π := by
  have := pi_pos
  unfold deg
  constructor
  · positivity
  · nlinarith

/-- An angle between `0` and `π` is enclosed by comparing cosines. -/
private theorem enclose {x m₁ m₂ : ℝ} (hx : x ∈ Set.Icc 0 π)
    (h1 : 0 ≤ m₁) (h12 : m₁ ≤ m₂) (h2 : m₂ ≤ 180)
    (h₁ : cos x < cos (deg m₁)) (h₂ : cos (deg m₂) < cos x) :
    deg m₁ < x ∧ x < deg m₂ :=
  ⟨(strictAntiOn_cos.lt_iff_gt hx (deg_mem h1 (h12.trans h2))).1 h₁,
    (strictAntiOn_cos.lt_iff_gt (deg_mem (h1.trans h12) h2) hx).1 h₂⟩

private theorem sin_deg (m : ℝ) : sin (deg m) = cos (deg (90 - m)) := by
  rw [← cos_pi_div_two_sub]
  congr 1
  unfold deg
  ring

/-! ## Coordinates -/

/-- The length of a vector and the distance of two points in coordinates,
in every dimension: the theorem of Pythagoras. -/
theorem distance_formula {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) :
    ‖p‖ = √(∑ i, p i ^ 2) ∧ dist p q = ‖q - p‖ ∧
    dist p q = √(∑ i, (q i - p i) ^ 2) := by
  have h : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = √(∑ i, x i ^ 2) := by
    intro x
    rw [← EuclideanSpace.real_norm_sq_eq, sqrt_sq (norm_nonneg x)]
  refine ⟨h p, by rw [dist_comm, dist_eq_norm], ?_⟩
  rw [dist_comm, dist_eq_norm, h]
  rfl

/-- The coordinates of a vector of space are its steps along the three axes;
the unit vectors of the axes are orthonormal. -/
theorem cartesian_coordinates (x : E3) :
    x = x 0 • !₂[1, 0, 0] + x 1 • !₂[0, 1, 0] + x 2 • !₂[0, 0, 1] ∧
    Orthonormal ℝ ![(!₂[1, 0, 0] : E3), !₂[0, 1, 0], !₂[0, 0, 1]] := by
  constructor
  · ext i
    fin_cases i <;> simp
  · refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · fin_cases i <;> simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    · change ⟪_, _⟫ = (0 : ℝ)
      fin_cases i <;> fin_cases j <;>
        simp [PiLp.inner_apply, Fin.sum_univ_three] at hij ⊢

/-- The new axes start at `o` and are turned by `θ`. The old coordinates of
the point whose new coordinates are `p`. -/
noncomputable def toOld (o : E2) (θ : ℝ) (p : E2) : E2 :=
  !₂[o 0 + p 0 * cos θ - p 1 * sin θ, o 1 + p 0 * sin θ + p 1 * cos θ]

/-- The new coordinates of the point whose old coordinates are `q`. -/
noncomputable def toNew (o : E2) (θ : ℝ) (q : E2) : E2 :=
  !₂[(q 0 - o 0) * cos θ + (q 1 - o 1) * sin θ,
    -(q 0 - o 0) * sin θ + (q 1 - o 1) * cos θ]

private theorem inner2 (x y : E2) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem norm_sq2 (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Where the formulas come from: go from the new origin `p 0` steps along
the first new axis and `p 1` steps along the second. The directions of the
two axes are orthogonal unit vectors. -/
theorem axes_vectors (o : E2) (θ : ℝ) (p : E2) :
    toOld o θ p = o + p 0 • !₂[cos θ, sin θ] + p 1 • !₂[-sin θ, cos θ] ∧
    Orthonormal ℝ ![(!₂[cos θ, sin θ] : E2), !₂[-sin θ, cos θ]] := by
  constructor
  · ext i
    fin_cases i <;> simp [toOld]
    ring
  · refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [norm_sq2]
      fin_cases i <;> simp
    · change ⟪_, _⟫ = (0 : ℝ)
      rw [inner2]
      fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring

/-- The two changes of coordinates undo each other. -/
theorem axes_there_and_back (o : E2) (θ : ℝ) (p : E2) :
    toNew o θ (toOld o θ p) = p ∧ toOld o θ (toNew o θ p) = p := by
  have h := sin_sq_add_cos_sq θ
  constructor <;> ext i <;> fin_cases i <;> simp [toNew, toOld]
  · linear_combination p 0 * h
  · linear_combination p 1 * h
  · linear_combination (p 0 - o 0) * h
  · linear_combination (p 1 - o 1) * h

/-- With `θ = 0` the axes are only moved, and the change subtracts the new
origin. -/
theorem axes_moved (o q : E2) : toNew o 0 q = q - o := by
  ext i
  fin_cases i <;> simp [toNew]

/-- The distance of two points is the same in both systems. -/
theorem axes_distance (o : E2) (θ : ℝ) (p q : E2) :
    dist (toNew o θ p) (toNew o θ q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq2, norm_sq2]
  simp only [toNew, PiLp.sub_apply, Matrix.cons_val]
  linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)
    * sin_sq_add_cos_sq θ

/-- The worked example: the new origin is `(2, 1)`, the axes are turned by
the angle with the sine `3/5`, which is `36.87°`. The point `(5, 5)` has the
new coordinates `(4.8, 1.4)`, and its distance from the new origin is `5` in
both systems. -/
theorem axes_example :
    toNew !₂[2, 1] (arcsin (3 / 5)) !₂[5, 5] = !₂[4.8, 1.4] ∧
    deg 36.865 < arcsin (3 / 5) ∧ arcsin (3 / 5) < deg 36.875 ∧
    dist (!₂[2, 1] : E2) !₂[5, 5] = 5 ∧ ‖(!₂[4.8, 1.4] : E2)‖ = 5 := by
  have hs : sin (arcsin (3 / 5)) = 3 / 5 :=
    sin_arcsin (by norm_num) (by norm_num)
  have hc : cos (arcsin (3 / 5)) = 4 / 5 := by
    rw [cos_arcsin, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have hx : arcsin (3 / 5) ∈ Set.Icc 0 π :=
    ⟨arcsin_nonneg.2 (by norm_num), by
      linarith [arcsin_le_pi_div_two (3 / 5), pi_pos]⟩
  have h1 : 0.80004 < cos (deg 36.865) ∧ cos (deg 36.865) < 0.8002 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h2 : 0.7999 < cos (deg 36.875) ∧ cos (deg 36.875) < 0.79996 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h3 := enclose hx (m₁ := 36.865) (m₂ := 36.875) (by norm_num)
    (by norm_num) (by norm_num) (by rw [hc]; linarith) (by rw [hc]; linarith)
  refine ⟨?_, h3.1, h3.2, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [toNew, hs, hc] <;> norm_num
  · rw [(distance_formula _ _).2.2, Fin.sum_univ_two,
      sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  · rw [(distance_formula _ 0).1, Fin.sum_univ_two,
      sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num

/-- Turning the axes by `θ` gives the same numbers as turning the point by
`-θ` in the old axes. -/
theorem axes_or_points (θ : ℝ) (q : E2) :
    toNew 0 θ q = toOld 0 (-θ) q := by
  ext i
  fin_cases i <;> simp [toNew, toOld]

/-- A quarter of a turn: with the axes turned the point `(1, 0)` gets the
coordinates `(0, -1)`; if the point itself is turned it goes to `(0, 1)`. -/
theorem quarter_turn :
    toNew 0 (π / 2) !₂[1, 0] = !₂[0, -1] ∧
    toOld 0 (π / 2) !₂[1, 0] = !₂[0, 1] := by
  constructor <;> ext i <;> fin_cases i <;> simp [toNew, toOld]

/-- Polar coordinates: a point other than the origin has exactly one angle
`φ` with `-π < φ ≤ π`. -/
theorem polar_coordinates {p : E2} (hp : p ≠ 0) :
    ∃! φ, φ ∈ Set.Ioc (-π) π ∧ p = !₂[‖p‖ * cos φ, ‖p‖ * sin φ] := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ⟨p 0, p 1⟩ := ⟨_, rfl⟩
  have hn : ‖z‖ = ‖p‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sq2, Complex.sq_norm, hz, Complex.normSq_mk]
    ring
  have h := Complex.norm_mul_cos_add_sin_mul_I z
  refine ⟨z.arg, ⟨Complex.arg_mem_Ioc z, ?_⟩, ?_⟩
  · have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    rw [hn] at h0 h1
    simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re] at h0 h1
    ext i
    fin_cases i
    · simpa [hz] using h0.symm
    · simpa [hz] using h1.symm
  · rintro φ ⟨hφ, he⟩
    have h2 : z = ‖p‖ * (Complex.cos φ + Complex.sin φ * Complex.I) := by
      have h0 := congrArg (fun x : E2 => x 0) he
      have h1 := congrArg (fun x : E2 => x 1) he
      simp only [Matrix.cons_val] at h0 h1
      rw [hz]
      apply Complex.ext
      · simpa [Complex.cos_ofReal_re] using h0
      · simpa [Complex.sin_ofReal_re] using h1
    rw [h2]
    exact (Complex.arg_mul_cos_add_sin_mul_I (norm_pos_iff.2 hp) hφ).symm

/-- In polar coordinates a turn of the axes is a subtraction of angles. -/
theorem axes_polar (r φ θ : ℝ) :
    toNew 0 θ !₂[r * cos φ, r * sin φ]
      = !₂[r * cos (φ - θ), r * sin (φ - θ)] := by
  ext i
  fin_cases i <;> simp [toNew, cos_sub, sin_sub] <;> ring

/-- The worked example in polar coordinates: from the new origin the point is
seen under the angle `53.13°` in the old axes and `16.26°` in the new ones;
the difference is the turn of the axes. -/
theorem axes_example_polar :
    (!₂[5, 5] - !₂[2, 1] : E2)
      = !₂[5 * cos (arccos 0.6), 5 * sin (arccos 0.6)] ∧
    (!₂[4.8, 1.4] : E2)
      = !₂[5 * cos (arccos 0.96), 5 * sin (arccos 0.96)] ∧
    arccos 0.6 - arccos 0.96 = arcsin (3 / 5) ∧
    deg 53.125 < arccos 0.6 ∧ arccos 0.6 < deg 53.135 ∧
    deg 16.255 < arccos 0.96 ∧ arccos 0.96 < deg 16.265 := by
  have hc1 : cos (arccos 0.6) = 0.6 := cos_arccos (by norm_num) (by norm_num)
  have hc2 : cos (arccos 0.96) = 0.96 :=
    cos_arccos (by norm_num) (by norm_num)
  have hs1 : sin (arccos 0.6) = 0.8 := by
    rw [sin_arccos, sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have hs2 : sin (arccos 0.96) = 0.28 := by
    rw [sin_arccos, sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  have h1 : 0.60001 < cos (deg 53.125) ∧ cos (deg 53.125) < 0.6001 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h2 : 0.5999 < cos (deg 53.135) ∧ cos (deg 53.135) < 0.59999 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h3 : 0.96001 < cos (deg 16.255) ∧ cos (deg 16.255) < 0.9601 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h4 : 0.9599 < cos (deg 16.265) ∧ cos (deg 16.265) < 0.96 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h5 := enclose ⟨arccos_nonneg 0.6, arccos_le_pi _⟩ (m₁ := 53.125)
    (m₂ := 53.135) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hc1]; linarith) (by rw [hc1]; linarith)
  have h6 := enclose ⟨arccos_nonneg 0.96, arccos_le_pi _⟩ (m₁ := 16.255)
    (m₂ := 16.265) (by norm_num) (by norm_num) (by norm_num)
    (by rw [hc2]; linarith) (by rw [hc2]; exact h4.2)
  refine ⟨?_, ?_, ?_, h5.1, h5.2, h6.1, h6.2⟩
  · ext i
    fin_cases i <;> simp [hc1, hs1] <;> norm_num
  · ext i
    fin_cases i <;> simp [hc2, hs2] <;> norm_num
  · have h7 : arccos 0.6 ≤ π / 2 := arccos_le_pi_div_two.2 (by norm_num)
    have h8 : arccos 0.96 ≤ π / 2 := arccos_le_pi_div_two.2 (by norm_num)
    rw [← arcsin_sin (x := arccos 0.6 - arccos 0.96)
      (by linarith [arccos_nonneg 0.6]) (by linarith [arccos_nonneg 0.96]),
      sin_sub, hc1, hc2, hs1, hs2]
    norm_num

private theorem inner3 (x y : E3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private theorem norm_sq3 (x : E3) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem norm3 (x : E3) :
    ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  rw [← norm_sq3, sqrt_sq (norm_nonneg x)]

/-- The point of the unit sphere with the latitude `φ` and the longitude
`l`. -/
noncomputable def place (φ l : ℝ) : E3 :=
  !₂[cos φ * cos l, cos φ * sin l, sin φ]

/-- Spherical coordinates: every point of space is its distance from the
origin times a point of the unit sphere with a latitude between `-π/2` and
`π/2` and a longitude. -/
theorem spherical_coordinates (p : E3) :
    ∃ φ ∈ Set.Icc (-(π / 2)) (π / 2), ∃ l ∈ Set.Ioc (-π) π,
      p = ‖p‖ • place φ l := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, 0,
      ⟨by linarith [pi_pos], pi_pos.le⟩, by simp⟩
  have hr : 0 < ‖p‖ := norm_pos_iff.2 hp
  have h3 := norm_sq3 p
  have hs : |p 2 / ‖p‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact abs_le_of_sq_le_sq (by nlinarith) hr.le |>.trans_eq rfl
  have hsin : ‖p‖ * sin (arcsin (p 2 / ‖p‖)) = p 2 := by
    rw [sin_arcsin (abs_le.1 hs).1 (abs_le.1 hs).2, mul_div_cancel₀ _ hr.ne']
  have hcos0 := cos_arcsin_nonneg (p 2 / ‖p‖)
  obtain ⟨q, hq⟩ : ∃ q : E2, q = !₂[p 0, p 1] := ⟨_, rfl⟩
  have hn : ‖q‖ = ‖p‖ * cos (arcsin (p 2 / ‖p‖)) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_sq2, mul_pow, cos_sq', mul_sub, ← mul_pow, hsin, h3, hq]
    simp
  refine ⟨arcsin (p 2 / ‖p‖), arcsin_mem_Icc _, ?_⟩
  rcases eq_or_ne q 0 with h0 | h0
  · refine ⟨0, ⟨by linarith [pi_pos], pi_pos.le⟩, ?_⟩
    have hc : ‖p‖ * cos (arcsin (p 2 / ‖p‖)) = 0 := by
      rw [← hn, h0, norm_zero]
    have e0 := congrArg (fun x : E2 => x 0) (hq.symm.trans h0)
    have e1 := congrArg (fun x : E2 => x 1) (hq.symm.trans h0)
    simp at e0 e1
    ext i
    fin_cases i
    · simp only [place, Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val,
        smul_eq_mul]
      rw [← mul_assoc, hc, zero_mul, e0]
    · simp only [place, Fin.mk_one, PiLp.smul_apply, Matrix.cons_val,
        smul_eq_mul]
      rw [← mul_assoc, hc, zero_mul, e1]
    · simpa [place] using hsin.symm
  · obtain ⟨l, ⟨hl, he⟩, -⟩ := polar_coordinates h0
    refine ⟨l, hl, ?_⟩
    rw [hn] at he
    have e0 := congrArg (fun x : E2 => x 0) (hq.symm.trans he)
    have e1 := congrArg (fun x : E2 => x 1) (hq.symm.trans he)
    simp only [Matrix.cons_val] at e0 e1
    ext i
    fin_cases i
    · simpa [place, mul_assoc] using e0
    · simpa [place, mul_assoc] using e1
    · simpa [place] using hsin.symm

/-! ## The scalar product -/

/-- The scalar product in coordinates, in every dimension. -/
theorem inner_coordinates {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, y⟫ = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

/-- Its rules: it is symmetric, linear in each factor, and `⟨x, x⟩` is the
square of the length. -/
theorem inner_rules (x y z : V) (a b : ℝ) :
    ⟪x, y⟫ = ⟪y, x⟫ ∧ ⟪x, a • y + b • z⟫ = a * ⟪x, y⟫ + b * ⟪x, z⟫ ∧
    ⟪a • x + b • y, z⟫ = a * ⟪x, z⟫ + b * ⟪y, z⟫ ∧ ⟪x, x⟫ = ‖x‖ ^ 2 := by
  refine ⟨real_inner_comm y x, ?_, ?_, real_inner_self_eq_norm_sq x⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]

/-- Lengths alone determine the scalar product, so it is the same number in
all Cartesian systems. -/
theorem scalar_from_lengths (x y : V) :
    ⟪x, y⟫ = (‖x + y‖ ^ 2 - ‖x - y‖ ^ 2) / 4 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-- The square of a difference, and the law of cosines: together they say
that the scalar product is `‖x‖ ‖y‖ cos θ`. -/
theorem law_of_cosines (x y : V) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ ∧
    ‖x - y‖ ^ 2
      = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (‖x‖ * ‖y‖ * cos (angle x y)) ∧
    ⟪x, y⟫ = ‖x‖ * ‖y‖ * cos (angle x y) := by
  have h : ⟪x, y⟫ = ‖x‖ * ‖y‖ * cos (angle x y) := by
    rw [← cos_angle_mul_norm_mul_norm x y]
    ring
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
    rw [norm_sub_sq_real]
    ring
  exact ⟨h2, by rw [h2, h], h⟩

/-- Two vectors are orthogonal exactly when their scalar product is zero. -/
theorem orthogonal_iff (x y : V) : angle x y = π / 2 ↔ ⟪x, y⟫ = 0 :=
  (inner_eq_zero_iff_angle_eq_pi_div_two x y).symm

private theorem arccos_third :
    deg 70.525 < arccos (1 / 3) ∧ arccos (1 / 3) < deg 70.535 := by
  have hc : cos (arccos (1 / 3)) = 1 / 3 :=
    cos_arccos (by norm_num) (by norm_num)
  have h1 : 0.33336 < cos (deg 70.525) ∧ cos (deg 70.525) < 0.3335 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h2 : 0.3331 < cos (deg 70.535) ∧ cos (deg 70.535) < 0.3333 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  exact enclose ⟨arccos_nonneg _, arccos_le_pi _⟩ (by norm_num) (by norm_num)
    (by norm_num) (by rw [hc]; linarith) (by rw [hc]; linarith)

/-- The space diagonals of a cube. `(1, 1, 1)` makes with `(1, 1, -1)` the
angle `arccos (1/3)`, which is `70.53°`, and with `(1, -1, -1)` the angle
`arccos (-1/3)`, which is `109.47°`; together they make `180°`. -/
theorem cube_diagonals :
    angle (!₂[1, 1, 1] : E3) !₂[1, 1, -1] = arccos (1 / 3) ∧
    angle (!₂[1, 1, 1] : E3) !₂[1, -1, -1] = arccos (-1 / 3) ∧
    arccos (1 / 3) + arccos (-1 / 3) = π ∧
    deg 70.525 < arccos (1 / 3) ∧ arccos (1 / 3) < deg 70.535 ∧
    deg 109.465 < arccos (-1 / 3) ∧ arccos (-1 / 3) < deg 109.475 := by
  have hs : arccos (1 / 3) + arccos (-1 / 3) = π := by
    rw [neg_div, arccos_neg]
    ring
  have h := arccos_third
  refine ⟨?_, ?_, hs, h.1, h.2, ?_, ?_⟩
  · rw [angle, inner3, norm3, norm3]
    norm_num
  · rw [angle, inner3, norm3, norm3]
    norm_num
  · have := h.2
    unfold deg at *
    linarith
  · have := h.1
    unfold deg at *
    linarith

/-- Four unit vectors with the sum zero and with one common scalar product,
as from the centre of a regular tetrahedron to its corners: the angle between
any two of them has the cosine `-1/3`. -/
theorem four_in_balance {v : Fin 4 → V} {c : ℝ} (h1 : ∀ i, ‖v i‖ = 1)
    (hc : ∀ i j, i ≠ j → ⟪v i, v j⟫ = c) (h0 : ∑ i, v i = 0) :
    c = -1 / 3 := by
  have h : ⟪v 0, ∑ i, v i⟫ = 0 := by rw [h0, inner_zero_right]
  rw [Fin.sum_univ_four, inner_add_right, inner_add_right, inner_add_right,
    real_inner_self_eq_norm_sq, h1, hc 0 1 (by decide), hc 0 2 (by decide),
    hc 0 3 (by decide)] at h
  linarith

/-- The directions from the centre of a cube to four corners, no two of them
on one edge: their sum is zero, and any two make the angle
`arccos (-1/3)`. -/
theorem tetrahedral_directions {v : Fin 4 → E3}
    (hv : v = ![!₂[1, 1, 1], !₂[1, -1, -1], !₂[-1, 1, -1], !₂[-1, -1, 1]]) :
    ∑ i, v i = 0 ∧ ∀ i j, i ≠ j → angle (v i) (v j) = arccos (-1 / 3) := by
  subst hv
  constructor
  · rw [Fin.sum_univ_four]
    ext i
    fin_cases i <;> simp
  · intro i j hij
    rw [angle, inner3, norm3, norm3]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

/-- The new coordinates of a point after a change of axes are the scalar
products of the vector from the new origin with the new unit vectors. -/
theorem axes_projection (o : E2) (θ : ℝ) (q : E2) :
    toNew o θ q 0 = ⟪!₂[cos θ, sin θ], q - o⟫ ∧
    toNew o θ q 1 = ⟪!₂[-sin θ, cos θ], q - o⟫ := by
  constructor <;> rw [inner2] <;> simp [toNew] <;> ring

/-- Subtract from `x` its projection on `v`: the rest is orthogonal to `v`,
and its length follows from Pythagoras. -/
theorem projection (x : V) {v : V} (hv : v ≠ 0) :
    ⟪v, x - (⟪v, x⟫ / ‖v‖ ^ 2) • v⟫ = 0 ∧
    ‖x - (⟪v, x⟫ / ‖v‖ ^ 2) • v‖ ^ 2
      = ‖x‖ ^ 2 - ⟪v, x⟫ ^ 2 / ‖v‖ ^ 2 := by
  have h : ‖v‖ ≠ 0 := by simpa using hv
  constructor
  · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 h), sub_self]
  · rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      real_inner_comm v x, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring

/-- The inequality of Cauchy and Schwarz, by the projection. -/
theorem cauchy_schwarz (v x : V) : |⟪v, x⟫| ≤ ‖v‖ * ‖x‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hpos : 0 < ‖v‖ ^ 2 := by positivity
  have h := (projection x hv).2
  have h0 : ⟪v, x⟫ ^ 2 / ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    linarith [sq_nonneg ‖x - (⟪v, x⟫ / ‖v‖ ^ 2) • v‖]
  rw [div_le_iff₀ hpos] at h0
  exact abs_le_of_sq_le_sq (by nlinarith) (by positivity)

/-- Equality holds exactly when `x` is a multiple of `v`. -/
theorem cauchy_schwarz_eq_iff {v : V} (hv : v ≠ 0) (x : V) :
    |⟪v, x⟫| = ‖v‖ * ‖x‖ ↔ ∃ t : ℝ, x = t • v := by
  constructor
  · intro h
    refine ⟨⟪v, x⟫ / ‖v‖ ^ 2, ?_⟩
    have hv' : ‖v‖ ≠ 0 := by simpa using hv
    have h2 : ⟪v, x⟫ ^ 2 = ‖v‖ ^ 2 * ‖x‖ ^ 2 := by
      rw [← sq_abs, h, mul_pow]
    have h3 := (projection x hv).2
    rw [h2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hv'), sub_self] at h3
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  · rintro ⟨t, rfl⟩
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, abs_mul,
      Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖v‖)]
    ring

/-- The triangle inequality, from Cauchy–Schwarz. -/
theorem triangle_inequality (x y : V) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y⟫ + ‖y‖ ^ 2 ∧
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  refine ⟨norm_add_sq_real x y,
    abs_le_of_sq_le_sq' ?_ (by positivity) |>.2⟩
  rw [norm_add_sq_real]
  nlinarith [le_abs_self ⟪x, y⟫, cauchy_schwarz x y]

/-- The inequality needs `⟨x, x⟩ ≥ 0`. For the form `x₁ y₁ - x₂ y₂` and the
vectors `(2, 1)`, `(3, 1)` it fails: `5² = 25`, but `3 · 8 = 24`. -/
theorem positivity_needed :
    let B := fun x y : ℝ × ℝ => x.1 * y.1 - x.2 * y.2
    B (2, 1) (3, 1) ^ 2 = 25 ∧ B (2, 1) (2, 1) = 3 ∧ B (3, 1) (3, 1) = 8 ∧
    B (2, 1) (2, 1) * B (3, 1) (3, 1) < B (2, 1) (3, 1) ^ 2 := by
  norm_num

/-- In an orthonormal system the coordinates of a vector are scalar products,
and the square of its length is the sum of their squares. -/
theorem orthonormal_coordinates {ι : Type*} [Fintype ι] {e : ι → V}
    (he : Orthonormal ℝ e) {x : V}
    (hx : x ∈ Submodule.span ℝ (Set.range e)) :
    x = ∑ i, ⟪e i, x⟫ • e i ∧ ‖x‖ ^ 2 = ∑ i, ⟪e i, x⟫ ^ 2 := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  have h : ∀ i, ⟪e i, x⟫ = c i := by
    intro i
    rw [← hc]
    exact he.inner_right_fintype c i
  have h1 : x = ∑ i, ⟪e i, x⟫ • e i := by
    simp_rw [h]
    exact hc.symm
  refine ⟨h1, ?_⟩
  rw [← real_inner_self_eq_norm_sq]
  nth_rewrite 1 [h1]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, sq]

/-! ## Gram–Schmidt, over the real and over the complex numbers -/

section GramSchmidt
variable {𝕜 W : Type*} [RCLike 𝕜] [NormedAddCommGroup W]
  [InnerProductSpace 𝕜 W]

open InnerProductSpace

/-- Vectors are independent exactly when none of them is a combination of the
others. -/
theorem independent_iff {n : ℕ} (u : Fin n → W) :
    LinearIndependent 𝕜 u ↔ ∀ k, u k ∉ Submodule.span 𝕜 (u '' {k}ᶜ) := by
  simp only [linearIndependent_iff_notMem_span, Set.compl_eq_univ_sdiff]

/-- The step of Gram and Schmidt: subtract from `u k` its projections on the
vectors that are already there; then divide by the length. -/
theorem gram_schmidt_step {n : ℕ} (u : Fin n → W) (k : Fin n) :
    gramSchmidt 𝕜 u k = u k - ∑ i ∈ Finset.Iio k,
      (inner 𝕜 (gramSchmidt 𝕜 u i) (u k) / (‖gramSchmidt 𝕜 u i‖ : 𝕜) ^ 2)
        • gramSchmidt 𝕜 u i ∧
    gramSchmidtNormed 𝕜 u k
      = (‖gramSchmidt 𝕜 u k‖ : 𝕜)⁻¹ • gramSchmidt 𝕜 u k :=
  ⟨eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 u k).symm, rfl⟩

/-- **Gram–Schmidt.** Independent vectors `u` give orthonormal vectors `e`,
and the first `k` of the `e` span the same space as the first `k` of the
`u`. -/
theorem gram_schmidt {n : ℕ} {u : Fin n → W}
    (h : LinearIndependent 𝕜 u) :
    Orthonormal 𝕜 (gramSchmidtNormed 𝕜 u) ∧
    ∀ k, Submodule.span 𝕜 (gramSchmidtNormed 𝕜 u '' Set.Iic k)
      = Submodule.span 𝕜 (u '' Set.Iic k) :=
  ⟨gramSchmidtNormed_orthonormal h,
    fun k => by rw [span_gramSchmidtNormed, span_gramSchmidt_Iic]⟩

/-- It fails, by giving a zero vector, exactly for dependent vectors. -/
theorem gram_schmidt_iff {n : ℕ} (u : Fin n → W) :
    LinearIndependent 𝕜 u ↔ ∀ k, gramSchmidt 𝕜 u k ≠ 0 := by
  refine ⟨fun h k => gramSchmidt_ne_zero k h, fun h => ?_⟩
  have h1 : LinearIndependent 𝕜 (gramSchmidt 𝕜 u) :=
    linearIndependent_of_ne_zero_of_inner_eq_zero h
      fun i j hij => gramSchmidt_orthogonal 𝕜 u hij
  rw [linearIndependent_iff_card_eq_finrank_span] at h1 ⊢
  rw [h1, Set.finrank, Set.finrank, span_gramSchmidt]

end GramSchmidt

/-- The worked example: `(1, 1, 0)`, `(1, 0, 1)`, `(0, 1, 1)` become
`(1, 1, 0)`, `(1/2, -1/2, 1)`, `(-2/3, 2/3, 2/3)`. -/
theorem gram_schmidt_example :
    InnerProductSpace.gramSchmidt ℝ
      ![(!₂[1, 1, 0] : E3), !₂[1, 0, 1], !₂[0, 1, 1]]
      = ![!₂[1, 1, 0], !₂[1 / 2, -1 / 2, 1], !₂[-2 / 3, 2 / 3, 2 / 3]] := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → E3,
      u = ![!₂[1, 1, 0], !₂[1, 0, 1], !₂[0, 1, 1]] := ⟨_, rfl⟩
  rw [← hu]
  have h0 : InnerProductSpace.gramSchmidt ℝ u 0 = !₂[1, 1, 0] := by
    have h := (gram_schmidt_step (𝕜 := ℝ) u 0).1
    rw [h, show Finset.Iio (0 : Fin 3) = ∅ by decide, Finset.sum_empty,
      sub_zero, hu]
    rfl
  have h1 : InnerProductSpace.gramSchmidt ℝ u 1 = !₂[1 / 2, -1 / 2, 1] := by
    have h := (gram_schmidt_step (𝕜 := ℝ) u 1).1
    rw [h, show Finset.Iio (1 : Fin 3) = {0} by decide,
      Finset.sum_singleton, h0, hu]
    ext i
    fin_cases i <;>
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        inner3] <;> norm_num
  have h2 : InnerProductSpace.gramSchmidt ℝ u 2
      = !₂[-2 / 3, 2 / 3, 2 / 3] := by
    have h := (gram_schmidt_step (𝕜 := ℝ) u 2).1
    rw [h, show Finset.Iio (2 : Fin 3) = {0, 1} by decide,
      Finset.sum_pair (by decide), h0, h1, hu]
    ext i
    fin_cases i <;>
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        inner3] <;> norm_num
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Divided by their lengths they are `(1, 1, 0)/√2`, `(1, -1, 2)/√6` and
`(-1, 1, 1)/√3`, and these three vectors are orthonormal. -/
theorem gram_schmidt_example_normed :
    InnerProductSpace.gramSchmidtNormed ℝ
      ![(!₂[1, 1, 0] : E3), !₂[1, 0, 1], !₂[0, 1, 1]]
      = ![(1 / √2) • !₂[1, 1, 0], (1 / √6) • !₂[1, -1, 2],
        (1 / √3) • !₂[-1, 1, 1]] ∧
    Orthonormal ℝ ![(1 / √2) • (!₂[1, 1, 0] : E3), (1 / √6) • !₂[1, -1, 2],
        (1 / √3) • !₂[-1, 1, 1]] := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 3 → E3,
      u = ![!₂[1, 1, 0], !₂[1, 0, 1], !₂[0, 1, 1]] := ⟨_, rfl⟩
  have hw := gram_schmidt_example
  rw [← hu] at hw ⊢
  have hn : ∀ k, ‖InnerProductSpace.gramSchmidt ℝ u k‖
      = ![√2, √6 / 2, 2 / √3] k := by
    intro k
    rw [hw, norm3, sqrt_eq_iff_eq_sq (by positivity)
      (by fin_cases k <;> simp <;> positivity)]
    fin_cases k <;> simp [div_pow] <;> norm_num
  have he : InnerProductSpace.gramSchmidtNormed ℝ u
      = ![(1 / √2) • !₂[1, 1, 0], (1 / √6) • !₂[1, -1, 2],
        (1 / √3) • !₂[-1, 1, 1]] := by
    have h6 : √6 ≠ 0 := by positivity
    have h3 : √3 ≠ 0 := by positivity
    have h3' : √3 * √3 = 3 := mul_self_sqrt (by norm_num)
    funext k
    rw [(gram_schmidt_step (𝕜 := ℝ) u k).2, hn k, hw]
    ext i
    fin_cases k <;> fin_cases i <;> simp <;> field_simp <;> norm_num
  refine ⟨he, he ▸ (gram_schmidt ((gram_schmidt_iff u).2 fun k => ?_)).1⟩
  rw [← norm_pos_iff, hn]
  fin_cases k <;> simp

/-! ## The Hermitian product -/

section Hermitian
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The Hermitian product in coordinates conjugates the first vector; the
square of the length is the sum of the squares `|x k|²`, and it is the product
of the vector with itself. -/
theorem hermitian_formula {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ x y = ∑ k, conj (x k) * y k ∧ ‖x‖ ^ 2 = ∑ k, ‖x k‖ ^ 2 ∧
    inner ℂ x x = ‖x‖ ^ 2 := by
  refine ⟨?_, EuclideanSpace.norm_sq_eq x, inner_self_eq_norm_sq_to_K x⟩
  simp [PiLp.inner_apply, mul_comm]

/-- It is linear in the second slot, conjugate-linear in the first, and an
exchange of the two vectors conjugates it. -/
theorem hermitian_slots (x y z : W) (c : ℂ) :
    inner ℂ x (y + z) = inner ℂ x y + inner ℂ x z ∧
    inner ℂ x (c • y) = c * inner ℂ x y ∧
    inner ℂ (c • x) y = conj c * inner ℂ x y ∧
    inner ℂ y x = conj (inner ℂ x y) :=
  ⟨inner_add_right x y z, inner_smul_right x y c, inner_smul_left x y c,
    (inner_conj_symm y x).symm⟩

/-- Without the conjugate the vector `(1, i)` would have the length zero;
with it the square of the length is `2`. -/
theorem conjugate_needed :
    (1 : ℂ) ^ 2 + Complex.I ^ 2 = 0 ∧
    inner ℂ (!₂[1, Complex.I] : EuclideanSpace ℂ (Fin 2)) !₂[1, Complex.I]
      = 2 := by
  constructor
  · simp
  · rw [(hermitian_formula _ _).1, Fin.sum_univ_two]
    simp
    norm_num

/-- What stays true: the rest after a projection is orthogonal, with
`⟨v, x⟩` in this order, and its length follows from Pythagoras, with
`|⟨v, x⟩| ^ 2`; the inequality of Cauchy and Schwarz with its case of
equality; the triangle inequality. -/
theorem hermitian_laws {v : W} (hv : v ≠ 0) (x : W) :
    inner ℂ v (x - (inner ℂ v x / (‖v‖ : ℂ) ^ 2) • v) = 0 ∧
    ‖x - (inner ℂ v x / (‖v‖ : ℂ) ^ 2) • v‖ ^ 2
      = ‖x‖ ^ 2 - ‖inner ℂ v x‖ ^ 2 / ‖v‖ ^ 2 ∧
    ‖inner ℂ v x‖ ≤ ‖v‖ * ‖x‖ ∧
    (‖inner ℂ v x‖ = ‖v‖ * ‖x‖ ↔ ∃ t : ℂ, x = t • v) ∧
    ‖v + x‖ ≤ ‖v‖ + ‖x‖ := by
  have h0 : inner ℂ v (x - (inner ℂ v x / (‖v‖ : ℂ) ^ 2) • v) = 0 := by
    have h : (‖v‖ : ℂ) ^ 2 ≠ 0 := by simpa using hv
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [Complex.coe_algebraMap]
    rw [div_mul_cancel₀ _ h, sub_self]
  refine ⟨h0, ?_, norm_inner_le_norm v x, ?_, norm_add_le v x⟩
  · obtain ⟨c, hc⟩ : ∃ c, c = inner ℂ v x / (‖v‖ : ℂ) ^ 2 := ⟨_, rfl⟩
    rw [← hc] at h0 ⊢
    have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have h1 : inner ℂ (c • v) (x - c • v) = 0 := by
      rw [inner_smul_left, h0, mul_zero]
    have h2 := @norm_add_sq ℂ W _ _ _ (c • v) (x - c • v)
    rw [h1, map_zero, mul_zero, add_zero, add_sub_cancel, norm_smul] at h2
    have h3 : ‖c‖ = ‖inner ℂ v x‖ / ‖v‖ ^ 2 := by
      rw [hc, norm_div, norm_pow, Complex.norm_real, norm_norm]
    rw [h2, h3]
    field_simp
    ring
  · constructor
    · intro h
      rcases eq_or_ne x 0 with rfl | hx
      · exact ⟨0, by simp⟩
      · obtain ⟨t, -, ht⟩ := (norm_inner_eq_norm_iff hv hx).1 h
        exact ⟨t, ht⟩
    · rintro ⟨t, rfl⟩
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, norm_smul]
      simp
      ring

/-- What changes: only the real part of `⟨x, y⟩` enters the length of a
sum. -/
theorem hermitian_sum (x y : W) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (inner ℂ x y).re := by
  have h := @norm_add_sq ℂ W _ _ _ x y
  rw [h]
  change _ = _ + 2 * RCLike.re (inner ℂ x y)
  ring

end Hermitian

/-! ## The vector product -/

/-- The vector product `u × v`. -/
def cross (u v : E3) : E3 :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The mixed product `[u, v, w] = ⟨u × v, w⟩`. -/
noncomputable def mixed (u v w : E3) : ℝ := ⟪cross u v, w⟫

/-- The definition agrees with Mathlib's `crossProduct`. -/
theorem cross_eq_crossProduct (u v : E3) :
    cross u v
      = WithLp.toLp 2 (crossProduct (WithLp.ofLp u) (WithLp.ofLp v)) := by
  ext i
  fin_cases i <;> simp [cross, cross_apply]

private theorem cross0 (u v : E3) : cross u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
private theorem cross1 (u v : E3) : cross u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
private theorem cross2 (u v : E3) : cross u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- The direction of the vector product: it is orthogonal to both factors,
the mixed product of `u`, `v`, `u × v` is not negative, and an exchange of the
factors reverses it. -/
theorem cross_direction (u v : E3) :
    ⟪cross u v, u⟫ = 0 ∧ ⟪cross u v, v⟫ = 0 ∧
    mixed u v (cross u v) = ‖cross u v‖ ^ 2 ∧ cross v u = -cross u v := by
  refine ⟨?_, ?_, real_inner_self_eq_norm_sq _, ?_⟩
  · rw [inner3, cross0, cross1, cross2]
    ring
  · rw [inner3, cross0, cross1, cross2]
    ring
  · ext i
    fin_cases i <;> simp [cross] <;> ring

/-- **Lagrange's identity.** -/
theorem lagrange_identity (u v : E3) :
    ‖cross u v‖ ^ 2 + ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner3, norm_sq3, norm_sq3, norm_sq3, cross0, cross1, cross2]
  ring

/-- Hence the length of `u × v` is base times height. -/
theorem cross_length (u v : E3) :
    ‖cross u v‖ = ‖u‖ * ‖v‖ * sin (angle u v) := by
  have h0 : 0 ≤ ‖u‖ * ‖v‖ * sin (angle u v) := by
    have := sin_angle_nonneg u v
    positivity
  refine (sq_eq_sq₀ (norm_nonneg _) h0).1 ?_
  have h := lagrange_identity u v
  rw [← cos_angle_mul_norm_mul_norm u v] at h
  linear_combination h
    - ‖u‖ ^ 2 * ‖v‖ ^ 2 * sin_sq_add_cos_sq (angle u v)

/-- The linear map that sends the square with the sides `e₁`, `e₂` to the
parallelogram with the sides `u`, `v`. -/
private noncomputable def onto (u v : E3) : E2 →ₗ[ℝ] E3 :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ ![u, v]

private theorem onto_basis (u v : E3) :
    onto u v ∘ EuclideanSpace.basisFun (Fin 2) ℝ = ![u, v] := by
  funext i
  simp only [onto, Function.comp_apply]
  rw [← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis]

private theorem onto_normDet (u v : E3) :
    (onto u v).normDet = ‖cross u v‖ := by
  refine (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (norm_nonneg _)).1 ?_
  have h := (onto u v).normDet_sq_eq_det_gram
    (EuclideanSpace.basisFun (Fin 2) ℝ)
  have e : ∀ i, onto u v (EuclideanSpace.basisFun (Fin 2) ℝ i)
      = ![u, v] i := congrFun (onto_basis u v)
  simp only [e] at h
  rw [Matrix.det_fin_two] at h
  simp only [Matrix.gram_apply, Matrix.cons_val, real_inner_self_eq_norm_sq,
    RCLike.ofReal_real_eq_id, id_eq] at h
  rw [h, real_inner_comm u v]
  linear_combination -lagrange_identity u v

open MeasureTheory in
/-- The length of `u × v` is the area of the parallelogram with the sides `u`
and `v` (the two-dimensional measure of this subset of space). -/
theorem parallelogram_area (u v : E3) :
    μHE[2].real (parallelepiped ℝ ![u, v]) = ‖cross u v‖ := by
  have h := (onto u v).euclideanHausdorffMeasure_image_eq_normDet_mul_volume
    (parallelepiped ℝ (EuclideanSpace.basisFun (Fin 2) ℝ))
  rw [image_parallelepiped, onto_basis, onto_normDet,
    OrthonormalBasis.volume_parallelepiped, mul_one,
    finrank_euclideanSpace_fin] at h
  rw [Measure.real, h, ENNReal.toReal_ofReal (norm_nonneg _)]

open MeasureTheory in
private theorem half_square :
    volume.real (convexHull ℝ {(0 : E2), !₂[1, 0], !₂[0, 1]}) = 1 / 2 := by
  have h : AffineIndependent ℝ ![(0 : E2), !₂[1, 0], !₂[0, 1]] := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
      ← linearIndependent_equiv (finSuccAboveEquiv 0)]
    have h2 : LinearIndependent ℝ ![(!₂[1, 0] : E2), !₂[0, 1]] := by
      rw [LinearIndependent.pair_iff]
      intro s t h
      have h0 := congrArg (fun x : E2 => x 0) h
      have h1 := congrArg (fun x : E2 => x 1) h
      simp at h0 h1
      exact ⟨h0, h1⟩
    convert h2
    funext i
    fin_cases i <;> simp [finSuccAboveEquiv]
  obtain ⟨s, hs⟩ : ∃ s : Affine.Triangle ℝ E2,
      s.points = ![0, !₂[1, 0], !₂[0, 1]] := ⟨⟨_, h⟩, rfl⟩
  have h1 := s.volume_eq_volume_real_closedInterior
    finrank_euclideanSpace_fin
  have hr : Set.range ![(0 : E2), !₂[1, 0], !₂[0, 1]]
      = {0, !₂[1, 0], !₂[0, 1]} := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [← Affine.Simplex.convexHull_eq_closedInterior, hs, hr] at h1
  rw [← h1, Affine.Triangle.volume_eq_mul_sin s (i₁ := 1) (i₂ := 0)
    (i₃ := 2) (by decide) (by decide) (by decide), hs]
  have ha : EuclideanGeometry.angle (!₂[1, 0] : E2) 0 !₂[0, 1] = π / 2 := by
    rw [EuclideanGeometry.angle, orthogonal_iff]
    simp [inner2]
  simp [ha, dist_eq_norm, EuclideanSpace.norm_eq]

open MeasureTheory in
/-- The area of a triangle in space is half of it: the corners are `a`, `b`,
`c`. -/
theorem triangle_area (a b c : E3) :
    μHE[2].real (convexHull ℝ {a, b, c}) = ‖cross (b - a) (c - a)‖ / 2 := by
  obtain ⟨g, hg⟩ : ∃ g : E2 →ᵃ[ℝ] E3,
      g = (onto (b - a) (c - a)).toAffineMap + AffineMap.const ℝ E2 a :=
    ⟨_, rfl⟩
  have h0 : g 0 = a := by simp [hg]
  have e := congrFun (onto_basis (b - a) (c - a))
  have h1 : g !₂[1, 0] = b := by
    have h := e 0
    have hb : EuclideanSpace.basisFun (Fin 2) ℝ 0 = !₂[1, 0] := by
      ext i
      fin_cases i <;> simp
    simp only [Function.comp_apply, hb, Matrix.cons_val] at h
    simp [hg, h]
  have h2 : g !₂[0, 1] = c := by
    have h := e 1
    have hb : EuclideanSpace.basisFun (Fin 2) ℝ 1 = !₂[0, 1] := by
      ext i
      fin_cases i <;> simp
    simp only [Function.comp_apply, hb, Matrix.cons_val] at h
    simp [hg, h]
  have hi : g '' convexHull ℝ {(0 : E2), !₂[1, 0], !₂[0, 1]}
      = convexHull ℝ {a, b, c} := by
    rw [AffineMap.image_convexHull, Set.image_insert_eq, Set.image_pair, h0,
      h1, h2]
  have hl : g.linear = onto (b - a) (c - a) := by
    ext x
    simp [hg]
  have h := g.euclideanHausdorffMeasure_image
    (convexHull ℝ {(0 : E2), !₂[1, 0], !₂[0, 1]})
  rw [hi, hl, onto_normDet,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume,
    finrank_euclideanSpace_fin] at h
  have h3 := half_square
  rw [Measure.real] at h3 ⊢
  rw [h, ENNReal.toReal_mul, h3, ENNReal.toReal_ofReal (norm_nonneg _)]
  ring

/-- The double product. -/
theorem double_product (u v w : E3) :
    cross u (cross v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  ext i
  fin_cases i <;> simp [cross, inner3] <;> ring

/-- The vector product is not associative: with the first two vectors of the
standard basis, `e₁ × (e₁ × e₂) = -e₂`, but `(e₁ × e₁) × e₂ = 0`. -/
theorem cross_not_associative :
    cross !₂[1, 0, 0] (cross !₂[1, 0, 0] !₂[0, 1, 0]) = -!₂[0, 1, 0] ∧
    cross (cross !₂[1, 0, 0] !₂[1, 0, 0]) !₂[0, 1, 0] = 0 := by
  constructor <;> ext i <;> fin_cases i <;> simp [cross]

/-- What replaces the associative law: the identity of Jacobi. -/
theorem jacobi_identity (u v w : E3) :
    cross u (cross v w) + cross v (cross w u) + cross w (cross u v) = 0 := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- The vector product vanishes exactly on parallel vectors. -/
theorem cross_eq_zero_iff {u : E3} (hu : u ≠ 0) (v : E3) :
    cross u v = 0 ↔ ∃ t : ℝ, v = t • u := by
  rw [← cauchy_schwarz_eq_iff hu]
  have h := lagrange_identity u v
  constructor
  · intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_add, ← mul_pow] at h
    rw [← abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
    exact sq_eq_sq_iff_abs_eq_abs _ _ |>.1 h
  · intro h0
    have h1 : ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← sq_abs, h0, mul_pow]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))

/-! ## The mixed product -/

/-- The mixed product is the determinant with the rows `u`, `v`, `w`, a sum
of six products. -/
theorem mixed_eq_det (u v w : E3) :
    mixed u v w
      = Matrix.det !![u 0, u 1, u 2; v 0, v 1, v 2; w 0, w 1, w 2] ∧
    mixed u v w = u 0 * v 1 * w 2 + u 1 * v 2 * w 0 + u 2 * v 0 * w 1
      - u 2 * v 1 * w 0 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2 := by
  rw [mixed, inner3, cross0, cross1, cross2, Matrix.det_fin_three]
  constructor
  · simp
    ring
  · ring

/-- The axes have the mixed product `1`; a cyclic change of the three vectors
keeps the mixed product, an exchange of two of them changes its sign. -/
theorem mixed_rules (u v w : E3) :
    mixed !₂[1, 0, 0] !₂[0, 1, 0] !₂[0, 0, 1] = 1 ∧
    mixed v w u = mixed u v w ∧ mixed v u w = -mixed u v w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mixed, inner3]
    simp [cross]
  all_goals
    simp only [mixed, inner3, cross0, cross1, cross2]
    ring

/-- Base times height: `‖u × v‖` is the area of the base, and the height is
the length of the projection of `w` on the direction of `u × v`. -/
theorem mixed_base_height (u v w : E3) :
    |mixed u v w| = ‖cross u v‖ * (‖w‖ * |cos (angle (cross u v) w)|) := by
  rw [mixed, (law_of_cosines _ _).2.2, abs_mul, abs_mul, abs_norm, abs_norm,
    mul_assoc]

open MeasureTheory in
/-- The absolute value of the mixed product is the volume of the box (the
parallelepiped) with the edges `u`, `v`, `w`. -/
theorem box_volume (u v w : E3) :
    volume.real (parallelepiped ℝ ![u, v, w]) = |mixed u v w| := by
  have h := MeasureTheory.Measure.addHaar_parallelepiped
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis ![u, v, w]
  rw [OrthonormalBasis.addHaar_eq_volume] at h
  rw [Measure.real, h, ENNReal.toReal_ofReal (abs_nonneg _),
    (mixed_eq_det u v w).1,
    Module.Basis.det_apply, ← Matrix.det_transpose]
  congr 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply]

private theorem mixed_eq_zero_dep (u v w : E3) :
    mixed u v w = 0 ↔ ¬ LinearIndependent ℝ ![u, v, w] := by
  rw [(mixed_eq_det u v w).1, ← Matrix.exists_vecMul_eq_zero_iff,
    Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g, ?_, Function.ne_iff.1 hg⟩
    ext i
    have hi := congrFun h i
    fin_cases i <;>
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hi
  · rintro ⟨g, h, hg⟩
    refine ⟨g, Function.ne_iff.2 hg, ?_⟩
    ext i
    have hi := congrArg (fun x : E3 => x i) h
    fin_cases i <;>
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using hi

/-- The mixed product is zero exactly when the three vectors lie in one plane
through the origin, with some normal `n`; and exactly when they are
dependent. -/
theorem mixed_eq_zero_iff (u v w : E3) :
    (mixed u v w = 0
      ↔ ∃ n : E3, n ≠ 0 ∧ ⟪n, u⟫ = 0 ∧ ⟪n, v⟫ = 0 ∧ ⟪n, w⟫ = 0) ∧
    (mixed u v w = 0 ↔ ¬ LinearIndependent ℝ ![u, v, w]) := by
  refine ⟨?_, mixed_eq_zero_dep u v w⟩
  rw [(mixed_eq_det u v w).1, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨g, hg, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
    refine ⟨WithLp.toLp 2 g, by simpa using hg, ?_, ?_, ?_⟩ <;>
      simp only [inner3] <;> linarith
  · rintro ⟨n, hn, h0, h1, h2⟩
    rw [inner3] at h0 h1 h2
    refine ⟨WithLp.ofLp n, by simpa using hn, ?_⟩
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> linarith

/-- Base times height over three: the case of four points that span a
tetrahedron. -/
private theorem simplex_volume (s : Affine.Simplex ℝ E3 3) :
    s.volume = |mixed (s.points 1 - s.points 0) (s.points 2 - s.points 0)
      (s.points 3 - s.points 0)| / 6 := by
  obtain ⟨u, hu⟩ : ∃ u, u = s.points 1 - s.points 0 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = s.points 2 - s.points 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = s.points 3 - s.points 0 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = s.points 3 - s.altitudeFoot 3 := ⟨_, rfl⟩
  rw [← hu, ← hv, ← hw]
  -- the base is the triangle of the first three points
  have hT : (s.faceOpposite 3).volume = 2⁻¹ * ‖cross u v‖ := by
    have e : ∀ i : Fin 3,
        (s.faceOpposite 3).points i = s.points i.castSucc := by
      intro i
      rw [Affine.Simplex.faceOpposite_point_eq_point_succAbove]
      fin_cases i <;> rfl
    have h := Affine.Triangle.volume_eq_mul_sin (s.faceOpposite 3)
      (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide) (by decide)
    rw [e, e, e] at h
    refine h.trans ?_
    rw [cross_length, hu, hv, EuclideanGeometry.angle, dist_eq_norm,
      dist_eq_norm, norm_sub_rev (s.points (Fin.castSucc 0))]
    simp only [vsub_eq_sub, ← mul_assoc]
    rfl
  have hn : 0 < ‖cross u v‖ := by
    have := (s.faceOpposite 3).volume_pos
    rw [hT] at this
    linarith
  -- the height is orthogonal to the base
  have ho : ∀ j : Fin 4, 3 ≠ j → ⟪s.points j - s.altitudeFoot 3, g⟫ = 0 := by
    intro j hj
    rw [hg]
    exact s.inner_vsub_altitudeFoot_vsub_altitudeFoot_eq_zero hj
  have h0 := ho 0 (by decide)
  have h1 := ho 1 (by decide)
  have h2 := ho 2 (by decide)
  have hug : ⟪u, g⟫ = 0 := by
    rw [hu, ← sub_sub_sub_cancel_right _ _ (s.altitudeFoot 3), inner_sub_left,
      h1, h0, sub_zero]
  have hvg : ⟪v, g⟫ = 0 := by
    rw [hv, ← sub_sub_sub_cancel_right _ _ (s.altitudeFoot 3), inner_sub_left,
      h2, h0, sub_zero]
  have hwg : ⟪w, g⟫ = ‖g‖ ^ 2 := by
    rw [hw, ← sub_sub_sub_cancel_right _ _ (s.altitudeFoot 3), inner_sub_left,
      h0, sub_zero, ← hg, real_inner_self_eq_norm_sq]
  -- so it is a multiple of `u × v`
  have hpar : cross (cross u v) g = 0 := by
    rw [(cross_direction g (cross u v)).2.2.2, double_product,
      real_inner_comm v g, hvg,
      real_inner_comm u g, hug]
    simp
  obtain ⟨t, ht⟩ := (cross_eq_zero_iff (norm_pos_iff.1 hn) g).1 hpar
  have hh : s.height 3 = |t| * ‖cross u v‖ := by
    rw [Affine.Simplex.height, dist_eq_norm, ← hg, ht, norm_smul,
      Real.norm_eq_abs]
  have hm : t * mixed u v w = t ^ 2 * ‖cross u v‖ ^ 2 := by
    rw [ht, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_comm (cross u v) w] at hwg
    exact hwg
  have ht0 : t ≠ 0 := by
    rintro rfl
    have := s.height_pos 3
    rw [hh, abs_zero, zero_mul] at this
    exact lt_irrefl _ this
  have hm' : mixed u v w = t * ‖cross u v‖ ^ 2 := by
    apply mul_left_cancel₀ ht0
    rw [hm]
    ring
  rw [s.volume_eq 3, hT, hh, hm', abs_mul,
    abs_of_nonneg (sq_nonneg ‖cross u v‖)]
  push_cast
  ring

open MeasureTheory in
/-- The volume of the solid tetrahedron with the corners `a`, `b`, `c`, `d` is
a sixth of the mixed product of three edges from one corner. -/
theorem tetrahedron_volume (a b c d : E3) :
    volume.real (convexHull ℝ {a, b, c, d})
      = |mixed (b - a) (c - a) (d - a)| / 6 := by
  have hr : Set.range ![a, b, c, d] = {a, b, c, d} := by
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  by_cases h : AffineIndependent ℝ ![a, b, c, d]
  · obtain ⟨s, hs⟩ : ∃ s : Affine.Simplex ℝ E3 3, s.points = ![a, b, c, d] :=
      ⟨⟨_, h⟩, rfl⟩
    have h1 := s.volume_eq_volume_real_closedInterior
      finrank_euclideanSpace_fin
    rw [← Affine.Simplex.convexHull_eq_closedInterior, hs, hr,
      simplex_volume, hs] at h1
    exact h1.symm
  · -- the four points lie in one plane, and both sides are zero
    have h0 : mixed (b - a) (c - a) (d - a) = 0 := by
      rw [mixed_eq_zero_dep]
      intro hl
      apply h
      rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
        ← linearIndependent_equiv (finSuccAboveEquiv 0)]
      convert hl
      funext i
      fin_cases i <;> rfl
    have h1 : volume (convexHull ℝ {a, b, c, d}) = 0 := by
      refine measure_mono_null (convexHull_subset_affineSpan _)
        (Measure.addHaar_affineSubspace volume _ ?_)
      intro ht
      have h2 := (finrank_vectorSpan_le_iff_not_affineIndependent ℝ
        ![a, b, c, d] (n := 2) (by simp)).2 h
      rw [hr, ← direction_affineSpan, ht, AffineSubspace.direction_top,
        finrank_top, finrank_euclideanSpace_fin] at h2
      omega
    rw [Measure.real, h1, h0]
    simp

open MeasureTheory in
/-- Four corners of the unit cube, no two of them on one edge, span a regular
tetrahedron: its edges are `√2` and its volume is `1/3`. Each of the other
four corners of the cube, with its three neighbours, spans a piece of the
volume `1/6`. -/
theorem tetrahedron_in_cube :
    (∀ i j : Fin 4, i ≠ j →
      dist (![!₂[0, 0, 0], !₂[1, 1, 0], !₂[1, 0, 1], !₂[0, 1, 1]] i : E3)
        (![!₂[0, 0, 0], !₂[1, 1, 0], !₂[1, 0, 1], !₂[0, 1, 1]] j) = √2) ∧
    cross !₂[1, 1, 0] !₂[1, 0, 1] = !₂[1, -1, -1] ∧
    mixed !₂[1, 1, 0] !₂[1, 0, 1] !₂[0, 1, 1] = -2 ∧
    volume.real (convexHull ℝ
      {(!₂[0, 0, 0] : E3), !₂[1, 1, 0], !₂[1, 0, 1], !₂[0, 1, 1]})
      = 1 / 3 ∧
    volume.real (convexHull ℝ
      {(!₂[1, 0, 0] : E3), !₂[0, 0, 0], !₂[1, 1, 0], !₂[1, 0, 1]})
      = 1 / 6 ∧
    volume.real (convexHull ℝ
      {(!₂[0, 1, 0] : E3), !₂[0, 0, 0], !₂[1, 1, 0], !₂[0, 1, 1]})
      = 1 / 6 ∧
    volume.real (convexHull ℝ
      {(!₂[0, 0, 1] : E3), !₂[0, 0, 0], !₂[1, 0, 1], !₂[0, 1, 1]})
      = 1 / 6 ∧
    volume.real (convexHull ℝ
      {(!₂[1, 1, 1] : E3), !₂[1, 1, 0], !₂[1, 0, 1], !₂[0, 1, 1]})
      = 1 / 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    rw [dist_eq_norm, eq_comm, sqrt_eq_iff_eq_sq (by norm_num)
      (norm_nonneg _), norm_sq3]
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  · ext i
    fin_cases i <;> simp [cross]
  · simp [mixed, inner3, cross]
    norm_num
  · rw [tetrahedron_volume, mixed, inner3, cross0, cross1, cross2]
    simp
    norm_num
  all_goals
    rw [tetrahedron_volume, mixed, inner3, cross0, cross1, cross2]
    simp

/-! ## A mirror and the three products -/

/-- A mirror in a plane through the origin: a linear map that keeps the
vectors of the plane and reverses its unit normal `n`. -/
def IsMirror (S : E3 →ₗ[ℝ] E3) : Prop :=
  ∃ n : E3, ‖n‖ = 1 ∧ S n = -n ∧ ∀ x, ⟪n, x⟫ = 0 → S x = x

private theorem mirror_formula {S : E3 →ₗ[ℝ] E3} {n : E3} (hn : ‖n‖ = 1)
    (h1 : S n = -n) (h2 : ∀ x, ⟪n, x⟫ = 0 → S x = x) (x : E3) :
    S x = x - (2 * ⟪n, x⟫) • n := by
  have h := h2 (x - ⟪n, x⟫ • n) (by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn]
    ring)
  rw [map_sub, map_smul, h1] at h
  rw [sub_eq_iff_eq_add.1 h]
  module

/-- A mirror keeps the scalar product, reverses the image of the vector
product and changes the sign of the mixed product. -/
theorem mirror_products {S : E3 →ₗ[ℝ] E3} (hS : IsMirror S) (u v w : E3) :
    ⟪S u, S v⟫ = ⟪u, v⟫ ∧ cross (S u) (S v) = -S (cross u v) ∧
    mixed (S u) (S v) (S w) = -mixed u v w := by
  obtain ⟨n, hn, h1, h2⟩ := hS
  have hf := mirror_formula hn h1 h2
  have hnn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    rw [← norm_sq3, hn, one_pow]
  have hi : ∀ x y : E3, ⟪S x, S y⟫ = ⟪x, y⟫ := by
    intro x y
    rw [hf, hf, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      real_inner_comm n x]
    ring
  have hc : cross (S u) (S v) = -S (cross u v) := by
    rw [hf, hf, hf]
    ext i
    fin_cases i <;>
      simp only [inner3, cross0, cross1, cross2, PiLp.sub_apply,
        PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk]
    · linear_combination -2 * (u 1 * v 2 - u 2 * v 1) * hnn
    · linear_combination -2 * (u 2 * v 0 - u 0 * v 2) * hnn
    · linear_combination -2 * (u 0 * v 1 - u 1 * v 0) * hnn
  refine ⟨hi u v, hc, ?_⟩
  rw [mixed, hc, inner_neg_left, hi, mixed]

/-- Two mirrors one after the other keep all three products. -/
theorem two_mirrors_products {S T : E3 →ₗ[ℝ] E3} (hS : IsMirror S)
    (hT : IsMirror T) (u v w : E3) :
    ⟪T (S u), T (S v)⟫ = ⟪u, v⟫ ∧
    cross (T (S u)) (T (S v)) = T (S (cross u v)) ∧
    mixed (T (S u)) (T (S v)) (T (S w)) = mixed u v w := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(mirror_products hT _ _ 0).1, (mirror_products hS _ _ 0).1]
  · rw [(mirror_products hT _ _ 0).2.1, (mirror_products hS _ _ 0).2.1,
      map_neg, neg_neg]
  · rw [(mirror_products hT _ _ _).2.2, (mirror_products hS _ _ _).2.2,
      neg_neg]

open Submodule in
/-- Every unit vector `n` is the normal of exactly one mirror, and the mirror
in the plane of the first two axes is `(x₁, x₂, x₃) ↦ (x₁, x₂, -x₃)`. -/
theorem mirror_exists {n : E3} (hn : ‖n‖ = 1) :
    (∃! S : E3 →ₗ[ℝ] E3, S n = -n ∧ ∀ x, ⟪n, x⟫ = 0 → S x = x) ∧
    ∀ S : E3 →ₗ[ℝ] E3, S !₂[0, 0, 1] = -!₂[0, 0, 1] →
      (∀ x, ⟪(!₂[0, 0, 1] : E3), x⟫ = 0 → S x = x) →
      ∀ x, S x = !₂[x 0, x 1, -x 2] := by
  constructor
  · -- Mathlib's reflection in the plane orthogonal to `n`
    have h1 : (ℝ ∙ n)ᗮ.reflection.toLinearMap n = -n :=
      reflection_orthogonalComplement_singleton_eq_neg n
    have h2 : ∀ x, ⟪n, x⟫ = 0 → (ℝ ∙ n)ᗮ.reflection.toLinearMap x = x :=
      fun x hx => reflection_mem_subspace_eq_self
        (mem_orthogonal_singleton_iff_inner_right.2 hx)
    refine ⟨(ℝ ∙ n)ᗮ.reflection.toLinearMap, ⟨h1, h2⟩, ?_⟩
    rintro S ⟨h3, h4⟩
    refine LinearMap.ext fun x => ?_
    rw [mirror_formula hn h3 h4 x, mirror_formula hn h1 h2 x]
  · intro S h1 h2 x
    have h3 : ‖(!₂[0, 0, 1] : E3)‖ = 1 := by
      rw [norm3]
      simp
    refine (mirror_formula h3 h1 h2 x).trans ?_
    ext i
    fin_cases i <;> simp [inner3]
    ring

/-! ## Lines and planes -/

/-- The points `p + s u + t v` are exactly the points `x` for which `x - p` is
orthogonal to `u × v`. -/
private theorem plane_through {u v : E3} (h : cross u v ≠ 0) (p x : E3) :
    (∃ s t : ℝ, x = p + s • u + t • v) ↔ ⟪cross u v, x - p⟫ = 0 := by
  constructor
  · rintro ⟨s, t, rfl⟩
    rw [show p + s • u + t • v - p = s • u + t • v by abel, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, (cross_direction u v).1,
      (cross_direction u v).2.1]
    ring
  · intro h0
    have hn : ‖cross u v‖ ^ 2 ≠ 0 := by simpa using h
    obtain ⟨w, hw⟩ : ∃ w, w = x - p := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α, α = ⟪w, u⟫ * ‖v‖ ^ 2 - ⟪w, v⟫ * ⟪u, v⟫ := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = ⟪w, v⟫ * ‖u‖ ^ 2 - ⟪w, u⟫ * ⟪u, v⟫ := ⟨_, rfl⟩
    -- the double product: `n × (w × n) = ‖n‖² w`, because `⟨n, w⟩ = 0`
    have h1 : ‖cross u v‖ ^ 2 • w = α • u + β • v := by
      rw [← hw, inner3, cross0, cross1, cross2] at h0
      ext i
      fin_cases i <;>
        simp only [hα, hβ, norm_sq3, inner3, cross0, cross1,
          cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · linear_combination (u 1 * v 2 - u 2 * v 1) * h0
      · linear_combination (u 2 * v 0 - u 0 * v 2) * h0
      · linear_combination (u 0 * v 1 - u 1 * v 0) * h0
    refine ⟨α / ‖cross u v‖ ^ 2, β / ‖cross u v‖ ^ 2, ?_⟩
    have h2 : w = (α / ‖cross u v‖ ^ 2) • u + (β / ‖cross u v‖ ^ 2) • v := by
      rw [div_eq_inv_mul, div_eq_inv_mul, ← smul_smul, ← smul_smul,
        ← smul_add, ← h1, smul_smul, inv_mul_cancel₀ hn, one_smul]
    rw [add_assoc, ← h2, hw, add_sub_cancel]

/-- A plane in two forms: the points `p + s u + t v` are exactly the points
`x` with `⟨n, x⟩ = c`, where `n = u × v` is not zero and `c = ⟨n, p⟩`. -/
theorem plane_two_forms {u v : E3} (h : cross u v ≠ 0) (p x : E3) :
    (∃ s t : ℝ, x = p + s • u + t • v)
      ↔ ⟪cross u v, x⟫ = ⟪cross u v, p⟫ := by
  rw [plane_through h, inner_sub_right, sub_eq_zero]

/-- Some vector `a` is not parallel to `n`. -/
private theorem not_parallel {n : E3} (hn : n ≠ 0) : ∃ a, cross n a ≠ 0 := by
  by_contra! h
  have h0 := h !₂[1, 0, 0]
  have h1 := h !₂[0, 1, 0]
  apply hn
  have e1 := congrArg (fun x : E3 => x 1) h0
  have e2 := congrArg (fun x : E3 => x 2) h0
  have e0 := congrArg (fun x : E3 => x 2) h1
  simp [cross] at e0 e1 e2
  ext i
  fin_cases i <;> simp [e0, e1, e2]

/-- Conversely, for every `n ≠ 0` and every `c` the points with
`⟨n, x⟩ = c` form a plane, and `u × v` is a multiple of `n`. -/
theorem normal_form_is_plane {n : E3} (hn : n ≠ 0) (c : ℝ) :
    ∃ p u v : E3, cross u v ≠ 0 ∧ (∃ t : ℝ, cross u v = t • n) ∧
      ∀ x, ⟪n, x⟫ = c ↔ ∃ s t : ℝ, x = p + s • u + t • v := by
  have hn2 : ‖n‖ ^ 2 ≠ 0 := by simpa using hn
  obtain ⟨a, ha⟩ := not_parallel hn
  obtain ⟨u, hu⟩ : ∃ u, u = cross n a := ⟨_, rfl⟩
  rw [← hu] at ha
  have hnu : ⟪u, n⟫ = 0 := by
    rw [hu]
    exact (cross_direction n a).1
  have hu2 : ‖u‖ ^ 2 ≠ 0 := by simpa using ha
  have huv : cross u (cross n u) = ‖u‖ ^ 2 • n := by
    rw [double_product, hnu, real_inner_self_eq_norm_sq, zero_smul, sub_zero]
  refine ⟨(c / ‖n‖ ^ 2) • n, u, cross n u, ?_, ⟨_, huv⟩, fun x => ?_⟩
  · rw [huv]
    exact smul_ne_zero hu2 hn
  · rw [plane_through (by rw [huv]; exact smul_ne_zero hu2 hn), huv,
      real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn2, mul_eq_zero,
      or_iff_right hu2, sub_eq_zero]

/-- The angle of two planes with the normals `n` and `m` is the smaller one of
the angle of `n`, `m` and the angle that completes it to `180°`. -/
theorem plane_plane_angle (n m : V) :
    cos (min (angle n m) (π - angle n m)) = |⟪n, m⟫| / (‖n‖ * ‖m‖) := by
  have hp : 0 ≤ ‖n‖ * ‖m‖ := by positivity
  have key : arccos (|⟪n, m⟫| / (‖n‖ * ‖m‖))
      = min (angle n m) (π - angle n m) := by
    rw [angle, ← arccos_neg]
    rcases le_total 0 ⟪n, m⟫ with h | h
    · have h1 : 0 ≤ ⟪n, m⟫ / (‖n‖ * ‖m‖) := div_nonneg h hp
      rw [abs_of_nonneg h, min_eq_left (arccos_le_arccos (by linarith))]
    · have h1 : ⟪n, m⟫ / (‖n‖ * ‖m‖) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h hp
      rw [abs_of_nonpos h, neg_div,
        min_eq_right (arccos_le_arccos (by linarith))]
  have h0 : 0 ≤ |⟪n, m⟫| / (‖n‖ * ‖m‖) := by positivity
  rw [← key, cos_arccos (by linarith)
    (div_le_one_of_le₀ (abs_real_inner_le_norm n m) hp)]

private theorem line_plane {n v : V} (hn : n ≠ 0)
    (h : v - (⟪n, v⟫ / ‖n‖ ^ 2) • n ≠ 0) :
    sin (angle v (v - (⟪n, v⟫ / ‖n‖ ^ 2) • n)) = |⟪n, v⟫| / (‖n‖ * ‖v‖) := by
  obtain ⟨w, hw⟩ : ∃ w, w = v - (⟪n, v⟫ / ‖n‖ ^ 2) • n := ⟨_, rfl⟩
  have h1 := projection v hn
  rw [← hw] at h h1 ⊢
  have hn' : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 h
  have hvw : ⟪v, w⟫ = ‖w‖ ^ 2 := by
    have e : v = w + (⟪n, v⟫ / ‖n‖ ^ 2) • n := by rw [hw, sub_add_cancel]
    nth_rewrite 1 [e]
    rw [inner_add_left, real_inner_smul_left, h1.1, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hv' : 0 < ‖v‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    rw [h0, inner_zero_left] at hvw
    exact (pow_pos hw' 2).ne hvw
  refine (sq_eq_sq₀ (sin_angle_nonneg _ _) (by positivity)).1 ?_
  rw [sin_sq, cos_angle, hvw, div_pow, div_pow, sq_abs]
  have h2 := h1.2
  field_simp at h2 ⊢
  linear_combination -h2

/-- The angle of a line and a plane: between the direction `v` of the line
and its projection on the plane with the normal `n`. If `v` is itself a
normal, the projection is zero and the angle is `90°`. -/
theorem line_plane_angle {n v : V} (hn : n ≠ 0) (hv : v ≠ 0) :
    sin (angle v (v - (⟪n, v⟫ / ‖n‖ ^ 2) • n)) = |⟪n, v⟫| / (‖n‖ * ‖v‖) ∧
    ((∃ t : ℝ, v = t • n) →
      angle v (v - (⟪n, v⟫ / ‖n‖ ^ 2) • n) = π / 2) := by
  have h0 : (∃ t : ℝ, v = t • n) → v - (⟪n, v⟫ / ‖n‖ ^ 2) • n = 0 := by
    rintro ⟨t, rfl⟩
    have h : ‖n‖ ^ 2 ≠ 0 := by simpa using hn
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ h, sub_self]
  refine ⟨?_, fun h => by rw [h0 h, angle_zero_right]⟩
  by_cases h : v - (⟪n, v⟫ / ‖n‖ ^ 2) • n = 0
  · rw [h, angle_zero_right, sin_pi_div_two,
      (cauchy_schwarz_eq_iff hn v).2 ⟨_, sub_eq_zero.1 h⟩, div_self]
    exact mul_ne_zero (norm_ne_zero_iff.2 hn) (norm_ne_zero_iff.2 hv)
  · exact line_plane hn h

/-- The distance of the point `q` from the plane `⟨n, x⟩ = c`: the number
`|⟨n, q⟩ - c| / ‖n‖` is attained, and no point of the plane is nearer. -/
theorem point_plane {n : V} (hn : n ≠ 0) (c : ℝ) (q : V) :
    IsLeast {d : ℝ | ∃ x : V, ⟪n, x⟫ = c ∧ d = ‖q - x‖}
      (|⟪n, q⟫ - c| / ‖n‖) := by
  have h : ‖n‖ ≠ 0 := by simpa using hn
  constructor
  · refine ⟨q - ((⟪n, q⟫ - c) / ‖n‖ ^ 2) • n, ?_, ?_⟩
    · rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 h)]
      ring
    · rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_div,
        abs_of_nonneg (sq_nonneg ‖n‖)]
      field_simp
  · rintro d ⟨x, hx, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.2 hn), ← hx, ← inner_sub_right, mul_comm]
    exact cauchy_schwarz n (q - x)

/-- The distance of the point `q` from the line `a + t v`: the area of the
parallelogram divided by its base. -/
theorem point_line (a q : E3) {v : E3} (hv : v ≠ 0) :
    IsLeast {d : ℝ | ∃ t : ℝ, d = ‖q - (a + t • v)‖}
      (‖cross (q - a) v‖ / ‖v‖) := by
  have h : 0 < ‖v‖ := norm_pos_iff.2 hv
  have key : ∀ t : ℝ, ‖q - (a + t • v)‖ ^ 2 * ‖v‖ ^ 2
      = ‖cross (q - a) v‖ ^ 2 + (⟪q - a, v⟫ - t * ‖v‖ ^ 2) ^ 2 := by
    intro t
    rw [show q - (a + t • v) = (q - a) - t • v by abel, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linear_combination -lagrange_identity (q - a) v
  constructor
  · refine ⟨⟪q - a, v⟫ / ‖v‖ ^ 2, ?_⟩
    rw [div_eq_iff h.ne']
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, key, div_mul_cancel₀ _ (pow_ne_zero 2 h.ne'), sub_self]
    ring
  · rintro d ⟨t, rfl⟩
    rw [div_le_iff₀ h]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, key]
    linarith [sq_nonneg (⟪q - a, v⟫ - t * ‖v‖ ^ 2)]

/-- The distance of the parallel lines `a + s v` and `b + t v` is the distance
of any point of the second one, here `b`, from the first one. -/
theorem parallel_lines (a b : E3) {v : E3} (hv : v ≠ 0) :
    IsLeast {d : ℝ | ∃ s t : ℝ, d = ‖(b + t • v) - (a + s • v)‖}
      (‖cross (b - a) v‖ / ‖v‖) := by
  have h := point_line a b hv
  constructor
  · obtain ⟨s, hs⟩ := h.1
    exact ⟨s, 0, by rw [hs, zero_smul, add_zero]⟩
  · rintro d ⟨s, t, rfl⟩
    refine h.2 ⟨s - t, ?_⟩
    congr 1
    module

/-- The distance of the lines `a + s u` and `b + t v` that are not parallel:
the volume of the box divided by the area of its base. The lines lie in two
parallel planes with the normal `u × v`. -/
theorem skew_lines (a b : E3) {u v : E3} (h : cross u v ≠ 0) :
    IsLeast {d : ℝ | ∃ s t : ℝ, d = ‖(b + t • v) - (a + s • u)‖}
      (|mixed u v (b - a)| / ‖cross u v‖) ∧
    (∀ s : ℝ, ⟪cross u v, a + s • u⟫ = ⟪cross u v, a⟫) ∧
    ∀ t : ℝ, ⟪cross u v, b + t • v⟫ = ⟪cross u v, b⟫ := by
  have hn : ‖cross u v‖ ≠ 0 := by simpa using h
  refine ⟨⟨?_, ?_⟩, fun s => ?_, fun t => ?_⟩
  · -- `b - a` without its part along `u × v` lies in the plane of `u`, `v`
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ⟪cross u v, b - a⟫ / ‖cross u v‖ ^ 2 := ⟨_, rfl⟩
    obtain ⟨s, t, hst⟩ :=
      (plane_through h 0 ((b - a) - δ • cross u v)).2 (by
        rw [sub_zero, hδ]
        exact (projection _ h).1)
    refine ⟨s, -t, ?_⟩
    have e : (b + (-t) • v) - (a + s • u) = δ • cross u v := by
      rw [show (b + (-t) • v) - (a + s • u)
        = ((b - a) - δ • cross u v) - (0 + s • u + t • v) + δ • cross u v by
        module, hst, sub_self, zero_add]
    rw [e, norm_smul, Real.norm_eq_abs, hδ, abs_div,
      abs_of_nonneg (sq_nonneg ‖cross u v‖), mixed]
    field_simp
  · rintro d ⟨s, t, rfl⟩
    rw [div_le_iff₀ (norm_pos_iff.2 h), mul_comm]
    have e : mixed u v (b - a)
        = ⟪cross u v, (b + t • v) - (a + s • u)⟫ := by
      rw [show (b + t • v) - (a + s • u) = (b - a) + t • v - s • u by module,
        inner_sub_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, (cross_direction u v).1,
        (cross_direction u v).2.1, mixed]
      ring
    rw [e]
    exact cauchy_schwarz _ _
  · rw [inner_add_right, real_inner_smul_right, (cross_direction u v).1,
      mul_zero, add_zero]
  · rw [inner_add_right, real_inner_smul_right, (cross_direction u v).2.1,
      mul_zero, add_zero]

private theorem diagonal_ne_zero : (!₂[1, 1, 1] : E3) ≠ 0 := fun h => by
  simpa using congrArg (fun x : E3 => x 0) h

private theorem root_between {x lo hi : ℝ} (h0 : 0 ≤ lo) (h1 : lo ^ 2 < x)
    (h2 : x < hi ^ 2) (h3 : 0 < hi) : lo < √x ∧ √x < hi :=
  ⟨(lt_sqrt h0).2 h1, (sqrt_lt' h3).2 h2⟩

/-- In the unit cube the corner `0` is at the distance `1/√3 = 0.577` from the
plane `x + y + z = 1` through the three corners next to it, and the corner
`(1, 0, 0)` at the distance `√(2/3) = 0.816` from the diagonal through `0`.
Both feet are the point `(1/3, 1/3, 1/3)`, and the perpendiculars make a right
angle there. -/
theorem cube_distances :
    IsLeast {d : ℝ | ∃ x : E3, ⟪!₂[1, 1, 1], x⟫ = 1 ∧ d = ‖0 - x‖}
      (1 / √3) ∧
    IsLeast {d : ℝ | ∃ t : ℝ,
      d = ‖(!₂[1, 0, 0] : E3) - (0 + t • !₂[1, 1, 1])‖} √(2 / 3) ∧
    cross !₂[1, 0, 0] !₂[1, 1, 1] = !₂[0, -1, 1] ∧
    (∀ p ∈ ({!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]} : Set E3),
      ⟪!₂[1, 1, 1], p⟫ = 1) ∧
    ⟪(!₂[1, 1, 1] : E3), !₂[1 / 3, 1 / 3, 1 / 3]⟫ = 1 ∧
    ‖(!₂[1 / 3, 1 / 3, 1 / 3] : E3)‖ = 1 / √3 ∧
    dist (!₂[1, 0, 0] : E3) !₂[1 / 3, 1 / 3, 1 / 3] = √(2 / 3) ∧
    ⟪(0 : E3) - !₂[1 / 3, 1 / 3, 1 / 3],
      !₂[1, 0, 0] - !₂[1 / 3, 1 / 3, 1 / 3]⟫ = 0 ∧
    0.5773 < 1 / √3 ∧ 1 / √3 < 0.5774 ∧
    0.8164 < √(2 / 3) ∧ √(2 / 3) < 0.8166 := by
  have h3 : 1 / √3 = √(1 / 3) := by
    rw [sqrt_div (by norm_num), sqrt_one]
  have h4 := root_between (x := 1 / 3) (lo := 0.5773) (hi := 0.5774)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 := root_between (x := 2 / 3) (lo := 0.8164) (hi := 0.8166)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by rw [h3]; exact h4.1,
    by rw [h3]; exact h4.2, h5.1, h5.2⟩
  · convert point_plane diagonal_ne_zero 1 0 using 1
    rw [inner_zero_right, norm3]
    norm_num
  · convert point_line 0 !₂[1, 0, 0] diagonal_ne_zero using 1
    rw [norm3, norm3, sqrt_div (by norm_num), cross0, cross1, cross2]
    norm_num
  · ext i
    fin_cases i <;> simp [cross]
  · rintro p (rfl | rfl | rfl) <;> rw [inner3] <;> simp
  · rw [inner3]
    norm_num
  · rw [h3, norm3]
    norm_num
  · rw [dist_eq_norm, norm3]
    norm_num
  · rw [inner3]
    norm_num

/-- The distance of the diagonal of the unit cube through `0` from the
diagonal of the face `z = 0` that does not meet it is `1/√6 = 0.408`. The
nearest points are `(1/3, 1/3, 1/3)` and `(1/2, 1/2, 0)`. -/
theorem skew_example :
    cross !₂[1, 1, 1] !₂[-1, 1, 0] = !₂[-1, -1, 2] ∧
    mixed !₂[1, 1, 1] !₂[-1, 1, 0] (!₂[1, 0, 0] - 0) = -1 ∧
    IsLeast {d : ℝ | ∃ s t : ℝ, d = ‖((!₂[1, 0, 0] : E3)
      + t • !₂[-1, 1, 0]) - (0 + s • !₂[1, 1, 1])‖} (1 / √6) ∧
    (0 : E3) + (1 / 3 : ℝ) • !₂[1, 1, 1] = !₂[1 / 3, 1 / 3, 1 / 3] ∧
    (!₂[1, 0, 0] : E3) + (1 / 2 : ℝ) • !₂[-1, 1, 0] = !₂[1 / 2, 1 / 2, 0] ∧
    (!₂[1 / 2, 1 / 2, 0] - !₂[1 / 3, 1 / 3, 1 / 3] : E3)
      = (-1 / 6 : ℝ) • !₂[-1, -1, 2] ∧
    dist (!₂[1 / 3, 1 / 3, 1 / 3] : E3) !₂[1 / 2, 1 / 2, 0] = 1 / √6 ∧
    0.408 < 1 / √6 ∧ 1 / √6 < 0.4083 := by
  have h6 : 1 / √6 = √(1 / 6) := by
    rw [sqrt_div (by norm_num), sqrt_one]
  have hc : cross !₂[1, 1, 1] !₂[-1, 1, 0] = !₂[-1, -1, 2] := by
    ext i
    fin_cases i <;> simp [cross]
    norm_num
  have h2 : cross !₂[1, 1, 1] !₂[-1, 1, 0] ≠ 0 := fun h => by
    simpa [cross] using congrArg (fun x : E3 => x 0) h
  have h4 := root_between (x := 1 / 6) (lo := 0.408) (hi := 0.4083)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm : mixed !₂[1, 1, 1] !₂[-1, 1, 0] (!₂[1, 0, 0] - 0) = -1 := by
    rw [mixed, hc, inner3]
    simp
  refine ⟨hc, hm, ?_, ?_, ?_, ?_, ?_, by rw [h6]; exact h4.1,
    by rw [h6]; exact h4.2⟩
  · convert (skew_lines 0 !₂[1, 0, 0] h2).1 using 1
    rw [hm, hc, norm3]
    norm_num
  · ext i
    fin_cases i <;> simp
  · ext i
    fin_cases i <;> simp
    norm_num
  · ext i
    fin_cases i <;> simp <;> norm_num
  · rw [h6, dist_eq_norm, norm3]
    norm_num

/-! ## The unit sphere: great circles are the shortest curves -/

private theorem combination_norm {p e : V} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (h : ⟪p, e⟫ = 0) (a b a' b' : ℝ) :
    ⟪a • p + b • e, a' • p + b' • e⟫ = a * a' + b * b' := by
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm p e, h, hp, he]
  ring

/-- The great circle through `p` in the direction `e`: it stays on the
sphere, it is run through with the speed one, and the point reached at the
time `t ≤ π` makes the angle `t` with `p`. -/
theorem great_circle {p e : V} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (h : ⟪p, e⟫ = 0) (t : ℝ) :
    ‖cos t • p + sin t • e‖ = 1 ∧
    HasDerivAt (fun s => cos s • p + sin s • e)
      (-sin t • p + cos t • e) t ∧ ‖-sin t • p + cos t • e‖ = 1 ∧
    (0 ≤ t → t ≤ π → angle p (cos t • p + sin t • e) = t) := by
  have hn : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖a • p + b • e‖ = 1 := by
    intro a b hab
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [← real_inner_self_eq_norm_sq, combination_norm hp he h]
    linarith
  have h2 : ‖cos t • p + sin t • e‖ = 1 := hn _ _ (cos_sq_add_sin_sq t)
  refine ⟨h2, ?_, hn _ _ (by rw [neg_sq]; exact sin_sq_add_cos_sq t), ?_⟩
  · exact ((hasDerivAt_cos t).smul_const p).add
      ((hasDerivAt_sin t).smul_const e)
  · intro h0 h1
    have h3 := combination_norm hp he h 1 0 (cos t) (sin t)
    rw [one_smul, zero_smul, add_zero, one_mul, zero_mul, add_zero] at h3
    rw [angle, h2, hp, h3, mul_one, div_one, arccos_cos h0 h1]

/-- This curve runs through all points in which the plane through the centre
with the normal `p × e` cuts the sphere. -/
theorem great_circle_plane {p e : E3} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (h : ⟪p, e⟫ = 0) :
    {x : E3 | ‖x‖ = 1 ∧ ⟪cross p e, x⟫ = 0}
      = Set.range fun t : ℝ => cos t • p + sin t • e := by
  have hc : cross p e ≠ 0 := by
    have h1 := lagrange_identity p e
    rw [h, hp, he] at h1
    intro h0
    rw [h0, norm_zero] at h1
    norm_num at h1
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, t, hst⟩ := (plane_through hc 0 x).2 (by rwa [sub_zero])
    rw [zero_add] at hst
    have h3 : s ^ 2 + t ^ 2 = 1 := by
      have h4 := combination_norm hp he h s t s t
      rw [← hst, real_inner_self_eq_norm_sq, h1] at h4
      linarith
    have h5 : ‖(!₂[s, t] : E2)‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [norm_sq2]
      simpa using h3
    obtain ⟨φ, ⟨-, hφ⟩, -⟩ := polar_coordinates
      (norm_pos_iff.1 (by rw [h5]; exact one_pos))
    have e0 := congrArg (fun x : E2 => x 0) hφ
    have e1 := congrArg (fun x : E2 => x 1) hφ
    simp only [h5, Matrix.cons_val, one_mul] at e0 e1
    exact ⟨φ, by rw [hst, e0, e1]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(great_circle hp he h t).1, ?_⟩
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
      (cross_direction p e).1, (cross_direction p e).2.1]
    ring

/-- The part of `q` orthogonal to `p` has the length `sin d`, where `d` is
the angle of `p` and `q`. -/
theorem tangent_part {p q : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ⟪p, q - ⟪p, q⟫ • p⟫ = 0 ∧ ‖q - ⟪p, q⟫ • p‖ = sin (angle p q) := by
  have hp0 : p ≠ 0 := norm_pos_iff.1 (by rw [hp]; exact one_pos)
  have h := projection q hp0
  rw [hp, one_pow, div_one] at h
  refine ⟨h.1, (sq_eq_sq₀ (norm_nonneg _) (sin_angle_nonneg _ _)).1 ?_⟩
  rw [h.2, hq, sin_sq, ← inner_eq_cos_angle_of_norm_eq_one hp hq]
  ring

/-- Two points `p` and `q` of the sphere always lie on a great circle, and
`q` is reached from `p` after the time `d` with `0 ≤ d ≤ π` and
`cos d = ⟨p, q⟩`, the angle of `p` and `q`. -/
theorem great_circle_through {p q : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    angle p q ∈ Set.Icc 0 π ∧ cos (angle p q) = ⟪p, q⟫ ∧
    ∃ e : E3, ‖e‖ = 1 ∧ ⟪p, e⟫ = 0 ∧
      q = cos (angle p q) • p + sin (angle p q) • e := by
  obtain ⟨w, hw⟩ : ∃ w, w = q - ⟪p, q⟫ • p := ⟨_, rfl⟩
  have h := tangent_part hp hq
  rw [← hw] at h
  have hc := inner_eq_cos_angle_of_norm_eq_one hp hq
  have hq' : q = cos (angle p q) • p + w := by rw [hw, hc]; abel
  refine ⟨⟨angle_nonneg _ _, angle_le_pi _ _⟩, hc.symm, ?_⟩
  rcases eq_or_ne (sin (angle p q)) 0 with h0 | h0
  · have hp0 : p ≠ 0 := norm_pos_iff.1 (by rw [hp]; exact one_pos)
    obtain ⟨a, ha⟩ := not_parallel hp0
    refine ⟨‖cross p a‖⁻¹ • cross p a, norm_smul_inv_norm ha, ?_, ?_⟩
    · rw [real_inner_smul_right, real_inner_comm, (cross_direction p a).1,
        mul_zero]
    · rw [h0, norm_eq_zero] at h
      rw [h0, zero_smul]
      rwa [h.2] at hq'
  · refine ⟨(sin (angle p q))⁻¹ • w, ?_, ?_, ?_⟩
    · rw [← h.2]
      exact norm_smul_inv_norm (norm_ne_zero_iff.1 (h.2 ▸ h0))
    · rw [real_inner_smul_right, h.1, mul_zero]
    · rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
      exact hq'

/-- The straight chord between two points of the sphere. -/
theorem chord {p q : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ‖p - q‖ = 2 * sin (angle p q / 2) := by
  have hs : 0 ≤ sin (angle p q / 2) := by
    refine sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;>
      linarith [angle_nonneg p q, angle_le_pi p q, pi_pos]
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h := cos_sq (angle p q / 2)
  rw [show 2 * (angle p q / 2) = angle p q by ring] at h
  rw [(law_of_cosines p q).2.1, hp, hq, mul_pow, sin_sq, h]
  ring

/-- No broken path of arcs of great circles is shorter than the arc between
its ends: the triangle inequality on the sphere. -/
theorem broken_path (p : ℕ → V) (hp : ∀ k, ‖p k‖ = 1) (n : ℕ) :
    angle (p 0) (p n) ≤ ∑ k ∈ Finset.range n, angle (p k) (p (k + 1)) := by
  induction n with
  | zero =>
    have h : p 0 ≠ 0 := norm_pos_iff.1 (by rw [hp]; exact one_pos)
    rw [angle_self h, Finset.sum_range_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [angle_le_angle_add_angle (p 0) (p n) (p (n + 1))]

/-- A short arc is hardly longer than its chord. -/
private theorem arc_chord {p q : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    angle p q * (1 - ‖p - q‖ ^ 2 / 4) ≤ ‖p - q‖ := by
  obtain ⟨x, hx⟩ : ∃ x, x = angle p q / 2 := ⟨_, rfl⟩
  have h0 : 0 ≤ x := by linarith [angle_nonneg p q]
  have h1 : x ≤ π / 2 := by linarith [angle_le_pi p q]
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith, h1⟩
  have h2 : x * cos x ≤ sin x := by
    rcases h1.lt_or_eq with h | h
    · have hc' : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      have := le_tan h0 h
      rwa [tan_eq_sin_div_cos, le_div_iff₀ hc'] at this
    · rw [h]
      simp
  rw [chord hp hq, ← hx, show angle p q = 2 * x by rw [hx]; ring,
    show 1 - (2 * sin x) ^ 2 / 4 = cos x ^ 2 by rw [cos_sq']; ring]
  have h3 : cos x ^ 2 ≤ cos x := by nlinarith [cos_le_one x]
  nlinarith [mul_le_mul_of_nonneg_left h3 h0]

/-- **No curve on the sphere is shorter than the arc of the great circle.**
The length of a continuous curve `c` is the supremum of the lengths of the
broken lines with corners on `c`. -/
theorem no_shorter_curve {c : ℝ → V} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn c (Set.Icc a b)) (h1 : ∀ t ∈ Set.Icc a b, ‖c t‖ = 1) :
    ENNReal.ofReal (angle (c a) (c b)) ≤ arcLength c a b := by
  rcases eq_or_ne (arcLength c a b) ⊤ with htop | htop
  · rw [htop]
    exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal htop]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ0, hδ1, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ ε :=
    ⟨min 1 ε, by positivity, min_le_left _ _, min_le_right _ _⟩
  -- a subdivision so fine that every chord is shorter than `δ`
  obtain ⟨η, hη, hcη⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) δ hδ0
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℝ, ∀ k, u k = min (a + k * (η / 2)) b :=
    ⟨_, fun _ => rfl⟩
  have hmem : ∀ k, u k ∈ Set.Icc a b := fun k => by
    rw [hu]
    exact ⟨le_min (by nlinarith [k.cast_nonneg (α := ℝ)]) hab,
      min_le_right _ _⟩
  have hmono : Monotone u := fun j k hjk => by
    rw [hu, hu]
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact min_le_min_right b (by nlinarith)
  have hstep : ∀ k, dist (u k) (u (k + 1)) < η := fun k => by
    have h2 : u (k + 1) ≤ u k + η / 2 := by
      rw [hu, hu]
      push_cast
      rcases le_total (a + k * (η / 2)) b with h | h
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans (by linarith)
    rw [dist_comm, Real.dist_eq, abs_of_nonneg
      (sub_nonneg.2 (hmono k.le_succ))]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / (η / 2))
  have hu0 : u 0 = a := by simp [hu, hab]
  have hun : u n = b := by
    rw [div_le_iff₀ (by positivity)] at hn
    rw [hu, min_eq_right (by linarith)]
  -- the broken line is not longer than the curve
  have hsum : ∑ k ∈ Finset.range n, ‖c (u k) - c (u (k + 1))‖
      ≤ (arcLength c a b).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal htop,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun k _ => ?_)
      (eVariationOn.sum_le (f := c) (n := n) hmono hmem)
    rw [edist_comm, edist_dist, dist_eq_norm]
  have h3 := broken_path (fun k => c (u k)) (fun k => h1 _ (hmem k)) n
  simp only [hu0, hun] at h3
  -- and each arc is hardly longer than its chord
  have h4 : ∀ k, angle (c (u k)) (c (u (k + 1))) * (1 - δ ^ 2 / 4)
      ≤ ‖c (u k) - c (u (k + 1))‖ := fun k => by
    have hd := hcη _ (hmem k) _ (hmem (k + 1)) (hstep k)
    rw [dist_eq_norm] at hd
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (angle_nonneg _ _))
      (arc_chord (h1 _ (hmem k)) (h1 _ (hmem (k + 1))))
    nlinarith [norm_nonneg (c (u k) - c (u (k + 1)))]
  have h5 : angle (c a) (c b) * (1 - δ ^ 2 / 4)
      ≤ (arcLength c a b).toReal := by
    refine le_trans (mul_le_mul_of_nonneg_right h3 (by nlinarith)) ?_
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun k _ => h4 k).trans hsum
  have h6 : angle (c a) (c b) ≤ 4 := (angle_le_pi _ _).trans pi_le_four
  nlinarith [angle_nonneg (c a) (c b), mul_nonneg hδ0.le hδ0.le,
    mul_le_mul_of_nonneg_right h6 (sq_nonneg δ)]

/-- The arc of a great circle that is run through from the time `0` to the
time `d ≤ π` has the length `d`. -/
theorem arc_length {p e : V} (hp : ‖p‖ = 1) (he : ‖e‖ = 1) (h : ⟪p, e⟫ = 0)
    {d : ℝ} (h0 : 0 ≤ d) (hd : d ≤ π) :
    arcLength (fun t => cos t • p + sin t • e) 0 d = ENNReal.ofReal d := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → V, g = fun t => cos t • p + sin t • e :=
    ⟨_, rfl⟩
  have hgt : ∀ t, g t = cos t • p + sin t • e := fun t => by rw [hg]
  have hgc : Continuous g := by
    rw [hg]
    fun_prop
  have h1 : ∀ t, ‖g t‖ = 1 := fun t => by
    rw [hgt]
    exact (great_circle hp he h t).1
  rw [← hg]
  refine le_antisymm ?_ ?_
  · -- the curve `g` does not stretch distances
    have hL : LipschitzOnWith 1 g Set.univ := by
      refine LipschitzOnWith.of_dist_le_mul fun s _ t _ => ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
      refine abs_le_of_sq_le_sq' ?_ (abs_nonneg _) |>.2
      have h2 : ⟪g s, g t⟫ = cos (s - t) := by
        rw [hgt, hgt, combination_norm hp he h, cos_sub]
      rw [(law_of_cosines _ _).1, h1, h1, h2, sq_abs]
      linarith [one_sub_sq_div_two_le_cos (x := s - t)]
    have h3 := hL.comp_eVariationOn_le (g := id) (s := Set.Icc 0 d)
      (Set.mapsTo_univ _ _)
    have h4 := (monotoneOn_id (s := Set.univ)).eVariationOn_eq
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ d)
    rw [Set.univ_inter, id, id, sub_zero] at h4
    rw [Function.comp_id, ENNReal.coe_one, one_mul] at h3
    exact h3.trans h4.le
  · have h5 := no_shorter_curve h0 hgc.continuousOn fun t _ => h1 t
    rw [show g 0 = p by simp [hgt], hgt,
      (great_circle hp he h d).2.2.2 h0 hd] at h5
    exact h5

/-- **The distance on the sphere.** Among all continuous curves on the unit
sphere from `p` to `q` a shortest one exists, and its length is the angle of
`p` and `q`. By `arc_length` the arc of the great circle has this length. -/
theorem sphere_distance {p q : E3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    IsLeast {l | ∃ (c : ℝ → E3) (a b : ℝ), a ≤ b ∧
      ContinuousOn c (Set.Icc a b) ∧ (∀ t ∈ Set.Icc a b, ‖c t‖ = 1) ∧
      c a = p ∧ c b = q ∧ l = arcLength c a b}
      (ENNReal.ofReal (angle p q)) := by
  constructor
  · obtain ⟨hd, -, e, he, hpe, hq'⟩ := great_circle_through hp hq
    exact ⟨fun t => cos t • p + sin t • e, 0, angle p q, hd.1,
      Continuous.continuousOn (by fun_prop),
      fun t _ => (great_circle hp he hpe t).1, by simp, hq'.symm,
      (arc_length hp he hpe hd.1 hd.2).symm⟩
  · rintro l ⟨c, a, b, hab, hc, h1, rfl, rfl, rfl⟩
    exact no_shorter_curve hab hc h1

/-- The scalar product of two places on the sphere, given by their latitudes
and longitudes. -/
theorem places (φ₁ l₁ φ₂ l₂ : ℝ) :
    ‖place φ₁ l₁‖ = 1 ∧ cos (angle (place φ₁ l₁) (place φ₂ l₂))
      = sin φ₁ * sin φ₂ + cos φ₁ * cos φ₂ * cos (l₂ - l₁) := by
  have hn : ∀ φ l : ℝ, ‖place φ l‖ = 1 := by
    intro φ l
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_sq3]
    simp only [place, Matrix.cons_val]
    linear_combination cos φ ^ 2 * sin_sq_add_cos_sq l
      + sin_sq_add_cos_sq φ
  refine ⟨hn _ _, ?_⟩
  rw [← inner_eq_cos_angle_of_norm_eq_one (hn _ _) (hn _ _), inner3, cos_sub]
  simp only [place, Matrix.cons_val]
  ring

/-! ## Spherical triangles -/

/-- **The spherical law of cosines.** `p`, `q`, `r` are points of the unit
sphere; the angle at the corner `p` is the angle between the parts of `q` and
of `r` that are orthogonal to `p`. -/
theorem spherical_law_of_cosines {p q r : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hr : ‖r‖ = 1) :
    cos (angle q r) = cos (angle p q) * cos (angle p r)
      + sin (angle p q) * sin (angle p r)
        * cos (angle (q - ⟪p, q⟫ • p) (r - ⟪p, r⟫ • p)) := by
  have h : ⟪q - ⟪p, q⟫ • p, r - ⟪p, r⟫ • p⟫ = ⟪q, r⟫ - ⟪p, q⟫ * ⟪p, r⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hp,
      real_inner_comm p q]
    ring
  have h1 := cos_angle_mul_norm_mul_norm (q - ⟪p, q⟫ • p) (r - ⟪p, r⟫ • p)
  rw [(tangent_part hp hq).2, (tangent_part hp hr).2, h] at h1
  rw [← inner_eq_cos_angle_of_norm_eq_one hq hr,
    ← inner_eq_cos_angle_of_norm_eq_one hp hq,
    ← inner_eq_cos_angle_of_norm_eq_one hp hr]
  linear_combination -h1

/-- The angle at the corner `p` is also the angle between the normals
`p × q` and `p × r` of the planes of the two sides. -/
theorem corner_between_planes {p : E3} (hp : ‖p‖ = 1) (q r : E3) :
    angle (cross p q) (cross p r)
      = angle (q - ⟪p, q⟫ • p) (r - ⟪p, r⟫ • p) := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have key : ∀ x y : E3,
      ⟪cross p x, cross p y⟫ = ⟪x - ⟪p, x⟫ • p, y - ⟪p, y⟫ • p⟫ := by
    intro x y
    have h : ⟪x - ⟪p, x⟫ • p, y - ⟪p, y⟫ • p⟫
        = ⟪p, p⟫ * ⟪x, y⟫ - ⟪p, x⟫ * ⟪p, y⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, hpp, real_inner_comm p x]
      ring
    rw [h]
    simp only [inner3, cross0, cross1, cross2]
    ring
  have hn : ∀ x : E3, ‖cross p x‖ = ‖x - ⟪p, x⟫ • p‖ := by
    intro x
    rw [norm_eq_sqrt_real_inner, key, ← norm_eq_sqrt_real_inner]
  rw [angle, angle, key, hn, hn]

/-- The theorem of Pythagoras on the sphere: with a right angle at `p` the
cosines multiply. -/
theorem spherical_pythagoras {p q r : V} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hr : ‖r‖ = 1)
    (h : angle (q - ⟪p, q⟫ • p) (r - ⟪p, r⟫ • p) = π / 2) :
    cos (angle q r) = cos (angle p q) * cos (angle p r) := by
  rw [spherical_law_of_cosines hp hq hr, h, cos_pi_div_two, mul_zero,
    add_zero]

open Filter Topology in
/-- Small triangles are plane: shrink the sides `b` and `c` by the factor `ε`
and keep the angle `α` between them; the third side, divided by `ε`, tends to
the one of the plane law of cosines. -/
theorem small_triangle (b c α : ℝ) :
    Tendsto (fun ε => (arccos (cos (ε * b) * cos (ε * c)
      + sin (ε * b) * sin (ε * c) * cos α) / ε) ^ 2) (𝓝[≠] 0)
      (𝓝 (b ^ 2 + c ^ 2 - 2 * b * c * cos α)) := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, ∀ ε, X ε = cos (ε * b) * cos (ε * c)
      + sin (ε * b) * sin (ε * c) * cos α := ⟨_, fun _ => rfl⟩
  simp only [← hX]
  have hα1 := neg_one_le_cos α
  have hα2 := cos_le_one α
  -- `X` lies between `-1` and `1`
  have hX1 : ∀ ε, -1 ≤ X ε ∧ X ε ≤ 1 := fun ε => by
    have h1 := cos_le_one (ε * b - ε * c)
    have h2 := neg_one_le_cos (ε * b - ε * c)
    have h3 := cos_le_one (ε * b + ε * c)
    have h4 := neg_one_le_cos (ε * b + ε * c)
    rw [cos_sub] at h1 h2
    rw [cos_add] at h3 h4
    rw [hX]
    constructor <;> nlinarith
  have hsin : ∀ k : ℝ, Tendsto (fun ε => sin (ε * k) / ε) (𝓝[≠] 0)
      (𝓝 k) := fun k => by
    have h : HasDerivAt (fun ε => sin (ε * k)) k 0 := by
      have h := (hasDerivAt_mul_const k (x := (0 : ℝ))).sin
      simpa using h
    have h' := h.tendsto_slope
    refine h'.congr' ?_
    filter_upwards with ε
    simp [slope_def_field]
  -- the limit of `2 (1 - X) / ε²`
  have hlim : Tendsto (fun ε => 2 * (1 - X ε) / ε ^ 2) (𝓝[≠] 0)
      (𝓝 (b ^ 2 + c ^ 2 - 2 * b * c * cos α)) := by
    obtain ⟨m, hm⟩ : ∃ m, m = (b - c) / 2 := ⟨_, rfl⟩
    have h := (((hsin m).pow 2).const_mul 4).add
      ((((hsin b).mul (hsin c)).const_mul 2).mul_const (1 - cos α))
    have e : 4 * m ^ 2 + 2 * (b * c) * (1 - cos α)
        = b ^ 2 + c ^ 2 - 2 * b * c * cos α := by rw [hm]; ring
    rw [e] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := hε
    have h1 := cos_sq' (ε * m)
    rw [cos_sq, show 2 * (ε * m) = ε * b - ε * c by rw [hm]; ring,
      cos_sub] at h1
    rw [hX]
    field_simp
    linear_combination 4 * h1
  have hX0 : Tendsto X (𝓝[≠] 0) (𝓝 1) := by
    have h : Continuous X := by
      rw [funext hX]
      fun_prop
    have h' := h.tendsto 0
    rw [show X 0 = 1 by simp [hX]] at h'
    exact h'.mono_left nhdsWithin_le_nhds
  -- `2 (1 - cos y) ≤ y² ≤ 2 (1 - cos y) · 2 / (1 + cos y)`
  have hup : Tendsto (fun ε => 2 * (1 - X ε) / ε ^ 2 * (2 / (1 + X ε)))
      (𝓝[≠] 0) (𝓝 (b ^ 2 + c ^ 2 - 2 * b * c * cos α)) := by
    have h := hlim.mul ((tendsto_const_nhds (x := (2 : ℝ))).div
      (hX0.const_add 1) (by norm_num))
    rwa [show (2 : ℝ) / (1 + 1) = 1 by norm_num, mul_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim hup ?_ ?_
  · filter_upwards with ε
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    have h := one_sub_sq_div_two_le_cos (x := arccos (X ε))
    rw [cos_arccos (hX1 ε).1 (hX1 ε).2] at h
    linarith
  · have h0 : ∀ᶠ ε in 𝓝[≠] 0, 0 < X ε :=
      hX0.eventually (lt_mem_nhds one_pos)
    filter_upwards [h0] with ε hε
    rw [div_pow, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
    obtain ⟨y, hy⟩ : ∃ y, y = arccos (X ε) / 2 := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by linarith [arccos_nonneg (X ε)]
    have hy1 : y < π / 2 := by
      have := arccos_lt_pi_div_two.2 hε
      linarith [pi_pos]
    have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hy1⟩
    have h1 : y * cos y ≤ sin y := by
      have := le_tan hy0 hy1
      rwa [tan_eq_sin_div_cos, le_div_iff₀ hc] at this
    have h2 : X ε = 2 * cos y ^ 2 - 1 := by
      rw [← cos_two_mul, hy, mul_div_cancel₀ _ two_ne_zero,
        cos_arccos (hX1 ε).1 (hX1 ε).2]
    have h3 : (y * cos y) ^ 2 ≤ sin y ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [show arccos (X ε) = 2 * y by rw [hy]; ring, ← mul_div_assoc,
      le_div_iff₀ (by linarith), h2]
    rw [sin_sq] at h3
    nlinarith

/-! ## Belgrade and New York -/

/-- Belgrade: latitude `44.8°` north, longitude `20.5°` east. -/
noncomputable def belgrade : E3 := place (deg 44.8) (deg 20.5)

/-- New York: latitude `40.7°` north, longitude `74.0°` west. -/
noncomputable def newYork : E3 := place (deg 40.7) (deg (-74))

/-- The north pole. -/
noncomputable def northPole : E3 := !₂[0, 0, 1]

private theorem city_norms :
    ‖belgrade‖ = 1 ∧ ‖newYork‖ = 1 ∧ ‖northPole‖ = 1 := by
  refine ⟨(places _ _ 0 0).1, (places _ _ 0 0).1, ?_⟩
  rw [northPole, norm3]
  simp

/-- Sines and cosines of the two latitudes. -/
private theorem city_heights :
    0.70957 < cos (deg 44.8) ∧ cos (deg 44.8) < 0.709572 ∧
    0.704634 < sin (deg 44.8) ∧ sin (deg 44.8) < 0.704635 ∧
    0.758134 < cos (deg 40.7) ∧ cos (deg 40.7) < 0.758135 ∧
    0.652098 < sin (deg 40.7) ∧ sin (deg 40.7) < 0.652099 := by
  have h1 : 0.70957 < cos (deg 44.8) ∧ cos (deg 44.8) < 0.709572 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h2 : 0.704634 < cos (deg 45.2) ∧ cos (deg 45.2) < 0.704635 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h3 : 0.758134 < cos (deg 40.7) ∧ cos (deg 40.7) < 0.758135 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h4 : 0.652098 < cos (deg 49.3) ∧ cos (deg 49.3) < 0.652099 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  rw [sin_deg, sin_deg, show (90 : ℝ) - 44.8 = 45.2 by norm_num,
    show (90 : ℝ) - 40.7 = 49.3 by norm_num]
  exact ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2⟩

private theorem city_cos : 0.41728 < cos (angle belgrade newYork) ∧
    cos (angle belgrade newYork) < 0.41729 := by
  obtain ⟨a1, a2, b1, b2, c1, c2, d1, d2⟩ := city_heights
  have hk : -0.078461 < cos (deg 94.5) ∧ cos (deg 94.5) < -0.078458 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have e : cos (deg (-74) - deg 20.5) = cos (deg 94.5) := by
    rw [← cos_neg]
    congr 1
    unfold deg
    ring
  rw [belgrade, newYork, (places _ _ _ _).2, e]
  have h1 : 0.704634 * 0.652098 < sin (deg 44.8) * sin (deg 40.7) :=
    mul_lt_mul'' b1 d1 (by norm_num) (by norm_num)
  have h2 : sin (deg 44.8) * sin (deg 40.7) < 0.704635 * 0.652099 :=
    mul_lt_mul'' b2 d2 (by linarith) (by linarith)
  have h3 : 0.70957 * 0.758134 < cos (deg 44.8) * cos (deg 40.7) :=
    mul_lt_mul'' a1 c1 (by norm_num) (by norm_num)
  have h4 : cos (deg 44.8) * cos (deg 40.7) < 0.709572 * 0.758135 :=
    mul_lt_mul'' a2 c2 (by linarith) (by linarith)
  constructor <;> nlinarith

private theorem city_angle :
    deg 65.335 < angle belgrade newYork ∧
    angle belgrade newYork < deg 65.3371 := by
  have h := city_cos
  have h1 : 0.4173 < cos (deg 65.335) ∧ cos (deg 65.335) < 0.41732 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h2 : 0.41727 < cos (deg 65.3371) ∧ cos (deg 65.3371) < 0.41728 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  exact enclose ⟨angle_nonneg _ _, angle_le_pi _ _⟩ (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith)

/-- The way from Belgrade to New York on a sphere of the radius `6371` km:
the angle is `65.34°` or `1.1403` radians with the cosine `0.4173`, the arc
is `7265` km long, and the straight chord `6878` km. -/
theorem belgrade_new_york :
    let d := angle belgrade newYork
    0.41725 < cos d ∧ cos d < 0.41735 ∧ deg 65.335 < d ∧ d < deg 65.345 ∧
    1.14025 < d ∧ d < 1.14035 ∧ 7264.5 < 6371 * d ∧ 6371 * d < 7265.5 ∧
    6877.5 < 6371 * ‖belgrade - newYork‖ ∧
    6371 * ‖belgrade - newYork‖ < 6878.5 := by
  intro d
  have h : deg 65.335 < d ∧ d < deg 65.3371 := city_angle
  have h1 := deg_between (m := 65.335) (by norm_num)
  have h2 := deg_between (m := 65.3371) (by norm_num)
  have h3 := deg_between (m := 65.345) (by norm_num)
  have hc : 0.41728 < cos d ∧ cos d < 0.41729 := city_cos
  have hs : ‖belgrade - newYork‖ ^ 2 = 2 - 2 * cos d := by
    rw [(law_of_cosines _ _).2.1, city_norms.1, city_norms.2.1]
    ring
  have h0 := norm_nonneg (belgrade - newYork)
  refine ⟨by linarith, by linarith, h.1, by linarith, by linarith,
    by linarith, by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

/-- The triangle of two places with the north pole: the side to the pole is
`90°` minus the latitude, and the angle at the pole is the difference of the
longitudes. -/
theorem pole_triangle {φ₁ φ₂ : ℝ} (h₁ : φ₁ ∈ Set.Ioo (-(π / 2)) (π / 2))
    (h₂ : φ₂ ∈ Set.Ioo (-(π / 2)) (π / 2)) (l₁ l₂ : ℝ) :
    angle northPole (place φ₁ l₁) = π / 2 - φ₁ ∧
    cos (angle (place φ₁ l₁ - ⟪northPole, place φ₁ l₁⟫ • northPole)
      (place φ₂ l₂ - ⟪northPole, place φ₂ l₂⟫ • northPole))
      = cos (l₂ - l₁) := by
  have hi : ∀ φ l : ℝ, ⟪northPole, place φ l⟫ = sin φ := fun φ l => by
    rw [inner3]
    simp [northPole, place]
  have hs : ∀ {φ : ℝ}, φ ∈ Set.Ioo (-(π / 2)) (π / 2) → ∀ l : ℝ,
      angle northPole (place φ l) = π / 2 - φ := fun {φ} h l => by
    rw [angle, hi, city_norms.2.2, (places φ l 0 0).1, mul_one, div_one,
      ← cos_pi_div_two_sub, arccos_cos] <;> linarith [h.1, h.2, pi_pos]
  refine ⟨hs h₁ l₁, ?_⟩
  have h := spherical_law_of_cosines city_norms.2.2 (places φ₁ l₁ 0 0).1
    (places φ₂ l₂ 0 0).1
  rw [(places _ _ _ _).2, hs h₁, hs h₂, cos_pi_div_two_sub,
    cos_pi_div_two_sub, sin_pi_div_two_sub, sin_pi_div_two_sub] at h
  have hc : cos φ₁ * cos φ₂ ≠ 0 :=
    (mul_pos (cos_pos_of_mem_Ioo h₁) (cos_pos_of_mem_Ioo h₂)).ne'
  exact (mul_left_cancel₀ hc (add_left_cancel h)).symm

private theorem latitudes : deg 44.8 ∈ Set.Ioo (-(π / 2)) (π / 2) ∧
    deg 40.7 ∈ Set.Ioo (-(π / 2)) (π / 2) := by
  have := pi_pos
  unfold deg
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

private theorem city_sin : 0.90877 < sin (angle belgrade newYork) ∧
    sin (angle belgrade newYork) < 0.90878 := by
  have hc := city_cos
  have h0 := sin_angle_nonneg belgrade newYork
  have h := sin_sq_add_cos_sq (angle belgrade newYork)
  constructor <;> nlinarith

/-- The law of cosines solved for the angle, with bounds for all its data. -/
private theorem corner_bounds {A B D X Y c a a' b b' e e' x x' y y' lo hi : ℝ}
    (h : A = B * X + D * Y * c) (hA : a < A ∧ A < a') (hB : b < B ∧ B < b')
    (hD : e < D ∧ D < e') (hX : x < X ∧ X < x') (hY : y < Y ∧ Y < y')
    (b0 : 0 ≤ b) (e0 : 0 ≤ e) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (l0 : 0 < lo)
    (u0 : 0 < hi) (h1 : a' - b * x ≤ e * y * hi)
    (h2 : e' * y' * lo ≤ a - b' * x') : lo < c ∧ c < hi := by
  have p1 : b * x < B * X := mul_lt_mul'' hB.1 hX.1 b0 x0
  have p2 : B * X < b' * x' :=
    mul_lt_mul'' hB.2 hX.2 (b0.trans hB.1.le) (x0.trans hX.1.le)
  have p3 : e * y < D * Y := mul_lt_mul'' hD.1 hY.1 e0 y0
  have p4 : D * Y < e' * y' :=
    mul_lt_mul'' hD.2 hY.2 (e0.trans hD.1.le) (y0.trans hY.1.le)
  have p0 : 0 < D * Y := (mul_nonneg e0 y0).trans_lt p3
  constructor
  · by_contra! hc
    have q1 := mul_le_mul_of_nonneg_left hc p0.le
    have q2 := mul_lt_mul_of_pos_right p4 l0
    linarith [hA.1]
  · by_contra! hc
    have q1 := mul_le_mul_of_nonneg_left hc p0.le
    have q2 := mul_lt_mul_of_pos_right p3 u0
    linarith [hA.2]

private theorem pole_sides :
    angle belgrade northPole = π / 2 - deg 44.8 ∧
    angle newYork northPole = π / 2 - deg 40.7 := by
  constructor <;> rw [angle_comm]
  · exact (pole_triangle latitudes.1 latitudes.2 _ (deg (-74))).1
  · exact (pole_triangle latitudes.2 latitudes.1 _ (deg 20.5)).1

private theorem corner_belgrade :
    let α := angle (northPole - ⟪belgrade, northPole⟫ • belgrade)
      (newYork - ⟪belgrade, newYork⟫ • belgrade)
    (0.55525 < cos α ∧ cos α < 0.55535) ∧ deg 56.265 < α ∧
      α < deg 56.275 := by
  intro α
  have h := spherical_law_of_cosines city_norms.1 city_norms.2.2
    city_norms.2.1
  rw [angle_comm northPole newYork, pole_sides.1, pole_sides.2,
    cos_pi_div_two_sub, cos_pi_div_two_sub, sin_pi_div_two_sub] at h
  obtain ⟨a1, a2, b1, b2, -, -, d1, d2⟩ := city_heights
  have k := corner_bounds (lo := 0.55526) (hi := 0.5553) h ⟨d1, d2⟩ ⟨b1, b2⟩
    ⟨a1, a2⟩ city_cos city_sin (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : 0.55535 < cos (deg 56.265) ∧ cos (deg 56.265) < 0.55536 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h2 : 0.5552 < cos (deg 56.275) ∧ cos (deg 56.275) < 0.55521 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  exact ⟨⟨by linarith [k.1], by linarith [k.2]⟩,
    enclose ⟨angle_nonneg _ _, angle_le_pi _ _⟩ (by norm_num) (by norm_num)
      (by norm_num) (by linarith [k.2, h1.1]) (by linarith [k.1, h2.2])⟩

private theorem corner_newYork :
    let β := angle (northPole - ⟪newYork, northPole⟫ • newYork)
      (belgrade - ⟪newYork, belgrade⟫ • newYork)
    deg 51.105 < β ∧ β < deg 51.12 := by
  intro β
  have h := spherical_law_of_cosines city_norms.2.1 city_norms.2.2
    city_norms.1
  rw [angle_comm northPole belgrade, pole_sides.1, pole_sides.2,
    cos_pi_div_two_sub, cos_pi_div_two_sub, sin_pi_div_two_sub,
    angle_comm newYork belgrade] at h
  obtain ⟨-, -, b1, b2, c1, c2, d1, d2⟩ := city_heights
  have k := corner_bounds (lo := 0.6277) (hi := 0.62788) h ⟨b1, b2⟩ ⟨d1, d2⟩
    ⟨c1, c2⟩ city_cos city_sin (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 : 0.62788 < cos (deg 51.105) ∧ cos (deg 51.105) < 0.6279 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h2 : 0.62768 < cos (deg 51.12) ∧ cos (deg 51.12) < 0.6277 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  exact enclose ⟨angle_nonneg _ _, angle_le_pi _ _⟩ (by norm_num)
    (by norm_num) (by norm_num) (k.2.trans h1.1) (h2.2.trans k.1)

private theorem corner_pole :
    angle (belgrade - ⟪northPole, belgrade⟫ • northPole)
      (newYork - ⟪northPole, newYork⟫ • northPole) = deg 94.5 := by
  refine injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩
    (deg_mem (by norm_num) (by norm_num)) ?_
  refine (pole_triangle latitudes.1 latitudes.2 _ _).2.trans ?_
  rw [← cos_neg]
  congr 1
  unfold deg
  ring

/-- The angles of the triangle of Belgrade, New York and the north pole. The
way starts in Belgrade at `56.27°` from the direction to the pole, an angle
with the cosine `0.5553`; the angle at New York is `51.11°`, and the one at
the pole `94.5°`. Together they make `201.9°`, more than `180°`. -/
theorem route_direction :
    let p := belgrade
    let q := newYork
    let N := northPole
    let atP := angle (N - ⟪p, N⟫ • p) (q - ⟪p, q⟫ • p)
    let atQ := angle (N - ⟪q, N⟫ • q) (p - ⟪q, p⟫ • q)
    let atN := angle (p - ⟪N, p⟫ • N) (q - ⟪N, q⟫ • N)
    0.55525 < cos atP ∧ cos atP < 0.55535 ∧
    deg 56.265 < atP ∧ atP < deg 56.275 ∧
    deg 51.105 < atQ ∧ atQ < deg 51.12 ∧ atN = deg 94.5 ∧
    deg 201.87 < atP + atQ + atN ∧ atP + atQ + atN < deg 201.9 := by
  intro p q N atP atQ atN
  have h0 : 0.55525 < cos atP ∧ cos atP < 0.55535 := corner_belgrade.1
  have h1 : deg 56.265 < atP ∧ atP < deg 56.275 := corner_belgrade.2
  have h2 : deg 51.105 < atQ ∧ atQ < deg 51.12 := corner_newYork
  have h3 : atN = deg 94.5 := corner_pole
  have h4 := pi_pos
  refine ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3, ?_, ?_⟩ <;>
    (rw [h3]; unfold deg at *; linarith)

/-! ## The answers of the exercises -/

/-- The axes are moved to `(1, 2)` and turned by `90°`: the point `(4, 3)`
gets the coordinates `(1, -3)`, at the same distance `√10` from the new
origin. -/
theorem check_axes : toNew !₂[1, 2] (π / 2) !₂[4, 3] = !₂[1, -3] ∧
    dist (!₂[1, 2] : E2) !₂[4, 3] = √10 ∧ ‖(!₂[1, -3] : E2)‖ = √10 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [toNew] <;> norm_num
  · rw [(distance_formula _ _).2.2, Fin.sum_univ_two]
    norm_num
  · rw [(distance_formula _ 0).1, Fin.sum_univ_two]
    norm_num

/-- The projection of `x = (3, 1, 2)` on `v = (1, 1, 1)` is `(2, 2, 2)`, the
rest is `(1, -1, 0)`, and `14 = 12 + 2`. -/
theorem check_projection :
    let v : E3 := !₂[1, 1, 1]
    let x : E3 := !₂[3, 1, 2]
    (⟪v, x⟫ / ‖v‖ ^ 2) • v = !₂[2, 2, 2] ∧
    x - (⟪v, x⟫ / ‖v‖ ^ 2) • v = !₂[1, -1, 0] ∧
    ‖x‖ ^ 2 = 14 ∧ ‖(!₂[2, 2, 2] : E3)‖ ^ 2 = 12 ∧
    ‖(!₂[1, -1, 0] : E3)‖ ^ 2 = 2 := by
  intro v x
  have h : (⟪v, x⟫ / ‖v‖ ^ 2) • v = !₂[2, 2, 2] := by
    ext i
    fin_cases i <;> simp [v, x, inner3, norm_sq3] <;> norm_num
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · rw [h]
    ext i
    fin_cases i <;> simp [x] <;> norm_num
  all_goals
    rw [norm_sq3]
    norm_num [x]

/-- For `x = (1, i)` the vectors `x` and `i x` are parallel, `⟨x, i x⟩ = 2 i`,
and yet `‖x + i x‖² = 4 = ‖x‖² + ‖i x‖²`: the real part of the product is
zero. -/
theorem check_hermitian :
    let x : EuclideanSpace ℂ (Fin 2) := !₂[1, Complex.I]
    inner ℂ x (Complex.I • x) = 2 * Complex.I ∧ ‖x‖ ^ 2 = 2 ∧
    ‖Complex.I • x‖ ^ 2 = 2 ∧ ‖x + Complex.I • x‖ ^ 2 = 4 := by
  intro x
  have h1 : inner ℂ x (Complex.I • x) = 2 * Complex.I := by
    rw [inner_smul_right, conjugate_needed.2, mul_comm]
  have h2 : ‖x‖ ^ 2 = 2 := by
    rw [(hermitian_formula x x).2.1, Fin.sum_univ_two]
    simp [x]
    norm_num
  have h3 : ‖Complex.I • x‖ ^ 2 = 2 := by
    rw [norm_smul, Complex.norm_I, one_mul, h2]
  refine ⟨h1, h2, h3, ?_⟩
  rw [hermitian_sum, h1, h2, h3]
  simp
  norm_num

open MeasureTheory in
/-- The plane through `(1, 0, 0)`, `(0, 2, 0)`, `(0, 0, 3)` is
`6 x + 3 y + 2 z = 6`; its distance from the origin is `6/7`, the triangle of
the three points has the area `7/2`, and the tetrahedron with the fourth
corner at the origin has the volume `1`, a third of `7/2 · 6/7`. -/
theorem check_plane :
    (∀ x : E3, (∃ s t : ℝ, x = !₂[1, 0, 0] + s • (!₂[0, 2, 0] - !₂[1, 0, 0])
      + t • (!₂[0, 0, 3] - !₂[1, 0, 0])) ↔ 6 * x 0 + 3 * x 1 + 2 * x 2 = 6) ∧
    IsLeast {d : ℝ | ∃ x : E3, ⟪!₂[6, 3, 2], x⟫ = 6 ∧ d = ‖0 - x‖} (6 / 7) ∧
    μHE[2].real (convexHull ℝ
      {(!₂[1, 0, 0] : E3), !₂[0, 2, 0], !₂[0, 0, 3]}) = 7 / 2 ∧
    volume.real (convexHull ℝ
      {(0 : E3), !₂[1, 0, 0], !₂[0, 2, 0], !₂[0, 0, 3]}) = 1 := by
  have hc : cross (!₂[0, 2, 0] - !₂[1, 0, 0]) (!₂[0, 0, 3] - !₂[1, 0, 0])
      = !₂[6, 3, 2] := by
    ext i
    fin_cases i <;> simp [cross]
    norm_num
  have h0 : (!₂[6, 3, 2] : E3) ≠ 0 := fun h => by
    simpa using congrArg (fun x : E3 => x 0) h
  have hn : ‖(!₂[6, 3, 2] : E3)‖ = 7 := by
    rw [norm3, sqrt_eq_iff_eq_sq (by positivity) (by norm_num)]
    norm_num
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · rw [plane_through (by rw [hc]; exact h0), hc, inner3]
    simp
    constructor <;> intro h <;> linarith
  · convert point_plane h0 6 0 using 1
    rw [inner_zero_right, hn]
    norm_num
  · rw [triangle_area, hc, hn]
  · rw [tetrahedron_volume, sub_zero, sub_zero, sub_zero, mixed, inner3]
    simp [cross]
    norm_num

/-- The space diagonal of a cube and its base: the sine of the angle is
`1/√3`, the angle is `35.26°`, half of `70.53°`; the mirror in the base sends
`(1, 1, 1)` to `(1, 1, -1)`. -/
theorem check_diagonal_angle :
    let v : E3 := !₂[1, 1, 1]
    let n : E3 := !₂[0, 0, 1]
    let β := angle v (v - (⟪n, v⟫ / ‖n‖ ^ 2) • n)
    v - (⟪n, v⟫ / ‖n‖ ^ 2) • n = !₂[1, 1, 0] ∧ sin β = 1 / √3 ∧
    2 * β = angle v !₂[1, 1, -1] ∧ deg 35.26 < β ∧ β < deg 35.27 := by
  intro v n β
  have hn : ‖n‖ = 1 := by
    rw [norm3]
    simp [n]
  have hv : ‖v‖ = √3 := by
    rw [norm3]
    norm_num [v]
  have hi : ⟪n, v⟫ = 1 := by
    rw [inner3]
    simp [n, v]
  have hw : v - (⟪n, v⟫ / ‖n‖ ^ 2) • n = !₂[1, 1, 0] := by
    rw [hi, hn]
    ext i
    fin_cases i <;> simp [v, n]
  have hw0 : (!₂[1, 1, 0] : E3) ≠ 0 := fun h => by
    simpa using congrArg (fun x : E3 => x 0) h
  have hs : sin β = 1 / √3 := by
    have h := line_plane (v := v)
      (norm_pos_iff.1 (by rw [hn]; exact one_pos)) (by rw [hw]; exact hw0)
    rw [h, hi, hn, hv, abs_one, one_mul]
  have h0 : 0 ≤ β := angle_nonneg _ _
  have hβ : β ≤ π / 2 := by
    refine arccos_le_pi_div_two.2 (div_nonneg ?_ (by positivity))
    rw [hw, inner3]
    norm_num [v]
  have h2 : 2 * β = angle v !₂[1, 1, -1] := by
    have h := cube_diagonals.1
    rw [show angle v !₂[1, 1, -1] = arccos (1 / 3) from h,
      ← arccos_cos (x := 2 * β) (by linarith) (by linarith), cos_two_mul,
      cos_sq', hs, div_pow, sq_sqrt (by norm_num)]
    norm_num
  have h := arccos_third
  rw [← cube_diagonals.1] at h
  unfold deg at h ⊢
  refine ⟨hw, hs, h2, ?_, ?_⟩ <;> linarith

/-- The greatest value of `a cos t + b sin t` for `0 ≤ t ≤ d`. -/
private theorem top_of_arc {a b d : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hd : 0 < d) (h : b * cos d ≤ a * sin d) :
    IsGreatest {h | ∃ t ∈ Set.Icc 0 d, h = a * cos t + b * sin t}
      √(a ^ 2 + b ^ 2) := by
  have hR : 0 < √(a ^ 2 + b ^ 2) := by positivity
  have hR2 : √(a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := sq_sqrt (by positivity)
  have hR3 : √(1 + (b / a) ^ 2) = √(a ^ 2 + b ^ 2) / a := by
    rw [show 1 + (b / a) ^ 2 = (a ^ 2 + b ^ 2) / a ^ 2 by field_simp,
      sqrt_div (by positivity), sqrt_sq ha.le]
  obtain ⟨t, ht⟩ : ∃ t, t = arctan (b / a) := ⟨_, rfl⟩
  have hc : cos t = a / √(a ^ 2 + b ^ 2) := by
    rw [ht, cos_arctan, hR3, one_div_div]
  have hs : sin t = b / √(a ^ 2 + b ^ 2) := by
    rw [ht, sin_arctan, hR3]
    field_simp
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact arctan_nonneg.2 (by positivity)
  have ht1 : t < π / 2 := by
    rw [ht]
    exact arctan_lt_pi_div_two _
  have htd : t ≤ d := by
    by_contra! h1
    have h2 : 0 < sin (t - d) :=
      sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [sin_sub, hc, hs] at h2
    have h3 : b / √(a ^ 2 + b ^ 2) * cos d - a / √(a ^ 2 + b ^ 2) * sin d
        = (b * cos d - a * sin d) / √(a ^ 2 + b ^ 2) := by ring
    rw [h3, div_pos_iff_of_pos_right hR] at h2
    linarith
  constructor
  · refine ⟨t, ⟨ht0, htd⟩, ?_⟩
    rw [hc, hs]
    field_simp
    exact hR2
  · rintro _ ⟨s, -, rfl⟩
    refine le_sqrt_of_sq_le ?_
    nlinarith [sin_sq_add_cos_sq s, sq_nonneg (a * sin s - b * cos s)]

/-- For orthogonal unit vectors the third coordinates of `p`, `e`, `p × e` are
the coordinates of the third unit vector. -/
private theorem third_coordinates {p e : E3} (hp : ‖p‖ = 1) (he : ‖e‖ = 1)
    (hpe : ⟪p, e⟫ = 0) : 1 - cross p e 2 ^ 2 = p 2 ^ 2 + e 2 ^ 2 := by
  have hA : p 0 ^ 2 + p 1 ^ 2 = 1 - p 2 ^ 2 := by
    have h := norm_sq3 p
    rw [hp] at h
    linarith
  have hB : e 0 ^ 2 + e 1 ^ 2 = 1 - e 2 ^ 2 := by
    have h := norm_sq3 e
    rw [he] at h
    linarith
  have hC : p 0 * e 0 + p 1 * e 1 = -(p 2 * e 2) := by
    rw [inner3] at hpe
    linarith
  have h : (p 0 * e 1 - p 1 * e 0) ^ 2 = (p 0 ^ 2 + p 1 ^ 2)
      * (e 0 ^ 2 + e 1 ^ 2) - (p 0 * e 0 + p 1 * e 1) ^ 2 := by ring
  rw [cross2, h, hA, hB, hC]
  ring

private theorem belgrade_height : belgrade 2 = sin (deg 44.8) := by
  simp [belgrade, place]

private theorem newYork_height : newYork 2 = sin (deg 40.7) := by
  simp [newYork, place]

private theorem city_tangent {e : E3} {d : ℝ}
    (hd : d = angle belgrade newYork)
    (hq : newYork = cos d • belgrade + sin d • e) :
    0.394 < e 2 ∧ e 2 < 0.39402 := by
  obtain ⟨x1, x2⟩ := city_cos
  obtain ⟨y1, y2⟩ := city_sin
  obtain ⟨-, -, b1, b2, -, -, d1, d2⟩ := city_heights
  rw [← hd] at x1 x2 y1 y2
  have h := congrArg (fun x : E3 => x 2) hq
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
  rw [newYork_height, belgrade_height] at h
  rw [h] at d1 d2
  have m1 : 0.41728 * 0.704634 < cos d * sin (deg 44.8) :=
    mul_lt_mul'' x1 b1 (by norm_num) (by norm_num)
  have m2 : cos d * sin (deg 44.8) < 0.41729 * 0.704635 :=
    mul_lt_mul'' x2 b2 (by linarith) (by linarith)
  constructor
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

private theorem city_normal : cross belgrade newYork 2 < 0 := by
  have h1 : cross belgrade newYork 2
      = cos (deg 44.8) * cos (deg 40.7) * sin (deg (-74) - deg 20.5) := by
    rw [cross2, sin_sub]
    simp only [belgrade, newYork, place, Matrix.cons_val]
    ring
  have h2 : sin (deg (-74) - deg 20.5) < 0 := by
    have := pi_pos
    refine sin_neg_of_neg_of_neg_pi_lt ?_ ?_ <;> unfold deg <;> linarith
  rw [h1]
  exact mul_neg_of_pos_of_neg (mul_pos (cos_pos_of_mem_Ioo latitudes.1)
    (cos_pos_of_mem_Ioo latitudes.2)) h2

/-- The shortest way from Belgrade to New York: the unit normal `n` of its
plane has the third coordinate `-0.590`, and the greatest height on the way is
the sine of the latitude `53.83°`, equal to `√(1 - n₃²)`. -/
theorem check_route_top {n e : E3} {d : ℝ} (hd : d = angle belgrade newYork)
    (hn : n = ‖cross belgrade newYork‖⁻¹ • cross belgrade newYork)
    (he : ‖e‖ = 1) (hpe : ⟪belgrade, e⟫ = 0)
    (hq : newYork = cos d • belgrade + sin d • e) :
    -0.5902 < n 2 ∧ n 2 < -0.5901 ∧
    ∃ φ, sin φ = √(1 - n 2 ^ 2) ∧ 0.8073 < sin φ ∧ sin φ < 0.8074 ∧
      deg 53.83 < φ ∧ φ < deg 53.84 ∧
      IsGreatest {h | ∃ t ∈ Set.Icc 0 d,
        h = (cos t • belgrade + sin t • e) 2} (sin φ) := by
  obtain ⟨x1, x2⟩ := city_cos
  obtain ⟨y1, y2⟩ := city_sin
  have hd1 := city_angle.1
  obtain ⟨e1, e2⟩ := city_tangent hd hq
  obtain ⟨-, -, b1, b2, -, -, -, -⟩ := city_heights
  have hl := cross_length belgrade newYork
  rw [city_norms.1, city_norms.2.1, one_mul, one_mul] at hl
  rw [← hd] at x1 x2 y1 y2 hd1 hl
  have hd0 : 0 < d := by
    unfold deg at hd1
    linarith [pi_pos]
  -- `n = p × e`
  have hc : cross belgrade newYork = sin d • cross belgrade e := by
    rw [hq]
    ext i
    fin_cases i <;> simp [cross] <;> ring
  have hne : n = cross belgrade e := by
    rw [hn, hl, hc, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
  have hn3 : 1 - n 2 ^ 2 = sin (deg 44.8) ^ 2 + e 2 ^ 2 := by
    rw [hne, third_coordinates city_norms.1 he hpe, belgrade_height]
  have hneg : n 2 < 0 := by
    have h := city_normal
    rw [hc, ← hne, PiLp.smul_apply, smul_eq_mul] at h
    by_contra! h'
    nlinarith
  have hR : 0.65174 < 1 - n 2 ^ 2 ∧ 1 - n 2 ^ 2 < 0.65178 := by
    rw [hn3]
    constructor <;> nlinarith
  obtain ⟨R, hRR⟩ : ∃ R, R = √(1 - n 2 ^ 2) := ⟨_, rfl⟩
  have hR' : 0.8073 < R ∧ R < 0.80733 := by
    rw [hRR]
    exact root_between (by norm_num) (by linarith) (by linarith)
      (by norm_num)
  have hs : sin (arcsin R) = R := sin_arcsin (by linarith) (by linarith)
  have hcos : cos (π / 2 - arcsin R) = R := by rw [cos_pi_div_two_sub, hs]
  have h1 : 0.80735 < cos (deg 36.16) ∧ cos (deg 36.16) < 0.8074 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h2 : 0.8072 < cos (deg 36.17) ∧ cos (deg 36.17) < 0.80728 :=
    cos_deg (by norm_num) (by norm_num) (by rintro _ rfl; norm_num)
      (by rintro _ rfl; norm_num)
  have h3 := enclose (x := π / 2 - arcsin R) (m₁ := 36.16) (m₂ := 36.17)
    ⟨by linarith [arcsin_le_pi_div_two R], by
      linarith [neg_pi_div_two_le_arcsin R]⟩ (by norm_num) (by norm_num)
    (by norm_num) (by rw [hcos]; linarith) (by rw [hcos]; linarith)
  unfold deg at h3 ⊢
  refine ⟨by nlinarith, by nlinarith, arcsin R, by rw [hs, hRR],
    by rw [hs]; exact hR'.1, by rw [hs]; linarith, by linarith, by linarith,
    ?_⟩
  have h4 := top_of_arc (a := sin (deg 44.8)) (b := e 2) (d := d)
    (by linarith) (by linarith) hd0 (by nlinarith)
  rw [← hn3, ← hRR, ← hs] at h4
  convert h4 using 5 with h t
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, belgrade_height,
    smul_eq_mul, smul_eq_mul, mul_comm (cos t), mul_comm (sin t)]

end IntroVectors
