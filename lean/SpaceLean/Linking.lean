import Mathlib

/-!
# The linking number of two closed curves

Lesson `dna_ribbons_linking`, §1. Gauss's integral of two closed curves of class `C¹` that do not
meet is `4π` times a whole number (`Linking.linking_integer`), and this number does not change while
the curves are deformed without meeting each other (`Linking.linking_deform`).

The theorem behind it is about any map `Φ` of a torus into the unit sphere, of class `C¹`: the
signed area that it sweeps is a whole multiple of `4π` (`Linking.degree`). The proof uses the spin
states of the directions. For three unit vectors the product of the three overlaps
`⟨ψ_x, ψ_y⟩⟨ψ_y, ψ_z⟩⟨ψ_z, ψ_x⟩` is `(1 + x·y + y·z + z·x + i x·(y × z))/4` (`triangle_phase`): its
angle is half the area of the spherical triangle. In a grid that closes up in both directions every
edge is traversed twice, in opposite senses, so the product over all triangles is a positive number
and the angles add up to a whole number of turns (`grid_angle`). When the grid gets finer, the sum
of the angles tends to half of the area.
-/

open MeasureTheory Set Filter Topology
open scoped Real ComplexConjugate

namespace Linking

/-- Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The triple product `a · (b × c) = det (a, b, c)`. -/
def triple (a b c : E3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) + a 1 * (b 2 * c 0 - b 0 * c 2) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The scalar product by coordinates. -/
def dot (x y : E3) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

theorem norm_sq_eq (x : E3) : ‖x‖ ^ 2 = dot x x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, dot]
  ring

theorem triple_abs_le (x a b : E3) : |triple x a b| ≤ ‖x‖ * ‖a‖ * ‖b‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have e : (‖x‖ * ‖a‖ * ‖b‖) ^ 2 = dot x x * dot a a * dot b b := by
    rw [mul_pow, mul_pow, norm_sq_eq, norm_sq_eq, norm_sq_eq]
  rw [e]
  have h1 : triple x a b ^ 2 ≤ dot x x * (dot a a * dot b b - dot a b ^ 2) := by
    have : dot x x * (dot a a * dot b b - dot a b ^ 2) - triple x a b ^ 2 =
        (x 1 * (a 0 * b 1 - a 1 * b 0) - x 2 * (a 2 * b 0 - a 0 * b 2)) ^ 2 +
        (x 2 * (a 1 * b 2 - a 2 * b 1) - x 0 * (a 0 * b 1 - a 1 * b 0)) ^ 2 +
        (x 0 * (a 2 * b 0 - a 0 * b 2) - x 1 * (a 1 * b 2 - a 2 * b 1)) ^ 2 := by
      simp only [dot, triple]
      ring
    nlinarith [sq_nonneg (x 1 * (a 0 * b 1 - a 1 * b 0) - x 2 * (a 2 * b 0 - a 0 * b 2)),
      sq_nonneg (x 2 * (a 1 * b 2 - a 2 * b 1) - x 0 * (a 0 * b 1 - a 1 * b 0)),
      sq_nonneg (x 0 * (a 2 * b 0 - a 0 * b 2) - x 1 * (a 1 * b 2 - a 2 * b 1))]
  have h2 : 0 ≤ dot x x := by rw [← norm_sq_eq]; positivity
  nlinarith [mul_nonneg h2 (sq_nonneg (dot a b))]

theorem triple_add_left (x a a' b : E3) : triple x (a + a') b = triple x a b + triple x a' b := by
  simp only [triple, PiLp.add_apply]
  ring

theorem continuous_triple : Continuous fun q : E3 × E3 × E3 => triple q.1 q.2.1 q.2.2 := by
  unfold triple
  fun_prop

theorem continuous_dot : Continuous fun q : E3 × E3 => dot q.1 q.2 := by
  unfold dot
  fun_prop

/-- The complex number of a spherical triangle: its angle is half the area of the triangle. -/
noncomputable def tri (x y z : E3) : ℂ :=
  (1 + dot x y + dot y z + dot z x : ℝ) + (triple x y z : ℝ) * Complex.I

theorem tri_re (x y z : E3) : (tri x y z).re = 1 + dot x y + dot y z + dot z x := by
  simp [tri]

theorem tri_im (x y z : E3) : (tri x y z).im = triple x y z := by
  simp [tri]

theorem continuous_tri : Continuous fun q : E3 × E3 × E3 => tri q.1 q.2.1 q.2.2 := by
  unfold tri triple dot
  fun_prop

/-! ## 1. The phase of a spherical triangle -/

/-- The spin state that points along the unit vector `x`: a unit vector of `ℂ²`, chosen for each
direction by itself, without any continuity. -/
noncomputable def spinor (x : E3) : ℂ × ℂ :=
  if x 2 = -1 then (0, 1)
  else ((√((1 + x 2) / 2) : ℝ), (x 0 + x 1 * Complex.I) / ((2 * √((1 + x 2) / 2) : ℝ) : ℂ))

/-- The projection `|ψ⟩⟨ψ| = (1 + x · σ)/2`, entry by entry. -/
theorem spinor_proj {x : E3} (h : dot x x = 1) :
    (spinor x).1 * conj (spinor x).1 = (1 + x 2) / 2 ∧
    (spinor x).2 * conj (spinor x).2 = (1 - x 2) / 2 ∧
    (spinor x).1 * conj (spinor x).2 = (x 0 - x 1 * Complex.I) / 2 ∧
    (spinor x).2 * conj (spinor x).1 = (x 0 + x 1 * Complex.I) / 2 := by
  simp only [dot] at h
  by_cases h2 : x 2 = -1
  · have h0 : x 0 = 0 := by rw [h2] at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by rw [h2] at h; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    simp [spinor, h2, h0, h1]
  · have hpos : 0 < (1 + x 2) / 2 := by
      have : -1 ≤ x 2 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have := lt_of_le_of_ne this (Ne.symm h2)
      linarith
    set r := √((1 + x 2) / 2) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
    have hrr : r ^ 2 = (1 + x 2) / 2 := Real.sq_sqrt hpos.le
    have hrc : (r : ℂ) ^ 2 = (1 + x 2) / 2 := by exact_mod_cast hrr
    have hne : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hc : (x 0 : ℂ) * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by exact_mod_cast h
    have e1 : (spinor x).1 = r := by simp [spinor, h2, hr]
    have e2 : (spinor x).2 = (x 0 + x 1 * Complex.I) / (2 * r) := by
      simp [spinor, h2, hr]
    rw [e1, e2]
    simp only [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    refine ⟨by rw [← hrc]; ring, ?_, by field_simp; ring, by field_simp⟩
    field_simp
    rw [hrc]
    linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) hc

/-- The overlap `⟨ψ(x), ψ(y)⟩` of two spin states. -/
noncomputable def overlap (x y : E3) : ℂ :=
  conj (spinor x).1 * (spinor y).1 + conj (spinor x).2 * (spinor y).2

theorem overlap_comm (x y : E3) : overlap y x = conj (overlap x y) := by
  simp only [overlap, map_add, map_mul, Complex.conj_conj]
  ring

/-- **The phase of a triangle.** The product of the three overlaps around a triangle of directions
is `(1 + x·y + y·z + z·x + i x·(y × z))/4`: it does not depend on the choice of the spin states, and
its angle is half the area of the spherical triangle. -/
theorem triangle_phase {x y z : E3} (hx : dot x x = 1) (hy : dot y y = 1) (hz : dot z z = 1) :
    4 * (overlap x y * overlap y z * overlap z x) =
      (1 + dot x y + dot y z + dot z x : ℝ) + (triple x y z : ℝ) * Complex.I := by
  obtain ⟨a1, a2, a3, a4⟩ := spinor_proj hx
  obtain ⟨b1, b2, b3, b4⟩ := spinor_proj hy
  obtain ⟨c1, c2, c3, c4⟩ := spinor_proj hz
  simp only [overlap]
  generalize (spinor x).1 = p at *
  generalize (spinor x).2 = q at *
  generalize (spinor y).1 = r at *
  generalize (spinor y).2 = s at *
  generalize (spinor z).1 = t at *
  generalize (spinor z).2 = u at *
  have e : (conj p * r + conj q * s) * (conj r * t + conj s * u) * (conj t * p + conj u * q) =
      (p * conj p) * (r * conj r) * (t * conj t) + (p * conj p) * (r * conj s) * (u * conj t) +
      (p * conj q) * (s * conj r) * (t * conj t) + (p * conj q) * (s * conj s) * (u * conj t) +
      (q * conj p) * (r * conj r) * (t * conj u) + (q * conj p) * (r * conj s) * (u * conj u) +
      (q * conj q) * (s * conj r) * (t * conj u) + (q * conj q) * (s * conj s) * (u * conj u) := by
    ring
  rw [e, a1, a2, a3, a4, b1, b2, b3, b4, c1, c2, c3, c4]
  simp only [dot, triple]
  apply Complex.ext
  · simp
    ring
  · simp
    ring

/-! ## 2. The estimate for a small triangle -/

/-- For three unit vectors the real part is `4 - (|x - y|² + |y - z|² + |z - x|²)/2`. -/
theorem tri_re_eq {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) :
    (tri x y z).re = 4 - (‖y - x‖ ^ 2 + ‖z - y‖ ^ 2 + ‖x - z‖ ^ 2) / 2 := by
  have h1 : dot x x = 1 := by rw [← norm_sq_eq, hx]; norm_num
  have h2 : dot y y = 1 := by rw [← norm_sq_eq, hy]; norm_num
  have h3 : dot z z = 1 := by rw [← norm_sq_eq, hz]; norm_num
  rw [tri_re, norm_sq_eq, norm_sq_eq, norm_sq_eq]
  simp only [dot, PiLp.sub_apply] at *
  linear_combination h1 + h2 + h3

/-- A small triangle: the angle of `tri` is a quarter of the triple product of its sides, up to the
fourth power of the size. -/
theorem arg_tri {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) {d : ℝ}
    (h1 : ‖y - x‖ ≤ d) (h2 : ‖z - y‖ ≤ d) (h3 : ‖x - z‖ ≤ 2 * d) (hd : 4 * d ^ 2 ≤ 1) :
    0 < (tri x y z).re ∧ |(tri x y z).arg - triple x y z / 4| ≤ d ^ 4 := by
  have hre := tri_re_eq hx hy hz
  have hd0 : 0 ≤ d := (norm_nonneg _).trans h1
  have q1 : ‖y - x‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have q2 : ‖z - y‖ ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have q3 : ‖x - z‖ ^ 2 ≤ (2 * d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hV : |triple x y z| ≤ d ^ 2 := by
    have e : triple x y z = triple x (y - x) (z - y) := by
      simp only [triple, PiLp.sub_apply]
      ring
    rw [e]
    refine (triple_abs_le _ _ _).trans ?_
    rw [hx, one_mul, sq]
    exact mul_le_mul h1 h2 (norm_nonneg _) hd0
  have hpos : 0 < (tri x y z).re := by
    rw [hre]
    nlinarith
  refine ⟨hpos, ?_⟩
  set u : ℂ := tri x y z / 4 - 1 with hu
  have hure : u.re = -(‖y - x‖ ^ 2 + ‖z - y‖ ^ 2 + ‖x - z‖ ^ 2) / 8 := by
    have : u.re = (tri x y z).re / 4 - 1 := by simp [hu]
    rw [this, hre]
    ring
  have huim : u.im = triple x y z / 4 := by
    have : u.im = (tri x y z).im / 4 := by simp [hu]
    rw [this, tri_im]
  have hun : ‖u‖ ≤ d ^ 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [hure, huim, abs_div, abs_div, abs_neg]
    have a1 : |‖y - x‖ ^ 2 + ‖z - y‖ ^ 2 + ‖x - z‖ ^ 2| ≤ 6 * d ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have a8 : |(8 : ℝ)| = 8 := abs_of_pos (by norm_num)
    have a4 : |(4 : ℝ)| = 4 := abs_of_pos (by norm_num)
    rw [a8, a4]
    linarith
  have hu1 : ‖u‖ ≤ 1 / 4 := by linarith
  have key := Complex.norm_log_one_add_sub_self_le (z := u) (by linarith)
  have e1 : 1 + u = tri x y z / 4 := by rw [hu]; ring
  have e2 : (Complex.log (1 + u) - u).im = (tri x y z).arg - triple x y z / 4 := by
    rw [Complex.sub_im, Complex.log_im, huim, e1]
    congr 1
    have : tri x y z / 4 = ((1 / 4 : ℝ) : ℂ) * tri x y z := by push_cast; ring
    rw [this, Complex.arg_ofReal_mul (by norm_num)]
  rw [← e2]
  refine (Complex.abs_im_le_norm _).trans (key.trans ?_)
  have b1 : (1 - ‖u‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have b2 : ‖u‖ ^ 2 ≤ (d ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hun 2
  have b3 : 0 ≤ ‖u‖ ^ 2 := by positivity
  nlinarith

/-! ## 3. A closed grid on the sphere -/

/-- `tri` is four times the product of the three overlaps. -/
theorem tri_eq {x y z : E3} (hx : dot x x = 1) (hy : dot y y = 1) (hz : dot z z = 1) :
    tri x y z = 4 * (overlap x y * overlap y z * overlap z x) :=
  (triangle_phase hx hy hz).symm

theorem prod_shift {n : ℕ} {f : ℕ → ℂ} (h : f n = f 0) :
    ∏ j ∈ Finset.range n, f (j + 1) = ∏ j ∈ Finset.range n, f j := by
  rcases n with _ | n
  · rfl
  · rw [Finset.prod_range_succ, h, Finset.prod_range_succ']

/-- The two triangles of one cell. -/
noncomputable def cell (X : ℕ → ℕ → E3) (i j : ℕ) : ℂ :=
  tri (X i j) (X (i + 1) j) (X (i + 1) (j + 1)) * tri (X i j) (X (i + 1) (j + 1)) (X i (j + 1))

/-- **A closed grid of directions.** On a grid that closes up in both directions the product of
the complex numbers of all the triangles is a real number `≥ 0`: every edge is traversed twice, in
opposite senses, and `⟨ψ, χ⟩⟨χ, ψ⟩ = |⟨ψ, χ⟩|²`. -/
theorem grid_product {X : ℕ → ℕ → E3} (hX : ∀ i j, dot (X i j) (X i j) = 1) {n : ℕ}
    (h1 : ∀ j, X n j = X 0 j) (h2 : ∀ i, X i n = X i 0) :
    ∃ r : ℝ, 0 ≤ r ∧
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, cell X i j = (r : ℂ) := by
  let a : ℕ → ℕ → ℂ := fun i j => overlap (X i j) (X (i + 1) j)
  let b : ℕ → ℕ → ℂ := fun i j => overlap (X i j) (X i (j + 1))
  let c : ℕ → ℕ → ℂ := fun i j => overlap (X i j) (X (i + 1) (j + 1))
  have hc : ∀ i j, cell X i j =
      (16 * (c i j * conj (c i j))) * ((a i j * conj (a i (j + 1))) *
        (b (i + 1) j * conj (b i j))) := by
    intro i j
    rw [cell, tri_eq (hX _ _) (hX _ _) (hX _ _), tri_eq (hX _ _) (hX _ _) (hX _ _)]
    simp only [a, b, c]
    rw [overlap_comm (X i j) (X (i + 1) (j + 1)), overlap_comm (X i (j + 1)) (X (i + 1) (j + 1)),
      overlap_comm (X i j) (X i (j + 1))]
    ring
  have hA : ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, (a i j * conj (a i (j + 1))) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, (a i j * conj (a i j)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact prod_shift (f := fun j => conj (a i j)) (by simp only [a, h2])
  have hB : ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, (b (i + 1) j * conj (b i j)) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, (b i j * conj (b i j)) := by
    rw [Finset.prod_comm, Finset.prod_comm (f := fun i j => b i j * conj (b i j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    exact prod_shift (f := fun i => b i j) (by simp only [b, h1])
  refine ⟨∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n,
    (16 * Complex.normSq (c i j)) * (Complex.normSq (a i j) * Complex.normSq (b i j)),
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => by
      have := Complex.normSq_nonneg (a i j)
      have := Complex.normSq_nonneg (b i j)
      have := Complex.normSq_nonneg (c i j)
      positivity, ?_⟩
  simp only [hc]
  simp only [Finset.prod_mul_distrib] at hA hB ⊢
  rw [hA, hB]
  push_cast
  simp only [Finset.prod_mul_distrib, ← Complex.mul_conj]

/-- **The sum of the angles of a closed grid is a whole number of turns.** -/
theorem grid_angle {X : ℕ → ℕ → E3} (hX : ∀ i j, dot (X i j) (X i j) = 1) {n : ℕ}
    (h1 : ∀ j, X n j = X 0 j) (h2 : ∀ i, X i n = X i 0)
    (h3 : ∀ i j, 0 < (tri (X i j) (X (i + 1) j) (X (i + 1) (j + 1))).re)
    (h4 : ∀ i j, 0 < (tri (X i j) (X (i + 1) (j + 1)) (X i (j + 1))).re) :
    ∃ m : ℤ, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      ((tri (X i j) (X (i + 1) j) (X (i + 1) (j + 1))).arg +
        (tri (X i j) (X (i + 1) (j + 1)) (X i (j + 1))).arg) = 2 * π * m := by
  obtain ⟨r, hr, hp⟩ := grid_product hX h1 h2
  have hne : ∀ i j, cell X i j ≠ 0 := by
    intro i j
    refine mul_ne_zero ?_ ?_
    · intro h0
      have := h3 i j
      rw [h0] at this
      simp at this
    · intro h0
      have := h4 i j
      rw [h0] at this
      simp at this
  have hpol : ∀ w : ℂ, w = (‖w‖ : ℂ) * Complex.exp (w.arg * Complex.I) := fun w =>
    (Complex.norm_mul_exp_arg_mul_I w).symm
  have hcell : ∀ i j, cell X i j = (‖cell X i j‖ : ℂ) *
      Complex.exp ((((tri (X i j) (X (i + 1) j) (X (i + 1) (j + 1))).arg +
        (tri (X i j) (X (i + 1) (j + 1)) (X i (j + 1))).arg : ℝ) : ℂ) * Complex.I) := by
    intro i j
    rw [cell, norm_mul]
    conv_lhs => rw [hpol (tri (X i j) (X (i + 1) j) (X (i + 1) (j + 1))),
      hpol (tri (X i j) (X (i + 1) (j + 1)) (X i (j + 1)))]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have hprod : (r : ℂ) = ((∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, ‖cell X i j‖ : ℝ) : ℂ) *
      Complex.exp (((∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((tri (X i j) (X (i + 1) j) (X (i + 1) (j + 1))).arg +
        (tri (X i j) (X (i + 1) (j + 1)) (X i (j + 1))).arg) : ℝ) : ℂ) * Complex.I) := by
    rw [← hp, Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => hcell i j]
    simp only [Finset.prod_mul_distrib]
    push_cast
    rw [Finset.sum_mul, Complex.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Complex.exp_sum]
  set P : ℝ := ∏ i ∈ Finset.range n, ∏ j ∈ Finset.range n, ‖cell X i j‖ with hP
  set S : ℝ := ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ((tri (X i j) (X (i + 1) j) (X (i + 1) (j + 1))).arg +
        (tri (X i j) (X (i + 1) (j + 1)) (X i (j + 1))).arg) with hS
  have hP0 : 0 < P := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
    norm_pos_iff.mpr (hne i j)
  have hn := congrArg (fun w : ℂ => ‖w‖) hprod
  simp only [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
    Real.norm_eq_abs, abs_of_nonneg hr, abs_of_pos hP0] at hn
  rw [hn] at hprod
  have hP' : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
  have hexp : Complex.exp ((S : ℂ) * Complex.I) = 1 := by
    have : (P : ℂ) * 1 = P * Complex.exp ((S : ℂ) * Complex.I) := by rw [mul_one]; exact hprod
    exact (mul_left_cancel₀ hP' this).symm
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨m, ?_⟩
  have e : (S : ℂ) = ((2 * π * m : ℝ) : ℂ) := by
    have h5 : (S : ℂ) * Complex.I = ((2 * π * m : ℝ) : ℂ) * Complex.I := by
      rw [hm]
      push_cast
      ring
    exact mul_right_cancel₀ Complex.I_ne_zero h5
  exact_mod_cast e

/-! ## 4. The degree of a map from a torus to the sphere -/

/-- A continuous function on a connected space whose values are whole numbers is constant. -/
theorem const_of_int {T : Type*} [TopologicalSpace T] {s : Set T} (hs : IsPreconnected s)
    {f : T → ℝ} (hf : ContinuousOn f s) (hZ : ∀ x ∈ s, ∃ m : ℤ, f x = m) {x y : T} (hx : x ∈ s)
    (hy : y ∈ s) : f x = f y := by
  have himg : (f '' s).OrdConnected := (hs.image f hf).ordConnected
  have key : ∀ u ∈ s, ∀ v ∈ s, ¬ f u < f v := by
    intro u hu v hv hlt
    obtain ⟨m, hm⟩ := hZ u hu
    obtain ⟨k, hk⟩ := hZ v hv
    rw [hm, hk] at hlt
    have hmk : m + 1 ≤ k := by exact_mod_cast hlt
    have hmk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
    have hmem : (m : ℝ) + 1 / 2 ∈ f '' s := by
      refine himg.out (mem_image_of_mem f hu) (mem_image_of_mem f hv) ⟨?_, ?_⟩
      · rw [hm]; linarith
      · rw [hk]; linarith
    obtain ⟨w, hw, hfw⟩ := hmem
    obtain ⟨l, hl⟩ := hZ w hw
    rw [hl] at hfw
    have h2 : (2 * l : ℤ) = 2 * m + 1 := by
      have : (2 * l : ℝ) = 2 * m + 1 := by linarith
      exact_mod_cast this
    omega
  exact le_antisymm (not_lt.mp (key y hy x hx)) (not_lt.mp (key x hx y hy))

/-- A difference quotient with a moving base point, for a map of class `C¹`. -/
theorem strict_slope {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : F → G} {f' : F →L[ℝ] G} {z₀ : F} (hf : HasStrictFDerivAt f f' z₀)
    {z : ℕ → F} (hz : Tendsto z atTop (𝓝 z₀)) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hh0 : ∀ n, h n ≠ 0) (v : F) :
    Tendsto (fun n => (h n)⁻¹ • (f (z n + h n • v) - f (z n))) atTop (𝓝 (f' v)) := by
  have hpair : Tendsto (fun n => (z n + h n • v, z n)) atTop (𝓝 (z₀, z₀)) := by
    have h1 : Tendsto (fun n => z n + h n • v) atTop (𝓝 (z₀ + (0 : ℝ) • v)) :=
      hz.add (hh.smul_const v)
    rw [zero_smul, add_zero] at h1
    exact h1.prodMk_nhds hz
  have hlo := hf.isLittleO.comp_tendsto hpair
  have h2 : (fun n => (h n)⁻¹ • (f (z n + h n • v) - f (z n)) - f' v) =o[atTop]
      fun _ => (1 : ℝ) := by
    have h3 : (fun n => (h n)⁻¹ • (f (z n + h n • v) - f (z n) - f' (h n • v))) =o[atTop]
        fun n => (h n)⁻¹ • (h n • v) := by
      refine Asymptotics.IsBigO.smul_isLittleO (Asymptotics.isBigO_refl _ _) ?_
      simpa [Function.comp_def] using hlo
    refine (h3.congr_left fun n => ?_).trans_isBigO ?_
    · rw [smul_sub, map_smul, inv_smul_smul₀ (hh0 n)]
    · refine (Asymptotics.isBigO_const_const v one_ne_zero atTop).congr_left fun n => ?_
      rw [inv_smul_smul₀ (hh0 n)]
  have h4 := (Asymptotics.isLittleO_one_iff ℝ).mp h2
  simpa using h4.add_const (f' v)

/-- A map of class `C¹` from the plane into the unit sphere that has the period `p` in the first
variable and the period `q` in the second one: a map of a torus. -/
structure TorusMap (Φ : ℝ × ℝ → E3) (p q : ℝ) : Prop where
  smooth : ContDiff ℝ 1 Φ
  unit : ∀ z, ‖Φ z‖ = 1
  per_s : ∀ s t, Φ (s + p, t) = Φ (s, t)
  per_t : ∀ s t, Φ (s, t + q) = Φ (s, t)

/-- The signed area of the image of the unit square of the tangent plane. -/
noncomputable def area (Φ : ℝ × ℝ → E3) (z : ℝ × ℝ) : ℝ :=
  triple (Φ z) (fderiv ℝ Φ z (1, 0)) (fderiv ℝ Φ z (0, 1))

theorem TorusMap.nat_s {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q) (n : ℕ) (s t : ℝ) :
    Φ (s + n * p, t) = Φ (s, t) := by
  have : Function.Periodic (fun s => Φ (s, t)) p := fun s => h.per_s s t
  exact this.nat_mul n s

theorem TorusMap.nat_t {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q) (n : ℕ) (s t : ℝ) :
    Φ (s, t + n * q) = Φ (s, t) := by
  have : Function.Periodic (fun t => Φ (s, t)) q := fun t => h.per_t s t
  exact this.nat_mul n t

theorem TorusMap.fderiv_s {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q) (s t : ℝ) :
    fderiv ℝ Φ (s + p, t) = fderiv ℝ Φ (s, t) := by
  have e : (fun z : ℝ × ℝ => Φ (z + (p, 0))) = Φ := by
    funext ⟨s, t⟩
    simpa [Prod.mk_add_mk] using h.per_s s t
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ) (x := (s, t)) (p, 0)
  rw [e] at this
  simpa using this.symm

theorem TorusMap.fderiv_t {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q) (s t : ℝ) :
    fderiv ℝ Φ (s, t + q) = fderiv ℝ Φ (s, t) := by
  have e : (fun z : ℝ × ℝ => Φ (z + (0, q))) = Φ := by
    funext ⟨s, t⟩
    simpa [Prod.mk_add_mk] using h.per_t s t
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := Φ) (x := (s, t)) (0, q)
  rw [e] at this
  simpa using this.symm

/-- The differential of a map of the torus is bounded. -/
theorem TorusMap.bounded {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q) (hp : 0 < p)
    (hq : 0 < q) : ∃ M : ℝ, 0 < M ∧ ∀ z, ‖fderiv ℝ Φ z‖ ≤ M := by
  have hc : Continuous fun z => ‖fderiv ℝ Φ z‖ := (h.smooth.continuous_fderiv one_ne_zero).norm
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) p ×ˢ Icc (0 : ℝ) q)).bddAbove_image hc.continuousOn
  refine ⟨max M 1, lt_max_of_lt_right one_pos, fun z => ?_⟩
  obtain ⟨s, t⟩ := z
  have ps : Function.Periodic (fun s => fderiv ℝ Φ (s, t)) p := fun s => h.fderiv_s s t
  obtain ⟨s', hs', es⟩ := ps.exists_mem_Ico₀ hp s
  have pt : Function.Periodic (fun t => fderiv ℝ Φ (s', t)) q := fun t => h.fderiv_t s' t
  obtain ⟨t', ht', et⟩ := pt.exists_mem_Ico₀ hq t
  rw [es, et]
  exact (hM (mem_image_of_mem _ (mk_mem_prod (Ico_subset_Icc_self hs')
    (Ico_subset_Icc_self ht')))).trans (le_max_left _ _)

theorem TorusMap.lipschitz {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q) {M : ℝ}
    (hM : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M) (z w : ℝ × ℝ) : ‖Φ w - Φ z‖ ≤ M * ‖w - z‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun x _ => (h.smooth.differentiable one_ne_zero) x) (fun x _ => hM x) convex_univ
    (mem_univ z) (mem_univ w)

theorem triple_smul (x u v : E3) (r r' : ℝ) :
    triple x (r • u) (r' • v) = r * r' * triple x u v := by
  simp only [triple, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The angle of the two triangles of a cell of the grid. -/
noncomputable def cellAngle (Φ : ℝ × ℝ → E3) (a b s t : ℝ) : ℝ :=
  (tri (Φ (s, t)) (Φ (s + a, t)) (Φ (s + a, t + b))).arg +
    (tri (Φ (s, t)) (Φ (s + a, t + b)) (Φ (s, t + b))).arg

/-- The two triple products of a cell of the grid. -/
noncomputable def cellTriple (Φ : ℝ × ℝ → E3) (a b s t : ℝ) : ℝ :=
  triple (Φ (s, t)) (Φ (s + a, t) - Φ (s, t)) (Φ (s + a, t + b) - Φ (s + a, t)) +
    triple (Φ (s, t)) (Φ (s + a, t + b) - Φ (s, t + b)) (Φ (s, t + b) - Φ (s, t))

theorem cell_estimate {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 4 * (M * (a + b)) ^ 2 ≤ 1) (s t : ℝ) :
    0 < (tri (Φ (s, t)) (Φ (s + a, t)) (Φ (s + a, t + b))).re ∧
    0 < (tri (Φ (s, t)) (Φ (s + a, t + b)) (Φ (s, t + b))).re ∧
    |cellAngle Φ a b s t - cellTriple Φ a b s t / 4| ≤ 2 * (M * (a + b)) ^ 4 ∧
    |cellTriple Φ a b s t| ≤ 2 * (M ^ 2 * (a * b)) := by
  have hL := h.lipschitz hM
  have n1 : ∀ s' t' : ℝ, ‖Φ (s' + a, t') - Φ (s', t')‖ ≤ M * a := by
    intro s' t'
    have := hL (s', t') (s' + a, t')
    simpa [Prod.norm_def, abs_of_pos ha, ha.le] using this
  have n2 : ∀ s' t' : ℝ, ‖Φ (s', t' + b) - Φ (s', t')‖ ≤ M * b := by
    intro s' t'
    have := hL (s', t') (s', t' + b)
    simpa [Prod.norm_def, abs_of_pos hb, hb.le] using this
  have ma : M * a ≤ M * (a + b) := by nlinarith
  have mb : M * b ≤ M * (a + b) := by nlinarith
  have m0 : 0 ≤ M * (a + b) := by positivity
  have n3 : ‖Φ (s, t) - Φ (s + a, t + b)‖ ≤ 2 * (M * (a + b)) := by
    have e : Φ (s, t) - Φ (s + a, t + b) =
        -((Φ (s + a, t + b) - Φ (s + a, t)) + (Φ (s + a, t) - Φ (s, t))) := by abel
    rw [e, norm_neg]
    have := norm_add_le (Φ (s + a, t + b) - Φ (s + a, t)) (Φ (s + a, t) - Φ (s, t))
    have := n1 s t
    have := n2 (s + a) t
    linarith
  have n4 : ‖Φ (s, t) - Φ (s, t + b)‖ ≤ 2 * (M * (a + b)) := by
    rw [norm_sub_rev]
    have := n2 s t
    linarith
  have n5 : ‖Φ (s + a, t + b) - Φ (s, t)‖ ≤ M * (a + b) := by
    have e : Φ (s + a, t + b) - Φ (s, t) =
        (Φ (s + a, t + b) - Φ (s + a, t)) + (Φ (s + a, t) - Φ (s, t)) := by abel
    rw [e]
    have := norm_add_le (Φ (s + a, t + b) - Φ (s + a, t)) (Φ (s + a, t) - Φ (s, t))
    have := n1 s t
    have := n2 (s + a) t
    linarith
  have n6 : ‖Φ (s, t + b) - Φ (s + a, t + b)‖ ≤ M * (a + b) := by
    rw [norm_sub_rev]
    exact (n1 s (t + b)).trans ma
  obtain ⟨p1, e1⟩ := arg_tri (h.unit _) (h.unit _) (h.unit _) ((n1 s t).trans ma)
    ((n2 (s + a) t).trans mb) n3 hd
  obtain ⟨p2, e2⟩ := arg_tri (h.unit _) (h.unit _) (h.unit _) n5 n6 n4 hd
  have t1 : triple (Φ (s, t)) (Φ (s + a, t)) (Φ (s + a, t + b)) =
      triple (Φ (s, t)) (Φ (s + a, t) - Φ (s, t)) (Φ (s + a, t + b) - Φ (s + a, t)) := by
    simp only [triple, PiLp.sub_apply]
    ring
  have t2 : triple (Φ (s, t)) (Φ (s + a, t + b)) (Φ (s, t + b)) =
      triple (Φ (s, t)) (Φ (s + a, t + b) - Φ (s, t + b)) (Φ (s, t + b) - Φ (s, t)) := by
    simp only [triple, PiLp.sub_apply]
    ring
  refine ⟨p1, p2, ?_, ?_⟩
  · rw [t1] at e1
    rw [t2] at e2
    unfold cellAngle cellTriple
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  · have k1 := triple_abs_le (Φ (s, t)) (Φ (s + a, t) - Φ (s, t)) (Φ (s + a, t + b) - Φ (s + a, t))
    have k2 := triple_abs_le (Φ (s, t)) (Φ (s + a, t + b) - Φ (s, t + b))
      (Φ (s, t + b) - Φ (s, t))
    rw [h.unit, one_mul] at k1 k2
    have k3 : ‖Φ (s + a, t) - Φ (s, t)‖ * ‖Φ (s + a, t + b) - Φ (s + a, t)‖ ≤ (M * a) * (M * b) :=
      mul_le_mul (n1 s t) (n2 (s + a) t) (norm_nonneg _) (by positivity)
    have k4 : ‖Φ (s + a, t + b) - Φ (s, t + b)‖ * ‖Φ (s, t + b) - Φ (s, t)‖ ≤ (M * a) * (M * b) :=
      mul_le_mul (n1 s (t + b)) (n2 s t) (norm_nonneg _) (by positivity)
    unfold cellTriple
    refine (abs_add_le _ _).trans ?_
    nlinarith

/-- The angle of a cell is a continuous function of its corner. -/
theorem continuous_cellAngle {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 4 * (M * (a + b)) ^ 2 ≤ 1) :
    Continuous fun z : ℝ × ℝ => cellAngle Φ a b z.1 z.2 := by
  have hΦ := h.smooth.continuous
  unfold cellAngle
  refine Continuous.add ?_ ?_
  · rw [continuous_iff_continuousAt]
    intro z
    refine ContinuousAt.comp (f := fun z : ℝ × ℝ =>
      tri (Φ (z.1, z.2)) (Φ (z.1 + a, z.2)) (Φ (z.1 + a, z.2 + b)))
      (Complex.continuousAt_arg (Or.inl (cell_estimate h hM0 hM ha hb hd z.1 z.2).1)) ?_
    exact (continuous_tri.comp (by fun_prop : Continuous fun z : ℝ × ℝ =>
      (Φ (z.1, z.2), Φ (z.1 + a, z.2), Φ (z.1 + a, z.2 + b)))).continuousAt
  · rw [continuous_iff_continuousAt]
    intro z
    refine ContinuousAt.comp (f := fun z : ℝ × ℝ =>
      tri (Φ (z.1, z.2)) (Φ (z.1 + a, z.2 + b)) (Φ (z.1, z.2 + b)))
      (Complex.continuousAt_arg (Or.inl (cell_estimate h hM0 hM ha hb hd z.1 z.2).2.1)) ?_
    exact (continuous_tri.comp (by fun_prop : Continuous fun z : ℝ × ℝ =>
      (Φ (z.1, z.2), Φ (z.1 + a, z.2 + b), Φ (z.1, z.2 + b)))).continuousAt

theorem periodic_shift {f : ℝ → ℝ} {q : ℝ} (hf : Function.Periodic f q) (d : ℝ) :
    ∫ x in (0 : ℝ)..q, f (x + d) = ∫ x in (0 : ℝ)..q, f x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm q d,
    hf.intervalIntegral_add_eq d 0, zero_add]

theorem sum_continuous {F : ℝ → ℝ → ℝ} (hF : Continuous fun z : ℝ × ℝ => F z.1 z.2)
    (n : ℕ) (a b : ℝ) : Continuous fun z : ℝ × ℝ =>
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F (z.1 + i * a) (z.2 + j * b) := by
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact hF.comp (by fun_prop : Continuous fun z : ℝ × ℝ => (z.1 + i * a, z.2 + j * b))

theorem sum_shift {F : ℝ → ℝ → ℝ} (hF : Continuous fun z : ℝ × ℝ => F z.1 z.2) {p q : ℝ}
    (ps : ∀ t, Function.Periodic (fun s => F s t) p) (pt : ∀ s, Function.Periodic (F s) q)
    (n : ℕ) (a b : ℝ) :
    ∫ s in (0 : ℝ)..p, ∫ t in (0 : ℝ)..q,
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F (s + i * a) (t + j * b) =
      n * (n * ∫ s in (0 : ℝ)..p, ∫ t in (0 : ℝ)..q, F s t) := by
  have hinner : ∀ s, Continuous (F s) := fun s =>
    hF.comp (by fun_prop : Continuous fun t : ℝ => (s, t))
  have houter : Continuous fun s => ∫ t in (0 : ℝ)..q, F s t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 q
  have e1 : ∀ s, ∫ t in (0 : ℝ)..q,
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, F (s + i * a) (t + j * b) =
      ∑ i ∈ Finset.range n, n * ∫ t in (0 : ℝ)..q, F (s + i * a) t := by
    intro s
    rw [intervalIntegral.integral_finsetSum fun i _ => by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ fun j _ => (hinner _).comp (by fun_prop)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ => by
      refine Continuous.intervalIntegrable ?_ _ _
      exact (hinner _).comp (by fun_prop)]
    rw [Finset.sum_congr rfl fun (j : ℕ) _ => periodic_shift (pt (s + i * a)) (j * b)]
    simp
  simp only [e1]
  rw [intervalIntegral.integral_finsetSum fun i _ => by
    refine Continuous.intervalIntegrable ?_ _ _
    exact continuous_const.mul (houter.comp (by fun_prop))]
  have pouter : Function.Periodic (fun s => ∫ t in (0 : ℝ)..q, F s t) p := by
    intro s
    exact intervalIntegral.integral_congr fun t _ => ps t s
  simp only [intervalIntegral.integral_const_mul]
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => by rw [periodic_shift pouter (i * a)]]
  simp

theorem grid_sum {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M) {n : ℕ} {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 < b) (hna : (n : ℝ) * a = p) (hnb : (n : ℝ) * b = q)
    (hd : 4 * (M * (a + b)) ^ 2 ≤ 1) (s t : ℝ) :
    ∃ m : ℤ, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      cellAngle Φ a b (s + i * a) (t + j * b) = 2 * π * m := by
  let X : ℕ → ℕ → E3 := fun i j => Φ (s + i * a, t + j * b)
  have e0 : ∀ i j : ℕ, Φ (s + i * a, t + j * b) = X i j := fun i j => rfl
  have e1 : ∀ i j : ℕ, Φ (s + i * a + a, t + j * b) = X (i + 1) j := by
    intro i j
    simp only [X]
    congr 2
    push_cast
    ring
  have e2 : ∀ i j : ℕ, Φ (s + i * a, t + j * b + b) = X i (j + 1) := by
    intro i j
    simp only [X]
    congr 2
    push_cast
    ring
  have e3 : ∀ i j : ℕ, Φ (s + i * a + a, t + j * b + b) = X (i + 1) (j + 1) := by
    intro i j
    simp only [X]
    congr 2 <;>
    · push_cast
      ring
  have hc := fun i j : ℕ => cell_estimate h hM0 hM ha0 hb0 hd (s + i * a) (t + j * b)
  simp only [e0, e1, e2, e3] at hc
  simp only [cellAngle, e0, e1, e2, e3]
  have h1 : ∀ j, X n j = X 0 j := by
    intro j
    simp only [X]
    rw [hna, h.per_s]
    simp
  have h2 : ∀ i, X i n = X i 0 := by
    intro i
    simp only [X]
    rw [hnb, h.per_t]
    simp
  have h0 : ∀ i j, dot (X i j) (X i j) = 1 := by
    intro i j
    rw [← norm_sq_eq, h.unit]
    norm_num
  clear_value X
  exact grid_angle h0 h1 h2 (fun i j => (hc i j).1) (fun i j => (hc i j).2.1)

/-- The sum of the angles over the grid is a whole number of turns, the same for every position of
the grid. -/
theorem grid_const {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M) {n : ℕ} {a b : ℝ} (ha0 : 0 < a)
    (hb0 : 0 < b) (hna : (n : ℝ) * a = p) (hnb : (n : ℝ) * b = q)
    (hd : 4 * (M * (a + b)) ^ 2 ≤ 1) :
    ∃ m : ℤ, ∀ s t : ℝ, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      cellAngle Φ a b (s + i * a) (t + j * b) = 2 * π * m := by
  have hcont := continuous_cellAngle h hM0 hM ha0 hb0 hd
  have hint : ∀ s t : ℝ, ∃ m : ℤ, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      cellAngle Φ a b (s + i * a) (t + j * b) = 2 * π * m := fun s t =>
    grid_sum h hM0 hM ha0 hb0 hna hnb hd s t
  obtain ⟨m, hm⟩ := hint 0 0
  refine ⟨m, fun s t => ?_⟩
  rw [← hm]
  have hS := (sum_continuous hcont n a b).div_const (2 * π)
  have hpi : (2 * π) ≠ 0 := by positivity
  have h1 := const_of_int isPreconnected_univ hS.continuousOn (fun z _ => by
    obtain ⟨m, hm⟩ := hint z.1 z.2
    refine ⟨m, ?_⟩
    rw [hm]
    field_simp) (mem_univ (s, t)) (mem_univ (0, 0))
  exact (div_left_inj₀ hpi).mp h1

/-- The mean of the angle of a cell is a whole number of turns. -/
theorem mean_cellAngle {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q)
    {M : ℝ} (hM0 : 0 < M) (hM : ∀ z, ‖fderiv ℝ Φ z‖ ≤ M) {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha0 : 0 < a) (hb0 : 0 < b) (hna : (n : ℝ) * a = p) (hnb : (n : ℝ) * b = q)
    (hd : 4 * (M * (a + b)) ^ 2 ≤ 1) :
    ∃ m : ℤ, ∫ s in (0 : ℝ)..p, ∫ t in (0 : ℝ)..q, cellAngle Φ a b s t =
      a * b * (2 * π * m) := by
  obtain ⟨m, hm⟩ := grid_const h hM0 hM ha0 hb0 hna hnb hd
  refine ⟨m, ?_⟩
  have pt : ∀ s, Function.Periodic (cellAngle Φ a b s) q := by
    intro s t
    simp only [cellAngle]
    rw [h.per_t, h.per_t, add_right_comm t q b, h.per_t, h.per_t]
  have ps : ∀ t, Function.Periodic (fun s => cellAngle Φ a b s t) p := by
    intro t s
    simp only [cellAngle]
    rw [h.per_s, h.per_s, add_right_comm s p a, h.per_s, h.per_s]
  have I2 := sum_shift (continuous_cellAngle h hM0 hM ha0 hb0 hd) ps pt n a b
  simp only [hm, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at I2
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : (n : ℝ) * (n * ∫ s in (0 : ℝ)..p, ∫ t in (0 : ℝ)..q, cellAngle Φ a b s t) =
      n * (n * (a * b * (2 * π * m))) := by
    rw [← I2, ← hna, ← hnb]
    ring
  exact mul_left_cancel₀ hn' (mul_left_cancel₀ hn' e)

theorem continuous_area {Φ : ℝ × ℝ → E3} (h : ContDiff ℝ 1 Φ) : Continuous (area Φ) := by
  have h1 := h.continuous
  have h2 := h.continuous_fderiv one_ne_zero
  have h3 : Continuous fun z => fderiv ℝ Φ z (1, 0) := h2.clm_apply continuous_const
  have h4 : Continuous fun z => fderiv ℝ Φ z (0, 1) := h2.clm_apply continuous_const
  have h5 := continuous_triple.comp (h1.prodMk (h3.prodMk h4))
  exact h5

/-- The triple products of a small cell, divided by the area of the cell, tend to twice the area
density. -/
theorem tendsto_cellTriple {Φ : ℝ × ℝ → E3} (h : ContDiff ℝ 1 Φ) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) (ha0 : ∀ n, a n ≠ 0)
    (hb0 : ∀ n, b n ≠ 0) (s t : ℝ) :
    Tendsto (fun n => cellTriple Φ (a n) (b n) s t / (a n * b n)) atTop
      (𝓝 (2 * area Φ (s, t))) := by
  have hs : HasStrictFDerivAt Φ (fderiv ℝ Φ (s, t)) (s, t) :=
    h.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  have c0 : Tendsto (fun _ : ℕ => ((s, t) : ℝ × ℝ)) atTop (𝓝 (s, t)) := tendsto_const_nhds
  have c1 : Tendsto (fun n => ((s + a n, t) : ℝ × ℝ)) atTop (𝓝 (s, t)) := by
    have := (tendsto_const_nhds (x := s)).add ha
    rw [add_zero] at this
    exact this.prodMk_nhds tendsto_const_nhds
  have c2 : Tendsto (fun n => ((s, t + b n) : ℝ × ℝ)) atTop (𝓝 (s, t)) := by
    have := (tendsto_const_nhds (x := t)).add hb
    rw [add_zero] at this
    exact Tendsto.prodMk_nhds tendsto_const_nhds this
  have d1 := strict_slope hs c0 ha ha0 (1, 0)
  have d2 := strict_slope hs c1 hb hb0 (0, 1)
  have d3 := strict_slope hs c2 ha ha0 (1, 0)
  have d4 := strict_slope hs c0 hb hb0 (0, 1)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero] at d1 d2 d3 d4
  have k1 := (continuous_triple.tendsto _).comp
    ((tendsto_const_nhds (x := Φ (s, t))).prodMk_nhds (d1.prodMk_nhds d2))
  have k2 := (continuous_triple.tendsto _).comp
    ((tendsto_const_nhds (x := Φ (s, t))).prodMk_nhds (d3.prodMk_nhds d4))
  have k := k1.add k2
  have e : 2 * area Φ (s, t) = triple (Φ (s, t)) (fderiv ℝ Φ (s, t) (1, 0))
      (fderiv ℝ Φ (s, t) (0, 1)) + triple (Φ (s, t)) (fderiv ℝ Φ (s, t) (1, 0))
      (fderiv ℝ Φ (s, t) (0, 1)) := by
    unfold area
    ring
  rw [e]
  refine k.congr fun n => ?_
  simp only [Function.comp, triple_smul, cellTriple]
  have := ha0 n
  have := hb0 n
  field_simp

/-- **The degree is a whole number.** The signed area swept on the unit sphere by a map of a torus,
of class `C¹`, is a whole multiple of the area `4π` of the sphere. -/
theorem degree {Φ : ℝ × ℝ → E3} {p q : ℝ} (h : TorusMap Φ p q) (hp : 0 < p) (hq : 0 < q) :
    ∃ m : ℤ, ∫ s in (0 : ℝ)..p, ∫ t in (0 : ℝ)..q, area Φ (s, t) = 4 * π * m := by
  obtain ⟨M, hM0, hM⟩ := h.bounded hp hq
  let a : ℕ → ℝ := fun n => p / ((n + 1 : ℕ) : ℝ)
  let b : ℕ → ℝ := fun n => q / ((n + 1 : ℕ) : ℝ)
  have hn : ∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := fun n => by positivity
  have ha0 : ∀ n, 0 < a n := fun n => div_pos hp (hn n)
  have hb0 : ∀ n, 0 < b n := fun n => div_pos hq (hn n)
  have hinv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have ha : Tendsto a atTop (𝓝 0) := by simpa [a, div_eq_mul_inv] using hinv.const_mul p
  have hb : Tendsto b atTop (𝓝 0) := by simpa [b, div_eq_mul_inv] using hinv.const_mul q
  have hsmall : ∀ᶠ n in atTop, 4 * (M * (a n + b n)) ^ 2 ≤ 1 := by
    have : Tendsto (fun n => 4 * (M * (a n + b n)) ^ 2) atTop (𝓝 (4 * (M * (0 + 0)) ^ 2)) :=
      (((ha.add hb).const_mul M).pow 2).const_mul 4
    exact (this.eventually_lt_const (by norm_num)).mono fun n hn => hn.le
  -- the error term
  let E : ℕ → ℝ := fun n => 2 * (M * (a n + b n)) ^ 4 / (a n * b n)
  have hE : ∀ n, E n = 2 * M ^ 4 * (p + q) ^ 4 / (p * q) * (((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 := by
    intro n
    have := (hn n).ne'
    simp only [E, a, b]
    field_simp
  have hE0 : Tendsto E atTop (𝓝 0) := by
    have := (hinv.pow 2).const_mul (2 * M ^ 4 * (p + q) ^ 4 / (p * q))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    exact this.congr fun n => (hE n).symm
  have hE1 : ∀ n, E n ≤ 2 * M ^ 4 * (p + q) ^ 4 / (p * q) := by
    intro n
    rw [hE]
    refine mul_le_of_le_one_right (by positivity) ?_
    refine pow_le_one₀ (inv_nonneg.mpr (hn n).le) (inv_le_one_of_one_le₀ ?_)
    push_cast
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  -- the scaled angle
  let F : ℕ → ℝ → ℝ → ℝ := fun n s t => cellAngle Φ (a n) (b n) s t / (a n * b n)
  have hab : ∀ n, 0 < a n * b n := fun n => mul_pos (ha0 n) (hb0 n)
  have hFdiff : ∀ᶠ n in atTop, ∀ s t,
      |F n s t - cellTriple Φ (a n) (b n) s t / (a n * b n) / 4| ≤ E n := by
    filter_upwards [hsmall] with n hd s t
    have := (cell_estimate h hM0 hM (ha0 n) (hb0 n) hd s t).2.2.1
    have e : F n s t - cellTriple Φ (a n) (b n) s t / (a n * b n) / 4 =
        (cellAngle Φ (a n) (b n) s t - cellTriple Φ (a n) (b n) s t / 4) / (a n * b n) := by
      simp only [F]
      ring
    rw [e, abs_div, abs_of_pos (hab n)]
    exact div_le_div_of_nonneg_right this (hab n).le
  have hFb : ∀ᶠ n in atTop, ∀ s t,
      ‖F n s t‖ ≤ M ^ 2 + 2 * M ^ 4 * (p + q) ^ 4 / (p * q) := by
    filter_upwards [hsmall, hFdiff] with n hd hdiff s t
    have h1 := hdiff s t
    have h2 := (cell_estimate h hM0 hM (ha0 n) (hb0 n) hd s t).2.2.2
    have h3 : |cellTriple Φ (a n) (b n) s t / (a n * b n) / 4| ≤ M ^ 2 := by
      rw [abs_div, abs_div, abs_of_pos (hab n), abs_of_pos (by norm_num : (0 : ℝ) < 4),
        div_div, div_le_iff₀ (by have := hab n; positivity)]
      have := hab n
      nlinarith [mul_pos (pow_pos hM0 2) this]
    have h4 := hE1 n
    rw [Real.norm_eq_abs]
    calc |F n s t| = |(F n s t - cellTriple Φ (a n) (b n) s t / (a n * b n) / 4) +
          cellTriple Φ (a n) (b n) s t / (a n * b n) / 4| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have hFlim : ∀ s t, Tendsto (fun n => F n s t) atTop (𝓝 (area Φ (s, t) / 2)) := by
    intro s t
    have h1 := (tendsto_cellTriple h.smooth ha hb (fun n => (ha0 n).ne') (fun n => (hb0 n).ne')
      s t).div_const 4
    have h2 : Tendsto (fun n => F n s t - cellTriple Φ (a n) (b n) s t / (a n * b n) / 4) atTop
        (𝓝 0) :=
      squeeze_zero_norm' (hFdiff.mono fun n hn => hn s t) hE0
    have h3 := h2.add h1
    simp only [sub_add_cancel] at h3
    convert h3 using 2
    ring
  have hFc : ∀ᶠ n in atTop, Continuous fun z : ℝ × ℝ => F n z.1 z.2 := by
    filter_upwards [hsmall] with n hd
    exact (continuous_cellAngle h hM0 hM (ha0 n) (hb0 n) hd).div_const _
  set C := M ^ 2 + 2 * M ^ 4 * (p + q) ^ 4 / (p * q) with hC
  have hin : ∀ s, Tendsto (fun n => ∫ t in (0 : ℝ)..q, F n s t) atTop
      (𝓝 (∫ t in (0 : ℝ)..q, area Φ (s, t) / 2)) := by
    intro s
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hFc] with n hc
      exact (hc.comp (by fun_prop : Continuous fun t : ℝ => (s, t))).aestronglyMeasurable
    · filter_upwards [hFb] with n hb
      exact ae_of_all _ fun t _ => hb s t
    · exact ae_of_all _ fun t _ => hFlim s t
  have hout : Tendsto (fun n => ∫ s in (0 : ℝ)..p, ∫ t in (0 : ℝ)..q, F n s t) atTop
      (𝓝 (∫ s in (0 : ℝ)..p, ∫ t in (0 : ℝ)..q, area Φ (s, t) / 2)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C * |q - 0|)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hFc] with n hc
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hc 0 q).aestronglyMeasurable
    · filter_upwards [hFb] with n hb
      exact ae_of_all _ fun s _ =>
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hb s t
    · exact ae_of_all _ fun s _ => hin s
  -- the values are whole numbers of turns
  have hval : ∀ᶠ n in atTop, (∫ s in (0 : ℝ)..p, ∫ t in (0 : ℝ)..q, F n s t) / (2 * π) ∈
      range ((↑) : ℤ → ℝ) := by
    filter_upwards [hsmall] with n hd
    obtain ⟨m, hm⟩ := mean_cellAngle h hM0 hM (Nat.succ_pos n) (ha0 n) (hb0 n)
      (by simp only [a]; field_simp) (by simp only [b]; field_simp) hd
    refine ⟨m, ?_⟩
    simp only [F, intervalIntegral.integral_div]
    rw [hm]
    have := (ha0 n).ne'
    have := (hb0 n).ne'
    field_simp
  have hmem := Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto
    (hout.div_const (2 * π)) hval
  obtain ⟨m, hm⟩ := hmem
  refine ⟨m, ?_⟩
  simp only [intervalIntegral.integral_div] at hm
  rw [hm]
  field_simp
  norm_num

/-! ## 5. Gauss's integral of two closed curves -/

/-- A closed curve of class `C¹` with the period `p`. -/
structure Loop (γ : ℝ → E3) (p : ℝ) : Prop where
  smooth : ContDiff ℝ 1 γ
  closed : ∀ s, γ (s + p) = γ s

/-- Gauss's integrand `(γ₁ - γ₂) · (γ₁' × γ₂') / |γ₁ - γ₂|³`. -/
noncomputable def gauss (γ₁ γ₂ : ℝ → E3) (s t : ℝ) : ℝ :=
  triple (γ₁ s - γ₂ t) (deriv γ₁ s) (deriv γ₂ t) / ‖γ₁ s - γ₂ t‖ ^ 3

/-- The linking number, by Gauss's double integral. -/
noncomputable def Lk (γ₁ γ₂ : ℝ → E3) (p q : ℝ) : ℝ :=
  1 / (4 * π) * ∫ s in (0 : ℝ)..p, ∫ t in (0 : ℝ)..q, gauss γ₁ γ₂ s t

/-- Gauss's map: the direction from the point of the first curve to the point of the second. -/
noncomputable def gaussMap (γ₁ γ₂ : ℝ → E3) (z : ℝ × ℝ) : E3 :=
  ‖γ₂ z.2 - γ₁ z.1‖⁻¹ • (γ₂ z.2 - γ₁ z.1)

/-- The area density of a direction field `R/|R|`. -/
theorem area_normalize {R : ℝ × ℝ → E3} (hR : ContDiff ℝ 1 R) (h0 : ∀ z, R z ≠ 0) (z : ℝ × ℝ) :
    area (fun z => ‖R z‖⁻¹ • R z) z =
      triple (R z) (fderiv ℝ R z (1, 0)) (fderiv ℝ R z (0, 1)) / ‖R z‖ ^ 3 := by
  have hg : ContDiff ℝ 1 fun z => ‖R z‖⁻¹ :=
    (hR.norm ℝ h0).inv fun z => norm_ne_zero_iff.mpr (h0 z)
  have d1 := ((hg.differentiable one_ne_zero) z).hasFDerivAt
  have d2 := ((hR.differentiable one_ne_zero) z).hasFDerivAt
  have d3 := (d1.smul d2).fderiv
  have e : (fun z => ‖R z‖⁻¹ • R z) = (fun z => ‖R z‖⁻¹) • R := rfl
  unfold area
  rw [e, d3]
  have hn : ‖R z‖ ≠ 0 := norm_ne_zero_iff.mpr (h0 z)
  generalize fderiv ℝ (fun z => ‖R z‖⁻¹) z = g'
  generalize fderiv ℝ R z = R'
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.smul_apply']
  generalize ‖R z‖ = r at *
  generalize R' (1, 0) = A
  generalize R' (0, 1) = B
  generalize R z = C
  generalize g' (1, 0) = α
  generalize g' (0, 1) = β
  simp only [triple, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem hasFDerivAt_chord {γ₁ γ₂ : ℝ → E3} (h₁ : ContDiff ℝ 1 γ₁) (h₂ : ContDiff ℝ 1 γ₂)
    (z : ℝ × ℝ) :
    fderiv ℝ (fun z : ℝ × ℝ => γ₂ z.2 - γ₁ z.1) z (1, 0) = -deriv γ₁ z.1 ∧
    fderiv ℝ (fun z : ℝ × ℝ => γ₂ z.2 - γ₁ z.1) z (0, 1) = deriv γ₂ z.2 := by
  have d1 : HasDerivAt γ₁ (deriv γ₁ z.1) z.1 :=
    ((h₁.differentiable one_ne_zero) z.1).hasDerivAt
  have d2 : HasDerivAt γ₂ (deriv γ₂ z.2) z.2 :=
    ((h₂.differentiable one_ne_zero) z.2).hasDerivAt
  have e1 := d1.hasFDerivAt.comp z (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have e2 := d2.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have e3 := (e2.sub e1).fderiv
  have e4 : (γ₂ ∘ Prod.snd - γ₁ ∘ Prod.fst : ℝ × ℝ → E3) =
      fun z : ℝ × ℝ => γ₂ z.2 - γ₁ z.1 := rfl
  rw [e4] at e3
  rw [e3]
  constructor <;> simp

theorem contDiff_chord {γ₁ γ₂ : ℝ → E3} (h₁ : ContDiff ℝ 1 γ₁) (h₂ : ContDiff ℝ 1 γ₂) :
    ContDiff ℝ 1 fun z : ℝ × ℝ => γ₂ z.2 - γ₁ z.1 :=
  (h₂.comp contDiff_snd).sub (h₁.comp contDiff_fst)

/-- **Gauss's integrand is an area.** It is the signed area that Gauss's map gives to the small
rectangle `ds dt` on the unit sphere. -/
theorem area_gaussMap {γ₁ γ₂ : ℝ → E3} (h₁ : ContDiff ℝ 1 γ₁) (h₂ : ContDiff ℝ 1 γ₂)
    (h : ∀ s t, γ₁ s ≠ γ₂ t) (s t : ℝ) :
    area (gaussMap γ₁ γ₂) (s, t) = gauss γ₁ γ₂ s t := by
  have h0 : ∀ z : ℝ × ℝ, γ₂ z.2 - γ₁ z.1 ≠ 0 := fun z =>
    sub_ne_zero.mpr (h z.1 z.2).symm
  have := area_normalize (contDiff_chord h₁ h₂) h0 (s, t)
  obtain ⟨e1, e2⟩ := hasFDerivAt_chord h₁ h₂ (s, t)
  rw [e1, e2] at this
  change area (fun z : ℝ × ℝ => ‖γ₂ z.2 - γ₁ z.1‖⁻¹ • (γ₂ z.2 - γ₁ z.1)) (s, t) = _
  rw [this, gauss, norm_sub_rev]
  congr 1
  simp only [triple, PiLp.sub_apply, PiLp.neg_apply]
  ring

theorem torusMap_gauss {γ₁ γ₂ : ℝ → E3} {p q : ℝ} (h₁ : Loop γ₁ p) (h₂ : Loop γ₂ q)
    (h : ∀ s t, γ₁ s ≠ γ₂ t) : TorusMap (gaussMap γ₁ γ₂) p q := by
  have h0 : ∀ z : ℝ × ℝ, γ₂ z.2 - γ₁ z.1 ≠ 0 := fun z =>
    sub_ne_zero.mpr (h z.1 z.2).symm
  have hR := contDiff_chord h₁.smooth h₂.smooth
  refine ⟨((hR.norm ℝ h0).inv fun z => norm_ne_zero_iff.mpr (h0 z)).smul hR, fun z => ?_,
    fun s t => ?_, fun s t => ?_⟩
  · rw [gaussMap, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h0 z))]
  · simp only [gaussMap, h₁.closed]
  · simp only [gaussMap, h₂.closed]

/-- **The linking number is a whole number**: Gauss's integral of two closed curves of class `C¹`
that do not meet, divided by `4π`. -/
theorem linking_integer {γ₁ γ₂ : ℝ → E3} {p q : ℝ} (h₁ : Loop γ₁ p) (h₂ : Loop γ₂ q)
    (h : ∀ s t, γ₁ s ≠ γ₂ t) (hp : 0 < p) (hq : 0 < q) : ∃ m : ℤ, Lk γ₁ γ₂ p q = m := by
  obtain ⟨m, hm⟩ := degree (torusMap_gauss h₁ h₂ h) hp hq
  refine ⟨m, ?_⟩
  simp only [area_gaussMap h₁.smooth h₂.smooth h] at hm
  rw [Lk, hm]
  field_simp

/-- Gauss's integral depends continuously on a parameter. -/
theorem continuous_Lk {T : Type*} [TopologicalSpace T] {c₁ c₂ : T → ℝ → E3}
    (h1 : Continuous fun z : T × ℝ => c₁ z.1 z.2)
    (h1' : Continuous fun z : T × ℝ => deriv (c₁ z.1) z.2)
    (h2 : Continuous fun z : T × ℝ => c₂ z.1 z.2)
    (h2' : Continuous fun z : T × ℝ => deriv (c₂ z.1) z.2)
    (h : ∀ u s t, c₁ u s ≠ c₂ u t) (p q : ℝ) :
    Continuous fun u => Lk (c₁ u) (c₂ u) p q := by
  have hg : Continuous fun z : (T × ℝ) × ℝ => gauss (c₁ z.1.1) (c₂ z.1.1) z.1.2 z.2 := by
    unfold gauss
    have a1 : Continuous fun z : (T × ℝ) × ℝ => c₁ z.1.1 z.1.2 := h1.comp continuous_fst
    have a2 : Continuous fun z : (T × ℝ) × ℝ => c₂ z.1.1 z.2 :=
      h2.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have a3 : Continuous fun z : (T × ℝ) × ℝ => deriv (c₁ z.1.1) z.1.2 := h1'.comp continuous_fst
    have a4 : Continuous fun z : (T × ℝ) × ℝ => deriv (c₂ z.1.1) z.2 :=
      h2'.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have a5 := continuous_triple.comp ((a1.sub a2).prodMk (a3.prodMk a4))
    refine a5.div ((a1.sub a2).norm.pow 3) fun z => ?_
    exact pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h _ _ _)))
  have hin : Continuous fun z : T × ℝ => ∫ t in (0 : ℝ)..q, gauss (c₁ z.1) (c₂ z.1) z.2 t :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg 0 q
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hin 0 p)

/-- **The linking number survives every deformation.** While two closed curves move, bend and
stretch without meeting each other, Gauss's integral changes continuously and stays a whole number,
so it does not change at all. -/
theorem linking_deform {c₁ c₂ : ℝ → ℝ → E3} {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (h1 : Continuous fun z : ℝ × ℝ => c₁ z.1 z.2)
    (h1' : Continuous fun z : ℝ × ℝ => deriv (c₁ z.1) z.2)
    (h2 : Continuous fun z : ℝ × ℝ => c₂ z.1 z.2)
    (h2' : Continuous fun z : ℝ × ℝ => deriv (c₂ z.1) z.2)
    (l1 : ∀ u, Loop (c₁ u) p) (l2 : ∀ u, Loop (c₂ u) q)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, c₁ u s ≠ c₂ u t) :
    Lk (c₁ 0) (c₂ 0) p q = Lk (c₁ 1) (c₂ 1) p q := by
  let r : ℝ → ℝ := fun u => max 0 (min u 1)
  have hr : Continuous r := by fun_prop
  have hr1 : ∀ u, r u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  have hpair : Continuous fun z : ℝ × ℝ => (r z.1, z.2) := by fun_prop
  have hc := continuous_Lk (c₁ := fun u => c₁ (r u)) (c₂ := fun u => c₂ (r u))
    (h1.comp hpair) (h1'.comp hpair) (h2.comp hpair) (h2'.comp hpair)
    (fun u => h (r u) (hr1 u)) p q
  have := const_of_int isPreconnected_univ hc.continuousOn
    (fun u _ => linking_integer (l1 (r u)) (l2 (r u)) (h (r u) (hr1 u)) hp hq)
    (mem_univ 0) (mem_univ 1)
  simpa [r] using this

/-- Gauss's integral does not see which curve comes first, and running one of the curves backwards
changes its sign. -/
theorem linking_reverse (γ₁ γ₂ : ℝ → E3) (p q : ℝ) (h₂ : ∀ t, γ₂ (t + q) = γ₂ t) :
    Lk γ₁ (fun t => γ₂ (-t)) p q = -Lk γ₁ γ₂ p q := by
  have e : ∀ s t, gauss γ₁ (fun t => γ₂ (-t)) s t = -gauss γ₁ γ₂ s (-t) := by
    intro s t
    simp only [gauss, deriv_comp_neg (f := γ₂) t]
    rw [← neg_div]
    congr 1
    simp only [triple, PiLp.sub_apply, PiLp.neg_apply]
    ring
  have hper : ∀ s, Function.Periodic (gauss γ₁ γ₂ s) q := by
    intro s t
    have hd : deriv γ₂ (t + q) = deriv γ₂ t := by
      have := deriv_comp_add_const γ₂ q t
      rw [show (fun x => γ₂ (x + q)) = γ₂ from funext h₂] at this
      exact this.symm
    simp only [gauss, h₂, hd]
  have e2 : ∀ s, ∫ t in (0 : ℝ)..q, gauss γ₁ (fun t => γ₂ (-t)) s t =
      -∫ t in (0 : ℝ)..q, gauss γ₁ γ₂ s t := by
    intro s
    simp only [e, intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_comp_neg fun t => gauss γ₁ γ₂ s t]
    have := (hper s).intervalIntegral_add_eq (-q) 0
    rw [neg_add_cancel, zero_add] at this
    rw [neg_zero, this]
  simp only [Lk, e2, intervalIntegral.integral_neg]
  ring

/-- The linking number does not depend on the order of the two curves. -/
theorem linking_symm {γ₁ γ₂ : ℝ → E3} {p q : ℝ} (h₁ : ContDiff ℝ 1 γ₁) (h₂ : ContDiff ℝ 1 γ₂)
    (h : ∀ s t, γ₁ s ≠ γ₂ t) : Lk γ₂ γ₁ q p = Lk γ₁ γ₂ p q := by
  have hc : Continuous fun z : ℝ × ℝ => gauss γ₁ γ₂ z.1 z.2 := by
    have a5 := continuous_triple.comp (((h₁.continuous.comp continuous_fst).sub
      (h₂.continuous.comp continuous_snd)).prodMk
      (((h₁.continuous_deriv le_rfl).comp continuous_fst).prodMk
        ((h₂.continuous_deriv le_rfl).comp continuous_snd)))
    exact a5.div (((h₁.continuous.comp continuous_fst).sub
      (h₂.continuous.comp continuous_snd)).norm.pow 3) fun z =>
      pow_ne_zero 3 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h _ _)))
  have e : ∀ s t, gauss γ₂ γ₁ t s = gauss γ₁ γ₂ s t := by
    intro s t
    rw [gauss, gauss, norm_sub_rev]
    congr 1
    simp only [triple, PiLp.sub_apply]
    ring
  rw [Lk, Lk, intervalIntegral_intervalIntegral_swap (F := gauss γ₁ γ₂)]
  · simp only [e]
  · exact (hc.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

end Linking
