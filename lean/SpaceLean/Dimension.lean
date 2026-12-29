import Mathlib

/-!
# Dimension, and a curve that fills a square (lessons `fractals` and `mapping_sphere_s2`)

* **Similarity dimension.** A figure made of `N` copies of itself, each scaled by `r`, has the
  dimension `s` that solves Moran's equation `N r^s = 1`: `simDim N r = log N / log (1/r)`.
  The segment, the square and the cube come out as `1`, `2`, `3`; Cantor's set, Koch's curve and
  Sierpiński's triangle lie strictly between two whole numbers.
* **Lengths and areas.** The length `(4/3)^n` of Koch's curve grows without bound, the length
  `(2/3)^n` left of Cantor's set and the area `(3/4)^n` left of Sierpiński's triangle tend to zero,
  and Koch's snowflake encloses `8/5` of its first triangle.
* **A Hölder map raises the dimension at most by the factor `1/α`** (Mathlib's
  `HolderOnWith.dimH_image_le`, for the Hausdorff dimension `dimH`). Hence a curve that covers an
  open piece of the plane cannot be Hölder with an exponent above `1/2`
  (`holder_exponent_le_half`).
* **The Hilbert curve on a grid.** `hilbert n d` is the cell with the index `d` on the curve of
  order `n`, by the routine of lesson `mapping_sphere_s2`. The kernel checks, for the orders up to three, that
  consecutive cells share a side, that no cell is visited twice, and that
  `|cell i - cell j|² ≤ 6 |i - j|`.

The limit curve, its continuity and the best constant `√6` are cited in lesson `mapping_sphere_s2`, not formalized.
-/

open Real Set Filter
open scoped NNReal ENNReal Topology

namespace Dimension

/-! ## Similarity dimension -/

/-- The similarity dimension of a figure made of `N` copies of itself scaled by `r`. -/
noncomputable def simDim (N : ℕ) (r : ℝ) : ℝ := Real.log N / Real.log (1 / r)

/-- **Moran's equation.** The similarity dimension is the exponent `s` with `N r^s = 1`. -/
theorem moran {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    (N : ℝ) * r ^ simDim N r = 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : Real.log r < 0 := Real.log_neg hr hr1
  have h1 : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have hne : Real.log r ≠ 0 := hlog.ne
  have h2 : Real.log r * simDim N r = -Real.log N := by
    unfold simDim
    rw [h1]
    field_simp
  rw [Real.rpow_def_of_pos hr, h2, Real.exp_neg, Real.exp_log hN']
  field_simp

/-- It is the only such exponent. -/
theorem moran_unique {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {t : ℝ}
    (h : (N : ℝ) * r ^ t = 1) : t = simDim N r := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : Real.log r < 0 := Real.log_neg hr hr1
  have h1 : Real.log (1 / r) = -Real.log r := by rw [one_div, Real.log_inv]
  have h3 : Real.log ((N : ℝ) * r ^ t) = 0 := by rw [h, Real.log_one]
  rw [Real.log_mul hN'.ne' (Real.rpow_pos_of_pos hr t).ne', Real.log_rpow hr] at h3
  unfold simDim
  rw [h1, eq_div_iff (neg_ne_zero.mpr hlog.ne)]
  linarith

/-- A segment is two halves of itself: dimension one. -/
theorem simDim_segment : simDim 2 (1 / 2) = 1 := by
  unfold simDim
  have h : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  simp [h]

/-- A square is four copies of itself at the scale one half: dimension two. The Hilbert curve is
made of four copies of itself at the same scale. -/
theorem simDim_square : simDim 4 (1 / 2) = 2 := by
  unfold simDim
  have h : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  simp only [Nat.cast_ofNat, one_div, inv_inv, h4]
  field_simp

/-- A cube is eight copies of itself at the scale one half: dimension three. -/
theorem simDim_cube : simDim 8 (1 / 2) = 3 := by
  unfold simDim
  have h : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    norm_num
  simp only [Nat.cast_ofNat, one_div, inv_inv, h8]
  field_simp

/-- For `1 < N < 1/r` the dimension lies strictly between zero and one, and for
`1/r < N < 1/r²` strictly between one and two. -/
theorem simDim_lt_one {N : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (h : (N : ℝ) < 1 / r)
    (hN : 0 < N) : simDim N r < 1 := by
  unfold simDim
  have hpos : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)
  rw [div_lt_one hpos]
  exact Real.log_lt_log (by exact_mod_cast hN) h

theorem one_lt_simDim {N : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (h : 1 / r < (N : ℝ)) :
    1 < simDim N r := by
  unfold simDim
  have hpos : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)
  rw [one_lt_div hpos]
  exact Real.log_lt_log (by positivity) h

theorem simDim_lt_two {N : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (h : (N : ℝ) < (1 / r) ^ 2)
    (hN : 0 < N) : simDim N r < 2 := by
  unfold simDim
  have hpos : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)
  rw [div_lt_iff₀ hpos]
  have := Real.log_lt_log (by exact_mod_cast hN) h
  rw [Real.log_pow] at this
  push_cast at this
  linarith

/-- Cantor's set: two copies at the scale `1/3`, dimension `log 2 / log 3` between `0` and `1`. -/
theorem cantor_dim :
    simDim 2 (1 / 3) = Real.log 2 / Real.log 3 ∧
    0 < simDim 2 (1 / 3) ∧ simDim 2 (1 / 3) < 1 := by
  refine ⟨by simp [simDim], ?_, simDim_lt_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
  unfold simDim
  apply div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

/-- Koch's curve: four copies at the scale `1/3`, dimension `log 4 / log 3` between `1` and `2`. -/
theorem koch_dim :
    simDim 4 (1 / 3) = Real.log 4 / Real.log 3 ∧
    1 < simDim 4 (1 / 3) ∧ simDim 4 (1 / 3) < 2 :=
  ⟨by simp [simDim], one_lt_simDim (by norm_num) (by norm_num) (by norm_num),
    simDim_lt_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Sierpiński's triangle: three copies at the scale `1/2`, dimension `log 3 / log 2` between `1`
and `2`. -/
theorem sierpinski_dim :
    simDim 3 (1 / 2) = Real.log 3 / Real.log 2 ∧ 1 < simDim 3 (1 / 2) ∧ simDim 3 (1 / 2) < 2 :=
  ⟨by simp [simDim], one_lt_simDim (by norm_num) (by norm_num) (by norm_num),
    simDim_lt_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-! ## Lengths and areas -/

/-- The length of Koch's curve after `n` steps, `(4/3)^n`, grows without bound. -/
theorem koch_length : Tendsto (fun n : ℕ => ((4 : ℝ) / 3) ^ n) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

/-- The total length of the `2^n` intervals left of Cantor's set after `n` steps tends to zero. -/
theorem cantor_length : Tendsto (fun n : ℕ => ((2 : ℝ) / 3) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- The area left of Sierpiński's triangle after `n` steps tends to zero. -/
theorem sierpinski_area : Tendsto (fun n : ℕ => ((3 : ℝ) / 4) ^ n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

/-- **Koch's snowflake.** Step `k + 1` adds `3·4^k` triangles of the area `9^{-(k+1)}`: in units
of the first triangle the added areas `(1/3)(4/9)^k` sum to `3/5`, so the snowflake has the area
`8/5`. -/
theorem snowflake_area :
    HasSum (fun k : ℕ => (1 / 3 : ℝ) * (4 / 9) ^ k) (3 / 5) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num)).mul_left
    (1 / 3 : ℝ)
  convert h using 1
  norm_num

/-! ## A Hölder map raises the dimension at most by the factor `1/α` -/

/-- **Mathlib's theorem**, for the Hausdorff dimension: if `f` is Hölder with the exponent `r > 0`
on `s`, then `dimH (f '' s) ≤ dimH s / r`. -/
theorem holder_dim_le {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {C r : ℝ≥0} {f : X → Y} {s : Set X} (h : HolderOnWith C r f s)
    (hr : 0 < r) : dimH (f '' s) ≤ dimH s / r :=
  h.dimH_image_le hr

/-- The segment `[0, 1]` has the dimension at most one. -/
theorem dimH_Icc_le_one : dimH (Icc (0 : ℝ) 1) ≤ 1 :=
  (dimH_mono (subset_univ _)).trans Real.dimH_univ.le

/-- **No curve fills a piece of the plane faster than with the exponent one half.** If a map of
the segment `[0, 1]` to the plane is Hölder with the exponent `r` and its image contains an open
set, then `r ≤ 1/2`. -/
theorem holder_exponent_le_half {C r : ℝ≥0} {f : ℝ → ℝ × ℝ}
    (h : HolderOnWith C r f (Icc 0 1)) (hr : 0 < r)
    (hfill : (interior (f '' Icc 0 1)).Nonempty) : (r : ℝ) ≤ 1 / 2 := by
  have h2 : dimH (f '' Icc 0 1) = 2 := by
    rw [Real.dimH_of_nonempty_interior hfill]
    simp
  have h3 : (2 : ℝ≥0∞) ≤ 1 / (r : ℝ≥0∞) := by
    calc (2 : ℝ≥0∞) = dimH (f '' Icc 0 1) := h2.symm
      _ ≤ dimH (Icc (0 : ℝ) 1) / r := h.dimH_image_le hr
      _ ≤ 1 / (r : ℝ≥0∞) := ENNReal.div_le_div_right dimH_Icc_le_one _
  have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hr0) (Or.inl ENNReal.coe_ne_top)] at h3
  have h4 : (2 : ℝ≥0) * r ≤ 1 := by exact_mod_cast h3
  have h5 : (2 : ℝ) * r ≤ 1 := by exact_mod_cast h4
  linarith

/-! ## The Hilbert curve on a grid -/

/-- One pass of the routine of lesson `mapping_sphere_s2`: the two lowest bits of `d` choose a quarter `(rx, ry)`;
the block of side `s` built so far is reflected in the diagonal (quarter `(0, 0)`) or in the
anti-diagonal (quarter `(1, 0)`) and shifted into its quarter. -/
def step (s d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  let rx := d / 2 % 2
  let ry := (d + rx) % 2
  let q : ℕ × ℕ :=
    if ry = 0 then (if rx = 1 then (s - 1 - p.2, s - 1 - p.1) else (p.2, p.1)) else p
  (q.1 + s * rx, q.2 + s * ry)

/-- `k` passes, starting from the block of side `s`. -/
def passes : ℕ → ℕ → ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, _, _, p => p
  | k + 1, s, d, p => passes k (2 * s) (d / 4) (step s d p)

/-- The cell with the index `d` on the Hilbert curve of order `n`. -/
def hilbert (n d : ℕ) : ℕ × ℕ := passes n 1 d (0, 0)

/-- The squared distance of two cells. -/
def sqDist (p q : ℕ × ℕ) : ℕ :=
  (max p.1 q.1 - min p.1 q.1) ^ 2 + (max p.2 q.2 - min p.2 q.2) ^ 2

/-- The curve of order two visits the sixteen cells in the order of the table of lesson `mapping_sphere_s2`. -/
theorem hilbert_order_two :
    (List.range 16).map (hilbert 2)
      = [(0, 0), (1, 0), (1, 1), (0, 1), (0, 2), (0, 3), (1, 3), (1, 2),
         (2, 2), (2, 3), (3, 3), (3, 2), (3, 1), (2, 1), (2, 0), (3, 0)] := by
  decide

/-- **Consecutive cells share a side**, on the curves of the orders one, two and three. -/
theorem hilbert_adjacent :
    (∀ d < 3, sqDist (hilbert 1 d) (hilbert 1 (d + 1)) = 1)
      ∧ (∀ d < 15, sqDist (hilbert 2 d) (hilbert 2 (d + 1)) = 1)
      ∧ (∀ d < 63, sqDist (hilbert 3 d) (hilbert 3 (d + 1)) = 1) := by
  decide

/-- **No cell is visited twice**, and all the `64` cells of the order three are visited. -/
theorem hilbert_bijective :
    ((List.range 64).map (hilbert 3)).Nodup
      ∧ ∀ d < 64, (hilbert 3 d).1 < 8 ∧ (hilbert 3 d).2 < 8 := by
  decide

set_option maxRecDepth 100000 in
/-- **Close on the curve, close on the grid.** On the curve of order three, cells whose indices
differ by `k` lie at the squared distance at most `6k`. -/
theorem hilbert_local :
    ∀ i < 64, ∀ j < 64, sqDist (hilbert 3 i) (hilbert 3 j)
      ≤ 6 * (max i j - min i j) := by
  decide

/-- The order of Morton (Z-order) for comparison: the cells `7` and `8` of the `4 × 4` grid,
`(3, 1)` and `(0, 2)`, lie three columns apart. -/
theorem morton_jump : sqDist (3, 1) (0, 2) = 10 := by
  decide

end Dimension
