import SpaceLean.Dimension

/-!
# The Hilbert curve (lesson `mapping_sphere_s2`, §3)

The plane is `ℂ`, the square is `[0, 1] × [0, 1]`. The next order of the construction consists of
four half-size copies of the motion before it, a quarter of the time for each (`next`); the limit
is `curve`.

* `motion_curve`, `holder`: one step of the construction keeps `|H(t)|² ≤ 3 t` and `|1 - H(t)|² ≤
  3 (1 - t)`, and with them `|H(s) - H(t)|² ≤ 6 |s - t|`. The constant `√6` is the best possible
  (`best_constant`).
* `curve_onto`, `curve_interval`, `hilbert_bijective`, `adjacent`, `grid_local`: the curve fills
  the square, and at every order the interval number `k` of the time goes onto the cell number `k`
  of the standard algorithm (`Dimension.hilbert`), which visits every cell exactly once, through
  common sides.
* `polygon_tendsto`: the polygons through the centres of the cells converge to the curve
  uniformly.
* `length_infinite`, `nowhere_differentiable`, `not_injective`, `centre_three_times`.
* `fair_visitor`, `integral_curve`: the time spent in a set is its area, so an integral over the
  square is an integral over `[0, 1]`.
-/

open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace HilbertCurve

/-! ## The construction -/

/-- The unit square of the plane. -/
def square : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1

/-- **The four half-size copies** (§3.A), in the order of the visit: bottom-left, reflected in the
diagonal; top-left; top-right; bottom-right, reflected in the anti-diagonal. -/
noncomputable def quarter : ℕ → ℂ → ℂ
  | 0, z => ⟨z.im / 2, z.re / 2⟩
  | 1, z => ⟨z.re / 2, (z.im + 1) / 2⟩
  | 2, z => ⟨(z.re + 1) / 2, (z.im + 1) / 2⟩
  | _, z => ⟨(2 - z.im) / 2, (1 - z.re) / 2⟩

/-- **The next order** (§3.A): four copies of the motion `h`, a quarter of the time for each. -/
noncomputable def next (h : ℝ → ℂ) (t : ℝ) : ℂ :=
  if t ≤ 1 / 4 then quarter 0 (h (4 * t))
  else if t ≤ 1 / 2 then quarter 1 (h (4 * t - 1))
  else if t ≤ 3 / 4 then quarter 2 (h (4 * t - 2))
  else quarter 3 (h (4 * t - 3))

/-- The motions that start with the lower side of the square, order after order. -/
noncomputable def approx : ℕ → ℝ → ℂ
  | 0, t => t
  | n + 1, t => next (approx n) t

/-- What all these motions have in common: they lead from the corner `0` to the corner `1` inside
the square, and the squared distance grows at most three times as fast as the time from either
end, and at most six times as fast between any two moments. -/
structure Motion (h : ℝ → ℂ) : Prop where
  start : h 0 = 0
  stop : h 1 = 1
  inside : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ square
  fromStart : ∀ t ∈ Icc (0 : ℝ) 1, normSq (h t) ≤ 3 * t
  toEnd : ∀ t ∈ Icc (0 : ℝ) 1, normSq (1 - h t) ≤ 3 * (1 - t)
  locality : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t → normSq (h t - h s) ≤ 6 * (t - s)

private lemma mem_square {z : ℂ} :
    z ∈ square ↔ (0 ≤ z.re ∧ z.re ≤ 1) ∧ (0 ≤ z.im ∧ z.im ≤ 1) := by
  simp [square, mem_reProdIm]

/-- The copy number `q` runs through the quarter number `q` in the quarter number `q` of the time.
-/
private lemma next_add {h : ℝ → ℂ} (h0 : h 0 = 0) (h1 : h 1 = 1) {q : ℕ} (hq : q < 4) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : next h ((q + s) / 4) = quarter q (h s) := by
  obtain ⟨hs0, hs1⟩ := hs
  interval_cases q
  · have e : 4 * (((0 : ℕ) + s) / 4) = s := by push_cast; ring
    rw [next, ite_eq_left (by push_cast; linarith), e]
  · rcases hs0.eq_or_lt with rfl | hs0
    · have e : 4 * (((1 : ℕ) + (0 : ℝ)) / 4) = 1 := by push_cast; ring
      rw [next, ite_eq_left (by push_cast; linarith), e, h0, h1]
      apply Complex.ext <;> simp [quarter]
    · have e : 4 * (((1 : ℕ) + s) / 4) - 1 = s := by push_cast; ring
      rw [next, ite_eq_right (by push_cast; linarith), ite_eq_left (by push_cast; linarith), e]
  · rcases hs0.eq_or_lt with rfl | hs0
    · have e : 4 * (((2 : ℕ) + (0 : ℝ)) / 4) - 1 = 1 := by push_cast; ring
      rw [next, ite_eq_right (by push_cast; linarith), ite_eq_left (by push_cast; linarith), e,
        h0, h1]
      apply Complex.ext <;> simp [quarter]
    · have e : 4 * (((2 : ℕ) + s) / 4) - 2 = s := by push_cast; ring
      rw [next, ite_eq_right (by push_cast; linarith), ite_eq_right (by push_cast; linarith),
        ite_eq_left (by push_cast; linarith), e]
  · rcases hs0.eq_or_lt with rfl | hs0
    · have e : 4 * (((3 : ℕ) + (0 : ℝ)) / 4) - 2 = 1 := by push_cast; ring
      rw [next, ite_eq_right (by push_cast; linarith), ite_eq_right (by push_cast; linarith),
        ite_eq_left (by push_cast; linarith), e, h0, h1]
      apply Complex.ext <;> simp [quarter]
    · have e : 4 * (((3 : ℕ) + s) / 4) - 3 = s := by push_cast; ring
      rw [next, ite_eq_right (by push_cast; linarith), ite_eq_right (by push_cast; linarith),
        ite_eq_right (by push_cast; linarith), e]

/-- Every moment lies in one of the four quarters of the time. -/
private lemma split {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ q : ℕ, q < 4 ∧ ∃ s ∈ Icc (0 : ℝ) 1, t = (q + s) / 4 := by
  obtain ⟨h0, h1⟩ := ht
  rcases le_total t (1 / 4) with h | h
  · exact ⟨0, by norm_num, 4 * t, ⟨by linarith, by linarith⟩, by push_cast; ring⟩
  rcases le_total t (1 / 2) with h' | h'
  · exact ⟨1, by norm_num, 4 * t - 1, ⟨by linarith, by linarith⟩, by push_cast; ring⟩
  rcases le_total t (3 / 4) with h'' | h''
  · exact ⟨2, by norm_num, 4 * t - 2, ⟨by linarith, by linarith⟩, by push_cast; ring⟩
  · exact ⟨3, by norm_num, 4 * t - 3, ⟨by linarith, by linarith⟩, by push_cast; ring⟩

private lemma normSq_sub_self (z : ℂ) : normSq (z - z) = 0 := by simp

/-- **One step keeps everything** (the proof of the constant `√6`). In one quarter both sides of
an estimate shrink four times. Two moments in neighbouring quarters are joined through the corner
between them, and `|a + b|² ≤ 2|a|² + 2|b|²` doubles the constant `3`. Two moments farther apart
have a whole quarter of the time between them. -/
theorem Motion.next {h : ℝ → ℂ} (H : Motion h) : Motion (next h) := by
  have key : ∀ q : ℕ, q < 4 → ∀ s ∈ Icc (0 : ℝ) 1,
      HilbertCurve.next h ((q + s) / 4) = quarter q (h s) :=
    fun q hq s hs => next_add H.start H.stop hq hs
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := key 0 (by norm_num) 0 zero
    rw [H.start] at this
    simp only [Nat.cast_zero, add_zero, zero_div] at this
    rw [this]
    apply Complex.ext <;> simp [quarter]
  · have := key 3 (by norm_num) 1 one
    rw [H.stop] at this
    have e : (((3 : ℕ) : ℝ) + 1) / 4 = 1 := by norm_num
    rw [e] at this
    rw [this]
    apply Complex.ext <;> simp [quarter]
  · intro t ht
    obtain ⟨q, hq, s, hs, rfl⟩ := split ht
    rw [key q hq s hs]
    have hm := mem_square.1 (H.inside s hs)
    obtain ⟨⟨a, b⟩, c, d⟩ := hm
    rw [mem_square]
    interval_cases q <;> simp only [quarter] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro t ht
    obtain ⟨q, hq, s, hs, rfl⟩ := split ht
    rw [key q hq s hs]
    obtain ⟨⟨a, b⟩, c, d⟩ := mem_square.1 (H.inside s hs)
    have hf := H.fromStart s hs
    obtain ⟨hs0, hs1⟩ := hs
    rw [normSq_apply] at hf ⊢
    interval_cases q <;> simp only [quarter] <;> push_cast <;> nlinarith
  · intro t ht
    obtain ⟨q, hq, s, hs, rfl⟩ := split ht
    rw [key q hq s hs]
    obtain ⟨⟨a, b⟩, c, d⟩ := mem_square.1 (H.inside s hs)
    have hf := H.toEnd s hs
    obtain ⟨hs0, hs1⟩ := hs
    rw [normSq_apply] at hf ⊢
    simp only [sub_re, sub_im, one_re, one_im] at hf ⊢
    interval_cases q <;> simp only [quarter] <;> push_cast <;> nlinarith
  · intro s' hs' t' ht' hst
    obtain ⟨p, hp, s, hs, rfl⟩ := split hs'
    obtain ⟨q, hq, t, ht, rfl⟩ := split ht'
    rw [key p hp s hs, key q hq t ht]
    obtain ⟨⟨a, b⟩, c, d⟩ := mem_square.1 (H.inside s hs)
    obtain ⟨⟨a', b'⟩, c', d'⟩ := mem_square.1 (H.inside t ht)
    have h1 := H.toEnd s hs
    have h2 := H.fromStart t ht
    have h4 := H.fromStart s hs
    have h5 := H.toEnd t ht
    have h3 : s ≤ t → normSq (h t - h s) ≤ 6 * (t - s) := H.locality s hs t ht
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨ht0, ht1⟩ := ht
    have hst' : (p : ℝ) + s ≤ q + t := by linarith
    clear hst key hs' ht'
    generalize h s = z at *
    generalize h t = w at *
    obtain ⟨x, y⟩ := z
    obtain ⟨x', y'⟩ := w
    rw [normSq_apply] at h1 h2 h3 h4 h5 ⊢
    simp only [sub_re, sub_im, one_re, one_im] at a b c d a' b' c' d' h1 h2 h3 h4 h5 ⊢
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · interval_cases q <;> interval_cases p <;> simp only [quarter] <;> push_cast at hst' ⊢
      · nlinarith [sq_nonneg (x' + y), sq_nonneg (y' - (1 - x))]
      · nlinarith [sq_nonneg (x' + y), sq_nonneg (y' - (1 - x))]
      · nlinarith [sq_nonneg (x' - (1 - x)), sq_nonneg (y' + y)]
      · nlinarith [mul_nonneg (add_nonneg c c') (sub_nonneg.2 (add_le_add d d')),
          mul_nonneg (add_nonneg a a') (sub_nonneg.2 (add_le_add b b'))]
      · nlinarith [sq_nonneg ((1 - x) + y'), sq_nonneg (x' - y)]
      · nlinarith [sq_nonneg ((1 - x) + y'), sq_nonneg (x' - y)]
    · have hst'' : s ≤ t := by linarith
      have h3' := h3 hst''
      interval_cases p <;> simp only [quarter] <;> push_cast at hst' ⊢ <;> nlinarith
    · have hp1 : (q : ℝ) + 1 ≤ p := by exact_mod_cast hpq
      have e1 : s = 0 := by linarith
      have e2 : t = 1 := by linarith
      have e3 : p = q + 1 := by
        have : (p : ℝ) = q + 1 := by linarith
        exact_mod_cast this
      have hq3 : q < 3 := by omega
      subst e1 e2 e3
      have x0 : x = 0 := by nlinarith
      have y0 : y = 0 := by nlinarith
      have x1 : x' = 1 := by nlinarith
      have y1 : y' = 0 := by nlinarith
      subst x0 y0 x1 y1
      interval_cases q <;> simp only [quarter] <;> norm_num

/-! ## The limit curve -/

/-- The lower side of the square, walked at unit speed, is such a motion. -/
private lemma motion_id : Motion (fun t => (t : ℂ)) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · rintro t ⟨h0, h1⟩
    simp [mem_square, h0, h1]
  · rintro t ⟨h0, h1⟩
    rw [normSq_ofReal]
    nlinarith
  · rintro t ⟨h0, h1⟩
    rw [← ofReal_one, ← ofReal_sub, normSq_ofReal]
    nlinarith
  · rintro s ⟨h0, h1⟩ t ⟨h0', h1'⟩ hst
    rw [← ofReal_sub, normSq_ofReal]
    nlinarith

/-- Every order is such a motion. -/
theorem motion_approx (n : ℕ) : Motion (approx n) := by
  induction n with
  | zero => exact motion_id
  | succ n ih => exact ih.next

private lemma approx_quarter (n : ℕ) {q : ℕ} (hq : q < 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    approx (n + 1) ((q + s) / 4) = quarter q (approx n s) :=
  next_add (motion_approx n).start (motion_approx n).stop hq hs

/-- Each copy is half as large. -/
private lemma quarter_sub (q : ℕ) (z w : ℂ) : ‖quarter q z - quarter q w‖ = ‖z - w‖ / 2 := by
  have h : normSq (quarter q z - quarter q w) = normSq (z - w) / 4 := by
    rcases q with _ | _ | _ | q <;> simp only [normSq_apply, sub_re, sub_im, quarter] <;> ring
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), div_pow, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, h]
  norm_num

private lemma continuous_quarter (q : ℕ) : Continuous (quarter q) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z w => ?_)
  rw [dist_eq_norm, dist_eq_norm, quarter_sub]
  have := norm_nonneg (z - w)
  push_cast
  linarith

/-- Two points of the unit square are at most `√2` apart. -/
private lemma square_diam {z w : ℂ} (hz : z ∈ square) (hw : w ∈ square) : ‖z - w‖ ≤ √2 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := mem_square.1 hz
  obtain ⟨⟨a', b'⟩, c', d'⟩ := mem_square.1 hw
  apply Real.le_sqrt_of_sq_le
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im]
  nlinarith

private lemma sqrt_two_le : √2 ≤ (2 : ℝ) := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

private lemma approx_step (n : ℕ) : ∀ t ∈ Icc (0 : ℝ) 1,
    ‖approx n t - approx (n + 1) t‖ ≤ √2 / 2 ^ n := by
  induction n with
  | zero =>
    intro t ht
    simpa using square_diam ((motion_approx 0).inside t ht) ((motion_approx 1).inside t ht)
  | succ n ih =>
    intro t ht
    obtain ⟨q, hq, s, hs, rfl⟩ := split ht
    rw [approx_quarter n hq hs, approx_quarter (n + 1) hq hs, quarter_sub]
    have := ih s hs
    rw [pow_succ, ← div_div]
    linarith

private lemma approx_cauchy {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    CauchySeq fun n => approx n t := by
  refine cauchySeq_of_le_geometric_two (C := 2 * √2) fun n => ?_
  rw [dist_eq_norm]
  have := approx_step n t ht
  convert this using 2
  ring

/-- **The Hilbert curve** (§3.A): the limit of the motions, moment by moment. -/
noncomputable def curve (t : ℝ) : ℂ := limUnder atTop fun n => approx n t

private lemma tendsto_curve {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => approx n t) atTop (𝓝 (curve t)) :=
  (approx_cauchy ht).tendsto_limUnder

/-- **The limit is such a motion too**: it leads from the corner `0` to the corner `1` inside the
square, with the constants `3` from either end and `6` between any two moments. -/
theorem motion_curve : Motion curve := by
  have zero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsq : IsClosed square := isClosed_Icc.reProdIm isClosed_Icc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine tendsto_nhds_unique (tendsto_curve zero) ?_
    simp only [(motion_approx _).start, tendsto_const_nhds]
  · refine tendsto_nhds_unique (tendsto_curve one) ?_
    simp only [(motion_approx _).stop, tendsto_const_nhds]
  · intro t ht
    exact hsq.mem_of_tendsto (tendsto_curve ht)
      (Eventually.of_forall fun n => (motion_approx n).inside t ht)
  · intro t ht
    exact le_of_tendsto ((continuous_normSq.tendsto _).comp (tendsto_curve ht))
      (Eventually.of_forall fun n => (motion_approx n).fromStart t ht)
  · intro t ht
    exact le_of_tendsto ((continuous_normSq.tendsto _).comp ((tendsto_curve ht).const_sub 1))
      (Eventually.of_forall fun n => (motion_approx n).toEnd t ht)
  · intro s hs t ht hst
    exact le_of_tendsto
      ((continuous_normSq.tendsto _).comp ((tendsto_curve ht).sub (tendsto_curve hs)))
      (Eventually.of_forall fun n => (motion_approx n).locality s hs t ht hst)

/-- **The curve is four half-size copies of itself** (§3.A): during the quarter number `q` of the
time it runs through the copy number `q`. -/
theorem curve_quarter {q : ℕ} (hq : q < 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    curve ((q + s) / 4) = quarter q (curve s) := by
  have ht : (q + s) / 4 ∈ Icc (0 : ℝ) 1 := by
    have h1 : (q : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hq
    have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (tendsto_curve ht)) ?_
  simp only [approx_quarter _ hq hs]
  exact ((continuous_quarter q).tendsto _).comp (tendsto_curve hs)

/-- **Close in time, close in space** (§3.B): `|H(s) - H(t)| ≤ √6 |s - t|^{1/2}`. -/
theorem holder {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖curve s - curve t‖ ≤ √6 * √|s - t| := by
  rw [← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  rw [← normSq_eq_norm_sq]
  rcases le_total s t with h | h
  · rw [← normSq_neg, neg_sub, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact motion_curve.locality s hs t ht h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact motion_curve.locality t ht s hs h

/-- The same estimate in Mathlib's words: Hölder with the exponent `1/2`. -/
theorem holderOnWith : HolderOnWith (NNReal.sqrt 6) (1 / 2) curve (Icc 0 1) := by
  intro s hs t ht
  have h := holder hs ht
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.coe_sqrt]
  push_cast
  rwa [← Real.sqrt_eq_rpow]

/-- **The curve is continuous** (§3.A). -/
theorem curve_continuousOn : ContinuousOn curve (Icc 0 1) :=
  holderOnWith.continuousOn (by norm_num)

/-! ### Some moments -/

private lemma mem_third : (1 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
private lemma mem_two_thirds : (2 / 3 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num

/-- The curve is at the corner `i` of the square after a third of the time, and at the corner `1 +
i` after two thirds. -/
theorem corners : curve 0 = 0 ∧ curve (1 / 3) = I ∧ curve (2 / 3) = 1 + I ∧ curve 1 = 1 := by
  refine ⟨motion_curve.start, ?_, ?_, motion_curve.stop⟩
  · have h := curve_quarter (q := 1) (by norm_num) mem_third
    have e : (((1 : ℕ) : ℝ) + 1 / 3) / 4 = 1 / 3 := by norm_num
    rw [e] at h
    have h1 := congrArg re h
    have h2 := congrArg im h
    simp only [quarter] at h1 h2
    apply Complex.ext <;> simp only [I_re, I_im] <;> linarith
  · have h := curve_quarter (q := 2) (by norm_num) mem_two_thirds
    have e : (((2 : ℕ) : ℝ) + 2 / 3) / 4 = 2 / 3 := by norm_num
    rw [e] at h
    have h1 := congrArg re h
    have h2 := congrArg im h
    simp only [quarter] at h1 h2
    apply Complex.ext <;> simp only [add_re, add_im, one_re, one_im, I_re, I_im] <;> linarith

/-- **The constant `√6` is the best** (§3.B). At the times `23/48` and `25/48` the curve is at
`1/4 + i/2` and `3/4 + i/2`: the squared distance is `1/4`, six times the time `1/24` between
them. -/
theorem best_constant : curve (23 / 48) = 1 / 4 + I / 2 ∧ curve (25 / 48) = 3 / 4 + I / 2 ∧
    ‖curve (23 / 48) - curve (25 / 48)‖ = √6 * √|(23 / 48 : ℝ) - 25 / 48| := by
  obtain ⟨c0, c1, c2, c3⟩ := corners
  have a1 : curve (11 / 12) = 1 / 2 := by
    have h := curve_quarter (q := 3) (by norm_num) mem_two_thirds
    have e : (((3 : ℕ) : ℝ) + 2 / 3) / 4 = 11 / 12 := by norm_num
    rw [e, c2] at h
    rw [h]
    apply Complex.ext <;> simp [quarter]
    norm_num
  have a2 : curve (1 / 12) = 1 / 2 := by
    have h := curve_quarter (q := 0) (by norm_num) mem_third
    have e : (((0 : ℕ) : ℝ) + 1 / 3) / 4 = 1 / 12 := by norm_num
    rw [e, c1] at h
    rw [h]
    apply Complex.ext <;> simp [quarter]
  have b1 : curve (23 / 48) = 1 / 4 + I / 2 := by
    have h := curve_quarter (q := 1) (by norm_num) (s := 11 / 12) (by constructor <;> norm_num)
    have e : (((1 : ℕ) : ℝ) + 11 / 12) / 4 = 23 / 48 := by norm_num
    rw [e, a1] at h
    rw [h]
    apply Complex.ext <;> simp [quarter]
    norm_num
  have b2 : curve (25 / 48) = 3 / 4 + I / 2 := by
    have h := curve_quarter (q := 2) (by norm_num) (s := 1 / 12) (by constructor <;> norm_num)
    have e : (((2 : ℕ) : ℝ) + 1 / 12) / 4 = 25 / 48 := by norm_num
    rw [e, a2] at h
    rw [h]
    apply Complex.ext <;> simp [quarter]
    norm_num
  refine ⟨b1, b2, ?_⟩
  rw [b1, b2, ← Real.sqrt_mul (by norm_num)]
  have e1 : (1 / 4 + I / 2 - (3 / 4 + I / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e1, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [show (23 / 48 : ℝ) - 25 / 48 = -(1 / 24) by norm_num, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)]
  rw [show (6 : ℝ) * (1 / 24) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- **The curve meets itself** (§3.A): it is at the centre of the square at the times `1/6`, `1/2`
and `5/6`. -/
theorem centre_three_times : curve (1 / 6) = 1 / 2 + I / 2 ∧ curve (1 / 2) = 1 / 2 + I / 2 ∧
    curve (5 / 6) = 1 / 2 + I / 2 := by
  obtain ⟨c0, c1, c2, c3⟩ := corners
  refine ⟨?_, ?_, ?_⟩
  · have h := curve_quarter (q := 0) (by norm_num) mem_two_thirds
    have e : (((0 : ℕ) : ℝ) + 2 / 3) / 4 = 1 / 6 := by norm_num
    rw [e, c2] at h
    rw [h]
    apply Complex.ext <;> simp [quarter]
  · have h := curve_quarter (q := 2) (by norm_num) (s := 0) (by constructor <;> norm_num)
    have e : (((2 : ℕ) : ℝ) + 0) / 4 = 1 / 2 := by norm_num
    rw [e, c0] at h
    rw [h]
    apply Complex.ext <;> simp [quarter]
  · have h := curve_quarter (q := 3) (by norm_num) mem_third
    have e : (((3 : ℕ) : ℝ) + 1 / 3) / 4 = 5 / 6 := by norm_num
    rw [e, c1] at h
    rw [h]
    apply Complex.ext <;> simp [quarter]
    norm_num

/-! ## The cells -/

open Dimension (hilbert step passes sqDist)

/-- The cell with the grid coordinates `p` at order `n`: a closed square of the side `2^{-n}`. -/
noncomputable def box (n : ℕ) (p : ℕ × ℕ) : Set ℂ :=
  Icc ((p.1 : ℝ) / 2 ^ n) ((p.1 + 1) / 2 ^ n) ×ℂ Icc ((p.2 : ℝ) / 2 ^ n) ((p.2 + 1) / 2 ^ n)

private lemma mem_box {n : ℕ} {p : ℕ × ℕ} {z : ℂ} : z ∈ box n p ↔
    ((p.1 : ℝ) ≤ z.re * 2 ^ n ∧ z.re * 2 ^ n ≤ p.1 + 1) ∧
      ((p.2 : ℝ) ≤ z.im * 2 ^ n ∧ z.im * 2 ^ n ≤ p.2 + 1) := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  simp only [box, mem_reProdIm, mem_Icc, div_le_iff₀ h, le_div_iff₀ h]

/-- The motion of the plane, with a scaling, that puts the copy number `k` of order `n` into its
cell. -/
noncomputable def place : ℕ → ℕ → ℂ → ℂ
  | 0, _, z => z
  | n + 1, k, z => quarter (k / 4 ^ n) (place n (k % 4 ^ n) z)

private lemma digit {n k : ℕ} (hk : k < 4 ^ (n + 1)) : k / 4 ^ n < 4 :=
  Nat.div_lt_of_lt_mul (by rwa [← pow_succ])

private lemma rest (n k : ℕ) : k % 4 ^ n < 4 ^ n := Nat.mod_lt _ (by positivity)

/-- **At every order the curve consists of `4^n` copies of itself** (§3.A): during the time
interval number `k` it runs through the copy number `k`. -/
theorem curve_place {n : ℕ} : ∀ {k : ℕ}, k < 4 ^ n → ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 →
    curve ((k + s) / 4 ^ n) = place n k (curve s) := by
  induction n with
  | zero =>
    intro k hk s _
    have : k = 0 := by simpa using hk
    subst this
    simp [place]
  | succ n ih =>
    intro k hk s hs
    have h4 : (0 : ℝ) < 4 ^ n := by positivity
    have hr := rest n k
    have hr' : ((k % 4 ^ n : ℕ) : ℝ) + 1 ≤ 4 ^ n := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ ((k % 4 ^ n : ℕ) : ℝ) := Nat.cast_nonneg _
    have hs' : (((k % 4 ^ n : ℕ) : ℝ) + s) / 4 ^ n ∈ Icc (0 : ℝ) 1 :=
      ⟨by have := hs.1; positivity, by rw [div_le_one h4]; linarith [hs.2]⟩
    have hk' : (k : ℝ) = 4 ^ n * ((k / 4 ^ n : ℕ) : ℝ) + ((k % 4 ^ n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod k (4 ^ n)).symm
    have e : ((k : ℝ) + s) / 4 ^ (n + 1) =
        (((k / 4 ^ n : ℕ) : ℝ) + (((k % 4 ^ n : ℕ) : ℝ) + s) / 4 ^ n) / 4 := by
      rw [hk', pow_succ]
      field_simp
      ring
    rw [e, curve_quarter (digit hk) hs', ih hr hs, place]

/-! ### The routine of lesson `mapping_sphere_s2`, §3.C, at every order -/

private lemma step_zero (s : ℕ) (p : ℕ × ℕ) : step s 0 p = (p.2, p.1) := by simp [step]
private lemma step_one (s : ℕ) (p : ℕ × ℕ) : step s 1 p = (p.1, p.2 + s) := by simp [step]
private lemma step_two (s : ℕ) (p : ℕ × ℕ) : step s 2 p = (p.1 + s, p.2 + s) := by simp [step]
private lemma step_three (s : ℕ) (p : ℕ × ℕ) :
    step s 3 p = (s - 1 - p.2 + s, s - 1 - p.1) := by simp [step]

private lemma step_mod (s d : ℕ) (p : ℕ × ℕ) : step s (d % 4) p = step s d p := by
  have h1 : d % 4 / 2 % 2 = d / 2 % 2 := by omega
  have h2 : (d % 4 + d / 2 % 2) % 2 = (d + d / 2 % 2) % 2 := by omega
  simp only [step, h1, h2]

private lemma passes_succ (n : ℕ) : ∀ s d p,
    passes (n + 1) s d p = step (2 ^ n * s) (d / 4 ^ n) (passes n s d p) := by
  induction n with
  | zero => intro s d p; simp [passes]
  | succ n ih =>
    intro s d p
    have h : passes (n + 1 + 1) s d p = passes (n + 1) (2 * s) (d / 4) (step s d p) := rfl
    have h' : passes (n + 1) s d p = passes n (2 * s) (d / 4) (step s d p) := rfl
    have e1 : 2 ^ n * (2 * s) = 2 ^ (n + 1) * s := by ring
    have e2 : d / 4 / 4 ^ n = d / 4 ^ (n + 1) := by rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [h, ih, h', e1, e2]

private lemma passes_mod (n : ℕ) : ∀ s d p, passes n s (d % 4 ^ n) p = passes n s d p := by
  induction n with
  | zero => intro s d p; rfl
  | succ n ih =>
    intro s d p
    have h : ∀ e, passes (n + 1) s e p = passes n (2 * s) (e / 4) (step s e p) := fun e => rfl
    rw [h, h, pow_succ', Nat.mod_mul_right_div_self, ih, ← step_mod s (d % (4 * 4 ^ n)),
      Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl), step_mod]

/-- **The routine reads the leading digit last** (§3.C): the cell number `k` of order `n + 1` is
the cell number `k mod 4^n` of order `n`, reflected and shifted into the quarter number `k / 4^n`.
-/
theorem hilbert_succ (n k : ℕ) :
    hilbert (n + 1) k = step (2 ^ n) (k / 4 ^ n) (hilbert n (k % 4 ^ n)) := by
  rw [hilbert, hilbert, passes_succ, passes_mod, mul_one]

/-- The cells of order `n` lie on the grid with `2^n` columns and `2^n` rows. -/
theorem hilbert_lt (n k : ℕ) : (hilbert n k).1 < 2 ^ n ∧ (hilbert n k).2 < 2 ^ n := by
  induction n generalizing k with
  | zero => simp [hilbert, passes]
  | succ n ih =>
    rw [hilbert_succ, ← step_mod, pow_succ]
    obtain ⟨h1, h2⟩ := ih (k % 4 ^ n)
    have hq : k / 4 ^ n % 4 < 4 := Nat.mod_lt _ (by norm_num)
    generalize k / 4 ^ n % 4 = q at *
    generalize hilbert n (k % 4 ^ n) = p at *
    interval_cases q
    · rw [step_zero]; constructor <;> dsimp only <;> omega
    · rw [step_one]; constructor <;> dsimp only <;> omega
    · rw [step_two]; constructor <;> dsimp only <;> omega
    · rw [step_three]; constructor <;> dsimp only <;> omega

/-- A quarter carries a cell of order `n` to a cell of order `n + 1`. -/
private lemma quarter_box {n q : ℕ} (hq : q < 4) {p : ℕ × ℕ} (h1 : p.1 < 2 ^ n) (h2 : p.2 < 2 ^ n) :
    quarter q '' box n p = box (n + 1) (step (2 ^ n) q p) := by
  obtain ⟨a, b⟩ := p
  dsimp only at h1 h2
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h2
  have hc' : (2 : ℝ) ^ n = a + c + 1 := by exact_mod_cast hc
  have hd' : (2 : ℝ) ^ n = b + d + 1 := by exact_mod_cast hd
  have e1 : 2 ^ n - 1 - b = d := by omega
  have e2 : 2 ^ n - 1 - a = c := by omega
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_box] at hz ⊢
    obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hz
    dsimp only at x1 x2 x3 x4
    interval_cases q
    · rw [step_zero]
      simp only [quarter, pow_succ]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [step_one]
      simp only [quarter, pow_succ]
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [step_two]
      simp only [quarter, pow_succ]
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [step_three]
      simp only [quarter, pow_succ, e1, e2]
      push_cast
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · intro hw
    rw [mem_box] at hw
    interval_cases q
    · rw [step_zero] at hw
      simp only [pow_succ] at hw
      obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hw
      refine ⟨⟨2 * w.im, 2 * w.re⟩, mem_box.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      any_goals (dsimp only; linarith)
      apply Complex.ext <;> simp [quarter]
    · rw [step_one] at hw
      simp only [pow_succ] at hw
      push_cast at hw
      obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hw
      refine ⟨⟨2 * w.re, 2 * w.im - 1⟩, mem_box.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      any_goals (dsimp only; linarith)
      apply Complex.ext <;> simp [quarter]
    · rw [step_two] at hw
      simp only [pow_succ] at hw
      push_cast at hw
      obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hw
      refine ⟨⟨2 * w.re - 1, 2 * w.im - 1⟩, mem_box.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      any_goals (dsimp only; linarith)
      apply Complex.ext <;> simp [quarter]
    · rw [step_three] at hw
      simp only [pow_succ, e1, e2] at hw
      push_cast at hw
      obtain ⟨⟨x1, x2⟩, x3, x4⟩ := hw
      refine ⟨⟨1 - 2 * w.im, 2 - 2 * w.re⟩, mem_box.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      any_goals (dsimp only; linarith)
      apply Complex.ext <;> simp [quarter]

/-- The copy number `k` fills the cell that the routine gives to `k`. -/
theorem place_square {n : ℕ} : ∀ {k : ℕ}, k < 4 ^ n →
    place n k '' square = box n (hilbert n k) := by
  induction n with
  | zero =>
    intro k _
    have : place 0 k = id := by funext z; rfl
    simp [this, box, square, hilbert, passes]
  | succ n ih =>
    intro k hk
    have : place (n + 1) k = quarter (k / 4 ^ n) ∘ place n (k % 4 ^ n) := by funext z; rfl
    rw [this, image_comp, ih (rest n k),
      quarter_box (digit hk) (hilbert_lt n _).1 (hilbert_lt n _).2, hilbert_succ]

/-! ### Onto -/

private lemma exists_quarter {z : ℂ} (hz : z ∈ square) :
    ∃ q : ℕ, q < 4 ∧ ∃ w ∈ square, quarter q w = z := by
  obtain ⟨⟨a, b⟩, c, d⟩ := mem_square.1 hz
  rcases le_total z.re (1 / 2) with h1 | h1 <;> rcases le_total z.im (1 / 2) with h2 | h2
  · refine ⟨0, by norm_num, ⟨2 * z.im, 2 * z.re⟩, mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    any_goals (dsimp only; linarith)
    apply Complex.ext <;> simp [quarter]
  · refine ⟨1, by norm_num, ⟨2 * z.re, 2 * z.im - 1⟩, mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    any_goals (dsimp only; linarith)
    apply Complex.ext <;> simp [quarter]
  · refine ⟨3, by norm_num, ⟨1 - 2 * z.im, 2 - 2 * z.re⟩, mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    any_goals (dsimp only; linarith)
    apply Complex.ext <;> simp [quarter]
  · refine ⟨2, by norm_num, ⟨2 * z.re - 1, 2 * z.im - 1⟩,
      mem_square.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
    any_goals (dsimp only; linarith)
    apply Complex.ext <;> simp [quarter]

private lemma near (n : ℕ) : ∀ z ∈ square, ∃ t ∈ Icc (0 : ℝ) 1, ‖z - curve t‖ ≤ √2 / 2 ^ n := by
  induction n with
  | zero =>
    intro z hz
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact ⟨0, h0, by simpa using square_diam hz (motion_curve.inside 0 h0)⟩
  | succ n ih =>
    intro z hz
    obtain ⟨q, hq, w, hw, rfl⟩ := exists_quarter hz
    obtain ⟨t, ht, h⟩ := ih w hw
    have h1 : (q : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hq
    have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    refine ⟨(q + t) / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    rw [curve_quarter hq ht, quarter_sub, pow_succ, ← div_div]
    linarith

private lemma tendsto_diag : Tendsto (fun n : ℕ => √2 / 2 ^ n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- **The curve passes through every point of the square** (§3.A). -/
theorem curve_onto : curve '' Icc 0 1 = square := by
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact motion_curve.inside t ht
  · intro z hz
    have hc : IsClosed (curve '' Icc 0 1) :=
      (isCompact_Icc.image_of_continuousOn curve_continuousOn).isClosed
    rw [← hc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := (tendsto_diag.eventually (gt_mem_nhds hε)).exists
    obtain ⟨t, ht, h⟩ := near n z hz
    exact ⟨curve t, ⟨t, ht, rfl⟩, by rw [dist_eq_norm]; linarith⟩

/-- **Time equals area** (§3.A): the curve maps the time interval number `k` of the length
`4^{-n}` onto one cell of the side `2^{-n}`, the cell that the routine of §3.C gives to `k`. -/
theorem curve_interval {n k : ℕ} (hk : k < 4 ^ n) :
    curve '' Icc ((k : ℝ) / 4 ^ n) ((k + 1) / 4 ^ n) = box n (hilbert n k) := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  rw [← place_square hk, ← curve_onto, image_image]
  ext z
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have hs : t * 4 ^ n - k ∈ Icc (0 : ℝ) 1 := by
      rw [div_le_iff₀ h4] at h1
      rw [le_div_iff₀ h4] at h2
      exact ⟨by linarith, by linarith⟩
    refine ⟨t * 4 ^ n - k, hs, ?_⟩
    dsimp only
    rw [← curve_place hk hs]
    congr 1
    field_simp
    ring
  · rintro ⟨s, hs, rfl⟩
    refine ⟨(k + s) / 4 ^ n, ⟨?_, ?_⟩, curve_place hk hs⟩
    · exact div_le_div_of_nonneg_right (by linarith [hs.1]) h4.le
    · exact div_le_div_of_nonneg_right (by linarith [hs.2]) h4.le

/-! ### Every cell once, neighbours one after another, close numbers close together -/

private lemma step_inj {s q q' : ℕ} (hq : q < 4) (hq' : q' < 4) {p p' : ℕ × ℕ} (h1 : p.1 < s)
    (h2 : p.2 < s) (h1' : p'.1 < s) (h2' : p'.2 < s) (h : step s q p = step s q' p') :
    q = q' ∧ p = p' := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  dsimp only at h1 h2 h1' h2'
  interval_cases q <;> interval_cases q' <;>
    simp only [step_zero, step_one, step_two, step_three, Prod.mk.injEq] at h <;>
    exact ⟨by omega, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩

private lemma hilbert_inj (n : ℕ) :
    ∀ i < 4 ^ n, ∀ j < 4 ^ n, hilbert n i = hilbert n j → i = j := by
  induction n with
  | zero => intro i hi j hj _; simp at hi hj; omega
  | succ n ih =>
    intro i hi j hj h
    rw [hilbert_succ, hilbert_succ] at h
    obtain ⟨e1, e2⟩ := step_inj (digit hi) (digit hj) (hilbert_lt n _).1 (hilbert_lt n _).2
      (hilbert_lt n _).1 (hilbert_lt n _).2 h
    have e3 := ih _ (rest n i) _ (rest n j) e2
    rw [← Nat.div_add_mod i (4 ^ n), ← Nat.div_add_mod j (4 ^ n), e1, e3]

/-- **Every cell exactly once** (§3.C), at every order: the routine is a bijection of the indices
`0, …, 4^n - 1` onto the grid of `2^n × 2^n` cells. -/
theorem hilbert_bijective (n : ℕ) :
    BijOn (hilbert n) (Iio (4 ^ n)) (Iio (2 ^ n) ×ˢ Iio (2 ^ n)) := by
  refine ⟨fun k _ => ⟨(hilbert_lt n k).1, (hilbert_lt n k).2⟩,
    fun i hi j hj h => hilbert_inj n i hi j hj h, ?_⟩
  have h := Finset.surjOn_of_injOn_of_card_le (s := Finset.range (4 ^ n))
    (t := Finset.range (2 ^ n) ×ˢ Finset.range (2 ^ n)) (hilbert n)
    (fun k _ => by simpa using hilbert_lt n k)
    (fun i hi j hj h => hilbert_inj n i (by simpa using hi) j (by simpa using hj) h)
    (by rw [Finset.card_product, Finset.card_range, Finset.card_range, ← mul_pow]; norm_num)
  simpa using h

private lemma sqDist_cast (p q : ℕ × ℕ) :
    ((sqDist p q : ℕ) : ℤ) = ((p.1 : ℤ) - q.1) ^ 2 + ((p.2 : ℤ) - q.2) ^ 2 := by
  have key : ∀ a b : ℕ, (((max a b - min a b : ℕ) : ℤ)) ^ 2 = ((a : ℤ) - b) ^ 2 := by
    intro a b
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, Nat.cast_sub h]
      ring
    · rw [max_eq_left h, min_eq_right h, Nat.cast_sub h]
  rw [sqDist]
  push_cast [← key]
  rfl

private lemma sqDist_step {s q : ℕ} (hq : q < 4) {p p' : ℕ × ℕ} (h1 : p.1 < s) (h2 : p.2 < s)
    (h1' : p'.1 < s) (h2' : p'.2 < s) : sqDist (step s q p) (step s q p') = sqDist p p' := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := p'
  dsimp only at h1 h2 h1' h2'
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h2
  obtain ⟨c', hc'⟩ := Nat.exists_eq_add_of_lt h1'
  obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_lt h2'
  have e1 : s - 1 - b = d := by omega
  have e2 : s - 1 - a = c := by omega
  have e3 : s - 1 - b' = d' := by omega
  have e4 : s - 1 - a' = c' := by omega
  have f1 : (d : ℤ) - d' = b' - b := by omega
  have f2 : (c : ℤ) - c' = a' - a := by omega
  zify
  rw [sqDist_cast, sqDist_cast]
  interval_cases q
  · rw [step_zero, step_zero]
    dsimp only
    ring
  · rw [step_one, step_one]
    push_cast
    ring
  · rw [step_two, step_two]
    push_cast
    ring
  · rw [step_three, step_three]
    dsimp only
    rw [e1, e2, e3, e4]
    push_cast
    rw [f2, show (d : ℤ) + s - (d' + s) = b' - b by linarith]
    ring

/-- The curve enters at the corner cell `(0, 0)` and leaves at the corner cell `(2^n - 1, 0)`. -/
theorem hilbert_ends (n : ℕ) : hilbert n 0 = (0, 0) ∧ hilbert n (4 ^ n - 1) = (2 ^ n - 1, 0) := by
  induction n with
  | zero => simp [hilbert, passes]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h4 : 0 < 4 ^ n := by positivity
    have h2' : 0 < 2 ^ n := by positivity
    constructor
    · rw [hilbert_succ, Nat.zero_div, Nat.zero_mod, h1, step_zero]
    · have e : 4 ^ (n + 1) - 1 = 4 ^ n * 3 + (4 ^ n - 1) := by rw [pow_succ]; omega
      have e1 : (4 ^ (n + 1) - 1) / 4 ^ n = 3 := by
        rw [e, Nat.mul_add_div h4, Nat.div_eq_of_lt (by omega), add_zero]
      have e2 : (4 ^ (n + 1) - 1) % 4 ^ n = 4 ^ n - 1 := by
        rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hilbert_succ, e1, e2, h2, step_three, pow_succ]
      ext <;> dsimp only <;> omega

/-- **Consecutive cells share a side** (§3.A), at every order. -/
theorem adjacent (n : ℕ) : ∀ k, k + 1 < 4 ^ n → sqDist (hilbert n k) (hilbert n (k + 1)) = 1 := by
  induction n with
  | zero => intro k hk; simp at hk
  | succ n ih =>
    intro k hk
    have h4 : 0 < 4 ^ n := by positivity
    have hq := digit hk
    have hr := rest n k
    have hk0 := Nat.div_add_mod k (4 ^ n)
    rw [hilbert_succ, hilbert_succ]
    rcases Nat.lt_or_ge (k % 4 ^ n + 1) (4 ^ n) with h | h
    · have e : k + 1 = 4 ^ n * (k / 4 ^ n) + (k % 4 ^ n + 1) := by omega
      have e1 : (k + 1) / 4 ^ n = k / 4 ^ n := by
        rw [e, Nat.mul_add_div h4, Nat.div_eq_of_lt h, add_zero]
      have e2 : (k + 1) % 4 ^ n = k % 4 ^ n + 1 := by
        rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
      rw [e1, e2, sqDist_step (e1 ▸ hq) (hilbert_lt n _).1 (hilbert_lt n _).2 (hilbert_lt n _).1
        (hilbert_lt n _).2]
      exact ih _ h
    · have e0 : k % 4 ^ n = 4 ^ n - 1 := by omega
      have e : k + 1 = 4 ^ n * (k / 4 ^ n + 1) := by rw [mul_add]; omega
      have e1 : (k + 1) / 4 ^ n = k / 4 ^ n + 1 := by rw [e, Nat.mul_div_cancel_left _ h4]
      have e2 : (k + 1) % 4 ^ n = 0 := by rw [e, Nat.mul_mod_right]
      rw [e1] at hq
      rw [e0, e1, e2, (hilbert_ends n).1, (hilbert_ends n).2]
      have h2 : 0 < 2 ^ n := by positivity
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ n = m + 1 := ⟨2 ^ n - 1, by omega⟩
      rw [hm]
      generalize k / 4 ^ n = q at hq
      have hq3 : q < 3 := by omega
      zify
      rw [sqDist_cast]
      interval_cases q
      · rw [step_zero, step_one]
        push_cast
        ring
      · rw [step_one, step_two]
        push_cast
        ring
      · rw [step_two, step_three]
        have e5 : m + 1 - 1 - 0 + (m + 1) = m + (m + 1) := by omega
        have e6 : m + 1 - 1 - 0 = m := by omega
        dsimp only
        rw [e5, e6]
        push_cast
        ring

/-- The centre of the cell with the coordinates `p`. -/
noncomputable def centre (n : ℕ) (p : ℕ × ℕ) : ℂ :=
  ⟨(p.1 + 1 / 2) / 2 ^ n, (p.2 + 1 / 2) / 2 ^ n⟩

private lemma quarter_centre {n q : ℕ} (hq : q < 4) {p : ℕ × ℕ} (h1 : p.1 < 2 ^ n)
    (h2 : p.2 < 2 ^ n) : quarter q (centre n p) = centre (n + 1) (step (2 ^ n) q p) := by
  obtain ⟨a, b⟩ := p
  dsimp only at h1 h2
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt h1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h2
  have hc' : (2 : ℝ) ^ n = a + c + 1 := by exact_mod_cast hc
  have hd' : (2 : ℝ) ^ n = b + d + 1 := by exact_mod_cast hd
  have e1 : 2 ^ n - 1 - b = d := by omega
  have e2 : 2 ^ n - 1 - a = c := by omega
  have h : (0 : ℝ) < 2 ^ n := by positivity
  interval_cases q
  · rw [step_zero]
    apply Complex.ext <;> simp only [quarter, centre, pow_succ] <;> field_simp
  · rw [step_one]
    apply Complex.ext <;> simp only [quarter, centre, pow_succ] <;> push_cast <;> field_simp
    ring
  · rw [step_two]
    apply Complex.ext <;> simp only [quarter, centre, pow_succ] <;> push_cast <;> field_simp <;>
      ring
  · rw [step_three]
    apply Complex.ext <;> simp only [quarter, centre, pow_succ, e1, e2] <;> push_cast <;>
      field_simp <;> linarith

private lemma place_centre {n : ℕ} : ∀ {k : ℕ}, k < 4 ^ n →
    place n k (1 / 2 + I / 2) = centre n (hilbert n k) := by
  induction n with
  | zero =>
    intro k _
    apply Complex.ext <;> simp [place, centre, hilbert, passes]
  | succ n ih =>
    intro k hk
    rw [place, ih (rest n k), quarter_centre (digit hk) (hilbert_lt n _).1 (hilbert_lt n _).2,
      hilbert_succ]

private lemma normSq_centre (n : ℕ) (p q : ℕ × ℕ) :
    normSq (centre n p - centre n q) = sqDist p q / 4 ^ n := by
  have h : ((sqDist p q : ℕ) : ℝ) = ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 := by
    exact_mod_cast sqDist_cast p q
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [normSq_apply, h, h4]
  simp only [centre, sub_re, sub_im]
  field_simp
  ring

/-- **Close numbers, close cells** (§3.B), at every order: the squared distance of the cells
number `i` and `j`, measured in sides of a cell, is at most `6 |i - j| - 4`. -/
theorem grid_local {n i j : ℕ} (hij : i < j) (hj : j < 4 ^ n) :
    sqDist (hilbert n i) (hilbert n j) + 4 ≤ 6 * (j - i) := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hi : i < 4 ^ n := hij.trans hj
  have m1 : (5 / 6 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have m2 : (1 / 6 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have a1 := curve_place hi m1
  have a2 := curve_place hj m2
  rw [centre_three_times.2.2, place_centre hi] at a1
  rw [centre_three_times.1, place_centre hj] at a2
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hi' : (i : ℝ) + 1 ≤ 4 ^ n := by exact_mod_cast hi
  have hj' : (j : ℝ) + 1 ≤ 4 ^ n := by exact_mod_cast hj
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h := motion_curve.locality ((i + 5 / 6) / 4 ^ n)
    ⟨by positivity, by rw [div_le_one h4]; linarith⟩ ((j + 1 / 6) / 4 ^ n)
    ⟨by positivity, by rw [div_le_one h4]; linarith⟩
    (div_le_div_of_nonneg_right (by linarith) h4.le)
  rw [a1, a2, normSq_centre, ← sub_div, mul_div_assoc', div_le_div_iff_of_pos_right h4] at h
  have e : sqDist (hilbert n j) (hilbert n i) = sqDist (hilbert n i) (hilbert n j) := by
    zify
    rw [sqDist_cast, sqDist_cast]
    ring
  rw [e] at h
  have h' : ((sqDist (hilbert n i) (hilbert n j) : ℕ) : ℝ) + 4 ≤ 6 * ((j - i : ℕ) : ℝ) := by
    rw [Nat.cast_sub hij.le]
    linarith
  exact_mod_cast h'

/-! ## The polygons -/

/-- **The polygon `H_n`** (§3.A), read as a motion: at the time `(k + 1/2)/4^n` it is at the
centre of the cell number `k`, and between two such times it runs along the segment. Before the
first of them and after the last it waits. -/
noncomputable def polygon (n : ℕ) (t : ℝ) : ℂ :=
  let u := max 0 (min (t * 4 ^ n - 1 / 2) (4 ^ n - 1))
  centre n (hilbert n ⌊u⌋₊) + ((u - ⌊u⌋₊ : ℝ) : ℂ) *
    (centre n (hilbert n (⌊u⌋₊ + 1)) - centre n (hilbert n ⌊u⌋₊))

/-- The side number `k` of the polygon. -/
theorem polygon_side {n k : ℕ} (hk : k + 1 < 4 ^ n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    polygon n ((k + 1 / 2 + s) / 4 ^ n) = centre n (hilbert n k) +
      (s : ℂ) * (centre n (hilbert n (k + 1)) - centre n (hilbert n k)) := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hk' : (k : ℝ) + 2 ≤ 4 ^ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : max 0 (min ((k + 1 / 2 + s) / 4 ^ n * 4 ^ n - 1 / 2) ((4 : ℝ) ^ n - 1)) = k + s := by
    rw [div_mul_cancel₀ _ h4.ne', min_eq_left (by linarith [hs.2]),
      max_eq_right (by linarith [hs.1])]
    ring
  rcases hs.2.lt_or_eq with h1 | rfl
  · have f : ⌊(k : ℝ) + s⌋₊ = k := by
      rw [Nat.floor_eq_iff (by linarith [hs.1])]
      exact ⟨by linarith [hs.1], by linarith⟩
    rw [polygon]
    dsimp only
    rw [e, f, add_sub_cancel_left]
  · have f : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by
      rw [← Nat.cast_add_one, Nat.floor_natCast]
    rw [polygon]
    dsimp only
    rw [e, f]
    push_cast
    ring

private lemma polygon_start {n : ℕ} {t : ℝ} (ht : t * 4 ^ n ≤ 1 / 2) :
    polygon n t = centre n (hilbert n 0) := by
  have e : max 0 (min (t * 4 ^ n - 1 / 2) ((4 : ℝ) ^ n - 1)) = 0 :=
    max_eq_left ((min_le_left _ _).trans (by linarith))
  rw [polygon]
  dsimp only
  rw [e, Nat.floor_zero]
  simp

private lemma polygon_end {n k : ℕ} (hk : k + 1 = 4 ^ n) {t : ℝ} (ht : k + 1 / 2 ≤ t * 4 ^ n) :
    polygon n t = centre n (hilbert n k) := by
  have hk' : (k : ℝ) + 1 = 4 ^ n := by exact_mod_cast hk
  have e : max 0 (min (t * 4 ^ n - 1 / 2) ((4 : ℝ) ^ n - 1)) = k := by
    rw [min_eq_right (by linarith), max_eq_right (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])]
    linarith
  rw [polygon]
  dsimp only
  rw [e, Nat.floor_natCast]
  simp

private lemma centre_mem (n : ℕ) (p : ℕ × ℕ) : centre n p ∈ box n p := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  rw [mem_box]
  simp only [centre]
  rw [div_mul_cancel₀ _ h.ne', div_mul_cancel₀ _ h.ne']
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Half of the segment to the centre of a neighbouring cell stays in the cell. -/
private lemma half_mem {n : ℕ} {p q : ℕ × ℕ} (h : sqDist p q = 1) {s : ℝ} (h0 : 0 ≤ s)
    (h1 : s ≤ 1 / 2) : centre n p + (s : ℂ) * (centre n q - centre n p) ∈ box n p := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hZ : ((p.1 : ℤ) - q.1) ^ 2 + ((p.2 : ℤ) - q.2) ^ 2 = 1 := by
    rw [← sqDist_cast, h]
    rfl
  have hR : ((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2 = 1 := by exact_mod_cast hZ
  have a1 : |(p.1 : ℝ) - q.1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ((p.2 : ℝ) - q.2)]
  have a2 : |(p.2 : ℝ) - q.2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [sq_nonneg ((p.1 : ℝ) - q.1)]
  rw [abs_le] at a1 a2
  have e1 : (centre n p + (s : ℂ) * (centre n q - centre n p)).re * 2 ^ n =
      p.1 + 1 / 2 + s * (q.1 - p.1) := by
    simp only [centre, add_re, mul_re, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, sub_zero]
    field_simp
    ring
  have e2 : (centre n p + (s : ℂ) * (centre n q - centre n p)).im * 2 ^ n =
      p.2 + 1 / 2 + s * (q.2 - p.2) := by
    simp only [centre, add_im, mul_im, sub_re, sub_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    field_simp
    ring
  rw [mem_box, e1, e2]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- **The polygon spends the time `4^{-n}` in each cell** (§3.A): during the time interval number
`k` it is in the cell number `k`. -/
theorem polygon_mem {n k : ℕ} (hk : k < 4 ^ n) {t : ℝ}
    (ht : t ∈ Icc ((k : ℝ) / 4 ^ n) ((k + 1) / 4 ^ n)) : polygon n t ∈ box n (hilbert n k) := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  obtain ⟨h1, h2⟩ := ht
  rw [div_le_iff₀ h4] at h1
  rw [le_div_iff₀ h4] at h2
  rcases le_total (t * 4 ^ n) (k + 1 / 2) with h | h
  · rcases k with _ | k
    · rw [polygon_start (by push_cast at h; linarith)]
      exact centre_mem _ _
    · push_cast at h h1
      have hs : t * 4 ^ n - k - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have e : t = (k + 1 / 2 + (t * 4 ^ n - k - 1 / 2)) / 4 ^ n := by
        field_simp
        ring
      rw [e, polygon_side hk hs]
      have hd : sqDist (hilbert n (k + 1)) (hilbert n k) = 1 := by
        have := adjacent n k hk
        zify at this ⊢
        rw [sqDist_cast] at this ⊢
        linarith
      have := half_mem (n := n) hd (s := 1 - (t * 4 ^ n - k - 1 / 2)) (by linarith) (by linarith)
      convert this using 1
      push_cast
      ring
  · rcases Nat.lt_or_ge (k + 1) (4 ^ n) with hk1 | hk1
    · have hs : t * 4 ^ n - k - 1 / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have e : t = (k + 1 / 2 + (t * 4 ^ n - k - 1 / 2)) / 4 ^ n := by
        field_simp
        ring
      rw [e, polygon_side hk1 hs]
      exact half_mem (adjacent n k hk1) (by linarith) (by linarith)
    · rw [polygon_end (by omega) h]
      exact centre_mem _ _

/-- Two points of one cell are at most `√2 / 2^n` apart. -/
private lemma box_diam {n : ℕ} {p : ℕ × ℕ} {z w : ℂ} (hz : z ∈ box n p) (hw : w ∈ box n p) :
    ‖z - w‖ ≤ √2 / 2 ^ n := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨⟨a, b⟩, c, d⟩ := mem_box.1 hz
  obtain ⟨⟨a', b'⟩, c', d'⟩ := mem_box.1 hw
  rw [le_div_iff₀ h2]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, ← normSq_eq_norm_sq, normSq_apply]
  simp only [sub_re, sub_im]
  nlinarith

private lemma exists_interval (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < 4 ^ n ∧ t ∈ Icc ((k : ℝ) / 4 ^ n) ((k + 1) / 4 ^ n) := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have h40 : 0 < 4 ^ n := by positivity
  rcases ht.2.lt_or_eq with h1 | rfl
  · have h0 : 0 ≤ t * 4 ^ n := mul_nonneg ht.1 h4.le
    refine ⟨⌊t * 4 ^ n⌋₊, ?_, ?_, ?_⟩
    · rw [Nat.floor_lt h0]
      push_cast
      nlinarith
    · rw [div_le_iff₀ h4]
      exact Nat.floor_le h0
    · rw [le_div_iff₀ h4]
      exact (Nat.lt_floor_add_one _).le
  · have e : ((4 ^ n - 1 : ℕ) : ℝ) = 4 ^ n - 1 := by
      rw [Nat.cast_sub h40]
      push_cast
      rfl
    refine ⟨4 ^ n - 1, by omega, ?_, ?_⟩
    · rw [div_le_iff₀ h4, e]
      linarith
    · rw [le_div_iff₀ h4, e]
      linarith

/-- **Any motion that is in the right cell at the right time is close to the curve** (§3.A): its
distance is at most the diagonal of a cell. -/
theorem close_of_cells {n : ℕ} {h : ℝ → ℂ}
    (hh : ∀ k : ℕ, k < 4 ^ n → ∀ t ∈ Icc ((k : ℝ) / 4 ^ n) ((k + 1) / 4 ^ n),
      h t ∈ box n (hilbert n k))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖h t - curve t‖ ≤ √2 / 2 ^ n := by
  obtain ⟨k, hk, h1⟩ := exists_interval n ht
  exact box_diam (hh k hk t h1) (curve_interval hk ▸ mem_image_of_mem curve h1)

/-- **The polygons converge uniformly to the curve** (§3.A). -/
theorem polygon_tendsto : TendstoUniformlyOn polygon curve atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [tendsto_diag.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm, dist_eq_norm]
  exact (close_of_cells (fun k hk t => polygon_mem hk) ht).trans_lt hn

/-! ## No speed, no length, and a fair share of time for every region -/

private lemma place_sub (n k : ℕ) (z w : ℂ) : ‖place n k z - place n k w‖ = ‖z - w‖ / 2 ^ n := by
  induction n generalizing k with
  | zero => simp [place]
  | succ n ih =>
    rw [place, place, quarter_sub, ih, pow_succ, div_div]

/-- **The curve moves by `√Δt`** between the ends of every time interval number `k`: by `2^{-n}`
in the time `4^{-n}`. -/
theorem ends_of_interval {n k : ℕ} (hk : k < 4 ^ n) :
    ‖curve ((k + 1) / 4 ^ n) - curve (k / 4 ^ n)‖ = 1 / 2 ^ n := by
  have h0 := curve_place hk (s := 0) ⟨le_rfl, zero_le_one⟩
  have h1 := curve_place hk (s := 1) ⟨zero_le_one, le_rfl⟩
  rw [add_zero, motion_curve.start] at h0
  rw [motion_curve.stop] at h1
  rw [h0, h1, place_sub]
  simp

private lemma mem_unit {n k : ℕ} (hk : k ≤ 4 ^ n) : (k : ℝ) / 4 ^ n ∈ Icc (0 : ℝ) 1 := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hk' : (k : ℝ) ≤ 4 ^ n := by exact_mod_cast hk
  exact ⟨by positivity, by rwa [div_le_one h4]⟩

/-- **The curve has infinite length** (§3.A). -/
theorem length_infinite : eVariationOn curve (Icc 0 1) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r : ℝ) (by norm_num : (1 : ℝ) < 2)
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hsum := eVariationOn.sum_le_of_monotoneOn_Iic (f := curve) (s := Icc (0 : ℝ) 1)
    (n := 4 ^ n) (u := fun k => (k : ℝ) / 4 ^ n)
    (fun i _ j _ hij => div_le_div_of_nonneg_right (by exact_mod_cast hij) h4.le)
    (fun i hi => mem_unit hi)
  refine le_trans ?_ hsum
  have e : ∀ k ∈ Finset.range (4 ^ n),
      edist (curve (((k + 1 : ℕ) : ℝ) / 4 ^ n)) (curve ((k : ℝ) / 4 ^ n)) =
        ENNReal.ofReal (1 / 2 ^ n) := by
    intro k hk
    rw [edist_dist, dist_eq_norm, Nat.cast_add_one, ends_of_interval (Finset.mem_range.1 hk)]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_coe_nnreal]
  apply ENNReal.ofReal_le_ofReal
  have e4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  push_cast
  rw [e4]
  field_simp
  exact hn.le

/-- **The curve has no velocity at any moment** (§3.B): it is differentiable nowhere. -/
theorem nowhere_differentiable {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ¬ DifferentiableWithinAt ℝ curve (Icc 0 1) t := by
  intro h
  obtain ⟨C, hC⟩ := h.isBigO_sub.bound
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 hC
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) / 4 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hlim' : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n, hn, hn'⟩ :=
    ((hlim.eventually (gt_mem_nhds hδ)).and (hlim'.eventually (eventually_gt_atTop C))).exists
  obtain ⟨k, hk, h1, h2⟩ := exists_interval n ht
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have h2' : (0 : ℝ) < 2 ^ n := by positivity
  have hlen : ((k : ℝ) + 1) / 4 ^ n = k / 4 ^ n + 1 / 4 ^ n := by rw [add_div]
  have ma : (k : ℝ) / 4 ^ n ∈ Icc (0 : ℝ) 1 := mem_unit hk.le
  have mb : ((k : ℝ) + 1) / 4 ^ n ∈ Icc (0 : ℝ) 1 := by
    have := mem_unit (n := n) (k := k + 1) hk
    push_cast at this
    exact this
  have a := hb ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith, ma⟩
  have b := hb ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith, mb⟩
  simp only [mem_ofPred_eq] at a b
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)] at a
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)] at b
  have c : 1 / 2 ^ n ≤ C * (1 / 4 ^ n) := by
    rw [← ends_of_interval hk]
    calc ‖curve ((k + 1) / 4 ^ n) - curve (k / 4 ^ n)‖
        = ‖(curve ((k + 1) / 4 ^ n) - curve t) - (curve (k / 4 ^ n) - curve t)‖ := by
          congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ C * ((k + 1) / 4 ^ n - t) + C * -(k / 4 ^ n - t) := add_le_add b a
      _ = C * (1 / 4 ^ n) := by rw [hlen]; ring
  have e4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [e4, mul_one_div, div_le_div_iff₀ h2' (by positivity)] at c
  nlinarith

/-- A cell without its right and its upper side. -/
private noncomputable def halfBox (n : ℕ) (p : ℕ × ℕ) : Set ℂ :=
  Ico ((p.1 : ℝ) / 2 ^ n) ((p.1 + 1) / 2 ^ n) ×ℂ Ico ((p.2 : ℝ) / 2 ^ n) ((p.2 + 1) / 2 ^ n)

private lemma volume_prod {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume (s ×ℂ t) = volume s * volume t := by
  have e : s ×ℂ t = measurableEquivRealProd ⁻¹' (s ×ˢ t) := by
    ext z
    simp [mem_reProdIm, measurableEquivRealProd]
  rw [e, volume_preserving_equiv_real_prod.measure_preimage (hs.prod ht).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod]

private lemma measurableSet_prod {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet (s ×ℂ t) :=
  (measurable_re hs).inter (measurable_im ht)

private lemma measurableSet_halfBox (n : ℕ) (p : ℕ × ℕ) : MeasurableSet (halfBox n p) :=
  measurableSet_prod measurableSet_Ico measurableSet_Ico

private lemma volume_halfBox (n : ℕ) (p : ℕ × ℕ) :
    volume (halfBox n p) = ENNReal.ofReal (1 / 4 ^ n) := by
  have e4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [halfBox, volume_prod measurableSet_Ico measurableSet_Ico, Real.volume_Ico, Real.volume_Ico,
    ← sub_div, ← sub_div, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul (by positivity), e4]
  congr 1
  field_simp

/-- The unit square has the area one. -/
theorem volume_square : volume square = 1 := by
  rw [square, volume_prod measurableSet_Icc measurableSet_Icc, Real.volume_Icc]
  simp

private lemma halfBox_disjoint (n : ℕ) {p q : ℕ × ℕ} (h : p ≠ q) :
    Disjoint (halfBox n p) (halfBox n q) := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [Set.disjoint_left]
  intro z hz hw
  simp only [halfBox, mem_reProdIm, mem_Ico, div_le_iff₀ h2, lt_div_iff₀ h2] at hz hw
  obtain ⟨⟨a, b⟩, c, d⟩ := hz
  obtain ⟨⟨a', b'⟩, c', d'⟩ := hw
  apply h
  have e1 : p.1 < q.1 + 1 := by exact_mod_cast a.trans_lt b'
  have e2 : q.1 < p.1 + 1 := by exact_mod_cast a'.trans_lt b
  have e3 : p.2 < q.2 + 1 := by exact_mod_cast c.trans_lt d'
  have e4 : q.2 < p.2 + 1 := by exact_mod_cast c'.trans_lt d
  ext <;> omega

private lemma halfBox_subset (n : ℕ) (p : ℕ × ℕ) : halfBox n p ⊆ box n p := by
  intro z hz
  simp only [halfBox, box, mem_reProdIm] at hz ⊢
  exact ⟨Ico_subset_Icc_self hz.1, Ico_subset_Icc_self hz.2⟩

private lemma box_subset_square {n k : ℕ} (hk : k < 4 ^ n) : box n (hilbert n k) ⊆ square := by
  rw [← curve_interval hk, ← curve_onto]
  apply image_mono
  have := mem_unit (n := n) (k := k + 1) hk
  push_cast at this
  exact Icc_subset_Icc (mem_unit hk.le).1 this.2

/-- Half of the theorem below: a closed set gets at most its share. -/
private lemma closed_share {F : Set ℂ} (hF : IsClosed F) :
    volume (curve ⁻¹' F ∩ Icc 0 1) ≤ volume.restrict square F := by
  classical
  have step : ∀ n : ℕ, volume (curve ⁻¹' F ∩ Icc 0 1) ≤
      volume.restrict square (Metric.cthickening (√2 / 2 ^ n) F) := by
    intro n
    set K := (Finset.range (4 ^ n)).filter fun k => (box n (hilbert n k) ∩ F).Nonempty with hK
    have cover : curve ⁻¹' F ∩ Icc 0 1 ⊆ ⋃ k ∈ K, Icc ((k : ℝ) / 4 ^ n) ((k + 1) / 4 ^ n) := by
      rintro t ⟨h1, h2⟩
      obtain ⟨k, hk, h3⟩ := exists_interval n h2
      refine mem_biUnion (x := k) ?_ h3
      rw [hK]
      simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
      exact ⟨hk, curve t, curve_interval hk ▸ mem_image_of_mem curve h3, h1⟩
    calc volume (curve ⁻¹' F ∩ Icc 0 1)
        ≤ ∑ k ∈ K, volume (Icc ((k : ℝ) / 4 ^ n) ((k + 1) / 4 ^ n)) :=
          (measure_mono cover).trans (measure_biUnion_finset_le _ _)
      _ = ∑ k ∈ K, volume (halfBox n (hilbert n k)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Real.volume_Icc, volume_halfBox, ← sub_div, add_sub_cancel_left]
      _ = volume (⋃ k ∈ K, halfBox n (hilbert n k)) := by
          rw [measure_biUnion_finset]
          · intro i hi j hj hij
            rw [hK] at hi hj
            simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi hj
            exact halfBox_disjoint n fun h => hij (hilbert_inj n i hi.1 j hj.1 h)
          · exact fun k _ => measurableSet_halfBox _ _
      _ ≤ volume.restrict square (Metric.cthickening (√2 / 2 ^ n) F) := by
          rw [Measure.restrict_apply Metric.isClosed_cthickening.measurableSet]
          apply measure_mono
          intro z hz
          rw [mem_iUnion₂] at hz
          obtain ⟨k, hk, hz⟩ := hz
          rw [hK, Finset.mem_filter, Finset.mem_range] at hk
          obtain ⟨hk, w, hw, hwF⟩ := hk
          refine ⟨Metric.mem_cthickening_of_dist_le z w _ F hwF ?_,
            box_subset_square hk (halfBox_subset _ _ hz)⟩
          rw [dist_eq_norm]
          exact box_diam (halfBox_subset _ _ hz) hw
  have fin : IsFiniteMeasure (volume.restrict square) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, volume_square]
    exact ENNReal.one_lt_top
  have lim := (tendsto_measure_cthickening_of_isClosed (μ := volume.restrict square)
    ⟨1, one_pos, measure_ne_top _ _⟩ hF).comp tendsto_diag
  exact ge_of_tendsto lim (Eventually.of_forall step)

private lemma measurableSet_square : MeasurableSet square :=
  measurableSet_prod measurableSet_Icc measurableSet_Icc

/-- The curve carries the measure of time to the measure of area. -/
theorem map_curve : (volume.restrict (Icc (0 : ℝ) 1)).map curve = volume.restrict square := by
  have hm : AEMeasurable curve (volume.restrict (Icc (0 : ℝ) 1)) :=
    curve_continuousOn.aemeasurable measurableSet_Icc
  have f1 : IsFiniteMeasure (volume.restrict square) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, volume_square]
    exact ENNReal.one_lt_top
  have f2 : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) 1)).map curve) :=
    Measure.isFiniteMeasure_map _ _
  refine Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 fun s hs => ?_) ?_
  · rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
    refine iSup₂_le fun F hFs => iSup_le fun hF => ?_
    rw [Measure.map_apply_of_aemeasurable hm hF.measurableSet,
      Measure.restrict_apply' measurableSet_Icc]
    exact (closed_share hF).trans (measure_mono hFs)
  · rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Measure.restrict_apply_univ, volume_square, Real.volume_Icc]
    simp

/-- **A perfectly fair visitor** (§3.A): the time that the curve spends in a set is the area of
the set. -/
theorem fair_visitor {B : Set ℂ} (hB : MeasurableSet B) :
    volume {t | t ∈ Icc (0 : ℝ) 1 ∧ curve t ∈ B} = volume (B ∩ square) := by
  have hm : AEMeasurable curve (volume.restrict (Icc (0 : ℝ) 1)) :=
    curve_continuousOn.aemeasurable measurableSet_Icc
  have h := congrArg (fun μ => μ B) map_curve
  simp only [Measure.map_apply_of_aemeasurable hm hB, Measure.restrict_apply' measurableSet_Icc,
    Measure.restrict_apply hB] at h
  rw [← h]
  congr 1
  ext t
  exact and_comm

/-- **A double integral is an integral over time**: the mean of a function over the square is its
mean along the curve. -/
theorem integral_curve {f : ℂ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict square)) :
    ∫ t in Icc (0 : ℝ) 1, f (curve t) = ∫ z in square, f z := by
  have hm : AEMeasurable curve (volume.restrict (Icc (0 : ℝ) 1)) :=
    curve_continuousOn.aemeasurable measurableSet_Icc
  rw [← map_curve, integral_map hm (by rwa [map_curve])]

/-- The curve is **not one-to-one** (§3.A). -/
theorem not_injective : ¬ InjOn curve (Icc 0 1) := by
  intro h
  have e := h (x₁ := 1 / 6) (x₂ := 1 / 2) (by constructor <;> norm_num)
    (by constructor <;> norm_num)
    (centre_three_times.1.trans centre_three_times.2.1.symm)
  norm_num at e

end HilbertCurve
