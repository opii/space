/-
Series and uniform convergence
(lesson `series_uniform_convergence`).

* A series is the limit of its partial sums (`SumsTo`); Cauchy's criterion,
  the geometric series, `0.999… = 1` (`nines`), the bouncing ball.
* Positive terms: comparison, the ratio and the root test, comparison with an
  integral with both bounds for the rest (`integral_test`), the sums of
  powers, and how slowly the harmonic series grows (`harmonic_slow`).
* Alternating series with the bound by the next term (`alternating`), and
  `1 - 1/2 + 1/3 - … = log 2` from areas (`ln_two`).
* Order: absolute convergence, Cauchy's product, the series of `log 2` with
  `p` positive and `q` negative terms in turn (`blocks`, `rearranged`), and
  Riemann's rearrangement theorem with its greedy proof
  (`riemann_rearrangement`).
* Sequences of functions: pointwise and uniform convergence, what a uniform
  limit keeps (`limit_continuous`, `limit_integral`, `limit_derivative`),
  what a common bound does (`common_bound`), one counterexample for each
  hypothesis, Abel's exception to Cauchy's statement (`abel_exception`),
  Weierstrass's test, geometric steps, and Takagi's function, continuous
  without a derivative at any point (`takagi_nowhere`).
* Power series over `ℝ` and `ℂ`: the radius (`radius_theorem`), derivative and
  integral term by term, uniqueness, the series of the logarithm, the arc
  tangent and `(1 + x) ^ a`, the exponential function, Euler's formula from
  the series (`euler_formula`, `euler_mirror`), and why `1 / (1 + x ^ 2)` has
  the radius `1` (`why_radius_one`).
* Speed: the errors of Leibniz's and of Machin's series for `π`, and of the
  series of `e`.
* The answers of the six exercises (`ex_…`).

The sums run over `k = 0, 1, 2, …`, so a series that the lesson begins with
`k = 1` has `k + 1` in the place of `k` here.
-/
import Mathlib

namespace IntroSeries

open Filter Topology Finset

section General

variable {E : Type*} [NormedAddCommGroup E]

/-- The series `a 0 + a 1 + a 2 + …` **converges and has the sum `s`**: the
partial sums `a 0 + … + a (n - 1)` tend to `s`. The terms may be numbers,
complex numbers, vectors or matrices. -/
def SumsTo (a : ℕ → E) (s : E) : Prop :=
  Tendsto (fun n => ∑ k ∈ range n, a k) atTop (𝓝 s)

/-- The series converges **absolutely**: the series of the absolute values
(of the norms) converges. -/
def AbsConv (a : ℕ → E) : Prop := ∃ s, SumsTo (fun k => ‖a k‖) s

/-- **The definition with `ε`**: from some place on, every partial sum is
closer to `s` than `ε`. -/
theorem sum_definition (a : ℕ → E) (s : E) :
    SumsTo a s ↔
      ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ‖∑ k ∈ range n, a k - s‖ < ε := by
  simp only [SumsTo, Metric.tendsto_atTop, dist_eq_norm]

/-- A series has at most one sum. -/
theorem sum_unique {a : ℕ → E} {s t : E} (hs : SumsTo a s)
    (ht : SumsTo a t) : s = t :=
  tendsto_nhds_unique hs ht

/-- **The first terms do not matter** for convergence: leaving out the first
`N` of them takes their sum away, and nothing else. -/
theorem first_terms (a : ℕ → E) (N : ℕ) (s : E) :
    SumsTo (fun k => a (k + N)) (s - ∑ k ∈ range N, a k) ↔ SumsTo a s := by
  have h : ∀ n, ∑ k ∈ range n, a (k + N) =
      ∑ k ∈ range (n + N), a k - ∑ k ∈ range N, a k := by
    intro n
    rw [add_comm n N, sum_range_add, add_sub_cancel_left]
    simp only [add_comm]
  simp only [SumsTo, h, sub_eq_add_neg]
  rw [tendsto_add_const_iff,
    tendsto_add_atTop_iff_nat (f := fun n => ∑ k ∈ range n, a k)]

/-- Convergent series may be added term by term, and multiplied by a
number. -/
theorem sum_linear {K : Type*} [NormedField K] [NormedSpace K E]
    {a b : ℕ → E} {s t : E} (hs : SumsTo a s) (ht : SumsTo b t) (c : K) :
    SumsTo (fun k => a k + b k) (s + t) ∧
      SumsTo (fun k => c • a k) (c • s) := by
  constructor
  · simpa only [SumsTo, sum_add_distrib] using hs.add ht
  · simpa only [SumsTo, smul_sum] using hs.const_smul c

/-- **The terms of a convergent series tend to `0`**: the term is the
difference of two partial sums. -/
theorem terms_to_zero {a : ℕ → E} {s : E} (h : SumsTo a s) :
    Tendsto a atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ∑ k ∈ range (n + 1), a k) atTop (𝓝 s) :=
    h.comp (tendsto_add_atTop_nat 1)
  simpa [sum_range_succ] using h1.sub h

/-- **Cauchy's criterion.** The series converges exactly when every block of
terms that begins late enough has a small sum. -/
theorem cauchy_criterion [CompleteSpace E] (a : ℕ → E) :
    (∃ s, SumsTo a s) ↔ ∀ ε > 0, ∃ n₀, ∀ m n, n₀ ≤ m → m ≤ n →
      ‖∑ k ∈ Ico m n, a k‖ < ε := by
  constructor
  · rintro ⟨s, h⟩ ε hε
    obtain ⟨n₀, h₀⟩ := Metric.cauchySeq_iff.mp h.cauchySeq ε hε
    refine ⟨n₀, fun m n hm hmn => ?_⟩
    rw [sum_Ico_eq_sub _ hmn, ← dist_eq_norm]
    exact h₀ n (hm.trans hmn) m hm
  · intro h
    apply cauchySeq_tendsto_of_complete
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n₀, h₀⟩ := h ε hε
    refine ⟨n₀, fun n hn => ?_⟩
    rw [dist_eq_norm, ← sum_Ico_eq_sub _ hn]
    exact h₀ n₀ n le_rfl hn

private lemma absConv_iff {a : ℕ → E} :
    AbsConv a ↔ Summable fun k => ‖a k‖ := by
  constructor
  · rintro ⟨s, h⟩
    exact ((hasSum_iff_tendsto_nat_of_nonneg (fun k => norm_nonneg _) s).mpr
      h).summable
  · exact fun h => ⟨_, h.hasSum.tendsto_sum_nat⟩

end General

/-! ### The geometric series -/

section Geometric

variable {K : Type*} [NormedField K]

/-- The sum of the first `n` powers of `q ≠ 1`. -/
theorem geometric_partial {q : K} (hq : q ≠ 1) (n : ℕ) :
    ∑ k ∈ range n, q ^ k = (1 - q ^ n) / (1 - q) := by
  rw [geom_sum_eq hq, ← neg_sub (q ^ n), ← neg_sub q, neg_div_neg_eq]

/-- **The geometric series**, for real and for complex `q`: it has the sum
`1 / (1 - q)` if `|q| < 1`, and it diverges if `|q| ≥ 1`. -/
theorem geometric_series (q : K) :
    (‖q‖ < 1 → SumsTo (fun k => q ^ k) (1 / (1 - q))) ∧
      (1 ≤ ‖q‖ → ¬ ∃ s, SumsTo (fun k => q ^ k) s) := by
  constructor
  · intro h
    have hq : q ≠ 1 := by
      rintro rfl
      simp at h
    have h0 := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
    have h1 := (tendsto_const_nhds (x := (1 : K))).sub h0
    rw [sub_zero] at h1
    simpa only [SumsTo, geometric_partial hq] using h1.div_const (1 - q)
  · rintro h ⟨s, hs⟩
    have h0 := (terms_to_zero hs).norm
    simp only [norm_pow, norm_zero] at h0
    have h1 : ∀ n : ℕ, 1 ≤ ‖q‖ ^ n := fun n => one_le_pow₀ h
    exact absurd (ge_of_tendsto' h0 h1) (by norm_num)

/-- **The doll inside the doll.** If the geometric series has a sum `S`, then
`S = 1 + q S`. For `q = 2` this would say `S = -1`: the equation may be used
only when the sum exists. -/
theorem doll {q S : K} (h : SumsTo (fun k => q ^ k) S) : S = 1 + q * S := by
  have h1 : SumsTo (fun k => q ^ (k + 1)) (S - ∑ k ∈ range 1, q ^ k) :=
    (first_terms _ 1 S).mpr h
  have h2 : SumsTo (fun k => q * q ^ k) (q * S) := by
    simpa only [smul_eq_mul] using (sum_linear h h q).2
  have h3 : S - ∑ k ∈ range 1, q ^ k = q * S :=
    sum_unique h1 (by simpa only [pow_succ'] using h2)
  rw [sum_range_one, pow_zero] at h3
  rw [← h3]
  ring

end Geometric

/-- **`0.999… = 1`**: the geometric series with `q = 1/10`, times `9/10`. -/
theorem nines : SumsTo (fun k : ℕ => (9 : ℝ) / 10 ^ (k + 1)) 1 := by
  have h := (geometric_series (1 / 10 : ℝ)).1
    (by rw [Real.norm_of_nonneg (by norm_num)]; norm_num)
  have h2 := (sum_linear h h (9 / 10 : ℝ)).2
  rw [show (9 / 10 : ℝ) • (1 / (1 - 1 / 10) : ℝ) = 1 by norm_num] at h2
  refine h2.congr fun n => sum_congr rfl fun k _ => ?_
  change (9 / 10 : ℝ) * (1 / 10) ^ k = 9 / 10 ^ (k + 1)
  rw [one_div, inv_pow, pow_succ]
  field_simp

/-- **The bouncing ball.** Dropped from `1` m, it rises after every bounce to
`3/4` of the height before. The ways up and down add up to `6` m, so the
whole way is `7` m. The fall from the height `h` takes `√(2 h / g)`, the way
up and down twice as much; with `g = 9.81` all the bounces are over after
`(7 + 4 √3) √(2/g)` seconds, between `6.288` and `6.289`. -/
theorem bouncing_ball :
    SumsTo (fun k => 2 * (3 / 4 : ℝ) ^ (k + 1)) 6 ∧
    SumsTo (fun k => 2 * √(2 * (3 / 4 : ℝ) ^ (k + 1) / 9.81))
      ((7 + 4 * √3) * √(2 / 9.81) - √(2 / 9.81)) ∧
    6.288 < (7 + 4 * √3) * √(2 / 9.81) ∧
    (7 + 4 * √3) * √(2 / 9.81) < 6.289 := by
  have s3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have s0 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have l3 : 1.732 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u3 : √3 < 1.73206 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have lg : 0.4515 < √(2 / 9.81) := Real.lt_sqrt_of_sq_lt (by norm_num)
  have ug : √(2 / 9.81) < 0.451525 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (geometric_series (3 / 4 : ℝ)).1 (by
      rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num)
    have h1 := (sum_linear h h (3 / 2 : ℝ)).2
    have e : (3 / 2 : ℝ) • (1 / (1 - 3 / 4 : ℝ)) = 6 := by norm_num
    rw [e] at h1
    refine h1.congr fun n => sum_congr rfl fun k _ => ?_
    simp only [smul_eq_mul, pow_succ]
    ring
  · have hq : ‖√3 / 2‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h := (geometric_series (√3 / 2)).1 hq
    have h1 := (sum_linear h h (√3 * √(2 / 9.81))).2
    have e : (√3 * √(2 / 9.81)) • (1 / (1 - √3 / 2)) =
        (7 + 4 * √3) * √(2 / 9.81) - √(2 / 9.81) := by
      have : 2 - √3 ≠ 0 := by linarith
      have h2 : 1 / (1 - √3 / 2) = 2 * (2 + √3) := by
        rw [div_eq_iff (by linarith)]
        nlinarith
      rw [smul_eq_mul, h2]
      linear_combination (2 * √(2 / 9.81)) * s3
    rw [e] at h1
    refine h1.congr fun n => sum_congr rfl fun k _ => ?_
    have e1 : 2 * (3 / 4 : ℝ) ^ (k + 1) / 9.81 =
        ((√3 / 2) ^ (k + 1)) ^ 2 * (2 / 9.81) := by
      have e2 : (√3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, s3]; norm_num
      rw [← pow_mul, mul_comm (k + 1) 2, pow_mul, e2]
      ring
    simp only [smul_eq_mul]
    rw [e1, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity),
      pow_succ]
    ring
  · have h1 : (7 + 4 * 1.732) * 0.4515 < (7 + 4 * √3) * √(2 / 9.81) :=
      mul_lt_mul'' (by linarith) lg (by norm_num) (by norm_num)
    linarith
  · have h1 : (7 + 4 * √3) * √(2 / 9.81) < (7 + 4 * 1.73206) * 0.451525 :=
      mul_lt_mul'' (by linarith) ug (by positivity) (by positivity)
    linarith

/-! ### Series with positive terms -/

section Positive

/-- **Positive terms.** The partial sums grow, so the series converges
exactly when they are bounded, and the sum is their supremum. -/
theorem positive_terms {a : ℕ → ℝ} (h : ∀ k, 0 ≤ a k) :
    ((∃ s, SumsTo a s) ↔ ∃ M, ∀ n, ∑ k ∈ range n, a k ≤ M) ∧
      ∀ s, SumsTo a s → IsLUB (Set.range fun n => ∑ k ∈ range n, a k) s := by
  have hm : Monotone fun n => ∑ k ∈ range n, a k :=
    monotone_nat_of_le_succ fun n => by
      rw [sum_range_succ]; linarith [h n]
  refine ⟨⟨?_, ?_⟩, fun s hs => isLUB_of_tendsto_atTop hm hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, fun n => hm.ge_of_tendsto hs n⟩
  · rintro ⟨M, hM⟩
    exact ⟨_, tendsto_atTop_ciSup hm ⟨M, by rintro _ ⟨n, rfl⟩; exact hM n⟩⟩

variable {E : Type*} [NormedAddCommGroup E]

private lemma sumsTo_of_absConv [CompleteSpace E] {a : ℕ → E}
    (h : AbsConv a) :
    ∃ s, SumsTo a s :=
  ⟨_, (Summable.of_norm (absConv_iff.mp h)).hasSum.tendsto_sum_nat⟩

/-- **The comparison test.** If `|a k| ≤ C · b k` from some place on, and the
series of the `b k` converges, then the series of the `a k` converges
absolutely. -/
theorem comparison {a : ℕ → E} {b : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ k in atTop, ‖a k‖ ≤ C * b k) (hb : AbsConv b) : AbsConv a := by
  rw [absConv_iff] at hb ⊢
  have hb' : Summable fun k => C * b k :=
    (Summable.of_norm hb).mul_left C
  refine Summable.of_norm_bounded_eventually_nat hb' ?_
  simpa only [norm_norm] using h

/-- **The comparison test, for divergence.** If `0 ≤ b k ≤ a k` from some
place on and the series of the `b k` diverges, then so does the other. -/
theorem comparison_divergent {a b : ℕ → ℝ}
    (h : ∀ᶠ k in atTop, 0 ≤ b k ∧ b k ≤ a k) (hb : ¬ ∃ s, SumsTo b s) :
    ¬ ∃ s, SumsTo a s := by
  rintro ⟨s, hs⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have h1 := (first_terms a N s).mpr hs
  have p : ∀ k, 0 ≤ b (k + N) := fun k => (hN _ (by omega)).1
  have q : ∀ k, b (k + N) ≤ a (k + N) := fun k => (hN _ (by omega)).2
  obtain ⟨M, hM⟩ := (positive_terms fun k => (p k).trans (q k)).1.mp ⟨_, h1⟩
  obtain ⟨t, ht⟩ := (positive_terms p).1.mpr
    ⟨M, fun n => (sum_le_sum fun k _ => q k).trans (hM n)⟩
  refine hb ⟨t + ∑ k ∈ range N, b k, (first_terms b N _).mp ?_⟩
  simpa using ht

/-- **The ratio test.** Let `|a (k + 1)| / |a k|` tend to `L`. For `L < 1` the
series converges absolutely; for `L > 1` its terms do not tend to `0`, and it
diverges. -/
theorem ratio_test {a : ℕ → E} {L : ℝ} (h0 : ∀ᶠ k in atTop, a k ≠ 0)
    (h : Tendsto (fun k => ‖a (k + 1)‖ / ‖a k‖) atTop (𝓝 L)) :
    (L < 1 → AbsConv a) ∧
      (1 < L → ¬ Tendsto a atTop (𝓝 0) ∧ ¬ ∃ s, SumsTo a s) := by
  constructor
  · intro hL
    rw [absConv_iff]
    refine summable_of_ratio_test_tendsto_lt_one hL
      (h0.mono fun k hk => norm_ne_zero_iff.mpr hk) ?_
    simpa only [norm_norm] using h
  · intro hL
    have key : ¬ Tendsto a atTop (𝓝 0) := by
      intro ht
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (h0.and (h.eventually (lt_mem_nhds hL)))
      have grow : ∀ n, ‖a N‖ ≤ ‖a (N + n)‖ := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          have h1 := (hN (N + n) (by omega)).2
          have h2 := norm_pos_iff.mpr (hN (N + n) (by omega)).1
          rw [lt_div_iff₀ h2, one_mul] at h1
          exact ih.trans h1.le
      have h3 : Tendsto (fun n => ‖a (N + n)‖) atTop (𝓝 0) := by
        have := (ht.comp (tendsto_add_atTop_nat N)).norm
        simpa [Function.comp_def, add_comm] using this
      have h4 := ge_of_tendsto' h3 grow
      exact absurd (norm_pos_iff.mpr (hN N le_rfl).1) (not_lt.mpr h4)
    exact ⟨key, fun ⟨s, hs⟩ => key (terms_to_zero hs)⟩

/-- **The root test**, with `|a k| ^ (1 / k)` in place of the ratio. -/
theorem root_test {a : ℕ → E} {L : ℝ}
    (h : Tendsto (fun k : ℕ => ‖a k‖ ^ (1 / (k : ℝ))) atTop (𝓝 L)) :
    (L < 1 → AbsConv a) ∧
      (1 < L → ¬ Tendsto a atTop (𝓝 0) ∧ ¬ ∃ s, SumsTo a s) := by
  have pw : ∀ k : ℕ, 1 ≤ k → (‖a k‖ ^ (1 / (k : ℝ))) ^ k = ‖a k‖ := by
    intro k hk
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      one_div_mul_cancel (by positivity), Real.rpow_one]
  constructor
  · intro hL
    obtain ⟨q, h1, h2⟩ := exists_between hL
    have q0 : 0 ≤ max q 0 := le_max_right _ _
    have q1 : max q 0 < 1 := max_lt h2 one_pos
    have hg : AbsConv fun k => (max q 0) ^ k := by
      rw [absConv_iff]
      simpa [abs_of_nonneg q0] using summable_geometric_of_lt_one q0 q1
    refine comparison (C := 1) ?_ hg
    filter_upwards [h.eventually (gt_mem_nhds h1), eventually_ge_atTop 1]
      with k hk hk1
    rw [one_mul, ← pw k hk1]
    exact pow_le_pow_left₀ (by positivity) (hk.le.trans (le_max_left _ _)) k
  · intro hL
    have key : ¬ Tendsto a atTop (𝓝 0) := by
      intro ht
      have h1 : ∀ᶠ k : ℕ in atTop, 1 ≤ ‖a k‖ := by
        filter_upwards [h.eventually (lt_mem_nhds hL), eventually_ge_atTop 1]
          with k hk hk1
        rw [← pw k hk1]
        exact one_le_pow₀ hk.le
      have h2 := ge_of_tendsto ht.norm h1
      rw [norm_zero] at h2
      exact absurd h2 (by norm_num)
    exact ⟨key, fun ⟨s, hs⟩ => key (terms_to_zero hs)⟩

end Positive

/-! ### Comparison with an integral -/

section Integral

open intervalIntegral

/-- The **improper integral** of `f` from `a` to `∞` has the value `I`: the
integrals from `a` to `b` tend to `I`. -/
def ImproperIntegral (f : ℝ → ℝ) (a I : ℝ) : Prop :=
  Tendsto (fun b => ∫ x in a..b, f x) atTop (𝓝 I)

variable {f : ℝ → ℝ}

private lemma anti_int (hf : AntitoneOn f (Set.Ici 1)) {a b : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  (hf.mono fun x hx => by
    rcases Set.mem_uIcc.mp hx with h | h
    · exact ha.trans h.1
    · exact hb.trans h.1).intervalIntegrable

private lemma int_mono (h0 : ∀ x ≥ 1, 0 ≤ f x)
    (hf : AntitoneOn f (Set.Ici 1)) {a b c : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) : ∫ x in a..b, f x ≤ ∫ x in a..c, f x := by
  rw [← integral_add_adjacent_intervals (anti_int hf ha (ha.trans hab))
    (anti_int hf (ha.trans hab) (ha.trans (hab.trans hbc)))]
  have : 0 ≤ ∫ x in b..c, f x := integral_nonneg hbc fun x hx =>
    h0 x (ha.trans (hab.trans hx.1))
  linarith

/-- **One column.** For a decreasing `f` the area over `[n, m]` lies between
the sum of the values at the right ends and the sum at the left ends. -/
theorem columns (hf : AntitoneOn f (Set.Ici 1)) {n m : ℕ} (hn : 1 ≤ n)
    (hnm : n ≤ m) :
    ∑ k ∈ Ico n m, f (k + 1) ≤ ∫ x in (n : ℝ)..m, f x ∧
      ∫ x in (n : ℝ)..m, f x ≤ ∑ k ∈ Ico n m, f k := by
  have h : AntitoneOn f (Set.Icc (n : ℝ) m) := hf.mono fun x hx =>
    (Nat.one_le_cast.mpr hn).trans hx.1
  constructor
  · have := h.sum_le_integral_Ico hnm
    simpa using this
  · exact h.integral_le_sum_Ico hnm

/-- **Comparison with an integral.** Let `f ≥ 0` decrease on `[1, ∞)`. The
series `f 1 + f 2 + …` converges exactly when the improper integral of `f`
does. And if it has the sum `s`, then the rest after `n` terms lies between
the integrals from `n + 1` and from `n`. -/
theorem integral_test (h0 : ∀ x ≥ 1, 0 ≤ f x)
    (hf : AntitoneOn f (Set.Ici 1)) :
    ((∃ s, SumsTo (fun k : ℕ => f (k + 1)) s) ↔
      ∃ I, ImproperIntegral f 1 I) ∧
    ∀ s, SumsTo (fun k : ℕ => f (k + 1)) s → ∀ n : ℕ, 1 ≤ n →
      ∃ I J, ImproperIntegral f (n + 1) I ∧ ImproperIntegral f n J ∧
        I ≤ s - ∑ k ∈ range n, f (k + 1) ∧
        s - ∑ k ∈ range n, f (k + 1) ≤ J := by
  have p0 : ∀ k : ℕ, 0 ≤ f (k + 1) := fun k => h0 _ (by simp)
  have sIco : ∀ n m : ℕ, 1 ≤ n → n ≤ m → ∑ k ∈ Ico n m, f (k + 1) =
      ∑ k ∈ range m, f (k + 1) - ∑ k ∈ range n, f (k + 1) :=
    fun n m _ hm => sum_Ico_eq_sub _ hm
  have shift : ∀ n m : ℕ, ∑ k ∈ Ico (n + 1) (m + 1), f k =
      ∑ k ∈ Ico n m, f (k + 1) := by
    intro n m
    rw [← sum_Ico_add' (fun k : ℕ => f k) n m 1]
    simp
  -- a bounded increasing integral has a limit
  have lim : ∀ a M : ℝ, 1 ≤ a → (∀ m : ℕ, a ≤ m →
      ∫ x in a..(m : ℝ), f x ≤ M) →
      ∃ I, ImproperIntegral f a I ∧ I ≤ M ∧
        ∀ b, a ≤ b → ∫ x in a..b, f x ≤ I := by
    intro a M ha hM
    have hb : ∀ b, a ≤ b → ∫ x in a..b, f x ≤ M := by
      intro b hab
      obtain ⟨m, hm⟩ := exists_nat_ge b
      exact (int_mono h0 hf ha hab hm).trans (hM m (hab.trans hm))
    have hmono : Monotone fun b => ∫ x in a..max a b, f x := by
      intro b c hbc
      exact int_mono h0 hf ha (le_max_left _ _) (max_le_max le_rfl hbc)
    have hbd : BddAbove (Set.range fun b => ∫ x in a..max a b, f x) :=
      ⟨M, by rintro _ ⟨b, rfl⟩; exact hb _ (le_max_left _ _)⟩
    have ht := tendsto_atTop_ciSup hmono hbd
    refine ⟨_, ht.congr' ?_, ciSup_le fun b => hb _ (le_max_left _ _), ?_⟩
    · filter_upwards [eventually_ge_atTop a] with b hab
      rw [max_eq_right hab]
    · intro b hab
      have := le_ciSup hbd b
      simpa only [max_eq_right hab] using this
  constructor
  · constructor
    · rintro ⟨s, hs⟩
      obtain ⟨M, hM⟩ := (positive_terms p0).1.mp ⟨s, hs⟩
      obtain ⟨I, hI, _⟩ := lim 1 M le_rfl fun m hm => by
        have hm' : 1 ≤ m := by exact_mod_cast hm
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have h1 := (columns hf le_rfl hm').2
        rw [show (1 : ℕ) = 0 + 1 from rfl, shift] at h1
        rw [← range_eq_Ico] at h1
        have h2 := hM j
        push_cast at h1 ⊢
        linarith
      exact ⟨I, hI⟩
    · rintro ⟨I, hI⟩
      have hle : ∀ m : ℕ, 1 ≤ m → ∫ x in (1 : ℝ)..m, f x ≤ I := by
        intro m hm
        refine ge_of_tendsto hI ?_
        filter_upwards [eventually_ge_atTop (m : ℝ)] with b hb
        exact int_mono h0 hf le_rfl (by exact_mod_cast hm) hb
      refine (positive_terms p0).1.mpr ⟨f 1 + I, fun n => ?_⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 := hle 1 le_rfl
        simp only [Nat.cast_one, integral_same] at h1
        have := h0 1 le_rfl
        simp only [range_zero, sum_empty]
        linarith
      · have h1 := (columns hf le_rfl hn).1
        rw [sIco 1 n le_rfl hn] at h1
        have h2 := hle n hn
        simp only [sum_range_one, Nat.cast_zero, zero_add,
          Nat.cast_one] at h1
        linarith
  · intro s hs n hn
    have hsM := (positive_terms p0).2 s hs
    have le_s : ∀ m, ∑ k ∈ range m, f (k + 1) ≤ s := fun m =>
      hsM.1 ⟨m, rfl⟩
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    obtain ⟨I, hI, hI1, -⟩ := lim (n + 1)
      (s - ∑ k ∈ range n, f (k + 1)) (by linarith) fun m hm => by
        have hm' : n + 1 ≤ m := by exact_mod_cast hm
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have h1 := (columns hf (n := n + 1) (by omega) hm').2
        rw [shift, sIco n j hn (by omega)] at h1
        have h2 := le_s j
        push_cast at h1 ⊢
        linarith
    obtain ⟨J₀, hJ₀⟩ : ∃ J, ImproperIntegral f 1 J := by
      obtain ⟨J, hJ, _⟩ := lim 1 s le_rfl fun m hm => by
        have hm' : 1 ≤ m := by exact_mod_cast hm
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        have h1 := (columns hf le_rfl hm').2
        rw [show (1 : ℕ) = 0 + 1 from rfl, shift] at h1
        rw [← range_eq_Ico] at h1
        have h2 := le_s j
        push_cast at h1 ⊢
        linarith
      exact ⟨J, hJ⟩
    have hJ : ImproperIntegral f n (J₀ - ∫ x in (1 : ℝ)..n, f x) := by
      refine (hJ₀.sub_const _).congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
      rw [← integral_add_adjacent_intervals (anti_int hf le_rfl hn')
        (anti_int hf hn' hb)]
      ring
    refine ⟨I, _, hI, hJ, hI1, ?_⟩
    have up : ∀ m : ℕ, n ≤ m → ∑ k ∈ range m, f (k + 1) -
        ∑ k ∈ range n, f (k + 1) ≤ J₀ - ∫ x in (1 : ℝ)..n, f x := by
      intro m hm
      have h1 := (columns hf hn hm).1
      rw [sIco n m hn hm] at h1
      refine h1.trans (ge_of_tendsto hJ ?_)
      filter_upwards [eventually_ge_atTop (m : ℝ)] with b hb
      exact int_mono h0 hf hn' (by exact_mod_cast hm) hb
    refine le_of_tendsto (hs.sub_const _) ?_
    filter_upwards [eventually_ge_atTop n] with m hm using up m hm

end Integral

/-! ### Powers, and the slow divergence of the harmonic series -/

section Powers

open intervalIntegral

private lemma conv_iff_summable {a : ℕ → ℝ} (h : ∀ k, 0 ≤ a k) :
    (∃ s, SumsTo a s) ↔ Summable a := by
  constructor
  · rintro ⟨s, hs⟩
    exact ((hasSum_iff_tendsto_nat_of_nonneg h s).mpr hs).summable
  · exact fun hs => ⟨_, hs.hasSum.tendsto_sum_nat⟩

/-- **The sums of powers.** `1 + 1 / 2 ^ p + 1 / 3 ^ p + …` converges exactly
for `p > 1`. -/
theorem power_sums (p : ℝ) :
    (∃ s, SumsTo (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ p) s) ↔ 1 < p := by
  have h := summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ p) 1
  rw [conv_iff_summable fun k => by positivity,
    ← Real.summable_one_div_nat_rpow, ← h]
  simp only [Nat.cast_add, Nat.cast_one]

/-- The integral behind the last theorem: for `p ≠ 1` the area under
`x ^ (-p)` from `1` to `b` is `(b ^ (1 - p) - 1) / (1 - p)`, for `p = 1` it is
`log b`. -/
theorem power_integral (p : ℝ) {b : ℝ} (hb : 1 ≤ b) :
    (p ≠ 1 → ∫ x in (1 : ℝ)..b, x ^ (-p) = (b ^ (1 - p) - 1) / (1 - p)) ∧
      ∫ x in (1 : ℝ)..b, x⁻¹ = Real.log b := by
  have h0 : (0 : ℝ) ∉ Set.uIcc 1 b := by
    rw [Set.uIcc_of_le hb]
    exact fun h => absurd h.1 (by norm_num)
  constructor
  · intro hp
    rw [integral_rpow (Or.inr ⟨fun h => hp (by linarith), h0⟩),
      Real.one_rpow, show -p + 1 = 1 - p by ring]
  · rw [integral_inv h0, div_one]

/-- **The harmonic series diverges, but slowly**: its partial sums grow like
the logarithm, and more than `10 ^ 42` terms are needed to pass `100`. -/
theorem harmonic_slow :
    (¬ ∃ s, SumsTo (fun k : ℕ => 1 / ((k : ℝ) + 1)) s) ∧
    (∀ n : ℕ, 1 ≤ n → Real.log (n + 1) ≤ ∑ k ∈ range n, 1 / ((k : ℝ) + 1) ∧
      ∑ k ∈ range n, 1 / ((k : ℝ) + 1) ≤ 1 + Real.log n) ∧
    ∀ n : ℕ, 100 ≤ ∑ k ∈ range n, 1 / ((k : ℝ) + 1) → 10 ^ 42 < (n : ℝ) := by
  have e : ∀ n : ℕ, ((harmonic n : ℚ) : ℝ) =
      ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
    intro n
    simp [harmonic]
  refine ⟨?_, fun n _ => ⟨?_, ?_⟩, ?_⟩
  · have h := (power_sums 1).not.mpr (lt_irrefl 1)
    simpa only [Real.rpow_one] using h
  · have := log_add_one_le_harmonic n
    rw [e] at this
    exact_mod_cast this
  · have := harmonic_le_one_add_log n
    rwa [e] at this
  · intro n hn
    have h1 := harmonic_le_one_add_log n
    rw [e] at h1
    have h2 : 99 ≤ Real.log n := by linarith
    have h3 : 0 < (n : ℝ) := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp at h2
        linarith
      · exact_mod_cast h
    have h4 : Real.exp 99 ≤ n := (Real.le_log_iff_exp_le h3).mp h2
    have h5 : Real.exp 99 = Real.exp 1 ^ 99 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h6 : ∀ m : ℕ, m ≠ 0 → (2.7 : ℝ) ^ m < Real.exp 1 ^ m := fun m hm =>
      pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9)
        (by norm_num) hm
    have h7 : ∀ m : ℕ, m = 99 → (10 : ℝ) ^ 42 < 2.7 ^ m := by
      rintro _ rfl; norm_num
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 99 := ⟨_, rfl⟩
    have h8 := (h7 m hm).trans (h6 m (by omega))
    rw [hm, ← h5] at h8
    exact h8.trans_le h4

/-- **The limit `1` decides nothing**: for `1 / k` and for `1 / k ^ 2` the
ratios tend to `1`, and the first series diverges, the second converges. -/
theorem ratio_undecided :
    Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1 + 1) / (1 / ((k : ℝ) + 1))) atTop
      (𝓝 1) ∧
    Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1 + 1) ^ 2 / (1 / ((k : ℝ) + 1) ^ 2))
      atTop (𝓝 1) ∧
    (¬ ∃ s, SumsTo (fun k : ℕ => 1 / ((k : ℝ) + 1)) s) ∧
    ∃ s, SumsTo (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) s := by
  have h : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1 + 1) / (1 / ((k : ℝ) + 1)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)) atTop
        (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub ((tendsto_one_div_add_atTop_nhds_zero_nat
        (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
    rw [sub_zero] at h1
    refine h1.congr fun k => ?_
    push_cast
    field_simp
    ring
  refine ⟨h, ?_, harmonic_slow.1, ?_⟩
  · have h2 := h.pow 2
    rw [one_pow] at h2
    refine h2.congr fun k => ?_
    field_simp
  · have := (power_sums 2).mpr one_lt_two
    simpa only [Real.rpow_ofNat] using this

/-- The area under `1 / x ^ 2` from `a` to infinity is `1 / a`. -/
theorem square_integral {a : ℝ} (ha : 0 < a) :
    ImproperIntegral (fun x => 1 / x ^ 2) a (1 / a) := by
  have h1 : Tendsto (fun b : ℝ => 1 / a - 1 / b) atTop (𝓝 (1 / a - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop a] with b hb
  have h0 : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hb] at hx
    linarith [hx.1]
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x => -x⁻¹)
      (1 / x ^ 2) x := fun x hx =>
    (hasDerivAt_inv (h0 x hx)).fun_neg.congr_deriv (by ring)
  have hc : ContinuousOn (fun x : ℝ => 1 / x ^ 2) (Set.uIcc a b) :=
    continuousOn_const.div (continuous_pow 2).continuousOn
      fun x hx => pow_ne_zero 2 (h0 x hx)
  rw [integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  ring

/-- **Ten terms of `1 + 1/4 + 1/9 + …`.** They make `1.5497…`. The rest lies
between the integrals `1/11` and `1/10` of `1 / x ^ 2`, so the sum lies
between `1.6406` and `1.6498`. It is `π ^ 2 / 6 = 1.6449…`. -/
theorem square_sum :
    SumsTo (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) ∧
    1.5497 < ∑ k ∈ range 10, 1 / ((k : ℝ) + 1) ^ 2 ∧
    ∑ k ∈ range 10, 1 / ((k : ℝ) + 1) ^ 2 < 1.5498 ∧
    ∀ s, SumsTo (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) s →
      1.6406 < s ∧ s < 1.6498 := by
  have s1 : 1.5497 < ∑ k ∈ range 10, 1 / ((k : ℝ) + 1) ^ 2 := by
    simp only [sum_range_succ, range_zero, sum_empty]; norm_num
  have s2 : ∑ k ∈ range 10, 1 / ((k : ℝ) + 1) ^ 2 < 1.5498 := by
    simp only [sum_range_succ, range_zero, sum_empty]; norm_num
  refine ⟨?_, s1, s2, ?_⟩
  · have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa [SumsTo] using h.tendsto_sum_nat
  · intro s hs
    have hf : AntitoneOn (fun x : ℝ => 1 / x ^ 2) (Set.Ici 1) := by
      intro x hx y hy hxy
      have hx' : (1 : ℝ) ≤ x := hx
      exact one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by linarith) hxy 2)
    obtain ⟨I, J, hI, hJ, h1, h2⟩ := (integral_test
      (fun x _ => by positivity) hf).2 s hs 10 (by norm_num)
    have eI : I = 1 / 11 := by
      refine tendsto_nhds_unique hI ?_
      have := square_integral (a := 11) (by norm_num)
      rwa [show ((10 : ℕ) : ℝ) + 1 = 11 by norm_num]
    have eJ : J = 1 / 10 := by
      refine tendsto_nhds_unique hJ ?_
      have := square_integral (a := 10) (by norm_num)
      rwa [show ((10 : ℕ) : ℝ) = 10 by norm_num]
    have s3 : 1.54976 < ∑ k ∈ range 10, 1 / ((k : ℝ) + 1) ^ 2 := by
      simp only [sum_range_succ, range_zero, sum_empty]; norm_num
    rw [eI] at h1
    rw [eJ] at h2
    constructor <;> linarith

end Powers

/-! ### Alternating series -/

section Alternating

/-- **Alternating series.** Let `a 0 ≥ a 1 ≥ a 2 ≥ …` tend to `0`. Then
`a 0 - a 1 + a 2 - …` converges, and what is missing after `n` terms has the
sign of the next term and is not larger than it. -/
theorem alternating {a : ℕ → ℝ} (ha : Antitone a)
    (h0 : Tendsto a atTop (𝓝 0)) :
    ∃ s, SumsTo (fun k => (-1) ^ k * a k) s ∧
      ∀ n, 0 ≤ (-1) ^ n * (s - ∑ k ∈ range n, (-1) ^ k * a k) ∧
        (-1) ^ n * (s - ∑ k ∈ range n, (-1) ^ k * a k) ≤ a n := by
  obtain ⟨s, hs⟩ := ha.tendsto_alternating_series_of_tendsto_zero h0
  refine ⟨s, hs, fun n => ?_⟩
  have up := ha.tendsto_le_alternating_series hs
  have lo := ha.alternating_series_le_tendsto hs
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have h1 := lo m
    have h2 := up m
    rw [sum_range_succ] at h2
    simp only [pow_mul, neg_one_sq, one_pow, one_mul] at h1 h2 ⊢
    constructor <;> linarith
  · have h1 := up m
    have h2 := lo (m + 1)
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ] at h2
    have e : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [e] at h2 ⊢
    constructor <;> linarith

/-- **"Decreasing" is needed.** In `1 - 1/2 + 1/2 - 1/4 + 1/3 - 1/8 + …` the
signs alternate and the terms tend to `0`. But the positive terms are the
harmonic series, the negative ones a geometric series, and the whole
diverges. -/
theorem alternating_hypothesis :
    let a : ℕ → ℝ := fun k =>
      if Even k then 1 / ((k / 2 : ℕ) + 1 : ℝ) else 1 / 2 ^ (k / 2 + 1)
    (∀ k, 0 < a k) ∧ Tendsto a atTop (𝓝 0) ∧
      ¬ ∃ s, SumsTo (fun k => (-1) ^ k * a k) s := by
  intro a
  have ae : ∀ m, a (2 * m) = 1 / ((m : ℝ) + 1) := by
    intro m
    simp [a]
  have ao : ∀ m, a (2 * m + 1) = 1 / 2 ^ (m + 1) := by
    intro m
    have h1 : ¬ Even (2 * m + 1) := by simp
    have h2 : (2 * m + 1) / 2 = m := by omega
    simp only [a, h1, h2, ite_false]
  have pos : ∀ k, 0 < a k := by
    intro k
    simp only [a]
    split_ifs <;> positivity
  have half : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop two_ne_zero
  refine ⟨pos, ?_, ?_⟩
  · have h1 : Tendsto (fun k : ℕ => 1 / (((k / 2 : ℕ) : ℝ) + 1)) atTop
        (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp half
    refine squeeze_zero (fun k => (pos k).le) (fun k => ?_) h1
    simp only [a]
    split_ifs
    · exact le_rfl
    · refine one_div_le_one_div_of_le (by positivity) ?_
      have : k / 2 + 1 < 2 ^ (k / 2 + 1) := Nat.lt_two_pow_self
      exact_mod_cast this.le
  · rintro ⟨s, hs⟩
    have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_id.const_mul_atTop' two_pos
    have h3 : Tendsto (fun n => ∑ k ∈ range (2 * n), (-1) ^ k * a k) atTop
        (𝓝 s) := hs.comp h2
    have h4 : ∀ n, ∑ k ∈ range (2 * n), (-1) ^ k * a k =
        ∑ k ∈ range n, 1 / ((k : ℝ) + 1) -
          ∑ k ∈ range n, 1 / 2 ^ (k + 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ,
          sum_range_succ, ih, ae, ao, sum_range_succ _ n, sum_range_succ _ n,
          pow_succ, pow_mul]
        norm_num
        ring
    have h5 : ∀ n, ∑ k ∈ range n, (1 : ℝ) / 2 ^ (k + 1) = 1 - 1 / 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, ih, pow_succ]
        field_simp
        ring
    have h6 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / 2 ^ n) atTop
        (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      simpa using tendsto_pow_atTop_nhds_zero_of_lt_one
        (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine harmonic_slow.1 ⟨s + (1 - 0), ?_⟩
    refine (h3.add h6).congr fun n => ?_
    rw [h4, h5]
    ring

private lemma alt_block (n : ℕ) :
    ∑ k ∈ range (2 * n), (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1)) =
      ∑ k ∈ Ico n (2 * n), 1 / ((k : ℝ) + 1) := by
  rw [sum_Ico_eq_sub _ (by omega)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [sum_range_succ] at ih ⊢
    rw [ih, pow_succ, pow_mul]
    push_cast
    field_simp
    ring

private lemma inv_anti : AntitoneOn (fun x : ℝ => x⁻¹) (Set.Ici 1) := by
  intro x hx y _ hxy
  have hx' : (1 : ℝ) ≤ x := hx
  exact inv_anti₀ (by linarith) hxy

/-- **The sum `1 - 1/2 + 1/3 - 1/4 + …` is `log 2`.** After `2 n` terms it is
`1/(n + 1) + … + 1/(2 n)`, and the comparison with the area under `1 / x`
puts this number between `log ((2 n + 1) / (n + 1))` and `log 2`. -/
theorem ln_two :
    (∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ range (2 * n), (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1)) =
        ∑ k ∈ Ico n (2 * n), 1 / ((k : ℝ) + 1) ∧
      Real.log ((2 * n + 1) / (n + 1)) ≤
        ∑ k ∈ Ico n (2 * n), 1 / ((k : ℝ) + 1) ∧
      ∑ k ∈ Ico n (2 * n), 1 / ((k : ℝ) + 1) ≤ Real.log 2) ∧
    SumsTo (fun k : ℕ => (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1)))
      (Real.log 2) := by
  have key : ∀ n : ℕ, 1 ≤ n →
      Real.log ((2 * n + 1) / (n + 1)) ≤
        ∑ k ∈ Ico n (2 * n), 1 / ((k : ℝ) + 1) ∧
      ∑ k ∈ Ico n (2 * n), 1 / ((k : ℝ) + 1) ≤ Real.log 2 := by
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    constructor
    · have h := (columns inv_anti (n := n + 1) (m := 2 * n + 1) (by omega)
        (by omega)).2
      rw [integral_inv_of_pos (by positivity) (by positivity),
        ← sum_Ico_add' (fun k : ℕ => ((k : ℕ) : ℝ)⁻¹) n (2 * n) 1] at h
      push_cast at h
      simpa only [one_div] using h
    · have h := (columns inv_anti (n := n) (m := 2 * n) hn (by omega)).1
      rw [integral_inv_of_pos (by positivity) (by positivity)] at h
      have e : ((2 * n : ℕ) : ℝ) / n = 2 := by
        push_cast
        field_simp
      rw [e] at h
      simpa only [one_div] using h
  refine ⟨fun n hn => ⟨alt_block n, key n hn⟩, ?_⟩
  have ha : Antitone fun k : ℕ => 1 / ((k : ℝ) + 1) := by
    intro m n hmn
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨s, hs, -⟩ := alternating ha
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_id.const_mul_atTop' two_pos
  have h3 := hs.comp h2
  simp only [Function.comp_def, alt_block] at h3
  have h4 : Tendsto (fun n : ℕ => Real.log ((2 * (n : ℝ) + 1) / (n + 1)))
      atTop (𝓝 (Real.log 2)) := by
    refine (Real.continuousAt_log two_ne_zero).tendsto.comp ?_
    have h5 : Tendsto (fun n : ℕ => 2 - 1 / ((n : ℝ) + 1)) atTop
        (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h5
    refine h5.congr fun n => ?_
    field_simp
    ring
  have h6 : s = Real.log 2 := by
    refine tendsto_nhds_unique h3 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      h4 tendsto_const_nhds ?_ ?_)
    · filter_upwards [eventually_ge_atTop 1] with n hn using (key n hn).1
    · filter_upwards [eventually_ge_atTop 1] with n hn using (key n hn).2
  rwa [h6] at hs

/-- Ten terms give `0.6456…`, eleven `0.7365…`, and `log 2 = 0.6931…` lies
between them. -/
theorem ln_two_numbers :
    let s : ℕ → ℝ := fun n =>
      ∑ k ∈ range n, (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1))
    0.6456 < s 10 ∧ s 10 < 0.6457 ∧ 0.7365 < s 11 ∧ s 11 < 0.7366 ∧
      0.69314 < Real.log 2 ∧ Real.log 2 < 0.69315 := by
  intro s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  iterate 4
    simp only [s, sum_range_succ, range_zero, sum_empty]; norm_num
  · exact lt_trans (by norm_num) Real.log_two_gt_d9
  · exact lt_trans Real.log_two_lt_d9 (by norm_num)

end Alternating

/-! ### Absolute convergence -/

section Absolute

variable {E : Type*} [NormedAddCommGroup E]

/-- **Absolute convergence implies convergence**, and the triangle inequality
survives: the norm of the sum is at most the sum of the norms. This holds for
numbers and in every complete normed space, for vectors and matrices. -/
theorem absolute_convergence [CompleteSpace E] {a : ℕ → E} {S : ℝ}
    (h : SumsTo (fun k => ‖a k‖) S) : ∃ s, SumsTo a s ∧ ‖s‖ ≤ S := by
  obtain ⟨s, hs⟩ := sumsTo_of_absConv ⟨S, h⟩
  exact ⟨s, hs, le_of_tendsto_of_tendsto' hs.norm h
    fun n => norm_sum_le _ _⟩

/-- **Conditional convergence exists**: `1 - 1/2 + 1/3 - …` converges, but the
series of the absolute values is the harmonic one. -/
theorem conditional_example :
    (∃ s, SumsTo (fun k : ℕ => (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1))) s) ∧
      ¬ AbsConv fun k : ℕ => (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1)) := by
  refine ⟨⟨_, ln_two.2⟩, fun ⟨s, hs⟩ => harmonic_slow.1 ⟨s, ?_⟩⟩
  refine hs.congr fun n => sum_congr rfl fun k _ => ?_
  beta_reduce
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity)]

/-- **An absolutely convergent series has the same sum in every order.** -/
theorem absolute_rearrangement [CompleteSpace E] {a : ℕ → E} {s : E}
    (h : AbsConv a) (hs : SumsTo a s) (σ : ℕ ≃ ℕ) :
    AbsConv (fun k => a (σ k)) ∧ SumsTo (fun k => a (σ k)) s := by
  rw [absConv_iff] at h ⊢
  have h1 : HasSum a s := by
    have := (Summable.of_norm h).hasSum
    rwa [sum_unique this.tendsto_sum_nat hs] at this
  exact ⟨(σ.summable_iff (f := fun k => ‖a k‖)).mpr h,
    ((σ.hasSum_iff (f := a)).mpr h1).tendsto_sum_nat⟩

/-- **The product of two series (Cauchy).** Two absolutely convergent series
may be multiplied like two long brackets: collect the products `a k * b m`
with `k + m = n`. The factors may be numbers or matrices. -/
theorem cauchy_product {R : Type*} [NormedRing R] [CompleteSpace R]
    {a b : ℕ → R} {s t : R} (ha : AbsConv a) (hb : AbsConv b)
    (hs : SumsTo a s) (ht : SumsTo b t) :
    AbsConv (fun n => ∑ k ∈ range (n + 1), a k * b (n - k)) ∧
      SumsTo (fun n => ∑ k ∈ range (n + 1), a k * b (n - k)) (s * t) := by
  rw [absConv_iff] at ha hb ⊢
  have h1 := summable_norm_sum_mul_range_of_summable_norm ha hb
  refine ⟨h1, ?_⟩
  have h2 := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha hb
  have h3 := (Summable.of_norm h1).hasSum.tendsto_sum_nat
  rwa [← h2, sum_unique (Summable.of_norm ha).hasSum.tendsto_sum_nat hs,
    sum_unique (Summable.of_norm hb).hasSum.tendsto_sum_nat ht] at h3

/-- **Without absolute convergence the product can diverge.** The series
`1 - 1/√2 + 1/√3 - …` converges, but the terms of its square stay at least
`1` in absolute value. -/
theorem cauchy_product_fails :
    let a : ℕ → ℝ := fun k => (-1) ^ k * (1 / √((k : ℝ) + 1))
    (∃ s, SumsTo a s) ∧
      (∀ n, 1 ≤ |∑ k ∈ range (n + 1), a k * a (n - k)|) ∧
      ¬ ∃ s, SumsTo (fun n => ∑ k ∈ range (n + 1), a k * a (n - k)) s := by
  intro a
  have big : ∀ n, 1 ≤ |∑ k ∈ range (n + 1), a k * a (n - k)| := by
    intro n
    have e : ∀ k ∈ range (n + 1), a k * a (n - k) = (-1) ^ n *
        (1 / (√((k : ℝ) + 1) * √(((n - k : ℕ) : ℝ) + 1))) := by
      intro k hk
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      have h1 : (-1 : ℝ) ^ n = (-1) ^ k * (-1) ^ (n - k) := by
        rw [← pow_add]; congr 1; omega
      simp only [a, h1]
      rw [mul_mul_mul_comm, one_div_mul_one_div]
    rw [sum_congr rfl e, ← mul_sum, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (sum_nonneg fun k _ => by positivity)]
    have low : ∀ k ∈ range (n + 1), 1 / ((n : ℝ) + 1) ≤
        1 / (√((k : ℝ) + 1) * √(((n - k : ℕ) : ℝ) + 1)) := by
      intro k hk
      have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
      refine one_div_le_one_div_of_le (by positivity) ?_
      have h1 : (k : ℝ) ≤ n := by exact_mod_cast hk'
      have h2 : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
      calc √((k : ℝ) + 1) * √(((n - k : ℕ) : ℝ) + 1)
          ≤ √((n : ℝ) + 1) * √((n : ℝ) + 1) := by gcongr
        _ = (n : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    have h3 := sum_le_sum low
    rw [sum_const, card_range, nsmul_eq_mul] at h3
    push_cast at h3
    rwa [mul_one_div_cancel (by positivity)] at h3
  refine ⟨?_, big, ?_⟩
  · have h1 : Antitone fun k : ℕ => 1 / √((k : ℝ) + 1) := by
      intro m n hmn
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact one_div_le_one_div_of_le (by positivity)
        (Real.sqrt_le_sqrt (by linarith))
    have h2 : Tendsto (fun k : ℕ => 1 / √((k : ℝ) + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
      rw [Real.sqrt_zero] at this
      refine this.congr fun k => ?_
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    obtain ⟨s, hs, -⟩ := alternating h1 h2
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    have h1 := (terms_to_zero hs).abs
    rw [abs_zero] at h1
    exact absurd (ge_of_tendsto' h1 big) (by norm_num)

end Absolute

/-! ### The series of `log 2` in another order -/

section Rearranged

open Real

private lemma dm {d b r : ℕ} (h : r < d) :
    (b * d + r) / d = b ∧ (b * d + r) % d = r :=
  (Nat.div_mod_unique (by omega)).mpr ⟨by ring, h⟩

/-- The order **`p` positive terms, then `q` negative ones**, again and again,
as a permutation of the places `0, 1, 2, …`: the positive terms of
`1 - 1/2 + 1/3 - …` stand at the even places, the negative ones at the odd
places, and both keep their own order. -/
def blockOrder (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : ℕ ≃ ℕ where
  toFun n := if n % (p + q) < p then 2 * (n / (p + q) * p + n % (p + q))
    else 2 * (n / (p + q) * q + (n % (p + q) - p)) + 1
  invFun i := if i % 2 = 0 then i / 2 / p * (p + q) + i / 2 % p
    else i / 2 / q * (p + q) + (p + i / 2 % q)
  left_inv n := by
    have hr : n % (p + q) < p + q := Nat.mod_lt _ (by omega)
    have hn : n / (p + q) * (p + q) + n % (p + q) = n := Nat.div_add_mod' _ _
    dsimp only
    generalize n / (p + q) = b at *
    generalize n % (p + q) = r at *
    by_cases h : r < p
    · obtain ⟨h1, h2⟩ := dm (b := b) h
      have e1 : 2 * (b * p + r) % 2 = 0 := by omega
      have e2 : 2 * (b * p + r) / 2 = b * p + r := by omega
      simp only [h, ite_true, e1, e2, h1, h2]
      exact hn
    · have h' : r - p < q := by omega
      obtain ⟨h1, h2⟩ := dm (b := b) h'
      have e1 : ¬ (2 * (b * q + (r - p)) + 1) % 2 = 0 := by omega
      have e2 : (2 * (b * q + (r - p)) + 1) / 2 = b * q + (r - p) := by omega
      simp only [h, ite_false, e1, e2, h1, h2]
      rw [Nat.add_sub_cancel' (by omega)]
      exact hn
  right_inv i := by
    by_cases h : i % 2 = 0
    · have hr : i / 2 % p < p := Nat.mod_lt _ hp
      obtain ⟨h1, h2⟩ := dm (d := p + q) (b := i / 2 / p)
        (r := i / 2 % p) (by omega)
      simp only [h, ite_true, h1, h2, hr]
      rw [Nat.div_add_mod']
      omega
    · have hr : i / 2 % q < q := Nat.mod_lt _ hq
      obtain ⟨h1, h2⟩ := dm (d := p + q) (b := i / 2 / q)
        (r := p + i / 2 % q) (by omega)
      have h3 : ¬ p + i / 2 % q < p := by omega
      simp only [h, ite_false, h1, h2, h3]
      rw [Nat.add_sub_cancel_left, Nat.div_add_mod']
      omega

private lemma sumsTo_of_blocks {E : Type*} [NormedAddCommGroup E] {a : ℕ → E}
    {s : E} {d : ℕ} (hd : 0 < d) (h0 : Tendsto a atTop (𝓝 0))
    (h : Tendsto (fun n => ∑ k ∈ range (n * d), a k) atTop (𝓝 s)) :
    SumsTo a s := by
  have hdiv : Tendsto (fun n : ℕ => n / d) atTop atTop :=
    Nat.tendsto_div_const_atTop hd.ne'
  have h1 : Tendsto (fun n => ∑ k ∈ range (n / d * d), a k) atTop (𝓝 s) :=
    h.comp hdiv
  have h2 : Tendsto (fun n => ∑ j ∈ range d, ‖a (n / d * d + j)‖) atTop
      (𝓝 (∑ j ∈ range d, 0)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    have h3 : Tendsto (fun n : ℕ => n / d * d + j) atTop atTop := by
      refine tendsto_atTop_mono (fun n => ?_) hdiv
      nlinarith [Nat.le_mul_of_pos_right (n / d) hd]
    simpa using (h0.comp h3).norm
  rw [sum_const_zero] at h2
  have h4 : ∀ n, ‖∑ k ∈ range n, a k - ∑ k ∈ range (n / d * d), a k‖ ≤
      ∑ j ∈ range d, ‖a (n / d * d + j)‖ := by
    intro n
    have hn : n = n / d * d + n % d := (Nat.div_add_mod' n d).symm
    have hr : n % d < d := Nat.mod_lt _ hd
    have h5 : ∑ k ∈ range n, a k - ∑ k ∈ range (n / d * d), a k =
        ∑ j ∈ range (n % d), a (n / d * d + j) := by
      conv_lhs => rw [hn]
      rw [show (n / d * d + n % d) / d = n / d from (dm hr).1, sum_range_add,
        add_sub_cancel_left]
    rw [h5]
    exact (norm_sum_le _ _).trans (sum_le_sum_of_subset_of_nonneg
      (range_mono hr.le) fun _ _ _ => norm_nonneg _)
  have h6 := squeeze_zero_norm h4 h2
  simpa [SumsTo] using h6.add h1

private lemma harm_cast (n : ℕ) :
    ((harmonic n : ℚ) : ℝ) = ∑ k ∈ range n, 1 / ((k : ℝ) + 1) := by
  simp [harmonic]

private lemma odd_sum (m : ℕ) : ∑ i ∈ range m, 1 / (2 * (i : ℝ) + 1) =
    ((harmonic (2 * m) : ℚ) : ℝ) - 1 / 2 * ((harmonic m : ℚ) : ℝ) := by
  simp only [harm_cast]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
    simp only [sum_range_succ] at ih ⊢
    rw [ih]
    push_cast
    field_simp
    ring

private lemma even_sum (m : ℕ) : ∑ i ∈ range m, 1 / (2 * (i : ℝ) + 2) =
    1 / 2 * ((harmonic m : ℚ) : ℝ) := by
  rw [harm_cast, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  field_simp

/-- **`p` positive terms, then `q` negative ones.** In this order the series
`1 - 1/2 + 1/3 - 1/4 + …` has the sum `log 2 + (1/2) log (p / q)`. After `n`
rounds the partial sum is `H (2 n p) - H (n p) / 2 - H (n q) / 2`, where
`H m = 1 + 1/2 + … + 1/m`. -/
theorem blocks (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    let a : ℕ → ℝ := fun k => (-1) ^ k * (1 / ((k : ℝ) + 1))
    (∀ n, ∑ k ∈ range (n * (p + q)), a (blockOrder p q hp hq k) =
      ((harmonic (2 * (n * p)) : ℚ) : ℝ) -
        1 / 2 * ((harmonic (n * p) : ℚ) : ℝ) -
        1 / 2 * ((harmonic (n * q) : ℚ) : ℝ)) ∧
    SumsTo (fun k => a (blockOrder p q hp hq k))
      (log 2 + 1 / 2 * log (p / q)) := by
  intro a
  have pos : ∀ n r, r < p → a (blockOrder p q hp hq (n * (p + q) + r)) =
      1 / (2 * ((n * p + r : ℕ) : ℝ) + 1) := by
    intro n r hr
    obtain ⟨h1, h2⟩ := dm (d := p + q) (b := n) (r := r) (by omega)
    have e : blockOrder p q hp hq (n * (p + q) + r) = 2 * (n * p + r) := by
      simp only [blockOrder, Equiv.coe_fn_mk, h1, h2, hr, ite_true]
    simp only [a, e, pow_mul, neg_one_sq, one_pow, one_mul]
    push_cast
    ring
  have neg : ∀ n r, r < q → a (blockOrder p q hp hq (n * (p + q) + (p + r))) =
      -(1 / (2 * ((n * q + r : ℕ) : ℝ) + 2)) := by
    intro n r hr
    obtain ⟨h1, h2⟩ := dm (d := p + q) (b := n) (r := p + r) (by omega)
    have h3 : ¬ p + r < p := by omega
    have e : blockOrder p q hp hq (n * (p + q) + (p + r)) =
        2 * (n * q + r) + 1 := by
      simp only [blockOrder, Equiv.coe_fn_mk, h1, h2, h3, ite_false,
        Nat.add_sub_cancel_left]
    simp only [a, e, pow_succ, pow_mul]
    push_cast
    ring
  have sums : ∀ n, ∑ k ∈ range (n * (p + q)), a (blockOrder p q hp hq k) =
      ∑ i ∈ range (n * p), 1 / (2 * (i : ℝ) + 1) -
        ∑ i ∈ range (n * q), 1 / (2 * (i : ℝ) + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [add_one_mul n (p + q), sum_range_add, ih, sum_range_add,
        add_one_mul n p, sum_range_add, add_one_mul n q, sum_range_add,
        sum_congr rfl fun r hr => pos n r (mem_range.mp hr),
        sum_congr rfl fun r hr => neg n r (mem_range.mp hr),
        sum_neg_distrib]
      ring
  have sums' : ∀ n, ∑ k ∈ range (n * (p + q)), a (blockOrder p q hp hq k) =
      ((harmonic (2 * (n * p)) : ℚ) : ℝ) -
        1 / 2 * ((harmonic (n * p) : ℚ) : ℝ) -
        1 / 2 * ((harmonic (n * q) : ℚ) : ℝ) := by
    intro n
    rw [sums, odd_sum, even_sum]
  refine ⟨sums', ?_⟩
  have a0 : Tendsto a atTop (𝓝 0) := terms_to_zero ln_two.2
  refine sumsTo_of_blocks (d := p + q) (by omega)
    (a0.comp (blockOrder p q hp hq).injective.nat_tendsto_atTop) ?_
  have lim : ∀ d : ℕ, 0 < d → Tendsto (fun n : ℕ =>
      ((harmonic (n * d) : ℚ) : ℝ) - log ((n * d : ℕ) : ℝ)) atTop
      (𝓝 eulerMascheroniConstant) := fun d hd =>
    tendsto_harmonic_sub_log.comp
      (tendsto_id.atTop_mul_const' hd)
  have h1 := ((lim (2 * p) (by omega)).sub ((lim p hp).const_mul (1 / 2))).sub
    ((lim q hq).const_mul (1 / 2))
  have h2 := h1.add_const (log 2 + 1 / 2 * log (p / q))
  have e : eulerMascheroniConstant - 1 / 2 * eulerMascheroniConstant -
      1 / 2 * eulerMascheroniConstant + (log 2 + 1 / 2 * log (p / q)) =
      log 2 + 1 / 2 * log (p / q) := by ring
  rw [e] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [sums' n, show n * (2 * p) = 2 * (n * p) by ring]
  push_cast
  rw [log_mul two_ne_zero (mul_ne_zero hn0 hp0), log_mul hn0 hp0,
    log_mul hn0 hq0, log_div hp0 hq0]
  ring

/-- **`3/2` of `log 2`.** The same terms in the order
`1 + 1/3 - 1/2 + 1/5 + 1/7 - 1/4 + …` have the sum `(3/2) log 2 = 1.0397…`
and not `log 2 = 0.6931…`. -/
theorem rearranged :
    let a : ℕ → ℝ := fun k => (-1) ^ k * (1 / ((k : ℝ) + 1))
    (∀ n, a (blockOrder 2 1 two_pos one_pos (3 * n)) = 1 / (4 * n + 1) ∧
      a (blockOrder 2 1 two_pos one_pos (3 * n + 1)) = 1 / (4 * n + 3) ∧
      a (blockOrder 2 1 two_pos one_pos (3 * n + 2)) = -(1 / (2 * n + 2))) ∧
    SumsTo (fun k => a (blockOrder 2 1 two_pos one_pos k))
      (3 / 2 * log 2) ∧
    1.03972 < 3 / 2 * log 2 ∧ 3 / 2 * log 2 < 1.03973 := by
  intro a
  refine ⟨fun n => ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have e : blockOrder 2 1 two_pos one_pos (3 * n) = 2 * (2 * n) := by
      have h1 : 3 * n % (2 + 1) = 0 := by omega
      have h2 : 3 * n / (2 + 1) = n := by omega
      simp only [blockOrder, Equiv.coe_fn_mk, h1, h2, two_pos, ite_true]
      ring
    simp only [a, e, pow_mul, neg_one_sq, one_pow, one_mul]
    push_cast
    ring
  · have e : blockOrder 2 1 two_pos one_pos (3 * n + 1) =
        2 * (2 * n + 1) := by
      have h1 : (3 * n + 1) % (2 + 1) = 1 := by omega
      have h2 : (3 * n + 1) / (2 + 1) = n := by omega
      simp only [blockOrder, Equiv.coe_fn_mk, h1, h2, one_lt_two, ite_true]
      ring
    simp only [a, e, pow_mul, neg_one_sq, one_pow, one_mul]
    push_cast
    ring
  · have e : blockOrder 2 1 two_pos one_pos (3 * n + 2) = 2 * n + 1 := by
      have h1 : (3 * n + 2) % (2 + 1) = 2 := by omega
      have h2 : (3 * n + 2) / (2 + 1) = n := by omega
      simp only [blockOrder, Equiv.coe_fn_mk, h1, h2, lt_irrefl, ite_false]
      ring
    simp only [a, e, pow_succ, pow_mul]
    push_cast
    ring
  · have h := (blocks 2 1 two_pos one_pos).2
    have e : log 2 + 1 / 2 * log ((2 : ℕ) / (1 : ℕ)) = 3 / 2 * log 2 := by
      push_cast
      rw [div_one]
      ring
    rwa [e] at h
  · linarith [log_two_gt_d9]
  · linarith [log_two_lt_d9]

/-- **Thirty terms in the two orders**: `0.6767…` in the usual one, `1.0151…`
in the other. -/
theorem two_orders_numbers :
    let a : ℕ → ℝ := fun k => (-1) ^ k * (1 / ((k : ℝ) + 1))
    0.6767 < ∑ k ∈ range 30, a k ∧ ∑ k ∈ range 30, a k < 0.6768 ∧
    1.0151 < ∑ k ∈ range 30, a (blockOrder 2 1 two_pos one_pos k) ∧
    ∑ k ∈ range 30, a (blockOrder 2 1 two_pos one_pos k) < 1.0152 := by
  intro a
  have h := (blocks 2 1 two_pos one_pos).1 10
  have h1 : ∑ k ∈ range 30, a (blockOrder 2 1 two_pos one_pos k) =
      ((harmonic 40 : ℚ) : ℝ) - 1 / 2 * ((harmonic 20 : ℚ) : ℝ) -
        1 / 2 * ((harmonic 10 : ℚ) : ℝ) := h
  rw [h1]
  simp only [harm_cast, a, sum_range_succ, range_zero, sum_empty]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

end Rearranged

section Riemann

/-- **Zeros between the terms** do not change the sum: here `0, a 0, 0, a 1,
0, a 2, …`. -/
theorem zeros_between {E : Type*} [NormedAddCommGroup E] {a : ℕ → E} {s : E}
    (h : SumsTo a s) :
    SumsTo (fun k => if k % 2 = 1 then a (k / 2) else 0) s := by
  have e : ∀ n, ∑ k ∈ range n, (if k % 2 = 1 then a (k / 2) else 0) =
      ∑ k ∈ range (n / 2), a k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      by_cases hn : n % 2 = 1
      · rw [show (n + 1) / 2 = n / 2 + 1 by omega, sum_range_succ,
          ite_eq_left hn]
      · rw [show (n + 1) / 2 = n / 2 by omega, ite_eq_right hn, add_zero]
  have h1 := h.comp (Nat.tendsto_div_const_atTop two_ne_zero)
  exact h1.congr fun n => (e n).symm

/-- **Three rows.** Under `1 - 1/2 + 1/3 - …` write one half of it, with a
zero before every term, and add the rows. The third row has the sum
`(3/2) log 2`, and its terms are `1/(4 m + 1)`, `0`, `1/(4 m + 3)`,
`-1/(2 m + 2)`: every term of the first row once, in another order. -/
theorem three_rows :
    let a : ℕ → ℝ := fun k => (-1) ^ k * (1 / ((k : ℝ) + 1))
    let b : ℕ → ℝ := fun k => if k % 2 = 1 then 1 / 2 * a (k / 2) else 0
    SumsTo a (Real.log 2) ∧ SumsTo b (1 / 2 * Real.log 2) ∧
      SumsTo (fun k => a k + b k) (3 / 2 * Real.log 2) ∧
      ∀ m : ℕ, a (4 * m) + b (4 * m) = 1 / (4 * m + 1) ∧
        a (4 * m + 1) + b (4 * m + 1) = 0 ∧
        a (4 * m + 2) + b (4 * m + 2) = 1 / (4 * m + 3) ∧
        a (4 * m + 3) + b (4 * m + 3) = -(1 / (2 * m + 2)) := by
  intro a b
  have ha : SumsTo a (Real.log 2) := ln_two.2
  have hb : SumsTo b (1 / 2 * Real.log 2) :=
    zeros_between (sum_linear ha ha (1 / 2 : ℝ)).2
  refine ⟨ha, hb, ?_, fun m => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := (sum_linear ha hb (1 : ℝ)).1
    rwa [show Real.log 2 + 1 / 2 * Real.log 2 = 3 / 2 * Real.log 2 by ring]
      at h
  · have h1 : ¬ 4 * m % 2 = 1 := by omega
    have h2 : Even (4 * m) := ⟨2 * m, by ring⟩
    simp only [a, b, h1, ite_false, h2.neg_one_pow]
    push_cast
    ring
  · have h1 : (4 * m + 1) % 2 = 1 := by omega
    have h2 : Odd (4 * m + 1) := ⟨2 * m, by ring⟩
    have h3 : (4 * m + 1) / 2 = 2 * m := by omega
    have h4 : Even (2 * m) := ⟨m, by ring⟩
    simp only [a, b, h1, ite_true, h2.neg_one_pow, h3, h4.neg_one_pow]
    push_cast
    field_simp
    ring
  · have h1 : ¬ (4 * m + 2) % 2 = 1 := by omega
    have h2 : Even (4 * m + 2) := ⟨2 * m + 1, by ring⟩
    simp only [a, b, h1, ite_false, h2.neg_one_pow]
    push_cast
    ring
  · have h1 : (4 * m + 3) % 2 = 1 := by omega
    have h2 : Odd (4 * m + 3) := ⟨2 * m + 1, by ring⟩
    have h3 : (4 * m + 3) / 2 = 2 * m + 1 := by omega
    have h4 : Odd (2 * m + 1) := ⟨m, by ring⟩
    simp only [a, b, h1, ite_true, h2.neg_one_pow, h3, h4.neg_one_pow]
    push_cast
    field_simp
    ring

variable {f : ℕ → ℝ}

/-- **Two bottomless purses.** If a real series converges, but not
absolutely, then it has infinitely many terms `≥ 0` and infinitely many
terms `< 0`; the first ones alone add up to `+∞`, the second ones alone to
`-∞`. Here `Nat.nth P n` is the `n`-th place with the property `P`. -/
theorem two_purses {s : ℝ} (h : SumsTo f s) (hf : ¬ AbsConv f) :
    {i | 0 ≤ f i}.Infinite ∧ {i | f i < 0}.Infinite ∧
      Tendsto (fun n => ∑ k ∈ range n, f (Nat.nth (fun i => 0 ≤ f i) k))
        atTop atTop ∧
      Tendsto (fun n => ∑ k ∈ range n, f (Nat.nth (fun i => f i < 0) k))
        atTop atBot := by
  rw [absConv_iff] at hf
  -- the positive and the negative parts
  have split : ∀ g : ℕ → ℝ, (∀ i, 0 ≤ g i) → (Summable g ∨
      Summable fun i => |f i| - g i) → (∀ i, f i = 2 * g i - |f i|) →
      Summable fun i => ‖f i‖ := by
    intro g hg hor hfg
    have h1 : Summable g := by
      rcases hor with h1 | h1
      · exact h1
      · have h2 := (h.add h1.hasSum.tendsto_sum_nat)
        refine (conv_iff_summable hg).mp ⟨_, h2.congr fun n => ?_⟩
        rw [← sum_add_distrib]
        exact sum_congr rfl fun i _ => by linarith [hfg i]
    have h3 := (h1.mul_left 2).hasSum.tendsto_sum_nat
    refine (conv_iff_summable fun i => norm_nonneg _).mp
      ⟨_, (h3.sub h).congr fun n => ?_⟩
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by
      simp only [Real.norm_eq_abs]; linarith [hfg i]
  have np : ¬ Summable fun i => max (f i) 0 := fun h1 =>
    hf (split _ (fun i => le_max_right _ _) (Or.inl h1) fun i => by
      rcases le_total 0 (f i) with h2 | h2
      · rw [max_eq_left h2, abs_of_nonneg h2]; ring
      · rw [max_eq_right h2, abs_of_nonpos h2]; ring)
  have nn : ¬ Summable fun i => max (-f i) 0 := fun h1 =>
    hf (split (fun i => max (f i) 0) (fun i => le_max_right _ _)
      (Or.inr (h1.congr fun i => by
        rcases le_total 0 (f i) with h2 | h2
        · rw [max_eq_left h2, abs_of_nonneg h2,
            max_eq_right (by linarith)]; ring
        · rw [max_eq_right h2, abs_of_nonpos h2,
            max_eq_left (by linarith)]; ring)) fun i => by
      rcases le_total 0 (f i) with h2 | h2
      · rw [max_eq_left h2, abs_of_nonneg h2]; ring
      · rw [max_eq_right h2, abs_of_nonpos h2]; ring)
  have ip : {i | 0 ≤ f i}.Infinite := by
    intro hfin
    refine np (summable_of_hasFiniteSupport (hfin.subset fun i hi => ?_))
    by_contra h1
    have h2 : f i < 0 := not_le.mp h1
    exact hi (max_eq_right h2.le)
  have iN : {i | f i < 0}.Infinite := by
    intro hfin
    refine nn (summable_of_hasFiniteSupport (hfin.subset fun i hi => ?_))
    by_contra h1
    have h2 : 0 ≤ f i := not_lt.mp h1
    exact hi (max_eq_right (by linarith))
  refine ⟨ip, iN, ?_, ?_⟩
  · have inj := (Nat.nth_strictMono ip).injective
    have mem : ∀ n, 0 ≤ f (Nat.nth (fun i => 0 ≤ f i) n) := fun n =>
      Nat.nth_mem_of_infinite ip n
    have h1 : ¬ Summable fun n => f (Nat.nth (fun i => 0 ≤ f i) n) := by
      intro h2
      refine np ((inj.summable_iff fun i hi => ?_).mp
        (h2.congr fun n => (max_eq_left (mem n)).symm))
      rw [Nat.range_nth_of_infinite ip] at hi
      exact max_eq_right (not_le.mp hi).le
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg mem).mp h1
  · have inj := (Nat.nth_strictMono iN).injective
    have mem : ∀ n, f (Nat.nth (fun i => f i < 0) n) < 0 := fun n =>
      Nat.nth_mem_of_infinite iN n
    have h1 : ¬ Summable fun n => -f (Nat.nth (fun i => f i < 0) n) := by
      intro h2
      refine nn ((inj.summable_iff fun i hi => ?_).mp
        (h2.congr fun n => (max_eq_left (by linarith [mem n])).symm))
      rw [Nat.range_nth_of_infinite iN] at hi
      have h3 : 0 ≤ f i := not_lt.mp hi
      exact max_eq_right (by linarith)
    have h2 := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      fun n => by linarith [mem n]).mp h1
    simpa [sum_neg_distrib] using h2

/-- The greedy order: the state `(a, b)` counts the terms taken from the two
purses `p` and `q`. While the sum is at most `S`, take the next term of `p`,
otherwise the next term of `q`. -/
noncomputable def greedy (f : ℕ → ℝ) (p q : ℕ → ℕ) (S : ℝ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    let c := greedy f p q S n
    if ∑ k ∈ range c.1, f (p k) + ∑ k ∈ range c.2, f (q k) ≤ S then
      (c.1 + 1, c.2) else (c.1, c.2 + 1)

/-- **Riemann's rearrangement theorem.** If a series of real numbers
converges, but not absolutely, then for every real `S` its terms can be put
in an order in which their sum is `S`. -/
theorem riemann_rearrangement {s : ℝ} (h : SumsTo f s) (hf : ¬ AbsConv f)
    (S : ℝ) : ∃ σ : ℕ ≃ ℕ, SumsTo (fun k => f (σ k)) S := by
  obtain ⟨ip, iN, hA, hB⟩ := two_purses h hf
  have f0 := terms_to_zero h
  set p := Nat.nth fun i => 0 ≤ f i with hp
  set q := Nat.nth fun i => f i < 0 with hq
  have pm : StrictMono p := Nat.nth_strictMono ip
  have qm : StrictMono q := Nat.nth_strictMono iN
  have pf : ∀ n, 0 ≤ f (p n) := fun n => Nat.nth_mem_of_infinite ip n
  have qf : ∀ n, f (q n) < 0 := fun n => Nat.nth_mem_of_infinite iN n
  have pr : ∀ i, 0 ≤ f i → ∃ n, p n = i := fun i hi => by
    have h1 : i ∈ Set.range p := by
      rw [hp, Nat.range_nth_of_infinite ip]; exact hi
    exact h1
  have qr : ∀ i, f i < 0 → ∃ n, q n = i := fun i hi => by
    have h1 : i ∈ Set.range q := by
      rw [hq, Nat.range_nth_of_infinite iN]; exact hi
    exact h1
  set c := greedy f p q S with hc
  set T : ℕ → ℝ := fun n =>
    ∑ k ∈ range (c n).1, f (p k) + ∑ k ∈ range (c n).2, f (q k) with hT
  have up : ∀ n, T n ≤ S → c (n + 1) = ((c n).1 + 1, (c n).2) := by
    intro n hn
    simp only [hc, greedy]
    exact ite_eq_left hn
  have dn : ∀ n, ¬ T n ≤ S → c (n + 1) = ((c n).1, (c n).2 + 1) := by
    intro n hn
    simp only [hc, greedy]
    exact ite_eq_right hn
  let σ : ℕ → ℕ := fun n => if T n ≤ S then p (c n).1 else q (c n).2
  have σu : ∀ n, T n ≤ S → σ n = p (c n).1 := fun n hn => ite_eq_left hn
  have σd : ∀ n, ¬ T n ≤ S → σ n = q (c n).2 := fun n hn => ite_eq_right hn
  -- the partial sums of the new series are the numbers `T n`
  have hsum : ∀ n, ∑ k ∈ range n, f (σ k) = T n := by
    intro n
    induction n with
    | zero => simp [hT, hc, greedy]
    | succ n ih =>
      rw [sum_range_succ, ih]
      by_cases hn : T n ≤ S
      · simp only [σu n hn, hT, up n hn, sum_range_succ]
        ring
      · simp only [σd n hn, hT, dn n hn, sum_range_succ]
        ring
  -- the two counters
  have tot : ∀ n, (c n).1 + (c n).2 = n := by
    intro n
    induction n with
    | zero => simp [hc, greedy]
    | succ n ih =>
      by_cases hn : T n ≤ S
      · rw [up n hn]; dsimp only; omega
      · rw [dn n hn]; dsimp only; omega
  have m1 : Monotone fun n => (c n).1 := monotone_nat_of_le_succ fun n => by
    by_cases hn : T n ≤ S
    · rw [up n hn]; exact Nat.le_succ _
    · rw [dn n hn]
  have m2 : Monotone fun n => (c n).2 := monotone_nat_of_le_succ fun n => by
    by_cases hn : T n ≤ S
    · rw [up n hn]
    · rw [dn n hn]; exact Nat.le_succ _
  have t1 : Tendsto (fun n => (c n).1) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone m1 fun M => ?_
    by_contra hcon
    push Not at hcon
    -- the first counter stops, so the second one runs to infinity
    have h2 : Tendsto (fun n => (c n).2) atTop atTop := by
      refine tendsto_atTop_mono (f := fun n => n - M) (fun n => ?_)
        (tendsto_sub_atTop_nat M)
      have := tot n
      have := hcon n
      omega
    have h3 := hB.comp h2
    obtain ⟨n, hn1, hn2⟩ := ((h3.eventually (eventually_le_atBot
      (S - ∑ k ∈ range M, f (p k)))).and (eventually_ge_atTop 0)).exists
    have key : ∀ m ≥ n, T m ≤ S := by
      intro m hm
      have h4 : ∑ k ∈ range (c m).1, f (p k) ≤ ∑ k ∈ range M, f (p k) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (hcon m).le)
          fun _ _ _ => pf _
      have h5 : ∑ k ∈ range (c m).2, f (q k) ≤
          ∑ k ∈ range (c n).2, f (q k) := by
        rw [← sum_range_add_sum_Ico _ (m2 hm)]
        have := sum_nonpos (s := Ico (c n).2 (c m).2)
          (f := fun k => f (q k)) fun k _ => (qf k).le
        linarith
      simp only [Function.comp_def] at hn1
      simp only [hT]
      linarith
    have grow : ∀ j, (c n).1 + j ≤ (c (n + j)).1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc n j 1, up _ (key _ (by omega))]
        dsimp only
        omega
    have := grow M
    have := hcon (n + M)
    omega
  have t2 : Tendsto (fun n => (c n).2) atTop atTop := by
    refine tendsto_atTop_atTop_of_monotone m2 fun M => ?_
    by_contra hcon
    push Not at hcon
    have h2 : Tendsto (fun n => (c n).1) atTop atTop := t1
    have h3 := hA.comp h2
    obtain ⟨n, hn1⟩ := (h3.eventually (eventually_gt_atTop
      (S - ∑ k ∈ range M, f (q k)))).exists
    have key : ∀ m ≥ n, ¬ T m ≤ S := by
      intro m hm
      have h4 : ∑ k ∈ range M, f (q k) ≤ ∑ k ∈ range (c m).2, f (q k) := by
        rw [← sum_range_add_sum_Ico _ (hcon m).le]
        have := sum_nonpos (s := Ico (c m).2 M)
          (f := fun k => f (q k)) fun k _ => (qf k).le
        linarith
      have h5 : ∑ k ∈ range (c n).1, f (p k) ≤
          ∑ k ∈ range (c m).1, f (p k) :=
        sum_le_sum_of_subset_of_nonneg (range_mono (m1 hm))
          fun _ _ _ => pf _
      simp only [Function.comp_def] at hn1
      simp only [hT, not_le]
      linarith
    have grow : ∀ j, (c n).2 + j ≤ (c (n + j)).2 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc n j 1, dn _ (key _ (by omega))]
        dsimp only
        omega
    have := grow M
    have := hcon (n + M)
    omega
  -- every place is taken exactly once
  have inj : Function.Injective σ := by
    have aux : ∀ m n, m < n → σ m ≠ σ n := by
      intro m n hmn heq
      by_cases hm : T m ≤ S <;> by_cases hn : T n ≤ S
      · rw [σu m hm, σu n hn] at heq
        have h1 := pm.injective heq
        have h2 := m1 (Nat.succ_le_of_lt hmn)
        simp only [Nat.succ_eq_add_one, up m hm] at h2
        omega
      · have h1 := pf (c m).1
        have h2 := qf (c n).2
        rw [σu m hm, σd n hn] at heq
        rw [heq] at h1
        linarith
      · have h1 := qf (c m).2
        have h2 := pf (c n).1
        rw [σd m hm, σu n hn] at heq
        rw [heq] at h1
        linarith
      · rw [σd m hm, σd n hn] at heq
        have h1 := qm.injective heq
        have h2 := m2 (Nat.succ_le_of_lt hmn)
        simp only [Nat.succ_eq_add_one, dn m hm] at h2
        omega
    intro m n heq
    rcases lt_trichotomy m n with h1 | h1 | h1
    · exact absurd heq (aux m n h1)
    · exact h1
    · exact absurd heq.symm (aux n m h1)
  have surj : Function.Surjective σ := by
    -- the last moment at which a counter still shows `j`
    have last : ∀ g : ℕ → ℕ, g 0 = 0 → Tendsto g atTop atTop → ∀ j,
        ∃ n, g n ≤ j ∧ j < g (n + 1) := by
      intro g g0 hg j
      have ex : ∃ n, j < g (n + 1) :=
        ((hg.comp (tendsto_add_atTop_nat 1)).eventually
          (eventually_gt_atTop j)).exists
      refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
      rcases Nat.eq_zero_or_pos (Nat.find ex) with h1 | h1
      · rw [h1, g0]; exact Nat.zero_le _
      · have h2 := Nat.find_min ex (m := Nat.find ex - 1) (by omega)
        rw [Nat.sub_add_cancel h1] at h2
        exact not_lt.mp h2
    have c0 : c 0 = (0, 0) := by simp [hc, greedy]
    intro i
    rcases le_or_gt 0 (f i) with hi | hi
    · obtain ⟨j, rfl⟩ := pr i hi
      obtain ⟨n, h1, h2⟩ := last (fun n => (c n).1) (by rw [c0]) t1 j
      by_cases hn : T n ≤ S
      · rw [up n hn] at h2
        dsimp only at h2
        exact ⟨n, by rw [σu n hn, show (c n).1 = j by omega]⟩
      · rw [dn n hn] at h2
        dsimp only at h2
        omega
    · obtain ⟨j, rfl⟩ := qr i hi
      obtain ⟨n, h1, h2⟩ := last (fun n => (c n).2) (by rw [c0]) t2 j
      by_cases hn : T n ≤ S
      · rw [up n hn] at h2
        dsimp only at h2
        omega
      · rw [dn n hn] at h2
        dsimp only at h2
        exact ⟨n, by rw [σd n hn, show (c n).2 = j by omega]⟩
  -- the overshoot is at most the last term, and the terms tend to `0`
  refine ⟨Equiv.ofBijective σ ⟨inj, surj⟩, ?_⟩
  have goal : Tendsto T atTop (𝓝 S) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have e1 := (f0.comp (pm.tendsto_atTop.comp t1)).eventually
      (Metric.ball_mem_nhds 0 hε)
    have e2 := (f0.comp (qm.tendsto_atTop.comp t2)).eventually
      (Metric.ball_mem_nhds 0 hε)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (e1.and e2)
    have sp : ∀ n ≥ N, f (p (c n).1) < ε := fun n hn => by
      have := (hN n hn).1
      rw [dist_zero_right, Real.norm_eq_abs] at this
      exact (abs_lt.mp this).2
    have sq : ∀ n ≥ N, -ε < f (q (c n).2) := fun n hn => by
      have := (hN n hn).2
      rw [dist_zero_right, Real.norm_eq_abs] at this
      exact (abs_lt.mp this).1
    have stepu : ∀ n, T n ≤ S → T (n + 1) = T n + f (p (c n).1) := by
      intro n hn
      simp only [hT, up n hn, sum_range_succ]; ring
    have stepd : ∀ n, ¬ T n ≤ S → T (n + 1) = T n + f (q (c n).2) := by
      intro n hn
      simp only [hT, dn n hn, sum_range_succ]; ring
    have keep : ∀ n ≥ N, |T n - S| < ε → |T (n + 1) - S| < ε := by
      intro n hn hc'
      rw [abs_lt] at hc' ⊢
      by_cases h1 : T n ≤ S
      · rw [stepu n h1]
        constructor <;> linarith [sp n hn, pf (c n).1]
      · rw [stepd n h1]
        rw [not_le] at h1
        constructor <;> linarith [sq n hn, qf (c n).2]
    -- a crossing after `N`
    obtain ⟨M, hM, hMS⟩ : ∃ M ≥ N, T M ≤ S := by
      by_contra hcon
      push Not at hcon
      have fix : ∀ j, (c (N + j)).1 = (c N).1 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [← add_assoc, dn _ (not_le.mpr (hcon _ (by omega)))]
          exact ih
      obtain ⟨n, h1, h2⟩ := ((t1.eventually
        (eventually_gt_atTop (c N).1)).and (eventually_ge_atTop N)).exists
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [fix j] at h1
      exact lt_irrefl _ h1
    obtain ⟨K, hK, hKS⟩ : ∃ K ≥ M, |T K - S| < ε := by
      by_contra hcon
      push Not at hcon
      have below : ∀ j, T (M + j) ≤ S := by
        intro j
        induction j with
        | zero => exact hMS
        | succ j ih =>
          by_contra h1
          rw [not_le] at h1
          have h2 := hcon (M + (j + 1)) (by omega)
          rw [← add_assoc] at h1 h2
          rw [stepu _ ih] at h1 h2
          have h3 := sp (M + j) (by omega)
          rw [abs_of_pos (by linarith)] at h2
          linarith
      have fix : ∀ j, (c (M + j)).2 = (c M).2 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [← add_assoc, up _ (below j)]
          exact ih
      obtain ⟨n, h1, h2⟩ := ((t2.eventually
        (eventually_gt_atTop (c M).2)).and (eventually_ge_atTop M)).exists
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      rw [fix j] at h1
      exact lt_irrefl _ h1
    refine ⟨K, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Real.dist_eq]
    clear hn
    induction j with
    | zero => exact hKS
    | succ j ih => exact keep (K + j) (by omega) ih
  exact goal.congr fun n => (hsum n).symm

/-- **When the order does not matter.** A convergent series of real numbers
keeps its sum in every order exactly when it converges absolutely. -/
theorem order_does_not_matter {s : ℝ} (h : SumsTo f s) :
    (∀ σ : ℕ ≃ ℕ, SumsTo (fun k => f (σ k)) s) ↔ AbsConv f := by
  constructor
  · intro h1
    by_contra hf
    obtain ⟨σ, hσ⟩ := riemann_rearrangement h hf (s + 1)
    have := sum_unique hσ (h1 σ)
    linarith
  · exact fun hf σ => (absolute_rearrangement hf h σ).2

end Riemann

/-! ### Sequences of functions -/

section Functions

open MeasureTheory intervalIntegral

variable {X : Type*} {E : Type*} [NormedAddCommGroup E]

/-- The functions `f n` converge to `g` **pointwise** on `D`: at every point
the numbers `f n x` tend to `g x`. -/
def Pointwise (f : ℕ → X → E) (g : X → E) (D : Set X) : Prop :=
  ∀ x ∈ D, Tendsto (fun n => f n x) atTop (𝓝 (g x))

/-- The functions `f n` converge to `g` **uniformly** on `D`: from some `n₀`
on, the error is below `ε` at all points of `D` at once. -/
def Uniform (f : ℕ → X → E) (g : X → E) (D : Set X) : Prop :=
  ∀ ε > 0, ∃ n₀, ∀ n ≥ n₀, ∀ x ∈ D, ‖f n x - g x‖ < ε

private lemma uniform_iff {f : ℕ → X → E} {g : X → E} {D : Set X} :
    Uniform f g D ↔ TendstoUniformlyOn f g atTop D := by
  rw [Metric.tendstoUniformlyOn_iff]
  simp only [Uniform, eventually_atTop, dist_eq_norm, norm_sub_rev]

/-- **Uniform convergence is one limit of numbers**: the largest error, that
is, the supremum of `|f n x - g x|` over `D`, tends to `0`. The supremum is
taken in `[0, ∞]`, so it exists. -/
theorem uniform_sup (f : ℕ → X → E) (g : X → E) (D : Set X) :
    Uniform f g D ↔
      Tendsto (fun n => ⨆ x ∈ D, ENNReal.ofReal ‖f n x - g x‖) atTop
        (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h ε hε
    rcases eq_or_ne ε ⊤ with rfl | htop
    · exact Eventually.of_forall fun n => le_top
    · have h1 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      obtain ⟨n₀, h₀⟩ := h _ h1
      filter_upwards [eventually_ge_atTop n₀] with n hn
      refine iSup₂_le fun x hx => ?_
      rw [← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal (h₀ n hn x hx).le
  · intro h ε hε
    obtain ⟨n₀, h₀⟩ := eventually_atTop.mp
      (h (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr (half_pos hε)))
    refine ⟨n₀, fun n hn x hx => ?_⟩
    have h1 := (le_iSup₂ (f := fun x (_ : x ∈ D) =>
      ENNReal.ofReal ‖f n x - g x‖) x hx).trans (h₀ n hn)
    have h2 := (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp h1
    linarith

/-- In practice one needs a bound that does not depend on the point: if
`|f n x - g x| ≤ M n` on `D` and `M n → 0`, the convergence is uniform. -/
theorem uniform_of_bound {f : ℕ → X → E} {g : X → E} {D : Set X} {M : ℕ → ℝ}
    (hM : Tendsto M atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ x ∈ D, ‖f n x - g x‖ ≤ M n) : Uniform f g D := by
  intro ε hε
  obtain ⟨n₀, h₀⟩ := eventually_atTop.mp
    (h.and (hM.eventually (gt_mem_nhds hε)))
  exact ⟨n₀, fun n hn x hx => ((h₀ n hn).1 x hx).trans_lt (h₀ n hn).2⟩

/-- Uniform convergence implies pointwise convergence, to the same limit. -/
theorem uniform_pointwise {f : ℕ → X → E} {g : X → E} {D : Set X}
    (h : Uniform f g D) : Pointwise f g D := by
  intro x hx
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, h₀⟩ := h ε hε
  exact ⟨n₀, fun n hn => by rw [dist_eq_norm]; exact h₀ n hn x hx⟩

/-- **The powers on `[0, 1]`.** At every point `x ^ n` has a limit: `0` for
`x < 1` and `1` for `x = 1`. The convergence is not uniform, not even on
`[0, 1)`; on `[0, a]` with `a < 1` it is, and the largest error is
`a ^ n`. -/
theorem powers :
    Pointwise (fun n (x : ℝ) => x ^ n) (fun x => if x = 1 then 1 else 0)
      (Set.Icc 0 1) ∧
    ¬ Uniform (fun n (x : ℝ) => x ^ n) (fun x => if x = 1 then 1 else 0)
      (Set.Icc 0 1) ∧
    ¬ Uniform (fun n (x : ℝ) => x ^ n) (fun _ => 0) (Set.Ico 0 1) ∧
    ∀ a : ℝ, 0 ≤ a → a < 1 →
      Uniform (fun n (x : ℝ) => x ^ n) (fun _ => 0) (Set.Icc 0 a) ∧
      ∀ n, IsGreatest ((fun x : ℝ => x ^ n) '' Set.Icc 0 a) (a ^ n) := by
  have no : ¬ Uniform (fun n (x : ℝ) => x ^ n) (fun _ => 0)
      (Set.Ico 0 1) := by
    intro h
    obtain ⟨n₀, h₀⟩ := h (1 / 2) (by norm_num)
    have h1 : Tendsto (fun x : ℝ => x ^ n₀) (𝓝[<] 1) (𝓝 (1 ^ n₀)) :=
      ((continuous_pow n₀).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow] at h1
    obtain ⟨x, h2, h3⟩ := ((h1.eventually (lt_mem_nhds
      (show (1 / 2 : ℝ) < 1 by norm_num))).and
      (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
    have h4 := h₀ n₀ le_rfl x ⟨h3.1.le, h3.2⟩
    rw [sub_zero, Real.norm_of_nonneg (pow_nonneg h3.1.le _)] at h4
    linarith
  refine ⟨?_, ?_, no, fun a h0 h1 =>
    ⟨?_, fun n => ⟨⟨a, ⟨h0, le_rfl⟩, rfl⟩, ?_⟩⟩⟩
  · intro x hx
    by_cases h : x = 1
    · simp [h]
    · simp only [h, ite_false]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hx.1
        (lt_of_le_of_ne hx.2 h)
  · intro h
    refine no fun ε hε => ?_
    obtain ⟨n₀, h₀⟩ := h ε hε
    refine ⟨n₀, fun n hn x hx => ?_⟩
    have := h₀ n hn x ⟨hx.1, hx.2.le⟩
    simpa only [hx.2.ne, ite_false] using this
  · refine uniform_of_bound (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
      (Eventually.of_forall fun n x hx => ?_)
    rw [sub_zero, Real.norm_of_nonneg (pow_nonneg hx.1 _)]
    exact pow_le_pow_left₀ hx.1 hx.2 n
  · rintro _ ⟨x, hx, rfl⟩
    exact pow_le_pow_left₀ hx.1 hx.2 n

set_option exponentiation.threshold 3000 in
/-- **How long until `x ^ n < 0.1`?** From `n = 11`, `22`, `230` and `2302`
on, for `x = 0.8`, `0.9`, `0.99` and `0.999`. -/
theorem powers_waiting :
    ((0.8 : ℝ) ^ 11 < 0.1 ∧ 0.1 ≤ (0.8 : ℝ) ^ 10) ∧
    ((0.9 : ℝ) ^ 22 < 0.1 ∧ 0.1 ≤ (0.9 : ℝ) ^ 21) ∧
    ((0.99 : ℝ) ^ 230 < 0.1 ∧ 0.1 ≤ (0.99 : ℝ) ^ 229) ∧
    ((0.999 : ℝ) ^ 2302 < 0.1 ∧ 0.1 ≤ (0.999 : ℝ) ^ 2301) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> norm_num

end Functions

/-! ### What a uniform limit keeps -/

section Limits

open MeasureTheory intervalIntegral

variable {E : Type*} [NormedAddCommGroup E]

/-- **Continuity survives.** A uniform limit of continuous functions is
continuous. The proof cuts `ε` into three parts: from `g y` to `f n y`, from
there to `f n x`, and from there to `g x`. -/
theorem limit_continuous {X : Type*} [TopologicalSpace X] {f : ℕ → X → E}
    {g : X → E} {D : Set X} (h : Uniform f g D)
    (hf : ∀ n, ContinuousOn (f n) D) : ContinuousOn g D := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := h (ε / 3) (by linarith)
  have h1 := hn n le_rfl
  have h2 := Metric.tendsto_nhds.mp (hf n x hx) (ε / 3) (by linarith)
  filter_upwards [h2, self_mem_nhdsWithin] with y hy hyD
  have h3 := h1 y hyD
  have h4 := h1 x hx
  rw [dist_eq_norm] at hy ⊢
  calc ‖g y - g x‖ = ‖-(f n y - g y) + (f n y - f n x) + (f n x - g x)‖ := by
        congr 1; abel
    _ ≤ ‖-(f n y - g y)‖ + ‖f n y - f n x‖ + ‖f n x - g x‖ := norm_add₃_le
    _ < ε / 3 + ε / 3 + ε / 3 := by rw [norm_neg]; gcongr
    _ = ε := by ring

variable [NormedSpace ℝ E]

/-- **The integral survives.** On `[a, b]` the integrals of a uniformly
convergent sequence of continuous functions tend to the integral of the
limit: an error of at most `M` in the function makes an error of at most
`(b - a) M` in the integral. -/
theorem limit_integral {f : ℕ → ℝ → E} {g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (h : Uniform f g (Set.Icc a b))
    (hf : ∀ n, ContinuousOn (f n) (Set.Icc a b)) :
    (∀ n M, (∀ x ∈ Set.Icc a b, ‖f n x - g x‖ ≤ M) →
      ‖(∫ x in a..b, f n x) - ∫ x in a..b, g x‖ ≤ (b - a) * M) ∧
    Tendsto (fun n => ∫ x in a..b, f n x) atTop (𝓝 (∫ x in a..b, g x)) := by
  have hg := limit_continuous h hf
  have int : ∀ {u : ℝ → E}, ContinuousOn u (Set.Icc a b) →
      IntervalIntegrable u volume a b := fun hu =>
    ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le hab])
  have key : ∀ n M, (∀ x ∈ Set.Icc a b, ‖f n x - g x‖ ≤ M) →
      ‖(∫ x in a..b, f n x) - ∫ x in a..b, g x‖ ≤ (b - a) * M := by
    intro n M hM
    rw [← integral_sub (int (hf n)) (int hg)]
    have h1 := norm_integral_le_of_norm_le_const (a := a) (b := b)
      (f := fun x => f n x - g x) (C := M) fun x hx => by
        rw [Set.uIoc_of_le hab] at hx
        exact hM x ⟨hx.1.le, hx.2⟩
    rwa [abs_of_nonneg (by linarith), mul_comm] at h1
  refine ⟨key, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : 0 < ε / (b - a + 1) := div_pos hε (by linarith)
  obtain ⟨n₀, h₀⟩ := h _ h1
  refine ⟨n₀, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine (key n _ fun x hx => (h₀ n hn x hx).le).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
  nlinarith

/-- **A common bound saves the integral**, even without uniform convergence:
continuous functions on `[a, b]` with `‖f n x‖ ≤ C` for all `n` and all `x`
tend to `g` at every point; then their integrals tend to the integral of `g`.
This is a case of Lebesgue's theorem on dominated convergence. The kick below
has no common bound. -/
theorem common_bound {f : ℕ → ℝ → E} {g : ℝ → E} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ n, ContinuousOn (f n) (Set.Icc a b))
    (hC : ∀ n, ∀ x ∈ Set.Icc a b, ‖f n x‖ ≤ C)
    (h : Pointwise f g (Set.Icc a b)) :
    Tendsto (fun n => ∫ x in a..b, f n x) atTop (𝓝 (∫ x in a..b, g x)) := by
  have sub : Set.uIoc a b ⊆ Set.Icc a b := by
    rw [Set.uIoc_of_le hab]
    exact Set.Ioc_subset_Icc_self
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
    intervalIntegrable_const ?_
  · exact ((hf n).mono sub).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun x hx => hC n x (sub hx)
  · exact Eventually.of_forall fun x hx => h x (sub hx)

/-- **The derivative needs more.** Let the `f n` have continuous derivatives
`f' n` on `[a, b]`. If the *derivatives* converge uniformly to `g` and the
numbers `f n c` converge at one point `c`, then the `f n` converge uniformly
to a function with the derivative `g`. Proof: Newton and Leibniz, and the
theorem on the integral. -/
theorem limit_derivative [CompleteSpace E] {f f' : ℕ → ℝ → E} {g : ℝ → E}
    {a b c : ℝ} {l : E} (hab : a < b) (hc : c ∈ Set.Icc a b)
    (hd : ∀ n, ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (f n) (f' n x) (Set.Icc a b) x)
    (hf' : ∀ n, ContinuousOn (f' n) (Set.Icc a b))
    (h : Uniform f' g (Set.Icc a b))
    (hl : Tendsto (fun n => f n c) atTop (𝓝 l)) :
    ∃ F : ℝ → E, Uniform f F (Set.Icc a b) ∧
      ∀ x ∈ Set.Icc a b, HasDerivWithinAt F (g x) (Set.Icc a b) x := by
  have hg := limit_continuous h hf'
  have sub : ∀ {x y}, x ∈ Set.Icc a b → y ∈ Set.Icc a b →
      Set.uIcc x y ⊆ Set.Icc a b := fun hx hy =>
    Set.uIcc_subset_Icc hx hy
  have int : ∀ {u : ℝ → E} {x y}, ContinuousOn u (Set.Icc a b) →
      x ∈ Set.Icc a b → y ∈ Set.Icc a b →
      IntervalIntegrable u volume x y := fun hu hx hy =>
    (hu.mono (sub hx hy)).intervalIntegrable
  -- Newton and Leibniz
  have nl : ∀ n, ∀ x ∈ Set.Icc a b,
      f n x = f n c + ∫ t in c..x, f' n t := by
    intro n x hx
    have h1 : ∫ t in c..x, f' n t = f n x - f n c := by
      refine integral_eq_sub_of_hasDeriv_right
        (fun t ht => ((hd n t (sub hc hx ht)).continuousWithinAt).mono
          (sub hc hx)) (fun t ht => ?_) (int (hf' n) hc hx)
      have ht' : t ∈ Set.Ioo a b := by
        have hx1 := hx.1
        have hx2 := hx.2
        have hc1 := hc.1
        have hc2 := hc.2
        rcases le_total c x with h2 | h2
        · simp only [min_eq_left h2, max_eq_right h2] at ht
          exact ⟨hc1.trans_lt ht.1, ht.2.trans_le hx2⟩
        · simp only [min_eq_right h2, max_eq_left h2] at ht
          exact ⟨hx1.trans_lt ht.1, ht.2.trans_le hc2⟩
      exact ((hd n t (Set.Ioo_subset_Icc_self ht')).hasDerivAt
        (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt
    rw [h1]; abel
  refine ⟨fun x => l + ∫ t in c..x, g t, ?_, ?_⟩
  · intro ε hε
    have hK : 0 < 2 * (b - a) := by linarith
    obtain ⟨n₁, h₁⟩ := h (ε / (2 * (b - a))) (div_pos hε hK)
    obtain ⟨n₂, h₂⟩ := Metric.tendsto_atTop.mp hl (ε / 2) (half_pos hε)
    refine ⟨max n₁ n₂, fun n hn x hx => ?_⟩
    have h3 := h₂ n ((le_max_right _ _).trans hn)
    rw [dist_eq_norm] at h3
    have h4 := norm_integral_le_of_norm_le_const (a := c) (b := x)
      (f := fun t => f' n t - g t) (C := ε / (2 * (b - a))) fun t ht =>
        (h₁ n ((le_max_left _ _).trans hn) t
          (sub hc hx (Set.uIoc_subset_uIcc ht))).le
    rw [integral_sub (int (hf' n) hc hx) (int hg hc hx)] at h4
    have h5 : |x - c| ≤ b - a := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hc.1, hc.2]
    have h6 : ε / (2 * (b - a)) * |x - c| ≤ ε / 2 := by
      calc ε / (2 * (b - a)) * |x - c| ≤ ε / (2 * (b - a)) * (b - a) :=
            mul_le_mul_of_nonneg_left h5 (div_pos hε hK).le
        _ = ε / 2 := by field_simp
    rw [nl n x hx]
    calc ‖f n c + (∫ t in c..x, f' n t) - (l + ∫ t in c..x, g t)‖
        = ‖(f n c - l) + ((∫ t in c..x, f' n t) - ∫ t in c..x, g t)‖ := by
          congr 1; abel
      _ ≤ ‖f n c - l‖ + ‖(∫ t in c..x, f' n t) - ∫ t in c..x, g t‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  · intro x hx
    have h1 : HasDerivWithinAt (fun u => ∫ t in c..u, g t) (g x)
        (Set.Icc a b) x := by
      have : Fact (x ∈ Set.Icc a b) := ⟨hx⟩
      refine integral_hasDerivWithinAt_right (int hg hc hx) ?_ (hg x hx)
      exact hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
    exact h1.const_add l

end Limits

section Counterexamples

open MeasureTheory intervalIntegral

/-- **A kick.** The velocities `v n t = 2 n t (1 - t ^ 2) ^ (n - 1)` on
`[0, 1]` tend to `0` at every moment, but each of them moves the body by
exactly `1`. The limit of the integrals is `1`, the integral of the limit is
`0`; so the convergence is not uniform, and no number `C` bounds all the
velocities (`common_bound`). -/
theorem kick :
    let v : ℕ → ℝ → ℝ := fun n t => 2 * n * t * (1 - t ^ 2) ^ (n - 1)
    Pointwise v (fun _ => 0) (Set.Icc 0 1) ∧
      (∀ n, 1 ≤ n → ∫ t in (0 : ℝ)..1, v n t = 1) ∧
      (∫ _ in (0 : ℝ)..1, (0 : ℝ)) = 0 ∧
      ¬ Uniform v (fun _ => 0) (Set.Icc 0 1) ∧
      ¬ ∃ C, ∀ n, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖v n t‖ ≤ C := by
  intro v
  have int : ∀ n, 1 ≤ n → ∫ t in (0 : ℝ)..1, v n t = 1 := by
    intro n hn
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(1 - t ^ 2) ^ n) (v n t) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_sub 1)
      refine ((h1.fun_pow n).fun_neg).congr_deriv ?_
      simp only [v]
      ring
    have hc : Continuous (v n) := by
      simp only [v]
      fun_prop
    rw [integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
    have : n ≠ 0 := by omega
    simp [this]
  have hc : ∀ n, ContinuousOn (v n) (Set.Icc 0 1) := fun n => by
    simp only [v]
    fun_prop
  have h2 : Tendsto (fun n => ∫ t in (0 : ℝ)..1, v n t) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (int n hn).symm)
  have pw : Pointwise v (fun _ => 0) (Set.Icc 0 1) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · simp [v]
    · have hq0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.2]
      have hq1 : 1 - t ^ 2 < 1 := by nlinarith
      have h1 := tendsto_self_mul_const_pow_of_lt_one hq0 hq1
      rw [← tendsto_add_atTop_iff_nat 1]
      have h2 := (h1.add (tendsto_pow_atTop_nhds_zero_of_lt_one hq0
        hq1)).const_mul (2 * t)
      rw [add_zero, mul_zero] at h2
      refine h2.congr fun n => ?_
      simp only [v, Nat.add_sub_cancel]
      push_cast
      ring
  refine ⟨pw, int, by simp, fun h => ?_, fun ⟨C, hC⟩ => ?_⟩
  · have h1 := (limit_integral zero_le_one h hc).2
    rw [intervalIntegral.integral_zero] at h1
    exact zero_ne_one (tendsto_nhds_unique h1 h2)
  · have h1 := common_bound zero_le_one hc hC pw
    rw [intervalIntegral.integral_zero] at h1
    exact zero_ne_one (tendsto_nhds_unique h1 h2)

/-- **On an infinite interval uniform convergence is not enough.** The bump
of height `1 / n` over `[0, n]` tends to `0` uniformly, and its area
stays `1`. -/
theorem flat_bump :
    let g : ℕ → ℝ → ℝ := fun n => Set.indicator (Set.Icc 0 n) fun _ => 1 / n
    Uniform g (fun _ => 0) Set.univ ∧ ∀ n, 1 ≤ n → ∫ x, g n x = 1 := by
  intro g
  constructor
  · refine uniform_of_bound tendsto_one_div_atTop_nhds_zero_nat
      (Eventually.of_forall fun n x _ => ?_)
    rw [sub_zero]
    simp only [g, Set.indicator]
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
    · simp
  · intro n hn
    have hn' : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    simp only [g]
    rw [MeasureTheory.integral_indicator measurableSet_Icc]
    simp [hn']

/-- **Small waves.** `sin (n x) / n` tends to `0` uniformly on the whole
line, but the derivatives `cos (n x)` do not tend to `0`: at `x = 0` they are
all `1`, and at `x = π` they jump between `1` and `-1`. -/
theorem small_waves :
    Uniform (fun (n : ℕ) (x : ℝ) => Real.sin (n * x) / n) (fun _ => 0)
      Set.univ ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ,
      HasDerivAt (fun x => Real.sin (n * x) / n) (Real.cos (n * x)) x) ∧
    (∀ n : ℕ, Real.cos (n * 0) = 1) ∧
    ∀ n : ℕ, Real.cos (n * Real.pi) = (-1) ^ n := by
  refine ⟨?_, ?_, by simp, Real.cos_nat_mul_pi⟩
  · refine uniform_of_bound tendsto_one_div_atTop_nhds_zero_nat
      (Eventually.of_forall fun n x _ => ?_)
    rw [sub_zero, norm_div, Real.norm_natCast]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _)
      (Nat.cast_nonneg n)
  · intro n hn x
    have hn' : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    have h1 : HasDerivAt (fun x : ℝ => (n : ℝ) * x) n x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    refine (h1.sin.div_const (n : ℝ)).congr_deriv ?_
    field_simp

end Counterexamples

/-! ### Weierstrass's test -/

section Weierstrass

open MeasureTheory intervalIntegral

variable {X : Type*} {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- **Weierstrass's test.** If `|f k x| ≤ M k` for all `x` in `D`, and the
series of the numbers `M k` converges to `S`, then the series of the
functions `f k` converges on `D` uniformly, and absolutely at every point.
The rest after `n` terms is at most the rest of the series of numbers. -/
theorem weierstrass_test {f : ℕ → X → E} {M : ℕ → ℝ} {S : ℝ} {D : Set X}
    (hM : SumsTo M S) (h : ∀ k, ∀ x ∈ D, ‖f k x‖ ≤ M k) :
    ∃ s : X → E, Uniform (fun n x => ∑ k ∈ range n, f k x) s D ∧
      ∀ x ∈ D, AbsConv (fun k => f k x) ∧ SumsTo (fun k => f k x) (s x) ∧
        ∀ n, ‖∑ k ∈ range n, f k x - s x‖ ≤ S - ∑ k ∈ range n, M k := by
  classical
  have conv : ∀ x ∈ D, AbsConv (fun k => f k x) := by
    intro x hx
    have hM0 : ∀ k, 0 ≤ M k := fun k => (norm_nonneg _).trans (h k x hx)
    have h1 := (conv_iff_summable hM0).mp ⟨S, hM⟩
    rw [absConv_iff]
    exact Summable.of_nonneg_of_le (fun k => norm_nonneg _)
      (fun k => h k x hx) h1
  choose! s hs using fun x hx => sumsTo_of_absConv (conv x hx)
  have rest : ∀ x ∈ D, ∀ n,
      ‖∑ k ∈ range n, f k x - s x‖ ≤ S - ∑ k ∈ range n, M k := by
    intro x hx n
    have h1 : Tendsto (fun m => ‖∑ k ∈ range n, f k x -
        ∑ k ∈ range m, f k x‖) atTop
        (𝓝 ‖∑ k ∈ range n, f k x - s x‖) :=
      ((hs x hx).const_sub _).norm
    have h2 : Tendsto (fun m => ∑ k ∈ range m, M k - ∑ k ∈ range n, M k)
        atTop (𝓝 (S - ∑ k ∈ range n, M k)) := hM.sub_const _
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    rw [norm_sub_rev, ← sum_Ico_eq_sub _ hm, ← sum_Ico_eq_sub _ hm]
    exact norm_sum_le_of_le _ fun k _ => h k x hx
  refine ⟨s, uniform_of_bound (M := fun n => S - ∑ k ∈ range n, M k) ?_
    (Eventually.of_forall fun n x hx => rest x hx n),
    fun x hx => ⟨conv x hx, hs x hx, rest x hx⟩⟩
  simpa using hM.const_sub S

/-- **Consequences of the test.** Under its hypotheses: a sum of continuous
functions is continuous; on `[a, b]` it may be integrated term by term. -/
theorem weierstrass_integral [NormedSpace ℝ E] {f : ℕ → ℝ → E} {M : ℕ → ℝ}
    {S a b : ℝ} (hab : a ≤ b) (hM : SumsTo M S)
    (h : ∀ k, ∀ x ∈ Set.Icc a b, ‖f k x‖ ≤ M k)
    (hc : ∀ k, ContinuousOn (f k) (Set.Icc a b)) :
    ∃ s : ℝ → E, (∀ x ∈ Set.Icc a b, SumsTo (fun k => f k x) (s x)) ∧
      ContinuousOn s (Set.Icc a b) ∧
      SumsTo (fun k => ∫ x in a..b, f k x) (∫ x in a..b, s x) := by
  obtain ⟨s, hu, hs⟩ := weierstrass_test hM h
  have hc' : ∀ n, ContinuousOn (fun x => ∑ k ∈ range n, f k x)
      (Set.Icc a b) := fun n => continuousOn_finsetSum _ fun k _ => hc k
  refine ⟨s, fun x hx => (hs x hx).2.1, limit_continuous hu hc', ?_⟩
  refine (limit_integral hab hu hc').2.congr fun n => ?_
  exact intervalIntegral.integral_finsetSum fun k _ =>
    ContinuousOn.intervalIntegrable (by
      rw [Set.uIcc_of_le hab]; exact hc k)

/-- **Term by term differentiation.** Let the `f k` have continuous
derivatives with `|f' k x| ≤ M k` on `[a, b]`, let the series of the `M k`
converge, and let the series of the `f k` converge at one point. Then it
converges on `[a, b]`, and the derivative of the sum is the sum of the
derivatives. -/
theorem weierstrass_derivative [NormedSpace ℝ E] {f f' : ℕ → ℝ → E}
    {M : ℕ → ℝ} {S a b c : ℝ} {l : E} (hab : a < b) (hc : c ∈ Set.Icc a b)
    (hM : SumsTo M S) (h : ∀ k, ∀ x ∈ Set.Icc a b, ‖f' k x‖ ≤ M k)
    (hd : ∀ k, ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt (f k) (f' k x) (Set.Icc a b) x)
    (hf' : ∀ k, ContinuousOn (f' k) (Set.Icc a b))
    (hl : SumsTo (fun k => f k c) l) :
    ∃ F g : ℝ → E, ∀ x ∈ Set.Icc a b, SumsTo (fun k => f k x) (F x) ∧
      SumsTo (fun k => f' k x) (g x) ∧
      HasDerivWithinAt F (g x) (Set.Icc a b) x := by
  obtain ⟨g, hu, hg⟩ := weierstrass_test hM h
  obtain ⟨F, hF, hFd⟩ := limit_derivative hab hc
    (f := fun n x => ∑ k ∈ range n, f k x)
    (fun n x hx => HasDerivWithinAt.fun_sum fun k _ => hd k x hx)
    (fun n => continuousOn_finsetSum _ fun k _ => hf' k) hu hl
  exact ⟨F, g, fun x hx =>
    ⟨uniform_pointwise hF x hx, (hg x hx).2.1, hFd x hx⟩⟩

/-- **Geometric steps.** If each function of a sequence differs from the next
one by at most `C q ^ n` with `q < 1`, the sequence converges uniformly, with
an error of at most `C q ^ n / (1 - q)`. If the functions are continuous, so
is the limit. -/
theorem geometric_steps [TopologicalSpace X] {f : ℕ → X → E} {D : Set X}
    {C q : ℝ} (hq0 : 0 ≤ q) (hq : q < 1)
    (h : ∀ n, ∀ x ∈ D, ‖f (n + 1) x - f n x‖ ≤ C * q ^ n) :
    ∃ g : X → E, Uniform f g D ∧
      (∀ n, ∀ x ∈ D, ‖f n x - g x‖ ≤ C * q ^ n / (1 - q)) ∧
      ((∀ n, ContinuousOn (f n) D) → ContinuousOn g D) := by
  have hq' : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hS : SumsTo (fun k => C * q ^ k) (C * (1 / (1 - q))) := by
    simpa only [smul_eq_mul] using
      (sum_linear ((geometric_series q).1 hq') ((geometric_series q).1 hq')
        C).2
  obtain ⟨s, hu, hs⟩ := weierstrass_test
    (f := fun k x => f (k + 1) x - f k x) hS h
  have tel : ∀ n x, ∑ k ∈ range n, (f (k + 1) x - f k x) = f n x - f 0 x :=
    fun n x => sum_range_sub (fun k => f k x) n
  simp only [tel] at hu hs
  have e : ∀ n x, f n x - (f 0 x + s x) = f n x - f 0 x - s x := fun n x => by
    abel
  have hu' : Uniform f (fun x => f 0 x + s x) D := by
    intro ε hε
    obtain ⟨n₀, h₀⟩ := hu ε hε
    exact ⟨n₀, fun n hn x hx => by rw [e]; exact h₀ n hn x hx⟩
  refine ⟨fun x => f 0 x + s x, hu', fun n x hx => ?_,
    fun hc => limit_continuous hu' hc⟩
  rw [e]
  refine ((hs x hx).2.2 n).trans (le_of_eq ?_)
  have h1 : q ≠ 1 := hq.ne
  have h2 : 1 - q ≠ 0 := by linarith
  rw [← mul_sum, geometric_partial h1]
  field_simp
  ring

end Weierstrass

/-! ### A continuous function without a derivative -/

section Takagi

/-- The distance from `x` to the nearest integer. -/
noncomputable def toInteger (x : ℝ) : ℝ := |x - round x|

private lemma toInteger_cont : Continuous toInteger := by
  have h : toInteger = fun x : ℝ => ‖(x : UnitAddCircle)‖ := by
    funext x
    rw [UnitAddCircle.norm_eq, toInteger]
  rw [h]
  exact continuous_norm.comp (AddCircle.continuous_mk' 1)

private lemma toInteger_div (j : ℤ) {N : ℕ} (hN : 0 < N) :
    toInteger ((j : ℝ) / N) =
      ((min (j % N) (N - j % N) : ℤ) : ℝ) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [toInteger, abs_sub_round_eq_min,
    Int.fract_div_intCast_eq_div_intCast_mod]
  push_cast
  rw [← min_div_div_right hN'.le, sub_div, div_self hN'.ne']

private lemma toInteger_step (j : ℤ) {M : ℕ} (hM : 0 < M) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      toInteger (((j + 1 : ℤ) : ℝ) / (2 * M : ℕ)) -
        toInteger ((j : ℝ) / (2 * M : ℕ)) = e / (2 * M : ℕ) := by
  have hN : 0 < 2 * M := by omega
  rw [toInteger_div _ hN, toInteger_div _ hN, ← sub_div, ← Int.cast_sub]
  set N : ℤ := ((2 * M : ℕ) : ℤ) with hNdef
  have hN2 : N = 2 * M := by simp [hNdef]
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h0 : 0 ≤ j % N := Int.emod_nonneg _ (by omega)
  have h1 : j % N < N := Int.emod_lt_of_pos _ (by omega)
  refine ⟨_, ?_, rfl⟩
  by_cases h : j % N + 1 = N
  · have h2 : (j + 1) % N = 0 := by
      rw [← Int.emod_add_emod, h, Int.emod_self]
    rw [h2]
    omega
  · have h2 : (j + 1) % N = j % N + 1 := by
      rw [← Int.emod_add_emod, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h2]
    omega

/-- **Takagi's function**: saw teeth of the heights `1/2, 1/4, 1/8, …`, each
row twice as dense as the one before, added up. -/
noncomputable def takagi (x : ℝ) : ℝ :=
  ∑' k : ℕ, toInteger (2 ^ k * x) / 2 ^ k

private lemma takagi_bound (k : ℕ) (x : ℝ) :
    ‖toInteger (2 ^ k * x) / 2 ^ k‖ ≤ (1 / 2 : ℝ) ^ k := by
  have h1 : 0 ≤ toInteger (2 ^ k * x) := abs_nonneg _
  have h2 : toInteger (2 ^ k * x) ≤ 1 / 2 := abs_sub_round _
  rw [Real.norm_of_nonneg (by positivity), div_pow, one_pow]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

private lemma half_summable : SumsTo (fun k => (1 / 2 : ℝ) ^ k) 2 := by
  have h := (geometric_series (1 / 2 : ℝ)).1 (by
    rw [Real.norm_of_nonneg] <;> norm_num)
  rwa [show (1 : ℝ) / (1 - 1 / 2) = 2 by norm_num] at h

private lemma takagi_sum (x : ℝ) :
    SumsTo (fun k : ℕ => toInteger (2 ^ k * x) / 2 ^ k) (takagi x) := by
  have h : Summable fun k : ℕ => toInteger (2 ^ k * x) / 2 ^ k :=
    Summable.of_norm_bounded
      ((conv_iff_summable fun k => by positivity).mp ⟨2, half_summable⟩)
      fun k => takagi_bound k x
  exact h.hasSum.tendsto_sum_nat

/-- The quotient of differences of Takagi's function over the interval from
`j / 2 ^ n` to `(j + 1) / 2 ^ n` is a sum of `n` numbers `±1`: the first `n`
rows are straight there, with the slopes `±1`, and all the later rows vanish
at both ends. So it is an integer, even or odd together with `n`. -/
theorem takagi_quotient (n : ℕ) (j : ℤ) : ∃ m : ℤ, (Even m ↔ Even n) ∧
    (takagi (((j + 1 : ℤ) : ℝ) / 2 ^ n) - takagi ((j : ℝ) / 2 ^ n)) * 2 ^ n =
      m := by
  -- the rows from `n` on vanish at the ends
  have zero : ∀ (i : ℤ) (k : ℕ), n ≤ k →
      toInteger (2 ^ k * ((i : ℝ) / 2 ^ n)) = 0 := by
    intro i k hk
    have h1 : (2 : ℝ) ^ k * ((i : ℝ) / 2 ^ n) =
        ((2 ^ (k - n) * i : ℤ) : ℝ) := by
      push_cast
      rw [← pow_sub_mul_pow (2 : ℝ) hk]
      field_simp
    rw [h1, toInteger, round_intCast, sub_self, abs_zero]
  have fin : ∀ i : ℤ, takagi ((i : ℝ) / 2 ^ n) =
      ∑ k ∈ range n, toInteger (2 ^ k * ((i : ℝ) / 2 ^ n)) / 2 ^ k := by
    intro i
    refine tsum_eq_sum fun k hk => ?_
    rw [zero i k (by simpa using hk), zero_div]
  -- each of the first `n` rows gives `1` or `-1`
  have row : ∀ k ∈ range n, ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
      (toInteger (2 ^ k * (((j + 1 : ℤ) : ℝ) / 2 ^ n)) / 2 ^ k -
        toInteger (2 ^ k * ((j : ℝ) / 2 ^ n)) / 2 ^ k) * 2 ^ n = e := by
    intro k hk
    have hk' : k < n := by simpa using hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hk'
    obtain ⟨e, he, h1⟩ := toInteger_step j (M := 2 ^ i) (by positivity)
    refine ⟨e, he, ?_⟩
    have h2 : ∀ z : ℝ, 2 ^ k * (z / 2 ^ (k + i + 1)) =
        z / (2 * 2 ^ i : ℕ) := by
      intro z
      push_cast
      rw [pow_succ, pow_add]
      field_simp
    rw [h2, h2, ← sub_div, h1]
    push_cast
    rw [pow_succ, pow_add]
    field_simp
  choose! e he h1 using row
  refine ⟨∑ k ∈ range n, e k, ?_, ?_⟩
  · clear h1 fin zero
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 := ih fun k hk => he k (by
        simp only [mem_range] at hk ⊢; omega)
      rw [sum_range_succ, Int.even_add, h2, Nat.even_add_one]
      rcases he n (by simp) with h3 | h3 <;> simp [h3]
  · rw [fin, fin, ← sum_sub_distrib, sum_mul, Int.cast_sum]
    exact sum_congr rfl h1

/-- **Continuous everywhere, with a derivative nowhere.** Takagi's function is
the uniform limit of broken lines, so it is continuous. If it had a
derivative at `x`, its quotients of differences over the intervals
`[j / 2 ^ n, (j + 1) / 2 ^ n]` around `x` would tend to a limit; but they
are integers, by turns even and odd. -/
theorem takagi_nowhere :
    Continuous takagi ∧ ∀ x, ¬ DifferentiableAt ℝ takagi x := by
  constructor
  · refine continuous_tsum (u := fun k => (1 / 2 : ℝ) ^ k) (fun k => ?_)
      ((conv_iff_summable fun k => by positivity).mp ⟨2, half_summable⟩)
      takagi_bound
    exact (toInteger_cont.comp
      (continuous_const.mul continuous_id)).div_const _
  · intro x hx
    have h1 := hasDerivAt_iff_isLittleO.mp hx.hasDerivAt
    set L := deriv takagi x
    have h2 := h1.def (show (0 : ℝ) < 1 / 4 by norm_num)
    obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.mp h2
    obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ
      (show (1 / 2 : ℝ) < 1 by norm_num)
    -- the quotient around `x` is close to `L`
    have near : ∀ n ≥ n₀, ∃ m : ℤ, (Even m ↔ Even n) ∧
        |(m : ℝ) - L| ≤ 1 / 4 := by
      intro n hn
      obtain ⟨m, hm, h4⟩ := takagi_quotient n ⌊2 ^ n * x⌋
      refine ⟨m, hm, ?_⟩
      set j := ⌊2 ^ n * x⌋ with hj
      have p2 : (0 : ℝ) < 2 ^ n := by positivity
      have j1 : (j : ℝ) ≤ 2 ^ n * x := Int.floor_le _
      have j2 : 2 ^ n * x < j + 1 := Int.lt_floor_add_one _
      have s1 : (j : ℝ) / 2 ^ n ≤ x := by
        rw [div_le_iff₀ p2]; linarith
      have s2 : x < ((j + 1 : ℤ) : ℝ) / 2 ^ n := by
        rw [lt_div_iff₀ p2]; push_cast; linarith
      have s3 : ((j + 1 : ℤ) : ℝ) / 2 ^ n - (j : ℝ) / 2 ^ n =
          1 / 2 ^ n := by
        push_cast; ring
      have s4 : (1 : ℝ) / 2 ^ n < δ := by
        have : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ n₀ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        rw [div_pow, one_pow] at this
        exact this.trans_lt hn₀
      have a1 := h3 (y := ((j + 1 : ℤ) : ℝ) / 2 ^ n) (by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
      have a2 := h3 (y := (j : ℝ) / 2 ^ n) (by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
      simp only [Real.norm_eq_abs, smul_eq_mul] at a1 a2
      rw [abs_of_pos (a := ((j + 1 : ℤ) : ℝ) / 2 ^ n - x)
        (by linarith)] at a1
      rw [abs_of_nonpos (a := (j : ℝ) / 2 ^ n - x) (by linarith)] at a2
      rw [abs_le] at a1 a2
      have h5 : (m : ℝ) - L = ((takagi (((j + 1 : ℤ) : ℝ) / 2 ^ n) -
          takagi ((j : ℝ) / 2 ^ n)) - 1 / 2 ^ n * L) * 2 ^ n := by
        rw [← h4]
        field_simp
      have h6 : |(takagi (((j + 1 : ℤ) : ℝ) / 2 ^ n) -
          takagi ((j : ℝ) / 2 ^ n)) - 1 / 2 ^ n * L| ≤
          1 / 4 * (1 / 2 ^ n) := by
        rw [← s3, abs_le]
        constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
      rw [h5, abs_mul, abs_of_pos p2]
      calc _ ≤ 1 / 4 * (1 / 2 ^ n) * 2 ^ n :=
            mul_le_mul_of_nonneg_right h6 p2.le
        _ = 1 / 4 := by field_simp
    obtain ⟨m, hm, h4⟩ := near n₀ le_rfl
    obtain ⟨m', hm', h5⟩ := near (n₀ + 1) (by omega)
    have h6 : |((m' - m : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_le] at h4 h5
      rw [abs_lt]
      constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
    have h7 : m' = m := by
      have : |m' - m| < 1 := by exact_mod_cast h6
      rw [Int.abs_lt_one_iff] at this
      omega
    rw [h7, hm, Nat.even_add_one] at hm'
    tauto

end Takagi

/-! ### Power series -/

section Power

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The **radius of convergence** of `c 0 + c 1 z + c 2 z ^ 2 + …`, for real
or complex coefficients: the supremum in `[0, ∞]` of the numbers `r ≥ 0` for
which the numbers `|c k| r ^ k` are bounded. -/
noncomputable def radius (c : ℕ → 𝕜) : ENNReal :=
  ⨆ (r : NNReal) (_ : ∃ C : ℝ, ∀ k, ‖c k‖ * (r : ℝ) ^ k ≤ C), (r : ENNReal)

private lemma radius_eq (c : ℕ → 𝕜) :
    radius c = (FormalMultilinearSeries.ofScalars 𝕜 c).radius := by
  simp only [radius, FormalMultilinearSeries.radius,
    FormalMultilinearSeries.ofScalars_norm, iSup_exists]

/-- **Abel's lemma.** If the numbers `|c k| ρ ^ k` are at most `C`, then for
`|z| ≤ r < ρ` the terms are at most `C (r / ρ) ^ k`: a geometric series. -/
theorem abel_lemma {c : ℕ → 𝕜} {ρ r C : ℝ} (hρ : 0 < ρ)
    (hC : ∀ k, ‖c k‖ * ρ ^ k ≤ C) {z : 𝕜} (hz : ‖z‖ ≤ r) (k : ℕ) :
    ‖c k * z ^ k‖ ≤ C * (r / ρ) ^ k := by
  have h0 : 0 ≤ r := (norm_nonneg _).trans hz
  rw [norm_mul, norm_pow]
  calc ‖c k‖ * ‖z‖ ^ k ≤ ‖c k‖ * r ^ k := by gcongr
    _ = ‖c k‖ * ρ ^ k * (r / ρ) ^ k := by
        rw [div_pow]; field_simp
    _ ≤ C * (r / ρ) ^ k := by
        gcongr
        exact hC k

private lemma exists_bound {c : ℕ → 𝕜} {r : ℝ} (hr : 0 ≤ r)
    (h : ENNReal.ofReal r < radius c) :
    ∃ ρ C : ℝ, r < ρ ∧ 0 < ρ ∧ ∀ k, ‖c k‖ * ρ ^ k ≤ C := by
  obtain ⟨ρ, h1⟩ := lt_iSup_iff.mp h
  obtain ⟨⟨C, hC⟩, h2⟩ := lt_iSup_iff.mp h1
  have h3 : r < ρ := by
    rw [← ENNReal.ofReal_coe_nnreal] at h2
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp h2
  exact ⟨ρ, C, h3, hr.trans_lt h3, hC⟩

/-- **The theorem on the radius.** Inside the disc `|z| < R` a power series
converges absolutely; on every smaller closed disc `|z| ≤ r < R` it converges
uniformly; for `|z| > R` its terms are not even bounded, and it diverges. -/
theorem radius_theorem (c : ℕ → 𝕜) :
    (∀ z : 𝕜, ENNReal.ofReal ‖z‖ < radius c →
      AbsConv fun k => c k * z ^ k) ∧
    (∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r < radius c →
      ∃ s : 𝕜 → 𝕜, Uniform (fun n z => ∑ k ∈ range n, c k * z ^ k) s
        {z | ‖z‖ ≤ r}) ∧
    ∀ z : 𝕜, radius c < ENNReal.ofReal ‖z‖ →
      (¬ ∃ C, ∀ k, ‖c k * z ^ k‖ ≤ C) ∧
        ¬ ∃ s, SumsTo (fun k => c k * z ^ k) s := by
  have geo : ∀ {r ρ C : ℝ}, 0 ≤ r → r < ρ → 0 < ρ →
      SumsTo (fun k => C * (r / ρ) ^ k) (C * (1 / (1 - r / ρ))) := by
    intro r ρ C h0 h1 h2
    have hq : ‖r / ρ‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact (div_lt_one h2).mpr h1
    have h3 := (geometric_series (r / ρ)).1 hq
    simpa only [smul_eq_mul] using (sum_linear h3 h3 C).2
  have uni : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r < radius c →
      ∃ s : 𝕜 → 𝕜, Uniform (fun n z => ∑ k ∈ range n, c k * z ^ k) s
        {z | ‖z‖ ≤ r} ∧ ∀ z ∈ {z : 𝕜 | ‖z‖ ≤ r},
          AbsConv fun k => c k * z ^ k := by
    intro r h0 hr
    obtain ⟨ρ, C, h1, h2, hC⟩ := exists_bound h0 hr
    obtain ⟨s, hu, hs⟩ := weierstrass_test (D := {z : 𝕜 | ‖z‖ ≤ r})
      (f := fun k z => c k * z ^ k) (geo (C := C) h0 h1 h2)
      fun k z hz => abel_lemma h2 hC hz k
    exact ⟨s, hu, fun z hz => (hs z hz).1⟩
  refine ⟨fun z hz => ?_, fun r h0 hr => ?_, fun z hz => ?_⟩
  · obtain ⟨s, -, hs⟩ := uni ‖z‖ (norm_nonneg z) hz
    exact hs z (le_refl ‖z‖)
  · obtain ⟨s, hs, -⟩ := uni r h0 hr
    exact ⟨s, hs⟩
  · have key : ¬ ∃ C, ∀ k, ‖c k * z ^ k‖ ≤ C := by
      rintro ⟨C, hC⟩
      refine not_le.mpr hz ?_
      have h1 : ENNReal.ofReal ‖z‖ = ((‖z‖₊ : NNReal) : ENNReal) := by
        rw [ENNReal.ofReal, norm_toNNReal]
      rw [h1]
      refine le_iSup₂_of_le ‖z‖₊ ⟨C, fun k => ?_⟩ le_rfl
      rw [coe_nnNorm, ← norm_pow, ← norm_mul]
      exact hC k
    refine ⟨key, fun ⟨s, hs⟩ => key ?_⟩
    obtain ⟨C, hC⟩ := (terms_to_zero hs).norm.bddAbove_range
    exact ⟨C, fun k => hC ⟨k, rfl⟩⟩

/-- **The radius from the ratio**: if `|c k| / |c (k + 1)|` has a limit `R`,
a positive number, `∞` or `0`, then `R` is the radius. (For the last two
cases the coefficients must not vanish from some place on.) -/
theorem radius_ratio (c : ℕ → 𝕜) :
    (∀ R : ℝ, 0 < R → Tendsto (fun k => ‖c k‖ / ‖c (k + 1)‖) atTop (𝓝 R) →
      radius c = ENNReal.ofReal R) ∧
    ((∀ᶠ k in atTop, c k ≠ 0) →
      Tendsto (fun k => ‖c k‖ / ‖c (k + 1)‖) atTop atTop →
      radius c = ⊤) ∧
    ((∀ᶠ k in atTop, c k ≠ 0) →
      Tendsto (fun k => ‖c k‖ / ‖c (k + 1)‖) atTop (𝓝 0) →
      radius c = 0) := by
  simp only [radius_eq]
  refine ⟨fun R hR h => ?_, fun h0 h => ?_, fun h0 h => ?_⟩
  · exact FormalMultilinearSeries.ofScalars_radius_eq_of_tendsto 𝕜 c
      (r := R.toNNReal) (Real.toNNReal_pos.mpr hR).ne'
      (by rwa [Real.coe_toNNReal R hR.le])
  · refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto 𝕜 c
      h0 ?_
    refine h.inv_tendsto_atTop.congr fun k => ?_
    simp only [Pi.inv_apply, inv_div]
  · refine FormalMultilinearSeries.ofScalars_radius_eq_zero_of_tendsto 𝕜 c ?_
    have h1 : Tendsto (fun k => ‖c k‖ / ‖c (k + 1)‖) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨h, ?_⟩
      filter_upwards [h0, (tendsto_add_atTop_nat 1).eventually h0]
        with k h2 h3
      exact div_pos (norm_pos_iff.mpr h2) (norm_pos_iff.mpr h3)
    refine h1.inv_tendsto_nhdsGT_zero.congr fun k => ?_
    simp only [Pi.inv_apply, inv_div]

/-- **The formula of Cauchy and Hadamard**: `1 / R` is the largest limit
point of `|c k| ^ (1 / k)`. It holds for every power series. -/
theorem radius_root (c : ℕ → 𝕜) :
    (radius c)⁻¹ = limsup (fun k : ℕ =>
      ((‖c k‖₊ ^ (1 / (k : ℝ)) : NNReal) : ENNReal)) atTop := by
  rw [radius_eq, FormalMultilinearSeries.radius_inv_eq_limsup]
  have h : ∀ k, ‖FormalMultilinearSeries.ofScalars 𝕜 c k‖₊ = ‖c k‖₊ :=
    fun k => NNReal.eq (FormalMultilinearSeries.ofScalars_norm 𝕜 c k)
  simp only [h]

/-- **Three radii**: `∑ k! z ^ k` has the radius `0`, the geometric series
the radius `1`, and the exponential series the radius `∞`. -/
theorem three_radii :
    radius (fun k : ℕ => (k.factorial : ℂ)) = 0 ∧
    radius (fun _ : ℕ => (1 : ℂ)) = 1 ∧
    radius (fun k : ℕ => 1 / (k.factorial : ℂ)) = ⊤ := by
  have f0 : ∀ k : ℕ, (k.factorial : ℂ) ≠ 0 := fun k => by
    exact_mod_cast k.factorial_ne_zero
  have fn : ∀ k : ℕ, ‖(k.factorial : ℂ)‖ = k.factorial := fun k => by
    simp
  have fr : ∀ k : ℕ, (0 : ℝ) < k.factorial := fun k => by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine (radius_ratio _).2.2 (Eventually.of_forall f0) ?_
    refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr
      fun k => ?_
    rw [fn, fn, Nat.factorial_succ]
    have := (fr k).ne'
    push_cast
    field_simp
  · have h := (radius_ratio (fun _ : ℕ => (1 : ℂ))).1 1 one_pos (by simp)
    rwa [ENNReal.ofReal_one] at h
  · refine (radius_ratio _).2.1
      (Eventually.of_forall fun k => one_div_ne_zero (f0 k)) ?_
    have h : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    refine h.congr fun k => ?_
    rw [norm_div, norm_div, fn, fn, norm_one, Nat.factorial_succ]
    have := (fr k).ne'
    push_cast
    field_simp

/-- **The radius `e`.** For the coefficients `k! / k ^ k` the quotient of
neighbours is `(1 + 1 / k) ^ k`, so the radius is `e`. -/
theorem radius_e :
    (∀ k : ℕ, 1 ≤ k → ((k.factorial : ℝ) / k ^ k) /
      (((k + 1).factorial : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (k + 1)) =
        (1 + 1 / (k : ℝ)) ^ k) ∧
    radius (fun k : ℕ => (k.factorial : ℝ) / k ^ k) =
      ENNReal.ofReal (Real.exp 1) := by
  have key : ∀ k : ℕ, 1 ≤ k → ((k.factorial : ℝ) / k ^ k) /
      (((k + 1).factorial : ℝ) / ((k + 1 : ℕ) : ℝ) ^ (k + 1)) =
        (1 + 1 / (k : ℝ)) ^ k := by
    intro k hk
    have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have f0 : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have e1 : (1 : ℝ) + 1 / k = (k + 1) / k := by field_simp
    rw [e1, div_pow, Nat.factorial_succ, pow_succ]
    push_cast
    have k1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  refine ⟨key, (radius_ratio _).1 _ (Real.exp_pos 1) ?_⟩
  refine (Real.tendsto_one_add_div_pow_exp 1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg
    (by positivity), key k hk]

/-- **On the circle everything is possible.** All three series have the
radius `1`. On `|z| = 1` the series `∑ z ^ k` diverges everywhere,
`∑ z ^ k / k` converges everywhere except at `z = 1`, and
`∑ z ^ k / k ^ 2` converges everywhere. -/
theorem on_the_circle {z : ℂ} (hz : ‖z‖ = 1) :
    (¬ ∃ s, SumsTo (fun k => z ^ k) s) ∧
    ((∃ s, SumsTo (fun k : ℕ => 1 / ((k : ℂ) + 1) * z ^ (k + 1)) s) ↔
      z ≠ 1) ∧
    ∃ s, SumsTo (fun k : ℕ => 1 / ((k : ℂ) + 1) ^ 2 * z ^ (k + 1)) s := by
  refine ⟨(geometric_series z).2 hz.ge, ⟨?_, fun h1 => ?_⟩, ?_⟩
  · rintro ⟨s, hs⟩ rfl
    refine harmonic_slow.1 ⟨s.re, ?_⟩
    refine ((Complex.continuous_re.tendsto s).comp hs).congr fun n => ?_
    rw [Function.comp_apply, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, show 1 / ((k : ℂ) + 1) =
      ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  · have ha : Antitone fun k : ℕ => 1 / ((k : ℝ) + 1) := by
      intro m n hmn
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h2 : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h1))
    have hb : ∀ n, ‖∑ k ∈ range n, z ^ (k + 1)‖ ≤ 2 / ‖1 - z‖ := by
      intro n
      have h3 : ∑ k ∈ range n, z ^ (k + 1) =
          z * ((1 - z ^ n) / (1 - z)) := by
        rw [← geometric_partial h1, mul_sum]
        exact sum_congr rfl fun k _ => pow_succ' z k
      rw [h3, norm_mul, hz, one_mul, norm_div]
      refine div_le_div_of_nonneg_right ?_ h2.le
      calc ‖1 - z ^ n‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ n‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz, one_pow, norm_one]; norm_num
    have h4 := ha.cauchySeq_series_mul_of_tendsto_zero_of_bounded
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) hb
    obtain ⟨s, hs⟩ := cauchySeq_tendsto_of_complete h4
    refine ⟨s, hs.congr fun n => sum_congr rfl fun k _ => ?_⟩
    rw [Complex.real_smul]
    push_cast
    rfl
  · refine sumsTo_of_absConv ?_
    obtain ⟨s, hs⟩ := ratio_undecided.2.2.2
    refine ⟨s, hs.congr fun n => sum_congr rfl fun k _ => ?_⟩
    beta_reduce
    rw [norm_mul, norm_pow, hz, one_pow, mul_one, norm_div, norm_one,
      norm_pow]
    have : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast]
      push_cast
      rfl
    rw [this]

end Power

/-! ### Term by term: derivative, integral, coefficients -/

section TermByTerm

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma nat_mul_pow_bounded {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    ∃ B : ℝ, ∀ k : ℕ, ((k : ℝ) + 1) * q ^ k ≤ B := by
  have h2 := (tendsto_self_mul_const_pow_of_lt_one h0 h1).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1)
  obtain ⟨B, hB⟩ := h2.bddAbove_range
  exact ⟨B, fun k => by
    have := hB ⟨k, rfl⟩
    dsimp only at this
    linarith⟩

private lemma radius_derived (c : ℕ → 𝕜) :
    radius (fun k => ((k : 𝕜) + 1) * c (k + 1)) = radius c := by
  have nk : ∀ k : ℕ, ‖(k : 𝕜) + 1‖ = (k : ℝ) + 1 := fun k => by
    rw [← Nat.cast_add_one, RCLike.norm_natCast]
    push_cast
    rfl
  apply le_antisymm
  · refine iSup₂_le fun r ⟨C, hC⟩ => ?_
    refine le_iSup₂_of_le r ⟨max ‖c 0‖ (C * r), fun k => ?_⟩ le_rfl
    cases k with
    | zero => simp
    | succ k =>
      refine le_trans ?_ (le_max_right _ _)
      have h1 := hC k
      rw [norm_mul, nk] at h1
      have h2 : ‖c (k + 1)‖ * (r : ℝ) ^ k ≤ C := by
        refine le_trans ?_ h1
        have h3 : 0 ≤ ‖c (k + 1)‖ * (r : ℝ) ^ k := by positivity
        have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      calc ‖c (k + 1)‖ * (r : ℝ) ^ (k + 1)
          = ‖c (k + 1)‖ * (r : ℝ) ^ k * r := by ring
        _ ≤ C * r := mul_le_mul_of_nonneg_right h2 r.2
  · refine le_of_forall_lt fun r hr => ?_
    lift r to NNReal using hr.ne_top
    obtain ⟨r', hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    refine lt_of_lt_of_le hr1 ?_
    have h1 : ENNReal.ofReal (r' : ℝ) < radius c := by
      rwa [ENNReal.ofReal_coe_nnreal]
    obtain ⟨ρ, C, h2, h3, hC⟩ := exists_bound r'.2 h1
    have q0 : 0 ≤ (r' : ℝ) / ρ := div_nonneg r'.2 h3.le
    have q1 : (r' : ℝ) / ρ < 1 := (div_lt_one h3).mpr h2
    obtain ⟨B, hB⟩ := nat_mul_pow_bounded q0 q1
    have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
    refine le_iSup₂_of_le r' ⟨C / ρ * B, fun k => ?_⟩ le_rfl
    rw [norm_mul, nk]
    have h4 : ‖c (k + 1)‖ ≤ C / ρ / ρ ^ k := by
      rw [le_div_iff₀ (by positivity), le_div_iff₀ h3]
      calc ‖c (k + 1)‖ * ρ ^ k * ρ = ‖c (k + 1)‖ * ρ ^ (k + 1) := by ring
        _ ≤ C := hC _
    calc ((k : ℝ) + 1) * ‖c (k + 1)‖ * (r' : ℝ) ^ k
        ≤ ((k : ℝ) + 1) * (C / ρ / ρ ^ k) * (r' : ℝ) ^ k := by gcongr
      _ = C / ρ * (((k : ℝ) + 1) * ((r' : ℝ) / ρ) ^ k) := by
          rw [div_pow]; field_simp
      _ ≤ C / ρ * B := mul_le_mul_of_nonneg_left (hB k)
          (div_nonneg hC0 h3.le)

/-- **Differentiate term by term.** Let `f z` be the sum of
`c 0 + c 1 z + c 2 z ^ 2 + …` for `|z| < R`. The series
`c 1 + 2 c 2 z + 3 c 3 z ^ 2 + …` has the same radius, and its sum is the
derivative of `f`. Real and complex numbers are treated together. -/
theorem power_series_derivative {c : ℕ → 𝕜} {f : 𝕜 → 𝕜}
    (hf : ∀ z, ENNReal.ofReal ‖z‖ < radius c →
      SumsTo (fun k => c k * z ^ k) (f z)) :
    radius (fun k => ((k : 𝕜) + 1) * c (k + 1)) = radius c ∧
    ∀ z, ENNReal.ofReal ‖z‖ < radius c → ∃ d : 𝕜, HasDerivAt f d z ∧
      SumsTo (fun k => ((k : 𝕜) + 1) * c (k + 1) * z ^ k) d := by
  refine ⟨radius_derived c, fun z hz => ?_⟩
  -- a disc around `0` that contains `z` and lies inside the disc
  obtain ⟨ρ, C, h1, h2, hC⟩ := exists_bound (norm_nonneg z) hz
  obtain ⟨r, h3, h4⟩ := exists_between h1
  have r0 : 0 < r := (norm_nonneg z).trans_lt h3
  have hR : ∀ w : 𝕜, ‖w‖ < r → ENNReal.ofReal ‖w‖ < radius c := by
    intro w hw
    have h5 : ENNReal.ofReal ρ ≤ radius c := by
      have h6 : ENNReal.ofReal ρ = ((ρ.toNNReal : NNReal) : ENNReal) := rfl
      rw [h6]
      refine le_iSup₂_of_le ρ.toNNReal ⟨C, fun k => ?_⟩ le_rfl
      rw [Real.coe_toNNReal ρ h2.le]
      exact hC k
    exact ((ENNReal.ofReal_lt_ofReal_iff h2).mpr (hw.trans h4)).trans_le h5
  have q0 : 0 ≤ r / ρ := by positivity
  have q1 : r / ρ < 1 := (div_lt_one h2).mpr h4
  have hu : Summable fun k : ℕ => C / r * ((k : ℝ) * (r / ρ) ^ k) := by
    refine Summable.mul_left _ ?_
    have := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r / ρ)
      (by rwa [Real.norm_of_nonneg q0])
    exact this.summable
  have hsum : ∀ w : 𝕜, ‖w‖ < r → Summable fun k => c k * w ^ k :=
    fun w hw => Summable.of_norm
      (absConv_iff.mp ((radius_theorem c).1 w (hR w hw)))
  have hder := hasDerivAt_tsum_of_isPreconnected (𝕜 := 𝕜) (F := 𝕜)
    (g := fun k w => c k * w ^ k)
    (g' := fun k w => c k * ((k : 𝕜) * w ^ (k - 1)))
    (t := Metric.ball 0 r) (y₀ := 0) (y := z) hu Metric.isOpen_ball
    (convex_ball (0 : 𝕜) r).isPreconnected
    (fun k w _ => (hasDerivAt_pow k w).const_mul (c k))
    (fun k w hw => ?_) (Metric.mem_ball_self r0)
    (hsum 0 (by rwa [norm_zero])) (by simpa using h3)
  · refine ⟨_, hder.congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [Metric.isOpen_ball.mem_nhds
        (show z ∈ Metric.ball (0 : 𝕜) r by simpa using h3)] with w hw
      have hw' : ‖w‖ < r := by simpa using hw
      exact sum_unique (hf w (hR w hw')) (hsum w hw').hasSum.tendsto_sum_nat
    · have h5 : AbsConv fun k => ((k : 𝕜) + 1) * c (k + 1) * z ^ k :=
        (radius_theorem _).1 z (by rw [radius_derived]; exact hz)
      have h6 := (Summable.of_norm (absConv_iff.mp h5)).hasSum
      have h7 : HasSum (fun k : ℕ => c k * ((k : 𝕜) * z ^ (k - 1)))
          (∑' k : ℕ, ((k : 𝕜) + 1) * c (k + 1) * z ^ k) := by
        refine (hasSum_nat_add_iff' 1).mp ?_
        simp only [sum_range_one, Nat.cast_zero, zero_mul, mul_zero,
          sub_zero, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        refine h6.congr_fun ?_
        intro k
        ring
      rw [h7.tsum_eq]
      exact h6.tendsto_sum_nat
  · have hw' : ‖w‖ ≤ r := by
      have : ‖w‖ < r := by simpa using hw
      exact this.le
    cases k with
    | zero => simp
    | succ k =>
      have h5 := hC (k + 1)
      have h6 : ‖c (k + 1)‖ ≤ C / ρ ^ (k + 1) := by
        rwa [le_div_iff₀ (by positivity)]
      have hC0 : 0 ≤ C := le_trans (by positivity) (hC 0)
      rw [norm_mul, norm_mul, norm_pow, RCLike.norm_natCast,
        Nat.add_sub_cancel]
      calc ‖c (k + 1)‖ * (((k + 1 : ℕ) : ℝ) * ‖w‖ ^ k)
          ≤ C / ρ ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * r ^ k) := by gcongr
        _ = C / r * (((k + 1 : ℕ) : ℝ) * (r / ρ) ^ (k + 1)) := by
            rw [div_pow]; field_simp; ring

end TermByTerm

section Coefficients

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma sum_at_zero (c : ℕ → 𝕜) :
    SumsTo (fun k => c k * (0 : 𝕜) ^ k) (c 0) := by
  have h : HasSum (fun k => c k * (0 : 𝕜) ^ k) (c 0 * 0 ^ 0) :=
    hasSum_single 0 fun k hk => by rw [zero_pow hk, mul_zero]
  rw [pow_zero, mul_one] at h
  exact h.tendsto_sum_nat

private lemma nhds_radius {c : ℕ → 𝕜} (hc : 0 < radius c) :
    ∀ᶠ z in 𝓝 (0 : 𝕜), ENNReal.ofReal ‖z‖ < radius c := by
  have h : Tendsto (fun z : 𝕜 => ENNReal.ofReal ‖z‖) (𝓝 0) (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.comp
      (continuous_norm (E := 𝕜))).tendsto 0
    rwa [Function.comp_apply, norm_zero, ENNReal.ofReal_zero] at h1
  exact h.eventually (gt_mem_nhds hc)

/-- **The coefficients are Taylor's.** If `f` is the sum of a power series
with a positive radius, then `c k` is the `k`-th derivative of `f` at `0`
divided by `k!`. -/
theorem taylor_coefficients {c : ℕ → 𝕜} {f : 𝕜 → 𝕜} (hc : 0 < radius c)
    (hf : ∀ z, ENNReal.ofReal ‖z‖ < radius c →
      SumsTo (fun k => c k * z ^ k) (f z)) (k : ℕ) :
    c k = iteratedDeriv k f 0 / k.factorial := by
  have key : ∀ (k : ℕ) (c : ℕ → 𝕜) (f : 𝕜 → 𝕜), 0 < radius c →
      (∀ z, ENNReal.ofReal ‖z‖ < radius c →
        SumsTo (fun k => c k * z ^ k) (f z)) →
      iteratedDeriv k f 0 = k.factorial * c k := by
    intro k
    induction k with
    | zero =>
      intro c f hc hf
      have h1 := hf 0 (by simpa using hc)
      rw [iteratedDeriv_zero, sum_unique h1 (sum_at_zero c)]
      simp
    | succ k ih =>
      intro c f hc hf
      obtain ⟨hr, hd⟩ := power_series_derivative hf
      have h1 : ∀ z, ENNReal.ofReal ‖z‖ <
          radius (fun k => ((k : 𝕜) + 1) * c (k + 1)) →
          SumsTo (fun k => ((k : 𝕜) + 1) * c (k + 1) * z ^ k)
            (deriv f z) := by
        intro z hz
        rw [hr] at hz
        obtain ⟨d, h2, h3⟩ := hd z hz
        rwa [h2.deriv]
      rw [iteratedDeriv_succ', ih _ _ (by rwa [hr]) h1, Nat.factorial_succ]
      push_cast
      ring
  rw [key k c f hc hf, mul_div_cancel_left₀]
  exact_mod_cast k.factorial_ne_zero

/-- **A function has at most one power series**: if two of them, with
positive radii, have the same sums near `0`, they have the same
coefficients. -/
theorem power_series_unique {b c : ℕ → 𝕜} {f g : 𝕜 → 𝕜}
    (hb : 0 < radius b) (hc : 0 < radius c)
    (hf : ∀ z, ENNReal.ofReal ‖z‖ < radius b →
      SumsTo (fun k => b k * z ^ k) (f z))
    (hg : ∀ z, ENNReal.ofReal ‖z‖ < radius c →
      SumsTo (fun k => c k * z ^ k) (g z))
    (h : ∀ᶠ z in 𝓝 0, f z = g z) : b = c := by
  funext k
  rw [taylor_coefficients hb hf k, taylor_coefficients hc hg k,
    Filter.EventuallyEq.iteratedDeriv_eq k h]

/-- **Integrate term by term.** For a real `x` with `|x| < R` the integral of
the sum from `0` to `x` is `c 0 x + c 1 x ^ 2 / 2 + c 2 x ^ 3 / 3 + …`. -/
theorem power_series_integral {c : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, ENNReal.ofReal ‖x‖ < radius c →
      SumsTo (fun k => c k * x ^ k) (f x)) {x : ℝ}
    (hx : ENNReal.ofReal ‖x‖ < radius c) :
    SumsTo (fun k => c k * (x ^ (k + 1) / (k + 1)))
      (∫ t in (0 : ℝ)..x, f t) := by
  obtain ⟨s, hu⟩ := (radius_theorem c).2.1 ‖x‖ (norm_nonneg x) hx
  have mem : ∀ t ∈ Set.uIcc 0 x, ‖t‖ ≤ ‖x‖ := by
    intro t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases Set.mem_uIcc.mp ht with h | h
    · rw [abs_of_nonneg h.1]; exact h.2.trans (le_abs_self x)
    · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.trans h.2)]; linarith [h.1]
  have hin : ∀ t ∈ Set.uIcc 0 x, ENNReal.ofReal ‖t‖ < radius c :=
    fun t ht => (ENNReal.ofReal_le_ofReal (mem t ht)).trans_lt hx
  have hs : ∀ t ∈ Set.uIcc 0 x, s t = f t := fun t ht =>
    sum_unique (uniform_pointwise hu t (mem t ht)) (hf t (hin t ht))
  have hcont : ∀ n, Continuous fun t : ℝ => ∑ k ∈ range n, c k * t ^ k :=
    fun n => by fun_prop
  have term : ∀ n, ∫ t in (0 : ℝ)..x, ∑ k ∈ range n, c k * t ^ k =
      ∑ k ∈ range n, c k * (x ^ (k + 1) / (k + 1)) := by
    intro n
    rw [intervalIntegral.integral_finsetSum fun k _ =>
      Continuous.intervalIntegrable (by fun_prop) _ _]
    refine sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_pow]
    simp
  rw [SumsTo]
  simp only [← term]
  rcases le_total 0 x with h0 | h0
  · have h1 : Uniform (fun n t => ∑ k ∈ range n, c k * t ^ k) f
        (Set.Icc 0 x) := by
      intro ε hε
      obtain ⟨n₀, h₀⟩ := hu ε hε
      refine ⟨n₀, fun n hn t ht => ?_⟩
      have ht' : t ∈ Set.uIcc 0 x := by rwa [Set.uIcc_of_le h0]
      rw [← hs t ht']
      exact h₀ n hn t (mem t ht')
    exact (limit_integral h0 h1 fun n => (hcont n).continuousOn).2
  · have h1 : Uniform (fun n t => ∑ k ∈ range n, c k * t ^ k) f
        (Set.Icc x 0) := by
      intro ε hε
      obtain ⟨n₀, h₀⟩ := hu ε hε
      refine ⟨n₀, fun n hn t ht => ?_⟩
      have ht' : t ∈ Set.uIcc 0 x := by rwa [Set.uIcc_of_ge h0]
      rw [← hs t ht']
      exact h₀ n hn t (mem t ht')
    have h2 := (limit_integral h0 h1 fun n => (hcont n).continuousOn).2.neg
    simpa only [← intervalIntegral.integral_symm] using h2

end Coefficients

section Examples

/-- **The first head.** For `|q| < 1` the derivative of the geometric series,
times `q`, is `q + 2 q ^ 2 + 3 q ^ 3 + … = q / (1 - q) ^ 2`. For `q = 1/2`
the sum is `2`: a fair coin shows its first head in the `k`-th toss with the
probability `1 / 2 ^ k`, and so after `2` tosses on the average. -/
theorem first_head :
    (∀ q : ℝ, |q| < 1 → SumsTo (fun k : ℕ => (k : ℝ) * q ^ k)
      (q / (1 - q) ^ 2)) ∧
    SumsTo (fun k : ℕ => (k : ℝ) / 2 ^ k) 2 := by
  have h : ∀ q : ℝ, |q| < 1 → SumsTo (fun k : ℕ => (k : ℝ) * q ^ k)
      (q / (1 - q) ^ 2) := fun q hq =>
    (hasSum_coe_mul_geometric_of_norm_lt_one hq).tendsto_sum_nat
  refine ⟨h, ?_⟩
  have h1 := h (1 / 2) (by rw [abs_of_pos] <;> norm_num)
  rw [show (1 / 2 : ℝ) / (1 - 1 / 2) ^ 2 = 2 by norm_num] at h1
  refine h1.congr fun n => sum_congr rfl fun k _ => ?_
  beta_reduce
  rw [div_pow, one_pow]
  ring

/-- **The series of the logarithm**, for `-1 < x ≤ 1`. Inside it is the
geometric series of `1 / (1 + t)`, integrated from `0` to `x`. -/
theorem log_series {x : ℝ} (h0 : -1 < x) (h1 : x ≤ 1) :
    SumsTo (fun k : ℕ => (-1) ^ k * (x ^ (k + 1) / (k + 1)))
      (Real.log (1 + x)) := by
  rcases eq_or_lt_of_le h1 with rfl | h1
  · rw [show (1 : ℝ) + 1 = 2 by norm_num]
    refine ln_two.2.congr fun n => sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [one_pow]
  · have h2 : |-x| < 1 := by rw [abs_neg, abs_lt]; exact ⟨h0, h1⟩
    have h3 := (Real.hasSum_pow_div_log_of_abs_lt_one h2).neg
    rw [neg_neg, sub_neg_eq_add] at h3
    refine h3.tendsto_sum_nat.congr fun n => sum_congr rfl fun k _ => ?_
    rw [neg_pow x, pow_succ (-1 : ℝ)]
    ring

/-- On `[0, 1]` the convergence of the last series is uniform, with an error
of at most `1 / (n + 1)` after `n` terms: this is the bound for alternating
series. So the end point `x = 1` is not an exception. -/
theorem log_series_uniform (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    |Real.log (1 + x) -
      ∑ k ∈ range n, (-1) ^ k * (x ^ (k + 1) / (k + 1))| ≤ 1 / (n + 1) := by
  have ha : Antitone fun k : ℕ => x ^ (k + 1) / ((k : ℝ) + 1) := by
    refine antitone_nat_of_succ_le fun k => ?_
    refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
    · exact pow_le_pow_of_le_one h0 h1 (by omega)
    · push_cast; linarith
  have hb : ∀ k : ℕ, x ^ (k + 1) / ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
    fun k => div_le_div_of_nonneg_right (pow_le_one₀ h0 h1) (by positivity)
  have hz : Tendsto (fun k : ℕ => x ^ (k + 1) / ((k : ℝ) + 1)) atTop
      (𝓝 0) :=
    squeeze_zero (fun k => by positivity) hb
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨s, hs, h2⟩ := alternating ha hz
  rw [sum_unique (log_series (by linarith) h1) hs]
  obtain ⟨h3, h4⟩ := h2 n
  have h5 : |(-1 : ℝ) ^ n * (s - ∑ k ∈ range n, (-1) ^ k *
      (x ^ (k + 1) / ((k : ℝ) + 1)))| ≤ 1 / (n + 1) := by
    rw [abs_of_nonneg h3]
    exact h4.trans (hb n)
  rwa [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at h5

/-- **The series of the arc tangent**, for `-1 ≤ x ≤ 1`: the geometric series
of `1 / (1 + t ^ 2)`, integrated from `0` to `x`. For `x = 1` it is
**Leibniz's series** for `π / 4`. -/
theorem arctan_series {x : ℝ} (h0 : -1 ≤ x) (h1 : x ≤ 1) :
    SumsTo (fun k : ℕ => (-1) ^ k * (x ^ (2 * k + 1) / (2 * k + 1)))
      (Real.arctan x) := by
  have one : SumsTo (fun k : ℕ => (-1 : ℝ) ^ k *
      (1 ^ (2 * k + 1) / (2 * k + 1))) (Real.arctan 1) := by
    rw [Real.arctan_one]
    refine Real.tendsto_sum_pi_div_four.congr fun n =>
      sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [one_pow]
    ring
  rcases eq_or_lt_of_le h1 with rfl | h1
  · exact one
  rcases eq_or_lt_of_le h0 with rfl | h0
  · rw [Real.arctan_neg]
    refine one.neg.congr fun n => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [Odd.neg_pow ⟨k, rfl⟩ (1 : ℝ)]
    ring
  · have h2 : ‖x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_lt]; exact ⟨h0, h1⟩
    refine (Real.hasSum_arctan h2).tendsto_sum_nat.congr fun n =>
      sum_congr rfl fun k _ => ?_
    push_cast
    ring

private lemma desc_prod (a : ℝ) (k : ℕ) :
    (descPochhammer ℤ k).smeval a = ∏ i ∈ range k, (a - i) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← ih]
    simp [descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_natCast]

/-- **Newton's binomial series**: `(1 + x) ^ a` for every real exponent `a`
and `|x| < 1`. The coefficient of `x ^ k` is
`a (a - 1) ⋯ (a - k + 1) / k!`. -/
theorem binomial_series (a : ℝ) {x : ℝ} (hx : |x| < 1) :
    SumsTo (fun k : ℕ => (∏ i ∈ range k, (a - i)) / k.factorial * x ^ k)
      ((1 + x) ^ a) := by
  have h := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := a)
  have hx' : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
    simpa using hx
  have h1 := h.hasSum hx'
  rw [zero_add] at h1
  refine h1.tendsto_sum_nat.congr fun n => sum_congr rfl fun k _ => ?_
  have h2 : Ring.choose a k = (∏ i ∈ range k, (a - i)) / k.factorial := by
    rw [eq_div_iff (by exact_mod_cast k.factorial_ne_zero), ← desc_prod,
      Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul, mul_comm]
  rw [binomialSeries_apply, h2, List.ofFn_const, List.prod_replicate,
    smul_eq_mul]

/-- **Abel's theorem at the end point.** If the series `c 0 + c 1 + c 2 + …`
converges to `s`, then the sums of `c 0 + c 1 x + c 2 x ^ 2 + …` tend to `s`
as `x` tends to `1` from below. The converse fails: `1 - 1 + 1 - …` has no
sum, but `1 - x + x ^ 2 - … = 1 / (1 + x)` tends to `1/2`. -/
theorem abel_limit {c : ℕ → ℝ} {s : ℝ} (h : SumsTo c s) :
    Tendsto (fun x => ∑' k, c k * x ^ k) (𝓝[<] 1) (𝓝 s) :=
  Real.tendsto_tsum_powerSeries_nhdsWithin_lt h

/-- The converse of Abel's theorem fails. -/
theorem abel_no_converse :
    (¬ ∃ s : ℝ, SumsTo (fun k : ℕ => (-1 : ℝ) ^ k) s) ∧
    (∀ x : ℝ, |x| < 1 →
      SumsTo (fun k : ℕ => (-1) ^ k * x ^ k) (1 / (1 + x))) ∧
    Tendsto (fun x : ℝ => 1 / (1 + x)) (𝓝[<] 1) (𝓝 (1 / 2)) := by
  refine ⟨(geometric_series (-1 : ℝ)).2 (by simp), fun x hx => ?_, ?_⟩
  · have h := (geometric_series (-x)).1 (by simpa using hx)
    rw [sub_neg_eq_add] at h
    refine h.congr fun n => sum_congr rfl fun k _ => ?_
    exact neg_pow x k
  · have h0 : ContinuousAt (fun x : ℝ => 1 + x) 1 := by fun_prop
    have h2 : (1 : ℝ) + 1 ≠ 0 := by norm_num
    have h1 : Tendsto (fun x : ℝ => 1 / (1 + x)) (𝓝 1) (𝓝 (1 / (1 + 1))) :=
      tendsto_const_nhds.div h0.tendsto h2
    rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num] at h1
    exact h1.mono_left nhdsWithin_le_nhds

/-- **Abel's exception.** `sin x - sin (2 x) / 2 + sin (3 x) / 3 - …` is a
sum of continuous functions, but it jumps: it is `x / 2` for `-π < x < π`
and `0` at `x = π`. Proof: the series of `log (1 + w)` converges at
`w = e ^ (i x)`, a point of the circle; by Abel's limit theorem its sum there
is `log (1 + e ^ (i x))`, and the imaginary part of this is `x / 2`. -/
theorem abel_exception :
    (∀ x : ℝ, -Real.pi < x → x < Real.pi →
      SumsTo (fun k : ℕ => (-1) ^ k * (Real.sin ((k + 1) * x) / (k + 1)))
        (x / 2)) ∧
    SumsTo (fun k : ℕ =>
      (-1) ^ k * (Real.sin ((k + 1) * Real.pi) / (k + 1))) 0 := by
  constructor
  · intro x h0 h1
    set w : ℂ := Complex.exp (x * Complex.I) with hw
    have wn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I x
    have c0 : 0 < Real.cos (x / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have h2 : 1 + w = ((2 * Real.cos (x / 2) : ℝ) : ℂ) *
        (Complex.cos ((x / 2 : ℝ) : ℂ) +
          Complex.sin ((x / 2 : ℝ) : ℂ) * Complex.I) := by
      have e1 : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
        rw [← Real.cos_two_mul]; congr 1; ring
      have e2 : Real.sin x = 2 * Real.sin (x / 2) * Real.cos (x / 2) := by
        rw [← Real.sin_two_mul]; congr 1; ring
      rw [hw, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, e1, e2]
      push_cast
      ring
    have h4 : (Complex.log (1 + w)).im = x / 2 := by
      rw [Complex.log_im, h2, Complex.arg_mul_cos_add_sin_mul_I
        (by positivity) ⟨by linarith [Real.pi_pos], by linarith⟩]
    have h3 : 1 + w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      left
      rw [h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      nlinarith
    have wne : -w ≠ 1 := by
      intro h
      have h5 : 1 + w = 0 := by linear_combination -h
      rw [h5] at h3
      exact Complex.zero_notMem_slitPlane h3
    obtain ⟨s, hs⟩ :=
      (on_the_circle (z := -w) (by rw [norm_neg, wn])).2.1.2 wne
    have h6 : s = -Complex.log (1 + w) := by
      have e1 : Tendsto (fun r : ℝ => -Complex.log (1 + w * r) / r)
          (𝓝[<] 1) (𝓝 (-Complex.log (1 + w))) := by
        have c1 : ContinuousAt (fun r : ℝ => (1 + w * r : ℂ)) 1 := by
          fun_prop
        have c2 : ContinuousAt (fun r : ℝ => (r : ℂ)) 1 := by fun_prop
        have c3 := ((c1.clog (by simpa using h3)).neg.div c2
          (by simp)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simp only [Pi.div_def, Pi.neg_def] at c3
        simpa using c3
      refine tendsto_nhds_unique (tendsto_map'_iff.1
        (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hs)) (e1.congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with r hr
      have r0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.1.ne'
      have z1 : ‖-w * (r : ℂ)‖ < 1 := by
        rw [norm_mul, norm_neg, wn, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.1.le]
        exact hr.2
      have k1 := ((hasSum_nat_add_iff' 1).2
        (Complex.hasSum_taylorSeries_neg_log z1)).div_const (r : ℂ)
      have k2 : HasSum (fun n : ℕ =>
          1 / ((n : ℂ) + 1) * (-w) ^ (n + 1) * (r : ℂ) ^ n)
          (-Complex.log (1 + w * r) / r) := by
        convert k1 using 1
        · ext n
          have n0 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
          push_cast
          rw [mul_pow, pow_succ (r : ℂ)]
          field_simp
        · simp
      exact k2.tsum_eq.symm
    have h7 := ((Complex.continuous_im.tendsto s).comp hs).neg
    rw [h6, Complex.neg_im, h4, neg_neg] at h7
    refine h7.congr fun n => ?_
    rw [Function.comp_apply, Complex.im_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have h8 : (-w) ^ (k + 1) = (((-1) ^ (k + 1) : ℝ) : ℂ) *
        Complex.exp ((((k + 1) * x : ℝ) : ℂ) * Complex.I) := by
      rw [neg_pow, hw, ← Complex.exp_natCast_mul]
      push_cast
      ring_nf
    rw [h8, show 1 / ((k : ℂ) + 1) = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) by
      push_cast; rfl, Complex.im_ofReal_mul, Complex.im_ofReal_mul,
      Complex.exp_ofReal_mul_I_im, pow_succ]
    ring
  · refine tendsto_const_nhds.congr fun n => ?_
    refine (sum_eq_zero fun k _ => ?_).symm
    have h := Real.sin_nat_mul_pi (k + 1)
    push_cast at h
    rw [h, zero_div, mul_zero]

end Examples

/-! ### The exponential function and Euler's formula -/

section Exponential

/-- **The series of the exponential function**, for real and for complex
numbers. -/
theorem exp_series :
    (∀ x : ℝ, SumsTo (fun k : ℕ => x ^ k / k.factorial) (Real.exp x)) ∧
    ∀ z : ℂ, SumsTo (fun k : ℕ => z ^ k / k.factorial) (Complex.exp z) := by
  constructor
  · intro x
    have h := NormedSpace.expSeries_div_hasSum_exp x
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.tendsto_sum_nat
  · intro z
    have h := NormedSpace.expSeries_div_hasSum_exp z
    rw [← Complex.exp_eq_exp_ℂ] at h
    exact h.tendsto_sum_nat

/-- **What is missing after `n` terms** is at most the next term, taken with
absolute values, times `e ^ |z|`. It tends to `0` for every `z`. -/
theorem exp_remainder (z : ℂ) (n : ℕ) :
    ‖Complex.exp z - ∑ k ∈ range n, z ^ k / k.factorial‖ ≤
      ‖z‖ ^ n / n.factorial * Real.exp ‖z‖ := by
  have h1 := (first_terms _ n _).mpr (exp_series.2 z)
  have h2 := (sum_linear (exp_series.1 ‖z‖) (exp_series.1 ‖z‖)
    (‖z‖ ^ n / n.factorial)).2
  refine le_of_tendsto_of_tendsto' h1.norm h2 fun m => ?_
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast, smul_eq_mul, pow_add,
    div_mul_div_comm, mul_comm (‖z‖ ^ k)]
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  have h3 : n.factorial * k.factorial ≤ (k + n).factorial := by
    rw [mul_comm]
    exact Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add k n)
  exact_mod_cast h3

/-- **The series of sine and cosine**, for every real `x`. -/
theorem sin_cos_series (x : ℝ) :
    SumsTo (fun k : ℕ => (-1) ^ k * (x ^ (2 * k + 1) / (2 * k + 1).factorial))
      (Real.sin x) ∧
    SumsTo (fun k : ℕ => (-1) ^ k * (x ^ (2 * k) / (2 * k).factorial))
      (Real.cos x) := by
  constructor
  · refine (Real.hasSum_sin x).tendsto_sum_nat.congr fun n =>
      sum_congr rfl fun k _ => ?_
    ring
  · refine (Real.hasSum_cos x).tendsto_sum_nat.congr fun n =>
      sum_congr rfl fun k _ => ?_
    ring

/-- **`e ^ z · e ^ w = e ^ (z + w)`, from the series alone.** The products
`z ^ k / k! · w ^ m / m!` with `k + m = n` add up to `(z + w) ^ n / n!`: this
is the binomial theorem. Then use Cauchy's product. -/
theorem exp_add (z w : ℂ) :
    (∀ n : ℕ, ∑ k ∈ range (n + 1), z ^ k / k.factorial *
      (w ^ (n - k) / (n - k).factorial) = (z + w) ^ n / n.factorial) ∧
    Complex.exp z * Complex.exp w = Complex.exp (z + w) := by
  have binom : ∀ n : ℕ, ∑ k ∈ range (n + 1), z ^ k / k.factorial *
      (w ^ (n - k) / (n - k).factorial) = (z + w) ^ n / n.factorial := by
    intro n
    rw [add_pow, sum_div]
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [Nat.cast_choose ℂ hk']
    have h1 : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    field_simp
  refine ⟨binom, ?_⟩
  have abs : ∀ u : ℂ, AbsConv fun k : ℕ => u ^ k / k.factorial := by
    intro u
    refine ⟨_, (exp_series.1 ‖u‖).congr fun n =>
      sum_congr rfl fun k _ => ?_⟩
    beta_reduce
    rw [norm_div, norm_pow, Complex.norm_natCast]
  have h := (cauchy_product (abs z) (abs w) (exp_series.2 z)
    (exp_series.2 w)).2
  exact sum_unique h ((exp_series.2 (z + w)).congr fun n =>
    sum_congr rfl fun k _ => (binom k).symm)

/-- **Euler's formula.** In the series of `e ^ (i φ)` the even terms are the
series of the cosine, and the odd ones are `i` times the series of the
sine. -/
theorem euler_formula (φ : ℝ) :
    (∀ m : ℕ, (Complex.I * φ) ^ (2 * m) / (2 * m).factorial =
        (((-1) ^ m * (φ ^ (2 * m) / (2 * m).factorial) : ℝ) : ℂ) ∧
      (Complex.I * φ) ^ (2 * m + 1) / (2 * m + 1).factorial = Complex.I *
        (((-1) ^ m * (φ ^ (2 * m + 1) / (2 * m + 1).factorial) : ℝ) : ℂ)) ∧
    Complex.exp (Complex.I * φ) = Real.cos φ + Complex.I * Real.sin φ := by
  have terms : ∀ m : ℕ, (Complex.I * φ) ^ (2 * m) / (2 * m).factorial =
        (((-1) ^ m * (φ ^ (2 * m) / (2 * m).factorial) : ℝ) : ℂ) ∧
      (Complex.I * φ) ^ (2 * m + 1) / (2 * m + 1).factorial = Complex.I *
        (((-1) ^ m * (φ ^ (2 * m + 1) / (2 * m + 1).factorial) : ℝ) :
          ℂ) := by
    intro m
    have h : Complex.I ^ (2 * m) = (-1) ^ m := by rw [pow_mul, Complex.I_sq]
    constructor
    · rw [mul_pow, h]; push_cast; ring
    · rw [mul_pow, pow_succ Complex.I, h]; push_cast; ring
  refine ⟨terms, ?_⟩
  -- the partial sums with an even number of terms
  have h1 : Tendsto (fun n : ℕ => ∑ k ∈ range (2 * n),
      (Complex.I * φ) ^ k / k.factorial) atTop
      (𝓝 (Complex.exp (Complex.I * φ))) :=
    (exp_series.2 (Complex.I * φ)).comp (tendsto_id.const_mul_atTop' two_pos)
  have h2 : ∀ n : ℕ, ∑ k ∈ range (2 * n),
      (Complex.I * φ) ^ k / k.factorial =
      ((∑ k ∈ range n, (-1) ^ k * (φ ^ (2 * k) / (2 * k).factorial) : ℝ) :
        ℂ) + Complex.I * ((∑ k ∈ range n, (-1) ^ k *
          (φ ^ (2 * k + 1) / (2 * k + 1).factorial) : ℝ) : ℂ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ,
        sum_range_succ, ih, (terms n).1, (terms n).2, sum_range_succ _ n,
        sum_range_succ _ n, Complex.ofReal_add, Complex.ofReal_add]
      ring
  have re := (Complex.continuous_ofReal.tendsto _).comp (sin_cos_series φ).2
  have im := (Complex.continuous_ofReal.tendsto _).comp (sin_cos_series φ).1
  exact tendsto_nhds_unique h1
    ((re.add (im.const_mul Complex.I)).congr fun n => (h2 n).symm)

/-- **What follows from Euler's formula**: `e ^ (i π) = -1`; the numbers
`e ^ (i φ)` lie on the unit circle; and the rule `e ^ (i α) e ^ (i β) =
e ^ (i (α + β))` contains both addition theorems. -/
theorem euler_consequences :
    Complex.exp (Complex.I * Real.pi) = -1 ∧
    (∀ φ : ℝ, ‖Complex.exp (Complex.I * φ)‖ = 1) ∧
    ∀ α β : ℝ,
      Real.cos (α + β) = Real.cos α * Real.cos β - Real.sin α * Real.sin β ∧
      Real.sin (α + β) =
        Real.sin α * Real.cos β + Real.cos α * Real.sin β := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(euler_formula Real.pi).2]
    simp
  · intro φ
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I φ
  · intro α β
    have h := (exp_add (Complex.I * α) (Complex.I * β)).2
    rw [← mul_add, ← Complex.ofReal_add, (euler_formula α).2,
      (euler_formula β).2, (euler_formula (α + β)).2] at h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at h1 h2
    constructor <;> linarith

/-- **The mirror `φ ↦ -φ`** carries `e ^ (i φ)` to its mirror image in the
real axis. So the cosine is the even half of `e ^ (i φ)`, and `i` times the
sine is the odd half. -/
theorem euler_mirror (φ : ℝ) :
    Complex.exp (Complex.I * (-φ : ℝ)) =
      (starRingEnd ℂ) (Complex.exp (Complex.I * φ)) ∧
    (Real.cos φ : ℂ) = (Complex.exp (Complex.I * φ) +
      Complex.exp (Complex.I * (-φ : ℝ))) / 2 ∧
    (Real.sin φ : ℂ) = (Complex.exp (Complex.I * φ) -
      Complex.exp (Complex.I * (-φ : ℝ))) / (2 * Complex.I) := by
  rw [(euler_formula φ).2, (euler_formula (-φ)).2, Real.cos_neg,
    Real.sin_neg]
  refine ⟨?_, ?_, ?_⟩
  · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg]
    ring
  · push_cast
    ring
  · have hI := Complex.I_ne_zero
    push_cast
    field_simp
    ring

/-- **The same formula as a motion.** The point `e ^ (i t)` moves on the unit
circle with the velocity `i e ^ (i t)`: the position, turned by a right
angle. The speed is `1`, so after the time `t` the point has gone the arc
`t`. -/
theorem circle_motion (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * t))
      (Complex.I * Complex.exp (Complex.I * t)) t ∧
    Complex.exp (Complex.I * (0 : ℝ)) = 1 ∧
    ‖Complex.I * Complex.exp (Complex.I * t)‖ = 1 := by
  refine ⟨?_, by simp, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => Complex.I * (t : ℂ)) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
    refine h1.cexp.congr_deriv ?_
    ring
  · rw [norm_mul, Complex.norm_I, euler_consequences.2.1, one_mul]

end Exponential

/-! ### Why `1 / (1 + x ^ 2)` has the radius `1` -/

section Radius

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma radius_le_of_sum {b c : ℕ → 𝕜}
    (h : ∀ z : 𝕜, ENNReal.ofReal ‖z‖ < radius c →
      ∃ s, SumsTo (fun k => b k * z ^ k) s) : radius c ≤ radius b := by
  refine le_of_forall_lt fun r hr => ?_
  lift r to NNReal using hr.ne_top
  obtain ⟨r', h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
  by_contra h3
  rw [not_lt] at h3
  have h4 : ‖((r' : ℝ) : 𝕜)‖ = r' := by
    rw [RCLike.norm_ofReal, NNReal.abs_eq]
  have h5 : ENNReal.ofReal ‖((r' : ℝ) : 𝕜)‖ = r' := by
    rw [h4, ENNReal.ofReal_coe_nnreal]
  exact ((radius_theorem b).2.2 ((r' : ℝ) : 𝕜)
    (by rw [h5]; exact h3.trans_lt h1)).2 (h _ (by rwa [h5]))

private lemma times_one_add_sq {c : ℕ → 𝕜} {z s : 𝕜}
    (h : SumsTo (fun k => c k * z ^ k) s) :
    SumsTo (fun k => (c k + if 2 ≤ k then c (k - 2) else 0) * z ^ k)
      ((1 + z ^ 2) * s) := by
  have h1 : SumsTo (fun k => (if 2 ≤ k then c (k - 2) else 0) * z ^ k)
      (z ^ 2 * s) := by
    rw [← first_terms _ 2]
    have h2 := (sum_linear h h (z ^ 2)).2
    simp only [smul_eq_mul] at h2
    have h3 : ∑ k ∈ range 2, (if 2 ≤ k then c (k - 2) else 0) * z ^ k =
        0 := by
      simp [sum_range_succ]
    rw [h3, sub_zero]
    refine h2.congr fun n => sum_congr rfl fun k _ => ?_
    simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel]
    ring
  have h4 := (sum_linear h h1 (1 : 𝕜)).1
  rw [show s + z ^ 2 * s = (1 + z ^ 2) * s by ring] at h4
  exact h4.congr fun n => sum_congr rfl fun k _ => by ring

/-- **The geometric series for `1 / (1 + x ^ 2)`** converges for
`|x| < 1`. -/
theorem one_over_one_add_sq {x : ℝ} (hx : |x| < 1) :
    SumsTo (fun k : ℕ => (-1) ^ k * x ^ (2 * k)) (1 / (1 + x ^ 2)) := by
  have h := (geometric_series (-x ^ 2)).1 (by
    rw [norm_neg, norm_pow, Real.norm_eq_abs]
    exact pow_lt_one₀ (abs_nonneg x) hx two_ne_zero)
  rw [sub_neg_eq_add] at h
  refine h.congr fun n => sum_congr rfl fun k _ => ?_
  beta_reduce
  rw [neg_pow, pow_mul]

/-- **The radius sees the complex plane.** Let a real power series have the
sum `1 / (1 + x ^ 2)` near `0`. Then `(1 + z ^ 2) f(z) = 1` for the sum
`f(z)` at every complex `z` inside its disc. So `z = i` cannot lie inside,
and the radius is exactly `1`, although `1 / (1 + x ^ 2)` is smooth on the
whole line. -/
theorem why_radius_one {c : ℕ → ℝ} {f : ℝ → ℝ} (hc : 0 < radius c)
    (hf : ∀ x, ENNReal.ofReal ‖x‖ < radius c →
      SumsTo (fun k => c k * x ^ k) (f x))
    (h : ∀ᶠ x in 𝓝 0, f x = 1 / (1 + x ^ 2)) :
    (∀ z : ℂ, ENNReal.ofReal ‖z‖ < radius c →
      ∃ s, SumsTo (fun k => (c k : ℂ) * z ^ k) s ∧ (1 + z ^ 2) * s = 1) ∧
    (1 : ℂ) + Complex.I ^ 2 = 0 ∧ radius c = 1 := by
  set d : ℕ → ℝ := fun k => c k + if 2 ≤ k then c (k - 2) else 0 with hd
  -- the constant function `1` as a power series
  set e : ℕ → ℝ := fun k => if k = 0 then 1 else 0 with he
  have es : ∀ {𝕂 : Type} [RCLike 𝕂] (z : 𝕂),
      SumsTo (fun k => (((e k : ℝ)) : 𝕂) * z ^ k) 1 := by
    intro 𝕂 _ z
    have h1 : HasSum (fun k => (((e k : ℝ)) : 𝕂) * z ^ k)
        ((((e 0 : ℝ)) : 𝕂) * z ^ 0) :=
      hasSum_single 0 fun k hk => by simp [he, hk]
    simpa [he, SumsTo] using h1.tendsto_sum_nat
  have dr : radius c ≤ radius d := radius_le_of_sum fun x hx =>
    ⟨_, times_one_add_sq (hf x hx)⟩
  have er : radius c ≤ radius e := radius_le_of_sum fun x _ => by
    have := es (𝕂 := ℝ) x
    simp only [RCLike.ofReal_real_eq_id, id_eq] at this
    exact ⟨1, this⟩
  have hde : d = e := by
    refine power_series_unique (f := fun x => ∑' k, d k * x ^ k)
      (g := fun _ => 1) (hc.trans_le dr) (hc.trans_le er) (fun x hx => ?_)
      (fun x _ => ?_) ?_
    · exact (Summable.of_norm (absConv_iff.mp
        ((radius_theorem d).1 x hx))).hasSum.tendsto_sum_nat
    · have := es (𝕂 := ℝ) x
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using this
    · filter_upwards [h, nhds_radius hc] with x h1 h2
      have h3 := times_one_add_sq (hf x h2)
      have h4 : (1 + x ^ 2) * f x = 1 := by
        rw [h1]
        have : 1 + x ^ 2 ≠ 0 := by positivity
        field_simp
      rw [h4] at h3
      have h5 := (Summable.of_norm (absConv_iff.mp ((radius_theorem d).1 x
        (h2.trans_le dr)))).hasSum.tendsto_sum_nat
      exact sum_unique h5 h3
  have rC : radius (fun k => (c k : ℂ)) = radius c := by
    simp only [radius, Complex.norm_real]
  have key : ∀ z : ℂ, ENNReal.ofReal ‖z‖ < radius c →
      ∃ s, SumsTo (fun k => (c k : ℂ) * z ^ k) s ∧ (1 + z ^ 2) * s = 1 := by
    intro z hz
    obtain ⟨s, hs⟩ := sumsTo_of_absConv
      ((radius_theorem fun k => (c k : ℂ)).1 z (by rwa [rC]))
    refine ⟨s, hs, ?_⟩
    have h1 := times_one_add_sq hs
    refine sum_unique (h1.congr fun n => sum_congr rfl fun k _ => ?_)
      (es (𝕂 := ℂ) z)
    have h2 := congrFun hde k
    simp only [hd] at h2
    rw [← h2]
    by_cases hk : 2 ≤ k <;> simp [hk]
  have hI : (1 : ℂ) + Complex.I ^ 2 = 0 := by rw [Complex.I_sq]; ring
  refine ⟨key, hI, le_antisymm ?_ ?_⟩
  · by_contra h1
    rw [not_le] at h1
    obtain ⟨s, -, h2⟩ := key Complex.I (by simpa using h1)
    rw [hI, zero_mul] at h2
    exact zero_ne_one h2
  · have bound : ∀ k, |c k| ≤ 1 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        have h2 := congrFun hde k
        simp only [hd, he] at h2
        by_cases hk : 2 ≤ k
        · have h3 : k ≠ 0 := by omega
          simp only [hk, h3, ite_true, ite_false] at h2
          rw [show c k = -c (k - 2) by linarith, abs_neg]
          exact ih _ (by omega)
        · simp only [hk, ite_false, add_zero] at h2
          rw [h2]
          split_ifs <;> simp
    refine le_iSup₂_of_le (1 : NNReal) ⟨1, fun k => ?_⟩ (by simp)
    simpa using bound k

end Radius

/-! ### How fast? -/

section Speed

/-- **Leibniz's series**: `4 (1 - 1/3 + 1/5 - 1/7 + …) = π`. -/
theorem leibniz_series :
    SumsTo (fun k : ℕ => 4 * ((-1 : ℝ) ^ k / (2 * k + 1))) Real.pi := by
  have h := (sum_linear (arctan_series (x := 1) (by norm_num) le_rfl)
    (arctan_series (x := 1) (by norm_num) le_rfl) (4 : ℝ)).2
  rw [Real.arctan_one, smul_eq_mul,
    show 4 * (Real.pi / 4) = Real.pi by ring] at h
  refine h.congr fun n => sum_congr rfl fun k _ => ?_
  simp only [one_pow, smul_eq_mul]
  ring

private lemma pair_rest (g : ℕ → ℝ) (hg : Tendsto g atTop (𝓝 0)) (m : ℕ)
    (S : ℕ → ℝ) {L : ℝ} (hS : Tendsto S atTop (𝓝 L))
    (h : ∀ n ≥ m, S (n + 1) - S n ≤ g n - g (n + 1)) :
    L - S m ≤ g m := by
  have h1 : ∀ j, S (m + j) - S m ≤ g m - g (m + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := h (m + j) (by omega)
      rw [← add_assoc]
      linarith
  have h2 : Tendsto (fun j => S (m + j) - S m) atTop (𝓝 (L - S m)) := by
    refine Tendsto.sub_const ?_ _
    simpa [add_comm] using (tendsto_add_atTop_iff_nat m).mpr hS
  have h3 : Tendsto (fun j => g m - g (m + j)) atTop (𝓝 (g m - 0)) := by
    refine Tendsto.const_sub _ ?_
    simpa [add_comm] using (tendsto_add_atTop_iff_nat m).mpr hg
  rw [sub_zero] at h3
  exact le_of_tendsto_of_tendsto' h2 h3 h1

/-- **The error of Leibniz's series.** After an even number `n = 2 m` of
terms the partial sum is too small, by a number between
`1 / n - 1 / (4 n ^ 3)` and `1 / n`. One more digit costs ten times as many
terms. -/
theorem leibniz_error {m : ℕ} (hm : 1 ≤ m) :
    let n : ℝ := 2 * m
    let r : ℝ := Real.pi -
      ∑ k ∈ range (2 * m), 4 * ((-1 : ℝ) ^ k / (2 * k + 1))
    1 / n - 1 / (4 * n ^ 3) ≤ r ∧ r ≤ 1 / n := by
  intro n r
  set S : ℕ → ℝ := fun j =>
    ∑ k ∈ range (2 * j), 4 * ((-1 : ℝ) ^ k / (2 * k + 1)) with hSdef
  have hS : Tendsto S atTop (𝓝 Real.pi) :=
    leibniz_series.comp (tendsto_id.const_mul_atTop' two_pos)
  -- two terms together
  have step : ∀ j : ℕ, S (j + 1) - S j =
      8 / ((4 * (j : ℝ) + 1) * (4 * j + 3)) := by
    intro j
    simp only [hSdef]
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, pow_succ, pow_mul]
    push_cast
    have h1 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
    have h2 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
    have h3 : 2 * (2 * (j : ℝ)) + 1 = 4 * j + 1 := by ring
    have h4 : 2 * (2 * (j : ℝ) + 1) + 1 = 4 * j + 3 := by ring
    rw [h3, h4, neg_one_sq, one_pow]
    field_simp
    ring
  have inv : Tendsto (fun j : ℕ => 1 / (2 * (j : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (1 / 2 : ℝ)
    rw [zero_mul] at h1
    refine h1.congr fun j => ?_
    rw [div_mul_div_comm, mul_one, mul_comm]
  constructor
  · -- the lower bound, with the signs reversed
    have cube : Tendsto (fun j : ℕ => 1 / (4 * (2 * (j : ℝ)) ^ 3)) atTop
        (𝓝 0) := by
      have h1 := (inv.pow 3).mul_const (1 / 4 : ℝ)
      rw [zero_pow three_ne_zero, zero_mul] at h1
      refine h1.congr fun j => ?_
      rw [div_pow, one_pow, div_mul_div_comm, mul_one, mul_comm]
    have h1 := pair_rest
      (fun j : ℕ => -(1 / (2 * (j : ℝ)) - 1 / (4 * (2 * (j : ℝ)) ^ 3)))
      (by simpa using (inv.sub cube).neg) m (fun j => -S j) hS.neg
      fun j hj => ?_
    · simp only [n, r]
      simp only [hSdef] at h1
      linarith
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hm.trans hj
      have e := step j
      push_cast
      have key : 1 / (2 * (j : ℝ)) - 1 / (4 * (2 * (j : ℝ)) ^ 3) -
          (1 / (2 * ((j : ℝ) + 1)) - 1 / (4 * (2 * ((j : ℝ) + 1)) ^ 3)) ≤
          8 / ((4 * (j : ℝ) + 1) * (4 * j + 3)) := by
        rw [← sub_nonneg]
        have h2 : 8 / ((4 * (j : ℝ) + 1) * (4 * j + 3)) -
            (1 / (2 * (j : ℝ)) - 1 / (4 * (2 * (j : ℝ)) ^ 3) -
            (1 / (2 * ((j : ℝ) + 1)) -
              1 / (4 * (2 * ((j : ℝ) + 1)) ^ 3))) =
            (25 * (j : ℝ) ^ 2 + 25 * j + 3) /
              (32 * (j : ℝ) ^ 3 * (j + 1) ^ 3 *
                ((4 * j + 1) * (4 * j + 3))) := by
          have h3 : (j : ℝ) ≠ 0 := by positivity
          have h4 : (j : ℝ) + 1 ≠ 0 := by positivity
          have h5 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
          have h6 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
          field_simp
          ring
        rw [h2]
        positivity
      linarith
  · have h1 := pair_rest (fun j : ℕ => 1 / (2 * (j : ℝ))) inv m S hS
      fun j hj => ?_
    · exact h1
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hm.trans hj
      rw [step, ← sub_nonneg]
      push_cast
      have h2 : 1 / (2 * (j : ℝ)) - 1 / (2 * ((j : ℝ) + 1)) -
          8 / ((4 * (j : ℝ) + 1) * (4 * j + 3)) =
          3 / (2 * (j : ℝ) * (j + 1) * ((4 * j + 1) * (4 * j + 3))) := by
        have h3 : (j : ℝ) ≠ 0 := by positivity
        have h4 : (j : ℝ) + 1 ≠ 0 := by positivity
        have h5 : 4 * (j : ℝ) + 1 ≠ 0 := by positivity
        have h6 : 4 * (j : ℝ) + 3 ≠ 0 := by positivity
        field_simp
        ring
      rw [h2]
      positivity

/-- After `1000` terms the error of Leibniz's series is between
`0.00099999975` and `0.001`. -/
theorem leibniz_thousand :
    let r : ℝ := Real.pi -
      ∑ k ∈ range 1000, 4 * ((-1 : ℝ) ^ k / (2 * k + 1))
    0.00099999975 ≤ r ∧ r ≤ 0.001 := by
  intro r
  have h := leibniz_error (m := 500) (by norm_num)
  rw [show 2 * 500 = 1000 by norm_num] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · refine le_trans ?_ h1
    push_cast
    norm_num
  · refine h2.trans ?_
    push_cast
    norm_num

/-- **Machin's formula.** The product of complex numbers behind it is
`(5 + i) ^ 4 (239 - i) = 114244 (1 + i)`, and the angles of the factors
add up. -/
theorem machin :
    (5 + Complex.I) ^ 4 * (239 - Complex.I) =
      114244 * (1 + Complex.I) ∧
    4 * Real.arctan (1 / 5) - Real.arctan (1 / 239) = Real.pi / 4 := by
  constructor
  · have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have h4 : (5 + Complex.I) ^ 4 = 476 + 480 * Complex.I := by
      linear_combination (Complex.I ^ 2 + 20 * Complex.I + 149) * h2
    rw [h4]
    linear_combination -480 * h2
  · simpa only [one_div] using
      Real.four_mul_arctan_inv_5_sub_arctan_inv_239

/-- **Five terms of each series** in Machin's formula. The value after three,
four and five terms differs from `π` by `2.8 · 10⁻⁵`, `-8.8 · 10⁻⁷` and
`2.9 · 10⁻⁸`: every term brings more than one new digit. -/
theorem machin_errors :
    let M : ℕ → ℝ := fun n =>
      16 * ∑ k ∈ range n, (-1 : ℝ) ^ k *
        ((1 / 5) ^ (2 * k + 1) / (2 * k + 1)) -
      4 * ∑ k ∈ range n, (-1 : ℝ) ^ k *
        ((1 / 239) ^ (2 * k + 1) / (2 * k + 1))
    Tendsto M atTop (𝓝 Real.pi) ∧
    (2.83e-5 < M 3 - Real.pi ∧ M 3 - Real.pi < 2.84e-5) ∧
    (-8.82e-7 < M 4 - Real.pi ∧ M 4 - Real.pi < -8.81e-7) ∧
    (2.88e-8 < M 5 - Real.pi ∧ M 5 - Real.pi < 2.89e-8) := by
  intro M
  have l := Real.pi_gt_d20
  have u := Real.pi_lt_d20
  refine ⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h1 := (arctan_series (x := 1 / 5) (by norm_num) (by norm_num))
    have h2 := (arctan_series (x := 1 / 239) (by norm_num) (by norm_num))
    have h3 := (h1.const_mul 16).sub (h2.const_mul 4)
    have e : 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) =
        Real.pi := by linarith [machin.2]
    rwa [e] at h3
  all_goals
    simp only [M, sum_range_succ, range_zero, sum_empty]
    norm_num
    norm_num at l u
    linarith

/-- **The number `e`.** After the term `1 / n!` the missing part is positive
and smaller than `1 / (n · n!)`. -/
theorem e_error {n : ℕ} (hn : 1 ≤ n) :
    0 < Real.exp 1 - ∑ k ∈ range (n + 1), 1 / (k.factorial : ℝ) ∧
    Real.exp 1 - ∑ k ∈ range (n + 1), 1 / (k.factorial : ℝ) <
      1 / (n * n.factorial) := by
  have he : SumsTo (fun k : ℕ => 1 / (k.factorial : ℝ)) (Real.exp 1) :=
    (exp_series.1 1).congr fun m => sum_congr rfl fun k _ => by
      beta_reduce
      rw [one_pow]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have rest := (first_terms _ (n + 1) _).mpr he
  have pos : ∀ k : ℕ, 0 < 1 / ((k + (n + 1)).factorial : ℝ) := fun k => by
    positivity
  have lub := (positive_terms fun k => (pos k).le).2 _ rest
  constructor
  · refine lt_of_lt_of_le (pos 0) (lub.1 ⟨1, ?_⟩)
    simp
  · -- comparison with a geometric series of the ratio `1 / (n + 1)`
    have q1 : ‖(1 : ℝ) / (n + 2)‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity), div_lt_one (by positivity)]
      linarith
    have geo := (sum_linear ((geometric_series (1 / ((n : ℝ) + 2))).1 q1)
      ((geometric_series (1 / ((n : ℝ) + 2))).1 q1)
      (1 / ((n + 1).factorial : ℝ))).2
    have le : ∀ k : ℕ, 1 / ((k + (n + 1)).factorial : ℝ) ≤
        (1 / ((n + 1).factorial : ℝ)) • (1 / ((n : ℝ) + 2)) ^ k := by
      intro k
      have h1 : (n + 1).factorial * (n + 2) ^ k ≤
          (k + (n + 1)).factorial := by
        rw [add_comm k]
        exact Nat.factorial_mul_pow_le_factorial
      have h2 : ((n + 1).factorial : ℝ) * ((n : ℝ) + 2) ^ k ≤
          ((k + (n + 1)).factorial : ℝ) := by exact_mod_cast h1
      rw [smul_eq_mul, div_pow, one_pow, div_mul_div_comm, one_mul]
      exact one_div_le_one_div_of_le (by positivity) h2
    have h3 := le_of_tendsto_of_tendsto' rest geo
      fun m => sum_le_sum fun k _ => le k
    refine h3.trans_lt ?_
    have f0 : (0 : ℝ) < n.factorial := by positivity
    rw [smul_eq_mul, Nat.factorial_succ]
    push_cast
    have e1 : 1 / (((n : ℝ) + 1) * n.factorial) *
        (1 / (1 - 1 / ((n : ℝ) + 2))) =
        ((n : ℝ) + 2) / (((n : ℝ) + 1) ^ 2 * n.factorial) := by
      have : (n : ℝ) + 2 - 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e1, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **Ten terms, up to `1 / 9!`**, give `2.7182815…`, and the error lies
between `3.0 · 10⁻⁷` and `3.1 · 10⁻⁷`. -/
theorem e_ten_terms :
    let s : ℝ := ∑ k ∈ range 10, 1 / (k.factorial : ℝ)
    2.7182815 < s ∧ s < 2.7182816 ∧
      3.0e-7 < Real.exp 1 - s ∧ Real.exp 1 - s < 3.1e-7 := by
  intro s
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : s = 98641 / 36288 := by
    simp only [s, sum_range_succ, range_zero, sum_empty, Nat.factorial]
    norm_num
  rw [h3]
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · norm_num at h1 ⊢
    linarith
  · norm_num at h2 ⊢
    linarith

end Speed

/-! ### The exercises -/

section Exercises

/-- `1/(1·2) + 1/(2·3) + 1/(3·4) + … = 1`, because the partial sums are
`1 - 1/(n + 1)`. And `1 / (k + 1) ^ 2 < 1 / (k (k + 1))`, so
`1 + 1/4 + 1/9 + … < 2`. -/
theorem ex_telescope :
    (∀ n : ℕ, ∑ k ∈ range n, 1 / (((k : ℝ) + 1) * (k + 2)) =
      1 - 1 / (n + 1)) ∧
    SumsTo (fun k : ℕ => 1 / (((k : ℝ) + 1) * (k + 2))) 1 ∧
    ∀ s, SumsTo (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) s → s < 2 := by
  have h : ∀ n : ℕ, ∑ k ∈ range n, 1 / (((k : ℝ) + 1) * (k + 2)) =
      1 - 1 / (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      push_cast
      field_simp
      ring
  have h1 : SumsTo (fun k : ℕ => 1 / (((k : ℝ) + 1) * (k + 2))) 1 := by
    have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    rw [sub_zero] at h2
    exact h2.congr fun n => (h n).symm
  refine ⟨h, h1, fun s hs => ?_⟩
  -- the first two terms separately, the others by comparison
  have h3 := (first_terms _ 2 s).mpr hs
  have h4 := (first_terms _ 1 1).mpr h1
  have h5 := le_of_tendsto_of_tendsto' h3 h4 fun n =>
    sum_le_sum fun k _ => show 1 / (((k + 2 : ℕ) : ℝ) + 1) ^ 2 ≤
        1 / ((((k + 1 : ℕ) : ℝ) + 1) * (((k + 1 : ℕ) : ℝ) + 2)) by
      push_cast
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  norm_num [sum_range_succ] at h5
  linarith

/-- The integral of `e ^ (-x ^ 2)` from `0` to `1` is the alternating series
`1 - 1/3 + 1/10 - 1/42 + …` with the terms `1 / (k! (2 k + 1))`. Seven terms
give `0.74683…`, the next one is `1/75600`, so the integral is `0.7468…`. -/
theorem ex_bell :
    SumsTo (fun k : ℕ => (-1 : ℝ) ^ k * (1 / (k.factorial * (2 * k + 1))))
      (∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2)) ∧
    0.7468 < ∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2) ∧
    ∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2) < 0.7469 := by
  have hM : SumsTo (fun k : ℕ => 1 / (k.factorial : ℝ)) (Real.exp 1) :=
    (exp_series.1 1).congr fun m => sum_congr rfl fun k _ => by
      beta_reduce
      rw [one_pow]
  obtain ⟨s, hs, -, hi⟩ := weierstrass_integral (a := 0) (b := 1)
    (f := fun (k : ℕ) (x : ℝ) => (-x ^ 2) ^ k / k.factorial)
    zero_le_one hM (fun k x hx => by
      rw [norm_div, norm_pow, norm_neg, norm_pow, Real.norm_natCast,
        Real.norm_of_nonneg hx.1]
      exact div_le_div_of_nonneg_right
        (pow_le_one₀ (by positivity) (pow_le_one₀ hx.1 hx.2))
        (by positivity))
    fun k => by fun_prop
  have e1 : ∫ x in (0 : ℝ)..1, s x =
      ∫ x in (0 : ℝ)..1, Real.exp (-x ^ 2) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    exact sum_unique (hs x hx) (exp_series.1 (-x ^ 2))
  have e2 : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, (-x ^ 2) ^ k / k.factorial =
      (-1 : ℝ) ^ k * (1 / (k.factorial * (2 * k + 1))) := by
    intro k
    have h1 : ∀ x : ℝ, (-x ^ 2) ^ k / (k.factorial : ℝ) =
        (-1) ^ k / k.factorial * x ^ (2 * k) := fun x => by
      rw [neg_pow, pow_mul]; ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    simp
  rw [e1] at hi
  simp only [e2] at hi
  have ha : Antitone fun k : ℕ => 1 / ((k.factorial : ℝ) * (2 * k + 1)) := by
    refine antitone_nat_of_succ_le fun k => ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (k.factorial : ℝ) ≤ (k + 1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ k)
    refine mul_le_mul h1 (by push_cast; linarith) (by positivity)
      (by positivity)
  have h0 : Tendsto (fun k : ℕ => 1 / ((k.factorial : ℝ) * (2 * k + 1)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : (1 : ℝ) ≤ k.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr k.factorial_ne_zero
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨t, ht, hb⟩ := alternating ha h0
  rw [← sum_unique hi ht] at hb
  obtain ⟨h1, h2⟩ := hb 7
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h1 h2
  norm_num at h1 h2
  refine ⟨hi, ?_, ?_⟩ <;> norm_num <;> linarith

/-- One positive term, then four negative ones: the series of `log 2` in this
order has the sum `0`. -/
theorem ex_four_negatives :
    SumsTo (fun k => (fun k : ℕ => (-1 : ℝ) ^ k * (1 / ((k : ℝ) + 1)))
      (blockOrder 1 4 one_pos four_pos k)) 0 := by
  have h := (blocks 1 4 one_pos four_pos).2
  have e : Real.log 2 + 1 / 2 * Real.log ((1 : ℕ) / (4 : ℕ)) = 0 := by
    have h4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv,
        Real.log_pow]
      push_cast
      ring
    push_cast
    rw [h4]
    ring
  rwa [e] at h

/-- The functions `n x / (1 + n ^ 2 x ^ 2)` tend to `0` at every point. On
`[0, 1]` the convergence is not uniform, because the value at `1 / n` is
`1/2`; on `[1/2, 1]` it is, with the bound `2 / n`. -/
theorem ex_moving_bump :
    let f : ℕ → ℝ → ℝ := fun n x => n * x / (1 + (n * x) ^ 2)
    Pointwise f (fun _ => 0) (Set.Icc 0 1) ∧
    (∀ n : ℕ, 1 ≤ n → f n (1 / n) = 1 / 2) ∧
    ¬ Uniform f (fun _ => 0) (Set.Icc 0 1) ∧
    Uniform f (fun _ => 0) (Set.Icc (1 / 2) 1) := by
  intro f
  have bound : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x →
      ‖f n x - 0‖ ≤ 1 / x * (1 / n) := by
    intro n hn x hx
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [sub_zero, Real.norm_of_nonneg (by positivity), div_mul_div_comm,
      one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have peak : ∀ n : ℕ, 1 ≤ n → f n (1 / n) = 1 / 2 := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      exact_mod_cast this
    simp only [f]
    rw [mul_one_div_cancel hn']
    norm_num
  refine ⟨fun x hx => ?_, peak, fun h => ?_, ?_⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | h0
    · simp [f]
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (1 / x)
      rw [mul_zero] at h1
      refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h1
      filter_upwards [eventually_ge_atTop 1] with n hn using bound n hn x h0
  · obtain ⟨n₀, h₀⟩ := h (1 / 2) (by norm_num)
    have hn : 1 ≤ max n₀ 1 := le_max_right _ _
    have hn' : (1 : ℝ) ≤ (max n₀ 1 : ℕ) := by exact_mod_cast hn
    have h1 := h₀ (max n₀ 1) (le_max_left _ _) (1 / (max n₀ 1 : ℕ))
      ⟨by positivity, (div_le_one (by linarith)).mpr hn'⟩
    rw [peak _ hn] at h1
    norm_num at h1
  · have h1 := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at h1
    refine uniform_of_bound h1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn x hx
    have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
    refine (bound n hn x hx0).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hx0]
    linarith [hx.1]

/-- The series with the coefficients `1, 2, 6, 20, 70, …`, the binomial
coefficients in the middle of Pascal's triangle, has the radius `1/4` and the
sum `(1 - 4 x) ^ (-1/2)`. For `x = 1/8` this is `√2`. -/
theorem ex_middle_binomials :
    radius (fun k : ℕ => (Nat.centralBinom k : ℝ)) =
      ENNReal.ofReal (1 / 4) ∧
    (∀ x : ℝ, |x| < 1 / 4 →
      SumsTo (fun k : ℕ => (Nat.centralBinom k : ℝ) * x ^ k)
        ((1 - 4 * x) ^ (-1 / 2 : ℝ))) ∧
    (1 - 4 * (1 / 8 : ℝ)) ^ (-1 / 2 : ℝ) = √2 := by
  have pos : ∀ k : ℕ, (0 : ℝ) < Nat.centralBinom k := fun k => by
    exact_mod_cast Nat.centralBinom_pos k
  have step : ∀ k : ℕ, ((k : ℝ) + 1) * Nat.centralBinom (k + 1) =
      2 * (2 * k + 1) * Nat.centralBinom k := fun k => by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  refine ⟨?_, fun x hx => ?_, ?_⟩
  · refine (radius_ratio _).1 (1 / 4) (by norm_num) ?_
    have h1 : Tendsto (fun k : ℕ => 1 / 4 + 1 / 8 * (1 / ((k : ℝ) + 1 / 2)))
        atTop (𝓝 (1 / 4 + 1 / 8 * 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      refine tendsto_const_nhds.div_atTop ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    rw [mul_zero, add_zero] at h1
    refine h1.congr fun k => ?_
    rw [Real.norm_of_nonneg (pos k).le, Real.norm_of_nonneg (pos _).le]
    have h2 : (Nat.centralBinom (k + 1) : ℝ) =
        2 * (2 * k + 1) * Nat.centralBinom k / (k + 1) := by
      rw [← step k]; field_simp
    have h3 := (pos k).ne'
    have h4 : (k : ℝ) + 1 / 2 ≠ 0 := by positivity
    rw [h2]
    field_simp
    ring
  · have hx' : |-(4 * x)| < 1 := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have h := binomial_series (-1 / 2) hx'
    rw [← sub_eq_add_neg] at h
    refine h.congr fun n => sum_congr rfl fun k _ => ?_
    beta_reduce
    have key : ∀ k : ℕ, (∏ i ∈ range k, ((-1 / 2 : ℝ) - i)) * (-4) ^ k =
        k.factorial * Nat.centralBinom k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := step k
        rw [prod_range_succ, pow_succ, Nat.factorial_succ]
        push_cast
        linear_combination (2 * (2 * (k : ℝ) + 1)) * ih -
          (k.factorial : ℝ) * h1
    have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [show -(4 * x) = -4 * x by ring, mul_pow, ← mul_assoc,
      div_mul_eq_mul_div, key, mul_div_cancel_left₀ _ h2]
  · rw [show (1 : ℝ) - 4 * (1 / 8) = 2⁻¹ by norm_num,
      show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg (by norm_num),
      Real.inv_rpow (by norm_num), inv_inv, Real.sqrt_eq_rpow]

/-- **`e` is irrational.** If `e = p / n`, then `n! (e - s)`, where `s` is
the sum up to `1 / n!`, is an integer. But it lies between `0` and
`1 / n`. -/
theorem ex_e_irrational : Irrational (Real.exp 1) := by
  rintro ⟨r, hr⟩
  set n := r.den with hn
  have hn1 : 1 ≤ n := r.pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have f0 : (0 : ℝ) < n.factorial := by positivity
  obtain ⟨h1, h2⟩ := e_error hn1
  obtain ⟨a, ha⟩ : ∃ a : ℤ, (n.factorial : ℝ) * Real.exp 1 = a := by
    refine ⟨(n - 1).factorial * r.num, ?_⟩
    have h3 : (r : ℝ) = r.num / n := by
      exact_mod_cast (Rat.num_div_den r).symm
    have h4 : n.factorial = n * (n - 1).factorial :=
      (Nat.mul_factorial_pred (by omega)).symm
    rw [← hr, h3, h4]
    push_cast
    field_simp
  obtain ⟨b, hb⟩ : ∃ b : ℤ, (n.factorial : ℝ) *
      ∑ k ∈ range (n + 1), 1 / (k.factorial : ℝ) = b := by
    refine ⟨∑ k ∈ range (n + 1), ((n.factorial / k.factorial : ℕ) : ℤ), ?_⟩
    rw [mul_sum]
    push_cast
    refine sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
    rw [← Int.natCast_div, Int.cast_natCast,
      Nat.cast_div (Nat.factorial_dvd_factorial hk') (by positivity)]
    ring
  have h3 : (0 : ℝ) < ((a - b : ℤ) : ℝ) := by
    push_cast
    rw [← ha, ← hb, ← mul_sub]
    exact mul_pos f0 h1
  have h4 : ((a - b : ℤ) : ℝ) < 1 := by
    push_cast
    rw [← ha, ← hb, ← mul_sub]
    calc _ < (n.factorial : ℝ) * (1 / (n * n.factorial)) :=
          mul_lt_mul_of_pos_left h2 f0
      _ = 1 / n := by field_simp
      _ ≤ 1 := (div_le_one (by linarith)).mpr hn'
  have h5 : 0 < a - b := by exact_mod_cast h3
  have h6 : a - b < 1 := by exact_mod_cast h4
  omega

end Exercises

end IntroSeries
